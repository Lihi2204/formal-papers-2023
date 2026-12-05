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
# Section 4: Optimality for 3-Machines

This module formalizes Section 4, Theorem 1.3 (`\label{optimal}`), and Future Directions
Equation (6.1) (`keeler.tex` line 1425) of *Variations on Keeler's Theorem* (`arXiv:2311.18080`).

## Main declarations

* `phiFinset`: Definition 2 (`\label{objects_def}`, `keeler.tex` lines 982–985).
* `outsidersFinset`: Definition 3 (`\label{outsiders_set_def}`, `keeler.tex` lines 988–991).
* `permPhiCount`, `factorPhiCount`: Definition 4 (`\label{sumSn_def}`, `keeler.tex` lines 994–1006).
* `three_machine_count`: Lemma 4.2 (`\label{3_machine_count}`, `keeler.tex` lines 1009–1011).
* `three_C_count`, `three_C_count_general`: Lemma 4.5 (`\label{3_C_count}`,
  `keeler.tex` lines 1078–1081).
* `three_optimal_people`: Corollary 4.6 (`\label{3_optimal_people}`, `keeler.tex` lines 1114–1117).
* `three_machine_optimal_general_support`: Remark 4.3 (`\label{m_less_than_n}`,
  `keeler.tex` lines 1022–1025).
* `three_machine_optimal`, `optimal_three_machine`: Theorem 4.4 (`\label{3_machine_optimal}`,
  `keeler.tex` lines 1028–1032) and repaired Theorem 1.3 (`\label{optimal}`,
  `keeler.tex` lines 471–475).
* `example_eq_6_1_triangle_three_cycles`: Equation (6.1) (`keeler.tex` line 1425).
* `witness_three_machine_optimal`: concrete non-vacuity witness on `Fin 7`.
-/

public section

open scoped List

namespace Papers.arxiv_2311_18080

section Section4Definitions

/-- Definition 2 (`\label{objects_def}`, `keeler.tex` lines 982–985): the set
$\phi = \{a_1, \dots, a_n\}$ of embedded original elements inside `Fin (n + d)`. -/
@[expose]
def phiFinset (n d : ℕ) : Finset (Fin (n + d)) :=
  Finset.univ.map (Fin.castAddEmb d)

/-- Unfolding lemma for `phiFinset`. -/
theorem phiFinset_def (n d : ℕ) :
    phiFinset n d = Finset.univ.map (Fin.castAddEmb d) :=
  rfl

/-- Membership characterization for `phiFinset n d`. -/
@[simp]
theorem mem_phiFinset_iff {n d : ℕ} {x : Fin (n + d)} :
    x ∈ phiFinset n d ↔ x.val < n := by
  simp only [phiFinset, Finset.mem_map, Finset.mem_univ, Fin.castAddEmb_apply, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact i.isLt
  · intro hx
    exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩

/-- Embedded elements `Fin.castAdd d i` belong to `phiFinset n d`. -/
theorem castAdd_mem_phiFinset (n d : ℕ) (i : Fin n) :
    Fin.castAdd d i ∈ phiFinset n d := by
  simp

/-- Outsider elements `Fin.natAdd n j` do not belong to `phiFinset n d`. -/
theorem natAdd_notMem_phiFinset (n d : ℕ) (j : Fin d) :
    Fin.natAdd n j ∉ phiFinset n d := by
  simp

/-- `phiFinset n d` has cardinality `n`. -/
@[simp]
theorem card_phiFinset (n d : ℕ) : (phiFinset n d).card = n := by
  simp [phiFinset]

/-- Definition 3 (`\label{outsiders_set_def}`, `keeler.tex` lines 988–991): the set
$X = \{x_1, \dots, x_d\}$ of $d$ outsiders inside `Fin (n + d)`. -/
@[expose]
def outsidersFinset (n d : ℕ) : Finset (Fin (n + d)) :=
  Finset.univ.map ⟨Fin.natAdd n, Fin.natAdd_injective d n⟩

/-- Membership characterization for `outsidersFinset n d`. -/
@[simp]
theorem mem_outsidersFinset_iff {n d : ℕ} {x : Fin (n + d)} :
    x ∈ outsidersFinset n d ↔ n ≤ x.val := by
  simp only [outsidersFinset, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
    true_and]
  constructor
  · rintro ⟨j, rfl⟩
    simp
  · intro hx
    refine ⟨⟨x.val - n, by omega⟩, Fin.ext ?_⟩
    simp [Nat.add_sub_of_le hx]

/-- `outsidersFinset n d` has cardinality `d`. -/
@[simp]
theorem card_outsidersFinset (n d : ℕ) : (outsidersFinset n d).card = d := by
  simp [outsidersFinset]

/-- `phiFinset n d` and `outsidersFinset n d` are disjoint and partition `Fin (n + d)`. -/
theorem disjoint_and_union_phiFinset_outsidersFinset (n d : ℕ) :
    Disjoint (phiFinset n d) (outsidersFinset n d) ∧
      phiFinset n d ∪ outsidersFinset n d = Finset.univ := by
  refine ⟨Finset.disjoint_left.mpr fun x hx1 hx2 => ?_, ?_⟩
  · rw [mem_phiFinset_iff] at hx1
    rw [mem_outsidersFinset_iff] at hx2
    omega
  · ext x
    simp only [Finset.mem_union, mem_phiFinset_iff, mem_outsidersFinset_iff, Finset.mem_univ,
      iff_true]
    omega

/-- Definition 4 (`\label{sumSn_def}`, `keeler.tex` lines 994–1006, literal single-permutation
form): number of elements of $\phi$ moved by a permutation $\alpha \in S_{n+d}$. -/
@[expose]
def permPhiCount (n d : ℕ) (α : Equiv.Perm (Fin (n + d))) : ℕ :=
  (α.support ∩ phiFinset n d).card

/-- Definition 4 (`\label{sumSn_def}`, `keeler.tex` lines 994–1006, cycle-factorization form):
total number of $\phi$-appearances $C(L) = \sum_{\mu \in L} |\mathrm{supp}(\mu) \cap \phi|$
across a sequence $L$ of factor cycles. -/
@[expose]
def factorPhiCount (n d : ℕ) (L : List (Equiv.Perm (Fin (n + d)))) : ℕ :=
  (L.map (fun μ => (μ.support ∩ phiFinset n d).card)).sum

/-- For any disjoint cycle notation `p` of `α`, `permPhiCount n d α` equals the sum of
$\phi$-counts over the disjoint cycles in `p` (`keeler.tex` eq. (4.1)). -/
theorem permPhiCount_eq_sum_cycleNotation {n d : ℕ} {α : Equiv.Perm (Fin (n + d))}
    {p : List (List (Fin (n + d)))} (hp : α.IsCycleNotation p) :
    permPhiCount n d α = factorPhiCount n d (p.map List.formPerm) := by
  have hsupp := hp.support_eq
  rw [permPhiCount, hsupp, factorPhiCount, List.map_map]
  have props : ∀ l ∈ p, l.Nodup ∧ 2 ≤ l.length :=
    fun l hl => ⟨hp.nodup hl, hp.two_le_length l hl⟩
  have hflat := hp.nodup_flatten
  clear hp hsupp α
  induction p with
  | nil => simp
  | cons l qs ih =>
    rw [List.flatten_cons, List.nodup_append] at hflat
    have hl := props l (by simp)
    have hqs : ∀ l' ∈ qs, l'.Nodup ∧ 2 ≤ l'.length :=
      fun l' hl' => props l' (List.mem_cons_of_mem _ hl')
    rw [List.map_cons, List.sum_cons, Function.comp_apply,
      support_formPerm_eq_toFinset hl.1 hl.2, ← ih hqs hflat.2.1]
    have hunion : (l ++ qs.flatten).toFinset ∩ phiFinset n d =
        (l.toFinset ∩ phiFinset n d) ∪ (qs.flatten.toFinset ∩ phiFinset n d) := by
      ext x
      simp [ Finset.mem_inter, Finset.mem_union]
      tauto
    have hdisj : Disjoint (l.toFinset ∩ phiFinset n d) (qs.flatten.toFinset ∩ phiFinset n d) := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      rw [Finset.mem_inter, List.mem_toFinset] at hx1 hx2
      exact hflat.2.2 x hx1.1 x hx2.1 rfl
    rw [List.flatten_cons, hunion, Finset.card_union_of_disjoint hdisj]

end Section4Definitions

section LowerBoundAndCountLemmas

/-- Any 3-cycle in $S_{n+d} \setminus S_n$ moves at most `2` elements of $\phi$. -/
theorem card_support_inter_phi_le_two {n d : ℕ} {μ : Equiv.Perm (Fin (n + d))}
    (h3 : μ.IsThreeCycle) (hout : μ ∉ (embedPerm n d).range) :
    (μ.support ∩ phiFinset n d).card ≤ 2 := by
  rw [notMem_range_embedPerm_iff] at hout
  obtain ⟨j, hj⟩ := hout
  have hj_mem : Fin.natAdd n j ∈ μ.support := Equiv.Perm.mem_support.mpr hj
  have hj_not_phi : Fin.natAdd n j ∉ μ.support ∩ phiFinset n d := by simp
  have hsub : insert (Fin.natAdd n j) (μ.support ∩ phiFinset n d) ⊆ μ.support := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hj_mem
    · exact (Finset.mem_inter.mp hz').1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hj_not_phi, h3.card_support] at hcard
  omega

/-- Any 3-cycle in $S_{n+1} \setminus S_n$ moves exactly `2` elements of $\phi$. -/
theorem card_support_inter_phi_eq_two {n : ℕ} {μ : Equiv.Perm (Fin (n + 1))}
    (h3 : μ.IsThreeCycle) (hout : μ ∉ (embedPerm n 1).range) :
    (μ.support ∩ phiFinset n 1).card = 2 := by
  rw [notMem_range_embedPerm_iff] at hout
  obtain ⟨j, hj⟩ := hout
  have hj0 : j = 0 := Subsingleton.elim j 0
  subst hj0
  have hx_mem : Fin.natAdd n 0 ∈ μ.support := Equiv.Perm.mem_support.mpr hj
  have hx_not_phi : Fin.natAdd n 0 ∉ μ.support ∩ phiFinset n 1 := by simp
  have heq : insert (Fin.natAdd n 0) (μ.support ∩ phiFinset n 1) = μ.support := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_inter, mem_phiFinset_iff]
    constructor
    · rintro (rfl | ⟨hz, _⟩)
      · exact hx_mem
      · exact hz
    · intro hz
      by_cases hlt : z.val < n
      · exact Or.inr ⟨hz, hlt⟩
      · left
        apply Fin.ext
        have hlt1 := z.isLt
        simp only [Fin.val_natAdd]
        omega
  have hcard := congrArg Finset.card heq
  rw [Finset.card_insert_of_notMem hx_not_phi, h3.card_support] at hcard
  omega

/-- Lemma 4.2 (`\label{3_machine_count}`, `keeler.tex` lines 1009–1011): for any product $L$ of
3-cycles in $S_{n+1} \setminus S_n$, each 3-cycle contains the outsider $x$ and
$|L| = C(L) / 2$ (with $C(L) = 2 |L|$). -/
theorem three_machine_count {n : ℕ} {L : List (Equiv.Perm (Fin (n + 1)))}
    (hL : ∀ μ ∈ L, μ.IsThreeCycle ∧ μ ∉ (embedPerm n 1).range) :
    factorPhiCount n 1 L = 2 * L.length ∧ L.length = factorPhiCount n 1 L / 2 := by
  have hsum : factorPhiCount n 1 L = 2 * L.length := by
    rw [factorPhiCount]
    have hrep : L.map (fun μ => (μ.support ∩ phiFinset n 1).card) = List.replicate L.length 2 := by
      refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
      intro k hk
      obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hk
      exact card_support_inter_phi_eq_two (hL μ hμ).1 (hL μ hμ).2
    rw [hrep, List.sum_replicate, smul_eq_mul, mul_comm]
  exact ⟨hsum, by omega⟩

private theorem factorPhiCount_eq_sum_countP (n d : ℕ)
    (L : List (Equiv.Perm (Fin (n + d)))) :
    factorPhiCount n d L =
      ∑ a ∈ phiFinset n d, L.countP (fun μ => decide (a ∈ μ.support)) := by
  induction L with
  | nil => simp [factorPhiCount]
  | cons μ Ls ih =>
    rw [factorPhiCount, List.map_cons, List.sum_cons, ← factorPhiCount, ih]
    have hcard : (μ.support ∩ phiFinset n d).card =
        ∑ a ∈ phiFinset n d, (if a ∈ μ.support then (1 : ℕ) else 0) := by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    rw [hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [List.countP_cons, add_comm]

private theorem exists_split_last_pred {α : Type*} (P : α → Bool) :
    ∀ {L : List α}, (∃ x ∈ L, P x = true) →
      ∃ L₁ T L₂, L = L₁ ++ [T] ++ L₂ ∧ P T = true ∧ ∀ y ∈ L₂, P y = false
  | [], ⟨_, hx, _⟩ => (List.not_mem_nil hx).elim
  | a :: Ls, hex => by
    by_cases htail : ∃ x ∈ Ls, P x = true
    · obtain ⟨L₁, T, L₂, rfl, hPT, hL₂⟩ := exists_split_last_pred P htail
      exact ⟨a :: L₁, T, L₂, by simp [List.append_assoc], hPT, hL₂⟩
    · push Not at htail
      obtain ⟨x, hx, hPx⟩ := hex
      rcases List.mem_cons.mp hx with rfl | hx_tail
      · refine ⟨[], x, Ls, by simp, hPx, fun y hy => ?_⟩
        cases hPy : P y
        · rfl
        · exact (htail y hy hPy).elim
      · exact (htail x hx_tail hPx).elim

private theorem prod_apply_eq_self_of_forall_notMem_support {α : Type*} [Fintype α] [DecidableEq α]
    {L : List (Equiv.Perm α)} {x : α} (h : ∀ μ ∈ L, x ∉ μ.support) :
    L.prod x = x := by
  induction L with
  | nil => simp
  | cons μ Ls ih =>
    rw [List.prod_cons, Equiv.Perm.mul_apply,
      ih (fun ν hν => h ν (List.mem_cons_of_mem _ hν))]
    have hx := h μ (List.mem_cons_self ..)
    rwa [Equiv.Perm.notMem_support] at hx

private theorem exists_nat_pow_eq_of_isCycle {α : Type*} [Fintype α] [DecidableEq α]
    {T : Equiv.Perm α} (hT : T.IsCycle) {x u : α}
    (hx : x ∈ T.support) (hu : u ∈ T.support) :
    ∃ m : ℕ, (T ^ m) x = u := by
  rw [Equiv.Perm.mem_support] at hx hu
  obtain ⟨x₀, _, hsame⟩ := hT
  obtain ⟨k₁, hk₁⟩ := hsame hx
  obtain ⟨k₂, hk₂⟩ := hsame hu
  let k : ℤ := k₂ - k₁
  have hk : (T ^ k) x = u := by
    rw [← hk₁, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, hk₂]
  let N : ℕ := Fintype.card (Equiv.Perm α)
  have hN_pos : (0 : ℤ) < (N : ℤ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm α)
  let r : ℤ := k % (N : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg k (by omega)
  have hk_div : (N : ℤ) * (k / (N : ℤ)) + r = k :=
    Int.mul_ediv_add_emod k (N : ℤ)
  have hTN : T ^ (N : ℤ) = 1 := by
    rw [zpow_natCast]
    exact pow_card_eq_one
  refine ⟨r.toNat, ?_⟩
  have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
  rw [← zpow_natCast, hr_eq]
  have hpow_eq : T ^ k = T ^ r := by
    rw [← hk_div, zpow_add, zpow_mul, hTN, one_zpow, one_mul]
  rw [← hpow_eq, hk]

private theorem cycleNotation_maps_cycle_into_self {α : Type*} [DecidableEq α]
    {σ : Equiv.Perm α} {p : List (List α)} (hp : σ.IsCycleNotation p)
    {l : List α} (hl : l ∈ p) {x : α} (hx : x ∈ l) :
    σ x ∈ l := by
  have hcomm : (p.map List.formPerm).Pairwise Commute :=
    hp.pairwise_disjoint.imp fun hd => hd.commute
  obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hl
  have hperm : (p₁ ++ l :: p₂) ~ (l :: (p₁ ++ p₂)) :=
    List.perm_middle
  have hprod : σ = l.formPerm * ((p₁ ++ p₂).map List.formPerm).prod := by
    rw [← hp.prod_map_formPerm, (hperm.map List.formPerm).prod_eq' hcomm,
      List.map_cons, List.prod_cons]
  have hflat : (l :: (p₁ ++ p₂)).flatten.Nodup := by
    obtain ⟨hn, hd⟩ := List.nodup_flatten.mp hp.nodup_flatten
    refine List.nodup_flatten.mpr ⟨fun l' hl' => hn l' (hperm.symm.subset hl'), ?_⟩
    exact (hperm.pairwise_iff fun h => h.symm).mp hd
  rw [List.flatten_cons, List.nodup_append] at hflat
  have hfix : ((p₁ ++ p₂).map List.formPerm).prod x = x := by
    clear hprod hperm hcomm hp hl
    generalize p₁ ++ p₂ = qs_all at hflat ⊢
    induction qs_all with
    | nil => simp
    | cons q qs ih =>
      rw [List.flatten_cons] at hflat
      have hsub : qs.flatten.Sublist (q ++ qs.flatten) := List.sublist_append_right q qs.flatten
      have hfix_tail : (qs.map List.formPerm).prod x = x :=
        ih ⟨hflat.1, hflat.2.1.sublist hsub, fun a ha b hb => hflat.2.2 a ha b (hsub.subset hb)⟩
      rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, hfix_tail]
      exact List.formPerm_apply_of_notMem
        fun hxq => hflat.2.2 x hx x (List.mem_append_left _ hxq) rfl
  rw [hprod, Equiv.Perm.mul_apply, hfix]
  exact List.formPerm_apply_mem_of_mem hx

/-- General form of Lemma 4.5 (`\label{3_C_count}`): for any $\sigma \in S_n$ with disjoint cycle
notation `p` and any $d \ge 1$, every factorization $L$ of $\sigma^{-1}$ into cycles in
$S_{n+d} \setminus S_n$ satisfies $C(L) \ge |\mathrm{supp}(\sigma)| + |p|$. -/
theorem three_C_count_general {n d : ℕ} {σ : Equiv.Perm (Fin n)}
    {p : List (List (Fin n))} (hp : σ.IsCycleNotation p)
    {L : List (Equiv.Perm (Fin (n + d)))}
    (hprod : L.prod = embedPerm n d σ⁻¹)
    (hL : ∀ μ ∈ L, μ.IsCycle ∧ μ ∉ (embedPerm n d).range) :
    σ.support.card + p.length ≤ factorPhiCount n d L := by
  rw [factorPhiCount_eq_sum_countP, hp.card_support]
  -- Each listed cycle `l ∈ p` defines `Γ l = l.toFinset.map (Fin.castAddEmb d) ⊆ phiFinset n d`
  -- on which the sum of `countP` is at least `l.length + 1`.
  let Γ : List (Fin n) → Finset (Fin (n + d)) := fun l => l.toFinset.map (Fin.castAddEmb d)
  have hΓ_sub : ∀ l ∈ p, Γ l ⊆ phiFinset n d := by
    intro l _ z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    simp [Fin.castAddEmb_apply]
  have hΓ_bound : ∀ l ∈ p, l.length + 1 ≤
      ∑ a ∈ Γ l, L.countP (fun μ => decide (a ∈ μ.support)) := by
    intro l hl
    have hl_nodup : l.Nodup := hp.nodup hl
    have hl_len : 2 ≤ l.length := hp.two_le_length l hl
    have hΓ_card : (Γ l).card = l.length := by
      simp [Γ, List.toFinset_card_of_nodup hl_nodup]
    have hmove_all : ∀ a ∈ Γ l, embedPerm n d σ⁻¹ a ≠ a := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
      rw [List.mem_toFinset] at hi
      simp only [Fin.castAddEmb_apply]
      intro heq
      have h1 := congrArg (embedPerm n d σ) heq
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Equiv.Perm.one_apply, embedPerm_apply_castAdd] at h1
      have hσi : σ i = i := Fin.castAdd_injective n d h1.symm
      have hne : σ i ≠ i := hp.apply_ne_self_iff.mpr (List.mem_flatten_of_mem hl hi)
      exact hne hσi
    have hcount_ge_one : ∀ a ∈ Γ l, 1 ≤ L.countP (fun μ => decide (a ∈ μ.support)) := by
      intro a ha
      by_contra h0
      have hzero : L.countP (fun μ => decide (a ∈ μ.support)) = 0 := by omega
      rw [List.countP_eq_zero] at hzero
      have hfix : L.prod a = a := prod_apply_eq_self_of_forall_notMem_support fun μ hμ => by
        simpa using hzero μ hμ
      rw [hprod] at hfix
      exact hmove_all a ha hfix
    -- Show at least one element `a_star ∈ Γ l` has count ≥ 2.
    obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil l (fun h => by simp [h] at hl_len)
    have ha₀_Γ : Fin.castAdd d i₀ ∈ Γ l :=
      Finset.mem_map.mpr ⟨i₀, List.mem_toFinset.mpr hi₀, rfl⟩
    have hex_touch : ∃ μ ∈ L, decide ((μ.support ∩ Γ l).Nonempty) = true := by
      have hc1 := hcount_ge_one _ ha₀_Γ
      have hpos : 0 < L.countP (fun μ => decide (Fin.castAdd d i₀ ∈ μ.support)) := by omega
      rw [List.countP_pos_iff] at hpos
      obtain ⟨μ, hμ, hmem⟩ := hpos
      refine ⟨μ, hμ, decide_eq_true ⟨Fin.castAdd d i₀, Finset.mem_inter.mpr ⟨?_, ha₀_Γ⟩⟩⟩
      exact of_decide_eq_true hmem
    obtain ⟨L₁, T, L₂, hL_split, hPT, hL₂_false⟩ :=
      exists_split_last_pred
        (fun (μ : Equiv.Perm (Fin (n + d))) => decide ((μ.support ∩ Γ l).Nonempty)) hex_touch
    have hT_mem : T ∈ L := by rw [hL_split]; simp
    obtain ⟨hT_cyc, hT_out⟩ := hL T hT_mem
    rw [notMem_range_embedPerm_iff] at hT_out
    obtain ⟨j_out, hj_out⟩ := hT_out
    have hx_supp : Fin.natAdd n j_out ∈ T.support := Equiv.Perm.mem_support.mpr hj_out
    have hx_not_Γ : Fin.natAdd n j_out ∉ Γ l := fun hx =>
      natAdd_notMem_phiFinset n d j_out (hΓ_sub l hl hx)
    obtain ⟨u, hu_inter⟩ := of_decide_eq_true hPT
    obtain ⟨hu_supp, hu_Γ⟩ := Finset.mem_inter.mp hu_inter
    obtain ⟨m_pow, hm_pow⟩ := exists_nat_pow_eq_of_isCycle hT_cyc hx_supp hu_supp
    have hex_cross : ∃ b, b ∉ Γ l ∧ T b ∈ Γ l := by
      by_contra hno
      push Not at hno
      have hstay : ∀ k : ℕ, (T ^ k) (Fin.natAdd n j_out) ∉ Γ l := by
        intro k
        induction k with
        | zero => simpa using hx_not_Γ
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact hno _ ih
      exact hstay m_pow (hm_pow.symm ▸ hu_Γ)
    obtain ⟨b, hb_not_Γ, hTb_Γ⟩ := hex_cross
    let a_star := T b
    have ha_star_Γ : a_star ∈ Γ l := hTb_Γ
    have ha_star_T : a_star ∈ T.support := by
      rw [Equiv.Perm.mem_support]
      intro hfix_a
      have hEq : T a_star = T b := hfix_a
      have hab : a_star = b := T.injective hEq
      exact hb_not_Γ (hab ▸ ha_star_Γ)
    let c := L₂.prod⁻¹ b
    have hL₂_fix_Γ : ∀ z ∈ Γ l, L₂.prod z = z := by
      intro z hz
      refine prod_apply_eq_self_of_forall_notMem_support fun μ hμ hz_supp => ?_
      have hne : (μ.support ∩ Γ l).Nonempty := ⟨z, Finset.mem_inter.mpr ⟨hz_supp, hz⟩⟩
      have hf := hL₂_false μ hμ
      simp [hne] at hf
    have hc_not_Γ : c ∉ Γ l := by
      intro hc_Γ
      have hEq : L₂.prod c = c := hL₂_fix_Γ c hc_Γ
      have hL₂c : L₂.prod c = b := by simp [c]
      have hbc : b = c := hL₂c.symm.trans hEq
      exact hb_not_Γ (hbc ▸ hc_Γ)
    have hσinv_c_not_Γ : embedPerm n d σ⁻¹ c ∉ Γ l := by
      intro hmem_Γ
      obtain ⟨i_out, hi_out, heq_out⟩ := Finset.mem_map.mp hmem_Γ
      rw [List.mem_toFinset] at hi_out
      rw [Fin.castAddEmb_apply] at heq_out
      have happly := congrArg (embedPerm n d σ) heq_out
      rw [embedPerm_apply_castAdd, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel,
        map_one, Equiv.Perm.one_apply] at happly
      have hσ_mem : σ i_out ∈ l := cycleNotation_maps_cycle_into_self hp hl hi_out
      have hc_in : c ∈ Γ l :=
        happly ▸ Finset.mem_map.mpr ⟨σ i_out, List.mem_toFinset.mpr hσ_mem, rfl⟩
      exact hc_not_Γ hc_in
    have hL₁_moves_astar : L₁.prod a_star ≠ a_star := by
      intro hfix1
      have hval : embedPerm n d σ⁻¹ c = a_star := by
        rw [← hprod, hL_split, List.prod_append, List.prod_append, List.prod_singleton,
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        have hL₂c : L₂.prod c = b := by simp [c]
        rw [hL₂c]
        exact hfix1
      exact hσinv_c_not_Γ (hval ▸ ha_star_Γ)
    have hL₁_pos : 1 ≤ L₁.countP (fun μ => decide (a_star ∈ μ.support)) := by
      by_contra h0
      have hzero : L₁.countP (fun μ => decide (a_star ∈ μ.support)) = 0 := by omega
      rw [List.countP_eq_zero] at hzero
      have hfix := prod_apply_eq_self_of_forall_notMem_support fun μ hμ => by
        simpa using hzero μ hμ
      exact hL₁_moves_astar hfix
    have hcount_two : 2 ≤ L.countP (fun μ => decide (a_star ∈ μ.support)) := by
      rw [hL_split, List.countP_append, List.countP_append, List.countP_singleton]
      simp only [ha_star_T, decide_true, ↓reduceIte]
      omega
    have hsum_split := Finset.add_sum_erase (Γ l)
      (fun a => L.countP (fun μ => decide (a ∈ μ.support))) ha_star_Γ
    rw [← hsum_split]
    have herase_ge : ((Γ l).erase a_star).card ≤
        ∑ a ∈ (Γ l).erase a_star, L.countP (fun μ => decide (a ∈ μ.support)) := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun a ha => hcount_ge_one a (Finset.mem_of_mem_erase ha)
    have herase_card : ((Γ l).erase a_star).card = l.length - 1 := by
      rw [Finset.card_erase_of_mem ha_star_Γ, hΓ_card]
    omega
  -- Sum the bounds over the pairwise disjoint sets `Γ l` for `l ∈ p`.
  have hflat := hp.nodup_flatten
  clear hprod hp σ
  have hsum_disj : ∀ (q : List (List (Fin n))) (S : Finset (Fin (n + d))),
      q.flatten.Nodup →
      (∀ l ∈ q, Γ l ⊆ S) →
      (∀ l ∈ q, l.length + 1 ≤ ∑ a ∈ Γ l, L.countP (fun μ => decide (a ∈ μ.support))) →
      (q.map List.length).sum + q.length ≤
        ∑ a ∈ S, L.countP (fun μ => decide (a ∈ μ.support)) := by
    intro q
    induction q with
    | nil =>
      intro S _ _ _
      simp
    | cons l qs ih =>
      intro S hfl hsub hbd
      rw [List.flatten_cons, List.nodup_append] at hfl
      have hl_sub : Γ l ⊆ S := hsub l (by simp)
      have hqs_sub : ∀ l' ∈ qs, Γ l' ⊆ S \ Γ l := by
        intro l' hl' z hz
        rw [Finset.mem_sdiff]
        refine ⟨hsub l' (List.mem_cons_of_mem _ hl') hz, ?_⟩
        intro hz_l
        obtain ⟨i₁, hi₁, heq₁⟩ := Finset.mem_map.mp hz
        obtain ⟨i₂, hi₂, heq₂⟩ := Finset.mem_map.mp hz_l
        rw [List.mem_toFinset] at hi₁ hi₂
        have hi_eq : i₂ = i₁ := Fin.castAdd_injective n d (heq₂.trans heq₁.symm)
        exact hfl.2.2 i₂ hi₂ i₁ (List.mem_flatten_of_mem hl' hi₁) hi_eq
      have hqs_bd : ∀ l' ∈ qs,
          l'.length + 1 ≤ ∑ a ∈ Γ l', L.countP (fun μ => decide (a ∈ μ.support)) :=
        fun l' hl' => hbd l' (List.mem_cons_of_mem _ hl')
      have hS_eq : S = Γ l ∪ (S \ Γ l) := (Finset.union_sdiff_of_subset hl_sub).symm
      have hS_disj : Disjoint (Γ l) (S \ Γ l) := disjoint_sdiff_self_right
      rw [hS_eq, Finset.sum_union hS_disj]
      have h1 := hbd l (by simp)
      have h2 := ih (S \ Γ l) hfl.2.1 hqs_sub hqs_bd
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  exact hsum_disj p (phiFinset n d) hflat hΓ_sub hΓ_bound

/-- Lemma 4.5 (`\label{3_C_count}`, `keeler.tex` lines 1078–1081): if $\sigma \in S_n$ is a
product of $r$ disjoint cycles of lengths summing to $n$ and $d \ge 1$, then any cycle
factorization $L$ of $\sigma^{-1}$ using steps in $S_{n+d} \setminus S_n$ satisfies
$C(L) \ge n + r$. -/
theorem three_C_count {n d : ℕ} (_hd : 1 ≤ d) {σ : Equiv.Perm (Fin n)}
    {p : List (List (Fin n))} (hp : σ.IsCycleNotation p)
    (hsum : (p.map List.length).sum = n)
    {L : List (Equiv.Perm (Fin (n + d)))}
    (hprod : L.prod = embedPerm n d σ⁻¹)
    (hL : ∀ μ ∈ L, μ.IsCycle ∧ μ ∉ (embedPerm n d).range) :
    n + p.length ≤ factorPhiCount n d L := by
  have h := three_C_count_general hp hprod hL
  rwa [hp.card_support, hsum] at h

/-- Corollary 4.6 (`\label{3_optimal_people}`, `keeler.tex` lines 1114–1117): if $\sigma \in S_n$
is a product of $r$ disjoint cycles of lengths summing to $n$ and $d \ge 2$, then any 3-cycle
factorization $L$ of $\sigma^{-1}$ using steps in $S_{n+d} \setminus S_n$ takes at least
$(n + r) / 2$ steps (with $n + r \le 2 |L|$). -/
theorem three_optimal_people {n d : ℕ} (hd : 2 ≤ d) {σ : Equiv.Perm (Fin n)}
    {p : List (List (Fin n))} (hp : σ.IsCycleNotation p)
    (hsum : (p.map List.length).sum = n)
    {L : List (Equiv.Perm (Fin (n + d)))}
    (hprod : L.prod = embedPerm n d σ⁻¹)
    (hL : ∀ μ ∈ L, μ.IsThreeCycle ∧ μ ∉ (embedPerm n d).range) :
    n + p.length ≤ 2 * L.length ∧ (n + p.length) / 2 ≤ L.length := by
  have hlow : n + p.length ≤ factorPhiCount n d L :=
    three_C_count (by omega) hp hsum hprod fun μ hμ => ⟨(hL μ hμ).1.isCycle, (hL μ hμ).2⟩
  have hup : factorPhiCount n d L ≤ 2 * L.length := by
    clear hlow hprod hp hsum hd σ p
    induction L with
    | nil => simp [factorPhiCount]
    | cons μ Ls ih =>
      have hμ := card_support_inter_phi_le_two (hL μ (by simp)).1 (hL μ (by simp)).2
      have hLs := ih fun ν hν => hL ν (List.mem_cons_of_mem _ hν)
      rw [factorPhiCount, List.map_cons, List.sum_cons, ← factorPhiCount, List.length_cons]
      omega
  exact ⟨by omega, by omega⟩

end LowerBoundAndCountLemmas

section OptimalConstruction

private theorem formPerm_cons_mul_three {α : Type*} [DecidableEq α]
    {x u v : α} {rest : List α} (hnodup : (x :: u :: v :: rest).Nodup) :
    (x :: rest).formPerm * ([x, u, v] : List α).formPerm =
      (x :: u :: v :: rest).formPerm := by
  have hn_xrest : ([x] ++ rest).Nodup := by
    refine hnodup.sublist ?_
    exact List.Sublist.cons_cons x (List.Sublist.cons u (List.Sublist.cons v (List.Sublist.refl _)))
  have hrot1 : (x :: rest).formPerm = (rest ++ [x]).formPerm :=
    formPerm_append_comm (l₁ := [x]) (l₂ := rest) hn_xrest
  have hrot2 : (x :: u :: v :: rest).formPerm = (rest ++ [x, u, v]).formPerm :=
    formPerm_append_comm (l₁ := [x, u, v]) (l₂ := rest) hnodup
  have h1 : (rest ++ [x, u, v]).formPerm = (rest ++ [x, u]).formPerm * Equiv.swap u v := by
    have heq : rest ++ [x, u, v] = (rest ++ [x]) ++ [u, v] := by simp
    have heq2 : rest ++ [x, u] = (rest ++ [x]) ++ [u] := by simp
    rw [heq, heq2]
    exact List.formPerm_append_pair (rest ++ [x]) u v
  have h2 : (rest ++ [x, u]).formPerm = (rest ++ [x]).formPerm * Equiv.swap x u :=
    List.formPerm_append_pair rest x u
  rw [hrot1, hrot2, h1, h2, mul_assoc]
  simp [List.formPerm_cons_cons]

private theorem formPerm_three_mul_cons {α : Type*} [DecidableEq α]
    {x a₁ a₂ : α} {rest : List α} (hnodup : (x :: a₁ :: a₂ :: rest).Nodup) :
    ([x, a₁, a₂] : List α).formPerm * (x :: a₂ :: rest).formPerm =
      (a₁ :: a₂ :: rest).formPerm := by
  have hn_left : ([x, a₁] ++ [a₂]).Nodup := by
    refine hnodup.sublist ?_
    exact List.Sublist.cons_cons x
      (List.Sublist.cons_cons a₁ (List.Sublist.cons_cons a₂ (List.nil_sublist rest)))
  have hrot_left : ([x, a₁, a₂] : List α).formPerm = ([a₂, x, a₁] : List α).formPerm := by
    simpa using (formPerm_append_comm (l₁ := [x, a₁]) (l₂ := [a₂]) hn_left)
  have hn_right : ([x] ++ (a₂ :: rest)).Nodup := by
    refine hnodup.sublist ?_
    exact List.Sublist.cons_cons x (List.Sublist.cons a₁ (List.Sublist.refl _))
  have hrot_right : (x :: a₂ :: rest).formPerm = ((a₂ :: rest) ++ [x]).formPerm :=
    formPerm_append_comm (l₁ := [x]) (l₂ := a₂ :: rest) hn_right
  have hn_p : (a₂ :: ([x] ++ [a₁])).Nodup := by
    have hp : ([a₂, x, a₁] : List α) ~ [x, a₁, a₂] :=
      (List.Perm.swap x a₂ [a₁]).trans (List.Perm.cons x (List.Perm.swap a₁ a₂ []))
    exact hp.nodup_iff.mpr hn_left
  have hn_q : (a₂ :: (rest ++ [x])).Nodup :=
    List.perm_append_comm.nodup_iff.mpr hn_right
  have hcancel := formPerm_cancel_mid (a := a₂) (u := [x]) (p := [a₁]) (q := rest)
    (by simp) hn_p hn_q
  rw [hrot_left, hrot_right]
  simpa [List.formPerm_cons_cons, Equiv.swap_comm a₂ a₁] using hcancel

private theorem formPerm_even_pair_bridge {α : Type*} [DecidableEq α]
    {x b₁ b_last c₁ c_last : α} {mid₁ mid₂ : List α}
    (hnodup : (x :: ((b_last :: b₁ :: mid₁) ++ (c_last :: c₁ :: mid₂))).Nodup) :
    ([x, b_last, c_last] : List α).formPerm *
        (x :: b_last :: b₁ :: mid₁).formPerm *
        (x :: c_last :: c₁ :: mid₂).formPerm =
      ((b₁ :: mid₁) ++ [b_last]).formPerm * ((c₁ :: mid₂) ++ [c_last]).formPerm := by
  have hn_three : ([x, b_last] ++ [c_last]).Nodup := by
    refine hnodup.sublist ?_
    simp only [List.cons_append, List.nil_append]
    exact List.Sublist.cons_cons x (List.Sublist.cons_cons b_last
      ((List.Sublist.cons_cons c_last (List.nil_sublist (c₁ :: mid₂))).trans
        ((List.nil_sublist (b₁ :: mid₁)).append_right (c_last :: c₁ :: mid₂))))
  have hrot_three : ([x, b_last, c_last] : List α).formPerm =
      ([c_last, x, b_last] : List α).formPerm := by
    simpa using formPerm_append_comm (l₁ := [x, b_last]) (l₂ := [c_last]) hn_three
  have hstep1 : ([c_last, x, b_last] : List α).formPerm *
      (x :: b_last :: b₁ :: mid₁).formPerm =
      Equiv.swap c_last x * (b_last :: b₁ :: mid₁).formPerm := by
    simp only [List.formPerm_cons_cons, List.formPerm_singleton, mul_one, mul_assoc,
      Equiv.swap_mul_self_mul]
  have hdisj_cx : Equiv.Perm.Disjoint (Equiv.swap c_last x)
      (b_last :: b₁ :: mid₁).formPerm := by
    rw [List.nodup_cons] at hnodup
    have hx_not : x ∉ b_last :: b₁ :: mid₁ := fun hm =>
      hnodup.1 (List.mem_append_left _ hm)
    have hnd_rest := List.nodup_append.mp hnodup.2
    have hc_not : c_last ∉ b_last :: b₁ :: mid₁ := fun hm =>
      hnd_rest.2.2 c_last hm c_last (by simp) rfl
    intro z
    by_cases hz : z = c_last ∨ z = x
    · right
      rcases hz with rfl | rfl
      · exact List.formPerm_apply_of_notMem hc_not
      · exact List.formPerm_apply_of_notMem hx_not
    · left
      push Not at hz
      exact Equiv.swap_apply_of_ne_of_ne hz.1 hz.2
  have hn_b : ([b_last] ++ (b₁ :: mid₁)).Nodup :=
    (List.nodup_append.mp (List.nodup_cons.mp hnodup).2).1
  have hn_c : ([c_last] ++ (c₁ :: mid₂)).Nodup :=
    (List.nodup_append.mp (List.nodup_cons.mp hnodup).2).2.1
  have hrot_b : (b_last :: b₁ :: mid₁).formPerm = ((b₁ :: mid₁) ++ [b_last]).formPerm :=
    formPerm_append_comm (l₁ := [b_last]) (l₂ := b₁ :: mid₁) hn_b
  have hrot_c : (c_last :: c₁ :: mid₂).formPerm = ((c₁ :: mid₂) ++ [c_last]).formPerm :=
    formPerm_append_comm (l₁ := [c_last]) (l₂ := c₁ :: mid₂) hn_c
  rw [hrot_three, hstep1, hdisj_cx.commute.eq, List.formPerm_cons_cons x c_last,
    mul_assoc, ← mul_assoc (Equiv.swap c_last x), Equiv.swap_comm c_last x,
    Equiv.swap_mul_self, one_mul, hrot_b, hrot_c]

/-- Helper building $\prod_{\ell=2,\,\text{even}} (d_{\ell+1}\; d_\ell\; x)$ for an even-length
list `d` of elements in `Fin n` with outsider $x = \text{Fin.natAdd } n\; 0$. -/
@[expose]
def evenPairsThreeCycles (n : ℕ) : List (Fin n) → List (Equiv.Perm (Fin (n + 1)))
  | u :: v :: rest =>
      ([Fin.castAdd 1 v, Fin.castAdd 1 u, Fin.natAdd n 0] :
        List (Fin (n + 1))).formPerm :: evenPairsThreeCycles n rest
  | _ => []

private theorem single_threeCycle_props {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    let x := Fin.natAdd n 0
    let μ := ([Fin.castAdd 1 v, Fin.castAdd 1 u, x] : List (Fin (n + 1))).formPerm
    μ.IsThreeCycle ∧ μ ∉ (embedPerm n 1).range ∧
      μ = ([x, Fin.castAdd 1 u, Fin.castAdd 1 v] : List (Fin (n + 1))).formPerm⁻¹ ∧
      μ.support = {Fin.castAdd 1 u, Fin.castAdd 1 v, x} := by
  intro x μ
  have hx_ne : ∀ q : Fin n, Fin.castAdd 1 q ≠ x := by
    intro q h
    have hv := congrArg Fin.val h
    simp [x] at hv
    omega
  have hnd : ([Fin.castAdd 1 v, Fin.castAdd 1 u, x] : List (Fin (n + 1))).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Fin.castAdd_inj]
    exact ⟨⟨huv.symm, hx_ne v⟩, hx_ne u, ⟨not_false, List.nodup_nil⟩⟩
  have hsupp : μ.support = {Fin.castAdd 1 u, Fin.castAdd 1 v, x} := by
    rw [support_formPerm_eq_toFinset hnd (by simp)]
    ext z
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h3 : μ.IsThreeCycle := by
    simp only [μ, List.formPerm_cons_cons, List.formPerm_singleton, mul_one,
      Equiv.swap_comm (Fin.castAdd 1 v) (Fin.castAdd 1 u)]
    exact Equiv.Perm.isThreeCycle_swap_mul_swap_same
      ((Fin.castAdd_injective n 1).ne huv) (hx_ne u) (hx_ne v)
  have hout : μ ∉ (embedPerm n 1).range := by
    rw [notMem_range_embedPerm_iff]
    refine ⟨0, ?_⟩
    rw [← Equiv.Perm.mem_support, hsupp]
    simp [x]
  have hinv : μ = ([x, Fin.castAdd 1 u, Fin.castAdd 1 v] : List (Fin (n + 1))).formPerm⁻¹ := by
    rw [← formPerm_reverse_eq_inv]
    rfl
  exact ⟨h3, hout, hinv, hsupp⟩

private theorem evenPairsThreeCycles_props {n : ℕ} :
    ∀ {d : List (Fin n)}, d.Nodup → Even d.length →
      let x := Fin.natAdd n 0
      let L := evenPairsThreeCycles n d
      2 * L.length = d.length ∧
        L.prod = ((x :: d.map (Fin.castAdd 1)).formPerm)⁻¹ ∧
        (L.map Equiv.Perm.support).Nodup ∧
        (∀ μ ∈ L, μ.IsThreeCycle ∧ μ ∉ (embedPerm n 1).range ∧
          ∃ u ∈ d, ∃ v ∈ d, u ≠ v ∧
            μ.support = {Fin.castAdd 1 u, Fin.castAdd 1 v, x})
  | [], _, _ => ⟨by simp [evenPairsThreeCycles], by simp [evenPairsThreeCycles],
      by simp [evenPairsThreeCycles], by simp [evenPairsThreeCycles]⟩
  | [_], _, heven => by
    obtain ⟨k, hk⟩ := heven
    simp at hk
    omega
  | u :: v :: rest, hd_nodup, heven => by
    have hu_not : u ∉ v :: rest := (List.nodup_cons.mp hd_nodup).1
    have hv_rest : (v :: rest).Nodup := (List.nodup_cons.mp hd_nodup).2
    have hv_not : v ∉ rest := (List.nodup_cons.mp hv_rest).1
    have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hv_rest).2
    have huv : u ≠ v := fun h => hu_not (by simp [h])
    have heven_rest : Even rest.length := by
      obtain ⟨k, hk⟩ := heven
      simp only [List.length_cons] at hk
      exact ⟨k - 1, by omega⟩
    obtain ⟨hlen_r, hprod_r, hnd_r, hmem_r⟩ := evenPairsThreeCycles_props hrest_nodup heven_rest
    obtain ⟨h3_h, hout_h, hinv_h, hsupp_h⟩ := single_threeCycle_props (n := n) huv
    dsimp only [evenPairsThreeCycles]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · rw [List.prod_cons, hinv_h, hprod_r, ← mul_inv_rev]
      congr 1
      have hnd_lift :
          (Fin.natAdd n 0 :: Fin.castAdd 1 u :: Fin.castAdd 1 v ::
            rest.map (Fin.castAdd 1)).Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, ?_⟩
        · simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
          refine ⟨?_, ?_, ?_⟩
          · intro h; have hv' := congrArg Fin.val h; simp at hv'; omega
          · intro h; have hv' := congrArg Fin.val h; simp at hv'; omega
          · intro q _ h; have hv' := congrArg Fin.val h; simp at hv'; omega
        · simpa using hd_nodup.map (Fin.castAdd_injective n 1)
      simpa using formPerm_cons_mul_three hnd_lift
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd_r⟩
      intro hmem_map
      obtain ⟨μ, hμ, hEq⟩ := List.mem_map.mp hmem_map
      obtain ⟨_, _, u', hu', v', hv', _, hsupp_μ⟩ := hmem_r μ hμ
      have hu_in : Fin.castAdd 1 u ∈ μ.support := by
        rw [hEq, hsupp_h]
        simp
      rw [hsupp_μ] at hu_in
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castAdd_inj] at hu_in
      rcases hu_in with rfl | rfl | hx
      · exact hu_not (List.mem_cons_of_mem _ hu')
      · exact hu_not (List.mem_cons_of_mem _ hv')
      · have hv' := congrArg Fin.val hx; simp at hv'; omega
    · intro μ hμ
      rcases List.mem_cons.mp hμ with rfl | htail
      · exact ⟨h3_h, hout_h, u, by simp, v, by simp, huv, hsupp_h⟩
      · obtain ⟨h3', hout', u', hu', v', hv', hne', hs'⟩ := hmem_r μ htail
        exact ⟨h3', hout', u', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu'),
          v', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv'), hne', hs'⟩

/-- Construction $F(\tau_u)$ (`keeler.tex` line 1044): optimal 3-cycle factorization of the inverse
of an odd-length cycle `l` in $S_{n+1} \setminus S_n$ using $(|l| + 1) / 2$ steps. -/
@[expose]
def F_oddCycle (n : ℕ) : List (Fin n) → List (Equiv.Perm (Fin (n + 1)))
  | a₁ :: a₂ :: rest =>
      evenPairsThreeCycles n (a₂ :: rest) ++
        [([Fin.castAdd 1 a₂, Fin.castAdd 1 a₁, Fin.natAdd n 0] : List (Fin (n + 1))).formPerm]
  | _ => []

private theorem F_oddCycle_props {n : ℕ} {l : List (Fin n)}
    (hl_nodup : l.Nodup) (hodd : Odd l.length) (hlen : 3 ≤ l.length) :
    let x := Fin.natAdd n 0
    let L := F_oddCycle n l
    2 * L.length = l.length + 1 ∧
      L.prod = embedPerm n 1 l.formPerm⁻¹ ∧
      (L.map Equiv.Perm.support).Nodup ∧
      (∀ μ ∈ L, μ.IsThreeCycle ∧ μ ∉ (embedPerm n 1).range ∧
        ∃ u ∈ l, ∃ v ∈ l, u ≠ v ∧
          μ.support = {Fin.castAdd 1 u, Fin.castAdd 1 v, x}) := by
  rcases l with _ | ⟨a₁, _ | ⟨a₂, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · have ha₁_not : a₁ ∉ a₂ :: rest := (List.nodup_cons.mp hl_nodup).1
    have hd_nodup : (a₂ :: rest).Nodup := (List.nodup_cons.mp hl_nodup).2
    have ha₁₂ : a₁ ≠ a₂ := fun h => ha₁_not (by simp [h])
    have heven_d : Even (a₂ :: rest).length := by
      obtain ⟨k, hk⟩ := hodd
      simp only [List.length_cons] at hk ⊢
      exact ⟨k, by omega⟩
    obtain ⟨hlen_d, hprod_d, hnd_d, hmem_d⟩ := evenPairsThreeCycles_props hd_nodup heven_d
    obtain ⟨h3_last, hout_last, hinv_last, hsupp_last⟩ := single_threeCycle_props (n := n) ha₁₂
    dsimp only [F_oddCycle]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil] at hlen_d ⊢
      omega
    · rw [List.prod_append, List.prod_singleton, hprod_d, hinv_last, ← mul_inv_rev,
        map_inv, embedPerm_formPerm]
      congr 1
      have hnd_lift :
          (Fin.natAdd n 0 :: Fin.castAdd 1 a₁ :: Fin.castAdd 1 a₂ ::
            rest.map (Fin.castAdd 1)).Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, by simpa using hl_nodup.map (Fin.castAdd_injective n 1)⟩
        simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
        refine ⟨?_, ?_, ?_⟩
        · intro h; have hv := congrArg Fin.val h; simp at hv; omega
        · intro h; have hv := congrArg Fin.val h; simp at hv; omega
        · intro q _ h; have hv := congrArg Fin.val h; simp at hv; omega
      simpa using formPerm_three_mul_cons hnd_lift
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hnd_d, List.nodup_singleton _, ?_⟩
      intro S₁ hS₁ S₂ hS₂ heq
      rw [List.mem_singleton] at hS₂
      subst hS₂
      subst heq
      obtain ⟨μ, hμ, hEq⟩ := List.mem_map.mp hS₁
      obtain ⟨_, _, u, hu, v, hv, _, hs_μ⟩ := hmem_d μ hμ
      have ha₁_in : Fin.castAdd 1 a₁ ∈ μ.support := by
        rw [hEq, hsupp_last]
        simp
      rw [hs_μ] at ha₁_in
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castAdd_inj] at ha₁_in
      rcases ha₁_in with rfl | rfl | hx
      · exact ha₁_not hu
      · exact ha₁_not hv
      · have hv' := congrArg Fin.val hx; simp at hv'; omega
    · intro μ hμ
      rcases List.mem_append.mp hμ with h1 | h2
      · obtain ⟨h3', hout', u, hu, v, hv, hne, hs⟩ := hmem_d μ h1
        exact ⟨h3', hout', u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, hne, hs⟩
      · rw [List.mem_singleton] at h2
        subst h2
        exact ⟨h3_last, hout_last, a₁, by simp, a₂, by simp, ha₁₂, hsupp_last⟩

/-- Construction $G(\tau_v, \tau_w)$ (`keeler.tex` line 1040): optimal 3-cycle factorization of
the inverse of a pair of disjoint even-length cycles `l₁, l₂` in $S_{n+1} \setminus S_n$ using
$(|l_1| + |l_2| + 2) / 2$ steps. -/
@[expose]
def G_evenCyclePair (n : ℕ) (l₁ l₂ : List (Fin n)) : List (Equiv.Perm (Fin (n + 1))) :=
  match l₁, l₂ with
  | b₁ :: rest₁, c₁ :: rest₂ =>
      match rest₁.reverse, rest₂.reverse with
      | b_last :: rmid₁, c_last :: rmid₂ =>
          evenPairsThreeCycles n (c_last :: c₁ :: rmid₂.reverse) ++
            evenPairsThreeCycles n (b_last :: b₁ :: rmid₁.reverse) ++
            [([Fin.castAdd 1 c_last, Fin.castAdd 1 b_last, Fin.natAdd n 0] :
              List (Fin (n + 1))).formPerm]
      | _, _ => []
  | _, _ => []

private theorem exists_cons_mid_last {α : Type*} {l : List α} (hlen : 2 ≤ l.length) :
    ∃ (a₁ : α) (mid : List α) (a_last : α),
      l = a₁ :: (mid ++ [a_last]) ∧ (mid ++ [a_last]).reverse = a_last :: mid.reverse := by
  rcases l with _ | ⟨a₁, rest⟩
  · simp at hlen
  · rcases hrev : rest.reverse with _ | ⟨a_last, rmid⟩
    · have hr : rest = [] := List.reverse_eq_nil_iff.mp hrev
      subst hr
      simp at hlen
    · refine ⟨a₁, rmid.reverse, a_last, ?_, by simp⟩
      have h1 := congrArg List.reverse hrev
      simpa using h1

private theorem threeCycle_support_disjoint {n : ℕ}
    {μ₁ μ₂ : Equiv.Perm (Fin (n + 1))} (hEq : μ₂.support = μ₁.support)
    {u v u' v' : Fin n}
    (hs₁ : μ₁.support = {Fin.castAdd 1 u, Fin.castAdd 1 v, Fin.natAdd n 0})
    (hs₂ : μ₂.support = {Fin.castAdd 1 u', Fin.castAdd 1 v', Fin.natAdd n 0})
    (hnu' : u ≠ u') (hnv' : u ≠ v') : False := by
  have hu_in : Fin.castAdd 1 u ∈ μ₂.support := by
    rw [hEq, hs₁]
    simp
  rw [hs₂] at hu_in
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castAdd_inj] at hu_in
  rcases hu_in with rfl | rfl | hx
  · exact hnu' rfl
  · exact hnv' rfl
  · have hv'' := congrArg Fin.val hx
    simp at hv''
    omega

private theorem G_evenCyclePair_props {n : ℕ} {l₁ l₂ : List (Fin n)}
    (hnodup₁₂ : (l₁ ++ l₂).Nodup)
    (heven₁ : Even l₁.length) (hlen₁ : 2 ≤ l₁.length)
    (heven₂ : Even l₂.length) (hlen₂ : 2 ≤ l₂.length) :
    let x := Fin.natAdd n 0
    let L := G_evenCyclePair n l₁ l₂
    2 * L.length = l₁.length + l₂.length + 2 ∧
      L.prod = embedPerm n 1 (l₁.formPerm * l₂.formPerm)⁻¹ ∧
      (L.map Equiv.Perm.support).Nodup ∧
      (∀ μ ∈ L, μ.IsThreeCycle ∧ μ ∉ (embedPerm n 1).range ∧
        ∃ u ∈ l₁ ++ l₂, ∃ v ∈ l₁ ++ l₂, u ≠ v ∧
          μ.support = {Fin.castAdd 1 u, Fin.castAdd 1 v, x}) := by
  obtain ⟨b₁, mid₁, b_last, rfl, hrev₁⟩ := exists_cons_mid_last hlen₁
  obtain ⟨c₁, mid₂, c_last, rfl, hrev₂⟩ := exists_cons_mid_last hlen₂
  have hG_unfold :
      G_evenCyclePair n (b₁ :: (mid₁ ++ [b_last])) (c₁ :: (mid₂ ++ [c_last])) =
        evenPairsThreeCycles n (c_last :: c₁ :: mid₂) ++
          evenPairsThreeCycles n (b_last :: b₁ :: mid₁) ++
          [([Fin.castAdd 1 c_last, Fin.castAdd 1 b_last, Fin.natAdd n 0] :
            List (Fin (n + 1))).formPerm] := by
    simp [G_evenCyclePair]
  dsimp only
  rw [hG_unfold]
  rw [List.nodup_append] at hnodup₁₂
  obtain ⟨hl₁_nd, hl₂_nd, hdisj₁₂⟩ := hnodup₁₂
  have hd₁_perm : (b_last :: b₁ :: mid₁) ~ (b₁ :: (mid₁ ++ [b_last])) := by
    simpa [List.cons_append] using
      (List.perm_append_comm (l₁ := [b_last]) (l₂ := b₁ :: mid₁))
  have hd₂_perm : (c_last :: c₁ :: mid₂) ~ (c₁ :: (mid₂ ++ [c_last])) := by
    simpa [List.cons_append] using
      (List.perm_append_comm (l₁ := [c_last]) (l₂ := c₁ :: mid₂))
  have hd₁_nd : (b_last :: b₁ :: mid₁).Nodup := hd₁_perm.nodup_iff.mpr hl₁_nd
  have hd₂_nd : (c_last :: c₁ :: mid₂).Nodup := hd₂_perm.nodup_iff.mpr hl₂_nd
  have hd₁_even : Even (b_last :: b₁ :: mid₁).length := by
    rwa [hd₁_perm.length_eq]
  have hd₂_even : Even (c_last :: c₁ :: mid₂).length := by
    rwa [hd₂_perm.length_eq]
  have hbc_ne : b_last ≠ c_last := hdisj₁₂ b_last (by simp) c_last (by simp)
  obtain ⟨hlen_c, hprod_c, hnd_c, hmem_c⟩ := evenPairsThreeCycles_props hd₂_nd hd₂_even
  obtain ⟨hlen_b, hprod_b, hnd_b, hmem_b⟩ := evenPairsThreeCycles_props hd₁_nd hd₁_even
  obtain ⟨h3_last, hout_last, hinv_last, hsupp_last⟩ := single_threeCycle_props (n := n) hbc_ne
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    rw [hd₁_perm.length_eq] at hlen_b
    rw [hd₂_perm.length_eq] at hlen_c
    omega
  · rw [List.prod_append, List.prod_append, List.prod_singleton, hprod_c, hprod_b, hinv_last,
      ← mul_inv_rev, ← mul_inv_rev, map_inv, map_mul, embedPerm_formPerm, embedPerm_formPerm]
    congr 1
    have hnd_all :
        (Fin.natAdd n 0 ::
          ((Fin.castAdd 1 b_last :: Fin.castAdd 1 b₁ :: mid₁.map (Fin.castAdd 1)) ++
            (Fin.castAdd 1 c_last :: Fin.castAdd 1 c₁ :: mid₂.map (Fin.castAdd 1)))).Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        simp only [List.mem_append, List.mem_cons, List.mem_map] at hmem
        rcases hmem with (h | h | ⟨q, _, h⟩) | (h | h | ⟨q, _, h⟩)
        · have hv := congrArg Fin.val h; simp at hv; omega
        · have hv := congrArg Fin.val h; simp at hv; omega
        · have hv := congrArg Fin.val h; simp at hv; omega
        · have hv := congrArg Fin.val h; simp at hv; omega
        · have hv := congrArg Fin.val h; simp at hv; omega
        · have hv := congrArg Fin.val h; simp at hv; omega
      · have hp_both :
            ((b_last :: b₁ :: mid₁) ++ (c_last :: c₁ :: mid₂)) ~
              ((b₁ :: (mid₁ ++ [b_last])) ++ (c₁ :: (mid₂ ++ [c_last]))) :=
          hd₁_perm.append hd₂_perm
        have hnd_both : ((b_last :: b₁ :: mid₁) ++ (c_last :: c₁ :: mid₂)).Nodup :=
          hp_both.nodup_iff.mpr (List.nodup_append.mpr ⟨hl₁_nd, hl₂_nd, hdisj₁₂⟩)
        simpa using hnd_both.map (Fin.castAdd_injective n 1)
    have hbridge := formPerm_even_pair_bridge hnd_all
    simpa [mul_assoc, List.cons_append] using hbridge
  · rw [List.map_append, List.map_append, List.map_singleton, List.nodup_append, List.nodup_append]
    refine ⟨⟨hnd_c, hnd_b, ?_⟩, List.nodup_singleton _, ?_⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      subst heq
      obtain ⟨μ₁, hμ₁, rfl⟩ := List.mem_map.mp hS₁
      obtain ⟨μ₂, hμ₂, hEq⟩ := List.mem_map.mp hS₂
      obtain ⟨_, _, u, hu, v, _, _, hs₁⟩ := hmem_c μ₁ hμ₁
      obtain ⟨_, _, u', hu', v', hv', _, hs₂⟩ := hmem_b μ₂ hμ₂
      exact threeCycle_support_disjoint hEq hs₁ hs₂
        (fun h => hdisj₁₂ u (h ▸ hd₁_perm.subset hu') u (hd₂_perm.subset hu) rfl)
        (fun h => hdisj₁₂ u (h ▸ hd₁_perm.subset hv') u (hd₂_perm.subset hu) rfl)
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [List.mem_singleton] at hS₂
      subst hS₂
      subst heq
      rcases List.mem_append.mp hS₁ with hSc | hSb
      · obtain ⟨μ, hμ, hEq⟩ := List.mem_map.mp hSc
        obtain ⟨_, _, u, hu, v, hv, _, hs⟩ := hmem_c μ hμ
        have hb_in : Fin.castAdd 1 b_last ∈ μ.support := by
          rw [hEq, hsupp_last]
          simp
        rw [hs] at hb_in
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castAdd_inj] at hb_in
        rcases hb_in with rfl | rfl | hx
        · exact hdisj₁₂ b_last (by simp) b_last (hd₂_perm.subset hu) rfl
        · exact hdisj₁₂ b_last (by simp) b_last (hd₂_perm.subset hv) rfl
        · have hv'' := congrArg Fin.val hx; simp at hv''; omega
      · obtain ⟨μ, hμ, hEq⟩ := List.mem_map.mp hSb
        obtain ⟨_, _, u, hu, v, hv, _, hs⟩ := hmem_b μ hμ
        have hc_in : Fin.castAdd 1 c_last ∈ μ.support := by
          rw [hEq, hsupp_last]
          simp
        rw [hs] at hc_in
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castAdd_inj] at hc_in
        rcases hc_in with rfl | rfl | hx
        · exact hdisj₁₂ c_last (hd₁_perm.subset hu) c_last (by simp) rfl
        · exact hdisj₁₂ c_last (hd₁_perm.subset hv) c_last (by simp) rfl
        · have hv'' := congrArg Fin.val hx; simp at hv''; omega
  · intro μ hμ
    rcases List.mem_append.mp hμ with hcb | hlast
    · rcases List.mem_append.mp hcb with hc | hb
      · obtain ⟨h3', hout', u, hu, v, hv, hne, hs⟩ := hmem_c μ hc
        exact ⟨h3', hout', u, List.mem_append_right _ (hd₂_perm.subset hu),
          v, List.mem_append_right _ (hd₂_perm.subset hv), hne, hs⟩
      · obtain ⟨h3', hout', u, hu, v, hv, hne, hs⟩ := hmem_b μ hb
        exact ⟨h3', hout', u, List.mem_append_left _ (hd₁_perm.subset hu),
          v, List.mem_append_left _ (hd₁_perm.subset hv), hne, hs⟩
    · rw [List.mem_singleton] at hlast
      subst hlast
      exact ⟨h3_last, hout_last, b_last, List.mem_append_left _ (by simp),
        c_last, List.mem_append_right _ (by simp), hbc_ne, hsupp_last⟩

private def optimalOddCyclesList (n : ℕ) :
    List (List (Fin n)) → List (Equiv.Perm (Fin (n + 1)))
  | [] => []
  | l :: ls => optimalOddCyclesList n ls ++ F_oddCycle n l

private theorem optimalOddCyclesList_props {n : ℕ} :
    ∀ {odds : List (List (Fin n))},
      odds.flatten.Nodup →
      (∀ l ∈ odds, Odd l.length ∧ 3 ≤ l.length) →
      let x := Fin.natAdd n 0
      let L := optimalOddCyclesList n odds
      2 * L.length = (odds.map List.length).sum + odds.length ∧
        L.prod = embedPerm n 1 (odds.map List.formPerm).prod⁻¹ ∧
        (L.map Equiv.Perm.support).Nodup ∧
        (∀ μ ∈ L, μ.IsThreeCycle ∧ μ ∉ (embedPerm n 1).range ∧
          ∃ u ∈ odds.flatten, ∃ v ∈ odds.flatten, u ≠ v ∧
            μ.support = {Fin.castAdd 1 u, Fin.castAdd 1 v, x})
  | [], _, _ => ⟨by simp [optimalOddCyclesList], by simp [optimalOddCyclesList],
      by simp [optimalOddCyclesList], by simp [optimalOddCyclesList]⟩
  | l :: ls, hflat, hall => by
    rw [List.flatten_cons, List.nodup_append] at hflat
    have hl := hall l (by simp)
    have hls : ∀ l' ∈ ls, Odd l'.length ∧ 3 ≤ l'.length :=
      fun l' hl' => hall l' (List.mem_cons_of_mem _ hl')
    obtain ⟨hlen_t, hprod_t, hnd_t, hmem_t⟩ := optimalOddCyclesList_props hflat.2.1 hls
    obtain ⟨hlen_h, hprod_h, hnd_h, hmem_h⟩ := F_oddCycle_props hflat.1 hl.1 hl.2
    dsimp only [optimalOddCyclesList]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.map_cons, List.sum_cons, List.length_cons]
      omega
    · rw [List.prod_append, hprod_t, hprod_h, ← map_mul, List.map_cons, List.prod_cons,
        mul_inv_rev]
    · rw [List.map_append, List.nodup_append]
      refine ⟨hnd_t, hnd_h, ?_⟩
      intro S₁ hS₁ S₂ hS₂ heq
      subst heq
      obtain ⟨μ₁, hμ₁, rfl⟩ := List.mem_map.mp hS₁
      obtain ⟨μ₂, hμ₂, hEq⟩ := List.mem_map.mp hS₂
      obtain ⟨_, _, u, hu, v, _, _, hs₁⟩ := hmem_t μ₁ hμ₁
      obtain ⟨_, _, u', hu', v', hv', _, hs₂⟩ := hmem_h μ₂ hμ₂
      exact threeCycle_support_disjoint hEq hs₁ hs₂
        (fun h => hflat.2.2 u (h ▸ hu') u hu rfl)
        (fun h => hflat.2.2 u (h ▸ hv') u hu rfl)
    · intro μ hμ
      rcases List.mem_append.mp hμ with h1 | h2
      · obtain ⟨h3', hout', u, hu, v, hv, hne, hs⟩ := hmem_t μ h1
        exact ⟨h3', hout', u, by simp [hu], v, by simp [hv], hne, hs⟩
      · obtain ⟨h3', hout', u, hu, v, hv, hne, hs⟩ := hmem_h μ h2
        exact ⟨h3', hout', u, by simp [hu], v, by simp [hv], hne, hs⟩

private def optimalEvenPairsList (n : ℕ) :
    List (List (Fin n)) → List (Equiv.Perm (Fin (n + 1)))
  | l₁ :: l₂ :: rest => optimalEvenPairsList n rest ++ G_evenCyclePair n l₁ l₂
  | _ => []

private theorem optimalEvenPairsList_props {n : ℕ} :
    ∀ {evens : List (List (Fin n))},
      evens.flatten.Nodup →
      Even evens.length →
      (∀ l ∈ evens, Even l.length ∧ 2 ≤ l.length) →
      let x := Fin.natAdd n 0
      let L := optimalEvenPairsList n evens
      2 * L.length = (evens.map List.length).sum + evens.length ∧
        L.prod = embedPerm n 1 (evens.map List.formPerm).prod⁻¹ ∧
        (L.map Equiv.Perm.support).Nodup ∧
        (∀ μ ∈ L, μ.IsThreeCycle ∧ μ ∉ (embedPerm n 1).range ∧
          ∃ u ∈ evens.flatten, ∃ v ∈ evens.flatten, u ≠ v ∧
            μ.support = {Fin.castAdd 1 u, Fin.castAdd 1 v, x})
  | [], _, _, _ => ⟨by simp [optimalEvenPairsList], by simp [optimalEvenPairsList],
      by simp [optimalEvenPairsList], by simp [optimalEvenPairsList]⟩
  | [_], _, heven, _ => by
    obtain ⟨k, hk⟩ := heven
    simp at hk
    omega
  | l₁ :: l₂ :: rest, hflat, heven, hall => by
    have hflat_split : ((l₁ ++ l₂) ++ rest.flatten).Nodup := by
      simpa [List.flatten_cons, List.append_assoc] using hflat
    rw [List.nodup_append] at hflat_split
    have hl₁ := hall l₁ (by simp)
    have hl₂ := hall l₂ (by simp)
    have hrest_all : ∀ l ∈ rest, Even l.length ∧ 2 ≤ l.length :=
      fun l hl => hall l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))
    have heven_rest : Even rest.length := by
      obtain ⟨k, hk⟩ := heven
      simp only [List.length_cons] at hk
      exact ⟨k - 1, by omega⟩
    obtain ⟨hlen_t, hprod_t, hnd_t, hmem_t⟩ :=
      optimalEvenPairsList_props hflat_split.2.1 heven_rest hrest_all
    obtain ⟨hlen_h, hprod_h, hnd_h, hmem_h⟩ :=
      G_evenCyclePair_props hflat_split.1 hl₁.1 hl₁.2 hl₂.1 hl₂.2
    dsimp only [optimalEvenPairsList]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.map_cons, List.sum_cons, List.length_cons]
      omega
    · rw [List.prod_append, hprod_t, hprod_h, ← map_mul, List.map_cons, List.map_cons,
        List.prod_cons, List.prod_cons, ← mul_assoc]
      congr 1
    · rw [List.map_append, List.nodup_append]
      refine ⟨hnd_t, hnd_h, ?_⟩
      intro S₁ hS₁ S₂ hS₂ heq
      subst heq
      obtain ⟨μ₁, hμ₁, rfl⟩ := List.mem_map.mp hS₁
      obtain ⟨μ₂, hμ₂, hEq⟩ := List.mem_map.mp hS₂
      obtain ⟨_, _, u, hu, v, _, _, hs₁⟩ := hmem_t μ₁ hμ₁
      obtain ⟨_, _, u', hu', v', hv', _, hs₂⟩ := hmem_h μ₂ hμ₂
      exact threeCycle_support_disjoint hEq hs₁ hs₂
        (fun h => hflat_split.2.2 u (h ▸ hu') u hu rfl)
        (fun h => hflat_split.2.2 u (h ▸ hv') u hu rfl)
    · intro μ hμ
      rcases List.mem_append.mp hμ with h1 | h2
      · obtain ⟨h3', hout', u, hu, v, hv, hne, hs⟩ := hmem_t μ h1
        exact ⟨h3', hout', u, by simp [hu], v, by simp [hv], hne, hs⟩
      · obtain ⟨h3', hout', u, hu, v, hv, hne, hs⟩ := hmem_h μ h2
        have hu'' : u ∈ (l₁ :: l₂ :: rest).flatten := by
          rcases List.mem_append.mp hu with ha | hb
          · simp [ha]
          · simp [hb]
        have hv'' : v ∈ (l₁ :: l₂ :: rest).flatten := by
          rcases List.mem_append.mp hv with ha | hb
          · simp [ha]
          · simp [hb]
        exact ⟨h3', hout', u, hu'', v, hv'', hne, hs⟩

/-- Remark 4.3 (`\label{m_less_than_n}`, `keeler.tex` lines 1022–1025) and general-support form
of Theorem 4.4 (`\label{3_machine_optimal}`): for any $\sigma \in A_n$ with disjoint cycle
notation `p` of total moved support $\ell = |\mathrm{supp}(\sigma)| \le n$, $\sigma^{-1}$
can be written as a product of $(\ell + |p|) / 2$ 3-cycles in $S_{n+1} \setminus S_n$ with
pairwise distinct 3-element supports, and any 3-cycle factorization of $\sigma^{-1}$ using steps
in $S_{n+1} \setminus S_n$ has at least $(\ell + |p|) / 2$ steps. -/
theorem three_machine_optimal_general_support {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ alternatingGroup (Fin n))
    {p : List (List (Fin n))} (hp : σ.IsCycleNotation p) :
    (∃ L : List (Equiv.Perm (Fin (n + 1))),
      L.prod = embedPerm n 1 σ⁻¹ ∧
        2 * L.length = σ.support.card + p.length ∧
        L.length = (σ.support.card + p.length) / 2 ∧
        (L.map Equiv.Perm.support).Nodup ∧
        (∀ μ ∈ L, μ.IsThreeCycle ∧ μ ∉ (embedPerm n 1).range)) ∧
      (∀ L' : List (Equiv.Perm (Fin (n + 1))),
        L'.prod = embedPerm n 1 σ⁻¹ →
        (∀ μ ∈ L', μ.IsThreeCycle ∧ μ ∉ (embedPerm n 1).range) →
        (σ.support.card + p.length) / 2 ≤ L'.length) := by
  refine ⟨?_, ?_⟩
  · let odds := p.filter (fun l => l.length % 2 == 1)
    let evens := p.filter (fun l => !(l.length % 2 == 1))
    have hperm_oe : p ~ (odds ++ evens) := by
      simpa [odds, evens] using
        (List.filter_append_perm (fun l : List (Fin n) => l.length % 2 == 1) p).symm
    have hcomm_p : (p.map List.formPerm).Pairwise Commute :=
      hp.pairwise_disjoint.imp fun hd => hd.commute
    have hprod_oe : σ = (odds.map List.formPerm).prod * (evens.map List.formPerm).prod := by
      rw [← hp.prod_map_formPerm,
        (hperm_oe.map List.formPerm).prod_eq' hcomm_p,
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
      have hsign_σ : σ.sign = 1 := Equiv.Perm.mem_alternatingGroup.mp hσ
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
    obtain ⟨hlen_o, hprod_o, hnd_o, hmem_o⟩ :=
      optimalOddCyclesList_props hflat_oe.1 hodds_props
    obtain ⟨hlen_e, hprod_e, hnd_e, hmem_e⟩ :=
      optimalEvenPairsList_props hflat_oe.2.1 hevens_len_even hevens_props
    have hsum_eq :
        (p.map List.length).sum = (odds.map List.length).sum + (evens.map List.length).sum := by
      rw [(hperm_oe.map List.length).sum_eq, List.map_append, List.sum_append]
    have hlen_p : p.length = odds.length + evens.length := by
      rw [hperm_oe.length_eq, List.length_append]
    have h2L : 2 * (optimalEvenPairsList n evens ++ optimalOddCyclesList n odds).length =
        σ.support.card + p.length := by
      rw [List.length_append, hp.card_support, hsum_eq, hlen_p]
      omega
    refine ⟨optimalEvenPairsList n evens ++ optimalOddCyclesList n odds, ?_, h2L,
      by omega, ?_, ?_⟩
    · rw [List.prod_append, hprod_e, hprod_o, ← map_mul, ← mul_inv_rev, ← hprod_oe]
    · rw [List.map_append, List.nodup_append]
      refine ⟨hnd_e, hnd_o, ?_⟩
      intro S₁ hS₁ S₂ hS₂ heq
      subst heq
      obtain ⟨μ₁, hμ₁, rfl⟩ := List.mem_map.mp hS₁
      obtain ⟨μ₂, hμ₂, hEq⟩ := List.mem_map.mp hS₂
      obtain ⟨_, _, u, hu, v, _, _, hs₁⟩ := hmem_e μ₁ hμ₁
      obtain ⟨_, _, u', hu', v', hv', _, hs₂⟩ := hmem_o μ₂ hμ₂
      exact threeCycle_support_disjoint hEq hs₁ hs₂
        (fun h => hflat_oe.2.2 u (h ▸ hu') u hu rfl)
        (fun h => hflat_oe.2.2 u (h ▸ hv') u hu rfl)
    · intro μ hμ
      rcases List.mem_append.mp hμ with he | ho
      · exact ⟨(hmem_e μ he).1, (hmem_e μ he).2.1⟩
      · exact ⟨(hmem_o μ ho).1, (hmem_o μ ho).2.1⟩
  · intro L' hprod' hL'
    have hlow := three_C_count_general hp hprod'
      fun μ hμ => ⟨(hL' μ hμ).1.isCycle, (hL' μ hμ).2⟩
    have hcnt := (three_machine_count hL').1
    omega

/-- Theorem 4.4 (`\label{3_machine_optimal}`, `keeler.tex` lines 1028–1032): let $\sigma \in A_n$
be a product of $r$ disjoint cycles of lengths $\ge 2$ summing to $n$. Then $\sigma^{-1}$ can be
written as a product of $(n + r) / 2$ 3-cycles in $S_{n+1} \setminus S_n$ (each containing the
outsider $x$ and having pairwise distinct supports), and any construction of $\sigma^{-1}$ from
3-cycles in $S_{n+1} \setminus S_n$ requires at least $(n + r) / 2$ steps. -/
theorem three_machine_optimal {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ alternatingGroup (Fin n))
    {p : List (List (Fin n))} (hp : σ.IsCycleNotation p)
    (hsum : (p.map List.length).sum = n) :
    (∃ L : List (Equiv.Perm (Fin (n + 1))),
      L.prod = embedPerm n 1 σ⁻¹ ∧
        2 * L.length = n + p.length ∧
        L.length = (n + p.length) / 2 ∧
        (L.map Equiv.Perm.support).Nodup ∧
        (∀ μ ∈ L, μ.IsThreeCycle ∧ μ ∉ (embedPerm n 1).range)) ∧
      (∀ L' : List (Equiv.Perm (Fin (n + 1))),
        L'.prod = embedPerm n 1 σ⁻¹ →
        (∀ μ ∈ L', μ.IsThreeCycle ∧ μ ∉ (embedPerm n 1).range) →
        (n + p.length) / 2 ≤ L'.length) := by
  have hcard : σ.support.card = n := by rw [hp.card_support, hsum]
  simpa [hcard] using three_machine_optimal_general_support hσ hp

/-- Repaired Theorem 1.3 (`\label{optimal}`, `keeler.tex` lines 471–475; restated with $\sigma \in
A_n$ in Theorem 4.4, `\label{3_machine_optimal}`): for any even permutation $\sigma \in A_n$
decomposed into $r$ disjoint cycles of lengths $\ge 2$ summing to $n$, $\sigma^{-1}$ has a
factorization of length $(n + r) / 2$ into distinct-support 3-cycles using outsider $x$ in
$S_{n+1} \setminus S_n$, and every outsider-using 3-cycle factorization of $\sigma^{-1}$ has at
least $(n + r) / 2$ steps. -/
theorem optimal_three_machine {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ alternatingGroup (Fin n))
    {p : List (List (Fin n))} (hp : σ.IsCycleNotation p)
    (hsum : (p.map List.length).sum = n) :
    (∃ L : List (Equiv.Perm (Fin (n + 1))),
      L.prod = embedPerm n 1 σ⁻¹ ∧
        L.length = (n + p.length) / 2 ∧
        (L.map Equiv.Perm.support).Nodup ∧
        (∀ μ ∈ L, μ.IsThreeCycle ∧ μ ∉ (embedPerm n 1).range)) ∧
      (∀ L' : List (Equiv.Perm (Fin (n + 1))),
        L'.prod = embedPerm n 1 σ⁻¹ →
        (∀ μ ∈ L', μ.IsThreeCycle ∧ μ ∉ (embedPerm n 1).range) →
        (n + p.length) / 2 ≤ L'.length) := by
  obtain ⟨⟨L, hpL, _, hlL, hndL, hmL⟩, hopt⟩ := three_machine_optimal hσ hp hsum
  exact ⟨⟨L, hpL, hlL, hndL, hmL⟩, hopt⟩

/-- Repaired Equation (6.1) (`keeler.tex` line 1425, Future Directions): on `Fin 4` ($n = 3$,
outsider $x_1 = 3$), the 3-cycle $(0\; 1\; 2)$ factors both optimally into two distinct-triangle
3-cycles $(0\; 1\; 3)(1\; 2\; 3)$ and into all three outsider-triangles as
$(0\; 2\; 3)(1\; 2\; 3)(1\; 0\; 3)$ (repairing the inverted factor orientations in eq. (6.1)). -/
theorem example_eq_6_1_triangle_three_cycles :
    ([0, 1, 2] : List (Fin 4)).formPerm =
      ([0, 1, 3] : List (Fin 4)).formPerm * ([1, 2, 3] : List (Fin 4)).formPerm ∧
    ([0, 1, 2] : List (Fin 4)).formPerm =
      ([0, 2, 3] : List (Fin 4)).formPerm *
        ([1, 2, 3] : List (Fin 4)).formPerm *
        ([1, 0, 3] : List (Fin 4)).formPerm := by
  decide

/-- Concrete non-vacuity witness for `three_machine_optimal` / `optimal_three_machine` on `Fin 7`:
$\sigma = (0\; 1\; 2)(3\; 4)(5\; 6) \in A_7$ ($n = 7, r = 3$) is inverted in $(7 + 3) / 2 = 5$
3-cycles in $S_8 \setminus S_7$, and no outsider-using 3-cycle factorization uses fewer than `5`
steps. -/
theorem witness_three_machine_optimal :
    let p : List (List (Fin 7)) := [[0, 1, 2], [3, 4], [5, 6]]
    let σ : Equiv.Perm (Fin 7) := (p.map List.formPerm).prod
    σ ∈ alternatingGroup (Fin 7) ∧
      σ.IsCycleNotation p ∧
      (∃ L : List (Equiv.Perm (Fin 8)),
        L.prod = embedPerm 7 1 σ⁻¹ ∧
          L.length = 5 ∧
          (L.map Equiv.Perm.support).Nodup ∧
          ∀ μ ∈ L, μ.IsThreeCycle ∧ μ ∉ (embedPerm 7 1).range) ∧
      (∀ L' : List (Equiv.Perm (Fin 8)),
        L'.prod = embedPerm 7 1 σ⁻¹ →
        (∀ μ ∈ L', μ.IsThreeCycle ∧ μ ∉ (embedPerm 7 1).range) →
        5 ≤ L'.length) := by
  dsimp only
  let p : List (List (Fin 7)) := [[0, 1, 2], [3, 4], [5, 6]]
  let σ : Equiv.Perm (Fin 7) := (p.map List.formPerm).prod
  have hσ : σ ∈ alternatingGroup (Fin 7) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  have hp : σ.IsCycleNotation p :=
    { two_le_length := by decide
      nodup_flatten := by decide
      prod_map_formPerm := rfl }
  have hsum : (p.map List.length).sum = 7 := by decide
  obtain ⟨hex, hopt⟩ := optimal_three_machine hσ hp hsum
  have hlen5 : (7 + p.length) / 2 = 5 := by decide
  rw [hlen5] at hex hopt
  exact ⟨hσ, hp, hex, hopt⟩

end OptimalConstruction

end Papers.arxiv_2311_18080

end
