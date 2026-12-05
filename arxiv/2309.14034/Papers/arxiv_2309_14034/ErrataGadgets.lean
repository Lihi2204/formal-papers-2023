module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Disser, Nils Mosis, "A unified worst
   case for classical simplex and policy iteration pivot rules", arXiv:2309.14034 (v1),
   https://arxiv.org/abs/2309.14034. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14034.DantzigMDP

/-!
# Canonical Gadget Policies and Projection Helpers for the `pr conditions` Counterexample

This module provides the `blandMDP` gadget policies (`powTwoSubOnePolicy`, `sigmaPolicy`,
`sigmaPrimePolicy`), their exact values and Bland pivot transitions, and the `dantzigMDP`
projection invariants (`ProjectsTo`) used in `Errata.lean` to build the `9 * n - 3`-switch
counterexample to the literal wording of Lemma `pr conditions`.

## Main declarations

* Edge wrappers: `enterNSE`, `skipNSE`, `stayNSE`, `leaveNSE`, `enterNSE_ne_skipNSE`,
  `stayNSE_ne_leaveNSE`, `aNSE_ne_bNSE`.
* Policies & Bland transitions: `powTwoSubOnePolicy`, `sigmaPolicy`, `sigmaPrimePolicy`,
  `stepVal`, `policyValue_powTwo`, `policyValue_sigma`, `policyValue_sigmaPrime`,
  `stepVal_skip_neg`, `blandStep_pi0`, `blandStep_powTwo`, `blandStep_sigma`,
  `blandStep_powTwo_full`.
* Dantzig projection helpers: `ProjectsTo`, `projectsTo_twin`, `projectsTo_applySwitch_x`,
  `projectsTo_isWeakUnichain`, `projectsTo_policyValue`, `projectsTo_rc_xToY`,
  `projectsTo_rc_baseToX`, `projectsTo_isImp_xToBase_iff`, `not_twin_of_two_x_y`.

## Source correspondence

* `main_arXiv.tex`: supporting constructions for analyzing
  Lemma `\label{pr conditions}` (lines 1747–1772 of `arXiv:2309.14034v1`).

## Formalization Notes

None (helper constructions for `Errata.lean`).
-/

public section

namespace Papers.arxiv_2309_14034

/-! ### Part 1: Canonical Policies `π_{2^k - 1}`, `σ_k`, `σ'_k`, Values, and Bland Steps -/

section BlandGadgetPolicies

/-- `enter(i)` edge in `BlandNonSinkEdge n hn`. -/
def enterNSE {n : ℕ} (hn : 1 ≤ n) (i : Fin n) : BlandNonSinkEdge n hn :=
  BlandNonSinkEdge.mkEdge (by simp) (enter_mem_agentEdges (hn := hn) i)

/-- `skip(i)` edge in `BlandNonSinkEdge n hn`. -/
def skipNSE {n : ℕ} (hn : 1 ≤ n) (i : Fin n) : BlandNonSinkEdge n hn :=
  BlandNonSinkEdge.mkEdge (by simp) (skip_mem_agentEdges (hn := hn) i)

/-- `stay(i)` edge in `BlandNonSinkEdge n hn`. -/
def stayNSE {n : ℕ} (hn : 1 ≤ n) (i : Fin n) : BlandNonSinkEdge n hn :=
  BlandNonSinkEdge.mkEdge (by simp) (stay_mem_agentEdges (hn := hn) i)

/-- `leave(i)` edge in `BlandNonSinkEdge n hn`. -/
def leaveNSE {n : ℕ} (hn : 1 ≤ n) (i : Fin n) : BlandNonSinkEdge n hn :=
  BlandNonSinkEdge.mkEdge (by simp) (leave_mem_agentEdges (hn := hn) i)

@[simp] theorem enterNSE_src {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (enterNSE hn i).src = .a i := by simp [enterNSE]
@[simp] theorem enterNSE_dst {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (enterNSE hn i).dst = .b i := by simp [enterNSE]
@[simp] theorem skipNSE_src {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (skipNSE hn i).src = .a i := by simp [skipNSE]
@[simp] theorem skipNSE_dst {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (skipNSE hn i).dst = aNext i := by simp [skipNSE]
@[simp] theorem stayNSE_src {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (stayNSE hn i).src = .b i := by simp [stayNSE]
@[simp] theorem stayNSE_dst {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (stayNSE hn i).dst = bNext i := by simp [stayNSE]
@[simp] theorem leaveNSE_src {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (leaveNSE hn i).src = .b i := by simp [leaveNSE]
@[simp] theorem leaveNSE_dst {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (leaveNSE hn i).dst = aNext i := by simp [leaveNSE]

theorem enterNSE_ne_skipNSE {n : ℕ} {hn : 1 ≤ n} (i j : Fin n) :
    enterNSE hn i ≠ skipNSE hn j := fun h ↦
  (aNext_ne_b j i).symm (by simpa using congrArg BlandNonSinkEdge.dst h)

theorem stayNSE_ne_leaveNSE {n : ℕ} {hn : 1 ≤ n} (i j : Fin n) :
    stayNSE hn i ≠ leaveNSE hn j := fun h ↦ by
  have hij : i = j := BlandVertex.b.inj (by simpa using congrArg BlandNonSinkEdge.src h)
  subst hij; exact (aNext_ne_bNext i).symm (by simpa using congrArg BlandNonSinkEdge.dst h)

theorem aNSE_ne_bNSE {n : ℕ} {hn : 1 ≤ n} (e₁ e₂ : BlandNonSinkEdge n hn)
    {i j : Fin n} (h1 : e₁.src = .a i) (h2 : e₂.src = .b j) : e₁ ≠ e₂ := fun h ↦ by
  have hs := congrArg BlandNonSinkEdge.src h; rw [h1, h2] at hs; cases hs

private lemma bitOf_two_pow_sub_one (k j : ℕ) : bitOf (2 ^ k - 1) j = decide (j < k) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [show 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 by rw [pow_succ']; omega]
    cases j with | zero => simp | succ j => rw [bitOf_two_mul_add_one_succ, ih j]; simp

private lemma msb_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) : msb (2 ^ k - 1) = k - 1 := by
  have h2 : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
  refine Nat.le_antisymm ?_ ?_
  · have hlt : 2 ^ msb (2 ^ k - 1) < 2 ^ k := lt_of_le_of_lt (two_pow_msb_le (by omega)) (by omega)
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt; omega
  · have h1 := lt_two_pow_msb_succ (2 ^ k - 1)
    have h2' : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (by omega : 2 ^ (k - 1) < 2 ^ (msb (2 ^ k - 1) + 1)); omega

private lemma lsb_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) : lsb (2 ^ k - 1) = 0 := by
  have h2 : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
  have heq : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  exact (lsb_eq_zero_iff (by omega)).mpr (by omega)

private lemma two_pow_sub_one_lt {n k : ℕ} (hk : k ≤ n) : 2 ^ k - 1 < 2 ^ n :=
  lt_of_lt_of_le (Nat.sub_lt Nat.one_le_two_pow Nat.one_pos) (Nat.pow_le_pow_right (by decide) hk)

/-- Canonical policy `π_{2^k - 1}` on `blandMDP n hn`. -/
def powTwoSubOnePolicy (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) : Policy (blandMDP n hn) :=
  canonicalPolicy n hn (2 ^ k - 1) (two_pow_sub_one_lt hk)

/-- Intermediate policy `σ_k` obtained from `π_{2^k - 1}` by switching `stay(k - 1)`. -/
noncomputable def sigmaPolicy (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    Policy (blandMDP n hn) :=
  (blandMDP n hn).applySwitch (powTwoSubOnePolicy n k hn hkn.le) (.b ⟨k - 1, by omega⟩)
    (Sum.inl (bNext ⟨k - 1, by omega⟩)) (stay_mem_agentEdges _)

/-- Intermediate policy `σ'_k` obtained from `σ_k` by switching `enter(k)`. -/
noncomputable def sigmaPrimePolicy (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    Policy (blandMDP n hn) :=
  (blandMDP n hn).applySwitch (sigmaPolicy n k hn hk1 hkn) (.a ⟨k, hkn⟩)
    (Sum.inl (.b ⟨k, hkn⟩)) (enter_mem_agentEdges _)

@[simp] theorem powTwoSubOnePolicy_s {n k : ℕ} {hn : 1 ≤ n} (hk : k ≤ n) :
    powTwoSubOnePolicy n k hn hk .s = Sum.inl .s := by
  simp [powTwoSubOnePolicy]

@[simp] theorem powTwoSubOnePolicy_d {n k : ℕ} {hn : 1 ≤ n} (hk : k ≤ n) :
    powTwoSubOnePolicy n k hn hk .d = Sum.inl .s := by
  simp [powTwoSubOnePolicy]

theorem powTwoSubOnePolicy_t {n k : ℕ} {hn : 1 ≤ n} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    powTwoSubOnePolicy n k hn hkn .t = Sum.inl (.a ⟨0, hn⟩) := by
  simp [powTwoSubOnePolicy, lsb_two_pow_sub_one hk1]

theorem powTwoSubOnePolicy_a {n k : ℕ} {hn : 1 ≤ n} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (i : Fin n) : powTwoSubOnePolicy n k hn hkn (.a i) =
      if i.1 < k then Sum.inl (.b i) else Sum.inl (aNext i) := by
  simp only [powTwoSubOnePolicy, canonicalPolicy_a, bitOf_two_pow_sub_one, msb_two_pow_sub_one hk1]
  by_cases hi : i.1 < k <;> simp [hi, show ¬ i.1 < k → k - 1 ≤ i.1 by omega]

theorem powTwoSubOnePolicy_b {n k : ℕ} {hn : 1 ≤ n} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (i : Fin n) : powTwoSubOnePolicy n k hn hkn (.b i) = Sum.inl (aNext i) := by
  simp only [powTwoSubOnePolicy, canonicalPolicy_b, bitOf_two_pow_sub_one, msb_two_pow_sub_one hk1]
  split_ifs with h
  · rcases h with ⟨_, ⟨_, h2, _⟩ | ⟨h2, _⟩⟩ <;> simp at h2 <;> omega
  · rfl

@[simp] theorem sigmaPolicy_apply {n k : ℕ} {hn : 1 ≤ n} (hk1 : 1 ≤ k) (hkn : k < n)
    (v : BlandVertex n) :
    sigmaPolicy n k hn hk1 hkn v =
      if v = .b ⟨k - 1, by omega⟩ then Sum.inl (bNext ⟨k - 1, by omega⟩)
      else powTwoSubOnePolicy n k hn hkn.le v :=
  MDP.applySwitch_apply _ _ _ _ _ v

@[simp] theorem sigmaPrimePolicy_apply {n k : ℕ} {hn : 1 ≤ n} (hk1 : 1 ≤ k) (hkn : k < n)
    (v : BlandVertex n) :
    sigmaPrimePolicy n k hn hk1 hkn v =
      if v = .a ⟨k, hkn⟩ then Sum.inl (.b ⟨k, hkn⟩)
      else sigmaPolicy n k hn hk1 hkn v :=
  MDP.applySwitch_apply _ _ _ _ _ v

private lemma powTwoSubOnePolicy_one_eq (n : ℕ) (hn : 1 ≤ n) :
    powTwoSubOnePolicy n 1 hn hn = (blandMDP n hn).applySwitch
      (canonicalPolicy n hn 0 (by positivity)) (.a ⟨0, hn⟩)
      (Sum.inl (.b ⟨0, hn⟩)) (enter_mem_agentEdges ⟨0, hn⟩) := by
  ext v; cases v with
  | t => simp [powTwoSubOnePolicy_t le_rfl hn]
  | a i =>
    rw [powTwoSubOnePolicy_a le_rfl hn, MDP.applySwitch_apply, canonicalPolicy_zero_a rfl i]
    by_cases hi : i.1 = 0
    · have : i = ⟨0, hn⟩ := Fin.ext hi; subst this; simp
    · simp [show i ≠ ⟨0, hn⟩ from fun h ↦ hi (congrArg Fin.val h), show ¬ i.1 < 1 by omega]
  | b i => simp [powTwoSubOnePolicy_b le_rfl hn, canonicalPolicy_zero_b rfl i]
  | d | s => simp

private lemma order_lt_applySwitch {n : ℕ} {hn : 1 ≤ n} {π : Policy (blandMDP n hn)}
    (hπ : ∀ u ≠ .s, blandVertexOrder n u < blandVertexOrder n (policyNext π u))
    {u w : BlandVertex n} (he : (u, Sum.inl w) ∈ (blandMDP n hn).agentEdges)
    (hlt : u ≠ .s → blandVertexOrder n u < blandVertexOrder n w) :
    ∀ x ≠ .s, blandVertexOrder n x <
      blandVertexOrder n (policyNext ((blandMDP n hn).applySwitch π u (Sum.inl w) he) x) := by
  intro x hxs; by_cases hxu : x = u
  · subst hxu; rw [policyNext_eq_of_eq_inl (w := w) (by simp)]; exact hlt hxs
  · rw [policyNext_eq_of_eq_inl (w := policyNext π x) (by simp [hxu])]; exact hπ x hxs

theorem powTwoSubOnePolicy_order_lt {n k : ℕ} {hn : 1 ≤ n} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∀ u ≠ .s, blandVertexOrder n u <
      blandVertexOrder n (policyNext (powTwoSubOnePolicy n k hn hkn) u) := by
  intro u hus; have hnxt := sum_inl_policyNext (powTwoSubOnePolicy n k hn hkn) u; cases u with
  | s => exact absurd rfl hus
  | d =>
    have hd : powTwoSubOnePolicy n k hn hkn .d = Sum.inl .s := powTwoSubOnePolicy_d hkn
    rw [hd, Sum.inl.injEq] at hnxt; rw [hnxt]; simp
  | t => rw [powTwoSubOnePolicy_t hk1 hkn, Sum.inl.injEq] at hnxt; rw [hnxt]; simp
  | a i =>
    rw [powTwoSubOnePolicy_a hk1 hkn] at hnxt; split_ifs at hnxt <;> rw [Sum.inl.inj hnxt]
    · simp
    · exact blandVertexOrder_a_lt_aNext i
  | b i =>
    rw [powTwoSubOnePolicy_b hk1 hkn, Sum.inl.injEq] at hnxt; rw [hnxt]
    exact blandVertexOrder_b_lt_aNext i

theorem sigmaPolicy_order_lt {n k : ℕ} {hn : 1 ≤ n} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∀ u ≠ .s, blandVertexOrder n u <
      blandVertexOrder n (policyNext (sigmaPolicy n k hn hk1 hkn) u) :=
  order_lt_applySwitch (powTwoSubOnePolicy_order_lt hk1 hkn.le) _ fun _ ↦
    blandVertexOrder_b_lt_bNext _

theorem sigmaPrimePolicy_order_lt {n k : ℕ} {hn : 1 ≤ n} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∀ u ≠ .s, blandVertexOrder n u <
      blandVertexOrder n (policyNext (sigmaPrimePolicy n k hn hk1 hkn) u) :=
  order_lt_applySwitch (sigmaPolicy_order_lt hk1 hkn) _ fun _ ↦ by simp

/-- Closed-form value profile for `powTwoSubOnePolicy`, `sigmaPolicy`, and `sigmaPrimePolicy`. -/
noncomputable def stepVal (k : ℕ) (hs he : Bool) {n : ℕ} : BlandVertex n ⊕ Empty → ℝ
  | Sum.inl .t => (2 : ℝ) ^ (k + 1) - (if hs then 5 / 4 else 2)
  | Sum.inl (.a j) =>
    if j.1 < k then (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (j.1 + 1) + (if hs then 3 / 4 else 0)
    else if he ∧ j.1 = k then (2 : ℝ) ^ (k + 1) else 0
  | Sum.inl (.b j) =>
    if j.1 < k then (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (j.1 + 2) + (if hs then 3 / 4 else 0) else 0
  | Sum.inl .d | Sum.inl .s => 0 | Sum.inr e => e.elim

@[simp] theorem stepVal_t (k : ℕ) (hs he : Bool) {n : ℕ} :
    stepVal k hs he (Sum.inl (.t : BlandVertex n)) =
      (2 : ℝ) ^ (k + 1) - (if hs then 5 / 4 else 2) := by rfl

@[simp] theorem stepVal_a (k : ℕ) (hs he : Bool) {n : ℕ} (j : Fin n) :
    stepVal k hs he (Sum.inl (.a j)) =
      if j.1 < k then (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (j.1 + 1) + (if hs then 3 / 4 else 0)
      else if he ∧ j.1 = k then (2 : ℝ) ^ (k + 1) else 0 := by rfl

@[simp] theorem stepVal_b (k : ℕ) (hs he : Bool) {n : ℕ} (j : Fin n) :
    stepVal k hs he (Sum.inl (.b j)) =
      if j.1 < k then (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (j.1 + 2) + (if hs then 3 / 4 else 0)
      else 0 := by rfl

@[simp] theorem stepVal_d (k : ℕ) (hs he : Bool) {n : ℕ} :
    stepVal k hs he (Sum.inl (.d : BlandVertex n)) = 0 := by rfl

@[simp] theorem stepVal_s (k : ℕ) (hs he : Bool) {n : ℕ} :
    stepVal k hs he (Sum.inl (.s : BlandVertex n)) = 0 := by rfl

private lemma policyValue_stepVal {n k : ℕ} {hn : 1 ≤ n} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {hs he : Bool} {π : Policy (blandMDP n hn)} (hwu : (blandMDP n hn).IsWeakUnichain π)
    (ht : π .t = Sum.inl (.a ⟨0, hn⟩))
    (ha : ∀ i : Fin n, π (.a i) = if i.1 < k ∨ (he = true ∧ i.1 = k) then Sum.inl (.b i)
      else Sum.inl (aNext i))
    (hb : ∀ i : Fin n, π (.b i) = if hs = true ∧ i.1 = k - 1 then Sum.inl (bNext i)
      else Sum.inl (aNext i))
    (hd : π .d = Sum.inl .s) (hs_ : π .s = Sum.inl .s)
    (hbn : hs = true → k < n) (hen : he = true → hs = true ∧ k < n) :
    (blandMDP n hn).policyValue π = stepVal k hs he := by
  refine (MDP.eq_policyValue_of_satisfiesBellman hwu ?_).symm
  rw [MDP.satisfiesBellman_iff]; refine ⟨fun u ↦ ?_, fun r ↦ r.elim, fun s' hs' ↦ ?_⟩
  · cases u with
    | t => rw [ht, reward_travel, zero_add]; cases hs <;> simp [show 0 < k by omega]; ring
    | a i =>
      rw [ha i]; split_ifs with h1
      · rcases h1 with hik | ⟨rfl, hik⟩
        · have hp2 : (2 : ℝ) ^ (i.1 + 2) = 2 * (2 : ℝ) ^ (i.1 + 1) := by
            rw [show i.1 + 2 = (i.1 + 1) + 1 by omega, pow_succ]; ring
          cases hs <;> simp [reward_enter, hik, hp2] <;> ring
        · subst hik; simp
      · have hnik : ¬ (i.1 < k) := fun h ↦ h1 (Or.inl h)
        have hne : ¬ (he = true ∧ i.1 = k) := fun h ↦ h1 (Or.inr h)
        rw [reward_skip, zero_add, aNext_def]; split_ifs <;> simp [hnik, hne,
          show ¬ (i.1 + 1 < k) by omega, show ¬ (he = true ∧ i.1 + 1 = k) by omega]
    | b i =>
      rw [hb i]; split_ifs with h1
      · rcases h1 with ⟨rfl, hik⟩; have hklt := hbn rfl
        rw [reward_stay, bNext_of_lt (by omega)]
        simp [show i.1 < k by omega, show ¬ (i.1 + 1 < k) by omega,
          show i.1 + 2 = k + 1 by omega]
      · rw [reward_leave, zero_add, aNext_def]; split_ifs with hlt
        · by_cases hik : i.1 < k
          · by_cases hi1 : i.1 + 1 < k
            · cases hs <;> simp [hik, hi1, show i.1 + 2 = (i.1 + 1) + 1 by omega]
            · have hs0 : hs = false := by
                cases h : hs <;> [rfl; exact absurd (by omega) (fun _ ↦ h1 ⟨h, by omega⟩)]
              have he0 : he = false := by
                cases h : he <;> [rfl; exact absurd (hen h).1 (by simp [hs0])]
              simp [hik, hi1, hs0, he0, show i.1 + 2 = k + 1 by omega]
          · simp [hik, show ¬ (i.1 + 1 < k) by omega,
              show ¬ (he = true ∧ i.1 + 1 = k) by omega]
        · by_cases hik : i.1 < k
          · have hs0 : hs = false := by
              cases h : hs <;> [rfl; exact absurd (hbn h) (by have := i.isLt; omega)]
            simp [hik, hs0, show i.1 + 2 = k + 1 by have := i.isLt; omega]
          · simp [hik]
    | d => rw [hd, reward_dummy]; simp
    | s => rw [hs_, reward_sink]; simp
  · cases hs'.eq (isSink_blandMDP n hn); simp

theorem policyValue_powTwo {n k : ℕ} {hn : 1 ≤ n} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (blandMDP n hn).policyValue (powTwoSubOnePolicy n k hn hkn) = stepVal k false false :=
  policyValue_stepVal hk1 hkn (isWeakUnichain_blandMDP_of_vertexOrder_lt
    (powTwoSubOnePolicy_order_lt hk1 hkn)) (powTwoSubOnePolicy_t hk1 hkn)
    (fun i ↦ by simp [powTwoSubOnePolicy_a hk1 hkn])
    (fun i ↦ by simp [powTwoSubOnePolicy_b hk1 hkn])
    (powTwoSubOnePolicy_d hkn) (powTwoSubOnePolicy_s hkn) (by simp) (by simp)

theorem policyValue_sigma {n k : ℕ} {hn : 1 ≤ n} (hk1 : 1 ≤ k) (hkn : k < n) :
    (blandMDP n hn).policyValue (sigmaPolicy n k hn hk1 hkn) = stepVal k true false :=
  policyValue_stepVal hk1 hkn.le (isWeakUnichain_blandMDP_of_vertexOrder_lt
    (sigmaPolicy_order_lt hk1 hkn)) (by simp [powTwoSubOnePolicy_t hk1 hkn.le])
    (fun i ↦ by simp [powTwoSubOnePolicy_a hk1 hkn.le])
    (fun i ↦ by rw [sigmaPolicy_apply, powTwoSubOnePolicy_b hk1 hkn.le]
                by_cases hi : i = ⟨k - 1, by omega⟩ <;> simp [hi,
                  show i ≠ ⟨k - 1, by omega⟩ → i.1 ≠ k - 1 from fun hne h ↦ hne (Fin.ext h)])
    (by simp) (by simp) (fun _ ↦ hkn) (by simp)

theorem policyValue_sigmaPrime {n k : ℕ} {hn : 1 ≤ n} (hk1 : 1 ≤ k) (hkn : k < n) :
    (blandMDP n hn).policyValue (sigmaPrimePolicy n k hn hk1 hkn) = stepVal k true true :=
  policyValue_stepVal hk1 hkn.le (isWeakUnichain_blandMDP_of_vertexOrder_lt
    (sigmaPrimePolicy_order_lt hk1 hkn))
    (by simp [powTwoSubOnePolicy_t hk1 hkn.le])
    (fun i ↦ by simp only [sigmaPrimePolicy_apply, reduceCtorEq, ↓reduceIte,
                  sigmaPolicy_apply, powTwoSubOnePolicy_a hk1 hkn.le]
                by_cases hi : i = ⟨k, hkn⟩ <;> simp [hi,
                  show i ≠ ⟨k, hkn⟩ → i.1 ≠ k from fun hne h ↦ hne (Fin.ext h)])
    (fun i ↦ by simp only [sigmaPrimePolicy_apply, reduceCtorEq, ↓reduceIte,
                  sigmaPolicy_apply, powTwoSubOnePolicy_b hk1 hkn.le]
                by_cases hi : i = ⟨k - 1, by omega⟩ <;> simp [hi,
                  show i ≠ ⟨k - 1, by omega⟩ → i.1 ≠ k - 1 from fun hne h ↦ hne (Fin.ext h)])
    (by simp) (by simp) (fun _ ↦ hkn) (fun _ ↦ ⟨rfl, hkn⟩)

theorem stepVal_skip_neg {n k : ℕ} (j : Fin n) (hj : j.1 < k) :
    stepVal k false false (Sum.inl (aNext j)) - stepVal k false false (Sum.inl (.a j)) < 0 := by
  have hp2 : (2 : ℝ) ^ (j.1 + 2) = 2 * (2 : ℝ) ^ (j.1 + 1) := by
    rw [show j.1 + 2 = (j.1 + 1) + 1 by omega, pow_succ]; ring
  have hlt_k : (2 : ℝ) ^ (j.1 + 1) < (2 : ℝ) ^ (k + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  simp only [stepVal_a, hj, ↓reduceIte, Bool.false_eq_true, add_zero]
  rw [aNext_def]; split_ifs with h
  · by_cases hjk : j.1 + 1 < k
    · simp [hjk, show (⟨j.1 + 1, h⟩ : Fin n).1 + 1 = j.1 + 2 by rfl, hp2]
    · simp [hjk]; linarith
  · simp; linarith

private lemma stepVal_rc_nonpos {n k : ℕ} {hn : 1 ≤ n} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hs : Bool)
    {u : BlandVertex n} {v : BlandVertex n ⊕ Empty} (he : (u, v) ∈ (blandMDP n hn).agentEdges)
    (ha_lt : ∀ i : Fin n, u = .a i → i.1 < k)
    (hb_st : ∀ i : Fin n, u = .b i → v = Sum.inl (bNext i) →
      i.1 < k - 1 ∨ (hs = true ∧ i.1 = k - 1))
    (hb_lv : ∀ i : Fin n, u = .b i → v = Sum.inl (aNext i) → i.1 < k) :
    (blandMDP n hn).reward u v + stepVal k hs false v - stepVal k hs false (Sum.inl u) ≤ 0 := by
  have h1 : (1 : ℝ) ≤ 2 := by norm_num
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    have hp := pow_le_pow_right₀ h1 (show 2 ≤ k + 1 by omega); norm_num at hp; exact hp
  cases u with
  | t =>
    obtain ⟨i, rfl⟩ := (mem_agentEdges_t_iff v).mp he; rw [reward_travel, zero_add]
    by_cases hik : i.1 < k
    · have hp := pow_le_pow_right₀ h1 (show 1 ≤ i.1 + 1 by omega); norm_num at hp
      cases hs <;> simp [hik] <;> linarith
    · cases hs <;> simp [hik] <;> linarith
  | a i =>
    have hik := ha_lt i rfl
    have hp2 : (2 : ℝ) ^ (i.1 + 2) = 2 * (2 : ℝ) ^ (i.1 + 1) := by
      rw [show i.1 + 2 = (i.1 + 1) + 1 by omega, pow_succ]; ring
    rcases (mem_agentEdges_a_iff i v).mp he with rfl | rfl | rfl
    · cases hs <;> simp [reward_enter, hik, hp2] <;> linarith
    · rw [reward_skip, zero_add, aNext_def]; split_ifs with hlt
      · by_cases hi1 : i.1 + 1 < k
        · cases hs <;> simp [hik, hi1, hp2]
        · have : (2 : ℝ) ^ (i.1 + 1) < (2 : ℝ) ^ (k + 1) :=
            pow_lt_pow_right₀ (by norm_num) (by omega)
          cases hs <;> simp [hik, hi1] <;> linarith
      · have : (2 : ℝ) ^ (i.1 + 1) < (2 : ℝ) ^ (k + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
        cases hs <;> simp [hik] <;> linarith
    · cases hs <;> simp [reward_board, hik] <;> linarith
  | b i =>
    rcases (mem_agentEdges_b_iff i v).mp he with rfl | rfl
    · rcases hb_st i rfl rfl with hlt | ⟨rfl, hik⟩
      · rw [reward_stay, bNext_of_lt (by omega)]
        have hp : (4 : ℝ) ≤ (2 : ℝ) ^ (i.1 + 2) := by
          have := pow_le_pow_right₀ h1 (show 2 ≤ i.1 + 2 by omega); norm_num at this; exact this
        have hp3 : (2 : ℝ) ^ (i.1 + 3) = 2 * (2 : ℝ) ^ (i.1 + 2) := by
          rw [show i.1 + 3 = (i.1 + 2) + 1 by omega, pow_succ]; ring
        cases hs <;> simp [show i.1 < k by omega, show i.1 + 1 < k by omega, hp3] <;>
          linarith
      · rw [reward_stay, bNext_def]; split_ifs with hlt <;> simp [show i.1 < k by omega,
          show ¬ (i.1 + 1 < k) by omega, show i.1 + 2 = k + 1 by omega]
    · have hik := hb_lv i rfl rfl; rw [reward_leave, zero_add, aNext_def]; split_ifs with hlt
      · by_cases hi1 : i.1 + 1 < k
        · cases hs <;> simp [hik, hi1, show i.1 + 2 = (i.1 + 1) + 1 by omega]
        · cases hs <;> simp [hik, hi1, show i.1 + 2 = k + 1 by omega]; norm_num
      · cases hs <;> simp [hik, show i.1 + 2 = k + 1 by have := i.isLt; omega]; norm_num
  | d => rw [(mem_agentEdges_d_iff v).mp he]; simp
  | s => rw [(mem_agentEdges_s_iff v).mp he]; simp

private lemma bland_a_lt_of_ord {n k : ℕ} {hn : 1 ≤ n} {i : Fin n} {v}
    (he : (.a i, v) ∈ (blandMDP n hn).agentEdges)
    (hord : blandOrder n hn ⟨(.a i, v), he⟩ < n + 1 + 5 * k) : i.1 < k := by
  rcases (mem_agentEdges_a_iff i v).mp he with rfl | rfl | rfl <;>
    [rw [blandOrder_enter] at hord; rw [blandOrder_skip] at hord; rw [blandOrder_board] at hord] <;>
    omega

private lemma isBlandStep_of_lt {n : ℕ} {hn : 1 ≤ n} {π π' : Policy (blandMDP n hn)}
    {e : BlandNonSinkEdge n hn} (himp : (blandMDP n hn).IsImprovingSwitch π e.src (Sum.inl e.dst))
    (happ : π' = (blandMDP n hn).applySwitch π e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst)
    (hlt : ∀ u v (h : (blandMDP n hn).IsImprovingSwitch π u v),
      blandOrder n hn ⟨(u, v), h.mem_agentEdges⟩ < blandOrder n hn e.1 → False) :
    (blandMDP n hn).IsBlandStep (blandOrder n hn) π π' :=
  ((blandMDP n hn).isBlandStep_iff _ _ _).mpr ⟨e.src, Sum.inl e.dst, himp, happ, fun u v h ↦ by
    by_contra hnot; have heq : (⟨(e.src, Sum.inl e.dst), himp.mem_agentEdges⟩ :
      (blandMDP n hn).AgentEdge) = e.1 := Subtype.ext (Prod.ext e.src_def e.sum_inl_dst)
    rw [heq] at hnot; exact hlt u v h (lt_of_not_ge hnot)⟩

theorem blandStep_pi0 (n : ℕ) (hn : 1 ≤ n) :
    let e := enterNSE hn ⟨0, hn⟩
    (blandMDP n hn).IsBlandStep (blandOrder n hn) (canonicalPolicy n hn 0 (by positivity))
      (powTwoSubOnePolicy n 1 hn hn) ∧
    (blandMDP n hn).IsImprovingSwitch (canonicalPolicy n hn 0 (by positivity))
      e.src (Sum.inl e.dst) ∧
    powTwoSubOnePolicy n 1 hn hn = (blandMDP n hn).applySwitch
      (canonicalPolicy n hn 0 (by positivity)) e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst := by
  let e := enterNSE hn ⟨0, hn⟩
  have himp : (blandMDP n hn).IsImprovingSwitch (canonicalPolicy n hn 0 (by positivity))
      e.src (Sum.inl e.dst) := ((blandMDP n hn).isImprovingSwitch_iff _ _ _).mpr
    ⟨by simp [e], by rw [MDP.reducedCost_def, policyValue_pi0]; simp [e]⟩
  have happ : powTwoSubOnePolicy n 1 hn hn = (blandMDP n hn).applySwitch
      (canonicalPolicy n hn 0 (by positivity)) e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst := by
    ext v; simp [e, powTwoSubOnePolicy_one_eq n hn]
  refine ⟨isBlandStep_of_lt himp happ fun u v h hord ↦ ?_, himp, happ⟩
  have hord0 : blandOrder n hn e.1 = n + 1 := by
    rw [show e = enterNSE hn ⟨0, hn⟩ from rfl, enterNSE, BlandNonSinkEdge.mkEdge_def]
    exact blandOrder_enter ⟨0, hn⟩ _
  rw [hord0] at hord; rw [MDP.isImprovingSwitch_iff] at h; rcases h with ⟨he, hpos⟩
  rw [MDP.reducedCost_def, policyValue_pi0] at hpos; cases u with
  | t => obtain ⟨i, rfl⟩ := (mem_agentEdges_t_iff v).mp he; simp at hpos
  | a i => have := bland_a_lt_of_ord (k := 0) he (by simpa using hord); omega
  | b i => rcases (mem_agentEdges_b_iff i v).mp he with rfl | rfl <;>
             [rw [blandOrder_stay] at hord; rw [blandOrder_leave] at hord] <;> omega
  | d => rcases (mem_agentEdges_d_iff v).mp he with rfl; rw [blandOrder_dummy] at hord; omega
  | s => rcases (mem_agentEdges_s_iff v).mp he with rfl; rw [blandOrder_sink] at hord; omega

theorem blandStep_powTwo {n k : ℕ} {hn : 1 ≤ n} (hk1 : 1 ≤ k) (hkn : k < n) :
    let e := stayNSE hn ⟨k - 1, by omega⟩
    (blandMDP n hn).IsBlandStep (blandOrder n hn) (powTwoSubOnePolicy n k hn hkn.le)
      (sigmaPolicy n k hn hk1 hkn) ∧
    (blandMDP n hn).IsImprovingSwitch (powTwoSubOnePolicy n k hn hkn.le) e.src (Sum.inl e.dst) ∧
    sigmaPolicy n k hn hk1 hkn = (blandMDP n hn).applySwitch
      (powTwoSubOnePolicy n k hn hkn.le) e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst := by
  let e := stayNSE hn ⟨k - 1, by omega⟩
  have himp : (blandMDP n hn).IsImprovingSwitch (powTwoSubOnePolicy n k hn hkn.le) e.src
      (Sum.inl e.dst) := ((blandMDP n hn).isImprovingSwitch_iff _ _ _).mpr ⟨by simp [e], by
    rw [MDP.reducedCost_def, policyValue_powTwo hk1 hkn.le]
    simp only [e, stayNSE_src, stayNSE_dst, reward_stay]
    rw [bNext_of_lt (show (⟨k - 1, by omega⟩ : Fin n).1 + 1 < n by dsimp; omega)]
    simp [show k - 1 < k by omega, show ¬ (k - 1 + 1 < k) by omega,
      show k - 1 + 2 = k + 1 by omega]⟩
  have happ : sigmaPolicy n k hn hk1 hkn = (blandMDP n hn).applySwitch
      (powTwoSubOnePolicy n k hn hkn.le) e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst := by
    ext v; simp [e]
  refine ⟨isBlandStep_of_lt himp happ fun u v h hord ↦ ?_, himp, happ⟩
  have hord0 : blandOrder n hn e.1 = n + 4 + 5 * (k - 1) := by
    rw [show e = stayNSE hn ⟨k - 1, by omega⟩ from rfl, stayNSE, BlandNonSinkEdge.mkEdge_def]
    exact blandOrder_stay ⟨k - 1, by omega⟩ _
  rw [hord0] at hord; rw [MDP.isImprovingSwitch_iff] at h; rcases h with ⟨he, hpos⟩
  rw [MDP.reducedCost_def, policyValue_powTwo hk1 hkn.le] at hpos
  refine absurd hpos (not_lt_of_ge (stepVal_rc_nonpos hk1 hkn.le false he
    (fun i hi ↦ by subst hi; exact bland_a_lt_of_ord he (by omega))
    (fun i hi hv ↦ by subst hi; subst hv; rw [blandOrder_stay] at hord; exact Or.inl (by omega))
    (fun i hi hv ↦ by subst hi; subst hv; rw [blandOrder_leave] at hord; omega)))

theorem blandStep_sigma {n k : ℕ} {hn : 1 ≤ n} (hk1 : 1 ≤ k) (hkn : k < n) :
    let e := enterNSE hn ⟨k, hkn⟩
    (blandMDP n hn).IsBlandStep (blandOrder n hn)
      (sigmaPolicy n k hn hk1 hkn) (sigmaPrimePolicy n k hn hk1 hkn) ∧
    (blandMDP n hn).IsImprovingSwitch (sigmaPolicy n k hn hk1 hkn) e.src (Sum.inl e.dst) ∧
    sigmaPrimePolicy n k hn hk1 hkn = (blandMDP n hn).applySwitch
      (sigmaPolicy n k hn hk1 hkn) e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst := by
  let e := enterNSE hn ⟨k, hkn⟩
  have himp : (blandMDP n hn).IsImprovingSwitch (sigmaPolicy n k hn hk1 hkn) e.src
      (Sum.inl e.dst) := ((blandMDP n hn).isImprovingSwitch_iff _ _ _).mpr ⟨by simp [e], by
    rw [MDP.reducedCost_def, policyValue_sigma hk1 hkn]; simp [e]⟩
  have happ : sigmaPrimePolicy n k hn hk1 hkn = (blandMDP n hn).applySwitch
      (sigmaPolicy n k hn hk1 hkn) e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst := by
    ext v; simp [e]
  refine ⟨isBlandStep_of_lt himp happ fun u v h hord ↦ ?_, himp, happ⟩
  have hord0 : blandOrder n hn e.1 = n + 1 + 5 * k := by
    rw [show e = enterNSE hn ⟨k, hkn⟩ from rfl, enterNSE, BlandNonSinkEdge.mkEdge_def]
    exact blandOrder_enter ⟨k, hkn⟩ _
  rw [hord0] at hord; rw [MDP.isImprovingSwitch_iff] at h; rcases h with ⟨he, hpos⟩
  rw [MDP.reducedCost_def, policyValue_sigma hk1 hkn] at hpos
  refine absurd hpos (not_lt_of_ge (stepVal_rc_nonpos hk1 hkn.le true he
    (fun i hi ↦ by subst hi; exact bland_a_lt_of_ord he hord) (fun i hi hv ↦ by
      subst hi; subst hv; rw [blandOrder_stay] at hord
      by_cases h' : i.1 = k - 1 <;> [exact Or.inr ⟨rfl, h'⟩; exact Or.inl (by omega)])
    (fun i hi hv ↦ by subst hi; subst hv; rw [blandOrder_leave] at hord; omega)))

theorem blandStep_powTwo_full (n : ℕ) (hn : 1 ≤ n) :
    let e := stayNSE hn ⟨n - 1, by omega⟩
    (blandMDP n hn).IsBlandStep (blandOrder n hn)
      (powTwoSubOnePolicy n n hn le_rfl) (optBlandPolicy n hn) ∧
    (blandMDP n hn).IsImprovingSwitch (powTwoSubOnePolicy n n hn le_rfl)
      e.src (Sum.inl e.dst) ∧
    optBlandPolicy n hn = (blandMDP n hn).applySwitch
      (powTwoSubOnePolicy n n hn le_rfl) e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst := by
  let e := stayNSE hn ⟨n - 1, by omega⟩
  have himp : (blandMDP n hn).IsImprovingSwitch (powTwoSubOnePolicy n n hn le_rfl) e.src
      (Sum.inl e.dst) := ((blandMDP n hn).isImprovingSwitch_iff _ _ _).mpr ⟨by simp [e], by
    rw [MDP.reducedCost_def, policyValue_powTwo hn le_rfl]
    simp only [e, stayNSE_src, stayNSE_dst, reward_stay]
    rw [bNext_of_eq (by dsimp; omega)]
    simp [show n - 1 < n by omega, show n - 1 + 2 = n + 1 by omega]⟩
  have happ : optBlandPolicy n hn = (blandMDP n hn).applySwitch
      (powTwoSubOnePolicy n n hn le_rfl) e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst := by
    ext v; cases v with
    | t => simp [e, powTwoSubOnePolicy_t hn le_rfl]
    | a i => simp [e, powTwoSubOnePolicy_a hn le_rfl i, i.isLt]
    | b i =>
      rw [MDP.applySwitch_apply, powTwoSubOnePolicy_b hn le_rfl i, optBlandPolicy_b]
      simp only [e, stayNSE_src, stayNSE_dst]
      by_cases hi : i.1 + 1 < n
      · have hne : BlandVertex.b i ≠ .b ⟨n - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val (BlandVertex.b.inj h); dsimp at this; omega
        simp [hi, hne]
      · have heq : i = ⟨n - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        rw [heq]; simp [show ¬ (n - 1 + 1 < n) by omega]
    | d | s => simp [e]
  refine ⟨isBlandStep_of_lt himp happ fun u v h hord ↦ ?_, himp, happ⟩
  have hord0 : blandOrder n hn e.1 = n + 4 + 5 * (n - 1) := by
    rw [show e = stayNSE hn ⟨n - 1, by omega⟩ from rfl, stayNSE, BlandNonSinkEdge.mkEdge_def]
    exact blandOrder_stay ⟨n - 1, by omega⟩ _
  rw [hord0] at hord; rw [MDP.isImprovingSwitch_iff] at h; rcases h with ⟨he, hpos⟩
  rw [MDP.reducedCost_def, policyValue_powTwo hn le_rfl] at hpos
  refine absurd hpos (not_lt_of_ge (stepVal_rc_nonpos hn le_rfl false he (fun i _ ↦ i.isLt)
    (fun i hu hv ↦ Or.inl (by subst hu; subst hv; rw [blandOrder_stay] at hord; omega))
    (fun i _ _ ↦ i.isLt)))

end BlandGadgetPolicies

/-! ### Part 2: Dantzig Projection Invariant and Reduced-Cost Helpers -/

section ProjectionHelpers

/-- Policy `σ` on `dantzigMDP` projects cleanly onto `π` on `blandMDP` whenever every non-sink
base vertex `v` uses its active edge `(x_{v, π(v)}, y_{v, π(v)})`. -/
def ProjectsTo {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    (σ : Policy (dantzigMDP n hn p hp)) (π : Policy (blandMDP n hn)) : Prop :=
  ∀ (v : BlandVertex n) (hv : v ≠ .s),
    σ (.base v) = Sum.inl (.x (activeNonSinkEdge π hv)) ∧
      σ (.x (activeNonSinkEdge π hv)) = Sum.inr (activeNonSinkEdge π hv)

/-- Definitional expansion of `ProjectsTo`. -/
theorem projectsTo_def {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    (σ : Policy (dantzigMDP n hn p hp)) (π : Policy (blandMDP n hn)) :
    ProjectsTo σ π ↔ ∀ (v : BlandVertex n) (hv : v ≠ .s),
      σ (.base v) = Sum.inl (.x (activeNonSinkEdge π hv)) ∧
        σ (.x (activeNonSinkEdge π hv)) = Sum.inr (activeNonSinkEdge π hv) := Iff.rfl

theorem projectsTo_twin {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1} (π : Policy (blandMDP n hn)) :
    ProjectsTo (twinPolicy (p := p) (hp := hp) π) π := fun v hv ↦
  ⟨twinPolicy_base_ne π hv, twinPolicy_x_of_active (by simp)⟩

theorem projectsTo_applySwitch_x {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    {σ : Policy (dantzigMDP n hn p hp)} {π : Policy (blandMDP n hn)}
    (hproj : ProjectsTo σ π) {e : BlandNonSinkEdge n hn} {w}
    (hw : (.x e, w) ∈ (dantzigMDP n hn p hp).agentEdges)
    (hne : ∀ (v : BlandVertex n) (hv : v ≠ .s), activeNonSinkEdge π hv ≠ e) :
    ProjectsTo ((dantzigMDP n hn p hp).applySwitch σ (.x e) w hw) π := fun v hv ↦
  ⟨by simpa using (hproj v hv).1, by simpa [hne v hv] using (hproj v hv).2⟩

theorem projectsTo_isWeakUnichain {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    {σ : Policy (dantzigMDP n hn p hp)} {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π) (hproj : ProjectsTo σ π) :
    (dantzigMDP n hn p hp).IsWeakUnichain σ := by
  let G := dantzigMDP n hn p hp; rw [MDP.isWeakUnichain_iff_exists_sink_pow_pos]
  refine ⟨.base .s, isSink_dantzigMDP n hn p hp, ?_⟩
  have hst := G.isStochasticMatrix_policyMatrix σ
  have hmul {k m : ℕ} {a b c : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn}
      (ha : 0 < ((G.policyMatrix σ) ^ k) a b) (hb : 0 < ((G.policyMatrix σ) ^ m) b c) :
      0 < ((G.policyMatrix σ) ^ (k + m)) a c := by
    rw [pow_add, Matrix.mul_apply]; exact lt_of_lt_of_le (mul_pos ha hb) (Finset.single_le_sum
      (fun w _ ↦ mul_nonneg ((Matrix.isStochasticMatrix_pow hst k).nonneg a w)
        ((Matrix.isStochasticMatrix_pow hst m).nonneg w c)) (Finset.mem_univ b))
  have stepA {a : DantzigAgentVertex n hn} {b} (h : σ a = b) :
      0 < ((G.policyMatrix σ) ^ 1) (Sum.inl a) b := by simp [MDP.policyMatrix_inl, h]
  have hrand (e : BlandNonSinkEdge n hn) :
      0 < ((G.policyMatrix σ) ^ 1) (Sum.inr e) (Sum.inl (.z e)) := by
    simpa [G, MDP.policyMatrix_inr, prob_z_self] using (hp e.src e.src_ne_s).1
  have hz (e : BlandNonSinkEdge n hn) : σ (.z e) = Sum.inl (.base e.dst) :=
    (mem_agentEdges_z_iff e (σ (.z e))).mp (σ.mem_agentEdges (.z e))
  have hbase : ∀ v : BlandVertex n,
      ∃ m : ℕ, 0 < ((G.policyMatrix σ) ^ m) (Sum.inl (.base v)) (Sum.inl (.base .s)) := by
    intro v; obtain ⟨s', hs', hreach⟩ :=
      ((blandMDP n hn).isWeakUnichain_iff_exists_sink_pow_pos π).mp hπ
    cases hs'.eq (isSink_blandMDP n hn); obtain ⟨t, ht⟩ := hreach (Sum.inl v)
    rw [policyMatrix_pow_blandMDP] at ht
    have hiter : (policyNext π)^[t] v = .s := by by_contra hne; simp [hne] at ht
    clear ht; induction t generalizing v with
    | zero => simp only [Function.iterate_zero, id_eq] at hiter; subst hiter; exact ⟨0, by simp⟩
    | succ t ih =>
      by_cases hvs : v = .s
      · subst hvs; exact ⟨0, by simp⟩
      · rw [Function.iterate_succ_apply] at hiter; obtain ⟨m, hm⟩ := ih _ hiter
        let e := activeNonSinkEdge π hvs
        have hz' : 0 < ((G.policyMatrix σ) ^ 1) (Sum.inl (.z e))
            (Sum.inl (.base (policyNext π v))) := by
          simpa [e, activeNonSinkEdge_dst] using stepA (hz e)
        exact ⟨4 + m, hmul (hmul (hmul (stepA (hproj v hvs).1) (stepA (hproj v hvs).2))
          (hmul (hrand e) hz')) hm⟩
  intro u; rcases u with (v | e | e) | e
  · exact hbase v
  · rcases (mem_agentEdges_x_iff e (σ (.x e))).mp (σ.mem_agentEdges (.x e)) with hx | hy
    · obtain ⟨m, hm⟩ := hbase e.src; exact ⟨1 + m, hmul (stepA hx) hm⟩
    · obtain ⟨m, hm⟩ := hbase e.dst
      exact ⟨3 + m, hmul (hmul (stepA hy) (hmul (hrand e) (stepA (hz e)))) hm⟩
  · obtain ⟨m, hm⟩ := hbase e.dst; exact ⟨1 + m, hmul (stepA (hz e)) hm⟩
  · obtain ⟨m, hm⟩ := hbase e.dst; exact ⟨2 + m, hmul (hmul (hrand e) (stepA (hz e))) hm⟩

private noncomputable def liftVal {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    (σ : Policy (dantzigMDP n hn p hp)) (π : Policy (blandMDP n hn)) :
    DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn → ℝ
  | Sum.inl (.base v) => (blandMDP n hn).policyValue π (Sum.inl v)
  | Sum.inl (.x e) => if σ (.x e) = Sum.inr e then
      p e.src * ((blandMDP n hn).reward e.src (Sum.inl e.dst) +
        (blandMDP n hn).policyValue π (Sum.inl e.dst)) +
        (1 - p e.src) * (blandMDP n hn).policyValue π (Sum.inl e.src)
    else (blandMDP n hn).policyValue π (Sum.inl e.src)
  | Sum.inl (.z e) =>
    (blandMDP n hn).reward e.src (Sum.inl e.dst) + (blandMDP n hn).policyValue π (Sum.inl e.dst)
  | Sum.inr e => p e.src * ((blandMDP n hn).reward e.src (Sum.inl e.dst) +
      (blandMDP n hn).policyValue π (Sum.inl e.dst)) +
      (1 - p e.src) * (blandMDP n hn).policyValue π (Sum.inl e.src)

private lemma projectsTo_policyValue {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    {σ : Policy (dantzigMDP n hn p hp)} {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π) (hproj : ProjectsTo σ π) :
    (dantzigMDP n hn p hp).policyValue σ = liftVal σ π := by
  have hbell := (blandMDP n hn).satisfiesBellman_policyValue hπ
  refine (MDP.eq_policyValue_of_satisfiesBellman (projectsTo_isWeakUnichain hπ hproj) ?_).symm
  rw [MDP.satisfiesBellman_iff]; refine ⟨fun u ↦ ?_, fun e ↦ ?_, fun s' hs' ↦ ?_⟩
  · cases u with
    | base v =>
      by_cases hv : v = .s
      · subst hv; simp [liftVal, σ.apply_sink (isSink_dantzigMDP n hn p hp)]
      · rw [(hproj v hv).1, reward_base_eq_zero, zero_add]
        simp only [liftVal, (hproj v hv).2, ↓reduceIte, activeNonSinkEdge_src,
          activeNonSinkEdge_dst]
        have hb := hbell.agent_eq v; rw [← sum_inl_policyNext π v] at hb
        linear_combination (p v) * hb
    | x e => rcases (mem_agentEdges_x_iff e (σ (.x e))).mp (σ.mem_agentEdges (.x e)) with h | h <;>
               simp [liftVal, *]
    | z e =>
      rw [(mem_agentEdges_z_iff e (σ (.z e))).mp (σ.mem_agentEdges (.z e)), reward_zToBase]; rfl
  · rw [sum_outNeighbors_prob_mul]; rfl
  · cases hs'.eq (isSink_dantzigMDP n hn p hp)
    exact (blandMDP n hn).policyValue_sink π (isSink_blandMDP n hn)

theorem projectsTo_rc_xToY {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    {σ : Policy (dantzigMDP n hn p hp)} {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π) (hproj : ProjectsTo σ π)
    (e : BlandNonSinkEdge n hn) (hx : σ (.x e) = Sum.inl (.base e.src)) :
    (dantzigMDP n hn p hp).reducedCost σ (.x e) (Sum.inr e) =
      p e.src * (blandMDP n hn).reducedCost π e.src (Sum.inl e.dst) := by
  rw [MDP.reducedCost_def, reward_x_eq_zero, projectsTo_policyValue hπ hproj, MDP.reducedCost_def]
  simp only [liftVal, hx, reduceCtorEq, ↓reduceIte]; ring

theorem projectsTo_rc_baseToX {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    {σ : Policy (dantzigMDP n hn p hp)} {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π) (hproj : ProjectsTo σ π)
    (e : BlandNonSinkEdge n hn) (hx : σ (.x e) = Sum.inr e) :
    (dantzigMDP n hn p hp).reducedCost σ (.base e.src) (Sum.inl (.x e)) =
      p e.src * (blandMDP n hn).reducedCost π e.src (Sum.inl e.dst) := by
  rw [MDP.reducedCost_def, reward_base_eq_zero, projectsTo_policyValue hπ hproj,
    MDP.reducedCost_def]
  simp only [liftVal, hx, ↓reduceIte]; ring

theorem projectsTo_isImp_xToBase_iff {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    {σ : Policy (dantzigMDP n hn p hp)} {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π) (hproj : ProjectsTo σ π)
    (e : BlandNonSinkEdge n hn) :
    (dantzigMDP n hn p hp).IsImprovingSwitch σ (.x e) (Sum.inl (.base e.src)) ↔
      σ (.x e) = Sum.inr e ∧ (blandMDP n hn).reducedCost π e.src (Sum.inl e.dst) < 0 := by
  rw [MDP.isImprovingSwitch_iff]; refine ⟨fun ⟨_, hpos⟩ ↦ ?_, fun ⟨hx, hneg⟩ ↦ ?_⟩
  · rcases (mem_agentEdges_x_iff e (σ (.x e))).mp (σ.mem_agentEdges (.x e)) with h | h
    · rw [← h, (dantzigMDP n hn p hp).reducedCost_self (projectsTo_isWeakUnichain hπ hproj)] at hpos
      linarith
    · have hrc : (dantzigMDP n hn p hp).reducedCost σ (.x e) (Sum.inl (.base e.src)) =
          -(p e.src * (blandMDP n hn).reducedCost π e.src (Sum.inl e.dst)) := by
        rw [MDP.reducedCost_def, reward_x_eq_zero, projectsTo_policyValue hπ hproj,
          MDP.reducedCost_def]; simp only [liftVal, h, ↓reduceIte]; ring
      rw [hrc] at hpos; exact ⟨h, by nlinarith [(hp e.src e.src_ne_s).1]⟩
  · refine ⟨xToBase_mem_agentEdges e, ?_⟩; rw [MDP.reducedCost_def] at hneg
    rw [MDP.reducedCost_def, reward_x_eq_zero, projectsTo_policyValue hπ hproj]
    simp only [liftVal, hx, ↓reduceIte]; nlinarith [(hp e.src e.src_ne_s).1]

theorem not_twin_of_two_x_y {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1} {σ : Policy (dantzigMDP n hn p hp)}
    {e₁ e₂ : BlandNonSinkEdge n hn} (hne : e₁ ≠ e₂) (hsrc : e₁.src = e₂.src)
    (h1 : σ (.x e₁) = Sum.inr e₁) (h2 : σ (.x e₂) = Sum.inr e₂) :
    ∀ π : Policy (blandMDP n hn), σ ≠ twinPolicy (p := p) (hp := hp) π := by
  intro π heq; subst heq; rw [twinPolicy_x] at h1 h2
  by_cases ha1 : π e₁.src = Sum.inl e₁.dst
  · by_cases ha2 : π e₂.src = Sum.inl e₂.dst
    · rw [hsrc] at ha1
      exact hne ((BlandNonSinkEdge.eq_iff _ _).mpr ⟨hsrc, Sum.inl.inj (ha1.symm.trans ha2)⟩)
    · simp [ha2] at h2
  · simp [ha1] at h1

end ProjectionHelpers

end Papers.arxiv_2309_14034
