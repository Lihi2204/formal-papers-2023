module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debora Ramacciotti, Andreea-Iulia
   Lefterovici, Antonio F. Rotundo, "A simple quantum algorithm to efficiently prepare sparse
   states", arXiv:2310.19309, https://arxiv.org/abs/2310.19309. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2310_19309.CycleCircuit
public import Papers.arxiv_2310_19309.SparseGR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Permutation Grover–Rudolph (`SparsePerm` and `PermGR`, Section 4)

Formalization of Section 4 (`sec:perm_gr`, `alg:sparsePerm`, `alg:gr-perm`, `main.tex:316-420`)
of Ramacciotti, Lefterovici, and Rotundo (`arXiv:2310.19309`).

## Main definitions

* `traceCycle`, `sparsePermCycles`: cycle-decomposed permutation construction (`alg:sparsePerm`,
  `main.tex:332-357`) mapping `i ↦ λ_i` for every `i ∈ {0, …, d - 1}` when `λ` is strictly
  increasing.
* `sparsePermBitCycles`: the cycles of `sparsePermCycles` encoded as `n`-bit strings.
* `SparseVector.denseCompact`: dense `m`-qubit state `|ψ̃⟩ = ∑_{i=0}^{d-1} φ_i |i⟩` with
  `m = ⌈log₂ d⌉` (`main.tex:323-325`).
* `permGRCircuit`: full Permutation Grover–Rudolph circuit (`alg:gr-perm`, `main.tex:372-386`)
  over `ElementaryGateSet` using `n` data qubits and `n` ancillas (`1` flag + `n - 1` work).

## Main results

* `sparsePermCycles_pairwise_lt`, `sparsePermCycles_length_ge_two`,
  `sparsePermCycles_disjoint`: structural properties of the cycles returned by `SparsePerm`.
* `permOfCycles_sparsePermCycles_apply`: the induced permutation maps `i ↦ λ_i` for every
  `i < d` (`main.tex:328`).
* `sparsePermCycles_sum_lengths_le`, `sparsePermCycles_sum_lengths_eq_two_mul_iff`:
  `∑_k M_k ≤ 2 d`, with equality iff `λ_i ≥ d` for all `i < d` (`main.tex:364-366`).
* `permGRCircuit_isOver`, `permGRCircuit_correct`: exact state-preparation correctness of
  Algorithm 5 (`alg:gr-perm`) with all ancillas restored to `|0⟩`.
* `permGRCircuit_length_le`: worst-case `O(d n)` elementary gate complexity
  (`(permGRCircuit s).length ≤ 38 * d * n`, `main.tex:388-391`).
-/

public section

namespace Papers.arxiv_2310_19309

open Cslib.Quantum Finset

/-! ### Monotonicity properties of strictly increasing location lists -/

private lemma pairwise_lt_getElem {locs : List ℕ} (hinc : locs.Pairwise (· < ·))
    {i j : ℕ} (hi : i < locs.length) (hj : j < locs.length) (hij : i < j) :
    locs[i]'hi < locs[j]'hj :=
  List.pairwise_iff_getElem.mp hinc i j hi hj hij

/-- For a strictly increasing list `locs : List ℕ`, every entry satisfies `i ≤ locs[i]`. -/
theorem self_le_getElem_of_pairwise_lt {locs : List ℕ} (hinc : locs.Pairwise (· < ·))
    {i : ℕ} (hi : i < locs.length) : i ≤ locs[i]'hi := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk : k < locs.length := by omega
    have hlt := pairwise_lt_getElem hinc hk hi (by omega)
    have hle := ih hk
    omega

private lemma lt_getElem_of_ne {locs : List ℕ} (hinc : locs.Pairwise (· < ·))
    {i : ℕ} (hi : i < locs.length) (hne : locs[i]'hi ≠ i) : i < locs[i]'hi :=
  lt_of_le_of_ne (self_le_getElem_of_pairwise_lt hinc hi) hne.symm

private lemma getElem_ne_self_of_lt_getElem {locs : List ℕ} (hinc : locs.Pairwise (· < ·))
    {i j : ℕ} (hi : i < locs.length) (hj : j < locs.length)
    (hij : i ≤ j) (hstrict : i < locs[i]'hi) : j < locs[j]'hj := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact hstrict
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact hstrict
    · have hk : k < locs.length := by omega
      have h1 := ih hk (by omega)
      have h2 := pairwise_lt_getElem hinc hk hj (by omega)
      omega

private lemma getElem_eq_self_of_le_fixed {locs : List ℕ} (hinc : locs.Pairwise (· < ·))
    {i j : ℕ} (hi : i < locs.length) (hj : j < locs.length)
    (hij : i ≤ j) (hfix : locs[j]'hj = j) : locs[i]'hi = i := by
  by_contra hne
  have h1 := lt_getElem_of_ne hinc hi hne
  have h2 := getElem_ne_self_of_lt_getElem hinc hi hj hij h1
  omega

/-! ### Algorithm 4 (`SparsePerm`, `alg:sparsePerm`, `main.tex:332-367`) -/

/-- Follow the forward chain `j ↦ locs[j] ↦ ⋯` from `j` until reaching an endpoint `≥ d`.
Terminates because `j < locs[j]` whenever `j < d` and `locs[j] ≠ j`. -/
def traceCycle (locs : List ℕ) (hinc : locs.Pairwise (· < ·)) (j : ℕ) : List ℕ :=
  if hj : j < locs.length then
    if hne : locs[j]'hj ≠ j then
      have hdec : locs.length - locs[j]'hj < locs.length - j := by
        have := lt_getElem_of_ne hinc hj hne; omega
      j :: traceCycle locs hinc (locs[j]'hj)
    else
      [j]
  else
    [j]
termination_by locs.length - j

/-- Valid cycle-starting indices `i < d` in Algorithm 4: `i` is not a fixed point (`locs[i] ≠ i`)
and has not been visited by any earlier cycle (`i ∉ locs`). -/
def sparsePermStarts (locs : List ℕ) : List ℕ :=
  (List.range locs.length).filter fun i =>
    if hi : i < locs.length then decide (i ∉ locs ∧ locs[i]'hi ≠ i) else false

/-- Cycle decomposition `P` produced by Algorithm 4 (`alg:sparsePerm`, `main.tex:332-357`). -/
def sparsePermCycles (locs : List ℕ) (hinc : locs.Pairwise (· < ·)) : List (List ℕ) :=
  (sparsePermStarts locs).map (traceCycle locs hinc)

private lemma mem_sparsePermStarts_iff {locs : List ℕ} {i : ℕ} :
    i ∈ sparsePermStarts locs ↔ ∃ hi : i < locs.length, i ∉ locs ∧ locs[i]'hi ≠ i := by
  simp only [sparsePermStarts, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hi, hcond⟩
    rw [dite_eq_left hi, decide_eq_true_eq] at hcond
    exact ⟨hi, hcond⟩
  · rintro ⟨hi, hcond⟩
    exact ⟨hi, by rw [dite_eq_left hi, decide_eq_true_eq]; exact hcond⟩

private lemma traceCycle_of_ge {locs : List ℕ} (hinc : locs.Pairwise (· < ·)) {j : ℕ}
    (hge : locs.length ≤ j) : traceCycle locs hinc j = [j] := by
  rw [traceCycle, dite_eq_right (by omega)]

private lemma traceCycle_step {locs : List ℕ} (hinc : locs.Pairwise (· < ·)) {j : ℕ}
    (hj : j < locs.length) (hne : locs[j]'hj ≠ j) :
    traceCycle locs hinc j = j :: traceCycle locs hinc (locs[j]'hj) := by
  rw [traceCycle, dite_eq_left hj, dite_eq_left hne]

private lemma mem_traceCycle_ge_start {locs : List ℕ} (hinc : locs.Pairwise (· < ·)) (j : ℕ) :
    ∀ x ∈ traceCycle locs hinc j, j ≤ x := by
  induction hd : locs.length - j using Nat.strong_induction_on generalizing j with
  | ind m ih =>
    by_cases hj : j < locs.length
    · by_cases hne : locs[j]'hj ≠ j
      · rw [traceCycle_step hinc hj hne]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htail
        · exact le_rfl
        · have hlt := lt_getElem_of_ne hinc hj hne
          have hge := ih (locs.length - locs[j]'hj) (by omega) (locs[j]'hj) rfl x htail
          omega
      · rw [traceCycle, dite_eq_left hj, dite_eq_right hne]
        intro x hx; simp at hx; omega
    · rw [traceCycle_of_ge hinc (by omega)]
      intro x hx; simp at hx; omega

private lemma mem_traceCycle_gt_of_tail {locs : List ℕ} (hinc : locs.Pairwise (· < ·)) {j : ℕ}
    (hj : j < locs.length) (hne : locs[j]'hj ≠ j) {x : ℕ}
    (hx : x ∈ traceCycle locs hinc (locs[j]'hj)) : j < x := by
  have hlt := lt_getElem_of_ne hinc hj hne
  have hge := mem_traceCycle_ge_start hinc (locs[j]'hj) x hx
  omega

/-- Every cycle returned by `traceCycle` is strictly increasing (hence `Nodup`). -/
theorem traceCycle_pairwise_lt {locs : List ℕ} (hinc : locs.Pairwise (· < ·)) (j : ℕ) :
    (traceCycle locs hinc j).Pairwise (· < ·) := by
  induction hd : locs.length - j using Nat.strong_induction_on generalizing j with
  | ind m ih =>
    by_cases hj : j < locs.length
    · by_cases hne : locs[j]'hj ≠ j
      · rw [traceCycle_step hinc hj hne, List.pairwise_cons]
        have hlt := lt_getElem_of_ne hinc hj hne
        exact ⟨fun x hx => mem_traceCycle_gt_of_tail hinc hj hne hx,
          ih (locs.length - locs[j]'hj) (by omega) (locs[j]'hj) rfl⟩
      · rw [traceCycle, dite_eq_left hj, dite_eq_right hne]; simp
    · rw [traceCycle_of_ge hinc (by omega)]; simp

theorem sparsePermCycles_pairwise_lt {locs : List ℕ} (hinc : locs.Pairwise (· < ·)) :
    ∀ c ∈ sparsePermCycles locs hinc, c.Pairwise (· < ·) := by
  intro c hc
  rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
  exact traceCycle_pairwise_lt hinc i

theorem sparsePermCycles_nodup {locs : List ℕ} (hinc : locs.Pairwise (· < ·)) :
    ∀ c ∈ sparsePermCycles locs hinc, c.Nodup :=
  fun c hc => (sparsePermCycles_pairwise_lt hinc c hc).imp fun h => Nat.ne_of_lt h

private lemma traceCycle_nonempty {locs : List ℕ} (hinc : locs.Pairwise (· < ·)) (j : ℕ) :
    traceCycle locs hinc j ≠ [] := by
  by_cases hj : j < locs.length
  · by_cases hne : locs[j]'hj ≠ j
    · rw [traceCycle_step hinc hj hne]; exact List.cons_ne_nil _ _
    · rw [traceCycle, dite_eq_left hj, dite_eq_right hne]; exact List.cons_ne_nil _ _
  · rw [traceCycle_of_ge hinc (by omega)]; exact List.cons_ne_nil _ _

/-- Every cycle in `sparsePermCycles` has length `≥ 2`. -/
theorem sparsePermCycles_length_ge_two {locs : List ℕ} (hinc : locs.Pairwise (· < ·)) :
    ∀ c ∈ sparsePermCycles locs hinc, 2 ≤ c.length := by
  intro c hc
  rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
  obtain ⟨hilt, _, hne⟩ := mem_sparsePermStarts_iff.mp hi
  rw [traceCycle_step hinc hilt hne, List.length_cons]
  have hne' := traceCycle_nonempty hinc (locs[i]'hilt)
  have hpos : 0 < (traceCycle locs hinc (locs[i]'hilt)).length := List.length_pos_of_ne_nil hne'
  omega

/-- Every element appearing in `traceCycle locs hinc j` (for `j < N`) is `< N`, provided all
entries of `locs` are `< N`. -/
theorem traceCycle_lt {locs : List ℕ} (hinc : locs.Pairwise (· < ·)) {N : ℕ}
    (hN : ∀ x ∈ locs, x < N) (j : ℕ) (hjN : j < N) :
    ∀ x ∈ traceCycle locs hinc j, x < N := by
  induction hd : locs.length - j using Nat.strong_induction_on generalizing j with
  | ind m ih =>
    by_cases hj : j < locs.length
    · by_cases hne : locs[j]'hj ≠ j
      · rw [traceCycle_step hinc hj hne]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htail
        · exact hjN
        · have hlt := lt_getElem_of_ne hinc hj hne
          exact ih (locs.length - locs[j]'hj) (by omega) (locs[j]'hj)
            (hN _ (List.getElem_mem hj)) rfl x htail
      · rw [traceCycle, dite_eq_left hj, dite_eq_right hne]
        intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hjN
    · rw [traceCycle_of_ge hinc (by omega)]
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hjN

theorem sparsePermCycles_lt {locs : List ℕ} (hinc : locs.Pairwise (· < ·)) {N : ℕ}
    (hN : ∀ x ∈ locs, x < N) (hdN : locs.length ≤ N) :
    ∀ c ∈ sparsePermCycles locs hinc, ∀ x ∈ c, x < N := by
  intro c hc x hx
  rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
  obtain ⟨hilt, _, _⟩ := mem_sparsePermStarts_iff.mp hi
  exact traceCycle_lt hinc hN i (by omega) x hx

/-- Every non-starting element `x` of `traceCycle locs hinc i` has a unique predecessor `y < d`
in `traceCycle locs hinc i` with `locs[y] = x` and `y < x`. -/
private lemma traceCycle_pred_of_mem_ne {locs : List ℕ} (hinc : locs.Pairwise (· < ·)) (j : ℕ)
    {x : ℕ} (hx : x ∈ traceCycle locs hinc j) (hnej : x ≠ j) :
    ∃ (y : ℕ) (hy : y < locs.length),
      y ∈ traceCycle locs hinc j ∧ locs[y]'hy ≠ y ∧ locs[y]'hy = x := by
  induction hd : locs.length - j using Nat.strong_induction_on generalizing j with
  | ind m ih =>
    by_cases hj : j < locs.length
    · by_cases hne : locs[j]'hj ≠ j
      · rw [traceCycle_step hinc hj hne] at hx ⊢
        rcases List.mem_cons.mp hx with rfl | htail
        · exact (hnej rfl).elim
        · by_cases hxeq : x = locs[j]'hj
          · exact ⟨j, hj, List.mem_cons_self, hne, hxeq.symm⟩
          · have hlt := lt_getElem_of_ne hinc hj hne
            obtain ⟨y, hy, hymem, hyne, hyeq⟩ :=
              ih (locs.length - locs[j]'hj) (by omega) (locs[j]'hj) htail hxeq rfl
            exact ⟨y, hy, List.mem_cons_of_mem _ hymem, hyne, hyeq⟩
      · rw [traceCycle, dite_eq_left hj, dite_eq_right hne] at hx
        simp only [List.mem_singleton] at hx; exact (hnej hx).elim
    · rw [traceCycle_of_ge hinc (by omega)] at hx
      simp only [List.mem_singleton] at hx; exact (hnej hx).elim

/-- Distinct starting indices in `sparsePermStarts` produce pairwise disjoint cycles. -/
theorem traceCycle_disjoint_of_starts {locs : List ℕ} (hinc : locs.Pairwise (· < ·))
    {i₁ i₂ : ℕ} (hi₁ : i₁ ∈ sparsePermStarts locs) (hi₂ : i₂ ∈ sparsePermStarts locs)
    {x : ℕ} (hx₁ : x ∈ traceCycle locs hinc i₁) (hx₂ : x ∈ traceCycle locs hinc i₂) :
    i₁ = i₂ := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    obtain ⟨_, hnot₁, _⟩ := mem_sparsePermStarts_iff.mp hi₁
    obtain ⟨_, hnot₂, _⟩ := mem_sparsePermStarts_iff.mp hi₂
    by_cases h1 : x = i₁
    · by_cases h2 : x = i₂
      · omega
      · obtain ⟨y, hy, _, _, hyeq⟩ := traceCycle_pred_of_mem_ne hinc i₂ hx₂ h2
        exact (hnot₁ (h1 ▸ hyeq ▸ List.getElem_mem hy)).elim
    · by_cases h2 : x = i₂
      · obtain ⟨y, hy, _, _, hyeq⟩ := traceCycle_pred_of_mem_ne hinc i₁ hx₁ h1
        exact (hnot₂ (h2 ▸ hyeq ▸ List.getElem_mem hy)).elim
      · obtain ⟨y₁, hy₁, hmem₁, hyne₁, hyeq₁⟩ := traceCycle_pred_of_mem_ne hinc i₁ hx₁ h1
        obtain ⟨y₂, hy₂, hmem₂, _, hyeq₂⟩ := traceCycle_pred_of_mem_ne hinc i₂ hx₂ h2
        have hy_eq : y₁ = y₂ := by
          have hnd : locs.Nodup := hinc.imp fun h => Nat.ne_of_lt h
          exact (List.Nodup.getElem_inj_iff hnd).mp (hyeq₁.trans hyeq₂.symm)
        have hlt : y₁ < x := hyeq₁ ▸ lt_getElem_of_ne hinc hy₁ hyne₁
        exact ih y₁ hlt hmem₁ (hy_eq ▸ hmem₂)

/-- Every cycle in `sparsePermCycles` is pairwise disjoint from every other cycle in the list. -/
theorem sparsePermCycles_disjoint {locs : List ℕ} (hinc : locs.Pairwise (· < ·)) :
    (sparsePermCycles locs hinc).Pairwise List.Disjoint := by
  rw [sparsePermCycles, List.pairwise_map]
  have hnd : (sparsePermStarts locs).Nodup := (List.nodup_range).filter _
  refine (List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_)
  intro x hx₁ hx₂
  have hneq : (sparsePermStarts locs)[a]'ha ≠ (sparsePermStarts locs)[b]'hb :=
    fun h => Nat.ne_of_lt hab ((List.Nodup.getElem_inj_iff hnd).mp h)
  exact hneq (traceCycle_disjoint_of_starts hinc (List.getElem_mem ha) (List.getElem_mem hb)
    hx₁ hx₂)

/-- Every non-fixed `x < d` belongs to `traceCycle locs hinc i` for some `i ∈ sparsePermStarts`. -/
private lemma exists_start_mem_traceCycle {locs : List ℕ} (hinc : locs.Pairwise (· < ·)) :
    ∀ (x : ℕ) (hx : x < locs.length), locs[x]'hx ≠ x →
      ∃ i ∈ sparsePermStarts locs, x ∈ traceCycle locs hinc i := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro hx hne
    by_cases hmem : x ∈ locs
    · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
      have hkx : k < x := by
        have hle := self_le_getElem_of_pairwise_lt hinc hk
        have hne_kx : k ≠ x := fun h => hne (by subst h; exact hkeq)
        omega
      have hkne : locs[k]'hk ≠ k := by omega
      obtain ⟨i, hi, hk_in⟩ := ih k hkx hk hkne
      refine ⟨i, hi, ?_⟩
      -- Since `k ∈ traceCycle i` and `k < d, locs[k] ≠ k`, `locs[k] = x` lies in `traceCycle i`.
      have hstep : ∀ (j : ℕ), k ∈ traceCycle locs hinc j → locs[k]'hk ∈ traceCycle locs hinc j := by
        intro j
        induction hd : locs.length - j using Nat.strong_induction_on generalizing j with
        | ind m ihj =>
          intro hkj
          by_cases hj : j < locs.length
          · by_cases hjne : locs[j]'hj ≠ j
            · rw [traceCycle_step hinc hj hjne] at hkj ⊢
              rcases List.mem_cons.mp hkj with hkj_eq | htail
              · subst hkj_eq
                refine List.mem_cons_of_mem _ ?_
                by_cases hj2 : locs[k]'hk < locs.length
                · by_cases hj2ne : locs[locs[k]'hk]'hj2 ≠ locs[k]'hk
                  · rw [traceCycle_step hinc hj2 hj2ne]; exact List.mem_cons_self
                  · rw [traceCycle, dite_eq_left hj2, dite_eq_right hj2ne]; exact List.mem_cons_self
                · rw [traceCycle_of_ge hinc (by omega)]; exact List.mem_cons_self
              · have hlt := lt_getElem_of_ne hinc hj hjne
                exact List.mem_cons_of_mem _
                  (ihj (locs.length - locs[j]'hj) (by omega) (locs[j]'hj) rfl htail)
            · rw [traceCycle, dite_eq_left hj, dite_eq_right hjne] at hkj
              simp only [List.mem_singleton] at hkj
              subst hkj
              exact (hkne (not_not.mp hjne)).elim
          · rw [traceCycle_of_ge hinc (by omega)] at hkj
            simp only [List.mem_singleton] at hkj; omega
      exact hkeq ▸ hstep i hk_in
    · refine ⟨x, mem_sparsePermStarts_iff.mpr ⟨hx, hmem, hne⟩, ?_⟩
      rw [traceCycle_step hinc hx hne]
      exact List.mem_cons_self

/-- On any element `x < d` belonging to `traceCycle locs hinc j` (with `locs[x] ≠ x`),
`(traceCycle locs hinc j).formPerm x = locs[x]`. -/
private lemma traceCycle_formPerm_apply_of_lt {locs : List ℕ} (hinc : locs.Pairwise (· < ·))
    (j : ℕ) {x : ℕ} (hx : x < locs.length) (hne : locs[x]'hx ≠ x)
    (hmem : x ∈ traceCycle locs hinc j) :
    (traceCycle locs hinc j).formPerm x = locs[x]'hx := by
  induction hd : locs.length - j using Nat.strong_induction_on generalizing j with
  | ind m ih =>
    by_cases hj : j < locs.length
    · by_cases hjne : locs[j]'hj ≠ j
      · have hpw := traceCycle_pairwise_lt hinc j
        have hnd : (traceCycle locs hinc j).Nodup := hpw.imp fun h => Nat.ne_of_lt h
        rw [traceCycle_step hinc hj hjne] at hmem hnd ⊢
        rcases List.mem_cons.mp hmem with hxj | htail
        · subst hxj
          cases htc : traceCycle locs hinc (locs[x]'hx) with
          | nil => exact (traceCycle_nonempty hinc (locs[x]'hx) htc).elim
          | cons y ys =>
            have hy : y = locs[x]'hx := by
              by_cases hj2 : locs[x]'hx < locs.length
              · by_cases hj2ne : locs[locs[x]'hx]'hj2 ≠ locs[x]'hx
                · rw [traceCycle_step hinc hj2 hj2ne] at htc; exact (List.cons.inj htc).1.symm
                · rw [traceCycle, dite_eq_left hj2, dite_eq_right hj2ne] at htc
                  exact (List.cons.inj htc).1.symm
              · rw [traceCycle_of_ge hinc (by omega)] at htc; exact (List.cons.inj htc).1.symm
            rw [htc] at hnd
            rw [List.formPerm_apply_head x y ys hnd, hy]
        · cases htc : traceCycle locs hinc (locs[j]'hj) with
          | nil => rw [htc] at htail; exact (List.not_mem_nil htail).elim
          | cons y ys =>
            have hy : y = locs[j]'hj := by
              by_cases hj2 : locs[j]'hj < locs.length
              · by_cases hj2ne : locs[locs[j]'hj]'hj2 ≠ locs[j]'hj
                · rw [traceCycle_step hinc hj2 hj2ne] at htc
                  exact (List.cons.inj htc).1.symm
                · rw [traceCycle, dite_eq_left hj2, dite_eq_right hj2ne] at htc
                  exact (List.cons.inj htc).1.symm
              · rw [traceCycle_of_ge hinc (by omega)] at htc
                exact (List.cons.inj htc).1.symm
            rw [List.formPerm_cons_cons, Equiv.Perm.mul_apply]
            have hlt := lt_getElem_of_ne hinc hj hjne
            have hrec := ih (locs.length - locs[j]'hj) (by omega) (locs[j]'hj) htail rfl
            rw [htc] at hrec
            rw [hrec]
            have hne1 : locs[x]'hx ≠ j := by
              have h1 := lt_getElem_of_ne hinc hx hne
              have h2 := mem_traceCycle_gt_of_tail hinc hj hjne htail
              omega
            have hne2 : locs[x]'hx ≠ y := by
              rw [hy]
              have h1 := lt_getElem_of_ne hinc hx hne
              have h2 := mem_traceCycle_ge_start hinc (locs[j]'hj) x htail
              omega
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      · rw [traceCycle, dite_eq_left hj, dite_eq_right hjne] at hmem
        simp only [List.mem_singleton] at hmem
        subst hmem
        exact (hne (not_not.mp hjne)).elim
    · rw [traceCycle_of_ge hinc (by omega)] at hmem
      simp only [List.mem_singleton] at hmem; omega

/-- No fixed point `x < d` (with `locs[x] = x`) appears in any cycle of `sparsePermCycles`. -/
private lemma fixed_not_mem_sparsePermCycles {locs : List ℕ} (hinc : locs.Pairwise (· < ·))
    {x : ℕ} (hx : x < locs.length) (hfix : locs[x]'hx = x) :
    ∀ c ∈ sparsePermCycles locs hinc, x ∉ c := by
  intro c hc hmem
  rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
  obtain ⟨hilt, hnot, hine⟩ := mem_sparsePermStarts_iff.mp hi
  have hge := mem_traceCycle_ge_start hinc i x hmem
  have hfix_i := getElem_eq_self_of_le_fixed hinc hilt hx hge hfix
  exact hine hfix_i

private lemma permOfCycles_apply_of_notMem {α : Type*} [DecidableEq α] :
    ∀ (cs : List (List α)) (x : α), (∀ c ∈ cs, x ∉ c) → permOfCycles cs x = x
  | [], _, _ => by simp [permOfCycles_nil]
  | c :: cs, x, h => by
    rw [permOfCycles_cons, Equiv.Perm.mul_apply,
      List.formPerm_apply_of_notMem (h c List.mem_cons_self),
      permOfCycles_apply_of_notMem cs x (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]

private lemma permOfCycles_apply_of_disjoint_mem {α : Type*} [DecidableEq α]
    (cs : List (List α)) (hdisj : cs.Pairwise List.Disjoint)
    {c : List α} (hc : c ∈ cs) {x : α} (hx : x ∈ c) :
    permOfCycles cs x = c.formPerm x := by
  induction cs with
  | nil => exact (List.not_mem_nil hc).elim
  | cons c₀ rest ih =>
    obtain ⟨hc₀_disj, hrest_disj⟩ := List.pairwise_cons.mp hdisj
    rw [permOfCycles_cons, Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hc with rfl | htail
    · refine permOfCycles_apply_of_notMem rest (c.formPerm x) fun c' hc' => ?_
      exact hc₀_disj c' hc' (List.formPerm_apply_mem_of_mem hx)
    · have hx_not : x ∉ c₀ := fun hm => hc₀_disj c htail hm hx
      rw [List.formPerm_apply_of_notMem hx_not]
      exact ih hrest_disj htail

/-- **Correctness of Algorithm 4 (`SparsePerm`, `main.tex:328, 332-357`)**:
the cycle-decomposed permutation `sparsePermCycles locs hinc` maps `i ↦ locs[i]` for every
`i < locs.length`. -/
theorem permOfCycles_sparsePermCycles_apply {locs : List ℕ} (hinc : locs.Pairwise (· < ·))
    {i : ℕ} (hi : i < locs.length) :
    permOfCycles (sparsePermCycles locs hinc) i = locs[i]'hi := by
  by_cases hfix : locs[i]'hi = i
  · rw [permOfCycles_apply_of_notMem _ i (fixed_not_mem_sparsePermCycles hinc hi hfix), hfix]
  · obtain ⟨s, hs, himem⟩ := exists_start_mem_traceCycle hinc i hi hfix
    rw [permOfCycles_apply_of_disjoint_mem _ (sparsePermCycles_disjoint hinc)
      (List.mem_map_of_mem hs) himem]
    exact traceCycle_formPerm_apply_of_lt hinc s hi hfix himem

/-! ### Cycle-length sum bound `∑ M_k ≤ 2 d` (`main.tex:364-366`) -/

/-- Every element of `traceCycle locs hinc j` (for `j ∈ sparsePermStarts`) is either `< d`
(and non-fixed) or is the unique final endpoint `≥ d`. In fact, every `traceCycle` has exactly
one element `≥ d`, and `c.length - 1` elements `< d`. -/
private lemma traceCycle_count_ge_eq_one {locs : List ℕ} (hinc : locs.Pairwise (· < ·)) (j : ℕ)
    (hj_valid : ∀ hj : j < locs.length, locs[j]'hj ≠ j) :
    ((traceCycle locs hinc j).filter (fun x => decide (locs.length ≤ x))).length = 1 ∧
      ∀ x ∈ traceCycle locs hinc j, x < locs.length →
        ∃ hx : x < locs.length, locs[x]'hx ≠ x := by
  induction hd : locs.length - j using Nat.strong_induction_on generalizing j with
  | ind m ih =>
    by_cases hj : j < locs.length
    · have hne : locs[j]'hj ≠ j := hj_valid hj
      have hlt := lt_getElem_of_ne hinc hj hne
      have hvalid' : ∀ h' : locs[j]'hj < locs.length, locs[locs[j]'hj]'h' ≠ locs[j]'hj := fun h' =>
        Nat.ne_of_gt (getElem_ne_self_of_lt_getElem hinc hj h' (le_of_lt hlt) hlt)
      have hrec := ih (locs.length - locs[j]'hj) (by omega) (locs[j]'hj) hvalid' rfl
      rw [traceCycle_step hinc hj hne, List.filter_cons]
      have hnotge : decide (locs.length ≤ j) = false := decide_eq_false (by omega)
      rw [hnotge]
      refine ⟨hrec.1, fun x hx hxlt => ?_⟩
      rcases List.mem_cons.mp hx with rfl | htail
      · exact ⟨hj, hne⟩
      · exact hrec.2 x htail hxlt
    · rw [traceCycle_of_ge hinc (by omega), List.filter_cons, List.filter_nil]
      have hge : decide (locs.length ≤ j) = true := decide_eq_true (by omega)
      rw [hge]
      refine ⟨rfl, fun x hx hxlt => ?_⟩
      simp at hx; omega

private lemma sum_lengths_eq_starts_add_lt {locs : List ℕ} (hinc : locs.Pairwise (· < ·)) :
    ((sparsePermCycles locs hinc).map List.length).sum =
      (sparsePermStarts locs).length +
        ((sparsePermCycles locs hinc).flatten.filter
          (fun x => decide (x < locs.length))).length := by
  have h1 : ∀ c ∈ sparsePermCycles locs hinc,
      c.length = 1 + (c.filter (fun x => decide (x < locs.length))).length := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
    obtain ⟨hilt, _, hine⟩ := mem_sparsePermStarts_iff.mp hi
    have hge1 := (traceCycle_count_ge_eq_one hinc i fun _ => hine).1
    have hsplit : (traceCycle locs hinc i).length =
        ((traceCycle locs hinc i).filter (fun x => decide (x < locs.length))).length +
          ((traceCycle locs hinc i).filter (fun x => decide (locs.length ≤ x))).length := by
      have hcomp : ∀ x : ℕ, (!decide (x < locs.length)) = decide (locs.length ≤ x) := by
        intro x
        by_cases hx : x < locs.length
        · have hnot : ¬locs.length ≤ x := by omega
          simp [hx, hnot]
        · have hle : locs.length ≤ x := by omega
          simp [hx, hle]
      have h := List.length_eq_length_filter_add (f := fun x => decide (x < locs.length))
        (l := traceCycle locs hinc i)
      simp only [hcomp] at h
      exact h
    omega
  have hsum_flat : ∀ cs : List (List ℕ),
      (cs.flatten.filter (fun x => decide (x < locs.length))).length =
        (cs.map fun c => (c.filter (fun x => decide (x < locs.length))).length).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons c rest ih =>
      rw [List.flatten_cons, List.filter_append, List.length_append, List.map_cons,
        List.sum_cons, ih]
  rw [hsum_flat]
  have haux : ∀ cs : List (List ℕ),
      (∀ c ∈ cs, c.length = 1 + (c.filter (fun x => decide (x < locs.length))).length) →
      (cs.map List.length).sum =
        cs.length +
          (cs.map fun c => (c.filter (fun x => decide (x < locs.length))).length).sum := by
    intro cs hcs
    induction cs with
    | nil => simp
    | cons c rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hc := hcs c List.mem_cons_self
      have hr := ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))
      omega
  have := haux (sparsePermCycles locs hinc) h1
  simpa [sparsePermCycles] using this

private lemma flatten_sparsePermCycles_nodup {locs : List ℕ} (hinc : locs.Pairwise (· < ·)) :
    (sparsePermCycles locs hinc).flatten.Nodup :=
  List.nodup_flatten.mpr ⟨sparsePermCycles_nodup hinc, sparsePermCycles_disjoint hinc⟩

private lemma card_lt_in_flatten_eq {locs : List ℕ} (hinc : locs.Pairwise (· < ·)) :
    ((sparsePermCycles locs hinc).flatten.filter (fun x => decide (x < locs.length))).length =
      (Finset.univ.filter fun i : Fin locs.length => locs[i.val]'i.isLt ≠ i.val).card := by
  have hnd : ((sparsePermCycles locs hinc).flatten.filter
      (fun x => decide (x < locs.length))).Nodup :=
    (flatten_sparsePermCycles_nodup hinc).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  let S₁ := ((sparsePermCycles locs hinc).flatten.filter
    (fun x => decide (x < locs.length))).toFinset
  let S₂ := Finset.univ.filter fun i : Fin locs.length => locs[i.val]'i.isLt ≠ i.val
  have hbij : S₂.image Fin.val = S₁ := by
    ext x
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_filter, List.mem_flatten, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨i, hi⟩, hine, rfl⟩
      obtain ⟨s, hs, himem⟩ := exists_start_mem_traceCycle hinc i hi hine
      exact ⟨⟨traceCycle locs hinc s, List.mem_map_of_mem hs, himem⟩, hi⟩
    · rintro ⟨⟨c, hc, hxc⟩, hxlt⟩
      rcases List.mem_map.mp hc with ⟨s, hs, rfl⟩
      obtain ⟨_, _, hsne⟩ := mem_sparsePermStarts_iff.mp hs
      obtain ⟨_, hxne⟩ := (traceCycle_count_ge_eq_one hinc s fun _ => hsne).2 x hxc hxlt
      exact ⟨⟨x, hxlt⟩, hxne, rfl⟩
  change S₁.card = S₂.card
  rw [← hbij, Finset.card_image_of_injective _ Fin.val_injective]

/-- The number of cycles `n_c = (sparsePermStarts locs).length` equals `|{j < d | d ≤ locs[j]}|`
(because each cycle ends at a unique `locs[j] ≥ d`). -/
private lemma card_starts_eq_card_ge {locs : List ℕ} (hinc : locs.Pairwise (· < ·)) :
    (sparsePermStarts locs).length =
      (Finset.univ.filter fun i : Fin locs.length => locs.length ≤ locs[i.val]'i.isLt).card := by
  -- Every cycle has exactly one element `≥ d`, and those elements are precisely the entries of
  -- `locs` that are `≥ d`!
  have hnd_flat : (sparsePermCycles locs hinc).flatten.Nodup := flatten_sparsePermCycles_nodup hinc
  have hge_flat : ((sparsePermCycles locs hinc).flatten.filter
      (fun x => decide (locs.length ≤ x))).length = (sparsePermStarts locs).length := by
    have hsum : ∀ cs : List (List ℕ),
        (∀ c ∈ cs, (c.filter (fun x => decide (locs.length ≤ x))).length = 1) →
        (cs.flatten.filter (fun x => decide (locs.length ≤ x))).length = cs.length := by
      intro cs hcs
      induction cs with
      | nil => simp
      | cons c rest ih =>
        simp only [List.flatten_cons, List.filter_append, List.length_append, List.length_cons]
        rw [hcs c List.mem_cons_self, ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))]
        omega
    have := hsum (sparsePermCycles locs hinc) (fun c hc => by
      rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
      obtain ⟨_, _, hine⟩ := mem_sparsePermStarts_iff.mp hi
      exact (traceCycle_count_ge_eq_one hinc i fun _ => hine).1)
    simpa [sparsePermCycles] using this
  rw [← hge_flat, ← List.toFinset_card_of_nodup (hnd_flat.filter _)]
  let S₁ := ((sparsePermCycles locs hinc).flatten.filter
    (fun x => decide (locs.length ≤ x))).toFinset
  let S₂ := Finset.univ.filter fun i : Fin locs.length => locs.length ≤ locs[i.val]'i.isLt
  have hbij : S₂.image (fun i : Fin locs.length => locs[i.val]'i.isLt) = S₁ := by
    ext x
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_filter, List.mem_flatten, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨j, hj⟩, hjge, rfl⟩
      have hjne : locs[j]'hj ≠ j := by dsimp only at hjge; omega
      obtain ⟨s, hs, hjmem⟩ := exists_start_mem_traceCycle hinc j hj hjne
      have hsucc : locs[j]'hj ∈ traceCycle locs hinc s := by
        have hfp := traceCycle_formPerm_apply_of_lt hinc s hj hjne hjmem
        rw [← hfp]
        exact List.formPerm_apply_mem_of_mem hjmem
      exact ⟨⟨traceCycle locs hinc s, List.mem_map_of_mem hs, hsucc⟩, hjge⟩
    · rintro ⟨⟨c, hc, hxc⟩, hxge⟩
      rcases List.mem_map.mp hc with ⟨s, hs, rfl⟩
      obtain ⟨hslt, _, _⟩ := mem_sparsePermStarts_iff.mp hs
      have hne_xs : x ≠ s := by omega
      obtain ⟨y, hy, _, _, hyeq⟩ := traceCycle_pred_of_mem_ne hinc s hxc hne_xs
      exact ⟨⟨y, hy⟩, hyeq.symm ▸ hxge, hyeq⟩
  have hinj : Set.InjOn (fun i : Fin locs.length => locs[i.val]'i.isLt) S₂ := by
    intro a _ b _ hab
    have hnd : locs.Nodup := hinc.imp fun h => Nat.ne_of_lt h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
  change S₁.card = S₂.card
  rw [← hbij, Finset.card_image_of_injOn hinj]

/-- **Total cycle-length bound (`main.tex:365`)**:
`∑_k M_k ≤ 2 * d` for every strictly increasing location vector `locs` of length `d`. -/
theorem sparsePermCycles_sum_lengths_le {locs : List ℕ} (hinc : locs.Pairwise (· < ·)) :
    ((sparsePermCycles locs hinc).map List.length).sum ≤ 2 * locs.length := by
  rw [sum_lengths_eq_starts_add_lt hinc, card_starts_eq_card_ge hinc, card_lt_in_flatten_eq hinc]
  have h1 : (Finset.univ.filter fun i : Fin locs.length => locs.length ≤ locs[i.val]'i.isLt).card
      ≤ locs.length := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin locs.length)) _
  have h2 : (Finset.univ.filter fun i : Fin locs.length => locs[i.val]'i.isLt ≠ i.val).card
      ≤ locs.length := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin locs.length)) _
  omega

/-- **Exact worst-case characterization (`main.tex:365-366`)**:
`∑_k M_k = 2 * d` if and only if `locs[i] ≥ d` for every `i < d` (producing `d` disjoint
2-cycles `(i, locs[i])`). -/
theorem sparsePermCycles_sum_lengths_eq_two_mul_iff {locs : List ℕ}
    (hinc : locs.Pairwise (· < ·)) :
    ((sparsePermCycles locs hinc).map List.length).sum = 2 * locs.length ↔
      ∀ (i : ℕ) (hi : i < locs.length), locs.length ≤ locs[i]'hi := by
  rw [sum_lengths_eq_starts_add_lt hinc, card_starts_eq_card_ge hinc, card_lt_in_flatten_eq hinc]
  have h1 : (Finset.univ.filter fun i : Fin locs.length => locs.length ≤ locs[i.val]'i.isLt).card
      ≤ locs.length := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin locs.length)) _
  have h2 : (Finset.univ.filter fun i : Fin locs.length => locs[i.val]'i.isLt ≠ i.val).card
      ≤ locs.length := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin locs.length)) _
  constructor
  · intro heq i hi
    have hcard1 : (Finset.univ.filter fun j : Fin locs.length =>
        locs.length ≤ locs[j.val]'j.isLt).card = (Finset.univ : Finset (Fin locs.length)).card := by
      simp; omega
    have hfull : (Finset.univ.filter fun j : Fin locs.length =>
        locs.length ≤ locs[j.val]'j.isLt) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hcard1])
    have hmem : (⟨i, hi⟩ : Fin locs.length) ∈
        Finset.univ.filter fun j : Fin locs.length => locs.length ≤ locs[j.val]'j.isLt :=
      hfull.symm ▸ Finset.mem_univ _
    exact (Finset.mem_filter.mp hmem).2
  · intro hall
    have hfull1 : (Finset.univ.filter fun j : Fin locs.length =>
        locs.length ≤ locs[j.val]'j.isLt) = Finset.univ := by
      ext j; simp [hall j.val j.isLt]
    have hfull2 : (Finset.univ.filter fun j : Fin locs.length =>
        locs[j.val]'j.isLt ≠ j.val) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := hall j.val j.isLt; omega
    rw [hfull1, hfull2]
    simp; ring

/-! ### Bit-encoded cycles and Algorithm 5 (`PermGR`, `alg:gr-perm`, `main.tex:372-394`) -/

/-- Cycles from `sparsePermCycles` encoded as lists of `n`-bit strings. -/
def sparsePermBitCycles (n : ℕ) (locs : List ℕ) (hinc : locs.Pairwise (· < ·)) :
    List (List (Fin n → Bool)) :=
  (sparsePermCycles locs hinc).map (List.map (natToBits n))

theorem sparsePermBitCycles_nodup {n : ℕ} {locs : List ℕ} (hinc : locs.Pairwise (· < ·))
    (hN : ∀ x ∈ locs, x < 2 ^ n) (hdN : locs.length ≤ 2 ^ n) :
    ∀ c ∈ sparsePermBitCycles n locs hinc, c.Nodup := by
  intro c hc
  rcases List.mem_map.mp hc with ⟨c', hc', rfl⟩
  rw [List.nodup_map_iff_inj_on (sparsePermCycles_nodup hinc c' hc')]
  intro a ha b hb hab
  have ha' := sparsePermCycles_lt hinc hN hdN c' hc' a ha
  have hb' := sparsePermCycles_lt hinc hN hdN c' hc' b hb
  have := congrArg bitsToNat hab
  rwa [bitsToNat_natToBits ha', bitsToNat_natToBits hb'] at this

private lemma formPerm_map_natToBits {n : ℕ} (c : List ℕ) (hlt : ∀ x ∈ c, x < 2 ^ n)
    (y : Fin n → Bool) :
    (c.map (natToBits n)).formPerm y = natToBits n (c.formPerm (bitsToNat y)) := by
  induction c generalizing y with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      have ha : a < 2 ^ n := hlt a List.mem_cons_self
      have hb : b < 2 ^ n := hlt b (List.mem_cons_of_mem _ List.mem_cons_self)
      have hrest : ∀ x ∈ b :: tail, x < 2 ^ n := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
      rw [List.map_cons, List.map_cons, List.formPerm_cons_cons, List.formPerm_cons_cons,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← List.map_cons, ih hrest y]
      set z := (b :: tail).formPerm (bitsToNat y)
      have hlt_fp : z < 2 ^ n := by
        by_cases hm : bitsToNat y ∈ b :: tail
        · exact hrest _ (List.formPerm_apply_mem_of_mem hm)
        · dsimp only [z]; rw [List.formPerm_apply_of_notMem hm]; exact bitsToNat_lt y
      by_cases hza : z = a
      · rw [hza]; simp [Equiv.swap_apply_left]
      · by_cases hzb : z = b
        · rw [hzb]; simp [Equiv.swap_apply_right]
        · have hne1 : natToBits n z ≠ natToBits n a := fun h => hza (by
            have := congrArg bitsToNat h
            rwa [bitsToNat_natToBits hlt_fp, bitsToNat_natToBits ha] at this)
          have hne2 : natToBits n z ≠ natToBits n b := fun h => hzb (by
            have := congrArg bitsToNat h
            rwa [bitsToNat_natToBits hlt_fp, bitsToNat_natToBits hb] at this)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hza hzb]

private lemma permOfCycles_map_natToBits {n : ℕ} (cs : List (List ℕ))
    (hlt : ∀ c ∈ cs, ∀ x ∈ c, x < 2 ^ n) (y : Fin n → Bool) :
    permOfCycles (cs.map (List.map (natToBits n))) y =
      natToBits n (permOfCycles cs (bitsToNat y)) := by
  induction cs generalizing y with
  | nil => simp
  | cons c rest ih =>
    rw [List.map_cons, permOfCycles_cons, permOfCycles_cons, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, formPerm_map_natToBits c (hlt c List.mem_cons_self) y,
      ih (fun c' hc' => hlt c' (List.mem_cons_of_mem _ hc'))]
    have hlt_fp : c.formPerm (bitsToNat y) < 2 ^ n := by
      by_cases hm : bitsToNat y ∈ c
      · exact hlt c List.mem_cons_self _ (List.formPerm_apply_mem_of_mem hm)
      · rw [List.formPerm_apply_of_notMem hm]; exact bitsToNat_lt y
    rw [bitsToNat_natToBits hlt_fp]

theorem permOfCycles_sparsePermBitCycles_apply {n : ℕ} {locs : List ℕ}
    (hinc : locs.Pairwise (· < ·)) (hN : ∀ x ∈ locs, x < 2 ^ n) (hdN : locs.length ≤ 2 ^ n)
    {i : ℕ} (hi : i < locs.length) :
    permOfCycles (sparsePermBitCycles n locs hinc) (natToBits n i) = natToBits n (locs[i]'hi) := by
  rw [sparsePermBitCycles, permOfCycles_map_natToBits _ (sparsePermCycles_lt hinc hN hdN),
    bitsToNat_natToBits (by omega), permOfCycles_sparsePermCycles_apply hinc hi]

/-- Number of qubits `m = ⌈log₂ d⌉` needed to prepare the dense amplitude vector `|ψ̃⟩`
(`main.tex:317, 377`). -/
def SparseVector.denseQubits {n : ℕ} (s : SparseVector n) : ℕ := Nat.clog 2 s.sparsity

theorem SparseVector.denseQubits_le {n : ℕ} (s : SparseVector n) : s.denseQubits ≤ n :=
  (Nat.clog_le_iff_le_pow (by norm_num)).mpr s.sparsity_le_two_pow

theorem SparseVector.sparsity_le_two_pow_denseQubits {n : ℕ} (s : SparseVector n) :
    s.sparsity ≤ 2 ^ s.denseQubits :=
  Nat.le_pow_clog (by norm_num) s.sparsity

theorem SparseVector.two_pow_denseQubits_lt_two_mul {n : ℕ} (s : SparseVector n)
    (hd : 0 < s.sparsity) :
    2 ^ s.denseQubits < 2 * s.sparsity := by
  unfold SparseVector.denseQubits
  cases hm : Nat.clog 2 s.sparsity with
  | zero => simp; omega
  | succ k =>
    have hlt : 2 ^ k < s.sparsity := by
      by_contra hle
      push Not at hle
      have : Nat.clog 2 s.sparsity ≤ k := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
      omega
    rw [pow_succ']
    omega

/-- Dense `m`-qubit vector `|ψ̃⟩ = ∑_{i=0}^{d-1} φ_i |i⟩` (`main.tex:323-325`). -/
def SparseVector.denseCompact {n : ℕ} (s : SparseVector n) (z : Fin s.denseQubits → Bool) : ℂ :=
  if h : bitsToNat z < s.sparsity then (s.entries[bitsToNat z]'(s.sparsity_eq ▸ h)).2 else 0

/-- Wire embedding placing the `m`-qubit Grover–Rudolph circuit (`grWires m = m + (m - 1)`) into
the low `m` data qubits `n - m, …, n - 1` and the first `m - 1` work ancillas of `cycleWires n`. -/
def permGRDenseEmb (m n : ℕ) (hmn : m ≤ n) : Fin (grWires m) ↪ Fin (cycleWires n) :=
  ⟨fun q =>
    if hqlt : q.val < m then
      ⟨(n - m) + q.val, by
        have hcw : cycleWires n = n + 1 + (n - 1) := rfl
        omega⟩
    else
      ⟨n + 1 + (q.val - m), by
        have hq := q.isLt
        have hgw : grWires m = m + (m - 1) := rfl
        have hcw : cycleWires n = n + 1 + (n - 1) := rfl
        omega⟩, by
    intro a b hab
    have hval := congrArg Fin.val hab
    by_cases ha : a.val < m <;> by_cases hb : b.val < m <;>
      simp only [ha, hb, ↓reduceDIte] at hval <;> (apply Fin.ext; omega)⟩

private lemma permGRDenseEmb_apply_val_of_lt {m n : ℕ} (hmn : m ≤ n) {q : Fin (grWires m)}
    (hq : q.val < m) : (permGRDenseEmb m n hmn q).val = (n - m) + q.val := by
  change (if _ : q.val < m then (⟨(n - m) + q.val, _⟩ : Fin (cycleWires n)) else _).val = _
  rw [dite_eq_left hq]

/-- **Algorithm 5 (`PermGR`, `alg:gr-perm`, `main.tex:372-386`)**:
1. Prepare the dense `m`-qubit state `|ψ̃⟩` (`m = ⌈log₂ d⌉`) on the low `m` data qubits using
   Grover–Rudolph (leaving the top `n - m` data qubits and all ancillas in `|0⟩`).
2. Apply `permCircuit` for the cycle decomposition `sparsePermBitCycles n s.locations`. -/
noncomputable def permGRCircuit {n : ℕ} (s : SparseVector n) : Circuit (cycleWires n) :=
  Circuit.mapWires (permGRDenseEmb s.denseQubits n s.denseQubits_le)
      (denseGroverRudolph s.denseQubits s.denseCompact) ++
    permCircuit (sparsePermBitCycles n s.locations s.locations_strictlyIncreasing)

theorem permGRCircuit_isOver {n : ℕ} (s : SparseVector n) :
    (permGRCircuit s).IsOver ElementaryGateSet :=
  isOver_elementary_append
    (isOver_elementary_mapWires _ (denseGroverRudolph_isOver _ _))
    (permCircuit_isOver _)

theorem SparseVector.norm_denseCompact {n : ℕ} (s : SparseVector n) :
    ‖(WithLp.toLp 2 s.denseCompact : Qubits s.denseQubits)‖ =
      ‖(WithLp.toLp 2 s.toState : Qubits n)‖ := by
  have hsq : ‖(WithLp.toLp 2 s.denseCompact : Qubits s.denseQubits)‖ ^ 2 =
      ‖(WithLp.toLp 2 s.toState : Qubits n)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change ∑ z : Fin s.denseQubits → Bool, ‖s.denseCompact z‖ ^ 2 =
      ∑ x : Fin n → Bool, ‖s.toState x‖ ^ 2
    have hlhs : ∑ z : Fin s.denseQubits → Bool, ‖s.denseCompact z‖ ^ 2 =
        ∑ i : Fin s.sparsity, ‖(s.entries[i.val]'(s.sparsity_eq ▸ i.isLt)).2‖ ^ 2 := by
      have hsub : Finset.univ.image (fun i : Fin s.sparsity => natToBits s.denseQubits i.val) ⊆
          (Finset.univ : Finset (Fin s.denseQubits → Bool)) := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hilt : i.val < 2 ^ s.denseQubits :=
            lt_of_lt_of_le i.isLt s.sparsity_le_two_pow_denseQubits
          simp [SparseVector.denseCompact, bitsToNat_natToBits hilt, i.isLt]
        · intro a _ b _ hab
          have ha := lt_of_lt_of_le a.isLt s.sparsity_le_two_pow_denseQubits
          have hb := lt_of_lt_of_le b.isLt s.sparsity_le_two_pow_denseQubits
          have := congrArg bitsToNat hab
          rw [bitsToNat_natToBits ha, bitsToNat_natToBits hb] at this
          exact Fin.ext this
      · intro z _ hz
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hz
        have hnot : ¬(bitsToNat z < s.sparsity) := fun hlt =>
          hz ⟨bitsToNat z, hlt⟩ (natToBits_bitsToNat z)
        simp [SparseVector.denseCompact, hnot]
    have hrhs : ∑ x : Fin n → Bool, ‖s.toState x‖ ^ 2 =
        ∑ i : Fin s.sparsity, ‖(s.entries[i.val]'(s.sparsity_eq ▸ i.isLt)).2‖ ^ 2 := by
      have hsub : Finset.univ.image
          (fun i : Fin s.sparsity => natToBits n (s.entries[i.val]'(s.sparsity_eq ▸ i.isLt)).1) ⊆
          (Finset.univ : Finset (Fin n → Bool)) := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hi : i.val < s.entries.length := by rw [← s.sparsity_eq]; exact i.isLt
          have hmem : (s.entries[i.val].1, s.entries[i.val].2) ∈ s.entries := List.getElem_mem hi
          have hlt := s.lt_pow _ hmem
          rw [SparseVector.toState_natToBits s hlt,
            lookupSorted_mem s.strictlyIncreasing hmem]
        · intro a _ b _ hab
          have ha' : a.val < s.entries.length := by rw [← s.sparsity_eq]; exact a.isLt
          have hb' : b.val < s.entries.length := by rw [← s.sparsity_eq]; exact b.isLt
          have ha := s.lt_pow _ (List.getElem_mem ha')
          have hb := s.lt_pow _ (List.getElem_mem hb')
          have h1 := congrArg bitsToNat hab
          rw [bitsToNat_natToBits ha, bitsToNat_natToBits hb] at h1
          have hnd : s.locations.Nodup := s.locations_nodup
          have h2 : s.locations[a.val]'(by rw [s.locations_length]; exact a.isLt) =
              s.locations[b.val]'(by rw [s.locations_length]; exact b.isLt) := by
            rw [s.locations_getElem a.isLt, s.locations_getElem b.isLt]
            exact h1
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h2)
      · intro x _ hx
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hx
        have hnot : bitsToNat x ∉ s.locations := by
          intro hmem
          obtain ⟨p, hp, hpeq⟩ := s.mem_locations_iff.mp hmem
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
          exact hx ⟨i, s.sparsity_eq.symm ▸ hi⟩ (by rw [hpeq, natToBits_bitsToNat])
        have h0 : s.toState x = 0 := s.toState_eq_zero_of_notMem hnot
        simp [h0]
    rw [hlhs, hrhs]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

private lemma glue_permGRDenseEmb_grDataEmb {m n : ℕ} (hmn : m ≤ n) (z : Fin m → Bool) :
    glue (permGRDenseEmb m n hmn) (glue (grDataEmb m) z (fun _ => false)) (fun _ => false) =
      cycleBasis n (glue (blockEmb (n - m) (by omega)) z (fun _ => false)) false := by
  funext q
  by_cases hq : n - m ≤ q.val ∧ q.val < n
  · set j : Fin m := ⟨q.val - (n - m), by omega⟩
    have hq_eq : q = permGRDenseEmb m n hmn (grDataEmb m j) := by
      apply Fin.ext
      have hjm : (grDataEmb m j).val < m := by rw [grDataEmb_apply_val]; exact j.isLt
      rw [permGRDenseEmb_apply_val_of_lt hmn hjm, grDataEmb_apply_val]
      change q.val = (n - m) + (q.val - (n - m))
      omega
    conv_lhs => rw [hq_eq, glue_apply_emb, glue_apply_emb]
    have hq_data : q = cycleDataEmb n ⟨q.val, hq.2⟩ := Fin.ext (by rw [cycleDataEmb_apply_val])
    conv_rhs => rw [hq_data, cycleBasis_data]
    rw [glue_blockEmb_apply (by omega) z (fun _ => false)]
    have hcond : n - m ≤ (⟨q.val, hq.2⟩ : Fin n).val ∧
        (⟨q.val, hq.2⟩ : Fin n).val < n - m + m := by
      simp only; omega
    rw [dite_eq_left hcond]
  · have hrhs : cycleBasis n (glue (blockEmb (n - m) (by omega)) z (fun _ => false)) false q =
        false := by
      rw [cycleBasis_apply]
      split_ifs with hlt heq
      · rw [glue_blockEmb_apply (by omega) z (fun _ => false)]
        have hnot : ¬(n - m ≤ (⟨q.val, hlt⟩ : Fin n).val ∧
            (⟨q.val, hlt⟩ : Fin n).val < n - m + m) := by
          simp only; omega
        rw [dite_eq_right hnot]
      · rfl
      · rfl
    rw [hrhs]
    by_cases hmem : ∃ r : Fin (grWires m), permGRDenseEmb m n hmn r = q
    · obtain ⟨r, rfl⟩ := hmem
      rw [glue_apply_emb]
      by_cases hrm : r.val < m
      · exfalso
        apply hq
        rw [permGRDenseEmb_apply_val_of_lt hmn hrm]
        omega
      · rw [glue_of_not]
        intro i hi
        have := congrArg Fin.val hi
        rw [grDataEmb_apply_val] at this
        omega
    · rw [glue_of_not _ _ _ (forall_not_of_not_exists hmem)]

/-- **Main correctness theorem of Algorithm 5 (`PermGR`, `alg:gr-perm`, `main.tex:316-386`)**:
for every nonempty sparse vector `s : SparseVector n`, `permGRCircuit s` prepares
`(e^{iθ₀} / ‖s.toState‖) • s.toState` on the `n` data qubits with all `n` ancillas (`1` flag +
`n - 1` work) restored cleanly to `|0⟩`. -/
theorem permGRCircuit_correct {n : ℕ} (s : SparseVector n) (hd : 0 < s.sparsity) :
    let θ₀ : ℝ := -Complex.arg (coarseGrain s.denseCompact 0 (Nat.zero_le _) Fin.elim0)
    (permGRCircuit s).eval (ket (fun _ => false)) =
      embedState (cycleDataEmb n) (fun _ => false)
        ((Complex.exp (Complex.I * θ₀) / (‖(WithLp.toLp 2 s.toState : Qubits n)‖ : ℂ)) •
          WithLp.toLp 2 s.toState) := by
  dsimp only
  set m := s.denseQubits
  have hmn : m ≤ n := s.denseQubits_le
  set e := permGRDenseEmb m n hmn
  set θ₀ : ℝ := -Complex.arg (coarseGrain s.denseCompact 0 (Nat.zero_le m) Fin.elim0)
  have hdense_ne : WithLp.toLp 2 s.denseCompact ≠ (0 : Qubits m) := by
    intro h0
    have hnorm := s.norm_denseCompact
    rw [h0, norm_zero] at hnorm
    exact s.toState_ne_zero_of_pos hd (norm_eq_zero.mp hnorm.symm)
  -- Step 1: evaluate the embedded dense Grover–Rudolph circuit on `|0⟩`.
  have hket0 : ket (fun _ : Fin (cycleWires n) => false) =
      embedState e (fun _ => false) (ket (fun _ : Fin (grWires m) => false)) := by
    rw [embedState_ket]
    congr 1
    funext q
    by_cases hq : ∃ i, e i = q
    · obtain ⟨i, rfl⟩ := hq; rw [glue_apply_emb]
    · rw [glue_of_not _ _ _ (forall_not_of_not_exists hq)]
  rw [permGRCircuit, Circuit.eval_append, hket0, Circuit.eval_mapWires_embedState,
    denseGroverRudolph_correct hdense_ne]
  dsimp only
  rw [s.norm_denseCompact]
  -- Rewrite the intermediate embedded state in terms of `cycleDataEmb n`.
  set α : ℂ := Complex.exp (Complex.I * θ₀) / (‖(WithLp.toLp 2 s.toState : Qubits n)‖ : ℂ)
  set padded : Qubits n := embedState (blockEmb (n - m) (by omega)) (fun _ => false)
    (WithLp.toLp 2 s.denseCompact)
  have hmid : embedState e (fun _ => false)
      (embedState (grDataEmb m) (fun _ => false) (α • WithLp.toLp 2 s.denseCompact)) =
      embedState (cycleDataEmb n) (fun _ => false) (α • padded) := by
    rw [map_smul, map_smul, map_smul]
    congr 1
    conv_lhs => arg 2; rw [embedState_eq_sum]
    rw [map_sum]
    conv_rhs => arg 2; dsimp only [padded]; rw [embedState_eq_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, map_smul, embedState_ket, glue_permGRDenseEmb_grDataEmb hmn z,
      cycleBasis_false_eq_glue, embedState_ket]
  rw [hmid]
  -- Step 2: apply the cycle-decomposed permutation circuit.
  have hN : ∀ x ∈ s.locations, x < 2 ^ n := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := s.mem_locations_iff.mp hx
    exact s.lt_pow p hp
  have hdN : s.locations.length ≤ 2 ^ n := by
    rw [s.locations_length]
    exact s.sparsity_le_two_pow
  rw [permCircuit_eval_embedState _
      (sparsePermBitCycles_nodup s.locations_strictlyIncreasing hN hdN),
    map_smul, map_smul, map_smul]
  congr 2
  -- Show `unitaryEquiv (Gate.ofPerm σ) padded = WithLp.toLp 2 s.toState`.
  set σ := permOfCycles (sparsePermBitCycles n s.locations s.locations_strictlyIncreasing)
  have hpad_sum : padded = ∑ i : Fin s.sparsity,
      (s.entries[i.val]'(s.sparsity_eq ▸ i.isLt)).2 • ket (natToBits n i.val) := by
    rw [show padded = ∑ z : Fin m → Bool,
        s.denseCompact z • ket (glue (blockEmb (n - m) (by omega)) z (fun _ => false)) from
      embedState_eq_sum ..]
    have hsub : Finset.univ.image (fun i : Fin s.sparsity => natToBits m i.val) ⊆
        (Finset.univ : Finset (Fin m → Bool)) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hilt : i.val < 2 ^ m := lt_of_lt_of_le i.isLt s.sparsity_le_two_pow_denseQubits
        have hbits : glue (blockEmb (n - m) (by omega)) (natToBits m i.val) (fun _ => false) =
            natToBits n i.val := by
          apply bitsToNat_injective
          rw [bitsToNat_glue_blockEmb_false hmn, bitsToNat_natToBits hilt,
            bitsToNat_natToBits (lt_of_lt_of_le i.isLt s.sparsity_le_two_pow)]
        simp [SparseVector.denseCompact, bitsToNat_natToBits hilt, i.isLt, hbits]
      · intro a _ b _ hab
        have ha := lt_of_lt_of_le a.isLt s.sparsity_le_two_pow_denseQubits
        have hb := lt_of_lt_of_le b.isLt s.sparsity_le_two_pow_denseQubits
        have := congrArg bitsToNat hab
        rw [bitsToNat_natToBits ha, bitsToNat_natToBits hb] at this
        exact Fin.ext this
    · intro z _ hz
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hz
      have hnot : ¬(bitsToNat z < s.sparsity) := fun hlt =>
        hz ⟨bitsToNat z, hlt⟩ (natToBits_bitsToNat z)
      simp [SparseVector.denseCompact, hnot]
  have hst_sum : (WithLp.toLp 2 s.toState : Qubits n) =
      ∑ i : Fin s.sparsity,
        (s.entries[i.val]'(s.sparsity_eq ▸ i.isLt)).2 •
          ket (natToBits n (s.entries[i.val]'(s.sparsity_eq ▸ i.isLt)).1) := by
    rw [← sum_smul_ket (WithLp.toLp 2 s.toState)]
    have hsub : Finset.univ.image
        (fun i : Fin s.sparsity => natToBits n (s.entries[i.val]'(s.sparsity_eq ▸ i.isLt)).1) ⊆
        (Finset.univ : Finset (Fin n → Bool)) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hi : i.val < s.entries.length := by rw [← s.sparsity_eq]; exact i.isLt
        have hmem : (s.entries[i.val].1, s.entries[i.val].2) ∈ s.entries := List.getElem_mem hi
        have hlt := s.lt_pow _ hmem
        change s.toState (natToBits n (s.entries[i.val]'hi).1) • _ = _
        rw [SparseVector.toState_natToBits s hlt, lookupSorted_mem s.strictlyIncreasing hmem]
      · intro a _ b _ hab
        have ha' : a.val < s.entries.length := by rw [← s.sparsity_eq]; exact a.isLt
        have hb' : b.val < s.entries.length := by rw [← s.sparsity_eq]; exact b.isLt
        have ha := s.lt_pow _ (List.getElem_mem ha')
        have hb := s.lt_pow _ (List.getElem_mem hb')
        have h1 := congrArg bitsToNat hab
        rw [bitsToNat_natToBits ha, bitsToNat_natToBits hb] at h1
        have h2 : s.locations[a.val]'(by rw [s.locations_length]; exact a.isLt) =
            s.locations[b.val]'(by rw [s.locations_length]; exact b.isLt) := by
          rw [s.locations_getElem a.isLt, s.locations_getElem b.isLt]
          exact h1
        exact Fin.ext ((List.Nodup.getElem_inj_iff s.locations_nodup).mp h2)
    · intro x _ hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hx
      have hnot : bitsToNat x ∉ s.locations := by
        intro hmem
        obtain ⟨p, hp, hpeq⟩ := s.mem_locations_iff.mp hmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        exact hx ⟨i, s.sparsity_eq.symm ▸ hi⟩ (by rw [hpeq, natToBits_bitsToNat])
      change s.toState x • _ = 0
      rw [s.toState_eq_zero_of_notMem hnot, zero_smul]
  rw [hpad_sum, hst_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  congr 1
  have hσ_ket : unitaryEquiv (Gate.ofPerm σ) (ket (natToBits n i.val)) =
      ket (σ (natToBits n i.val)) := by
    ext z
    rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    simp [Gate.ofPerm_apply, ket_apply]
  rw [hσ_ket]
  have hloc_i : s.locations[i.val]'(by rw [s.locations_length]; exact i.isLt) =
      (s.entries[i.val]'(s.sparsity_eq ▸ i.isLt)).1 := s.locations_getElem i.isLt
  rw [← hloc_i]
  exact congrArg ket (permOfCycles_sparsePermBitCycles_apply s.locations_strictlyIncreasing hN hdN
    (by rw [s.locations_length]; exact i.isLt))

/-- **Main Permutation Grover–Rudolph gate-complexity theorem (`sec:perm_gr`, `main.tex:388-391`)**:
for `n ≥ 1` and any nonempty sparse vector `s` with sparsity `d = s.sparsity ≥ 1`, the total
elementary gate count of `permGRCircuit s` is linear in both `d` and `n`:
`(permGRCircuit s).length ≤ 38 * s.sparsity * n` (`O(d n)`). -/
theorem permGRCircuit_length_le {n : ℕ} (hn : 0 < n) (s : SparseVector n) (hd : 0 < s.sparsity) :
    (permGRCircuit s).length ≤ 38 * s.sparsity * n := by
  rw [permGRCircuit, List.length_append]
  have hdense : (Circuit.mapWires (permGRDenseEmb s.denseQubits n s.denseQubits_le)
      (denseGroverRudolph s.denseQubits s.denseCompact)).length ≤ 20 * s.sparsity * n := by
    simp only [Circuit.mapWires, List.length_map]
    have h1 := denseGroverRudolph_length_le s.denseQubits s.denseCompact
    have hm : s.denseQubits ≤ n := s.denseQubits_le
    have h2 : 2 ^ s.denseQubits ≤ 2 * s.sparsity :=
      le_of_lt (s.two_pow_denseQubits_lt_two_mul hd)
    have h3 : 4 * s.denseQubits + 6 ≤ 10 * n := by omega
    calc (denseGroverRudolph s.denseQubits s.denseCompact).length
        ≤ (4 * s.denseQubits + 6) * 2 ^ s.denseQubits := h1
      _ ≤ (10 * n) * (2 * s.sparsity) := Nat.mul_le_mul h3 h2
      _ = 20 * s.sparsity * n := by ring
  have hperm :
      (permCircuit (sparsePermBitCycles n s.locations s.locations_strictlyIncreasing)).length ≤
        18 * s.sparsity * n := by
    have h1 := permCircuit_length_le hn
      (sparsePermBitCycles n s.locations s.locations_strictlyIncreasing)
    have hsum : ((sparsePermBitCycles n s.locations s.locations_strictlyIncreasing).map
          List.length).sum =
        ((sparsePermCycles s.locations s.locations_strictlyIncreasing).map List.length).sum := by
      simp [sparsePermBitCycles, List.map_map, Function.comp_def]
    have h2 := sparsePermCycles_sum_lengths_le s.locations_strictlyIncreasing
    rw [hsum] at h1
    rw [s.locations_length] at h2
    calc (permCircuit (sparsePermBitCycles n s.locations s.locations_strictlyIncreasing)).length
        ≤ 9 * ((sparsePermCycles s.locations s.locations_strictlyIncreasing).map
            List.length).sum * n := h1
      _ ≤ 9 * (2 * s.sparsity) * n := by
          exact Nat.mul_le_mul_right n (Nat.mul_le_mul_left 9 h2)
      _ = 18 * s.sparsity * n := by ring
  nlinarith

/-- Classical complexity bound for `PermGR` (`main.tex:367-370, 428`): the combined classical
work of dense `FindAngles` on `⌈log₂ d⌉` qubits (`< 2 d`), `SparsePerm` (`≤ d + ∑ M_k ≤ 3 d`),
and `Cycle` circuit synthesis (`∑ M_k · n ≤ 2 d n`) is bounded by `7 * d * n` (`O(d n)`). -/
theorem permGR_classicalWork_le {n : ℕ} (hn : 0 < n) (s : SparseVector n) (hd : 0 < s.sparsity) :
    (2 ^ s.denseQubits) +
      (s.sparsity +
        ((sparsePermCycles s.locations s.locations_strictlyIncreasing).map List.length).sum) +
      ((sparsePermCycles s.locations s.locations_strictlyIncreasing).map List.length).sum * n ≤
      7 * s.sparsity * n := by
  have hpow : 2 ^ s.denseQubits ≤ 2 * s.sparsity := le_of_lt (s.two_pow_denseQubits_lt_two_mul hd)
  have hsum : ((sparsePermCycles s.locations s.locations_strictlyIncreasing).map List.length).sum ≤
      2 * s.sparsity := by
    have h := sparsePermCycles_sum_lengths_le s.locations_strictlyIncreasing
    rwa [s.locations_length] at h
  have hdn : s.sparsity ≤ s.sparsity * n := Nat.le_mul_of_pos_right s.sparsity hn
  nlinarith

/-- Non-degenerate intended-domain joint witness: a 4-qubit complex sparse vector with sparsity
`d = 3` supported at `{1, 2, 11}` (producing a nontrivial 4-cycle `(0 1 2 11)` under `SparsePerm`)
jointly satisfies the correctness and complexity hypotheses of both Sparse Grover–Rudolph and
Permutation Grover–Rudolph. -/
theorem sparseState_nondegenerate_witness :
    ∃ s : SparseVector 4,
      s.sparsity = 3 ∧
      (permGRCircuit s).IsOver ElementaryGateSet ∧
      (permGRCircuit s).length ≤ 38 * s.sparsity * 4 ∧
      (sparseGroverRudolph s).length ≤ s.sparsity * (2 * 4 ^ 2 + 6 * 4) := by
  let entries : List (ℕ × ℂ) := [(1, 1), (2, Complex.I), (11, (2 : ℂ) + Complex.I)]
  have hinc : (entries.map Prod.fst).Pairwise (· < ·) := by decide
  have hlt : ∀ p ∈ entries, p.1 < 2 ^ 4 := by
    intro p hp
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hne : ∀ p ∈ entries, p.2 ≠ 0 := by
    intro p hp
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact one_ne_zero
    · exact Complex.I_ne_zero
    · intro h
      have hre := congrArg Complex.re h
      norm_num at hre
  let s : SparseVector 4 := ⟨entries, hinc, hlt, hne⟩
  have hsp : s.sparsity = 3 := by rw [SparseVector.sparsity_eq]; rfl
  refine ⟨s, hsp, permGRCircuit_isOver s,
    permGRCircuit_length_le (by omega) s (by rw [hsp]; omega),
    sparseGroverRudolph_length_le s⟩

end Papers.arxiv_2310_19309
