module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Salvatierra, Juan G. Colonna, Mario
   Salvatierra, Alcides de C. Amorim Neto, "A note on improving the search of optimal prices in
   envy-free perfect matchings", arXiv:2308.12858, https://arxiv.org/abs/2308.12858. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12858.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.List
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Envy-Free Perfect Matchings: Mathematical Foundation

Formalization of Section 2 (`\label{sec:math}`, `main.tex:130-266`) of
Salvatierra, Colonna, Salvatierra, and Amorim Neto,
*A note on improving the search of optimal prices in envy-free perfect matchings*
(`arXiv:2308.12858`).

## Main results

* `IsEnvyFreePerfectMatching.isMaxWeightMatching` and
  `IsEnvyFreePerfectMatching.transfer_of_isMaxWeightMatching`: First Social Welfare Theorem
  (via `Cslib.GameTheory.CombinatorialAuction.IsWalrasianEquilibrium.welfare_le`) and invariance
  of envy-free prices across maximum-weight perfect matchings (`main.tex:134`).
* `lemma_max_diag`: **Lemma 2.1** (`\label{lemmamaxdiag}`, `main.tex:135-144`).
* `corollary_max_du`: **Corollary 2.2** (`\label{corollarymaxdu}`, `main.tex:148-156`).
* `lemma_utilities_of_feasible` and `lemma_utilities`: **Lemma 2.3** (`\label{lemmautilities}`,
  `main.tex:161-174`).
* `theorem_converge` and `theorem_converge_tendsto`: **Theorem 2.4** (`\label{theoremconverge}`,
  `main.tex:182-201`).
* `corollary_j0`: **Corollary 2.5** (`\label{corollaryj0}`, `main.tex:202-210`).
* `corollary_max_local`, `corollary_max_local_card`, `corollary_max_local_equiv`, and
  `corollary_max_local_strict`: **Corollary 2.6** (`\label{corolario:maxlocal}`,
  `main.tex:212-218`), proving both the literal statement and the stronger optimal-substructure
  statements that at least `t + 1` distinct consumers have reached their maximum utility by step
  `t` and a new consumer reaches its maximum at each pre-convergence iteration.
* `corollary_minimal`: **Corollary 2.7** (`\label{corollaryminimal}`, `main.tex:220-245`).
* `theorem_max_prices`: **Theorem 2.8** (`\label{theoremmaxprices}`, `main.tex:248-265`), proving
  envy-freeness, pointwise price maximality, and revenue optimality over all envy-free perfect
  matchings.
-/

public section

namespace Papers.arxiv_2308_12858

open Finset Matrix Filter
open Cslib.GameTheory.CombinatorialAuction

section WelfareAndTransfer

variable {ι : Type*} [Fintype ι]

/-- **First Social Welfare Theorem** for envy-free perfect matchings (`main.tex:134`): every
perfect matching supported by an envy-free price vector is a maximum-weight perfect matching.
Derived directly from `Cslib.GameTheory.CombinatorialAuction.IsWalrasianEquilibrium.welfare_le`. -/
theorem IsEnvyFreePerfectMatching.isMaxWeightMatching {V : Matrix ι ι ℝ} {p : ι → ℝ}
    {σ : Equiv.Perm ι} (h : IsEnvyFreePerfectMatching V p σ) :
    IsMaxWeightMatching V σ :=
  (isMaxWeightMatching_iff V σ).mpr fun τ ↦ by
    simpa only [welfare_permAllocation] using
      h.toWalrasianEquilibrium.welfare_le (permAllocation τ)

/-- Any two maximum-weight perfect matchings yield the exact same consumer utilities under any
envy-free price vector supporting one of them. -/
theorem IsEnvyFreePerfectMatching.utility_eq_of_isMaxWeightMatching {V : Matrix ι ι ℝ} {p : ι → ℝ}
    {τ σ : Equiv.Perm ι} (hτ : IsEnvyFreePerfectMatching V p τ) (hσ : IsMaxWeightMatching V σ)
    (i : ι) :
    V i (σ i) - p (σ i) = V i (τ i) - p (τ i) := by
  have hiff := (isEnvyFreePerfectMatching_iff V p τ).mp hτ
  have hle : ∀ k : ι, V k (σ k) - p (σ k) ≤ V k (τ k) - p (τ k) := fun k ↦ hiff.2.2 k (σ k)
  have hsum_eq :
      ∑ k : ι, (V k (σ k) - p (σ k)) = ∑ k : ι, (V k (τ k) - p (τ k)) := by
    have hw_eq : matchingWeight V σ = matchingWeight V τ :=
      le_antisymm (hτ.isMaxWeightMatching.le σ) (hσ.le τ)
    simp only [Finset.sum_sub_distrib, Equiv.sum_comp σ p, Equiv.sum_comp τ p]
    simpa only [matchingWeight_eq_sum] using congrArg (· - ∑ k : ι, p k) hw_eq
  exact (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hle k).mp hsum_eq i (Finset.mem_univ i)

/-- Every envy-free price vector supporting some perfect matching `τ` also supports any
maximum-weight perfect matching `σ` (`main.tex:134`). -/
theorem IsEnvyFreePerfectMatching.transfer_of_isMaxWeightMatching {V : Matrix ι ι ℝ} {p : ι → ℝ}
    {τ σ : Equiv.Perm ι} (hτ : IsEnvyFreePerfectMatching V p τ) (hσ : IsMaxWeightMatching V σ) :
    IsEnvyFreePerfectMatching V p σ := by
  rw [isEnvyFreePerfectMatching_iff] at hτ ⊢
  refine ⟨hτ.1, fun i ↦ ?_, fun i k ↦ ?_⟩
  · rw [IsEnvyFreePerfectMatching.utility_eq_of_isMaxWeightMatching
      ((isEnvyFreePerfectMatching_iff V p τ).mpr hτ) hσ i]
    exact hτ.2.1 i
  · rw [IsEnvyFreePerfectMatching.utility_eq_of_isMaxWeightMatching
      ((isEnvyFreePerfectMatching_iff V p τ).mpr hτ) hσ i]
    exact hτ.2.2 i k

end WelfareAndTransfer

/-! ### Walk-Weight Helpers -/

section WalkWeight

variable {ι : Type*}

/-- Sum of edge weights of a matrix `U` along the walk starting at `a` and visiting `l` in order. -/
private def walkWeight (U : Matrix ι ι ℝ) : ι → List ι → ℝ
  | _, [] => 0
  | a, b :: rest => U a b + walkWeight U b rest

@[simp]
private theorem walkWeight_nil (U : Matrix ι ι ℝ) (a : ι) : walkWeight U a [] = 0 := rfl

@[simp]
private theorem walkWeight_cons (U : Matrix ι ι ℝ) (a b : ι) (l : List ι) :
    walkWeight U a (b :: l) = U a b + walkWeight U b l := rfl

private theorem walkWeight_append_cons (U : Matrix ι ι ℝ) (a b : ι) (l₁ l₂ : List ι) :
    walkWeight U a (l₁ ++ b :: l₂) = walkWeight U a (l₁ ++ [b]) + walkWeight U b l₂ := by
  induction l₁ generalizing a with
  | nil => simp [walkWeight]
  | cons x xs ih =>
    simp only [List.cons_append, walkWeight_cons, ih x]
    ring

private theorem walkWeight_append_of_ne_nil (U : Matrix ι ι ℝ) (a : ι) (l₁ l₂ : List ι)
    (hl₁ : l₁ ≠ []) :
    walkWeight U a (l₁ ++ l₂) = walkWeight U a l₁ + walkWeight U (l₁.getLast hl₁) l₂ := by
  induction l₁ generalizing a with
  | nil => exact False.elim (hl₁ rfl)
  | cons x xs ih =>
    cases xs with
    | nil => simp [walkWeight]
    | cons y ys =>
      have hne : y :: ys ≠ [] := List.cons_ne_nil y ys
      rw [List.cons_append, walkWeight_cons, ih x hne, List.getLast_cons hne]
      simp only [walkWeight_cons]
      ring

private theorem walkWeight_append_replicate_last (U : Matrix ι ι ℝ)
    (hdiag : ∀ j, U j j = 0) (a : ι) (l : List ι) (m : ℕ) :
    walkWeight U a (l ++ List.replicate m ((a :: l).getLast (List.cons_ne_nil a l))) =
      walkWeight U a l := by
  cases l with
  | nil =>
    simp only [List.nil_append, List.getLast_singleton, walkWeight_nil]
    induction m with
    | zero => simp
    | succ m ih => simp [List.replicate_succ, hdiag a, ih]
  | cons x xs =>
    have hne : x :: xs ≠ [] := List.cons_ne_nil x xs
    rw [walkWeight_append_of_ne_nil U a (x :: xs) _ hne]
    simp only [List.getLast_cons hne]
    set last := (x :: xs).getLast hne
    have hrep : walkWeight U last (List.replicate m last) = 0 := by
      induction m with
      | zero => simp
      | succ m ih => simp [List.replicate_succ, hdiag last, ih]
    rw [hrep, add_zero]

private theorem exists_split_of_not_nodup {α : Type*} :
    ∀ {l : List α}, ¬ l.Nodup →
      ∃ l₁ b l₂ l₃, l = l₁ ++ b :: (l₂ ++ b :: l₃)
  | [], h => False.elim (h List.nodup_nil)
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    by_cases hx : x ∈ xs
    · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hx
      exact ⟨[], x, l₂, l₃, by simp⟩
    · have hxs : ¬ xs.Nodup := fun hnd ↦ h ⟨hx, hnd⟩
      obtain ⟨l₁, b, l₂, l₃, rfl⟩ := exists_split_of_not_nodup hxs
      exact ⟨x :: l₁, b, l₂, l₃, by simp⟩

private theorem walkWeight_closed_eq_sum (U : Matrix ι ι ℝ) (a : ι) (l : List ι) :
    walkWeight U a (l ++ [a]) =
      ∑ k : Fin (a :: l).length,
        U (a :: l)[k.1]
          ((a :: l)[(k.1 + 1) % (a :: l).length]'(Nat.mod_lt _ (Nat.succ_pos _))) := by
  have haux : ∀ (xs : List ι) (u : ι),
      walkWeight U u (xs ++ [a]) =
        U (u :: xs)[xs.length] a +
        ∑ k : Fin xs.length, U (u :: xs)[k.1] (u :: xs)[k.1 + 1] := by
    intro xs
    induction xs with
    | nil =>
      intro u
      simp [walkWeight]
    | cons y ys ih =>
      intro u
      simp only [List.cons_append, walkWeight_cons, ih y, List.length_cons,
        Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ]
      ring
  rw [haux l a]
  change U (a :: l)[l.length] a + ∑ k : Fin l.length, U (a :: l)[k.1] (a :: l)[k.1 + 1] =
    ∑ k : Fin (l.length + 1),
      U (a :: l)[k.1] ((a :: l)[(k.1 + 1) % (l.length + 1)]'(Nat.mod_lt _ (Nat.succ_pos _)))
  rw [Fin.sum_univ_castSucc, add_comm (∑ _ : Fin l.length, _)]
  congr 1
  · simp only [Fin.val_last, Nat.mod_self, List.getElem_cons_zero]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlt : k.1 + 1 < l.length + 1 := Nat.succ_lt_succ k.2
    simp [Nat.mod_eq_of_lt hlt]

private theorem walkWeight_add_last_le_of_feasible {U : Matrix ι ι ℝ}
    (hdiag : ∀ j, U j j = 0) {y : ι → ℝ} (hy : IsUtilityFeasible U y) :
    ∀ (a : ι) (l : List ι),
      walkWeight U a l + y ((a :: l).getLast (List.cons_ne_nil a l)) ≤ y a
  | a, [] => by simp
  | a, b :: rest => by
    have ih := walkWeight_add_last_le_of_feasible hdiag hy b rest
    have hab := hy.le_of_diag_zero hdiag a b
    have hne : b :: rest ≠ [] := List.cons_ne_nil b rest
    rw [walkWeight_cons, List.getLast_cons hne]
    linarith

private theorem walkWeight_take_add_drop (U : Matrix ι ι ℝ) (a : ι) (l : List ι)
    (r : ℕ) (hr : r ≤ l.length) :
    walkWeight U a l =
      walkWeight U a (l.take r) + walkWeight U ((a :: l)[r]'(by simp; omega)) (l.drop r) := by
  induction r generalizing a l with
  | zero => simp
  | succ r ih =>
    cases l with
    | nil => simp at hr
    | cons b rest =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hr
      simp only [List.take_succ_cons, List.drop_succ_cons, walkWeight_cons,
        List.getElem_cons_succ]
      rw [ih b rest hr]
      ring

private theorem getLast_cons_take (a : ι) (l : List ι) (r : ℕ) (hr : r ≤ l.length) :
    (a :: l.take r).getLast (List.cons_ne_nil a _) = (a :: l)[r]'(by simp; omega) := by
  induction r generalizing a l with
  | zero => simp
  | succ r ih =>
    cases l with
    | nil => simp at hr
    | cons b rest =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hr
      simp only [List.take_succ_cons, List.getLast_cons (List.cons_ne_nil b _),
        List.getElem_cons_succ]
      exact ih b rest hr

private theorem exists_nodup_walk_ge_aux {U : Matrix ι ι ℝ}
    (hcyc : ∀ (a : ι) (l : List ι), walkWeight U a (l ++ [a]) ≤ 0) :
    ∀ (bound : ℕ) (a : ι) (l : List ι), l.length ≤ bound →
      ∃ l' : List ι, (a :: l').Nodup ∧ l'.length ≤ l.length ∧
        (¬ (a :: l).Nodup → l'.length < l.length) ∧
        walkWeight U a l ≤ walkWeight U a l'
  | 0, a, l, hl => by
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)
    exact ⟨[], List.nodup_singleton a, le_rfl, fun h ↦ False.elim (h (List.nodup_singleton a)),
      le_rfl⟩
  | bound + 1, a, l, hl => by
    by_cases hnd : (a :: l).Nodup
    · exact ⟨l, hnd, le_rfl, fun h ↦ False.elim (h hnd), le_rfl⟩
    · rw [List.nodup_cons] at hnd
      by_cases ha : a ∈ l
      · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
        have hlen₂ : l₂.length ≤ bound := by simp at hl; omega
        obtain ⟨l', hnd', hle', _, hw'⟩ := exists_nodup_walk_ge_aux hcyc bound a l₂ hlen₂
        have hsplit : walkWeight U a (l₁ ++ a :: l₂) =
            walkWeight U a (l₁ ++ [a]) + walkWeight U a l₂ :=
          walkWeight_append_cons U a a l₁ l₂
        refine ⟨l', hnd', ?_, ?_, ?_⟩
        · simp; omega
        · intro _; simp; omega
        · linarith [hcyc a l₁]
      · have hnotnd : ¬ l.Nodup := fun h ↦ hnd ⟨ha, h⟩
        obtain ⟨l₁, b, l₂, l₃, rfl⟩ := exists_split_of_not_nodup hnotnd
        have hlen' : (l₁ ++ b :: l₃).length ≤ bound := by simp at hl ⊢; omega
        obtain ⟨l', hnd', hle', _, hw'⟩ :=
          exists_nodup_walk_ge_aux hcyc bound a (l₁ ++ b :: l₃) hlen'
        have hsplit : walkWeight U a (l₁ ++ b :: (l₂ ++ b :: l₃)) =
            walkWeight U a (l₁ ++ b :: l₃) + walkWeight U b (l₂ ++ [b]) := by
          rw [walkWeight_append_cons U a b l₁ (l₂ ++ b :: l₃),
            walkWeight_append_cons U b b l₂ l₃, walkWeight_append_cons U a b l₁ l₃]
          ring
        refine ⟨l', hnd', ?_, ?_, ?_⟩
        · simp at hle' ⊢; omega
        · intro _; simp at hle' ⊢; omega
        · linarith [hcyc b l₂]

private theorem exists_nodup_walk_ge {U : Matrix ι ι ℝ}
    (hcyc : ∀ (a : ι) (l : List ι), walkWeight U a (l ++ [a]) ≤ 0) (a : ι) (l : List ι) :
    ∃ l' : List ι, (a :: l').Nodup ∧ l'.length ≤ l.length ∧
      (¬ (a :: l).Nodup → l'.length < l.length) ∧
      walkWeight U a l ≤ walkWeight U a l' :=
  exists_nodup_walk_ge_aux hcyc l.length a l le_rfl

end WalkWeight

/-! ### Cycle Inequalities (Lemma 2.1 and Corollary 2.2) -/

section CycleInequalities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def revShiftEquiv (r : ℕ) (hr : 0 < r) : Fin r ≃ Fin r where
  toFun k := ⟨r - 1 - (k.1 + 1) % r, by have := Nat.mod_lt (k.1 + 1) hr; omega⟩
  invFun j := ⟨if j.1 = r - 1 then r - 1 else r - 2 - j.1, by split_ifs <;> omega⟩
  left_inv k := by
    ext
    dsimp only
    by_cases hlast : k.1 + 1 = r
    · have hmod : (k.1 + 1) % r = 0 := by rw [hlast, Nat.mod_self]
      simp only [hmod, Nat.sub_zero, ↓reduceIte]
      omega
    · have hlt : k.1 + 1 < r := by omega
      have hne : r - 1 - (k.1 + 1) ≠ r - 1 := by omega
      simp only [Nat.mod_eq_of_lt hlt, hne, ↓reduceIte]
      omega
  right_inv j := by
    ext
    dsimp only
    by_cases hlast : j.1 = r - 1
    · simp only [hlast, ↓reduceIte]
      rw [show r - 1 + 1 = r by omega, Nat.mod_self, Nat.sub_zero]
    · simp only [hlast, ↓reduceIte]
      have hlt : r - 2 - j.1 + 1 < r := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega

private theorem revShiftEquiv_succ_mod (r : ℕ) (hr : 0 < r) (k : Fin r) :
    ((revShiftEquiv r hr k).1 + 1) % r = r - 1 - k.1 := by
  simp only [revShiftEquiv, Equiv.coe_fn_mk]
  by_cases hlast : k.1 + 1 = r
  · have hmod : (k.1 + 1) % r = 0 := by rw [hlast, Nat.mod_self]
    rw [hmod, Nat.sub_zero, show r - 1 + 1 = r by omega, Nat.mod_self]
    omega
  · have hlt : k.1 + 1 < r := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hlt2 : r - 1 - (k.1 + 1) + 1 < r := by omega
    rw [Nat.mod_eq_of_lt hlt2]
    omega

private theorem list_nodup_cycle_le_diag {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (hσ : IsMaxWeightMatching V σ) (l : List ι) (hl : l ≠ []) (hnd : l.Nodup) :
    ∑ k : Fin l.length,
        permutedValuation V σ
          (l[(k.1 + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hl))) l[k.1] ≤
      ∑ k : Fin l.length, permutedValuation V σ l[k.1] l[k.1] := by
  set π : Equiv.Perm ι := l.formPerm
  set τ : Equiv.Perm ι := π⁻¹ * σ
  have hle : matchingWeight V τ ≤ matchingWeight V σ := hσ.le τ
  have hτ : matchingWeight V τ = ∑ j : ι, permutedValuation V σ (π j) j := by
    simp only [matchingWeight_eq_sum, permutedValuation_apply]
    have hcomp := Equiv.sum_comp τ.symm (fun i ↦ V i (τ i))
    rw [← hcomp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Equiv.apply_symm_apply]
    have hsymm : τ.symm j = σ.symm (π j) := by
      change (π⁻¹ * σ)⁻¹ j = σ⁻¹ (π j)
      simp [Equiv.Perm.mul_apply]
    rw [hsymm]
  have hσ_eq : matchingWeight V σ = ∑ j : ι, permutedValuation V σ j j := by
    simpa only [Matrix.trace, Matrix.diag_apply] using (trace_permutedValuation V σ).symm
  rw [hτ, hσ_eq] at hle
  have hsplit₁ :
      ∑ j : ι, permutedValuation V σ (π j) j =
        ∑ j ∈ l.toFinset, permutedValuation V σ (π j) j +
        ∑ j ∈ l.toFinsetᶜ, permutedValuation V σ (π j) j :=
    (Finset.sum_add_sum_compl l.toFinset _).symm
  have hsplit₂ :
      ∑ j : ι, permutedValuation V σ j j =
        ∑ j ∈ l.toFinset, permutedValuation V σ j j +
        ∑ j ∈ l.toFinsetᶜ, permutedValuation V σ j j :=
    (Finset.sum_add_sum_compl l.toFinset _).symm
  have hcompl :
      ∑ j ∈ l.toFinsetᶜ, permutedValuation V σ (π j) j =
        ∑ j ∈ l.toFinsetᶜ, permutedValuation V σ j j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hnot : j ∉ l := by simpa [Finset.mem_compl, List.mem_toFinset] using hj
    rw [List.formPerm_apply_of_notMem hnot]
  rw [hsplit₁, hsplit₂, hcompl] at hle
  have hfin :
      ∑ j ∈ l.toFinset, permutedValuation V σ (π j) j ≤
        ∑ j ∈ l.toFinset, permutedValuation V σ j j :=
    le_of_add_le_add_right hle
  have hsum_list : ∀ f : ι → ℝ,
      ∑ j ∈ l.toFinset, f j = ∑ k : Fin l.length, f l[k.1] := fun f ↦ by
    rw [List.sum_toFinset _ hnd, ← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hsum_list, hsum_list] at hfin
  refine le_trans (le_of_eq ?_) hfin
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [List.formPerm_apply_getElem l hnd k.1 k.2]

private theorem nodup_closed_walk_le_zero {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (hσ : IsMaxWeightMatching V σ) (a : ι) (l : List ι) (hnd : (a :: l).Nodup) :
    walkWeight (utilityMatrix (permutedValuation V σ)) a (l ++ [a]) ≤ 0 := by
  set V' := permutedValuation V σ
  set U := utilityMatrix V'
  set L := (a :: l).reverse
  have hLne : L ≠ [] := by simp [L]
  have hLnd : L.Nodup := List.nodup_reverse.mpr hnd
  have hlen : L.length = (a :: l).length := List.length_reverse
  have hdiag := list_nodup_cycle_le_diag hσ L hLne hLnd
  have hU_le :
      ∑ k : Fin L.length,
        U (L[(k.1 + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hLne))) L[k.1] ≤ 0 := by
    have hsub :
        ∑ k : Fin L.length,
          (V' (L[(k.1 + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hLne))) L[k.1] -
           V' L[k.1] L[k.1]) ≤ 0 := by
      rw [Finset.sum_sub_distrib]
      linarith
    simpa only [U, utilityMatrix_apply] using hsub
  rw [walkWeight_closed_eq_sum]
  refine le_trans (le_of_eq ?_) hU_le
  set m := (a :: l).length
  have hm : 0 < m := Nat.succ_pos l.length
  let e : Fin m ≃ Fin L.length := (revShiftEquiv m hm).trans (Fin.castOrderIso hlen.symm).toEquiv
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hget : ∀ (j : ℕ) (hj : j < m),
      (L[m - 1 - j]'(by omega)) = (a :: l)[j]'hj := fun j hj ↦ by
    simp only [L, List.getElem_reverse]
    congr 1
    omega
  have hk1 : (k.1 + 1) % m < m := Nat.mod_lt _ hm
  have hfirst : L[(e k).1] = (a :: l)[(k.1 + 1) % m]'hk1 :=
    hget ((k.1 + 1) % m) hk1
  have hstep : ((e k).1 + 1) % L.length = m - 1 - k.1 := by
    have heval : (e k).1 = (revShiftEquiv m hm k).1 := rfl
    rw [heval, hlen]
    exact revShiftEquiv_succ_mod m hm k
  have hsecond :
      (L[((e k).1 + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hLne))) =
        (a :: l)[k.1]'k.2 := by
    refine Eq.trans ?_ (hget k.1 k.2)
    congr 1
  rw [hfirst, hsecond]

private theorem walkWeight_closed_le_zero_aux {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (hσ : IsMaxWeightMatching V σ) :
    ∀ (bound : ℕ) (a : ι) (l : List ι), l.length ≤ bound →
      walkWeight (utilityMatrix (permutedValuation V σ)) a (l ++ [a]) ≤ 0
  | 0, a, l, hl => by
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)
    simp [walkWeight]
  | bound + 1, a, l, hl => by
    set U := utilityMatrix (permutedValuation V σ)
    by_cases hnd : (a :: l).Nodup
    · exact nodup_closed_walk_le_zero hσ a l hnd
    · rw [List.nodup_cons] at hnd
      by_cases ha : a ∈ l
      · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
        have hlen₁ : l₁.length ≤ bound := by simp at hl; omega
        have hlen₂ : l₂.length ≤ bound := by simp at hl; omega
        have h1 := walkWeight_closed_le_zero_aux hσ bound a l₁ hlen₁
        have h2 := walkWeight_closed_le_zero_aux hσ bound a l₂ hlen₂
        have hsplit : walkWeight U a ((l₁ ++ a :: l₂) ++ [a]) =
            walkWeight U a (l₁ ++ [a]) + walkWeight U a (l₂ ++ [a]) := by
          rw [List.append_assoc, List.cons_append, walkWeight_append_cons]
        linarith
      · have hnotnd : ¬ l.Nodup := fun h ↦ hnd ⟨ha, h⟩
        obtain ⟨l₁, b, l₂, l₃, rfl⟩ := exists_split_of_not_nodup hnotnd
        have hlen₁ : (l₁ ++ b :: l₃).length ≤ bound := by simp at hl ⊢; omega
        have hlen₂ : l₂.length ≤ bound := by simp at hl; omega
        have h1 := walkWeight_closed_le_zero_aux hσ bound a (l₁ ++ b :: l₃) hlen₁
        have h2 := walkWeight_closed_le_zero_aux hσ bound b l₂ hlen₂
        have hsplit :
            walkWeight U a ((l₁ ++ b :: (l₂ ++ b :: l₃)) ++ [a]) =
              walkWeight U a ((l₁ ++ b :: l₃) ++ [a]) + walkWeight U b (l₂ ++ [b]) := by
          rw [List.append_assoc, List.cons_append, List.append_assoc, List.cons_append,
            walkWeight_append_cons U a b l₁ (l₂ ++ b :: (l₃ ++ [a])),
            walkWeight_append_cons U b b l₂ (l₃ ++ [a]),
            List.append_assoc, List.cons_append,
            walkWeight_append_cons U a b l₁ (l₃ ++ [a])]
          ring
        linarith

private theorem walkWeight_closed_le_zero {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (hσ : IsMaxWeightMatching V σ) (a : ι) (l : List ι) :
    walkWeight (utilityMatrix (permutedValuation V σ)) a (l ++ [a]) ≤ 0 :=
  walkWeight_closed_le_zero_aux hσ l.length a l le_rfl

private theorem tuple_forward_cycle_U_le_zero {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (hσ : IsMaxWeightMatching V σ) {r : ℕ} (hr : 0 < r) (c : Fin r → ι) :
    ∑ k : Fin r,
      utilityMatrix (permutedValuation V σ) (c k) (c ⟨(k.1 + 1) % r, Nat.mod_lt _ hr⟩) ≤ 0 := by
  set a : ι := c ⟨0, hr⟩
  set l : List ι := List.ofFn fun k : Fin (r - 1) ↦ c ⟨k.1 + 1, by omega⟩
  have hlen : (a :: l).length = r := by
    simp only [l, List.length_cons, List.length_ofFn]
    omega
  have hget : ∀ (i : ℕ) (hi : i < r),
      ((a :: l)[i]'(by omega)) = c ⟨i, hi⟩ := by
    intro i hi
    cases i with
    | zero => rfl
    | succ j =>
      simp only [List.getElem_cons_succ, l, List.getElem_ofFn]
  have hclosed := walkWeight_closed_le_zero hσ a l
  rw [walkWeight_closed_eq_sum] at hclosed
  let e : Fin r ≃ Fin (a :: l).length := (Fin.castOrderIso hlen.symm).toEquiv
  rw [← Equiv.sum_comp e] at hclosed
  refine le_trans (le_of_eq ?_) hclosed
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (a :: l)[(e k).1] = c k := hget k.1 k.2
  have h2 :
      ((a :: l)[((e k).1 + 1) % (a :: l).length]'(Nat.mod_lt _ (Nat.succ_pos _))) =
        c ⟨(k.1 + 1) % r, Nat.mod_lt _ hr⟩ := by
    have hidx : ((e k).1 + 1) % (a :: l).length = (k.1 + 1) % r := by
      simp [e, hlen]
    refine Eq.trans ?_ (hget ((k.1 + 1) % r) (Nat.mod_lt _ hr))
    congr 1
  rw [h1, h2]

private theorem tuple_rev_cycle_U_le_zero {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (hσ : IsMaxWeightMatching V σ) {r : ℕ} (hr : 0 < r) (c : Fin r → ι) :
    ∑ k : Fin r,
      utilityMatrix (permutedValuation V σ) (c ⟨(k.1 + 1) % r, Nat.mod_lt _ hr⟩) (c k) ≤ 0 := by
  let cRev : Fin r → ι := fun k ↦ c ⟨r - 1 - k.1, by omega⟩
  have hfwd := tuple_forward_cycle_U_le_zero hσ hr cRev
  let e : Fin r ≃ Fin r := revShiftEquiv r hr
  rw [← Equiv.sum_comp e] at hfwd
  refine le_trans (le_of_eq ?_) hfwd
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg1 : cRev (e k) = c ⟨(k.1 + 1) % r, Nat.mod_lt _ hr⟩ := by
    simp only [cRev, e, revShiftEquiv, Equiv.coe_fn_mk]
    congr 1
    ext
    dsimp only
    have := Nat.mod_lt (k.1 + 1) hr
    omega
  have harg2 : cRev ⟨((e k).1 + 1) % r, Nat.mod_lt _ hr⟩ = c k := by
    have hstep : ((e k).1 + 1) % r = r - 1 - k.1 := revShiftEquiv_succ_mod r hr k
    dsimp only [cRev]
    congr 1
    ext
    dsimp only
    omega
  rw [harg1, harg2]

/-- **Lemma 2.1** (`\label{lemmamaxdiag}`, `main.tex:135-140`): for any nonempty cyclic tuple
`c : Fin r → ι` (in particular, any nonempty subset `{i₁, …, iᵣ} ⊆ I`) and `V' = Xᵀ * V` from a
maximum-weight perfect matching `σ`,
`v'_{i₂ i₁} + v'_{i₃ i₂} + ⋯ + v'_{iᵣ i_{r-1}} + v'_{i₁ iᵣ} ≤ v'_{i₁ i₁} + ⋯ + v'_{iᵣ iᵣ}`. -/
theorem lemma_max_diag {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι} (hσ : IsMaxWeightMatching V σ)
    {r : ℕ} (hr : 0 < r) (c : Fin r → ι) :
    ∑ k : Fin r, permutedValuation V σ (c ⟨(k.1 + 1) % r, Nat.mod_lt _ hr⟩) (c k) ≤
      ∑ k : Fin r, permutedValuation V σ (c k) (c k) := by
  have h := tuple_rev_cycle_U_le_zero hσ hr c
  simp only [utilityMatrix_apply, Finset.sum_sub_distrib] at h
  linarith

/-- **Corollary 2.2** (`\label{corollarymaxdu}`, `main.tex:148-151`): for any nonempty tuple
`c : Fin r → ι` and `𝒰 = (u_{ij})` with `u_{ij} = v'_{ij} - v'_{jj}`,
`u_{i₁ iᵣ} + ∑_{k=1}^{r-1} u_{i_{k+1} i_k} ≤ 0`. -/
theorem corollary_max_du {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι} (hσ : IsMaxWeightMatching V σ)
    {r : ℕ} (hr : 0 < r) (c : Fin r → ι) :
    utilityMatrix (permutedValuation V σ) (c ⟨0, hr⟩) (c ⟨r - 1, by omega⟩) +
      ∑ k : Fin (r - 1),
        utilityMatrix (permutedValuation V σ) (c ⟨k.1 + 1, by omega⟩) (c ⟨k.1, by omega⟩) ≤ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr)
  have h := tuple_rev_cycle_U_le_zero hσ hr c
  refine le_trans (le_of_eq ?_) h
  rw [Fin.sum_univ_castSucc, add_comm (∑ _ : Fin m, _)]
  congr 1
  · congr 1
    congr 1; ext; simp
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlt : k.1 + 1 < m + 1 := Nat.succ_lt_succ k.2
    congr 1
    congr 1; ext; simp [Nat.mod_eq_of_lt hlt]

end CycleInequalities

/-! ### Convergence, Zero Utility, Optimal Substructure, Minimality, and Optimal Prices -/

section ConvergenceAndPrices

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private theorem walkWeight_le_utilitySeq (U : Matrix ι ι ℝ) :
    ∀ (t : ℕ) (j : ι) (l : List ι), l.length = t → walkWeight U j l ≤ utilitySeq U t j
  | 0, j, l, hl => by
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero hl
    simp
  | t + 1, j, l, hl => by
    cases l with
    | nil => simp at hl
    | cons k rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      rw [walkWeight_cons]
      calc U j k + walkWeight U k rest
          ≤ U j k + utilitySeq U t k := add_le_add_right (walkWeight_le_utilitySeq U t k rest hl) _
        _ = utilitySeq U t k + U j k := add_comm _ _
        _ ≤ utilitySeq U (t + 1) j := add_le_utilitySeq_succ U t j k

private theorem exists_walkWeight_eq_utilitySeq (U : Matrix ι ι ℝ) :
    ∀ (t : ℕ) (j : ι), ∃ l : List ι, l.length = t ∧ walkWeight U j l = utilitySeq U t j
  | 0, j => ⟨[], rfl, by simp⟩
  | t + 1, j => by
    obtain ⟨k, hk⟩ := exists_utilitySeq_succ_eq U t j
    obtain ⟨rest, hlen, hw⟩ := exists_walkWeight_eq_utilitySeq U t k
    refine ⟨k :: rest, by simp [hlen], ?_⟩
    rw [walkWeight_cons, hw, add_comm, ← hk]

/-- **Lemma 2.3** (itemwise utility optimality from feasibility; `\label{lemmautilities}`,
`main.tex:161-174`): if `y` is utility-feasible for `𝒰 = utilityMatrix V'` and
`p_j = v'_{jj} - y_j`, then `y_j` equals buyer `j`'s utility `v'_{jj} - p_j` and is maximal over
all items `k ∈ ι`. -/
theorem lemma_utilities_of_feasible {V' : Matrix ι ι ℝ} {y : ι → ℝ}
    (hy : IsUtilityFeasible (utilityMatrix V') y) (j : ι) :
    V' j j - (V' j j - y j) = y j ∧
    0 ≤ V' j j - (V' j j - y j) ∧
    (∀ k : ι, V' j k - (V' k k - y k) ≤ V' j j - (V' j j - y j)) ∧
    y j = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ V' j k - (V' k k - y k)) := by
  have hval : V' j j - (V' j j - y j) = y j := by ring
  have hle : ∀ k : ι, V' j k - (V' k k - y k) ≤ V' j j - (V' j j - y j) := fun k ↦ by
    have hjk := hy.le_of_diag_zero (utilityMatrix_diag V') j k
    simp only [utilityMatrix_apply] at hjk
    linarith
  refine ⟨hval, hval.symm ▸ hy.nonneg j, hle, ?_⟩
  apply le_antisymm
  · exact hval ▸ Finset.le_sup' (f := fun k ↦ V' j k - (V' k k - y k)) (Finset.mem_univ j)
  · exact Finset.sup'_le _ _ fun k _ ↦ hval ▸ hle k

/-- **Theorem 2.4** (`\label{theoremconverge}`, `main.tex:182-201`):
for a maximum-weight perfect matching `σ`, the sequences `(y_j^{(t)})` stabilize in at most `n - 1`
steps: `y_j^{(t)} = y_j^{(n - 1)}` and `y_j^{(t + 1)} = y_j^{(t)}` for all `t ≥ n - 1` and `j`. -/
theorem theorem_converge [DecidableEq ι] {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (hσ : IsMaxWeightMatching V σ) :
    (∀ t ≥ Fintype.card ι - 1, ∀ j : ι,
      utilitySeq (utilityMatrix (permutedValuation V σ)) t j =
        utilitySeq (utilityMatrix (permutedValuation V σ)) (Fintype.card ι - 1) j) ∧
    (∀ t ≥ Fintype.card ι - 1, ∀ j : ι,
      utilitySeq (utilityMatrix (permutedValuation V σ)) (t + 1) j =
        utilitySeq (utilityMatrix (permutedValuation V σ)) t j) := by
  set U := utilityMatrix (permutedValuation V σ)
  have hdiag : ∀ j, U j j = 0 := utilityMatrix_diag (permutedValuation V σ)
  have hcyc : ∀ (a : ι) (l : List ι), walkWeight U a (l ++ [a]) ≤ 0 :=
    walkWeight_closed_le_zero hσ
  have hstab : ∀ t ≥ Fintype.card ι - 1, ∀ j : ι,
      utilitySeq U t j = utilitySeq U (Fintype.card ι - 1) j := by
    intro t ht j
    apply le_antisymm
    · obtain ⟨l, _, hwl⟩ := exists_walkWeight_eq_utilitySeq U t j
      obtain ⟨l', hnd', _, _, hle'⟩ := exists_nodup_walk_ge hcyc j l
      have hcard : (j :: l').length ≤ Fintype.card ι := hnd'.length_le_card
      have hl'len : l'.length ≤ Fintype.card ι - 1 := by
        simp only [List.length_cons] at hcard
        omega
      set pad := Fintype.card ι - 1 - l'.length
      set lPad := l' ++ List.replicate pad ((j :: l').getLast (List.cons_ne_nil j l'))
      have hpadLen : lPad.length = Fintype.card ι - 1 := by
        simp only [lPad, List.length_append, List.length_replicate, pad]
        omega
      have hpadWeight : walkWeight U j lPad = walkWeight U j l' :=
        walkWeight_append_replicate_last U hdiag j l' pad
      calc utilitySeq U t j = walkWeight U j l := hwl.symm
        _ ≤ walkWeight U j l' := hle'
        _ = walkWeight U j lPad := hpadWeight.symm
        _ ≤ utilitySeq U (Fintype.card ι - 1) j := walkWeight_le_utilitySeq U _ j lPad hpadLen
    · exact utilitySeq_mono hdiag j ht
  refine ⟨hstab, fun t ht j ↦ ?_⟩
  rw [hstab (t + 1) (Nat.le_succ_of_le ht) j, hstab t ht j]

/-- Topological convergence form of **Theorem 2.4** (`\label{theoremconverge}`, `main.tex:182-184`):
for every `j ∈ ι`, `y_j^{(t)} → optimalUtilities V σ j` as `t → ∞`. -/
theorem theorem_converge_tendsto [DecidableEq ι] {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (hσ : IsMaxWeightMatching V σ) (j : ι) :
    Tendsto (fun t ↦ utilitySeq (utilityMatrix (permutedValuation V σ)) t j)
      atTop (nhds (optimalUtilities V σ j)) := by
  refine tendsto_atTop_of_eventually_const (i₀ := Fintype.card ι - 1) ?_
  intro t ht
  rw [optimalUtilities_apply]
  exact (theorem_converge hσ).1 t ht j

/-- Every iterate `y_j^{(t)}` is bounded above by every utility-feasible vector `z`. -/
theorem utilitySeq_le_of_isUtilityFeasible {U : Matrix ι ι ℝ} (hdiag : ∀ j, U j j = 0)
    {z : ι → ℝ} (hz : IsUtilityFeasible U z) :
    ∀ (t : ℕ) (j : ι), utilitySeq U t j ≤ z j
  | 0, j => by simpa using hz.nonneg j
  | t + 1, j => by
    rw [utilitySeq_succ]
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    calc utilitySeq U t k + U j k
        ≤ z k + U j k := add_le_add_left (utilitySeq_le_of_isUtilityFeasible hdiag hz t k) _
      _ ≤ z j := hz.le_of_diag_zero hdiag j k

/-- **Corollary 2.7** (`\label{corollaryminimal}`, `main.tex:220-245`): for a maximum-weight perfect
matching `σ`, the limit `y = optimalUtilities V σ` is utility-feasible, lies componentwise below
every utility-feasible vector `z`, and is therefore the unique minimal nonnegative solution of
`(1)`. -/
theorem corollary_minimal [DecidableEq ι] {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (hσ : IsMaxWeightMatching V σ) :
    IsMinimalUtilityFeasible (utilityMatrix (permutedValuation V σ)) (optimalUtilities V σ) ∧
    ∀ z : ι → ℝ, IsUtilityFeasible (utilityMatrix (permutedValuation V σ)) z →
      ∀ j : ι, optimalUtilities V σ j ≤ z j := by
  set U := utilityMatrix (permutedValuation V σ)
  set y := optimalUtilities V σ
  have hdiag : ∀ j, U j j = 0 := utilityMatrix_diag (permutedValuation V σ)
  have hfeas : IsUtilityFeasible U y :=
    { nonneg := fun j ↦ by
        dsimp only [y]
        rw [optimalUtilities_apply]
        exact utilitySeq_nonneg hdiag (Fintype.card ι - 1) j
      diff_le := fun j k _ ↦ by
        have hstep := add_le_utilitySeq_succ U (Fintype.card ι - 1) j k
        have hconv := (theorem_converge hσ).2 (Fintype.card ι - 1) le_rfl j
        dsimp only [y]
        rw [optimalUtilities_apply, optimalUtilities_apply]
        linarith }
  have hleast : ∀ z : ι → ℝ, IsUtilityFeasible U z → ∀ j : ι, y j ≤ z j := fun z hz j ↦ by
    dsimp only [y]
    rw [optimalUtilities_apply]
    exact utilitySeq_le_of_isUtilityFeasible hdiag hz (Fintype.card ι - 1) j
  refine ⟨⟨hfeas, fun z hz hzy j ↦ le_antisymm (hzy j) (hleast z hz j)⟩, hleast⟩

/-- **Corollary 2.5** (`\label{corollaryj0}`, `main.tex:202-210`): there exists at least one
`j₀ ∈ ι` such that `y_{j₀}^{(t)} = 0` for all `t ∈ ℕ`. -/
theorem corollary_j0 [DecidableEq ι] {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (hσ : IsMaxWeightMatching V σ) :
    ∃ j₀ : ι, ∀ t : ℕ, utilitySeq (utilityMatrix (permutedValuation V σ)) t j₀ = 0 := by
  set U := utilityMatrix (permutedValuation V σ)
  set y := optimalUtilities V σ
  have hdiag : ∀ j, U j j = 0 := utilityMatrix_diag (permutedValuation V σ)
  obtain ⟨hmin, hleast⟩ := corollary_minimal hσ
  have hfeas : IsUtilityFeasible U y := hmin.feasible
  obtain ⟨j₀, _, hj₀min⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
  let z : ι → ℝ := fun j ↦ y j - y j₀
  have hz : IsUtilityFeasible U z :=
    { nonneg := fun j ↦ sub_nonneg.mpr (hj₀min j (Finset.mem_univ j))
      diff_le := fun j k hne ↦ by
        have hjk := hfeas.diff_le j k hne
        simp only [z]
        linarith }
  have hy0_le : y j₀ ≤ 0 := by
    have h := hleast z hz j₀
    simpa [z] using h
  have hy0_eq : y j₀ = 0 := le_antisymm hy0_le (hfeas.nonneg j₀)
  refine ⟨j₀, fun t ↦ ?_⟩
  apply le_antisymm
  · by_cases ht : t ≤ Fintype.card ι - 1
    · exact (utilitySeq_mono hdiag j₀ ht).trans_eq
        ((optimalUtilities_apply V σ j₀).symm.trans hy0_eq)
    · rw [(theorem_converge hσ).1 t (Nat.le_of_not_le ht) j₀, ← optimalUtilities_apply]
      exact hy0_eq.le
  · exact utilitySeq_nonneg hdiag t j₀

private theorem utilitySeq_le_optimal [DecidableEq ι] {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (hσ : IsMaxWeightMatching V σ) (t : ℕ) (j : ι) :
    utilitySeq (utilityMatrix (permutedValuation V σ)) t j ≤ optimalUtilities V σ j := by
  rw [optimalUtilities_apply]
  have hdiag := utilityMatrix_diag (permutedValuation V σ)
  by_cases ht : t ≤ Fintype.card ι - 1
  · exact utilitySeq_mono hdiag j ht
  · rw [(theorem_converge hσ).1 t (Nat.le_of_not_le ht) j]

private theorem optimal_substructure_path [DecidableEq ι] {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (hσ : IsMaxWeightMatching V σ) {j : ι} {t : ℕ}
    (hlt : utilitySeq (utilityMatrix (permutedValuation V σ)) t j < optimalUtilities V σ j) :
    ∃ (m : ℕ) (l : List ι), t < m ∧ l.length = m ∧ (j :: l).Nodup ∧
      ∀ (r : ℕ) (hr : r ≤ l.length),
        let v := (j :: l)[r]'(by simp; omega)
        utilitySeq (utilityMatrix (permutedValuation V σ)) (m - r) v = optimalUtilities V σ v ∧
        ∀ s < m - r,
          utilitySeq (utilityMatrix (permutedValuation V σ)) s v < optimalUtilities V σ v := by
  classical
  set U := utilityMatrix (permutedValuation V σ)
  set y := optimalUtilities V σ
  have hdiag : ∀ a, U a a = 0 := utilityMatrix_diag (permutedValuation V σ)
  have hfeas : IsUtilityFeasible U y := (corollary_minimal hσ).1.feasible
  have hex : ∃ m : ℕ, utilitySeq U m j = y j :=
    ⟨Fintype.card ι - 1, (optimalUtilities_apply V σ j).symm⟩
  set m := Nat.find hex
  have hm_eq : utilitySeq U m j = y j := Nat.find_spec hex
  have hm_min : ∀ s < m, utilitySeq U s j < y j := fun s hs ↦
    lt_of_le_of_ne (utilitySeq_le_optimal hσ s j) (Nat.find_min hex hs)
  have htm : t < m := by
    by_contra hle
    have hge : m ≤ t := Nat.le_of_not_lt hle
    have h1 : y j ≤ utilitySeq U t j := hm_eq ▸ utilitySeq_mono hdiag j hge
    linarith
  obtain ⟨l, hl_len, hwl⟩ := exists_walkWeight_eq_utilitySeq U m j
  rw [hm_eq] at hwl
  have hnd : (j :: l).Nodup := by
    by_contra hnotnd
    obtain ⟨l', _, _, hlt_len, hge_w⟩ :=
      exists_nodup_walk_ge (walkWeight_closed_le_zero hσ) j l
    have hltm : l'.length < m := by
      rw [← hl_len]
      exact hlt_len hnotnd
    have hle1 : y j ≤ utilitySeq U l'.length j := by
      calc y j = walkWeight U j l := hwl.symm
        _ ≤ walkWeight U j l' := hge_w
        _ ≤ utilitySeq U l'.length j := walkWeight_le_utilitySeq U l'.length j l' rfl
    linarith [hm_min l'.length hltm]
  refine ⟨m, l, htm, hl_len, hnd, fun r hr ↦ ?_⟩
  set v := (j :: l)[r]'(by simp; omega)
  have hsplit := walkWeight_take_add_drop U j l r hr
  have hlast := getLast_cons_take j l r hr
  have htele : walkWeight U j (l.take r) + y v ≤ y j := by
    simpa only [hlast] using walkWeight_add_last_le_of_feasible hdiag hfeas j (l.take r)
  have hdrop_len : (l.drop r).length = m - r := by simp [hl_len]
  have hdrop_le : walkWeight U v (l.drop r) ≤ utilitySeq U (m - r) v :=
    walkWeight_le_utilitySeq U (m - r) v (l.drop r) hdrop_len
  have hopt_le : utilitySeq U (m - r) v ≤ y v := utilitySeq_le_optimal hσ (m - r) v
  have hv_eq : utilitySeq U (m - r) v = y v := by linarith
  refine ⟨hv_eq, fun s hs ↦ ?_⟩
  by_contra hnotlt
  have hge_s : y v ≤ utilitySeq U s v := le_of_not_gt hnotlt
  obtain ⟨l₃, hl₃_len, hwl₃⟩ := exists_walkWeight_eq_utilitySeq U s v
  have htake_len : (l.take r).length = r := by simp [hr]
  have hcomb_len : (l.take r ++ l₃).length = r + s := by simp [htake_len, hl₃_len]
  have hcomb_w :
      walkWeight U j (l.take r ++ l₃) = walkWeight U j (l.take r) + walkWeight U v l₃ := by
    cases r with
    | zero => simp [v]
    | succ r' =>
      have hne : l.take (r' + 1) ≠ [] := by
        intro hemp
        have hlen0 : (l.take (r' + 1)).length = 0 := by simp [hemp]
        omega
      rw [walkWeight_append_of_ne_nil U j (l.take (r' + 1)) l₃ hne]
      have hgl : (l.take (r' + 1)).getLast hne = v := by
        simpa only [List.getLast_cons hne] using hlast
      rw [hgl]
  have hy_le : y j ≤ utilitySeq U (r + s) j := by
    have h1 := walkWeight_le_utilitySeq U (r + s) j (l.take r ++ l₃) hcomb_len
    linarith
  have hrs_lt : r + s < m := by omega
  linarith [hm_min (r + s) hrs_lt]

/-- Pre-convergence optimal substructure (**Corollary 2.6**, strict form; `main.tex:122,212-218`):
at any step `t` before global convergence (when some buyer strictly improves at step `t + 1`),
there is a buyer `jₜ` that reaches its maximum utility for the first time at step `t`. -/
theorem corollary_max_local_strict [DecidableEq ι] {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (hσ : IsMaxWeightMatching V σ) {t : ℕ}
    (himp : ∃ j : ι,
      utilitySeq (utilityMatrix (permutedValuation V σ)) t j <
        utilitySeq (utilityMatrix (permutedValuation V σ)) (t + 1) j) :
    ∃ jₜ : ι,
      (∀ s : ℕ, utilitySeq (utilityMatrix (permutedValuation V σ)) s jₜ ≤
        utilitySeq (utilityMatrix (permutedValuation V σ)) t jₜ) ∧
      (∀ s < t, utilitySeq (utilityMatrix (permutedValuation V σ)) s jₜ <
        utilitySeq (utilityMatrix (permutedValuation V σ)) t jₜ) := by
  obtain ⟨j, hj⟩ := himp
  have hlt : utilitySeq (utilityMatrix (permutedValuation V σ)) t j < optimalUtilities V σ j :=
    lt_of_lt_of_le hj (utilitySeq_le_optimal hσ (t + 1) j)
  obtain ⟨m, l, htm, hl_len, _, hprop⟩ := optimal_substructure_path hσ hlt
  have hle : m - t ≤ l.length := by omega
  have hsub : m - (m - t) = t := Nat.sub_sub_self (Nat.le_of_lt htm)
  obtain ⟨heq, hstrict⟩ := hprop (m - t) hle
  rw [hsub] at heq hstrict
  refine ⟨(j :: l)[m - t]'(by simp; omega), fun s ↦ ?_, fun s hs ↦ ?_⟩
  · exact (utilitySeq_le_optimal hσ s _).trans_eq heq.symm
  · exact (hstrict s hs).trans_eq heq.symm

/-- Cardinality form of **Corollary 2.6** (`\label{corolario:maxlocal}`, `main.tex:122,212-218`):
for every `t < n`, at least `t + 1` distinct consumers have already reached their maximum utility
by iteration `t`. -/
theorem corollary_max_local_card [DecidableEq ι] {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (hσ : IsMaxWeightMatching V σ) {t : ℕ} (ht : t < Fintype.card ι) :
    t + 1 ≤
      ({j : ι | ∀ s : ℕ, utilitySeq (utilityMatrix (permutedValuation V σ)) s j ≤
          utilitySeq (utilityMatrix (permutedValuation V σ)) t j}).ncard := by
  classical
  set U := utilityMatrix (permutedValuation V σ)
  set y := optimalUtilities V σ
  set S : Finset ι := Finset.univ.filter fun j : ι ↦ ∀ s : ℕ, utilitySeq U s j ≤ utilitySeq U t j
  have hncard :
      ({j : ι | ∀ s : ℕ, utilitySeq U s j ≤ utilitySeq U t j}).ncard = S.card := by
    rw [← Set.ncard_coe_finset S]
    congr 1
    ext j
    simp [S]
  rw [hncard]
  by_cases hall : ∀ j : ι, utilitySeq U t j = y j
  · have hSu : S = Finset.univ := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro s
      exact (utilitySeq_le_optimal hσ s j).trans_eq (hall j).symm
    rw [hSu, Finset.card_univ]
    omega
  · push Not at hall
    obtain ⟨j, hjne⟩ := hall
    have hjlt : utilitySeq U t j < y j :=
      lt_of_le_of_ne (utilitySeq_le_optimal hσ t j) hjne
    obtain ⟨m, l, htm, hl_len, hnd, hprop⟩ := optimal_substructure_path hσ hjlt
    let f : Fin (t + 1) → ι := fun k ↦ (j :: l)[m - k.1]'(by simp; omega)
    have hfinj : Function.Injective f := by
      intro k₁ k₂ hfk
      have hidx : m - k₁.1 = m - k₂.1 :=
        (List.Nodup.getElem_inj_iff hnd).mp hfk
      ext
      omega
    have hfmem : ∀ k : Fin (t + 1), f k ∈ S := fun k ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hle : m - k.1 ≤ l.length := by omega
      have hsub : m - (m - k.1) = k.1 := Nat.sub_sub_self (by omega)
      have heq := (hprop (m - k.1) hle).1
      rw [hsub] at heq
      intro s
      calc utilitySeq U s (f k) ≤ y (f k) := utilitySeq_le_optimal hσ s (f k)
        _ = utilitySeq U k.1 (f k) := heq.symm
        _ ≤ utilitySeq U t (f k) :=
          utilitySeq_mono (utilityMatrix_diag (permutedValuation V σ)) (f k) (by omega)
    have hsub : Finset.univ.image f ⊆ S := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact hfmem k
    calc t + 1 = (Finset.univ : Finset (Fin (t + 1))).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ S.card := Finset.card_le_card hsub

/-- Distinct-consumer bijection form of **Corollary 2.6** (`\label{corolario:maxlocal}`,
`main.tex:212-218`): there exists an enumeration `e : Fin n ≃ ι` of all `n` consumers such that
for each `t ∈ {0, …, n - 1}`, consumer `e t` achieves its maximum utility by step `t`. -/
theorem corollary_max_local_equiv [DecidableEq ι] {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (hσ : IsMaxWeightMatching V σ) :
    ∃ e : Fin (Fintype.card ι) ≃ ι,
      ∀ (t : Fin (Fintype.card ι)) (s : ℕ),
        utilitySeq (utilityMatrix (permutedValuation V σ)) s (e t) ≤
          utilitySeq (utilityMatrix (permutedValuation V σ)) t.1 (e t) := by
  classical
  set U := utilityMatrix (permutedValuation V σ)
  set y := optimalUtilities V σ
  have hdiag : ∀ j, U j j = 0 := utilityMatrix_diag (permutedValuation V σ)
  have hex : ∀ j : ι, ∃ m : ℕ, utilitySeq U m j = y j := fun j ↦
    ⟨Fintype.card ι - 1, (optimalUtilities_apply V σ j).symm⟩
  let firstTime : ι → ℕ := fun j ↦ Nat.find (hex j)
  have hfirst_le_iff : ∀ (j : ι) (t : ℕ),
      firstTime j ≤ t ↔ ∀ s : ℕ, utilitySeq U s j ≤ utilitySeq U t j := by
    intro j t
    constructor
    · intro hle s
      have heq : utilitySeq U (firstTime j) j = y j := Nat.find_spec (hex j)
      calc utilitySeq U s j ≤ y j := utilitySeq_le_optimal hσ s j
        _ = utilitySeq U (firstTime j) j := heq.symm
        _ ≤ utilitySeq U t j := utilitySeq_mono hdiag j hle
    · intro hmax
      have hmax' : y j ≤ utilitySeq U t j := by
        dsimp only [y]
        rw [optimalUtilities_apply]
        exact hmax (Fintype.card ι - 1)
      have heq : utilitySeq U t j = y j :=
        le_antisymm (utilitySeq_le_optimal hσ t j) hmax'
      exact Nat.find_min' (hex j) heq
  let e₀ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let g : Fin (Fintype.card ι) → ℕ := fun k ↦ firstTime (e₀ k)
  let e : Fin (Fintype.card ι) ≃ ι := (Tuple.sort g).trans e₀
  have hmono : Monotone (fun k : Fin (Fintype.card ι) ↦ firstTime (e k)) :=
    Tuple.monotone_sort g
  refine ⟨e, fun t ↦ (hfirst_le_iff (e t) t.1).mp ?_⟩
  by_contra hgt
  set S : Finset ι := Finset.univ.filter fun j : ι ↦ ∀ s : ℕ, utilitySeq U s j ≤ utilitySeq U t.1 j
  have hcard_ge : t.1 + 1 ≤ S.card := by
    have hnc := corollary_max_local_card hσ t.2
    have hceq :
        ({j : ι | ∀ s : ℕ, utilitySeq (utilityMatrix (permutedValuation V σ)) s j ≤
          utilitySeq (utilityMatrix (permutedValuation V σ)) t.1 j}).ncard = S.card := by
      rw [← Set.ncard_coe_finset S]
      congr 1
      ext j
      simp [S, U]
    omega
  have hcard_le : S.card ≤ t.1 := by
    set T := Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ e k ∈ S
    have hST : T.card = S.card := by
      have himg : T.image e = S := by
        ext j
        simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hk, hkj⟩ ↦ hkj ▸ hk, fun hj ↦ ⟨e.symm j, by simpa using hj, by simp⟩⟩
      rw [← himg, Finset.card_image_of_injective _ e.injective]
    have hTsub : T ⊆ Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ k.1 < t.1 := by
      intro k hk
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hfk : firstTime (e k) ≤ t.1 := (hfirst_le_iff (e k) t.1).mpr
        (by simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hk)
      by_contra hge
      have htk : t ≤ k := Fin.le_def.mpr (Nat.le_of_not_lt hge)
      have hle_ft : firstTime (e t) ≤ firstTime (e k) := hmono htk
      omega
    have hlt_card :
        (Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ k.1 < t.1).card = t.1 := by
      have hbi :
          (Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ k.1 < t.1) =
            (Finset.univ : Finset (Fin t.1)).image fun k ↦ ⟨k.1, Nat.lt_trans k.2 t.2⟩ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, rfl⟩, fun ⟨a, ha⟩ ↦ by subst ha; exact a.2⟩
      rw [hbi, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        ext
        simpa using congrArg Fin.val hab
    calc S.card = T.card := hST.symm
      _ ≤ (Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ k.1 < t.1).card :=
          Finset.card_le_card hTsub
      _ = t.1 := hlt_card
  omega

/-- **Corollary 2.6** (`\label{corolario:maxlocal}`, `main.tex:212-218`): for each
`t ∈ {0, …, n - 1}`, there exists `jₜ ∈ ι` such that `y_{jₜ}^{(t)}` is maximal (equal to its
converged maximum utility over all `s ∈ ℕ`). -/
theorem corollary_max_local [DecidableEq ι] {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (hσ : IsMaxWeightMatching V σ) {t : ℕ} (ht : t ≤ Fintype.card ι - 1) :
    ∃ jₜ : ι, ∀ s : ℕ,
      utilitySeq (utilityMatrix (permutedValuation V σ)) s jₜ ≤
        utilitySeq (utilityMatrix (permutedValuation V σ)) t jₜ := by
  have ht' : t < Fintype.card ι := by
    have hpos : 0 < Fintype.card ι := Fintype.card_pos
    omega
  obtain ⟨e, he⟩ := corollary_max_local_equiv hσ
  exact ⟨e ⟨t, ht'⟩, he ⟨t, ht'⟩⟩

/-- **Lemma 2.3** (full form with minimal nonnegative utilities; `\label{lemmautilities}`,
`main.tex:161-174`): for a nonnegative valuation matrix `V` and maximum-weight perfect matching
`σ`, if `y` is a minimal nonnegative solution of `(1)`, then `y` equals
`optimalUtilities V σ`, the prices `p_j = v'_{jj} - y_j` support `(p, σ)` as an envy-free perfect
matching, and each `y_j` is buyer `σ⁻¹(j)`'s maximum utility over all bundles `S ⊆ I`. -/
theorem lemma_utilities [DecidableEq ι] {V : Matrix ι ι ℝ} (hV : ∀ i j, 0 ≤ V i j)
    {σ : Equiv.Perm ι} (hσ : IsMaxWeightMatching V σ) {y : ι → ℝ}
    (hy : IsMinimalUtilityFeasible (utilityMatrix (permutedValuation V σ)) y) :
    y = optimalUtilities V σ ∧
    IsEnvyFreePerfectMatching V (fun j ↦ permutedValuation V σ j j - y j) σ ∧
    ∀ j : ι,
      y j = Finset.univ.sup' Finset.univ_nonempty
        (fun S : Finset ι ↦
          unitDemandValuation V (σ.symm j) S -
            ∑ k ∈ S, (permutedValuation V σ k k - y k)) := by
  set p : ι → ℝ := fun j ↦ permutedValuation V σ j j - y j
  set V' := permutedValuation V σ
  set U := utilityMatrix V'
  obtain ⟨hopt_min, hleast⟩ := corollary_minimal hσ
  have hy_eq : y = optimalUtilities V σ := by
    funext j
    exact (hy.minimal (optimalUtilities V σ) hopt_min.feasible (hleast y hy.feasible) j).symm
  obtain ⟨i₀, hi₀⟩ := corollary_j0 hσ
  have hi₀_eq : y i₀ = 0 := by
    rw [hy_eq, optimalUtilities_apply]
    exact hi₀ (Fintype.card ι - 1)
  have hp_nonneg : ∀ j : ι, 0 ≤ p j := fun j ↦ by
    have hle := hy.feasible.le_of_diag_zero (utilityMatrix_diag V') i₀ j
    have hv_nonneg : 0 ≤ V' i₀ j := by
      simpa only [V', permutedValuation_apply] using hV (σ.symm i₀) j
    simp only [U, utilityMatrix_apply, hi₀_eq] at hle
    simp only [p]
    linarith
  have hef : IsEnvyFreePerfectMatching V p σ := by
    rw [isEnvyFreePerfectMatching_iff]
    refine ⟨hp_nonneg, fun i ↦ ?_, fun i k ↦ ?_⟩
    · have h1 := (lemma_utilities_of_feasible hy.feasible (σ i)).2.1
      simpa only [p, V', permutedValuation_apply, Equiv.symm_apply_apply] using h1
    · have h2 := (lemma_utilities_of_feasible hy.feasible (σ i)).2.2.1 k
      simpa only [p, V', permutedValuation_apply, Equiv.symm_apply_apply] using h2
  refine ⟨hy_eq, hef, fun j ↦ ?_⟩
  have hval : unitDemandValuation V (σ.symm j) {j} - ∑ k ∈ ({j} : Finset ι), p k = y j := by
    simp only [unitDemandValuation_singleton, Finset.sum_singleton, p, permutedValuation_apply]
    ring
  apply le_antisymm
  · rw [← hval]
    exact Finset.le_sup'
      (f := fun S : Finset ι ↦ unitDemandValuation V (σ.symm j) S - ∑ k ∈ S, p k)
      (Finset.mem_univ {j})
  · refine Finset.sup'_le _ _ fun S _ ↦ ?_
    have hdem := hef.toWalrasianEquilibrium.demand (σ.symm j) S
    simpa only [permAllocation_bundle, Equiv.apply_symm_apply, hval] using hdem

/-- **Theorem 2.8** (`\label{theoremmaxprices}`, `main.tex:248-265`):
for a nonnegative valuation matrix `V` and maximum-weight perfect matching `σ`, the price vector
`p = optimalPrices V σ` defined by `p_j = v'_{jj} - y_j` forms an envy-free perfect matching with
`σ`, dominates every envy-free perfect-matching price vector componentwise, and maximizes the
seller's total revenue. -/
theorem theorem_max_prices [DecidableEq ι] {V : Matrix ι ι ℝ} (hV : ∀ i j, 0 ≤ V i j)
    {σ : Equiv.Perm ι} (hσ : IsMaxWeightMatching V σ) :
    IsEnvyFreePerfectMatching V (optimalPrices V σ) σ ∧
    (∀ q : ι → ℝ, IsEnvyFreePricing V q → ∀ j : ι, q j ≤ optimalPrices V σ j) ∧
    IsRevenueOptimalEnvyFreePricing V (optimalPrices V σ) := by
  set V' := permutedValuation V σ
  set U := utilityMatrix V'
  obtain ⟨hmin, hleast⟩ := corollary_minimal hσ
  have hef : IsEnvyFreePerfectMatching V (optimalPrices V σ) σ := by
    rw [optimalPrices_eq]
    exact (lemma_utilities hV hσ hmin).2.1
  have hpointwise : ∀ q : ι → ℝ, IsEnvyFreePricing V q → ∀ j : ι, q j ≤ optimalPrices V σ j := by
    intro q hq j
    obtain ⟨τ, hτ⟩ := (isEnvyFreePricing_iff V q).mp hq
    have hqσ := hτ.transfer_of_isMaxWeightMatching hσ
    rw [isEnvyFreePerfectMatching_iff] at hqσ
    let z : ι → ℝ := fun k ↦ V' k k - q k
    have hz : IsUtilityFeasible U z :=
      { nonneg := fun k ↦ by
          simpa only [z, V', permutedValuation_apply, Equiv.apply_symm_apply] using
            hqσ.2.1 (σ.symm k)
        diff_le := fun a b _ ↦ by
          have hab := hqσ.2.2 (σ.symm a) b
          simp only [Equiv.apply_symm_apply] at hab
          simp only [z, U, utilityMatrix_apply, V', permutedValuation_apply]
          linarith }
    have hle := hleast z hz j
    simp only [z, optimalPrices_apply, V'] at hle ⊢
    linarith
  refine ⟨hef, hpointwise,
    { envyFree := (isEnvyFreePricing_iff V _).mpr ⟨σ, hef⟩
      revenue_le := fun q hq ↦ by
        rw [revenue_eq_sum, revenue_eq_sum]
        exact Finset.sum_le_sum fun j _ ↦ hpointwise q hq j }⟩

end ConvergenceAndPrices

end Papers.arxiv_2308_12858
