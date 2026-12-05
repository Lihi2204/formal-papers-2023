module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teresa I. Hoekstra-Mendoza, Miguel E.
   Licona-Velázquez, Rocío Rojas-Monroy, "The kernel-subdivision number of a digraph",
   arXiv:2312.16651 (v1), https://arxiv.org/abs/2312.16651. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16651.KernelSubdivisionCost
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card

/-!
# Triangular Directed Grids $T(n, m)$: Definitions, Even-Row Upper Bounds, and Odd-Row Formulas

This module formalizes the definition of the alternating triangular directed grid $T(n, m)$, its
general even-row upper bounds, and its exact odd-row kernel-subdivision formulas from Section 1.1
of `arXiv:2312.16651v1` (*The kernel-subdivision number of a digraph*, by Teresa I.
Hoekstra-Mendoza, Miguel E. Licona-Velázquez, and Rocío Rojas-Monroy), proved under standard Lean
axioms:

1. **Triangular directed grids $T(n, m)$** (`triangularGrid`, `sinkSet_triangularGrid_eq_empty`):
   the alternating orientation on `Fin m × Fin n` with no sinks for $n, m > 1$.
2. **Even-row upper bounds**: $\kappa(T(n, 4k + 2)) \le k + \lfloor n / 2 \rfloor$ and
   $\kappa(T(n, 4k)) \le k - 1 + \lceil n / 2 \rceil$ for $k \ge 1, n > 1$.
3. **Exact odd-row formulas**: $\kappa(T(n, 4k - 1)) = \kappa(T(n, 4k + 1)) = k$ for all
   $k \ge 1, n > 1$, including $\kappa(T(n, 3)) = \kappa(T(n, 5)) = 1$.

## Main declarations

- `Papers.arxiv_2312_16651.triangularGridAdj`, `Papers.arxiv_2312_16651.triangularGrid`
- `Papers.arxiv_2312_16651.sinkSet_triangularGrid_eq_empty`
- `Papers.arxiv_2312_16651.kernelSubdivisionNumber_triangularGrid_four_mul_add_two_le`
- `Papers.arxiv_2312_16651.kernelSubdivisionNumber_triangularGrid_four_mul_le`
- `Papers.arxiv_2312_16651.kernelSubdivisionNumber_triangularGrid_four_mul_sub_one`
- `Papers.arxiv_2312_16651.kernelSubdivisionNumber_triangularGrid_four_mul_add_one`
- `Papers.arxiv_2312_16651.kernelSubdivisionNumber_triangularGrid_three`
- `Papers.arxiv_2312_16651.kernelSubdivisionNumber_triangularGrid_five`

## Source correspondence

- Section 1.1, Triangular grids (lines 540–717): `triangularGrid`,
  `kernelSubdivisionNumber_triangularGrid_three`, `kernelSubdivisionNumber_triangularGrid_five`,
  `kernelSubdivisionNumber_triangularGrid_four_mul_sub_one`,
  `kernelSubdivisionNumber_triangularGrid_four_mul_add_one`,
  `kernelSubdivisionNumber_triangularGrid_four_mul_add_two_le`,
  `kernelSubdivisionNumber_triangularGrid_four_mul_le`.

## Formalization notes

1. **Triangular grids (lines 639–641, 701–707)**: $\kappa(T(n, 4k \pm 1)) = k$ holds for all
   $k \ge 1, n > 1$; sharp 2-row bounds and small-grid evaluations are proved in
   `Papers.arxiv_2312_16651.TriangularGridTwo`.
-/

public section

namespace Papers.arxiv_2312_16651

open Finset Function Relation

private lemma sum_comp_le_ncard_of_injective {α β : Type*} [Finite α] [Fintype β]
    {P : α → Prop} [DecidablePred P] {g : β → α} (hg : Function.Injective g) :
    (∑ b : β, if P (g b) then 1 else 0) ≤ {a : α | P a}.ncard := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hset : {a : α | P a} = ↑(Finset.univ.filter P) := by ext a; simp
  rw [hset, Set.ncard_coe_finset, Finset.card_filter,
    ← Finset.sum_image (f := fun a ↦ if P a then 1 else 0) (fun _ _ _ _ h ↦ hg h)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private lemma ncard_le_of_subset_range {α : Type*} {A : Set α} {K : ℕ}
    (f : Fin K → α) (hsub : ∀ x ∈ A, ∃ i : Fin K, f i = x) : A.ncard ≤ K := by
  classical
  let img : Finset α := Finset.univ.image f
  have hA : A ⊆ (img : Set α) := fun x hx ↦ let ⟨i, hi⟩ := hsub x hx
    hi ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i))
  exact (Set.ncard_le_ncard hA img.finite_toSet).trans
    ((Set.ncard_coe_finset img).trans_le (Finset.card_image_le.trans (by simp)))

private lemma bool_and_le_ite {a b : Bool} {P : Prop} [Decidable P]
    (h : a = true → b = true → P) : (if a && b then 1 else 0) ≤ (if P then 1 else 0) := by
  cases a <;> cases b <;> simp_all

private lemma bool_false_le_ite {a : Bool} {P : Prop} [Decidable P] (h : a = false → P) :
    (if a then 0 else 1) ≤ (if P then 1 else 0) := by cases a <;> simp_all

private lemma not_or_self (a : Bool) : (!a || a) = true := by cases a <;> rfl

private lemma not_or_self_or (a b : Bool) : (!a || (a || b)) = true := by cases a <;> rfl

/-- Adjacency predicate of the alternating triangular directed grid $T(n, m)$ on
`Fin m × Fin n`. -/
@[expose] def triangularGridAdj {n m : ℕ} (u v : Fin m × Fin n) : Prop :=
  (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨
  (u.1.1 % 2 = 0 ∧ u.1.1 + 1 = v.1.1 ∧ v.2.1 + 1 = u.2.1) ∨
  (v.1.1 % 2 = 0 ∧ v.1.1 + 1 = u.1.1 ∧ u.2 = v.2) ∨
  (u.1.1 % 2 = 1 ∧ u.1.1 + 1 = v.1.1 ∧ u.2 = v.2) ∨
  (v.1.1 % 2 = 1 ∧ v.1.1 + 1 = u.1.1 ∧ v.2.1 + 1 = u.2.1)

/-- The alternating triangular directed grid $T(n, m)$ on `Fin m × Fin n` (`m` rows and `n`
columns), with horizontal rightward arcs in every row, vertical downward and diagonal up-left arcs
between row `2r` and row `2r + 1`, and vertical upward and diagonal down-left arcs between row
`2r + 1` and row `2r + 2`. -/
@[expose] def triangularGrid (n m : ℕ) : Digraph (Fin m × Fin n) where Adj := triangularGridAdj

/-- Definitional equation for `triangularGrid`. -/
theorem triangularGrid_def (n m : ℕ) : triangularGrid n m = { Adj := triangularGridAdj } := by rfl

/-- Adjacency characterization for `triangularGrid`. -/
@[simp, grind =]
theorem triangularGrid_adj {n m : ℕ} (u v : Fin m × Fin n) :
    (triangularGrid n m).Adj u v ↔
      (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨
      (u.1.1 % 2 = 0 ∧ u.1.1 + 1 = v.1.1 ∧ v.2.1 + 1 = u.2.1) ∨
      (v.1.1 % 2 = 0 ∧ v.1.1 + 1 = u.1.1 ∧ u.2 = v.2) ∨
      (u.1.1 % 2 = 1 ∧ u.1.1 + 1 = v.1.1 ∧ u.2 = v.2) ∨
      (v.1.1 % 2 = 1 ∧ v.1.1 + 1 = u.1.1 ∧ v.2.1 + 1 = u.2.1) := by rfl

/-- Decidability of adjacency in `triangularGrid n m`. -/
instance instDecidableRelTriangularGridAdj (n m : ℕ) : DecidableRel (triangularGrid n m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨
     (u.1.1 % 2 = 0 ∧ u.1.1 + 1 = v.1.1 ∧ v.2.1 + 1 = u.2.1) ∨
     (v.1.1 % 2 = 0 ∧ v.1.1 + 1 = u.1.1 ∧ u.2 = v.2) ∨
     (u.1.1 % 2 = 1 ∧ u.1.1 + 1 = v.1.1 ∧ u.2 = v.2) ∨
     (v.1.1 % 2 = 1 ∧ v.1.1 + 1 = u.1.1 ∧ v.2.1 + 1 = u.2.1)))

/-- Whenever `1 < n` and `1 < m`, `triangularGrid n m` has no sinks. -/
theorem sinkSet_triangularGrid_eq_empty {n m : ℕ} (hn : 1 < n) (hm : 1 < m) :
    {v : Fin m × Fin n | (triangularGrid n m).IsSink v} = ∅ := by
  ext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq,
    (triangularGrid n m).isSink_iff, not_forall, Classical.not_not]
  by_cases hjn : j + 1 < n; · exact ⟨(⟨i, hi⟩, ⟨j + 1, hjn⟩), Or.inl ⟨rfl, rfl⟩⟩
  by_cases hi0 : i = 0; · exact ⟨(⟨1, hm⟩, ⟨n - 2, by omega⟩), Or.inr (Or.inl (by dsimp; omega))⟩
  by_cases hip : i % 2 = 1
  · exact ⟨(⟨i - 1, by omega⟩, ⟨j, hj⟩), Or.inr (Or.inr (Or.inl (by dsimp; omega)))⟩
  · exact ⟨(⟨i - 1, by omega⟩, ⟨n - 2, by omega⟩),
      Or.inr (Or.inr (Or.inr (Or.inr (by dsimp; omega))))⟩

private def gridStandardSet (n m : ℕ) : Set (Fin m × Fin n) :=
  {u | (u.1.1 % 4 = 0 ∧ (n - 1 - u.2.1) % 2 = 0) ∨
       (u.1.1 % 4 = 2 ∧ (u.2.1 = n - 1 ∨ (n - 1 - u.2.1) % 2 = 1))}

private lemma ncard_internal_arcs_gridStandardSet_le {n m : ℕ} (hn : 1 < n) :
    {e : (Fin m × Fin n) × (Fin m × Fin n) |
      e.1 ∈ gridStandardSet n m ∧ e.2 ∈ gridStandardSet n m ∧
        (triangularGrid n m).Adj e.1 e.2}.ncard ≤ (m + 1) / 4 := by
  refine ncard_le_of_subset_range
    (fun r : Fin ((m + 1) / 4) ↦
      ((⟨4 * r.1 + 2, by have := r.2; omega⟩, ⟨n - 2, by omega⟩),
       (⟨4 * r.1 + 2, by have := r.2; omega⟩, ⟨n - 1, by omega⟩))) ?_
  rintro ⟨⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩, ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩⟩ ⟨h₁, h₂, hadj⟩
  change (_ ∧ _) ∨ (_ ∧ _) at h₁ h₂; dsimp at h₁ h₂
  simp only [triangularGrid_adj, Fin.ext_iff] at hadj
  have hev₁ : i₁ % 2 = 0 := by rcases h₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hev₂ : i₂ % 2 = 0 := by rcases h₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  rcases hadj with ⟨hi, hj⟩ | ⟨_, hi, _⟩ | ⟨_, hi, _⟩ | ⟨ho, _, _⟩ | ⟨_, hi, _⟩ <;> try omega
  subst hi; rcases h₁ with ⟨h4, hp₁⟩ | ⟨h4, hp₁⟩ <;> rcases h₂ with ⟨h4', hp₂⟩ | ⟨h4', hp₂⟩ <;>
    try omega
  refine ⟨⟨i₁ / 4, by omega⟩, ?_⟩; ext <;> dsimp <;> omega

private lemma mem_closedInNeighborSet_gridStandardSet_of_not_top {n m : ℕ}
    {u : Fin m × Fin n} (h : u.1.1 % 2 = 0 ∨ u.1.1 + 1 < m) :
    u ∈ (triangularGrid n m).closedInNeighborSet (gridStandardSet n m) := by
  rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; dsimp at h
  rw [(triangularGrid n m).mem_closedInNeighborSet_iff]
  by_cases hev : i % 2 = 0
  · by_cases hmem : (⟨i, hi⟩, ⟨j, hj⟩) ∈ gridStandardSet n m; · exact Or.inl hmem
    change ¬ ((_ ∧ _) ∨ (_ ∧ _)) at hmem; dsimp at hmem
    have hjlt : j + 1 < n := by
      by_contra hge; apply hmem
      by_cases h4 : i % 4 = 0; · exact Or.inl ⟨h4, by omega⟩
      exact Or.inr ⟨by omega, Or.inl (by omega)⟩
    refine Or.inr ⟨(⟨i, hi⟩, ⟨j + 1, hjlt⟩), ?_, Or.inl ⟨rfl, rfl⟩⟩
    change (_ ∧ _) ∨ (_ ∧ _); dsimp
    by_cases h4 : i % 4 = 0; · exact Or.inl ⟨h4, by omega⟩
    exact Or.inr ⟨by omega, by omega⟩
  · have hlt : i + 1 < m := h.resolve_left hev
    by_cases hdown : ((n - 1 - j) % 2 = 0 ∧ i % 4 = 1) ∨ ((n - 1 - j) % 2 = 1 ∧ i % 4 = 3)
    · refine Or.inr ⟨(⟨i - 1, by omega⟩, ⟨j, hj⟩), ?_,
        Or.inr (Or.inr (Or.inl (by dsimp; omega)))⟩
      change (_ ∧ _) ∨ (_ ∧ _); dsimp; rcases hdown with ⟨hp, h4⟩ | ⟨hp, h4⟩
      · exact Or.inl ⟨by omega, hp⟩
      · exact Or.inr ⟨by omega, Or.inr hp⟩
    · refine Or.inr ⟨(⟨i + 1, hlt⟩, ⟨j, hj⟩), ?_,
        Or.inr (Or.inr (Or.inr (Or.inl (by dsimp; omega))))⟩
      change (_ ∧ _) ∨ (_ ∧ _); dsimp
      by_cases hp : (n - 1 - j) % 2 = 0
      · exact Or.inl ⟨by omega, hp⟩
      · exact Or.inr ⟨by omega, Or.inr (by omega)⟩

private lemma kernelSubdivisionNumber_triangularGrid_odd_le {n m : ℕ}
    (hn : 1 < n) (hm : 1 < m) (hodd : m % 2 = 1) :
    kernelSubdivisionNumber (triangularGrid n m) ≤ (m + 1) / 4 := by
  have hsink : {v : Fin m × Fin n | (triangularGrid n m).IsSink v} ⊆ gridStandardSet n m := by
    rw [sinkSet_triangularGrid_eq_empty hn hm]; exact Set.empty_subset _
  have huniv : (triangularGrid n m).closedInNeighborSet (gridStandardSet n m) = Set.univ := by
    ext ⟨⟨i, hi⟩, j⟩; simp only [Set.mem_univ, iff_true]
    exact mem_closedInNeighborSet_gridStandardSet_of_not_top (by dsimp; omega)
  refine (kernelSubdivisionNumber_le_cost hsink).trans ?_
  rw [kernelSubdivisionCost_def, huniv, Set.compl_univ, Set.ncard_empty, add_zero]
  exact ncard_internal_arcs_gridStandardSet_le hn

/-- For every `k : ℕ` and `n > 1`, $\kappa(T(n, 4k + 2)) \le k + \lfloor n / 2 \rfloor$. -/
theorem kernelSubdivisionNumber_triangularGrid_four_mul_add_two_le (k : ℕ) {n : ℕ} (hn : 1 < n) :
    kernelSubdivisionNumber (triangularGrid n (4 * k + 2)) ≤ k + n / 2 := by
  let m := 4 * k + 2
  have hsink : {v : Fin m × Fin n | (triangularGrid n m).IsSink v} ⊆ gridStandardSet n m := by
    rw [sinkSet_triangularGrid_eq_empty hn (by omega)]; exact Set.empty_subset _
  have hunabs :
      ((triangularGrid n m).closedInNeighborSet (gridStandardSet n m))ᶜ.ncard ≤ n / 2 := by
    refine ncard_le_of_subset_range
      (fun t : Fin (n / 2) ↦
        (⟨4 * k + 1, by omega⟩, ⟨n - 2 - 2 * t.1, by have := t.2; omega⟩)) ?_
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ hu
    have htop : i = 4 * k + 1 := by
      by_contra hne
      exact hu (mem_closedInNeighborSet_gridStandardSet_of_not_top (by dsimp; omega))
    have hp : (n - 1 - j) % 2 = 1 := by
      by_contra hp0; apply hu; rw [(triangularGrid n m).mem_closedInNeighborSet_iff]
      refine Or.inr ⟨(⟨4 * k, by omega⟩, ⟨j, hj⟩), ?_,
        Or.inr (Or.inr (Or.inl (by dsimp; omega)))⟩
      change (_ ∧ _) ∨ (_ ∧ _); dsimp; exact Or.inl ⟨by omega, by omega⟩
    refine ⟨⟨(n - 2 - j) / 2, by omega⟩, ?_⟩; ext <;> dsimp <;> omega
  refine (kernelSubdivisionNumber_le_cost hsink).trans ?_
  rw [kernelSubdivisionCost_def]
  exact (Nat.add_le_add (ncard_internal_arcs_gridStandardSet_le hn) hunabs).trans_eq
    (by dsimp [m]; omega)

/-- For every `k ≥ 1` and `n > 1`, $\kappa(T(n, 4k)) \le k - 1 + \lceil n / 2 \rceil$. -/
theorem kernelSubdivisionNumber_triangularGrid_four_mul_le {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 < n) :
    kernelSubdivisionNumber (triangularGrid n (4 * k)) ≤ k - 1 + (n + 1) / 2 := by
  let m := 4 * k
  have hsink : {v : Fin m × Fin n | (triangularGrid n m).IsSink v} ⊆ gridStandardSet n m := by
    rw [sinkSet_triangularGrid_eq_empty hn (by omega)]; exact Set.empty_subset _
  have hunabs :
      ((triangularGrid n m).closedInNeighborSet (gridStandardSet n m))ᶜ.ncard ≤ (n - 1) / 2 := by
    refine ncard_le_of_subset_range
      (fun t : Fin ((n - 1) / 2) ↦
        (⟨4 * k - 1, by omega⟩, ⟨n - 3 - 2 * t.1, by have := t.2; omega⟩)) ?_
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ hu
    have htop : i = 4 * k - 1 := by
      by_contra hne
      exact hu (mem_closedInNeighborSet_gridStandardSet_of_not_top (by dsimp; omega))
    have hnot : j < n - 1 ∧ (n - 1 - j) % 2 = 0 := by
      by_contra hbad; apply hu; rw [(triangularGrid n m).mem_closedInNeighborSet_iff]
      refine Or.inr ⟨(⟨4 * k - 2, by omega⟩, ⟨j, hj⟩), ?_,
        Or.inr (Or.inr (Or.inl (by dsimp; omega)))⟩
      change (_ ∧ _) ∨ (_ ∧ _); dsimp; exact Or.inr ⟨by omega, by omega⟩
    refine ⟨⟨(n - 3 - j) / 2, by omega⟩, ?_⟩; ext <;> dsimp <;> omega
  refine (kernelSubdivisionNumber_le_cost hsink).trans ?_
  rw [kernelSubdivisionCost_def]
  exact (Nat.add_le_add (ncard_internal_arcs_gridStandardSet_le hn) hunabs).trans_eq
    (by dsimp [m]; omega)

private def gridRowPot : Bool → Bool → Bool → ℕ
  | false, false, false => 1 | false, true, true => 1 | true, false, false => 2 | _, _, _ => 0

private def gridStepDelta (p0 p1 pa1 m0 m1 q0 q1 : Bool) : ℕ :=
  (if m0 && m1 then 1 else 0) + (if q0 && q1 then 1 else 0) +
  (if m0 && p0 then 1 else 0) + (if m1 && p1 then 1 else 0) +
  (if p1 && m0 then 1 else 0) + (if m0 && q0 then 1 else 0) +
  (if m1 && q1 then 1 else 0) + (if q1 && m0 then 1 else 0) +
  (if pa1 || m0 then 0 else 1) + (if m0 || m1 || p0 || q0 then 0 else 1) +
  (if m1 || p1 || q1 then 0 else 1)

private lemma gridRowPot_base :
    ∀ p0 p1 : Bool, 1 ≤ 2 * (if p0 && p1 then 1 else 0) + gridRowPot p0 p1 p1 := by decide

private lemma gridRowPot_step :
    ∀ p0 p1 pa1 m0 m1 q0 q1 : Bool, (!p1 || pa1) = true →
      gridRowPot p0 p1 pa1 + 1 ≤
        2 * gridStepDelta p0 p1 pa1 m0 m1 q0 q1 + gridRowPot q0 q1 (q1 || m0) := by decide

private lemma gridRowPot_odd_end :
    ∀ p0 p1 pa1 : Bool, (!p1 || pa1) = true →
      gridRowPot p0 p1 pa1 ≤ 2 * (if pa1 then 0 else 1) + 1 := by decide

private def gridArcCode (k : Fin 8) : ℕ :=
  match k.1 with
  | 0 => 31 | 1 => 61 | 2 => 27 | 3 => 37 | 4 => 12 | 5 => 33 | 6 => 43 | _ => 66

private lemma gridArcCode_inj : Function.Injective gridArcCode := by decide

private lemma odd_rows_le_kernelSubdivisionNumber_triangularGrid {n T : ℕ}
    (hn : 1 < n) (hT : 1 ≤ T) :
    (T + 1) / 2 ≤ kernelSubdivisionNumber (triangularGrid n (2 * T + 1)) := by
  classical
  let m := 2 * T + 1
  obtain ⟨S, _, hcost⟩ := exists_sinkSet_subset_cost_eq_kernelSubdivisionNumber (triangularGrid n m)
  rw [← hcost, kernelSubdivisionCost_def]
  let P_arc (e : (Fin m × Fin n) × (Fin m × Fin n)) : Prop :=
    e.1 ∈ S ∧ e.2 ∈ S ∧ (triangularGrid n m).Adj e.1 e.2
  let P_unabs (u : Fin m × Fin n) : Prop := u ∉ (triangularGrid n m).closedInNeighborSet S
  change (T + 1) / 2 ≤ {a | P_arc a}.ncard + {a | P_unabs a}.ncard
  let c0 : Fin n := ⟨n - 2, by omega⟩
  let c1 : Fin n := ⟨n - 1, by omega⟩
  let rFin (r : ℕ) : Fin m := ⟨if r < m then r else 0, by split_ifs with h <;> omega⟩
  have hrFin : ∀ {r : ℕ}, r < m → (rFin r).1 = r :=
    fun {r} hr ↦ by simp only [rFin, hr, ↓reduceIte]
  let v0 (r : ℕ) : Fin m × Fin n := (rFin r, c0)
  let v1 (r : ℕ) : Fin m × Fin n := (rFin r, c1)
  let b0 (r : ℕ) : Bool := decide (v0 r ∈ S)
  let b1 (r : ℕ) : Bool := decide (v1 r ∈ S)
  let pa1 : ℕ → Bool | 0 => b1 0 | t + 1 => b1 (2 * (t + 1)) || b0 (2 * t + 1)
  have hpa_valid : ∀ t : ℕ, (!b1 (2 * t) || pa1 t) = true := fun t ↦ by
    cases t; · exact not_or_self _
    exact not_or_self_or _ _
  let g_step (t : Fin T) (k : Fin 8) : (Fin m × Fin n) × (Fin m × Fin n) :=
    match k.1 with
    | 0 => (v0 (2 * t.1 + 1), v1 (2 * t.1 + 1)) | 1 => (v0 (2 * t.1 + 2), v1 (2 * t.1 + 2))
    | 2 => (v0 (2 * t.1 + 1), v0 (2 * t.1))     | 3 => (v1 (2 * t.1 + 1), v1 (2 * t.1))
    | 4 => (v1 (2 * t.1), v0 (2 * t.1 + 1))     | 5 => (v0 (2 * t.1 + 1), v0 (2 * t.1 + 2))
    | 6 => (v1 (2 * t.1 + 1), v1 (2 * t.1 + 2)) | _ => (v1 (2 * t.1 + 2), v0 (2 * t.1 + 1))
  let g_arc : Unit ⊕ (Fin T × Fin 8) → (Fin m × Fin n) × (Fin m × Fin n)
    | .inl () => (v0 0, v1 0) | .inr (t, k) => g_step t k
  let inv_arc (e : (Fin m × Fin n) × (Fin m × Fin n)) : ℕ × ℕ :=
    let rm := if e.1.1.1 ≤ e.2.1.1 then e.2.1.1 else e.1.1.1
    let t0 := (rm - 1) / 2
    (if rm = 0 then 0 else t0 + 1,
     27 * (e.1.1.1 - 2 * t0) + 9 * (e.1.2.1 - (n - 2)) +
       3 * (e.2.1.1 - 2 * t0) + (e.2.2.1 - (n - 2)))
  have hinv_arc : ∀ x, inv_arc (g_arc x) =
      match x with | .inl () => (0, 1) | .inr (t, k) => (t.1 + 1, gridArcCode k) := by
    rintro (⟨⟩ | ⟨⟨t, ht⟩, ⟨_ | _ | _ | _ | _ | _ | _ | _ | k, hk⟩⟩) <;> try omega
    · simp only [inv_arc, g_arc, v0, v1, c0, c1, hrFin (by dsimp [m]; omega : 0 < m)]
      split_ifs at * <;> exact Prod.ext (by omega) (by omega)
    all_goals
      simp only [inv_arc, g_arc, g_step, v0, v1, c0, c1, gridArcCode,
        hrFin (by dsimp [m]; omega : 2 * t < m), hrFin (by dsimp [m]; omega : 2 * t + 1 < m),
        hrFin (by dsimp [m]; omega : 2 * t + 2 < m)]
      split_ifs at * <;> exact Prod.ext (by omega) (by omega)
  have hg_arc_inj : Function.Injective g_arc := by
    intro x y hxy; have hI := congrArg inv_arc hxy; rw [hinv_arc x, hinv_arc y] at hI
    rcases x with ⟨⟩ | ⟨t₁, k₁⟩ <;> rcases y with ⟨⟩ | ⟨t₂, k₂⟩ <;>
      dsimp at hI <;> simp only [Prod.mk.injEq] at hI
    · rfl
    · omega
    · omega
    · exact congrArg Sum.inr
        (Prod.ext (Fin.ext (Nat.succ.inj hI.1)) (gridArcCode_inj hI.2))
  let g_unabs : (Fin T × Fin 3) ⊕ Unit → Fin m × Fin n
    | .inl (t, k) =>
        match k.1 with | 0 => v1 (2 * t.1) | 1 => v0 (2 * t.1 + 1) | _ => v1 (2 * t.1 + 1)
    | .inr () => v1 (2 * T)
  let inv_unabs (u : Fin m × Fin n) : ℕ :=
    3 * (u.1.1 / 2) + (if u.1.1 % 2 = 0 then 0 else if u.2.1 = n - 2 then 1 else 2)
  have hinv_unabs : ∀ x, inv_unabs (g_unabs x) =
      match x with | .inl (t, k) => 3 * t.1 + k.1 | .inr () => 3 * T := by
    rintro (⟨⟨t, ht⟩, ⟨_ | _ | _ | k, hk⟩⟩ | ⟨⟩) <;> try omega
    · simp only [inv_unabs, g_unabs, v1, c1, hrFin (by dsimp [m]; omega : 2 * t < m)]
      split_ifs <;> omega
    · simp only [inv_unabs, g_unabs, v0, c0, hrFin (by dsimp [m]; omega : 2 * t + 1 < m)]
      split_ifs <;> omega
    · simp only [inv_unabs, g_unabs, v1, c1, hrFin (by dsimp [m]; omega : 2 * t + 1 < m)]
      split_ifs <;> omega
    · simp only [inv_unabs, g_unabs, v1, c1, hrFin (by dsimp [m]; omega : 2 * T < m)]
      split_ifs <;> omega
  have hg_unabs_inj : Function.Injective g_unabs := by
    intro x y hxy; have hI := congrArg inv_unabs hxy; rw [hinv_unabs x, hinv_unabs y] at hI
    rcases x with ⟨⟨t₁, ht₁⟩, ⟨k₁, hk₁⟩⟩ | ⟨⟩ <;>
      rcases y with ⟨⟨t₂, ht₂⟩, ⟨k₂, hk₂⟩⟩ | ⟨⟩ <;> dsimp at hI
    · have ht : t₁ = t₂ := by omega
      have hk : k₁ = k₂ := by omega
      exact congrArg Sum.inl (Prod.ext (Fin.ext ht) (Fin.ext hk))
    · omega
    · omega
    · rfl
  have harc_sum := sum_comp_le_ncard_of_injective (P := P_arc) hg_arc_inj
  have hunabs_sum := sum_comp_le_ncard_of_injective (P := P_unabs) hg_unabs_inj
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit] at harc_sum hunabs_sum
  have hout_even_c1 : ∀ (r : ℕ) (hr : 2 * r < m) (w : Fin m × Fin n),
      (triangularGrid n m).Adj (v1 (2 * r)) w →
        (2 * r + 1 < m ∧ w = v0 (2 * r + 1)) ∨ (0 < r ∧ w = v0 (2 * r - 1)) := by
    intro r hr ⟨⟨wi, hwi⟩, ⟨wj, hwj⟩⟩ hadj
    simp only [triangularGrid_adj, Fin.ext_iff, v1, c1, hrFin hr] at hadj
    rcases hadj with ⟨_, hj⟩ | ⟨_, hi, hj⟩ | ⟨_, hi, _⟩ | ⟨ho, _, _⟩ | ⟨_, hi, hj⟩ <;> try omega
    · refine Or.inl ⟨by omega, Prod.ext ?_ ?_⟩
      · exact Fin.ext (by dsimp [v0]; rw [hrFin (by omega)]; omega)
      · exact Fin.ext (by dsimp [v0, c0]; omega)
    · refine Or.inr ⟨by omega, Prod.ext ?_ ?_⟩
      · exact Fin.ext (by dsimp [v0]; rw [hrFin (by omega)]; omega)
      · exact Fin.ext (by dsimp [v0, c0]; omega)
  have hout_odd_c0 : ∀ (r : ℕ) (hr : 2 * r + 1 < m) (w : Fin m × Fin n),
      (triangularGrid n m).Adj (v0 (2 * r + 1)) w →
        w = v1 (2 * r + 1) ∨ w = v0 (2 * r) ∨ w = v0 (2 * r + 2) := by
    intro r hr ⟨⟨wi, hwi⟩, ⟨wj, hwj⟩⟩ hadj
    have hm2 : 2 * r + 2 < m := by dsimp [m] at hr ⊢; omega
    simp only [triangularGrid_adj, Fin.ext_iff, v0, c0, hrFin hr] at hadj
    rcases hadj with ⟨hi, hj⟩ | ⟨he, _, _⟩ | ⟨_, hi, hj⟩ | ⟨_, hi, hj⟩ | ⟨_, hi, _⟩ <;> try omega
    · exact Or.inl (Prod.ext (Fin.ext (by dsimp [v1]; rw [hrFin hr]; omega))
        (Fin.ext (by dsimp [v1, c1]; omega)))
    · exact Or.inr (Or.inl (Prod.ext (Fin.ext (by dsimp [v0]; rw [hrFin (by omega)]; omega))
        (Fin.ext (by dsimp [v0, c0]; omega))))
    · exact Or.inr (Or.inr (Prod.ext (Fin.ext (by dsimp [v0]; rw [hrFin hm2]; omega))
        (Fin.ext (by dsimp [v0, c0]; omega))))
  have hout_odd_c1 : ∀ (r : ℕ) (hr : 2 * r + 1 < m) (w : Fin m × Fin n),
      (triangularGrid n m).Adj (v1 (2 * r + 1)) w → w = v1 (2 * r) ∨ w = v1 (2 * r + 2) := by
    intro r hr ⟨⟨wi, hwi⟩, ⟨wj, hwj⟩⟩ hadj
    have hm2 : 2 * r + 2 < m := by dsimp [m] at hr ⊢; omega
    simp only [triangularGrid_adj, Fin.ext_iff, v1, c1, hrFin hr] at hadj
    rcases hadj with ⟨_, hj⟩ | ⟨he, _, _⟩ | ⟨_, hi, hj⟩ | ⟨_, hi, hj⟩ | ⟨_, hi, _⟩ <;> try omega
    · exact Or.inl (Prod.ext (Fin.ext (by dsimp [v1]; rw [hrFin (by omega)]; omega))
        (Fin.ext (by dsimp [v1, c1]; omega)))
    · exact Or.inr (Prod.ext (Fin.ext (by dsimp [v1]; rw [hrFin hm2]; omega))
        (Fin.ext (by dsimp [v1, c1]; omega)))
  have hb0 : ∀ r : ℕ, b0 r = true ↔ v0 r ∈ S := fun _ ↦ decide_eq_true_iff
  have hb1 : ∀ r : ℕ, b1 r = true ↔ v1 r ∈ S := fun _ ↦ decide_eq_true_iff
  have hc01 : c0.1 + 1 = c1.1 := by dsimp [c0, c1]; omega
  let stepD (t : ℕ) : ℕ :=
    gridStepDelta (b0 (2 * t)) (b1 (2 * t)) (pa1 t) (b0 (2 * t + 1)) (b1 (2 * t + 1))
      (b0 (2 * t + 2)) (b1 (2 * t + 2))
  have hbase_arc := bool_and_le_ite (a := b0 0) (b := b1 0) (P := P_arc (g_arc (.inl PUnit.unit)))
    fun h1 h2 ↦ ⟨(hb0 _).mp h1, (hb1 _).mp h2, Or.inl ⟨rfl, hc01⟩⟩
  have hstep_cost : ∀ t : Fin T,
      stepD t.1 ≤ (∑ k : Fin 8, if P_arc (g_step t k) then 1 else 0) +
        (∑ k : Fin 3, if P_unabs (g_unabs (.inl (t, k))) then 1 else 0) := by
    intro t
    have hm0 : 2 * t.1 < m := by have := t.2; dsimp [m]; omega
    have hm1 : 2 * t.1 + 1 < m := by have := t.2; dsimp [m]; omega
    have hm2 : 2 * t.1 + 2 < m := by have := t.2; dsimp [m]; omega
    have hr01 : (rFin (2 * t.1)).1 % 2 = 0 ∧
        (rFin (2 * t.1)).1 + 1 = (rFin (2 * t.1 + 1)).1 := by rw [hrFin hm0, hrFin hm1]; omega
    have hr12 : (rFin (2 * t.1 + 1)).1 % 2 = 1 ∧
        (rFin (2 * t.1 + 1)).1 + 1 = (rFin (2 * t.1 + 2)).1 := by rw [hrFin hm1, hrFin hm2]; omega
    rw [Fin.sum_univ_eight, Fin.sum_univ_three]; dsimp only [stepD]; rw [gridStepDelta]
    have ha0 := bool_and_le_ite (P := P_arc (g_step t 0)) fun h1 h2 ↦
      ⟨(hb0 _).mp h1, (hb1 _).mp h2, Or.inl ⟨rfl, hc01⟩⟩
    have ha1 := bool_and_le_ite (P := P_arc (g_step t 1)) fun h1 h2 ↦
      ⟨(hb0 _).mp h1, (hb1 _).mp h2, Or.inl ⟨rfl, hc01⟩⟩
    have ha2 := bool_and_le_ite (P := P_arc (g_step t 2)) fun h1 h2 ↦
      ⟨(hb0 _).mp h1, (hb0 _).mp h2, Or.inr (Or.inr (Or.inl ⟨hr01.1, hr01.2, rfl⟩))⟩
    have ha3 := bool_and_le_ite (P := P_arc (g_step t 3)) fun h1 h2 ↦
      ⟨(hb1 _).mp h1, (hb1 _).mp h2, Or.inr (Or.inr (Or.inl ⟨hr01.1, hr01.2, rfl⟩))⟩
    have ha4 := bool_and_le_ite (P := P_arc (g_step t 4)) fun h1 h2 ↦
      ⟨(hb1 _).mp h1, (hb0 _).mp h2, Or.inr (Or.inl ⟨hr01.1, hr01.2, hc01⟩)⟩
    have ha5 := bool_and_le_ite (P := P_arc (g_step t 5)) fun h1 h2 ↦
      ⟨(hb0 _).mp h1, (hb0 _).mp h2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hr12.1, hr12.2, rfl⟩)))⟩
    have ha6 := bool_and_le_ite (P := P_arc (g_step t 6)) fun h1 h2 ↦
      ⟨(hb1 _).mp h1, (hb1 _).mp h2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hr12.1, hr12.2, rfl⟩)))⟩
    have ha7 := bool_and_le_ite (P := P_arc (g_step t 7)) fun h1 h2 ↦
      ⟨(hb1 _).mp h1, (hb0 _).mp h2,
        Or.inr (Or.inr (Or.inr (Or.inr ⟨hr12.1, hr12.2, hc01⟩)))⟩
    have hu0 := bool_false_le_ite (a := pa1 t.1 || b0 (2 * t.1 + 1))
        (P := P_unabs (g_unabs (.inl (t, 0)))) fun hf ↦ by
      simp only [Bool.or_eq_false_iff] at hf
      change v1 (2 * t.1) ∉ (triangularGrid n m).closedInNeighborSet S
      rw [(triangularGrid n m).mem_closedInNeighborSet_iff, not_or]
      refine ⟨fun hm ↦ ?_, fun ⟨w, hwS, hadj⟩ ↦ ?_⟩
      · rcases htc : t.1 with _ | t' <;>
          (have hpa := hf.1; simp [htc, pa1, (hb1 _).mpr (by simpa [htc] using hm)] at hpa)
      · rcases hout_even_c1 t.1 hm0 w hadj with ⟨_, rfl⟩ | ⟨hpos, rfl⟩
        · have hb := hf.2; rw [(hb0 _).mpr hwS] at hb; exact Bool.noConfusion hb
        · rcases htc : t.1 with _ | t'; · omega
          have hpa := hf.1; have hw' : v0 (2 * t' + 1) ∈ S := by convert hwS using 2; omega
          simp [htc, pa1, (hb0 _).mpr hw'] at hpa
    have hu1 := bool_false_le_ite
        (a := b0 (2 * t.1 + 1) || b1 (2 * t.1 + 1) || b0 (2 * t.1) || b0 (2 * t.1 + 2))
        (P := P_unabs (g_unabs (.inl (t, 1)))) fun hf ↦ by
      simp only [Bool.or_eq_false_iff] at hf
      change v0 (2 * t.1 + 1) ∉ (triangularGrid n m).closedInNeighborSet S
      rw [(triangularGrid n m).mem_closedInNeighborSet_iff, not_or]
      refine ⟨fun hm ↦ ?_, fun ⟨w, hwS, hadj⟩ ↦ ?_⟩
      · have h := hf.1.1.1; rw [(hb0 _).mpr hm] at h; exact Bool.noConfusion h
      · rcases hout_odd_c0 t.1 hm1 w hadj with rfl | rfl | rfl
        · have h := hf.1.1.2; rw [(hb1 _).mpr hwS] at h; exact Bool.noConfusion h
        · have h := hf.1.2; rw [(hb0 _).mpr hwS] at h; exact Bool.noConfusion h
        · have h := hf.2; rw [(hb0 _).mpr hwS] at h; exact Bool.noConfusion h
    have hu2 := bool_false_le_ite (a := b1 (2 * t.1 + 1) || b1 (2 * t.1) || b1 (2 * t.1 + 2))
        (P := P_unabs (g_unabs (.inl (t, 2)))) fun hf ↦ by
      simp only [Bool.or_eq_false_iff] at hf
      change v1 (2 * t.1 + 1) ∉ (triangularGrid n m).closedInNeighborSet S
      rw [(triangularGrid n m).mem_closedInNeighborSet_iff, not_or]
      refine ⟨fun hm ↦ ?_, fun ⟨w, hwS, hadj⟩ ↦ ?_⟩
      · have h := hf.1.1; rw [(hb1 _).mpr hm] at h; exact Bool.noConfusion h
      · rcases hout_odd_c1 t.1 hm1 w hadj with rfl | rfl
        · have h := hf.1.2; rw [(hb1 _).mpr hwS] at h; exact Bool.noConfusion h
        · have h := hf.2; rw [(hb1 _).mpr hwS] at h; exact Bool.noConfusion h
    omega
  have hend_unabs := bool_false_le_ite (a := pa1 T)
      (P := P_unabs (g_unabs (.inr PUnit.unit))) fun hf ↦ by
    change v1 (2 * T) ∉ (triangularGrid n m).closedInNeighborSet S
    rw [(triangularGrid n m).mem_closedInNeighborSet_iff, not_or]
    refine ⟨fun hm ↦ ?_, fun ⟨w, hwS, hadj⟩ ↦ ?_⟩
    · rcases htc : T with _ | t'; · omega
      simp [htc, pa1, (hb1 _).mpr (by simpa [htc] using hm)] at hf
    · rcases hout_even_c1 T (by dsimp [m]; omega) w hadj with ⟨h2, _⟩ | ⟨_, rfl⟩
      · dsimp [m] at h2; omega
      · rcases htc : T with _ | t'; · omega
        have hw' : v0 (2 * t' + 1) ∈ S := by convert hwS using 2; omega
        simp [htc, pa1, (hb0 _).mpr hw'] at hf
  have htel : ∀ r : ℕ, r + 1 ≤
      2 * ((if b0 0 && b1 0 then 1 else 0) + ∑ t ∈ Finset.range r, stepD t) +
        gridRowPot (b0 (2 * r)) (b1 (2 * r)) (pa1 r) := fun r ↦ by
    induction r with
    | zero => simpa [pa1] using gridRowPot_base (b0 0) (b1 0)
    | succ r ih =>
      have hst := gridRowPot_step (b0 (2 * r)) (b1 (2 * r)) (pa1 r) (b0 (2 * r + 1))
        (b1 (2 * r + 1)) (b0 (2 * r + 2)) (b1 (2 * r + 2)) (hpa_valid r)
      have hsr : stepD r = gridStepDelta (b0 (2 * r)) (b1 (2 * r)) (pa1 r) (b0 (2 * r + 1))
        (b1 (2 * r + 1)) (b0 (2 * r + 2)) (b1 (2 * r + 2)) := rfl
      have h2r : 2 * (r + 1) = 2 * r + 2 := by ring
      have hpar : pa1 (r + 1) = (b1 (2 * r + 2) || b0 (2 * r + 1)) := by simp only [pa1, h2r]
      rw [Finset.sum_range_succ, hsr, hpar, congrArg b0 h2r, congrArg b1 h2r]; omega
  have htelT := htel T; rw [← Fin.sum_univ_eq_sum_range] at htelT
  have hend_pot := gridRowPot_odd_end (b0 (2 * T)) (b1 (2 * T)) (pa1 T) (hpa_valid T)
  have hstep_sum_le : (∑ t : Fin T, stepD t.1) ≤
      (∑ p : Fin T × Fin 8, if P_arc (g_arc (.inr p)) then 1 else 0) +
      (∑ p : Fin T × Fin 3, if P_unabs (g_unabs (.inl p)) then 1 else 0) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ ↦ hstep_cost t
  omega

/-- For every `k ≥ 1` and `n > 1`, $\kappa(T(n, 4k - 1)) = k$. -/
theorem kernelSubdivisionNumber_triangularGrid_four_mul_sub_one {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 < n) :
    kernelSubdivisionNumber (triangularGrid n (4 * k - 1)) = k := by
  refine le_antisymm
    ((kernelSubdivisionNumber_triangularGrid_odd_le hn (by omega) (by omega)).trans_eq (by omega))
    ?_
  rw [show 4 * k - 1 = 2 * (2 * k - 1) + 1 by omega]
  exact le_trans (by omega)
    (odd_rows_le_kernelSubdivisionNumber_triangularGrid (T := 2 * k - 1) hn (by omega))

/-- For every `k ≥ 1` and `n > 1`, $\kappa(T(n, 4k + 1)) = k$. -/
theorem kernelSubdivisionNumber_triangularGrid_four_mul_add_one {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 < n) :
    kernelSubdivisionNumber (triangularGrid n (4 * k + 1)) = k := by
  refine le_antisymm
    ((kernelSubdivisionNumber_triangularGrid_odd_le hn (by omega) (by omega)).trans_eq (by omega))
    ?_
  rw [show 4 * k + 1 = 2 * (2 * k) + 1 by ring]
  exact le_trans (by omega)
    (odd_rows_le_kernelSubdivisionNumber_triangularGrid (T := 2 * k) hn (by omega))

/-- For every `n > 1`, $\kappa(T(n, 3)) = 1$. -/
theorem kernelSubdivisionNumber_triangularGrid_three {n : ℕ} (hn : 1 < n) :
    kernelSubdivisionNumber (triangularGrid n 3) = 1 :=
  kernelSubdivisionNumber_triangularGrid_four_mul_sub_one (k := 1) le_rfl hn

/-- For every `n > 1`, $\kappa(T(n, 5)) = 1$. -/
theorem kernelSubdivisionNumber_triangularGrid_five {n : ℕ} (hn : 1 < n) :
    kernelSubdivisionNumber (triangularGrid n 5) = 1 :=
  kernelSubdivisionNumber_triangularGrid_four_mul_add_one (k := 1) le_rfl hn

end Papers.arxiv_2312_16651
