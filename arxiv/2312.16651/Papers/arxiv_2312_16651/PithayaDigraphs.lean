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

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card

/-!
# Pithaya (Dragon Fruit) Digraphs

This module formalizes the pithaya (dragon fruit) digraph family and its kernel-subdivision
theorems from Section 1.1 of `arXiv:2312.16651v1` (*The kernel-subdivision number of a digraph*,
by Teresa I. Hoekstra-Mendoza, Miguel E. Licona-Velázquez, and Rocío Rojas-Monroy), proved under
standard Lean axioms:

1. **Display pithaya digraphs** (`pithayaDisplayDigraph`): the literal display digraph without
   vertical `y`-arcs is acyclic, admits a kernel, and satisfies $\kappa = 0$.
2. **Pithaya digraphs** (`pithayaDigraph`): including vertical `y`-arcs
   $y_{2r}^i \to y_{2r \pm 1}^i$, satisfying the general upper bound
   $\kappa \le \lfloor n / 2 \rfloor \le n - 1$ whenever $p_i \ge 1$.
3. **Exact closed form for $p_i \ge 2$**: $\kappa = \lfloor (n + 1) / 3 \rfloor$ for all $n \ge 2$
   and $p_i \ge 2$, instantiated on the $(3)$- and $(4, 4)$-pithaya digraphs ($\kappa = 1 \ne n$).

## Main declarations

- `Papers.arxiv_2312_16651.PithayaVertex`, `Papers.arxiv_2312_16651.pithayaDisplayDigraph`
- `Papers.arxiv_2312_16651.isAcyclic_pithayaDisplayDigraph`,
  `Papers.arxiv_2312_16651.kernelSubdivisionNumber_pithayaDisplayDigraph`
- `Papers.arxiv_2312_16651.pithayaDigraph`
- `Papers.arxiv_2312_16651.kernelSubdivisionNumber_pithayaDigraph_le_div_two`,
  `Papers.arxiv_2312_16651.kernelSubdivisionNumber_pithayaDigraph_le_pred`
- `Papers.arxiv_2312_16651.kernelSubdivisionNumber_pithayaDigraph`,
  `Papers.arxiv_2312_16651.kernelSubdivisionNumber_pithayaDigraph_three`,
  `Papers.arxiv_2312_16651.kernelSubdivisionNumber_pithayaDigraph_four_four`

## Source correspondence

- Section 1.1, Pithaya digraphs (lines 719–811): `PithayaVertex`, `pithayaDisplayDigraph`,
  `pithayaDigraph`, `kernelSubdivisionNumber_pithayaDisplayDigraph`,
  `kernelSubdivisionNumber_pithayaDigraph`.

## Formalization notes

1. **Pithaya digraphs (lines 719–729)**: `pithayaDisplayDigraph` is acyclic ($\kappa = 0$), and
   `pithayaDigraph` (with vertical `y`-arcs) has $\kappa = \lfloor (n + 1) / 3 \rfloor < n$ for all
   $n \ge 2, p_i \ge 2$.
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

private lemma sum_exists_fiber_le_ncard {α β : Type*} [Finite α] [Fintype β]
    (P : α → Prop) (π : α → β) [DecidablePred fun b ↦ ∃ a, P a ∧ π a = b] :
    (∑ b : β, if ∃ a, P a ∧ π a = b then 1 else 0) ≤ {a : α | P a}.ncard := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let f : {b : β // ∃ a, P a ∧ π a = b} → α := fun b ↦ b.2.choose
  have hf_inj : Function.Injective f := fun b₁ b₂ h ↦ Subtype.ext <|
    b₁.2.choose_spec.2.symm.trans ((congrArg π h).trans b₂.2.choose_spec.2)
  calc
    (∑ b : β, if ∃ a, P a ∧ π a = b then 1 else 0)
      = ∑ _ : {b : β // ∃ a, P a ∧ π a = b}, 1 := by
        rw [← Finset.card_filter, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
          Fintype.card_subtype]
    _ ≤ ∑ b : {b : β // ∃ a, P a ∧ π a = b}, if P (f b) then 1 else 0 :=
        Finset.sum_le_sum fun b _ ↦ by have := b.2.choose_spec.1; split_ifs <;> omega
    _ ≤ {a : α | P a}.ncard := sum_comp_le_ncard_of_injective hf_inj

private lemma ncard_le_of_subset_range {α : Type*} {A : Set α} {K : ℕ}
    (f : Fin K → α) (hsub : ∀ x ∈ A, ∃ i : Fin K, f i = x) : A.ncard ≤ K := by
  classical
  let img : Finset α := Finset.univ.image f
  have hA : A ⊆ (img : Set α) := fun x hx ↦ let ⟨i, hi⟩ := hsub x hx
    hi ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i))
  exact (Set.ncard_le_ncard hA img.finite_toSet).trans
    ((Set.ncard_coe_finset img).trans_le (Finset.card_image_le.trans (by simp)))

private lemma bool_false_le_ite {a : Bool} {P : Prop} [Decidable P] (h : a = false → P) :
    (if a then 0 else 1) ≤ (if P then 1 else 0) := by cases a <;> simp_all

private lemma not_or_self (a : Bool) : (!a || a) = true := by cases a <;> rfl

private lemma not_or_self_or (a b : Bool) : (!a || (a || b)) = true := by cases a <;> rfl

private lemma pithaya_x_ext {n : ℕ} {p : Fin (n - 1) → ℕ} {i₁ i₂ : Fin (n - 1)}
    {j₁ : Fin (p i₁)} {j₂ : Fin (p i₂)} (hi : i₁ = i₂) (hj : j₁.1 = j₂.1) :
    PithayaVertex.x i₁ j₁ = .x i₂ j₂ := by subst hi; exact congrArg _ (Fin.ext hj)

private lemma pithaya_y_ext {n : ℕ} {p : Fin (n - 1) → ℕ} {i₁ i₂ : Fin (n - 1)}
    {j₁ : Fin (p i₁)} {j₂ : Fin (p i₂)} (hi : i₁ = i₂) (hj : j₁.1 = j₂.1) :
    PithayaVertex.y i₁ j₁ = .y i₂ j₂ := by subst hi; exact congrArg _ (Fin.ext hj)

private lemma pithaya_z_ext {n : ℕ} {p : Fin (n - 1) → ℕ} {i₁ i₂ : Fin (n - 1)}
    {j₁ : Fin (p i₁)} {j₂ : Fin (p i₂)} (hi : i₁ = i₂) (hj : j₁.1 = j₂.1) :
    PithayaVertex.z i₁ j₁ = .z i₂ j₂ := by subst hi; exact congrArg _ (Fin.ext hj)

/-- Adjacency predicate for the literal display pithaya digraph (without vertical `y`-arcs). -/
def pithayaDisplayAdj {n : ℕ} {p : Fin (n - 1) → ℕ} :
    PithayaVertex p → PithayaVertex p → Prop
  | .hub k, .x i j => k.1 = i.1 ∧ j.1 % 2 = 0
  | .x i j, .y i' j' => i = i' ∧ j.1 = j'.1 ∧ j.1 % 2 = 0
  | .hub k, .z i j => k.1 = i.1 + 1 ∧ j.1 % 2 = 0
  | .z i j, .y i' j' => i = i' ∧ j.1 = j'.1 ∧ j.1 % 2 = 0
  | .x i j, .hub k => k.1 = i.1 ∧ j.1 % 2 = 1
  | .y i j, .x i' j' => i = i' ∧ j.1 = j'.1 ∧ j.1 % 2 = 1
  | .z i j, .hub k => k.1 = i.1 + 1 ∧ j.1 % 2 = 1
  | .y i j, .z i' j' => i = i' ∧ j.1 = j'.1 ∧ j.1 % 2 = 1
  | _, _ => False

/-- The literal display pithaya digraph on `PithayaVertex p` (omitting vertical `y`-arcs). -/
def pithayaDisplayDigraph {n : ℕ} (p : Fin (n - 1) → ℕ) : Digraph (PithayaVertex p) where
  Adj := pithayaDisplayAdj

/-- Definitional equation for `pithayaDisplayDigraph`. -/
theorem pithayaDisplayDigraph_def {n : ℕ} (p : Fin (n - 1) → ℕ) :
    pithayaDisplayDigraph p = { Adj := pithayaDisplayAdj } := by rfl

/-- Adjacency characterization for `pithayaDisplayDigraph`. -/
@[simp, grind =]
theorem pithayaDisplayDigraph_adj {n : ℕ} {p : Fin (n - 1) → ℕ} (u v : PithayaVertex p) :
    (pithayaDisplayDigraph p).Adj u v ↔ pithayaDisplayAdj u v := by rfl

/-- `pithayaDisplayDigraph p` is acyclic for every tuple `p`. -/
theorem isAcyclic_pithayaDisplayDigraph {n : ℕ} (p : Fin (n - 1) → ℕ) :
    (pithayaDisplayDigraph p).IsAcyclic := by
  let rk : PithayaVertex p → ℕ
    | .y _ j => if j.1 % 2 = 1 then 0 else 4
    | .x _ j | .z _ j => if j.1 % 2 = 1 then 1 else 3
    | .hub _ => 2
  have hstep : ∀ {u v : PithayaVertex p}, (pithayaDisplayDigraph p).Adj u v → rk u < rk v := by
    intro u v hadj
    cases u <;> cases v <;> simp only [pithayaDisplayDigraph_adj, pithayaDisplayAdj] at hadj <;>
      dsimp [rk] <;> split_ifs <;> omega
  rw [Digraph.isAcyclic_iff]
  have htrans : ∀ {u v : PithayaVertex p},
      TransGen (pithayaDisplayDigraph p).Adj u v → rk u < rk v := by
    intro u v h; induction h with
    | single hadj => exact hstep hadj
    | tail _ hadj ih => exact ih.trans (hstep hadj)
  exact fun v hv ↦ Nat.lt_irrefl _ (htrans hv)

/-- `pithayaDisplayDigraph p` admits an ordinary digraph kernel. -/
theorem hasKernel_pithayaDisplayDigraph {n : ℕ} (p : Fin (n - 1) → ℕ) :
    HasKernel (pithayaDisplayDigraph p) :=
  HasKernel.of_isAcyclic (isAcyclic_pithayaDisplayDigraph p)

/-- The kernel-subdivision number of `pithayaDisplayDigraph p` is `0`. -/
theorem kernelSubdivisionNumber_pithayaDisplayDigraph {n : ℕ} (p : Fin (n - 1) → ℕ) :
    kernelSubdivisionNumber (pithayaDisplayDigraph p) = 0 :=
  kernelSubdivisionNumber_eq_zero_iff.mpr (hasKernel_pithayaDisplayDigraph p)

/-- Vertical `y`-column adjacency predicate (`y_{2r}^i → y_{2r ± 1}^i` in 0-indexed rows). -/
def pithayaVerticalYAdj {n : ℕ} {p : Fin (n - 1) → ℕ} :
    PithayaVertex p → PithayaVertex p → Prop
  | .y i j, .y i' j' => i = i' ∧ j.1 % 2 = 0 ∧ (j'.1 + 1 = j.1 ∨ j.1 + 1 = j'.1)
  | _, _ => False

/-- The `(p₀, …, p_{n-2})`-pithaya digraph on `PithayaVertex p`, combining the display arcs
between hubs and lobes with the vertical `y`-column arcs `y_{2r}^i → y_{2r ± 1}^i`. -/
def pithayaDigraph {n : ℕ} (p : Fin (n - 1) → ℕ) : Digraph (PithayaVertex p) where
  Adj u v := pithayaDisplayAdj u v ∨ pithayaVerticalYAdj u v

/-- Definitional equation for `pithayaDigraph`. -/
theorem pithayaDigraph_def {n : ℕ} (p : Fin (n - 1) → ℕ) :
    pithayaDigraph p = { Adj := fun u v ↦ pithayaDisplayAdj u v ∨ pithayaVerticalYAdj u v } := by
  rfl

/-- Adjacency characterization for `pithayaDigraph`. -/
@[simp, grind =]
theorem pithayaDigraph_adj {n : ℕ} {p : Fin (n - 1) → ℕ} (u v : PithayaVertex p) :
    (pithayaDigraph p).Adj u v ↔ pithayaDisplayAdj u v ∨ pithayaVerticalYAdj u v := by rfl

/-- Decidability of adjacency in `pithayaDigraph p`. -/
instance instDecidableRelPithayaDigraphAdj {n : ℕ} (p : Fin (n - 1) → ℕ) :
    DecidableRel (pithayaDigraph p).Adj
  | .hub k, .x i j => inferInstanceAs (Decidable ((k.1 = i.1 ∧ j.1 % 2 = 0) ∨ False))
  | .x i j, .y i' j' =>
      inferInstanceAs (Decidable ((i = i' ∧ j.1 = j'.1 ∧ j.1 % 2 = 0) ∨ False))
  | .hub k, .z i j => inferInstanceAs (Decidable ((k.1 = i.1 + 1 ∧ j.1 % 2 = 0) ∨ False))
  | .z i j, .y i' j' =>
      inferInstanceAs (Decidable ((i = i' ∧ j.1 = j'.1 ∧ j.1 % 2 = 0) ∨ False))
  | .x i j, .hub k => inferInstanceAs (Decidable ((k.1 = i.1 ∧ j.1 % 2 = 1) ∨ False))
  | .y i j, .x i' j' =>
      inferInstanceAs (Decidable ((i = i' ∧ j.1 = j'.1 ∧ j.1 % 2 = 1) ∨ False))
  | .z i j, .hub k => inferInstanceAs (Decidable ((k.1 = i.1 + 1 ∧ j.1 % 2 = 1) ∨ False))
  | .y i j, .z i' j' =>
      inferInstanceAs (Decidable ((i = i' ∧ j.1 = j'.1 ∧ j.1 % 2 = 1) ∨ False))
  | .y i j, .y i' j' => inferInstanceAs
      (Decidable (False ∨ (i = i' ∧ j.1 % 2 = 0 ∧ (j'.1 + 1 = j.1 ∨ j.1 + 1 = j'.1))))
  | .hub _, .hub _ | .hub _, .y _ _ | .x _ _, .x _ _ | .x _ _, .z _ _
  | .y _ _, .hub _ | .z _ _, .x _ _ | .z _ _, .z _ _ =>
      inferInstanceAs (Decidable (False ∨ False))

private def pithayaHalfSet {n : ℕ} (p : Fin (n - 1) → ℕ) : Set (PithayaVertex p) :=
  {v | match v with
       | .hub k => k.1 % 2 = 0 | .x i j => i.1 % 2 = 1 ∧ j.1 % 2 = 1
       | .z i j => i.1 % 2 = 0 ∧ j.1 % 2 = 1 | .y _ j => j.1 % 2 = 0}

/-- Whenever every lobe has `p i ≥ 1`, `kernelSubdivisionNumber (pithayaDigraph p) ≤ n / 2`. -/
theorem kernelSubdivisionNumber_pithayaDigraph_le_div_two {n : ℕ} {p : Fin (n - 1) → ℕ}
    (hp : ∀ i, 1 ≤ p i) :
    kernelSubdivisionNumber (pithayaDigraph p) ≤ n / 2 := by
  have hsink : {v : PithayaVertex p | (pithayaDigraph p).IsSink v} ⊆ pithayaHalfSet p := by
    rintro (⟨k, hk⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩) hv
    · by_cases hn1 : n ≤ 1; · change k % 2 = 0; omega
      exfalso; by_cases hkn : k < n - 1
      · exact ((pithayaDigraph p).isSink_iff.mp hv)
          (.x ⟨k, hkn⟩ ⟨0, by have := hp ⟨k, hkn⟩; omega⟩) (Or.inl ⟨rfl, rfl⟩)
      · have hi : n - 2 < n - 1 := by omega
        exact ((pithayaDigraph p).isSink_iff.mp hv)
          (.z ⟨n - 2, hi⟩ ⟨0, by have := hp ⟨n - 2, hi⟩; omega⟩) (Or.inl ⟨by dsimp; omega, rfl⟩)
    · exfalso; by_cases hj : j.1 % 2 = 0
      · exact ((pithayaDigraph p).isSink_iff.mp hv) (.y i j) (Or.inl ⟨rfl, rfl, hj⟩)
      · exact ((pithayaDigraph p).isSink_iff.mp hv) (.hub ⟨i.1, by have := i.2; omega⟩)
          (Or.inl ⟨rfl, by omega⟩)
    · change j.1 % 2 = 0; by_contra hj
      exact ((pithayaDigraph p).isSink_iff.mp hv) (.x i j) (Or.inl ⟨rfl, rfl, by omega⟩)
    · exfalso; by_cases hj : j.1 % 2 = 0
      · exact ((pithayaDigraph p).isSink_iff.mp hv) (.y i j) (Or.inl ⟨rfl, rfl, hj⟩)
      · exact ((pithayaDigraph p).isSink_iff.mp hv) (.hub ⟨i.1 + 1, by have := i.2; omega⟩)
          (Or.inl ⟨rfl, by omega⟩)
  have harc : {e : PithayaVertex p × PithayaVertex p |
      e.1 ∈ pithayaHalfSet p ∧ e.2 ∈ pithayaHalfSet p ∧ (pithayaDigraph p).Adj e.1 e.2} = ∅ := by
    ext ⟨u, v⟩; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨hu, hv, hadj⟩
    cases u <;> cases v <;>
      dsimp [pithayaHalfSet, pithayaDigraph, pithayaDisplayAdj, pithayaVerticalYAdj] at hu hv hadj
    all_goals rcases hadj with h | h <;> try exact False.elim h
    all_goals omega
  have hunabs :
      ((pithayaDigraph p).closedInNeighborSet (pithayaHalfSet p))ᶜ.ncard ≤ n / 2 := by
    refine ncard_le_of_subset_range
      (fun t : Fin (n / 2) ↦ .hub ⟨2 * t.1 + 1, by have := t.2; omega⟩) ?_
    rintro (⟨k, hk⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩) hu
    · by_cases hev : k % 2 = 0
      · exact (hu ((pithayaDigraph p).mem_closedInNeighborSet_iff.mpr (Or.inl hev))).elim
      · refine ⟨⟨k / 2, by omega⟩, ?_⟩; congr 1; exact Fin.ext (by dsimp; omega)
    · exfalso; apply hu; rw [(pithayaDigraph p).mem_closedInNeighborSet_iff]
      by_cases hj : j.1 % 2 = 0; · exact Or.inr ⟨.y i j, hj, Or.inl ⟨rfl, rfl, hj⟩⟩
      by_cases hi : i.1 % 2 = 1; · exact Or.inl ⟨hi, by omega⟩
      exact Or.inr ⟨.hub ⟨i.1, by have := i.2; omega⟩, by dsimp [pithayaHalfSet]; omega,
        Or.inl ⟨rfl, by omega⟩⟩
    · exfalso; apply hu; rw [(pithayaDigraph p).mem_closedInNeighborSet_iff]
      by_cases hj : j.1 % 2 = 0; · exact Or.inl hj
      by_cases hi : i.1 % 2 = 1
      · exact Or.inr ⟨.x i j, ⟨hi, by omega⟩, Or.inl ⟨rfl, rfl, by omega⟩⟩
      · exact Or.inr ⟨.z i j, ⟨by omega, by omega⟩, Or.inl ⟨rfl, rfl, by omega⟩⟩
    · exfalso; apply hu; rw [(pithayaDigraph p).mem_closedInNeighborSet_iff]
      by_cases hj : j.1 % 2 = 0; · exact Or.inr ⟨.y i j, hj, Or.inl ⟨rfl, rfl, hj⟩⟩
      by_cases hi : i.1 % 2 = 0; · exact Or.inl ⟨hi, by omega⟩
      exact Or.inr ⟨.hub ⟨i.1 + 1, by have := i.2; omega⟩, by dsimp [pithayaHalfSet]; omega,
        Or.inl ⟨rfl, by omega⟩⟩
  refine (kernelSubdivisionNumber_le_cost hsink).trans ?_
  rw [kernelSubdivisionCost_def, harc, Set.ncard_empty, zero_add]; exact hunabs

/-- For `n ≥ 2` and `∀ i, 1 ≤ p i`, `kernelSubdivisionNumber (pithayaDigraph p) ≤ n - 1`. -/
theorem kernelSubdivisionNumber_pithayaDigraph_le_pred {n : ℕ} {p : Fin (n - 1) → ℕ}
    (hn : 2 ≤ n) (hp : ∀ i, 1 ≤ p i) :
    kernelSubdivisionNumber (pithayaDigraph p) ≤ n - 1 :=
  (kernelSubdivisionNumber_pithayaDigraph_le_div_two hp).trans (by omega)

private lemma sinkSet_pithayaDigraph_eq_empty {n : ℕ} {p : Fin (n - 1) → ℕ}
    (hn : 2 ≤ n) (hp : ∀ i, 2 ≤ p i) :
    {v : PithayaVertex p | (pithayaDigraph p).IsSink v} = ∅ := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, (pithayaDigraph p).isSink_iff,
    not_forall, Classical.not_not]
  rcases v with ⟨k, hk⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩
  · by_cases hkn : k < n - 1
    · exact ⟨.x ⟨k, hkn⟩ ⟨0, by have := hp ⟨k, hkn⟩; omega⟩, Or.inl ⟨rfl, rfl⟩⟩
    · have hi : n - 2 < n - 1 := by omega
      exact ⟨.z ⟨n - 2, hi⟩ ⟨0, by have := hp ⟨n - 2, hi⟩; omega⟩, Or.inl ⟨by dsimp; omega, rfl⟩⟩
  · by_cases hj : j.1 % 2 = 0
    · exact ⟨.y i j, Or.inl ⟨rfl, rfl, hj⟩⟩
    · exact ⟨.hub ⟨i.1, by have := i.2; omega⟩, Or.inl ⟨rfl, by omega⟩⟩
  · by_cases hj : j.1 % 2 = 0
    · by_cases hj0 : j.1 = 0
      · exact ⟨.y i ⟨1, by have := hp i; omega⟩, Or.inr ⟨rfl, hj, Or.inr (by dsimp; omega)⟩⟩
      · exact ⟨.y i ⟨j.1 - 1, by have := j.2; omega⟩, Or.inr ⟨rfl, hj, Or.inl (by dsimp; omega)⟩⟩
    · exact ⟨.x i j, Or.inl ⟨rfl, rfl, by omega⟩⟩
  · by_cases hj : j.1 % 2 = 0
    · exact ⟨.y i j, Or.inl ⟨rfl, rfl, hj⟩⟩
    · exact ⟨.hub ⟨i.1 + 1, by have := i.2; omega⟩, Or.inl ⟨rfl, by omega⟩⟩

private def pithayaThirdSet {n : ℕ} (p : Fin (n - 1) → ℕ) : Set (PithayaVertex p) :=
  {v | match v with
       | .hub k => k.1 % 3 = 0
       | .x i j => (i.1 % 3 = 1 ∧ j.1 = 0) ∨ (i.1 % 3 ≠ 0 ∧ j.1 % 2 = 1)
       | .z i j => (i.1 % 3 = 1 ∧ j.1 = 0) ∨ (i.1 % 3 ≠ 2 ∧ j.1 % 2 = 1)
       | .y i j => j.1 % 2 = 0 ∧ (i.1 % 3 ≠ 1 ∨ j.1 ≠ 0)}

private lemma kernelSubdivisionNumber_pithayaDigraph_le_third {n : ℕ} {p : Fin (n - 1) → ℕ}
    (hn : 2 ≤ n) (hp : ∀ i, 2 ≤ p i) :
    kernelSubdivisionNumber (pithayaDigraph p) ≤ (n + 1) / 3 := by
  have hsink : {v : PithayaVertex p | (pithayaDigraph p).IsSink v} ⊆ pithayaThirdSet p := by
    rw [sinkSet_pithayaDigraph_eq_empty hn hp]; exact Set.empty_subset _
  have harc : {e : PithayaVertex p × PithayaVertex p |
      e.1 ∈ pithayaThirdSet p ∧ e.2 ∈ pithayaThirdSet p ∧ (pithayaDigraph p).Adj e.1 e.2} = ∅ := by
    ext ⟨u, v⟩; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨hu, hv, hadj⟩
    cases u <;> cases v <;>
      dsimp [pithayaThirdSet, pithayaDigraph, pithayaDisplayAdj, pithayaVerticalYAdj] at hu hv hadj
    all_goals rcases hadj with h | h <;> try exact False.elim h
    all_goals try (rcases h with ⟨rfl, _⟩; omega)
    all_goals omega
  have hunabs :
      ((pithayaDigraph p).closedInNeighborSet (pithayaThirdSet p))ᶜ.ncard ≤ (n + 1) / 3 := by
    refine ncard_le_of_subset_range (fun t : Fin ((n + 1) / 3) ↦
      if h : 3 * t.1 + 1 < n - 1 then
        .y ⟨3 * t.1 + 1, h⟩ ⟨0, by have := hp ⟨3 * t.1 + 1, h⟩; omega⟩
      else .hub ⟨n - 1, by omega⟩) ?_
    rintro (⟨k, hk⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩) hu
    · by_cases hk0 : k % 3 = 0
      · exact (hu ((pithayaDigraph p).mem_closedInNeighborSet_iff.mpr (Or.inl hk0))).elim
      by_cases hk2 : k % 3 = 2
      · exfalso; apply hu; rw [(pithayaDigraph p).mem_closedInNeighborSet_iff]
        have hi : k - 1 < n - 1 := by omega
        exact Or.inr ⟨.z ⟨k - 1, hi⟩ ⟨0, by have := hp ⟨k - 1, hi⟩; omega⟩,
          Or.inl ⟨by dsimp; omega, rfl⟩, Or.inl ⟨by dsimp; omega, rfl⟩⟩
      · by_cases hkn : k < n - 1
        · exfalso; apply hu; rw [(pithayaDigraph p).mem_closedInNeighborSet_iff]
          exact Or.inr ⟨.x ⟨k, hkn⟩ ⟨0, by have := hp ⟨k, hkn⟩; omega⟩,
            Or.inl ⟨by dsimp; omega, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
        · refine ⟨⟨k / 3, by omega⟩, ?_⟩
          have hnot : ¬ (3 * (k / 3) + 1 < n - 1) := by omega
          simp only [hnot, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
    · exfalso; apply hu; rw [(pithayaDigraph p).mem_closedInNeighborSet_iff]
      by_cases hj : j.1 % 2 = 0
      · by_cases h10 : i.1 % 3 = 1 ∧ j.1 = 0; · exact Or.inl (Or.inl h10)
        exact Or.inr ⟨.y i j, ⟨hj, by omega⟩, Or.inl ⟨rfl, rfl, hj⟩⟩
      · by_cases hi0 : i.1 % 3 = 0
        · exact Or.inr ⟨.hub ⟨i.1, by have := i.2; omega⟩, hi0, Or.inl ⟨rfl, by omega⟩⟩
        · exact Or.inl (Or.inr ⟨hi0, by omega⟩)
    · by_cases hj : j.1 % 2 = 0
      · by_cases hbad : i.1 % 3 = 1 ∧ j.1 = 0
        · refine ⟨⟨i.1 / 3, by have := i.2; omega⟩, ?_⟩
          have hlt : 3 * (i.1 / 3) + 1 < n - 1 := by have := i.2; omega
          simp only [hlt, ↓reduceDIte]
          exact pithaya_y_ext (Fin.ext (by dsimp; omega)) hbad.2.symm
        · exact (hu ((pithayaDigraph p).mem_closedInNeighborSet_iff.mpr
            (Or.inl ⟨hj, by omega⟩))).elim
      · exfalso; apply hu; rw [(pithayaDigraph p).mem_closedInNeighborSet_iff]
        by_cases hi0 : i.1 % 3 = 0
        · exact Or.inr ⟨.z i j, Or.inr ⟨by omega, by omega⟩, Or.inl ⟨rfl, rfl, by omega⟩⟩
        · exact Or.inr ⟨.x i j, Or.inr ⟨hi0, by omega⟩, Or.inl ⟨rfl, rfl, by omega⟩⟩
    · exfalso; apply hu; rw [(pithayaDigraph p).mem_closedInNeighborSet_iff]
      by_cases hj : j.1 % 2 = 0
      · by_cases h10 : i.1 % 3 = 1 ∧ j.1 = 0; · exact Or.inl (Or.inl h10)
        exact Or.inr ⟨.y i j, ⟨hj, by omega⟩, Or.inl ⟨rfl, rfl, hj⟩⟩
      · by_cases hi2 : i.1 % 3 = 2
        · exact Or.inr ⟨.hub ⟨i.1 + 1, by have := i.2; omega⟩,
            by dsimp [pithayaThirdSet]; omega, Or.inl ⟨rfl, by omega⟩⟩
        · exact Or.inl (Or.inr ⟨hi2, by omega⟩)
  refine (kernelSubdivisionNumber_le_cost hsink).trans ?_
  rw [kernelSubdivisionCost_def, harc, Set.ncard_empty, zero_add]; exact hunabs

private def pithayaPot : Bool → Bool → ℕ
  | false, false => 2 | true, true => 1 | _, _ => 0

private lemma pithayaPot_base : ∀ h0 : Bool, 1 ≤ pithayaPot h0 h0 := by decide

private lemma pithayaPot_step :
    ∀ hk pak hn aL aR : Bool, (!hk || pak) = true →
      pithayaPot hk pak + 1 ≤
        3 * ((if (hk && hn) || aL || aR then 1 else 0) + (if pak || aL then 0 else 1)) +
          pithayaPot hn (hn || aR) := by decide

private lemma pithayaPot_end :
    ∀ hk pak : Bool, (!hk || pak) = true →
      pithayaPot hk pak ≤ 3 * (if pak then 0 else 1) + 1 := by decide

private lemma pithaya_out_x {n : ℕ} {p : Fin (n - 1) → ℕ} {i : Fin (n - 1)} {j : Fin (p i)}
    {w : PithayaVertex p} (hadj : (pithayaDigraph p).Adj (.x i j) w) :
    (j.1 % 2 = 0 ∧ w = .y i j) ∨ (j.1 % 2 = 1 ∧ ∃ k : Fin n, k.1 = i.1 ∧ w = .hub k) := by
  cases w <;> simp only [pithayaDigraph_adj, pithayaDisplayAdj, pithayaVerticalYAdj,
    or_false] at hadj
  · exact Or.inr ⟨hadj.2, _, hadj.1, rfl⟩
  · exact Or.inl ⟨hadj.2.2, (pithaya_y_ext hadj.1 hadj.2.1).symm⟩

private lemma pithaya_out_z {n : ℕ} {p : Fin (n - 1) → ℕ} {i : Fin (n - 1)} {j : Fin (p i)}
    {w : PithayaVertex p} (hadj : (pithayaDigraph p).Adj (.z i j) w) :
    (j.1 % 2 = 0 ∧ w = .y i j) ∨ (j.1 % 2 = 1 ∧ ∃ k : Fin n, k.1 = i.1 + 1 ∧ w = .hub k) := by
  cases w <;> simp only [pithayaDigraph_adj, pithayaDisplayAdj, pithayaVerticalYAdj,
    or_false] at hadj
  · exact Or.inr ⟨hadj.2, _, hadj.1, rfl⟩
  · exact Or.inl ⟨hadj.2.2, (pithaya_y_ext hadj.1 hadj.2.1).symm⟩

private lemma pithaya_out_y {n : ℕ} {p : Fin (n - 1) → ℕ} {i : Fin (n - 1)} {j : Fin (p i)}
    {w : PithayaVertex p} (hadj : (pithayaDigraph p).Adj (.y i j) w) :
    (j.1 % 2 = 1 ∧ (w = .x i j ∨ w = .z i j)) ∨
      (j.1 % 2 = 0 ∧ ∃ j' : Fin (p i), j'.1 % 2 = 1 ∧ w = .y i j') := by
  cases w <;> simp only [pithayaDigraph_adj, pithayaDisplayAdj, pithayaVerticalYAdj,
    or_false, false_or] at hadj
  · exact Or.inl ⟨hadj.2.2, Or.inl (pithaya_x_ext hadj.1 hadj.2.1).symm⟩
  · rcases hadj with ⟨rfl, h0, _⟩; exact Or.inr ⟨h0, _, by omega, rfl⟩
  · exact Or.inl ⟨hadj.2.2, Or.inr (pithaya_z_ext hadj.1 hadj.2.1).symm⟩

private lemma third_le_kernelSubdivisionNumber_pithayaDigraph {n : ℕ} {p : Fin (n - 1) → ℕ}
    (hn : 2 ≤ n) (hp : ∀ i, 2 ≤ p i) :
    (n + 1) / 3 ≤ kernelSubdivisionNumber (pithayaDigraph p) := by
  classical
  obtain ⟨S, _, hcost⟩ := exists_sinkSet_subset_cost_eq_kernelSubdivisionNumber (pithayaDigraph p)
  rw [← hcost, kernelSubdivisionCost_def]
  let P_arc (e : PithayaVertex p × PithayaVertex p) : Prop :=
    e.1 ∈ S ∧ e.2 ∈ S ∧ (pithayaDigraph p).Adj e.1 e.2
  let P_unabs (v : PithayaVertex p) : Prop := v ∉ (pithayaDigraph p).closedInNeighborSet S
  change (n + 1) / 3 ≤ {a | P_arc a}.ncard + {a | P_unabs a}.ncard
  let π_arc : PithayaVertex p × PithayaVertex p → Fin (n - 1) := fun e ↦
    match e.1, e.2 with
    | .x i _, _ | .y i _, _ | .z i _, _ => i
    | _, .x i _ | _, .y i _ | _, .z i _ => i
    | _, _ => ⟨0, by omega⟩
  let π_vert : PithayaVertex p → Fin (n - 1) ⊕ Fin n
    | .hub k => .inr k | .x i _ | .y i _ | .z i _ => .inl i
  have harc_sum := sum_exists_fiber_le_ncard P_arc π_arc
  have hunabs_sum := sum_exists_fiber_le_ncard P_unabs π_vert
  rw [Fintype.sum_sum_type] at hunabs_sum
  let hFin (k : ℕ) : Fin n := ⟨if k < n then k else 0, by split_ifs with h <;> omega⟩
  have hhFin : ∀ {k : ℕ}, k < n → (hFin k).1 = k :=
    fun {k} hk ↦ by simp only [hFin, hk, ↓reduceIte]
  let hHub (k : ℕ) : Bool := decide (.hub (hFin k) ∈ S)
  let aL (k : ℕ) : Bool :=
    if hk : k < n - 1 then decide (∃ j : Fin (p ⟨k, hk⟩), j.1 % 2 = 0 ∧ .x ⟨k, hk⟩ j ∈ S)
    else false
  let aR (k : ℕ) : Bool :=
    if hk : k < n - 1 then decide (∃ j : Fin (p ⟨k, hk⟩), j.1 % 2 = 0 ∧ .z ⟨k, hk⟩ j ∈ S)
    else false
  let pa : ℕ → Bool | 0 => hHub 0 | k + 1 => hHub (k + 1) || aR k
  have hpa_valid : ∀ k : ℕ, (!hHub k || pa k) = true := fun k ↦ by
    cases k; · exact not_or_self _
    exact not_or_self_or _ _
  have hlobe_err : ∀ i : Fin (n - 1),
      (if (hHub i.1 && hHub (i.1 + 1)) || aL i.1 || aR i.1 then 1 else 0) ≤
        (if ∃ e, P_arc e ∧ π_arc e = i then 1 else 0) +
        (if ∃ v, P_unabs v ∧ π_vert v = .inl i then 1 else 0) := by
    intro i; have hi := i.2
    by_cases hcond : ((hHub i.1 && hHub (i.1 + 1)) || aL i.1 || aR i.1) = true
    · simp only [hcond, ↓reduceIte]; by_contra hzero
      have hno_arc : ∀ u v, π_arc (u, v) = i → u ∈ S → v ∈ S →
          ¬ (pithayaDigraph p).Adj u v := fun u v hπ hu hv hadj ↦ by
        have : ∃ e, P_arc e ∧ π_arc e = i := ⟨(u, v), ⟨hu, hv, hadj⟩, hπ⟩
        split_ifs at hzero <;> omega
      have hall_abs : ∀ v, π_vert v = .inl i →
          v ∈ (pithayaDigraph p).closedInNeighborSet S := fun v hπ ↦ by
        by_contra hna
        have : ∃ w, P_unabs w ∧ π_vert w = .inl i := ⟨v, hna, hπ⟩
        split_ifs at hzero <;> omega
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hcond
      rcases hcond with (⟨hL, hR⟩ | haL) | haR
      · have hhL : .hub (hFin i.1) ∈ S := decide_eq_true_iff.mp hL
        have hhR : .hub (hFin (i.1 + 1)) ∈ S := decide_eq_true_iff.mp hR
        let j0 : Fin (p i) := ⟨0, by have := hp i; omega⟩
        let j1 : Fin (p i) := ⟨1, by have := hp i; omega⟩
        have hnx1 : .x i j1 ∉ S := fun hm ↦ hno_arc (.x i j1) (.hub (hFin i.1)) rfl hm hhL
          (Or.inl ⟨hhFin (by omega), rfl⟩)
        have hnz1 : .z i j1 ∉ S := fun hm ↦
          hno_arc (.z i j1) (.hub (hFin (i.1 + 1))) rfl hm hhR (Or.inl ⟨hhFin (by omega), rfl⟩)
        have hy1 : .y i j1 ∈ S := by
          rcases (pithayaDigraph p).mem_closedInNeighborSet_iff.mp (hall_abs (.y i j1) rfl) with
            hm | ⟨w, hwS, hadj⟩
          · exact hm
          · rcases pithaya_out_y hadj with ⟨_, rfl | rfl⟩ | ⟨hev, _⟩
            · exact (hnx1 hwS).elim
            · exact (hnz1 hwS).elim
            · dsimp [j1] at hev; omega
        have hny0 : .y i j0 ∉ S := fun hm ↦ hno_arc (.y i j0) (.y i j1) rfl hm hy1
          (Or.inr ⟨rfl, rfl, Or.inr rfl⟩)
        have hnx0 : .x i j0 ∉ S := fun hm ↦
          hno_arc (.hub (hFin i.1)) (.x i j0) rfl hhL hm (Or.inl ⟨hhFin (by omega), rfl⟩)
        obtain ⟨w, hwS, hadj⟩ := ((pithayaDigraph p).mem_closedInNeighborSet_iff.mp
          (hall_abs (.x i j0) rfl)).resolve_left hnx0
        rcases pithaya_out_x hadj with ⟨_, rfl⟩ | ⟨ho, _⟩
        · exact hny0 hwS
        · dsimp [j0] at ho; omega
      · simp only [aL, hi, ↓reduceDIte, decide_eq_true_iff] at haL
        obtain ⟨j, hje, hxj⟩ := haL
        obtain ⟨w, hwS, hadj⟩ := ((pithayaDigraph p).mem_closedInNeighborSet_iff.mp
          (hall_abs (.y i j) rfl)).resolve_left
            fun hm ↦ hno_arc (.x i j) (.y i j) rfl hxj hm (Or.inl ⟨rfl, rfl, hje⟩)
        rcases pithaya_out_y hadj with ⟨ho, _⟩ | ⟨_, j', hj'o, rfl⟩; · omega
        obtain ⟨u, huS, hadj'⟩ := ((pithayaDigraph p).mem_closedInNeighborSet_iff.mp
          (hall_abs (.x i j') rfl)).resolve_left
            fun hm ↦ hno_arc (.y i j') (.x i j') rfl hwS hm (Or.inl ⟨rfl, rfl, hj'o⟩)
        rcases pithaya_out_x hadj' with ⟨h0, _⟩ | ⟨_, k, hki, rfl⟩; · omega
        exact hno_arc (.hub k) (.x i j) rfl huS hxj (Or.inl ⟨hki, hje⟩)
      · simp only [aR, hi, ↓reduceDIte, decide_eq_true_iff] at haR
        obtain ⟨j, hje, hzj⟩ := haR
        obtain ⟨w, hwS, hadj⟩ := ((pithayaDigraph p).mem_closedInNeighborSet_iff.mp
          (hall_abs (.y i j) rfl)).resolve_left
            fun hm ↦ hno_arc (.z i j) (.y i j) rfl hzj hm (Or.inl ⟨rfl, rfl, hje⟩)
        rcases pithaya_out_y hadj with ⟨ho, _⟩ | ⟨_, j', hj'o, rfl⟩; · omega
        obtain ⟨u, huS, hadj'⟩ := ((pithayaDigraph p).mem_closedInNeighborSet_iff.mp
          (hall_abs (.z i j') rfl)).resolve_left
            fun hm ↦ hno_arc (.y i j') (.z i j') rfl hwS hm (Or.inl ⟨rfl, rfl, hj'o⟩)
        rcases pithaya_out_z hadj' with ⟨h0, _⟩ | ⟨_, k, hki, rfl⟩; · omega
        exact hno_arc (.hub k) (.z i j) rfl huS hzj (Or.inl ⟨hki, hje⟩)
    · simp only [Bool.not_eq_true] at hcond; simp [hcond]
  have hhub_unabs : ∀ k : Fin n,
      (if (pa k.1 || aL k.1) then 0 else 1) ≤
        (if ∃ v, P_unabs v ∧ π_vert v = .inr k then 1 else 0) := by
    intro ⟨k, hk⟩; refine bool_false_le_ite fun hf ↦ ?_
    simp only [Bool.or_eq_false_iff] at hf
    have hk_eq : hFin k = ⟨k, hk⟩ := Fin.ext (hhFin hk)
    refine ⟨.hub ⟨k, hk⟩, ?_, rfl⟩
    change .hub ⟨k, hk⟩ ∉ (pithayaDigraph p).closedInNeighborSet S
    rw [(pithayaDigraph p).mem_closedInNeighborSet_iff, not_or]
    refine ⟨fun hm ↦ ?_, fun ⟨w, hwS, hadj⟩ ↦ ?_⟩
    · rcases k with _ | k' <;> (have hpa := hf.1; simp [pa, hHub, hk_eq, hm] at hpa)
    · cases w <;>
        simp only [pithayaDigraph_adj, pithayaDisplayAdj, pithayaVerticalYAdj, or_false] at hadj
      · rcases hadj with ⟨rfl, hje⟩; have ha := hf.2; have hi' := (‹Fin (n - 1)›).2
        simp only [aL, hi', ↓reduceDIte, decide_eq_false_iff_not, not_exists, not_and] at ha
        exact ha _ hje hwS
      · rcases hadj with ⟨hki, hje⟩; rcases k with _ | k'; · omega
        have hpa := hf.1; have hk' : k' = (‹Fin (n - 1)›).1 := by omega
        subst hk'; have hi' := (‹Fin (n - 1)›).2
        simp only [pa, Bool.or_eq_false_iff, aR, hi', ↓reduceDIte,
          decide_eq_false_iff_not, not_exists, not_and] at hpa
        exact hpa.2 _ hje hwS
  let stepP (k : ℕ) : ℕ :=
    (if (hHub k && hHub (k + 1)) || aL k || aR k then 1 else 0) + (if pa k || aL k then 0 else 1)
  have htel : ∀ r : ℕ,
      r + 1 ≤ 3 * (∑ k ∈ Finset.range r, stepP k) + pithayaPot (hHub r) (pa r) := fun r ↦ by
    induction r with
    | zero => simpa [pa] using pithayaPot_base (hHub 0)
    | succ r ih =>
      have hst := pithayaPot_step (hHub r) (pa r) (hHub (r + 1)) (aL r) (aR r) (hpa_valid r)
      have hsr : stepP r = (if (hHub r && hHub (r + 1)) || aL r || aR r then 1 else 0) +
        (if pa r || aL r then 0 else 1) := rfl
      have hpar : pa (r + 1) = (hHub (r + 1) || aR r) := rfl
      rw [Finset.sum_range_succ, hsr, hpar]; omega
  have htel_end := htel (n - 1); rw [← Fin.sum_univ_eq_sum_range] at htel_end
  have hend_pot := pithayaPot_end (hHub (n - 1)) (pa (n - 1)) (hpa_valid (n - 1))
  have haL_last : aL (n - 1) = false := by simp [aL]
  have hhub_split :
      (∑ k : Fin (n - 1), if pa k.1 || aL k.1 then 0 else 1) +
        (if pa (n - 1) then 0 else 1) ≤
      ∑ k : Fin n, if ∃ v, P_unabs v ∧ π_vert v = .inr k then 1 else 0 := by
    rcases n with _ | m'; · omega
    rw [Fin.sum_univ_castSucc]
    refine Nat.add_le_add (Finset.sum_le_sum fun i _ ↦ hhub_unabs i.castSucc) ?_
    have hlast := hhub_unabs (Fin.last m')
    have haL_m : aL m' = false := by simpa using haL_last
    rw [Fin.val_last, haL_m, Bool.or_false] at hlast; exact hlast
  have hlobe_sum :
      (∑ i : Fin (n - 1),
        if (hHub i.1 && hHub (i.1 + 1)) || aL i.1 || aR i.1 then 1 else 0) ≤
      (∑ i : Fin (n - 1), if ∃ e, P_arc e ∧ π_arc e = i then 1 else 0) +
      (∑ i : Fin (n - 1), if ∃ v, P_unabs v ∧ π_vert v = .inl i then 1 else 0) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ ↦ hlobe_err i
  have hstep_eq : (∑ i : Fin (n - 1), stepP i.1) =
      (∑ i : Fin (n - 1),
        if (hHub i.1 && hHub (i.1 + 1)) || aL i.1 || aR i.1 then 1 else 0) +
      (∑ i : Fin (n - 1), if pa i.1 || aL i.1 then 0 else 1) := Finset.sum_add_distrib
  omega

/-- For every `n ≥ 2` and tuple `p : Fin (n - 1) → ℕ` with `∀ i, 2 ≤ p i`, the pithaya digraph
has exact kernel-subdivision number $\kappa = \lfloor (n + 1) / 3 \rfloor$. -/
theorem kernelSubdivisionNumber_pithayaDigraph {n : ℕ} {p : Fin (n - 1) → ℕ}
    (hn : 2 ≤ n) (hp : ∀ i, 2 ≤ p i) :
    kernelSubdivisionNumber (pithayaDigraph p) = (n + 1) / 3 :=
  le_antisymm (kernelSubdivisionNumber_pithayaDigraph_le_third hn hp)
    (third_le_kernelSubdivisionNumber_pithayaDigraph hn hp)

/-- The `(3)`-pithaya digraph (`n = 2`, single lobe of height `3`) has kernel-subdivision number
`1 ≠ 2`. -/
theorem kernelSubdivisionNumber_pithayaDigraph_three :
    kernelSubdivisionNumber (pithayaDigraph (n := 2) (fun _ ↦ 3)) = 1 ∧
      kernelSubdivisionNumber (pithayaDigraph (n := 2) (fun _ ↦ 3)) ≠ 2 := by
  have h := kernelSubdivisionNumber_pithayaDigraph (n := 2) (p := fun _ ↦ 3)
    (by omega) (fun _ ↦ by omega)
  exact ⟨h, by omega⟩

/-- The `(4, 4)`-pithaya digraph (`n = 3`, two lobes of height `4`) has kernel-subdivision number
`1 ≠ 3`. -/
theorem kernelSubdivisionNumber_pithayaDigraph_four_four :
    kernelSubdivisionNumber (pithayaDigraph (n := 3) (fun _ ↦ 4)) = 1 ∧
      kernelSubdivisionNumber (pithayaDigraph (n := 3) (fun _ ↦ 4)) ≠ 3 := by
  have h := kernelSubdivisionNumber_pithayaDigraph (n := 3) (p := fun _ ↦ 4)
    (by omega) (fun _ ↦ by omega)
  exact ⟨h, by omega⟩

/-- Every display pithaya digraph `pithayaDisplayDigraph p` is loopless. -/
theorem isLoopless_pithayaDisplayDigraph {n : ℕ} (p : Fin (n - 1) → ℕ) :
    (pithayaDisplayDigraph p).IsLoopless := by
  intro v hv
  cases v <;> simp [pithayaDisplayDigraph_adj, pithayaDisplayAdj] at hv

/-- Every pithaya digraph `pithayaDigraph p` is loopless. -/
theorem isLoopless_pithayaDigraph {n : ℕ} (p : Fin (n - 1) → ℕ) :
    (pithayaDigraph p).IsLoopless := by
  intro v hv
  cases v <;> simp [pithayaDigraph_adj, pithayaDisplayAdj, pithayaVerticalYAdj] at hv

/-- Standing-hypothesis non-vacuity witness for finite loopless pithaya digraphs with
`2 ≤ n` and `∀ i, 2 < p i`. -/
theorem pithayaDigraph_nonempty_isLoopless :
    ∃ (n : ℕ) (p : Fin (n - 1) → ℕ), 2 ≤ n ∧ (∀ i, 2 < p i) ∧
      Nonempty (PithayaVertex p) ∧ Finite (PithayaVertex p) ∧ (pithayaDigraph p).IsLoopless :=
  ⟨3, fun _ ↦ 4, by omega, fun _ ↦ by simp, ⟨.hub 0⟩, inferInstance,
    isLoopless_pithayaDigraph _⟩

/-- Case-2 refutation of the literal pithaya theorem (`main.tex:727–729`) under the literal
display definition (`pithayaDisplayDigraph`). -/
theorem not_forall_pithayaDisplayDigraph_kernelSubdivisionNumber_eq :
    ¬ ∀ (n : ℕ) (p : Fin (n - 1) → ℕ),
      2 ≤ n → (∀ i, 2 < p i) → kernelSubdivisionNumber (pithayaDisplayDigraph p) = n := by
  intro hall
  have h := hall 3 (fun _ ↦ 4) (by omega) (fun _ ↦ by omega)
  rw [kernelSubdivisionNumber_pithayaDisplayDigraph] at h
  omega

/-- Case-2 refutation of the literal pithaya theorem (`main.tex:727–729`) with vertical `y`-arcs
included (`pithayaDigraph`), witnessed at the `(4, 4)`-pithaya digraph (`κ = 1 ≠ 3`). -/
theorem not_forall_pithayaDigraph_kernelSubdivisionNumber_eq :
    ¬ ∀ (n : ℕ) (p : Fin (n - 1) → ℕ),
      2 ≤ n → (∀ i, 2 < p i) → kernelSubdivisionNumber (pithayaDigraph p) = n := by
  intro hall
  exact kernelSubdivisionNumber_pithayaDigraph_four_four.2
    (hall 3 (fun _ ↦ 4) (by omega) (fun _ ↦ by omega))

end Papers.arxiv_2312_16651
