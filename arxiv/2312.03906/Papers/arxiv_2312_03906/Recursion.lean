module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, Devin Smedira, "Computing
   the Volume of a Restricted Independent Set Polytope Deterministically", arXiv:2312.03906
   (v1), https://arxiv.org/abs/2312.03906v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2312_03906.Defs

import Mathlib.Algebra.BigOperators.Fin

/-!
# Telescoping Product and Recursive Structure of Marginal Probabilities

Formalizes the telescoping partition-function representation, multiplicative error propagation,
and the recursive marginal probability decomposition (`Proposition recursion`, `Lemma recursive`,
and `Lemma normalizing`) from Gamarnik--Smedira (`arXiv:2312.03906v1`).

## Main declarations

- `prefixZeroAssign`, `telescoping_partitionFn`, `telescoping_approx_ratio`: telescoping product
  expansion of $Z(G)$ and multiplicative error bound across marginal approximations.
- `unconstrainedNeighbors`, `assignPrefix`, `trueMarginals`: ordered unconstrained neighbors
  and true marginal vector $x^i(\bar{n}_i)$ along neighbor prefixes.
- `recursionNum`, `recursionDenom`, `recursionMap`: numerator $U_n$, truncated denominator $L_b$,
  and recursion operator $f_{n,b}$ (agreeing with $f_n$ when $b + M \le N$).
- `partitionFn_update_zero`, `partitionFn_update_eq_sum`, `recursive_deconstruction_mul`,
  `recursive_deconstruction`, `normalizing_term`, `marginalProb_eq_recursionMap`: complete proof
  of Recursive Deconstruction, Normalizing Term, and the recursion proposition.

## Source correspondence

- `sections/definitions.tex`: telescoping product (lines 76–98),
  `eq:f_n` (lines 118–119), and Proposition `\label{recursion}` (lines 123–130).
- `sections/preliminaries.tex`: Lemma `\label{recursive}`
  (lines 7–12) and Lemma `\label{normalizing}` (lines 42–45).

## Formalization Notes

- When vertex `v` has constrained neighbors in `β` with maximum value `b` such that `N - b < M`,
  the denominator sum in `f_n` must be truncated to `m ≤ min M (N - b)`; `recursionMap` implements
  this exact truncation and proves equality with the untruncated operator when `b + M ≤ N`.
-/

public section

namespace Papers.arxiv_2312_03906

/-! ### 1. Telescoping Partition-Function Product -/

section Telescoping

variable {V : Type*} [DecidableEq V]

/-- Updates a partial assignment `β` by setting each vertex in `vs` to `some 0`. -/
def prefixZeroAssign (β : V → Option ℕ) (vs : List V) : V → Option ℕ :=
  vs.foldl (fun acc v ↦ Function.update acc v (some 0)) β

lemma prefixZeroAssign_nil (β : V → Option ℕ) : prefixZeroAssign β [] = β := by rfl

lemma prefixZeroAssign_cons (β : V → Option ℕ) (v : V) (vs : List V) :
    prefixZeroAssign β (v :: vs) = prefixZeroAssign (Function.update β v (some 0)) vs := by rfl

lemma prefixZeroAssign_take_succ (β : V → Option ℕ) (vs : List V) (k : ℕ) (hk : k < vs.length) :
    prefixZeroAssign β (vs.take (k + 1)) =
      Function.update (prefixZeroAssign β (vs.take k)) vs[k] (some 0) := by
  rw [prefixZeroAssign, prefixZeroAssign, List.take_add_one, List.getElem?_eq_getElem hk,
    Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma prefixZeroAssign_apply_mem (β : V → Option ℕ) {vs : List V} {v : V} (hv : v ∈ vs) :
    prefixZeroAssign β vs v = some 0 := by
  induction vs generalizing β with
  | nil => simp at hv
  | cons u us ih =>
    rw [prefixZeroAssign_cons]
    rcases List.mem_cons.mp hv with rfl | hus
    · by_cases hu : v ∈ us
      · exact ih _ hu
      · have hnot : ∀ (β' : V → Option ℕ) (l : List V), v ∉ l →
            prefixZeroAssign β' l v = β' v := by
          intro β' l hl
          induction l generalizing β' with
          | nil => rfl
          | cons a as iha =>
            rw [prefixZeroAssign_cons]
            have hne : v ≠ a := fun h ↦ hl (h ▸ List.mem_cons_self)
            rw [iha _ (fun h ↦ hl (List.mem_cons_of_mem a h)), Function.update_of_ne hne]
        rw [hnot _ us hu, Function.update_self]
    · exact ih _ hus

lemma prefixZeroAssign_apply_not_mem (β : V → Option ℕ) {vs : List V} {v : V} (hv : v ∉ vs) :
    prefixZeroAssign β vs v = β v := by
  induction vs generalizing β with
  | nil => rfl
  | cons u us ih =>
    rw [prefixZeroAssign_cons]
    have hne : v ≠ u := fun h ↦ hv (h ▸ List.mem_cons_self)
    rw [ih _ (fun h ↦ hv (List.mem_cons_of_mem u h)), Function.update_of_ne hne]

lemma isFeasibleAssign_prefixZeroAssign {G : SimpleGraph V} {U : Finset V} {M N : ℕ}
    (hMN : M ≤ N) {β : V → Option ℕ} (hβ : IsFeasibleAssign G U M N β) (vs : List V) :
    IsFeasibleAssign G U M N (prefixZeroAssign β vs) := by
  induction vs generalizing β with
  | nil => exact hβ
  | cons v vs ih =>
    rw [prefixZeroAssign_cons]
    exact ih (isFeasibleAssign_update_zero hβ v hMN)

section TelescopingCard

variable [Fintype V]

lemma partitionFn_prefixZeroAssign_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {M N : ℕ} (hMN : M ≤ N) {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U M N β) {vs : List V} (hU : ∀ v ∈ U, v ∈ vs) :
    partitionFn G U M N (prefixZeroAssign β vs) = 1 := by
  have hfeas := isFeasibleAssign_prefixZeroAssign hMN hβ vs
  have hpos := (isFeasibleAssign_iff_partitionFn_pos hMN).mp hfeas
  rw [partitionFn_def, Finset.card_eq_one]
  refine ⟨fun _ ↦ 0, ?_⟩
  ext x
  rw [Finset.mem_singleton, mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def]
  constructor
  · intro hx
    ext v
    by_cases hv : v ∈ U
    · exact hx.2.2.2 v hv 0 (prefixZeroAssign_apply_mem β (hU v hv))
    · exact hx.2.1 v hv
  · intro h
    subst h
    exact ⟨fun _ _ ↦ Nat.zero_le M, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ Nat.zero_le N,
      fun v hv c hc ↦ by
        rw [prefixZeroAssign_apply_mem β (hU v hv), Option.some.injEq] at hc
        exact hc⟩

/-- Telescoping expansion of $Z(G[U], \beta)$ along an ordering `vs` covering `U`. -/
theorem telescoping_partitionFn {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {M N : ℕ} (hMN : M ≤ N) {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U M N β) {vs : List V} (hU : ∀ v ∈ U, v ∈ vs) :
    (partitionFn G U M N β : ℝ) =
      ∏ k : Fin vs.length,
        (marginalProb G U M N (prefixZeroAssign β (vs.take k.1)) vs[k.1] 0)⁻¹ := by
  have hterm : ∀ k : Fin vs.length,
      (marginalProb G U M N (prefixZeroAssign β (vs.take k.1)) vs[k.1] 0)⁻¹ =
        (partitionFn G U M N (prefixZeroAssign β (vs.take k.1)) : ℝ) /
        (partitionFn G U M N (prefixZeroAssign β (vs.take (k.1 + 1))) : ℝ) := by
    intro k
    have hk_feas : IsFeasibleAssign G U M N (prefixZeroAssign β (vs.take k.1)) :=
      isFeasibleAssign_prefixZeroAssign hMN hβ _
    have hk_pos : partitionFn G U M N (prefixZeroAssign β (vs.take k.1)) ≠ 0 :=
      ((isFeasibleAssign_iff_partitionFn_pos hMN).mp hk_feas).ne'
    rw [marginalProb_def, ite_eq_right hk_pos, inv_div, prefixZeroAssign_take_succ β vs k.1 k.2]
  simp_rw [hterm]
  have hrec : ∀ (n : ℕ) (hn : n ≤ vs.length),
      (∏ k : Fin n,
        (partitionFn G U M N (prefixZeroAssign β (vs.take k.1)) : ℝ) /
        (partitionFn G U M N (prefixZeroAssign β (vs.take (k.1 + 1))) : ℝ)) =
      (partitionFn G U M N β : ℝ) /
      (partitionFn G U M N (prefixZeroAssign β (vs.take n)) : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hZne : (partitionFn G U M N β : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr ((isFeasibleAssign_iff_partitionFn_pos hMN).mp hβ).ne'
      simp [prefixZeroAssign_nil, div_self hZne]
    | succ n ih =>
      intro hn
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hn)]
      have hn_feas : IsFeasibleAssign G U M N (prefixZeroAssign β (vs.take n)) :=
        isFeasibleAssign_prefixZeroAssign hMN hβ _
      have hn_ne : (partitionFn G U M N (prefixZeroAssign β (vs.take n)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr ((isFeasibleAssign_iff_partitionFn_pos hMN).mp hn_feas).ne'
      rw [div_mul_div_cancel₀ hn_ne]
  rw [hrec vs.length le_rfl, List.take_length,
    partitionFn_prefixZeroAssign_eq_one hMN hβ hU, Nat.cast_one, div_one]

/-- Multiplicative error propagation for the telescoping product estimate
$\hat Z = \prod_k y_k^{-1}$. -/
theorem telescoping_approx_ratio {m : ℕ} {x y : Fin m → ℝ} {δ : ℝ}
    (hδ1 : δ ≤ 1)
    (hx : ∀ k, 0 < x k) (hy : ∀ k, 0 < y k)
    (hbound : ∀ k, 1 - δ ≤ x k / y k ∧ x k / y k ≤ 1 + δ) :
    (1 - δ) ^ m ≤ (∏ k, (y k)⁻¹) / (∏ k, (x k)⁻¹) ∧
      (∏ k, (y k)⁻¹) / (∏ k, (x k)⁻¹) ≤ (1 + δ) ^ m := by
  have hrat : (∏ k, (y k)⁻¹) / (∏ k, (x k)⁻¹) = ∏ k, (x k / y k) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
  rw [hrat]
  refine ⟨?_, ?_⟩
  · calc
      (1 - δ) ^ m = ∏ _k : Fin m, (1 - δ) := by simp
      _ ≤ ∏ k, (x k / y k) := Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr hδ1)
          fun k _ ↦ (hbound k).1
  · calc
      ∏ k, (x k / y k) ≤ ∏ _k : Fin m, (1 + δ) :=
          Finset.prod_le_prod₀ (fun k _ ↦ div_nonneg (hx k).le (hy k).le)
            fun k _ ↦ (hbound k).2
      _ = (1 + δ) ^ m := by simp

end TelescopingCard

end Telescoping

/-! ### 2. Neighbor Prefix Assignments, Recursion Operator, and Deconstruction -/

section NeighborRecursion

variable {V : Type*}

/-- Canonical list of unconstrained neighbors of `v` in `U`. -/
noncomputable def unconstrainedNeighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (β : V → Option ℕ) (v : V) : List V :=
  (U.filter fun u ↦ G.Adj v u ∧ β u = none).toList

lemma nodup_unconstrainedNeighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (β : V → Option ℕ) (v : V) :
    (unconstrainedNeighbors G U β v).Nodup :=
  Finset.nodup_toList _

lemma mem_unconstrainedNeighbors_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {β : V → Option ℕ} {v u : V} :
    u ∈ unconstrainedNeighbors G U β v ↔ u ∈ U ∧ G.Adj v u ∧ β u = none := by
  simp [unconstrainedNeighbors]

lemma unconstrainedNeighbors_subset_erase [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {β : V → Option ℕ} {v u : V} (hu : u ∈ unconstrainedNeighbors G U β v) :
    u ∈ U.erase v := by
  rw [mem_unconstrainedNeighbors_iff] at hu
  exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu.2.1).symm, hu.1⟩

/-- Tail-recursive prefix assignment along vertex list `vs` with tuple `ns : Fin vs.length → ℕ`. -/
def assignPrefix [DecidableEq V] (β : V → Option ℕ) :
    (vs : List V) → (Fin vs.length → ℕ) → V → Option ℕ
  | [], _ => β
  | v :: vs', ns => assignPrefix (Function.update β v (some (ns 0))) vs' (fun i ↦ ns i.succ)

lemma assignPrefix_nil [DecidableEq V] (β : V → Option ℕ) (ns : Fin 0 → ℕ) :
    assignPrefix β [] ns = β := by rfl

lemma assignPrefix_cons [DecidableEq V] (β : V → Option ℕ) (v : V) (vs : List V)
    (ns : Fin (v :: vs).length → ℕ) :
    assignPrefix β (v :: vs) ns =
      assignPrefix (Function.update β v (some (ns 0))) vs (fun i ↦ ns i.succ) := by rfl

lemma assignPrefix_apply_not_mem [DecidableEq V] (β : V → Option ℕ) :
    ∀ (vs : List V) (ns : Fin vs.length → ℕ) {w : V}, w ∉ vs →
      assignPrefix β vs ns w = β w
  | [], _, _, _ => rfl
  | v :: vs, ns, w, hw => by
    rw [assignPrefix_cons]
    have hne : w ≠ v := fun h ↦ hw (h ▸ List.mem_cons_self)
    have hnot : w ∉ vs := fun h ↦ hw (List.mem_cons_of_mem v h)
    rw [assignPrefix_apply_not_mem _ vs _ hnot, Function.update_of_ne hne]

lemma assignPrefix_apply_getElem [DecidableEq V] (β : V → Option ℕ) :
    ∀ (vs : List V) (_hnd : vs.Nodup) (ns : Fin vs.length → ℕ) (j : Fin vs.length),
      assignPrefix β vs ns vs[j.1] = some (ns j)
  | [], _, _, j => Fin.elim0 j
  | v :: vs, hnd, ns, ⟨0, _⟩ => by
    have hvnot : v ∉ vs := (List.nodup_cons.mp hnd).1
    simp [assignPrefix_cons, assignPrefix_apply_not_mem _ vs _ hvnot]
  | v :: vs, hnd, ns, ⟨j + 1, hj⟩ => by
    have hnd' : vs.Nodup := (List.nodup_cons.mp hnd).2
    simpa [assignPrefix_cons] using assignPrefix_apply_getElem
      (Function.update β v (some (ns 0))) vs hnd' (fun i ↦ ns i.succ)
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- The numerator $U_n(\mathbf{y}) = \sum_{\bar{n} \in S_n^d} \prod_{j=1}^d y^j(\bar{n}_j)$. -/
def recursionNum (M N d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) (n : ℕ) : ℝ :=
  ∑ ns ∈ Fintype.piFinset (fun _ : Fin d ↦ allowedRange M N n),
    ∏ j : Fin d, y j fun i : Fin (j.1 + 1) ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩

lemma recursionNum_def (M N d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) (n : ℕ) :
    recursionNum M N d y n =
      ∑ ns ∈ Fintype.piFinset (fun _ : Fin d ↦ allowedRange M N n),
        ∏ j : Fin d, y j fun i : Fin (j.1 + 1) ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩ := by
  rfl

/-- The normalizing denominator $L_b(\mathbf{y}) = \sum_{m=0}^{\min(M, N - b)} U_m(\mathbf{y})$. -/
def recursionDenom (M N b d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 0 (min M (N - b)), recursionNum M N d y m

lemma recursionDenom_def (M N b d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) :
    recursionDenom M N b d y =
      ∑ m ∈ Finset.Icc 0 (min M (N - b)), recursionNum M N d y m := by rfl

/-- The truncated recursion map $f_{n, b}(\mathbf{y}) = U_n(\mathbf{y}) / L_b(\mathbf{y})$ for
$n \le \min(M, N - b)$ (and `0` for $n > \min(M, N - b)$). -/
noncomputable def recursionMap (M N b d : ℕ)
    (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) (n : ℕ) : ℝ :=
  if n ≤ min M (N - b) then recursionNum M N d y n / recursionDenom M N b d y else 0

lemma recursionMap_def (M N b d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) (n : ℕ) :
    recursionMap M N b d y n =
      if n ≤ min M (N - b) then recursionNum M N d y n / recursionDenom M N b d y else 0 := by
  rfl

lemma recursionDenom_eq_untruncated (M N b d : ℕ)
    (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) (hb : b + M ≤ N) :
    recursionDenom M N b d y = recursionDenom M N 0 d y := by
  have hmin : min M (N - b) = M := min_eq_left (by omega)
  have hmin0 : min M (N - 0) = M := min_eq_left (by omega)
  simp only [recursionDenom_def, hmin, hmin0]

lemma recursionMap_eq_untruncated (M N b d : ℕ)
    (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) (n : ℕ) (hb : b + M ≤ N) :
    recursionMap M N b d y n = recursionMap M N 0 d y n := by
  have hmin : min M (N - b) = M := min_eq_left (by omega)
  have hmin0 : min M (N - 0) = M := min_eq_left (by omega)
  rw [recursionMap_def, recursionMap_def, hmin, hmin0, recursionDenom_eq_untruncated M N b d y hb]

/-- The true marginal vector $x^j(\bar{n}_j)$ for an ordered neighbor list `vs` in `U`. -/
noncomputable def trueMarginals [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (M N : ℕ) (β : V → Option ℕ) (vs : List V) :
    ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ :=
  fun j tup ↦
    marginalProb G U M N
      (assignPrefix β (vs.take j.1) fun i ↦
        tup ⟨i.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.2 (List.length_take_le _ _))⟩)
      vs[j.1] (tup ⟨j.1, Nat.lt_succ_self _⟩)

lemma trueMarginals_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (M N : ℕ) (β : V → Option ℕ) (vs : List V)
    (j : Fin vs.length) (tup : Fin (j.1 + 1) → ℕ) :
    trueMarginals G U M N β vs j tup =
      marginalProb G U M N
        (assignPrefix β (vs.take j.1) fun i ↦
          tup ⟨i.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.2 (List.length_take_le _ _))⟩)
        vs[j.1] (tup ⟨j.1, Nat.lt_succ_self _⟩) := by rfl

section Proofs

variable [Fintype V] [DecidableEq V]

private lemma piFinset_succ_sum (d : ℕ) (S : Finset ℕ) (g : (Fin (d + 1) → ℕ) → ℝ) :
    (∑ ns ∈ Fintype.piFinset (fun _ : Fin (d + 1) ↦ S), g ns) =
      ∑ n₀ ∈ S, ∑ ns' ∈ Fintype.piFinset (fun _ : Fin d ↦ S), g (Fin.cons n₀ ns') := by
  have himg : Fintype.piFinset (fun _ : Fin (d + 1) ↦ S) =
      (S ×ˢ Fintype.piFinset (fun _ : Fin d ↦ S)).image (fun p ↦ Fin.cons p.1 p.2) := by
    ext ns
    simp only [Fintype.mem_piFinset, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hns
      refine ⟨ns 0, fun i ↦ ns i.succ, ⟨hns 0, fun i ↦ hns i.succ⟩, ?_⟩
      ext j
      cases j using Fin.cases with
      | zero => rfl
      | succ k => rfl
    · rintro ⟨a, f, ⟨ha, hf⟩, rfl⟩ j
      cases j using Fin.cases with
      | zero => exact ha
      | succ k => exact hf k
  have hinj : Set.InjOn (fun p : ℕ × (Fin d → ℕ) ↦ (Fin.cons p.1 p.2 : Fin (d + 1) → ℕ))
      (S ×ˢ Fintype.piFinset (fun _ : Fin d ↦ S) : Finset _) := by
    rintro ⟨a₁, f₁⟩ _ ⟨a₂, f₂⟩ _ heq
    have ha : a₁ = a₂ := by simpa using congrArg (fun φ ↦ φ 0) heq
    have hf : f₁ = f₂ := by
      ext i
      simpa using congrArg (fun φ ↦ φ i.succ) heq
    exact Prod.ext ha hf
  rw [himg, Finset.sum_image hinj, Finset.sum_product]

/-- Eliminating `v ← 0` reduces `Z(G[U], (β, v ← 0))` to `Z(G[U \ v], β)`. -/
theorem relaxedIndepSetFinset_update_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {M N : ℕ} (hMN : M ≤ N) {β : V → Option ℕ}
    {v : V} (hv : v ∈ U) (hvn : β v = none) :
    relaxedIndepSetFinset G U M N (Function.update β v (some 0)) =
      relaxedIndepSetFinset G (U.erase v) M N β := by
  ext x
  simp only [mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def]
  constructor
  · intro ⟨hxM, hx0, hxE, hxB⟩
    have hxv : x v = 0 := hxB v hv 0 (by simp)
    refine ⟨fun w hw ↦ hxM w (Finset.mem_of_mem_erase hw), ?_, ?_, ?_⟩
    · intro w hw
      by_cases hwv : w = v
      · exact hwv ▸ hxv
      · exact hx0 w (fun h ↦ hw (Finset.mem_erase.mpr ⟨hwv, h⟩))
    · intro u hu w hw hadj
      exact hxE u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw) hadj
    · intro w hw c hc
      have hne : w ≠ v := (Finset.mem_erase.mp hw).1
      exact hxB w (Finset.mem_of_mem_erase hw) c (by simpa [Function.update_of_ne hne] using hc)
  · intro ⟨hxM, hx0, hxE, hxB⟩
    have hxv : x v = 0 := hx0 v (Finset.notMem_erase v U)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw
      by_cases hwv : w = v
      · exact hwv ▸ hxv ▸ Nat.zero_le M
      · exact hxM w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
    · intro w hw
      exact hx0 w (fun h ↦ hw (Finset.mem_of_mem_erase h))
    · intro u hu w hw hadj
      by_cases huv : u = v
      · subst huv
        have hwv : w ≠ u := (G.ne_of_adj hadj).symm
        have hwm := hxM w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
        omega
      · by_cases hwv : w = v
        · subst hwv
          have hum := hxM u (Finset.mem_erase.mpr ⟨huv, hu⟩)
          omega
        · exact hxE u (Finset.mem_erase.mpr ⟨huv, hu⟩) w (Finset.mem_erase.mpr ⟨hwv, hw⟩) hadj
    · intro w hw c hc
      by_cases hwv : w = v
      · subst hwv
        simp only [Function.update_self, Option.some.injEq] at hc
        exact hc ▸ hxv
      · rw [Function.update_of_ne hwv] at hc
        exact hxB w (Finset.mem_erase.mpr ⟨hwv, hw⟩) c hc

theorem partitionFn_update_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {M N : ℕ} (hMN : M ≤ N) {β : V → Option ℕ}
    {v : V} (hv : v ∈ U) (hvn : β v = none) :
    partitionFn G U M N (Function.update β v (some 0)) = partitionFn G (U.erase v) M N β := by
  rw [partitionFn_def, partitionFn_def, relaxedIndepSetFinset_update_zero hMN hv hvn]

/-- Decomposing `Z(G[U], (β, v ← n))` by summing over assignments to unconstrained neighbors
of `v` in `allowedRange M N n`. -/
theorem partitionFn_update_eq_sum {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {M N : ℕ} (hMN : M ≤ N) {β : V → Option ℕ}
    {v : V} (hv : v ∈ U) (hvn : β v = none) {n : ℕ}
    (hnM : n ≤ M) (hnb : n + maxNeighborConstraint G U β v ≤ N) :
    partitionFn G U M N (Function.update β v (some n)) =
      ∑ ns ∈ Fintype.piFinset
        (fun _ : Fin (unconstrainedNeighbors G U β v).length ↦ allowedRange M N n),
        partitionFn G (U.erase v) M N (assignPrefix β (unconstrainedNeighbors G U β v) ns) := by
  let vs := unconstrainedNeighbors G U β v
  have hnd : vs.Nodup := nodup_unconstrainedNeighbors G U β v
  let S := Fintype.piFinset (fun _ : Fin vs.length ↦ allowedRange M N n)
  let imageSet := S.biUnion fun ns ↦
    (relaxedIndepSetFinset G (U.erase v) M N (assignPrefix β vs ns)).image
      (fun x' ↦ Function.update x' v n)
  have heq : relaxedIndepSetFinset G U M N (Function.update β v (some n)) = imageSet := by
    ext x
    simp only [imageSet, Finset.mem_biUnion, Finset.mem_image, mem_relaxedIndepSetFinset_iff,
      isRelaxedIndepSet_def]
    constructor
    · intro ⟨hxM, hx0, hxE, hxB⟩
      have hxv : x v = n := hxB v hv n (by simp)
      let ns : Fin vs.length → ℕ := fun i ↦ x vs[i.1]
      refine ⟨ns, Fintype.mem_piFinset.mpr fun i ↦ ?_, Function.update x v 0, ?_, ?_⟩
      · have hiU : vs[i.1] ∈ U := (mem_unconstrainedNeighbors_iff G).mp (List.getElem_mem i.2) |>.1
        have hiAdj : G.Adj v vs[i.1] :=
          (mem_unconstrainedNeighbors_iff G).mp (List.getElem_mem i.2) |>.2.1
        rw [mem_allowedRange_iff_add (by omega : n ≤ N)]
        refine ⟨hxM vs[i.1] hiU, ?_⟩
        simpa [ns, hxv, add_comm] using hxE v hv vs[i.1] hiU hiAdj
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro w hw
          have hne : w ≠ v := (Finset.mem_erase.mp hw).1
          simpa [Function.update_of_ne hne] using hxM w (Finset.mem_of_mem_erase hw)
        · intro w hw
          by_cases hwv : w = v
          · simp [hwv]
          · have hwU : w ∉ U := fun h ↦ hw (Finset.mem_erase.mpr ⟨hwv, h⟩)
            simpa [Function.update_of_ne hwv] using hx0 w hwU
        · intro u hu w hw hadj
          have hne1 : u ≠ v := (Finset.mem_erase.mp hu).1
          have hne2 : w ≠ v := (Finset.mem_erase.mp hw).1
          simpa [Function.update_of_ne hne1, Function.update_of_ne hne2] using
            hxE u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw) hadj
        · intro w hw c hc
          have hne : w ≠ v := (Finset.mem_erase.mp hw).1
          rw [Function.update_of_ne hne]
          by_cases hmem : w ∈ vs
          · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
            rw [assignPrefix_apply_getElem β vs hnd ns ⟨j, hj⟩, Option.some.injEq] at hc
            exact hc ▸ rfl
          · rw [assignPrefix_apply_not_mem β vs ns hmem] at hc
            exact hxB w (Finset.mem_of_mem_erase hw) c (by rw [Function.update_of_ne hne]; exact hc)
      · ext w
        by_cases hwv : w = v
        · simp [hwv, hxv]
        · simp [Function.update_of_ne hwv]
    · rintro ⟨ns, hns, x', ⟨hx'M, hx'0, hx'E, hx'B⟩, rfl⟩
      rw [Fintype.mem_piFinset] at hns
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro w hw
        by_cases hwv : w = v
        · simp [hwv, hnM]
        · rw [Function.update_of_ne hwv]; exact hx'M w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
      · intro w hw
        have hne : w ≠ v := fun h ↦ hw (h ▸ hv)
        rw [Function.update_of_ne hne]
        exact hx'0 w (fun h ↦ hw (Finset.mem_of_mem_erase h))
      · intro u hu w hw hadj
        by_cases huv : u = v
        · subst huv
          have hwv : w ≠ u := (G.ne_of_adj hadj).symm
          have hwu' : w ∈ U.erase u := Finset.mem_erase.mpr ⟨hwv, hw⟩
          rw [Function.update_self, Function.update_of_ne hwv]
          cases hbw : β w with
          | none =>
            have hwvs : w ∈ vs := (mem_unconstrainedNeighbors_iff G).mpr ⟨hw, hadj, hbw⟩
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hwvs
            have hval := hx'B vs[j] hwu' (ns ⟨j, hj⟩)
              (assignPrefix_apply_getElem β vs hnd ns ⟨j, hj⟩)
            rw [hval]
            have hr := (mem_allowedRange_iff_add (by omega : n ≤ N)).mp (hns ⟨j, hj⟩)
            omega
          | some c =>
            have hnot : w ∉ vs := fun h ↦ by
              have := ((mem_unconstrainedNeighbors_iff G).mp h).2.2
              rw [hbw] at this; cases this
            have hval := hx'B w hwu' c (by rw [assignPrefix_apply_not_mem β vs ns hnot, hbw])
            have hcle := le_maxNeighborConstraint hw hadj hbw
            omega
        · by_cases hwv : w = v
          · subst hwv
            have huv' : u ∈ U.erase w := Finset.mem_erase.mpr ⟨huv, hu⟩
            rw [Function.update_self, Function.update_of_ne huv]
            cases hbu : β u with
            | none =>
              have huvs : u ∈ vs := (mem_unconstrainedNeighbors_iff G).mpr ⟨hu, hadj.symm, hbu⟩
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp huvs
              have hval := hx'B vs[j] huv' (ns ⟨j, hj⟩)
                (assignPrefix_apply_getElem β vs hnd ns ⟨j, hj⟩)
              rw [hval]
              have hr := (mem_allowedRange_iff_add (by omega : n ≤ N)).mp (hns ⟨j, hj⟩)
              omega
            | some c =>
              have hnot : u ∉ vs := fun h ↦ by
                have := ((mem_unconstrainedNeighbors_iff G).mp h).2.2
                rw [hbu] at this; cases this
              have hval := hx'B u huv' c (by rw [assignPrefix_apply_not_mem β vs ns hnot, hbu])
              have hcle := le_maxNeighborConstraint hu hadj.symm hbu
              omega
          · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
            exact hx'E u (Finset.mem_erase.mpr ⟨huv, hu⟩) w (Finset.mem_erase.mpr ⟨hwv, hw⟩) hadj
      · intro w hw c hc
        by_cases hwv : w = v
        · subst hwv; simp only [Function.update_self, Option.some.injEq] at hc; simp [hc]
        · rw [Function.update_of_ne hwv] at hc ⊢
          have hnot : w ∉ vs := fun h ↦ by
            have := ((mem_unconstrainedNeighbors_iff G).mp h).2.2
            rw [hc] at this; cases this
          exact hx'B w (Finset.mem_erase.mpr ⟨hwv, hw⟩) c
            (by rw [assignPrefix_apply_not_mem β vs ns hnot, hc])
  have hdisj : Set.PairwiseDisjoint (S : Set _) fun ns ↦
      (relaxedIndepSetFinset G (U.erase v) M N (assignPrefix β vs ns)).image
        (fun x' ↦ Function.update x' v n) := by
    intro ns₁ _ ns₂ _ hne
    refine Finset.disjoint_left.mpr fun y hy1 hy2 ↦ hne ?_
    obtain ⟨x₁, hx1, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨x₂, hx2, heqx⟩ := Finset.mem_image.mp hy2
    rw [mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def] at hx1 hx2
    ext i
    have hiU' : vs[i.1] ∈ U.erase v := unconstrainedNeighbors_subset_erase G (List.getElem_mem i.2)
    have hnev : vs[i.1] ≠ v := (Finset.mem_erase.mp hiU').1
    have hv1 := hx1.2.2.2 vs[i.1] hiU' (ns₁ i) (assignPrefix_apply_getElem β vs hnd ns₁ i)
    have hv2 := hx2.2.2.2 vs[i.1] hiU' (ns₂ i) (assignPrefix_apply_getElem β vs hnd ns₂ i)
    have heqv := congrFun heqx vs[i.1]
    simp only [Function.update_of_ne hnev] at heqv
    exact hv1.symm.trans (heqv.symm.trans hv2)
  have hinjUpdate : ∀ ns, Set.InjOn (fun x' : V → ℕ ↦ Function.update x' v n)
      (relaxedIndepSetFinset G (U.erase v) M N (assignPrefix β vs ns) : Set _) := by
    intro ns x₁ hx1 x₂ hx2 heq12
    rw [Finset.mem_coe, mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def] at hx1 hx2
    ext w
    by_cases hwv : w = v
    · rw [hwv, hx1.2.1 v (Finset.notMem_erase v U), hx2.2.1 v (Finset.notMem_erase v U)]
    · have := congrFun heq12 w
      simpa [Function.update_of_ne hwv] using this
  rw [partitionFn_def, heq, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun ns _ ↦ ?_
  rw [Finset.card_image_of_injOn (hinjUpdate ns), partitionFn_def]

private lemma partitionFn_mono_update {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {M N : ℕ} {β : V → Option ℕ} {v : V} (hv : β v = none) (c : ℕ) :
    partitionFn G U M N (Function.update β v (some c)) ≤ partitionFn G U M N β := by
  rw [partitionFn_def, partitionFn_def]
  refine Finset.card_le_card fun x hx ↦ ?_
  rw [mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def] at hx ⊢
  refine ⟨hx.1, hx.2.1, hx.2.2.1, fun w hw d hd ↦ ?_⟩
  by_cases hwv : w = v
  · subst hwv; simp [hv] at hd
  · exact hx.2.2.2 w hw d (by rw [Function.update_of_ne hwv]; exact hd)

private lemma partitionFn_mono_assignPrefix {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {M N : ℕ} {β : V → Option ℕ} :
    ∀ (vs : List V) (_hnd : vs.Nodup) (_hβ : ∀ w ∈ vs, β w = none)
      (ns : Fin vs.length → ℕ),
      partitionFn G U M N (assignPrefix β vs ns) ≤ partitionFn G U M N β
  | [], _, _, _ => le_rfl
  | v :: ws, hnd, hβ, ns => by
    rw [assignPrefix_cons]
    have hv : β v = none := hβ v List.mem_cons_self
    have hvnot : v ∉ ws := (List.nodup_cons.mp hnd).1
    have hws : ∀ w ∈ ws, Function.update β v (some (ns 0)) w = none := by
      intro w hw
      have hne : w ≠ v := fun h ↦ hvnot (h ▸ hw)
      rw [Function.update_of_ne hne]
      exact hβ w (List.mem_cons_of_mem v hw)
    exact (partitionFn_mono_assignPrefix ws (List.nodup_cons.mp hnd).2 hws _).trans
      (partitionFn_mono_update hv (ns 0))

/-- General multiplicative form of Recursive Deconstruction along an arbitrary neighbor list
`vs`. -/
theorem recursive_deconstruction_mul {G : SimpleGraph V} [DecidableRel G.Adj]
    (U' : Finset V) (M N : ℕ) :
    ∀ (vs : List V) (_hnd : vs.Nodup) (β : V → Option ℕ) (_hβ : ∀ w ∈ vs, β w = none)
      (S : Finset ℕ),
      (partitionFn G U' M N β : ℝ) *
        (∑ ns ∈ Fintype.piFinset (fun _ : Fin vs.length ↦ S),
          ∏ j : Fin vs.length, trueMarginals G U' M N β vs j
            fun i ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) =
        ∑ ns ∈ Fintype.piFinset (fun _ : Fin vs.length ↦ S),
          (partitionFn G U' M N (assignPrefix β vs ns) : ℝ)
  | [], _, β, _, _ => by
    simp [assignPrefix_nil]
  | v :: ws, hnd, β, hβ, S => by
    have hnd_ws : ws.Nodup := (List.nodup_cons.mp hnd).2
    have hv_not : v ∉ ws := (List.nodup_cons.mp hnd).1
    have hv_none : β v = none := hβ v List.mem_cons_self
    simp only [List.length_cons]
    rw [piFinset_succ_sum ws.length S, piFinset_succ_sum ws.length S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₀ _ ↦ ?_
    let β' := Function.update β v (some n₀)
    have hβ' : ∀ w ∈ ws, β' w = none := fun w hw ↦ by
      have hne : w ≠ v := fun h ↦ hv_not (h ▸ hw)
      rw [show β' w = Function.update β v (some n₀) w from rfl, Function.update_of_ne hne]
      exact hβ w (List.mem_cons_of_mem v hw)
    have ih := recursive_deconstruction_mul (G := G) U' M N ws hnd_ws β' hβ' S
    by_cases hZ0 : partitionFn G U' M N β = 0
    · have h0_lhs : (partitionFn G U' M N β : ℝ) = 0 := by simp [hZ0]
      rw [h0_lhs, zero_mul]
      symm
      refine Finset.sum_eq_zero fun ns' _ ↦ ?_
      have hle := partitionFn_mono_assignPrefix (G := G) (U := U') (M := M) (N := N)
        (v :: ws) hnd hβ (Fin.cons n₀ ns')
      rw [hZ0, Nat.le_zero] at hle
      simp [hle]
    · have hfirst : ∀ ns' : Fin ws.length → ℕ,
          (∏ j : Fin (ws.length + 1),
            trueMarginals G U' M N β (v :: ws) j
              (fun i ↦ (Fin.cons n₀ ns' : Fin (ws.length + 1) → ℕ)
                ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩)) =
            marginalProb G U' M N β v n₀ *
              ∏ j : Fin ws.length, trueMarginals G U' M N β' ws j
                fun i ↦ ns' ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩ := by
        intro ns'
        rw [Fin.prod_univ_succ]
        congr 1
      simp_rw [hfirst, ← Finset.mul_sum]
      have hZ_mul : (partitionFn G U' M N β : ℝ) * marginalProb G U' M N β v n₀ =
          (partitionFn G U' M N β' : ℝ) := by
        rw [marginalProb_def, ite_eq_right hZ0]
        exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hZ0)
      calc
        (partitionFn G U' M N β : ℝ) *
            (marginalProb G U' M N β v n₀ *
              ∑ ns' ∈ Fintype.piFinset (fun _ : Fin ws.length ↦ S),
                ∏ j : Fin ws.length, trueMarginals G U' M N β' ws j
                  fun i ↦ ns' ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩)
            = ((partitionFn G U' M N β : ℝ) * marginalProb G U' M N β v n₀) *
                ∑ ns' ∈ Fintype.piFinset (fun _ : Fin ws.length ↦ S),
                  ∏ j : Fin ws.length, trueMarginals G U' M N β' ws j
                    fun i ↦ ns' ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩ := by ring
        _ = (partitionFn G U' M N β' : ℝ) *
              ∑ ns' ∈ Fintype.piFinset (fun _ : Fin ws.length ↦ S),
                ∏ j : Fin ws.length, trueMarginals G U' M N β' ws j
                  fun i ↦ ns' ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩ := by rw [hZ_mul]
        _ = ∑ ns' ∈ Fintype.piFinset (fun _ : Fin ws.length ↦ S),
              (partitionFn G U' M N (assignPrefix β' ws ns') : ℝ) := ih
        _ = ∑ ns' ∈ Fintype.piFinset (fun _ : Fin ws.length ↦ S),
              (partitionFn G U' M N (assignPrefix β (v :: ws) (Fin.cons n₀ ns')) : ℝ) := rfl

/-- **Lemma (Recursive Deconstruction)** (`\label{recursive}`, `sections/preliminaries.tex:7–12`):
$x(G[U], v \leftarrow n, \beta) = x(G[U], v \leftarrow 0, \beta) \cdot U_n(\mathbf{x})$. -/
theorem recursive_deconstruction {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {M N : ℕ} (hMN : M ≤ N) {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U M N β) {v : V} (hv : v ∈ U) (hvn : β v = none)
    {n : ℕ} (hnM : n ≤ M) (hnb : n + maxNeighborConstraint G U β v ≤ N) :
    marginalProb G U M N β v n =
      marginalProb G U M N β v 0 *
        recursionNum M N (unconstrainedNeighbors G U β v).length
          (trueMarginals G (U.erase v) M N β (unconstrainedNeighbors G U β v)) n := by
  let vs := unconstrainedNeighbors G U β v
  have hZpos : 0 < partitionFn G U M N β := (isFeasibleAssign_iff_partitionFn_pos hMN).mp hβ
  have hZne : partitionFn G U M N β ≠ 0 := hZpos.ne'
  have hU'pos : 0 < partitionFn G (U.erase v) M N β :=
    (isFeasibleAssign_iff_partitionFn_pos hMN).mp (isFeasibleAssign_erase v hβ)
  have hU'ne : (partitionFn G (U.erase v) M N β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU'pos.ne'
  have hdecon := recursive_deconstruction_mul (G := G) (U.erase v) M N vs
    (nodup_unconstrainedNeighbors G U β v) β
    (fun w hw ↦ ((mem_unconstrainedNeighbors_iff G).mp hw).2.2) (allowedRange M N n)
  have hsum := partitionFn_update_eq_sum hMN hv hvn hnM hnb
  have hsumR : (partitionFn G U M N (Function.update β v (some n)) : ℝ) =
      ∑ ns ∈ Fintype.piFinset (fun _ : Fin vs.length ↦ allowedRange M N n),
        (partitionFn G (U.erase v) M N (assignPrefix β vs ns) : ℝ) := by
    exact_mod_cast hsum
  have hU_eq : recursionNum M N vs.length (trueMarginals G (U.erase v) M N β vs) n =
      (partitionFn G U M N (Function.update β v (some n)) : ℝ) /
        (partitionFn G (U.erase v) M N β : ℝ) := by
    rw [eq_div_iff hU'ne, mul_comm, recursionNum_def, hdecon, hsumR]
  rw [marginalProb_def, ite_eq_right hZne, marginalProb_def, ite_eq_right hZne,
    partitionFn_update_zero hMN hv hvn, hU_eq, mul_comm, div_mul_div_cancel₀ hU'ne]

private lemma marginalProb_update_eq_zero_of_not_feasible {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {M N : ℕ} (hMN : M ≤ N) {β : V → Option ℕ} {v : V} {m : ℕ}
    (hnot : ¬ IsFeasibleAssign G U M N (Function.update β v (some m))) :
    marginalProb G U M N β v m = 0 := by
  have h0 : partitionFn G U M N (Function.update β v (some m)) = 0 :=
    partitionFn_eq_zero_of_not_feasible hMN hnot
  rw [marginalProb_def]
  split_ifs <;> simp [h0]

/-- **Lemma (Normalizing Term)** (`\label{normalizing}`, `sections/preliminaries.tex:42–45`):
$x(G[U], v \leftarrow 0, \beta) = L_b(\mathbf{x})^{-1}$. -/
theorem normalizing_term {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {M N : ℕ} (hMN : M ≤ N) {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U M N β) {v : V} (hv : v ∈ U) (hvn : β v = none) :
    marginalProb G U M N β v 0 =
      (recursionDenom M N (maxNeighborConstraint G U β v)
        (unconstrainedNeighbors G U β v).length
        (trueMarginals G (U.erase v) M N β (unconstrainedNeighbors G U β v)))⁻¹ := by
  let b := maxNeighborConstraint G U β v
  let vs := unconstrainedNeighbors G U β v
  have hZpos : 0 < partitionFn G U M N β := (isFeasibleAssign_iff_partitionFn_pos hMN).mp hβ
  have hsum1 : ∑ m ∈ Finset.Icc 0 M, marginalProb G U M N β v m = 1 :=
    sum_marginalProb_eq_one hZpos hv hvn
  have hzero : ∀ m ∈ Finset.Icc 0 M, min M (N - b) < m → marginalProb G U M N β v m = 0 := by
    intro m _ hlt
    have hnot : ¬ IsFeasibleAssign G U M N (Function.update β v (some m)) := by
      rw [isFeasibleAssign_update_iff hMN hβ hv]
      intro ⟨_, hmb⟩
      have hmin : min M (N - b) = N - b := min_eq_right (by omega)
      omega
    exact marginalProb_update_eq_zero_of_not_feasible hMN hnot
  have hbM : b ≤ M := maxNeighborConstraint_le hβ v
  have hsub : Finset.Icc 0 (min M (N - b)) ⊆ Finset.Icc 0 M :=
    Finset.Icc_subset_Icc_right (min_le_left _ _)
  have hsum2 : ∑ m ∈ Finset.Icc 0 (min M (N - b)), marginalProb G U M N β v m = 1 := by
    rw [← hsum1]
    refine Finset.sum_subset hsub fun m hm hnot ↦ hzero m hm ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hm hnot
    exact hnot hm.1
  have hmul : ∑ m ∈ Finset.Icc 0 (min M (N - b)), marginalProb G U M N β v m =
      marginalProb G U M N β v 0 *
        recursionDenom M N b vs.length (trueMarginals G (U.erase v) M N β vs) := by
    rw [recursionDenom_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_Icc.mp hm
    exact recursive_deconstruction hMN hβ hv hvn (hm'.2.trans (min_le_left _ _))
      (by have := hm'.2.trans (min_le_right _ _); omega)
  rw [hmul] at hsum2
  exact eq_inv_of_mul_eq_one_left hsum2

/-- **Proposition (Recursion)** (`\label{recursion}`, `sections/definitions.tex:123–130`):
$x(G[U], v \leftarrow n, \beta) = f_{n, b}(\mathbf{x})$ for every $n \in [0, M]$. -/
theorem marginalProb_eq_recursionMap {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {M N : ℕ} (hMN : M ≤ N) {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U M N β) {v : V} (hv : v ∈ U) (hvn : β v = none)
    {n : ℕ} (hnM : n ≤ M) :
    marginalProb G U M N β v n =
      recursionMap M N (maxNeighborConstraint G U β v)
        (unconstrainedNeighbors G U β v).length
        (trueMarginals G (U.erase v) M N β (unconstrainedNeighbors G U β v)) n := by
  let b := maxNeighborConstraint G U β v
  rw [recursionMap_def]
  by_cases hn : n ≤ min M (N - b)
  · rw [ite_eq_left hn]
    have hbM : b ≤ M := maxNeighborConstraint_le hβ v
    have hnb : n + b ≤ N := by
      have := hn.trans (min_le_right _ _)
      omega
    rw [recursive_deconstruction hMN hβ hv hvn hnM hnb, normalizing_term hMN hβ hv hvn,
      inv_mul_eq_div]
  · rw [ite_eq_right hn]
    have hnot : ¬ IsFeasibleAssign G U M N (Function.update β v (some n)) := by
      rw [isFeasibleAssign_update_iff hMN hβ hv]
      intro ⟨_, hnb⟩
      exact hn (le_min hnM (by omega))
    exact marginalProb_update_eq_zero_of_not_feasible hMN hnot

end Proofs

end NeighborRecursion

end Papers.arxiv_2312_03906
