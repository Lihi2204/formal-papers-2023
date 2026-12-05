/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Wang, Xinmin Hou, Yue Ma, "Spectral
   extrema of graphs with bounded clique number and matching number", arXiv:2302.04695v1,
   https://arxiv.org/abs/2302.04695v1, DOI: https://doi.org/10.1016/j.laa.2023.03.026. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04695.Preliminaries
public import Papers.arxiv_2302_04695.Multipartite

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import Mathlib.Analysis.Polynomial.Basic

/-!
# Claim 3: Strict Spectral Bound `λ(G̃) < λ(G_k(n, s))`

This module formalizes Claim 3 (`\label{A}`) of Wang, Hou, and Ma (arXiv:2302.04695):
- the comparison graph family `tildeGraph b' a a₁` representing
  `K_{b'_0,...,b'_{ℓ-1}} ∨ (\overline{K_a} ∪ K_{a₁})`,
- the `b = 0` boundary case (`tildeGraph_empty_adjSpectralRadius_lt_extremalGraph`), where
  `λ(K_{2s+1} ∪ \overline{K_a}) = 2s < √(n - s) ≤ λ(G_k(n, s))`,
- the equitable quotient matrix `tildeQuotientMatrix` (`M` in `\label{EQ: e2}`), its
  characteristic polynomial factorization via rank-one determinant updates, and the rational
  spectral-radius equation `f₀`,
- the lower bound `a₁ < λ(G̃)` and the vertex-shifting inequality for `g₁`, `g₂`, `g₃`, `g₄`
  (`g₁_def`, `g₂_def`, `f₀(b', a, a₁) < f₀(b'', a + 1, a₁ - 2)`),
- the inductive proof over `t = (a₁ - 1) / 2 ≥ 1` yielding `λ(G̃) < λ(G_k(n, s))`.
-/

public section

namespace Papers.arxiv_2302_04695

open SimpleGraph
open scoped Matrix Polynomial

section TildeGraphDef

/-- The comparison graph `G̃ = K_{b'_0,...,b'_{ℓ-1}} ∨ (\overline{K_a} ∪ K_{a₁})` on vertex set
`(Σ i : Fin ℓ, Fin (b' i)) ⊕ (Fin a ⊕ Fin a₁)`. -/
def tildeGraph {ℓ : ℕ} (b' : Fin ℓ → ℕ) (a a₁ : ℕ) :
    SimpleGraph ((Σ i : Fin ℓ, Fin (b' i)) ⊕ (Fin a ⊕ Fin a₁)) :=
  SimpleGraph.join (completeMultipartiteGraphFin b')
    ((⊥ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin a₁)))

theorem tildeGraph_def {ℓ : ℕ} (b' : Fin ℓ → ℕ) (a a₁ : ℕ) :
    tildeGraph b' a a₁ =
      SimpleGraph.join (completeMultipartiteGraphFin b')
        ((⊥ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin a₁))) := by rfl

@[simp]
theorem tildeGraph_adj {ℓ : ℕ} {b' : Fin ℓ → ℕ} {a a₁ : ℕ}
    {u v : (Σ i : Fin ℓ, Fin (b' i)) ⊕ (Fin a ⊕ Fin a₁)} :
    (tildeGraph b' a a₁).Adj u v ↔
      match u, v with
      | .inl x, .inl y => x.1 ≠ y.1
      | .inl _, .inr _ => True
      | .inr _, .inl _ => True
      | .inr (.inr x), .inr (.inr y) => x ≠ y
      | .inr _, .inr _ => False := by
  rw [tildeGraph_def]
  rcases u with x | (x | x) <;> rcases v with y | (y | y) <;>
    simp [SimpleGraph.join_adj_inl, SimpleGraph.join_adj_inr,
      SimpleGraph.join_adj_inl_inr, SimpleGraph.join_adj_inr_inl]

instance instDecidableRelTildeGraphAdj {ℓ : ℕ} (b' : Fin ℓ → ℕ) (a a₁ : ℕ) :
    DecidableRel (tildeGraph b' a a₁).Adj :=
  fun u v ↦ by
    rcases u with x | (x | x) <;> rcases v with y | (y | y) <;>
      exact decidable_of_iff _ tildeGraph_adj.symm

end TildeGraphDef

section EmptyBaseCase

/-- When `ℓ = 0` (`b = 0`) and `1 ≤ a₁`, `tildeGraph b' a a₁` is isomorphic to
`K_{a₁} ∪ \overline{K_a}` and has adjacency spectral radius `a₁ - 1`. -/
theorem tildeGraph_empty_adjSpectralRadius (b' : Fin 0 → ℕ) (a : ℕ) {a₁ : ℕ}
    (ha₁ : 1 ≤ a₁) :
    (tildeGraph b' a a₁).adjSpectralRadius = (a₁ : ℝ) - 1 := by
  let G := tildeGraph b' a a₁
  let V := (Σ i : Fin 0, Fin (b' i)) ⊕ (Fin a ⊕ Fin a₁)
  have hempty : ∀ x : Fin a, G.neighborFinset (.inr (.inl x)) = ∅ := fun x ↦ by
    ext v; rcases v with y | (y | y)
    · exact Fin.elim0 y.1
    · simp [G, mem_neighborFinset]
    · simp [G, mem_neighborFinset]
  have hnb_inr : ∀ x : Fin a₁, G.neighborFinset (.inr (.inr x)) =
      (Finset.univ.erase x).image (fun y : Fin a₁ ↦ (Sum.inr (.inr y) : V)) := fun x ↦ by
    ext v; rcases v with y | (y | y)
    · exact Fin.elim0 y.1
    · simp [G, mem_neighborFinset]
    · simp only [G, mem_neighborFinset, tildeGraph_adj, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true, Sum.inr.injEq]
      exact ⟨fun hne ↦ ⟨y, hne.symm, rfl⟩, fun ⟨z, hzx, hz⟩ ↦ (hz ▸ hzx).symm⟩
  have hdeg_le : ∀ u : V, G.degree u ≤ a₁ - 1 := fun u ↦ by
    rcases u with x | (x | x)
    · exact Fin.elim0 x.1
    · rw [← card_neighborFinset_eq_degree, hempty x, Finset.card_empty]; exact Nat.zero_le _
    · rw [← card_neighborFinset_eq_degree, hnb_inr x]
      calc ((Finset.univ.erase x).image (fun y : Fin a₁ ↦ (Sum.inr (.inr y) : V))).card
          ≤ (Finset.univ.erase x).card := Finset.card_image_le
        _ = a₁ - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  have hmax : G.maxDegree ≤ a₁ - 1 := by
    have : Nonempty V := ⟨.inr (.inr ⟨0, ha₁⟩)⟩
    exact G.maxDegree_le_of_forall_degree_le (a₁ - 1) hdeg_le
  have hupper : G.adjSpectralRadius ≤ (a₁ : ℝ) - 1 := by
    have h2 : (G.maxDegree : ℝ) ≤ ((a₁ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hmax
    rw [Nat.cast_sub ha₁, Nat.cast_one] at h2
    exact G.adjSpectralRadius_le_maxDegree.trans h2
  let c : V → ℝ := fun u ↦ match u with | .inr (.inr _) => 1 | _ => 0
  have hc_ne : c ≠ 0 := Function.ne_iff.mpr ⟨.inr (.inr ⟨0, ha₁⟩), by simp [c]⟩
  have heig : G.adjMatrix ℝ *ᵥ c = ((a₁ : ℝ) - 1) • c := by
    ext u; rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    rcases u with x | (x | x)
    · exact Fin.elim0 x.1
    · simp [c, hempty x]
    · rw [hnb_inr x, Finset.sum_image (fun y₁ _ y₂ _ h ↦ Sum.inr.inj (Sum.inr.inj h))]
      simp only [c, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub ha₁, Nat.cast_one]
  have hlower : (a₁ : ℝ) - 1 ≤ G.adjSpectralRadius :=
    G.le_adjSpectralRadius_of_dotProduct_mulVec hc_ne (by rw [heig, dotProduct_smul, smul_eq_mul])
  exact le_antisymm hupper hlower

/-- **Case `b = 0` of Claim 3**: when `ℓ = 0`, `2 ≤ k`, `1 ≤ s`, and `4s² + 9s ≤ n`, the graph
`K_{2s+1} ∪ \overline{K_a}` has adjacency spectral radius `2s < √(n - s) ≤ λ(G_k(n, s))`. -/
theorem tildeGraph_empty_adjSpectralRadius_lt_extremalGraph {k n s a : ℕ}
    (hk : 2 ≤ k) (hs : 1 ≤ s) (hn : 4 * s ^ 2 + 9 * s ≤ n) (b' : Fin 0 → ℕ) :
    (tildeGraph b' a (2 * s + 1)).adjSpectralRadius <
      (extremalGraph k n s).adjSpectralRadius := by
  have hspec : (tildeGraph b' a (2 * s + 1)).adjSpectralRadius = 2 * (s : ℝ) := by
    rw [tildeGraph_empty_adjSpectralRadius b' a (by omega)]; push_cast; ring
  have hsqrt : 2 * (s : ℝ) < Real.sqrt ((n - s : ℝ)) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have hn_r : 4 * (s : ℝ) ^ 2 + 9 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    nlinarith
  rw [hspec]
  exact lt_of_lt_of_le hsqrt (sqrt_sub_le_adjSpectralRadius_extremalGraph hk hs (by nlinarith))

end EmptyBaseCase

section QuotientAndCharpoly

/-- Quotient matrix `M` of `G̃` along the partition `B'_0, ..., B'_{ℓ-1}, \tilde{A}, A_1`
(`main.tex:285-292`). -/
noncomputable def tildeQuotientMatrix {ℓ : ℕ} (b' : Fin ℓ → ℕ) (a a₁ : ℕ) :
    Matrix (Fin ℓ ⊕ Fin 2) (Fin ℓ ⊕ Fin 2) ℝ :=
  Matrix.of fun u v ↦
    match u, v with
    | .inl i, .inl j => if i = j then 0 else (b' j : ℝ)
    | .inl _, .inr s => if s = 0 then (a : ℝ) else (a₁ : ℝ)
    | .inr _, .inl j => (b' j : ℝ)
    | .inr r, .inr s => if r = 1 ∧ s = 1 then (a₁ : ℝ) - 1 else 0

theorem tildeQuotientMatrix_def {ℓ : ℕ} (b' : Fin ℓ → ℕ) (a a₁ : ℕ) :
    tildeQuotientMatrix b' a a₁ =
      Matrix.of fun u v ↦
        match u, v with
        | .inl i, .inl j => if i = j then 0 else (b' j : ℝ)
        | .inl _, .inr s => if s = 0 then (a : ℝ) else (a₁ : ℝ)
        | .inr _, .inl j => (b' j : ℝ)
        | .inr r, .inr s => if r = 1 ∧ s = 1 then (a₁ : ℝ) - 1 else 0 := by rfl

@[simp]
theorem tildeQuotientMatrix_apply {ℓ : ℕ} (b' : Fin ℓ → ℕ) (a a₁ : ℕ)
    (u v : Fin ℓ ⊕ Fin 2) :
    tildeQuotientMatrix b' a a₁ u v =
      match u, v with
      | .inl i, .inl j => if i = j then 0 else (b' j : ℝ)
      | .inl _, .inr s => if s = 0 then (a : ℝ) else (a₁ : ℝ)
      | .inr _, .inl j => (b' j : ℝ)
      | .inr r, .inr s => if r = 1 ∧ s = 1 then (a₁ : ℝ) - 1 else 0 := by rfl

/-- Canonical quotient partition of `tildeGraph b' a a₁` onto `Fin ℓ ⊕ Fin 2`. -/
def tildePartition {ℓ : ℕ} (b' : Fin ℓ → ℕ) (a a₁ : ℕ) :
    ((Σ i : Fin ℓ, Fin (b' i)) ⊕ (Fin a ⊕ Fin a₁)) → Fin ℓ ⊕ Fin 2
  | .inl x => .inl x.1
  | .inr (.inl _) => .inr 0
  | .inr (.inr _) => .inr 1

theorem tildePartition_def {ℓ : ℕ} (b' : Fin ℓ → ℕ) (a a₁ : ℕ) :
    tildePartition b' a a₁ = fun u ↦
      match u with
      | .inl x => .inl x.1
      | .inr (.inl _) => .inr 0
      | .inr (.inr _) => .inr 1 := by
  funext u; rcases u with x | (x | x) <;> rfl

@[simp]
theorem tildePartition_inl {ℓ : ℕ} (b' : Fin ℓ → ℕ) (a a₁ : ℕ) (x : Σ i : Fin ℓ, Fin (b' i)) :
    tildePartition b' a a₁ (.inl x) = .inl x.1 := by rfl

@[simp]
theorem tildePartition_inr_inl {ℓ : ℕ} (b' : Fin ℓ → ℕ) (a a₁ : ℕ) (x : Fin a) :
    tildePartition b' a a₁ (.inr (.inl x)) = .inr 0 := by rfl

@[simp]
theorem tildePartition_inr_inr {ℓ : ℕ} (b' : Fin ℓ → ℕ) (a a₁ : ℕ) (x : Fin a₁) :
    tildePartition b' a a₁ (.inr (.inr x)) = .inr 1 := by rfl

/-- When `1 ≤ ℓ`, all `b' i ≥ 1`, and `1 ≤ a`, `tildeGraph b' a a₁` is connected. -/
theorem tildeGraph_connected {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {b' : Fin ℓ → ℕ} (hb : ∀ i, 1 ≤ b' i)
    {a : ℕ} (ha : 1 ≤ a) (a₁ : ℕ) :
    (tildeGraph b' a a₁).Connected := by
  let i₀ : Fin ℓ := ⟨0, hℓ⟩
  let u₀ : (Σ i : Fin ℓ, Fin (b' i)) ⊕ (Fin a ⊕ Fin a₁) := .inl ⟨i₀, ⟨0, hb i₀⟩⟩
  let w₀ : (Σ i : Fin ℓ, Fin (b' i)) ⊕ (Fin a ⊕ Fin a₁) := .inr (.inl ⟨0, ha⟩)
  have huw : (tildeGraph b' a a₁).Adj u₀ w₀ := by simp [u₀, w₀]
  have hreach_w₀ : ∀ v, (tildeGraph b' a a₁).Reachable v w₀ := by
    intro v
    rcases v with x | y
    · exact (tildeGraph_adj.mpr trivial : (tildeGraph b' a a₁).Adj (.inl x) w₀).reachable
    · exact ((tildeGraph_adj.mpr trivial :
        (tildeGraph b' a a₁).Adj (.inr y) u₀).reachable).trans huw.reachable
  exact {
    preconnected := fun u v ↦ (hreach_w₀ u).trans (hreach_w₀ v).symm
    nonempty := ⟨w₀⟩ }

/-- Surjectivity of `tildePartition` when every part `b' i`, `a`, and `a₁` is nonempty. -/
theorem tildePartition_surjective {ℓ : ℕ} {b' : Fin ℓ → ℕ} (hb : ∀ i, 1 ≤ b' i)
    {a a₁ : ℕ} (ha : 1 ≤ a) (ha₁ : 1 ≤ a₁) :
    Function.Surjective (tildePartition b' a a₁) := by
  rintro (i | r)
  · exact ⟨.inl ⟨i, ⟨0, hb i⟩⟩, rfl⟩
  · fin_cases r
    · exact ⟨.inr (.inl ⟨0, ha⟩), rfl⟩
    · exact ⟨.inr (.inr ⟨0, ha₁⟩), rfl⟩

/-- `tildePartition` is an equitable partition of `(tildeGraph b' a a₁).adjMatrix ℝ` with quotient
matrix `tildeQuotientMatrix b' a a₁` whenever `1 ≤ a₁`. -/
theorem isEquitablePartition_tildePartition {ℓ : ℕ} (b' : Fin ℓ → ℕ) (a : ℕ) {a₁ : ℕ}
    (ha₁ : 1 ≤ a₁) :
    Matrix.IsEquitablePartition (tildePartition b' a a₁) (tildeQuotientMatrix b' a a₁)
      ((tildeGraph b' a a₁).adjMatrix ℝ) := by
  rw [Matrix.isEquitablePartition_iff]
  intro u q
  rw [Finset.sum_filter]
  let f : ((Σ i : Fin ℓ, Fin (b' i)) ⊕ (Fin a ⊕ Fin a₁)) → ℝ := fun v ↦
    if tildePartition b' a a₁ v = q then (tildeGraph b' a a₁).adjMatrix ℝ u v else 0
  change ∑ v, f v = tildeQuotientMatrix b' a a₁ (tildePartition b' a a₁ u) q
  have hsplit :
      ∑ v, f v =
        (∑ i : Fin ℓ, ∑ x : Fin (b' i), f (.inl ⟨i, x⟩)) +
          ((∑ x : Fin a, f (.inr (.inl x))) + ∑ x : Fin a₁, f (.inr (.inr x))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sum_type]
  rw [hsplit]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases u with ⟨i, x⟩ | (x | x) <;> rcases q with j | r
  · simp only [f, tildePartition_inl, tildePartition_inr_inl, tildePartition_inr_inr,
      adjMatrix_apply, tildeGraph_adj, tildeQuotientMatrix_apply, Sum.inl.injEq, reduceCtorEq,
      ↓reduceIte, Finset.sum_const_zero, add_zero]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      apply Finset.sum_eq_zero
      intro m _
      by_cases hm : m = i <;> simp [hm]
    · rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [hm]) (by simp)]
      simp [hij]
  · fin_cases r <;> simp [f, adjMatrix_apply, h01, h10]
  · simp only [f, tildePartition_inl, tildePartition_inr_inl, tildePartition_inr_inr,
      adjMatrix_apply, tildeGraph_adj, tildeQuotientMatrix_apply, Sum.inl.injEq, reduceCtorEq,
      ↓reduceIte, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [hm]) (by simp)]
    simp
  · fin_cases r <;> simp [f, adjMatrix_apply, h01, h10]
  · simp only [f, tildePartition_inl, tildePartition_inr_inl, tildePartition_inr_inr,
      adjMatrix_apply, tildeGraph_adj, tildeQuotientMatrix_apply, Sum.inl.injEq, reduceCtorEq,
      ↓reduceIte, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [hm]) (by simp)]
    simp
  · fin_cases r
    · simp [f, adjMatrix_apply, h10]
    · simp only [f, tildePartition_inl, tildePartition_inr_inl, tildePartition_inr_inr,
        adjMatrix_apply, tildeGraph_adj, tildeQuotientMatrix_apply, reduceCtorEq, ↓reduceIte,
        Finset.sum_const_zero, zero_add, Fin.isValue, Fin.reduceFinMk, Sum.inr.injEq, h01,
        and_self]
      have hsplit_x := Finset.add_sum_erase Finset.univ
        (fun y : Fin a₁ ↦ if x ≠ y then (1 : ℝ) else 0) (Finset.mem_univ x)
      have hself : (if x ≠ x then (1 : ℝ) else 0) = 0 := by simp
      have hcongr :
          ∑ y ∈ Finset.univ.erase x, (if x ≠ y then (1 : ℝ) else 0) =
            ∑ _y ∈ Finset.univ.erase x, (1 : ℝ) :=
        Finset.sum_congr rfl fun y hy ↦ by simp [Ne.symm (Finset.ne_of_mem_erase hy)]
      have hrest :
          ∑ y ∈ Finset.univ.erase x, (if x ≠ y then (1 : ℝ) else 0) = (a₁ : ℝ) - 1 := by
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub ha₁,
          Nat.cast_one]
      rw [hself, zero_add, hrest] at hsplit_x
      exact hsplit_x.symm

/-- By Lemma 2.4 (`equitable_quotient_spectralRadius`), when `1 ≤ ℓ`, all `b' i ≥ 1`, `1 ≤ a`,
and `1 ≤ a₁`, the spectral radius of `tildeGraph b' a a₁` equals that of `tildeQuotientMatrix` and
is the greatest real root of `(tildeQuotientMatrix b' a a₁).charpoly`. -/
theorem tildeGraph_adjSpectralRadius_isGreatest_charpoly {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {b' : Fin ℓ → ℕ} (hb : ∀ i, 1 ≤ b' i) {a a₁ : ℕ} (ha : 1 ≤ a) (ha₁ : 1 ≤ a₁) :
    (tildeGraph b' a a₁).adjSpectralRadius = (tildeQuotientMatrix b' a a₁).realSpectralRadius ∧
      IsGreatest {μ : ℝ | (tildeQuotientMatrix b' a a₁).charpoly.IsRoot μ}
        (tildeGraph b' a a₁).adjSpectralRadius := by
  let V := (Σ i : Fin ℓ, Fin (b' i)) ⊕ (Fin a ⊕ Fin a₁)
  let i₀ : Fin ℓ := ⟨0, hℓ⟩
  let u₀ : V := .inl ⟨i₀, ⟨0, hb i₀⟩⟩
  let w₀ : V := .inr (.inl ⟨0, ha⟩)
  have : Nonempty V := ⟨w₀⟩
  have : Nontrivial V := ⟨⟨u₀, w₀, by simp [u₀, w₀]⟩⟩
  have hconn : (tildeGraph b' a a₁).Connected := tildeGraph_connected hℓ hb ha a₁
  have hsymm : ((tildeGraph b' a a₁).adjMatrix ℝ).IsSymm := isSymm_adjMatrix _
  have hirr : ((tildeGraph b' a a₁).adjMatrix ℝ).IsIrreducible := hconn.isIrreducible_adjMatrix
  have hpart := isEquitablePartition_tildePartition b' a ha₁
  have hsurj := tildePartition_surjective hb ha ha₁
  rw [adjSpectralRadius_def]
  exact equitable_quotient_spectralRadius hsymm hirr hpart hsurj

/-- Explicit formula for the characteristic polynomial of `tildeQuotientMatrix b' a a₁`
(`main.tex:294-299`). -/
theorem charpoly_tildeQuotientMatrix {ℓ : ℕ} (b' : Fin ℓ → ℕ) (a a₁ : ℕ) :
    (tildeQuotientMatrix b' a a₁).charpoly =
      (∏ i : Fin ℓ, (Polynomial.X + Polynomial.C (b' i : ℝ))) *
          (Polynomial.X * (Polynomial.X + 1 - Polynomial.C (a₁ : ℝ))) -
        (∑ i : Fin ℓ, Polynomial.C (b' i : ℝ) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (b' j : ℝ))) *
          (Polynomial.X ^ 2 + Polynomial.C ((a : ℝ) + 1) * Polynomial.X +
            Polynomial.C ((a : ℝ) * (1 - (a₁ : ℝ)))) := by
  let d : Fin ℓ → ℝ[X] := fun i ↦ Polynomial.X + Polynomial.C (b' i : ℝ)
  let u₁ : Fin ℓ → ℝ[X] := fun _ ↦ 1
  let v₁ : Fin ℓ → ℝ[X] := fun j ↦ Polynomial.C (b' j : ℝ)
  let u₂ : Fin 2 → ℝ[X] := fun _ ↦ 1
  let v₂ : Fin 2 → ℝ[X] := fun s ↦ if s = 0 then Polynomial.C (a : ℝ) else Polynomial.C (a₁ : ℝ)
  let d₂ : Fin 2 → ℝ[X] :=
    fun r ↦ if r = 0 then Polynomial.X else Polynomial.X + 1 - Polynomial.C (a₁ : ℝ)
  let A : Matrix (Fin ℓ) (Fin ℓ) ℝ[X] := Matrix.diagonal d - Matrix.vecMulVec u₁ v₁
  let D : Matrix (Fin 2) (Fin 2) ℝ[X] := Matrix.diagonal d₂
  have hcm :
      (tildeQuotientMatrix b' a a₁).charmatrix =
        Matrix.fromBlocks A (-Matrix.vecMulVec u₁ v₂) (-Matrix.vecMulVec u₂ v₁) D := by
    refine Matrix.ext fun u v ↦ ?_
    rcases u with i | r <;> rcases v with j | s
    · by_cases hij : i = j
      · subst hij
        simp [A, d, u₁, v₁, Matrix.charmatrix_apply_eq, Matrix.vecMulVec_apply]
      · simp [A, d, u₁, v₁, hij, Matrix.charmatrix_apply_ne, Matrix.vecMulVec_apply]
    · rw [Matrix.charmatrix_apply_ne _ (Sum.inl i) (Sum.inr s) (by simp)]
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.vecMulVec_apply,
        tildeQuotientMatrix_apply, u₁, v₂, one_mul]
      fin_cases s <;> simp
    · rw [Matrix.charmatrix_apply_ne _ (Sum.inr r) (Sum.inl j) (by simp)]
      simp [Matrix.fromBlocks_apply₂₁, Matrix.vecMulVec_apply, u₂, v₁]
    · fin_cases r <;> fin_cases s
      · simp [D, d₂, Matrix.charmatrix_apply_eq]
      · simp [D, d₂, Matrix.charmatrix_apply_ne]
      · simp [D, d₂, Matrix.charmatrix_apply_ne]
      · simp [D, d₂, Matrix.charmatrix_apply_eq, map_sub, map_one]
        ring
  have hAdet :
      A.det =
        (∏ i : Fin ℓ, d i) -
          ∑ i : Fin ℓ, v₁ i * ∏ j ∈ Finset.univ.erase i, d j := by
    rw [Matrix.det_diagonal_sub_vecMulVec]
    simp [u₁, v₁]
  have hDdet : D.det = Polynomial.X * (Polynomial.X + 1 - Polynomial.C (a₁ : ℝ)) := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp [d₂]
  have hAadj :
      v₁ ⬝ᵥ (A.adjugate *ᵥ u₁) =
        ∑ i : Fin ℓ, v₁ i * ∏ j ∈ Finset.univ.erase i, d j := by
    have hsum : A + Matrix.vecMulVec u₁ v₁ = Matrix.diagonal d := sub_add_cancel _ _
    have hdiag := Matrix.det_add_vecMulVec_adjugate A u₁ v₁
    rw [hsum, Matrix.det_diagonal, hAdet] at hdiag
    calc v₁ ⬝ᵥ (A.adjugate *ᵥ u₁)
        = (∏ i : Fin ℓ, d i) - ((∏ i : Fin ℓ, d i) -
            ∑ i : Fin ℓ, v₁ i * ∏ j ∈ Finset.univ.erase i, d j) :=
          eq_sub_of_add_eq' hdiag.symm
      _ = ∑ i : Fin ℓ, v₁ i * ∏ j ∈ Finset.univ.erase i, d j := by ring
  have hDadj :
      v₂ ⬝ᵥ (D.adjugate *ᵥ u₂) =
        Polynomial.C (a : ℝ) * (Polynomial.X + 1 - Polynomial.C (a₁ : ℝ)) +
          Polynomial.C (a₁ : ℝ) * Polynomial.X := by
    rw [Matrix.adjugate_diagonal, dotProduct, Fin.sum_univ_two]
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    simp [Matrix.mulVec_diagonal, v₂, u₂, d₂, he0, he1]
  rw [Matrix.charpoly, hcm, Matrix.det_fromBlocks_neg_vecMulVec, hAdet, hDdet, hAadj, hDadj]
  simp only [d, v₁, map_add, map_mul, map_sub, map_one]
  ring

/-- Auxiliary quadratic denominator `h(r) = r^2 + (a + 1)r + a(1 - a₁)` (`main.tex:307`). -/
noncomputable def hPoly (a a₁ : ℕ) (r : ℝ) : ℝ :=
  r ^ 2 + ((a : ℝ) + 1) * r + (a : ℝ) * (1 - (a₁ : ℝ))

theorem hPoly_def (a a₁ : ℕ) :
    hPoly a a₁ = fun r ↦ r ^ 2 + ((a : ℝ) + 1) * r + (a : ℝ) * (1 - (a₁ : ℝ)) := by rfl

@[simp]
theorem hPoly_apply (a a₁ : ℕ) (r : ℝ) :
    hPoly a a₁ r = r ^ 2 + ((a : ℝ) + 1) * r + (a : ℝ) * (1 - (a₁ : ℝ)) := by rfl

/-- Rational spectral-radius equation `f₀(r)` (`main.tex:306`). -/
noncomputable def f₀ {ℓ : ℕ} (b' : Fin ℓ → ℕ) (a a₁ : ℕ) (r : ℝ) : ℝ :=
  -(r * (r + 1 - (a₁ : ℝ))) / hPoly a a₁ r +
    ∑ i : Fin ℓ, (b' i : ℝ) / ((b' i : ℝ) + r)

theorem f₀_def {ℓ : ℕ} (b' : Fin ℓ → ℕ) (a a₁ : ℕ) :
    f₀ b' a a₁ = fun r ↦
      -(r * (r + 1 - (a₁ : ℝ))) / hPoly a a₁ r +
        ∑ i : Fin ℓ, (b' i : ℝ) / ((b' i : ℝ) + r) := by rfl

@[simp]
theorem f₀_apply {ℓ : ℕ} (b' : Fin ℓ → ℕ) (a a₁ : ℕ) (r : ℝ) :
    f₀ b' a a₁ r =
      -(r * (r + 1 - (a₁ : ℝ))) / hPoly a a₁ r +
        ∑ i : Fin ℓ, (b' i : ℝ) / ((b' i : ℝ) + r) := by rfl

/-- Evaluation of `(tildeQuotientMatrix b' a a₁).charpoly` in terms of `hPoly` and `f₀` away from
the poles (`main.tex:294-299`). -/
theorem charpoly_tildeQuotientMatrix_eval {ℓ : ℕ} (b' : Fin ℓ → ℕ) (a a₁ : ℕ) {r : ℝ}
    (hh : hPoly a a₁ r ≠ 0) (hb : ∀ i : Fin ℓ, (b' i : ℝ) + r ≠ 0) :
    (tildeQuotientMatrix b' a a₁).charpoly.eval r =
      -(∏ i : Fin ℓ, ((b' i : ℝ) + r)) * hPoly a a₁ r * f₀ b' a a₁ r := by
  let P : ℝ := ∏ i : Fin ℓ, ((b' i : ℝ) + r)
  have hP_eval :
      (∏ i : Fin ℓ, (Polynomial.X + Polynomial.C (b' i : ℝ))).eval r = P := by
    rw [← Polynomial.coe_evalRingHom, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Polynomial.coe_evalRingHom, add_comm]
  have hS_eval :
      (∑ i : Fin ℓ, Polynomial.C (b' i : ℝ) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (b' j : ℝ))).eval r =
        P * ∑ i : Fin ℓ, (b' i : ℝ) / ((b' i : ℝ) + r) := by
    rw [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
    have hprod_erase :
        ∏ j ∈ Finset.univ.erase i, (r + (b' j : ℝ)) =
          P / ((b' i : ℝ) + r) := by
      have hmul := Finset.mul_prod_erase Finset.univ
        (fun j : Fin ℓ ↦ (b' j : ℝ) + r) (Finset.mem_univ i)
      have hcongr :
          ∏ j ∈ Finset.univ.erase i, (r + (b' j : ℝ)) =
            ∏ j ∈ Finset.univ.erase i, ((b' j : ℝ) + r) :=
        Finset.prod_congr rfl fun j _ ↦ add_comm _ _
      rw [hcongr]
      exact eq_div_of_mul_eq (hb i) (by rw [mul_comm]; exact hmul)
    rw [hprod_erase]
    ring
  rw [charpoly_tildeQuotientMatrix, ← Polynomial.coe_evalRingHom, map_sub, map_mul, map_mul]
  simp only [Polynomial.coe_evalRingHom, hP_eval, hS_eval, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, f₀_apply, hPoly_apply]
  have hh' : r ^ 2 + ((a : ℝ) + 1) * r + (a : ℝ) * (1 - (a₁ : ℝ)) ≠ 0 := by
    simpa [hPoly_apply] using hh
  have hcancel :
      (r ^ 2 + ((a : ℝ) + 1) * r + (a : ℝ) * (1 - (a₁ : ℝ))) *
        (-(r * (r + 1 - (a₁ : ℝ))) /
            (r ^ 2 + ((a : ℝ) + 1) * r + (a : ℝ) * (1 - (a₁ : ℝ))) +
          ∑ i : Fin ℓ, (b' i : ℝ) / ((b' i : ℝ) + r)) =
        -(r * (r + 1 - (a₁ : ℝ))) +
          (r ^ 2 + ((a : ℝ) + 1) * r + (a : ℝ) * (1 - (a₁ : ℝ))) *
            ∑ i : Fin ℓ, (b' i : ℝ) / ((b' i : ℝ) + r) := by
    rw [mul_add, mul_div_cancel₀ _ hh']
  dsimp only [P]
  rw [mul_assoc (-∏ i : Fin ℓ, ((b' i : ℝ) + r)), hcancel]
  ring

end QuotientAndCharpoly

section SpectralLowerBound

/-- Positivity of `hPoly a a₁ r` for `1 ≤ a₁` and `a₁ ≤ r`. -/
theorem hPoly_pos_of_le {a a₁ : ℕ} (ha₁ : 1 ≤ a₁) {r : ℝ} (hr : (a₁ : ℝ) ≤ r) :
    0 < hPoly a a₁ r := by
  rw [hPoly_apply]
  have h1 : (0 : ℝ) < r := lt_of_lt_of_le (Nat.cast_pos.mpr ha₁) hr
  have h2 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma cast_four_sq_add_six_sub_one_le {s a : ℕ} (hs : 1 ≤ s)
    (ha : 4 * s ^ 2 + 6 * s - 1 ≤ a) :
    4 * (s : ℝ) ^ 2 + 6 * (s : ℝ) - 1 ≤ (a : ℝ) := by
  have hcast : 4 * s ^ 2 + 6 * s ≥ 1 := by nlinarith
  have hle := Nat.cast_le (α := ℝ) |>.mpr ha
  rwa [Nat.cast_sub hcast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_one] at hle

/-- Positivity `f₀(a₁) > 0` (`main.tex:308-309`), proved via direct completion of the square so
it holds uniformly for all `s ≥ 1`. -/
theorem f₀_self_pos {s ℓ : ℕ} (hs : 1 ≤ s) (hℓ : 1 ≤ ℓ) {b' : Fin ℓ → ℕ}
    (hb₁ : ∀ i, 1 ≤ b' i) {a a₁ : ℕ} (ha₁_lo : 3 ≤ a₁) (ha₁_hi : a₁ ≤ 2 * s + 1)
    (ha : 4 * s ^ 2 + 6 * s - 1 ≤ a) :
    0 < f₀ b' a a₁ (a₁ : ℝ) := by
  rw [f₀_apply, hPoly_apply]
  have hden1 : 0 < (a₁ : ℝ) ^ 2 + ((a : ℝ) + 1) * (a₁ : ℝ) + (a : ℝ) * (1 - (a₁ : ℝ)) := by
    have h3 : (3 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha₁_lo
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hid1 :
      -((a₁ : ℝ) * ((a₁ : ℝ) + 1 - (a₁ : ℝ))) /
          ((a₁ : ℝ) ^ 2 + ((a : ℝ) + 1) * (a₁ : ℝ) + (a : ℝ) * (1 - (a₁ : ℝ))) =
        -((a₁ : ℝ) / ((a₁ : ℝ) ^ 2 + (a₁ : ℝ) + (a : ℝ))) := by
    rw [neg_div]
    congr 1
    ring_nf
  rw [hid1]
  have hi₀ : Fin ℓ := ⟨0, hℓ⟩
  have hterm_ge : 1 / (2 * (s : ℝ) + 2) ≤ (b' hi₀ : ℝ) / ((b' hi₀ : ℝ) + (a₁ : ℝ)) := by
    have hbi : (1 : ℝ) ≤ (b' hi₀ : ℝ) := by exact_mod_cast hb₁ hi₀
    have ha₁_r : (a₁ : ℝ) ≤ 2 * (s : ℝ) + 1 := by exact_mod_cast ha₁_hi
    have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hdenA : 0 < 2 * (s : ℝ) + 2 := by linarith
    have hdenB : 0 < (b' hi₀ : ℝ) + (a₁ : ℝ) := by positivity
    rw [div_le_div_iff₀ hdenA hdenB]
    nlinarith
  have hsum_ge :
      1 / (2 * (s : ℝ) + 2) ≤ ∑ i : Fin ℓ, (b' i : ℝ) / ((b' i : ℝ) + (a₁ : ℝ)) := by
    refine le_trans hterm_ge ?_
    exact Finset.single_le_sum (f := fun i : Fin ℓ ↦ (b' i : ℝ) / ((b' i : ℝ) + (a₁ : ℝ)))
      (fun i _ ↦ by positivity) (Finset.mem_univ hi₀)
  have hlt_main :
      (a₁ : ℝ) / ((a₁ : ℝ) ^ 2 + (a₁ : ℝ) + (a : ℝ)) < 1 / (2 * (s : ℝ) + 2) := by
    have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have ha_ge := cast_four_sq_add_six_sub_one_le hs ha
    have hdenA : 0 < (a₁ : ℝ) ^ 2 + (a₁ : ℝ) + (a : ℝ) := by nlinarith
    have hdenB : 0 < 2 * (s : ℝ) + 2 := by linarith
    rw [div_lt_div_iff₀ hdenA hdenB]
    have hsq : 0 ≤ (2 * (a₁ : ℝ) - (2 * (s : ℝ) + 1)) ^ 2 := sq_nonneg _
    nlinarith
  linarith

private lemma exists_root_gt_of_charpoly_eval_neg {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (M : Matrix ι ι ℝ) {x₀ : ℝ} (hx₀ : M.charpoly.eval x₀ < 0) :
    ∃ r : ℝ, x₀ < r ∧ M.charpoly.IsRoot r := by
  have hmon : M.charpoly.Monic := Matrix.charpoly_monic M
  have hdeg : 0 < M.charpoly.degree := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, Matrix.charpoly_natDegree_eq_dim]
    exact WithBot.coe_lt_coe.mpr Fintype.card_pos
  have htend : Filter.Tendsto (fun x : ℝ ↦ M.charpoly.eval x) Filter.atTop Filter.atTop :=
    M.charpoly.tendsto_atTop_of_leadingCoeff_nonneg hdeg (by simp [hmon.leadingCoeff])
  obtain ⟨R, hRpos, hRx₀⟩ :=
    ((Filter.tendsto_atTop.mp htend 1).and (Filter.eventually_gt_atTop x₀)).exists
  obtain ⟨r, hr_mem, hr_root⟩ := intermediate_value_Icc hRx₀.le M.charpoly.continuous.continuousOn
    ⟨hx₀.le, (show (0 : ℝ) ≤ 1 by norm_num).trans hRpos⟩
  have hr_ne : r ≠ x₀ := by
    rintro rfl
    linarith
  exact ⟨r, lt_of_le_of_ne hr_mem.1 hr_ne.symm, hr_root⟩

/-- Strictly greater lower bound `a₁ < λ(G̃)` (`main.tex:308-314`). -/
theorem a₁_lt_tildeGraph_adjSpectralRadius {s ℓ : ℕ} (hs : 1 ≤ s) (hℓ : 1 ≤ ℓ)
    {b' : Fin ℓ → ℕ} (hb₁ : ∀ i, 1 ≤ b' i) {a a₁ : ℕ} (ha₁_lo : 3 ≤ a₁)
    (ha₁_hi : a₁ ≤ 2 * s + 1) (ha : 4 * s ^ 2 + 6 * s - 1 ≤ a) :
    (a₁ : ℝ) < (tildeGraph b' a a₁).adjSpectralRadius := by
  have ha_ge : 1 ≤ 4 * s ^ 2 + 6 * s := by
    have : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s hs
    omega
  have ha_pos : 1 ≤ a := by omega
  have ha₁_pos : 1 ≤ a₁ := by omega
  have hh_pos : 0 < hPoly a a₁ (a₁ : ℝ) := hPoly_pos_of_le ha₁_pos le_rfl
  have hf_pos : 0 < f₀ b' a a₁ (a₁ : ℝ) := f₀_self_pos hs hℓ hb₁ ha₁_lo ha₁_hi ha
  have hP_pos : 0 < ∏ i : Fin ℓ, ((b' i : ℝ) + (a₁ : ℝ)) :=
    Finset.prod_pos fun i _ ↦ by positivity
  have hbi_ne : ∀ i : Fin ℓ, (b' i : ℝ) + (a₁ : ℝ) ≠ 0 := fun i ↦ by positivity
  have heval_neg : (tildeQuotientMatrix b' a a₁).charpoly.eval (a₁ : ℝ) < 0 := by
    rw [charpoly_tildeQuotientMatrix_eval b' a a₁ hh_pos.ne' hbi_ne]
    have hmul_pos : 0 < (∏ i : Fin ℓ, ((b' i : ℝ) + (a₁ : ℝ))) * hPoly a a₁ (a₁ : ℝ) *
        f₀ b' a a₁ (a₁ : ℝ) := mul_pos (mul_pos hP_pos hh_pos) hf_pos
    linarith
  obtain ⟨r, hr_gt, hr_root⟩ :=
    exists_root_gt_of_charpoly_eval_neg (tildeQuotientMatrix b' a a₁) heval_neg
  have hgreat := (tildeGraph_adjSpectralRadius_isGreatest_charpoly hℓ hb₁ ha_pos ha₁_pos).2
  exact lt_of_lt_of_le hr_gt (hgreat.2 hr_root)

end SpectralLowerBound

section ShiftingAndInduction

/-- Shifting polynomial `g₁(b₀, r) = r² + (2b₀ + 1)r + b₀² + b₀` (`main.tex:326`). -/
noncomputable def g₁ (b₀ : ℕ) (r : ℝ) : ℝ :=
  r ^ 2 + (2 * (b₀ : ℝ) + 1) * r + (b₀ : ℝ) ^ 2 + (b₀ : ℝ)

theorem g₁_def (b₀ : ℕ) :
    g₁ b₀ = fun r ↦ r ^ 2 + (2 * (b₀ : ℝ) + 1) * r + (b₀ : ℝ) ^ 2 + (b₀ : ℝ) := by rfl

@[simp]
theorem g₁_apply (b₀ : ℕ) (r : ℝ) :
    g₁ b₀ r = r ^ 2 + (2 * (b₀ : ℝ) + 1) * r + (b₀ : ℝ) ^ 2 + (b₀ : ℝ) := by rfl

/-- Shifting polynomial `g₂(a₁, r) = r² + (2a₁ - 2)r - a₁² + 4a₁ - 3` (`main.tex:327`). -/
noncomputable def g₂ (a₁ : ℕ) (r : ℝ) : ℝ :=
  r ^ 2 + (2 * (a₁ : ℝ) - 2) * r - (a₁ : ℝ) ^ 2 + 4 * (a₁ : ℝ) - 3

theorem g₂_def (a₁ : ℕ) :
    g₂ a₁ = fun r ↦ r ^ 2 + (2 * (a₁ : ℝ) - 2) * r - (a₁ : ℝ) ^ 2 + 4 * (a₁ : ℝ) - 3 := by rfl

@[simp]
theorem g₂_apply (a₁ : ℕ) (r : ℝ) :
    g₂ a₁ r = r ^ 2 + (2 * (a₁ : ℝ) - 2) * r - (a₁ : ℝ) ^ 2 + 4 * (a₁ : ℝ) - 3 := by rfl

/-- Shifting denominator `g₃(a, a₁, r) = hPoly a a₁ r` (`main.tex:327-328`). -/
noncomputable def g₃ (a a₁ : ℕ) (r : ℝ) : ℝ := hPoly a a₁ r

theorem g₃_def (a a₁ : ℕ) : g₃ a a₁ = hPoly a a₁ := by rfl

theorem g₃_apply (a a₁ : ℕ) (r : ℝ) : g₃ a a₁ r = hPoly a a₁ r := by rfl

/-- Shifted denominator `g₄(a, a₁, r) = hPoly (a + 1) (a₁ - 2) r` (`main.tex:327-328`). -/
noncomputable def g₄ (a a₁ : ℕ) (r : ℝ) : ℝ := hPoly (a + 1) (a₁ - 2) r

theorem g₄_def (a a₁ : ℕ) : g₄ a a₁ = hPoly (a + 1) (a₁ - 2) := by rfl

theorem g₄_apply (a a₁ : ℕ) (r : ℝ) : g₄ a a₁ r = hPoly (a + 1) (a₁ - 2) r := by rfl

/-- Exact algebraic difference identity for one shifting step (`main.tex:326-328`). -/
theorem f₀_update_sub_f₀ {ℓ : ℕ} (b' : Fin ℓ → ℕ) (i₀ : Fin ℓ) {a a₁ : ℕ} (ha₁ : 2 ≤ a₁)
    {r : ℝ} (hg₁ : g₁ (b' i₀) r ≠ 0) (hg₃ : g₃ a a₁ r ≠ 0) (hg₄ : g₄ a a₁ r ≠ 0) :
    f₀ (Function.update b' i₀ (b' i₀ + 1)) (a + 1) (a₁ - 2) r - f₀ b' a a₁ r =
      r / g₁ (b' i₀) r - r * g₂ a₁ r / (g₃ a a₁ r * g₄ a a₁ r) := by
  let b'' := Function.update b' i₀ (b' i₀ + 1)
  have hsum_diff :
      (∑ i : Fin ℓ, (b'' i : ℝ) / ((b'' i : ℝ) + r)) -
        (∑ i : Fin ℓ, (b' i : ℝ) / ((b' i : ℝ) + r)) =
        ((b' i₀ : ℝ) + 1) / ((b' i₀ : ℝ) + 1 + r) - (b' i₀ : ℝ) / ((b' i₀ : ℝ) + r) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest :
        ∑ i ∈ Finset.univ.erase i₀, (b'' i : ℝ) / ((b'' i : ℝ) + r) =
          ∑ i ∈ Finset.univ.erase i₀, (b' i : ℝ) / ((b' i : ℝ) + r) :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp [b'', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hi₀ : (b'' i₀ : ℝ) = (b' i₀ : ℝ) + 1 := by simp [b'', Nat.cast_add, Nat.cast_one]
    rw [hrest, hi₀]; ring
  have hg₁_fac : g₁ (b' i₀) r = ((b' i₀ : ℝ) + 1 + r) * ((b' i₀ : ℝ) + r) := by
    simp only [g₁_apply]; ring
  have hne_a : (b' i₀ : ℝ) + 1 + r ≠ 0 := fun h ↦ hg₁ (by rw [hg₁_fac, h, zero_mul])
  have hne_b : (b' i₀ : ℝ) + r ≠ 0 := fun h ↦ hg₁ (by rw [hg₁_fac, h, mul_zero])
  have hsum_frac :
      ((b' i₀ : ℝ) + 1) / ((b' i₀ : ℝ) + 1 + r) - (b' i₀ : ℝ) / ((b' i₀ : ℝ) + r) =
        r / g₁ (b' i₀) r := by
    rw [hg₁_fac]; field_simp [hne_a, hne_b]; ring
  have ha₁_cast : ((a₁ - 2 : ℕ) : ℝ) = (a₁ : ℝ) - 2 := by
    rw [Nat.cast_sub ha₁, Nat.cast_ofNat]
  let D₃ : ℝ := hPoly a a₁ r
  let D₄ : ℝ := hPoly (a + 1) (a₁ - 2) r
  have hg₃' : D₃ ≠ 0 := by simpa [D₃, g₃_apply] using hg₃
  have hg₄' : D₄ ≠ 0 := by simpa [D₄, g₄_apply] using hg₄
  simp only [f₀_apply]
  have hre :
      (-(r * (r + 1 - ((a₁ - 2 : ℕ) : ℝ))) / D₄ +
          ∑ i : Fin ℓ, (b'' i : ℝ) / ((b'' i : ℝ) + r)) -
        (-(r * (r + 1 - (a₁ : ℝ))) / D₃ + ∑ i : Fin ℓ, (b' i : ℝ) / ((b' i : ℝ) + r)) =
        ((∑ i : Fin ℓ, (b'' i : ℝ) / ((b'' i : ℝ) + r)) -
          ∑ i : Fin ℓ, (b' i : ℝ) / ((b' i : ℝ) + r)) -
          (r * (r + 1 - ((a₁ - 2 : ℕ) : ℝ)) / D₄ - r * (r + 1 - (a₁ : ℝ)) / D₃) := by ring
  change (-(r * (r + 1 - ((a₁ - 2 : ℕ) : ℝ))) / D₄ +
      ∑ i : Fin ℓ, (b'' i : ℝ) / ((b'' i : ℝ) + r)) -
    (-(r * (r + 1 - (a₁ : ℝ))) / D₃ + ∑ i : Fin ℓ, (b' i : ℝ) / ((b' i : ℝ) + r)) = _
  rw [hre, hsum_diff, hsum_frac]; congr 1
  rw [g₃_apply, g₄_apply]
  change r * (r + 1 - ((a₁ - 2 : ℕ) : ℝ)) / D₄ - r * (r + 1 - (a₁ : ℝ)) / D₃ =
    r * g₂ a₁ r / (D₃ * D₄)
  rw [div_sub_div _ _ hg₄' hg₃', mul_comm D₄ D₃]; congr 1
  simp only [D₃, D₄, hPoly_apply, g₂_apply, ha₁_cast, Nat.cast_add, Nat.cast_one]; ring

/-- Inequality `g₂ a₁ r < g₃ a a₁ r` for `r > a₁` (`main.tex:332-340`). -/
theorem g₂_lt_g₃ {s a a₁ : ℕ} (hs : 1 ≤ s) (ha₁_lo : 3 ≤ a₁) (ha₁_hi : a₁ ≤ 2 * s + 1)
    (ha : 4 * s ^ 2 + 6 * s - 1 ≤ a) {r : ℝ} (hr : (a₁ : ℝ) < r) :
    g₂ a₁ r < g₃ a a₁ r := by
  rw [g₂_apply, g₃_apply, hPoly_apply]
  have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ha₁_rlo : (3 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha₁_lo
  have ha₁_rhi : (a₁ : ℝ) ≤ 2 * (s : ℝ) + 1 := by exact_mod_cast ha₁_hi
  have ha_ge := cast_four_sq_add_six_sub_one_le hs ha
  have h1 : 0 < ((a : ℝ) + 3 - 2 * (a₁ : ℝ)) * (r - (a₁ : ℝ)) :=
    mul_pos (by nlinarith) (sub_pos.mpr hr)
  nlinarith

/-- Inequality `g₁ b₀ r < g₄ a a₁ r` for `r > a₁` (`main.tex:347-353`). -/
theorem g₁_lt_g₄ {s b₀ a a₁ : ℕ} (hs : 1 ≤ s) (hb₀ : b₀ ≤ s) (ha₁_lo : 3 ≤ a₁)
    (ha₁_hi : a₁ ≤ 2 * s + 1) (ha : 4 * s ^ 2 + 6 * s - 1 ≤ a) {r : ℝ} (hr : (a₁ : ℝ) < r) :
    g₁ b₀ r < g₄ a a₁ r := by
  rw [g₁_apply, g₄_apply, hPoly_apply]
  have ha₁_sub : ((a₁ - 2 : ℕ) : ℝ) = (a₁ : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ a₁), Nat.cast_ofNat]
  rw [ha₁_sub, Nat.cast_add, Nat.cast_one]
  have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hb₀_r : (b₀ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hb₀
  have ha₁_rlo : (3 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha₁_lo
  have ha₁_rhi : (a₁ : ℝ) ≤ 2 * (s : ℝ) + 1 := by exact_mod_cast ha₁_hi
  have ha_ge := cast_four_sq_add_six_sub_one_le hs ha
  have h1 : 0 < ((a : ℝ) - 2 * (b₀ : ℝ) + 1) * (r - (a₁ : ℝ)) :=
    mul_pos (by nlinarith) (sub_pos.mpr hr)
  nlinarith

/-- Monotonicity of `f₀` under one shifting step for all `r > a₁` (`main.tex:354`). -/
theorem f₀_lt_f₀_update {s ℓ : ℕ} (hs : 1 ≤ s) {b' : Fin ℓ → ℕ} (i₀ : Fin ℓ) (hb₀ : b' i₀ ≤ s)
    {a a₁ : ℕ} (ha₁_lo : 3 ≤ a₁) (ha₁_hi : a₁ ≤ 2 * s + 1) (ha : 4 * s ^ 2 + 6 * s - 1 ≤ a)
    {r : ℝ} (hr : (a₁ : ℝ) < r) :
    f₀ b' a a₁ r < f₀ (Function.update b' i₀ (b' i₀ + 1)) (a + 1) (a₁ - 2) r := by
  have hr_pos : 0 < r := lt_of_lt_of_le (Nat.cast_pos.mpr (by omega : 0 < a₁)) hr.le
  have hg₁_pos : 0 < g₁ (b' i₀) r := by rw [g₁_apply]; positivity
  have hg₃_pos : 0 < g₃ a a₁ r := by
    rw [g₃_apply]; exact hPoly_pos_of_le (by omega : 1 ≤ a₁) hr.le
  have hg₄_pos : 0 < g₄ a a₁ r := by
    rw [g₄_apply]
    have hr' : ((a₁ - 2 : ℕ) : ℝ) ≤ r := by
      have : ((a₁ - 2 : ℕ) : ℝ) = (a₁ : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ a₁), Nat.cast_ofNat]
      linarith
    exact hPoly_pos_of_le (by omega : 1 ≤ a₁ - 2) hr'
  have h23 : g₂ a₁ r < g₃ a a₁ r := g₂_lt_g₃ hs ha₁_lo ha₁_hi ha hr
  have h14 : g₁ (b' i₀) r < g₄ a a₁ r := g₁_lt_g₄ hs hb₀ ha₁_lo ha₁_hi ha hr
  have hnum : 0 < g₃ a a₁ r * g₄ a a₁ r - g₁ (b' i₀) r * g₂ a₁ r := by
    have hsplit :
        g₃ a a₁ r * g₄ a a₁ r - g₁ (b' i₀) r * g₂ a₁ r =
          (g₃ a a₁ r - g₂ a₁ r) * g₁ (b' i₀) r + g₃ a a₁ r * (g₄ a a₁ r - g₁ (b' i₀) r) := by
      ring
    rw [hsplit]
    exact add_pos (mul_pos (sub_pos.mpr h23) hg₁_pos) (mul_pos hg₃_pos (sub_pos.mpr h14))
  have hdiff := f₀_update_sub_f₀ b' i₀ (by omega : 2 ≤ a₁) hg₁_pos.ne' hg₃_pos.ne' hg₄_pos.ne'
  have hfrac : 0 < r / g₁ (b' i₀) r - r * g₂ a₁ r / (g₃ a a₁ r * g₄ a a₁ r) := by
    have hdiv :
        r / g₁ (b' i₀) r - r * g₂ a₁ r / (g₃ a a₁ r * g₄ a a₁ r) =
          r * (g₃ a a₁ r * g₄ a a₁ r - g₁ (b' i₀) r * g₂ a₁ r) /
            (g₁ (b' i₀) r * (g₃ a a₁ r * g₄ a a₁ r)) := by
      field_simp [hg₁_pos.ne', hg₃_pos.ne', hg₄_pos.ne']
    rw [hdiv]
    exact div_pos (mul_pos hr_pos hnum) (mul_pos hg₁_pos (mul_pos hg₃_pos hg₄_pos))
  linarith

private def completeMultipartiteSnocPadIso {ℓ k : ℕ} (hℓk : ℓ ≤ k - 1) (hk : 2 ≤ k)
    (b'' : Fin ℓ → ℕ) (m : ℕ) :
    completeMultipartiteGraphFin (Fin.snoc b'' m) ≃g
      completeMultipartiteGraphFin (fun j : Fin k ↦
        if hj : j.val < ℓ then b'' ⟨j.val, hj⟩ else if j.val = k - 1 then m else 0) :=
  let q : Fin (ℓ + 1) → ℕ := Fin.snoc b'' m
  let p : Fin k → ℕ := fun j ↦
    if hj : j.val < ℓ then b'' ⟨j.val, hj⟩ else if j.val = k - 1 then m else 0
  let f : Fin (ℓ + 1) → Fin k := fun i ↦
    if hi : i.val < ℓ then ⟨i.val, by omega⟩ else ⟨k - 1, by omega⟩
  have hp_lt : ∀ {j : Fin k} (hj : j.val < ℓ), p j = b'' ⟨j.val, hj⟩ := fun hj ↦ by
    dsimp [p]; split_ifs; rfl
  have hp_last : ∀ {j : Fin k}, ¬ j.val < ℓ → j.val = k - 1 → p j = m := fun hj hlast ↦ by
    dsimp [p]; split_ifs; rfl
  have hp_zero : ∀ {j : Fin k}, ¬ j.val < ℓ → j.val ≠ k - 1 → p j = 0 := fun hj hlast ↦ by
    dsimp [p]; split_ifs; rfl
  have hf_lt : ∀ {i : Fin (ℓ + 1)} (hi : i.val < ℓ), f i = ⟨i.val, by omega⟩ := fun hi ↦ by
    dsimp [f]; split_ifs; rfl
  have hf_last : f (Fin.last ℓ) = ⟨k - 1, by omega⟩ := by
    dsimp [f]; split_ifs with h
    · exfalso; have hval : (Fin.last ℓ : Fin (ℓ + 1)).val = ℓ := Fin.val_last ℓ; omega
    · rfl
  have hpf : ∀ i : Fin (ℓ + 1), p (f i) = q i := fun i ↦ by
    by_cases hi : i.val < ℓ
    · have hi_eq : (⟨i.val, hi⟩ : Fin ℓ).castSucc = i := Fin.ext rfl
      have hpi : p (f i) = b'' ⟨i.val, hi⟩ := by
        rw [hf_lt hi]; exact hp_lt (by dsimp; omega)
      have hqi : q (⟨i.val, hi⟩ : Fin ℓ).castSucc = b'' ⟨i.val, hi⟩ := by
        dsimp only [q]; rw [Fin.snoc_castSucc]
      exact hpi.trans (hqi.symm.trans (congrArg q hi_eq))
    · have hi_eq : i = Fin.last ℓ := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hi_eq
      have hqlast : q (Fin.last ℓ) = m := by dsimp only [q]; rw [Fin.snoc_last]
      rw [hf_last]
      exact (hp_last (by dsimp; omega) rfl).trans hqlast.symm
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ h
    by_cases h1 : i₁.val < ℓ <;> by_cases h2 : i₂.val < ℓ
    · have hv := congrArg Fin.val h
      rw [hf_lt h1, hf_lt h2] at hv
      exact Fin.ext hv
    · have h2' : i₂ = Fin.last ℓ := Fin.ext (by simp only [Fin.val_last]; omega)
      have hv := congrArg Fin.val h
      rw [hf_lt h1, h2', hf_last] at hv
      dsimp at hv; omega
    · have h1' : i₁ = Fin.last ℓ := Fin.ext (by simp only [Fin.val_last]; omega)
      have hv := congrArg Fin.val h
      rw [h1', hf_last, hf_lt h2] at hv
      dsimp at hv; omega
    · exact Fin.ext (by omega)
  let toF : (Σ i : Fin (ℓ + 1), Fin (q i)) → Σ j : Fin k, Fin (p j) :=
    fun u ↦ ⟨f u.1, Fin.cast (hpf u.1).symm u.2⟩
  let invF : (Σ j : Fin k, Fin (p j)) → Σ i : Fin (ℓ + 1), Fin (q i) := fun v ↦
    if hv : v.1.val < ℓ then
      ⟨(⟨v.1.val, hv⟩ : Fin ℓ).castSucc,
        Fin.cast (by dsimp only [q]; rw [hp_lt hv, Fin.snoc_castSucc]) v.2⟩
    else if hvlast : v.1.val = k - 1 then
      ⟨Fin.last ℓ, Fin.cast (by dsimp only [q]; rw [hp_last hv hvlast, Fin.snoc_last]) v.2⟩
    else
      False.elim (by
        have hlt : v.2.val < p v.1 := v.2.isLt; have h0 := hp_zero hv hvlast; omega)
  { toFun := toF
    invFun := invF
    left_inv := fun u ↦ by
      rcases u with ⟨i, x⟩
      dsimp only [toF, invF]
      by_cases hi : i.val < ℓ
      · have hfi : f i = ⟨i.val, by omega⟩ := hf_lt hi
        have hfv : (f i).val < ℓ := by rw [hfi]; exact hi
        simp only [hfv, ↓reduceDIte]
        have hfst : (⟨(f i).val, hfv⟩ : Fin ℓ).castSucc = i :=
          Fin.ext (by change (f i).val = i.val; rw [hfi])
        exact Sigma.ext hfst ((Fin.heq_ext_iff (congrArg q hfst)).mpr rfl)
      · have hi_eq : i = Fin.last ℓ := Fin.ext (by simp only [Fin.val_last]; omega)
        have hfi : f i = ⟨k - 1, by omega⟩ := by rw [hi_eq, hf_last]
        have hnv : ¬ (f i).val < ℓ := by rw [hfi]; dsimp; omega
        have hlast : (f i).val = k - 1 := by rw [hfi]
        simp only [hnv, ↓reduceDIte]
        simp only [hlast, ↓reduceDIte]
        exact Sigma.ext hi_eq.symm ((Fin.heq_ext_iff (congrArg q hi_eq.symm)).mpr rfl)
    right_inv := fun v ↦ by
      rcases v with ⟨j, y⟩
      by_cases hj : j.val < ℓ
      · have hinv : invF ⟨j, y⟩ =
            ⟨(⟨j.val, hj⟩ : Fin ℓ).castSucc,
              Fin.cast
                (by change p j = _; dsimp only [q]; rw [hp_lt hj, Fin.snoc_castSucc]) y⟩ := by
          dsimp only [invF]; simp only [hj, ↓reduceDIte]
        rw [hinv]; dsimp only [toF]
        have hfst : f ((⟨j.val, hj⟩ : Fin ℓ).castSucc) = j := by
          rw [hf_lt hj]; exact Fin.ext rfl
        exact Sigma.ext hfst ((Fin.heq_ext_iff (congrArg p hfst)).mpr rfl)
      · by_cases hjlast : j.val = k - 1
        · have hinv : invF ⟨j, y⟩ =
              ⟨Fin.last ℓ,
                Fin.cast
                  (by change p j = _; dsimp only [q]; rw [hp_last hj hjlast, Fin.snoc_last])
                  y⟩ := by
            dsimp only [invF]; simp only [hj, ↓reduceDIte]; simp only [hjlast, ↓reduceDIte]
          rw [hinv]; dsimp only [toF]
          have hfst : f (Fin.last ℓ) = j := by rw [hf_last]; exact Fin.ext hjlast.symm
          exact Sigma.ext hfst ((Fin.heq_ext_iff (congrArg p hfst)).mpr rfl)
        · exfalso
          have hlt : y.val < p j := y.isLt
          have h0 := hp_zero hj hjlast
          omega
    map_rel_iff' := by
      intro u v
      change f u.1 ≠ f v.1 ↔ u.1 ≠ v.1
      exact hf_inj.ne_iff }

private lemma f₀_eq_zero_of_isRoot {ℓ : ℕ} {b' : Fin ℓ → ℕ} {a a₁ : ℕ} {r : ℝ}
    (ha₁ : 1 ≤ a₁) (hr : (a₁ : ℝ) ≤ r)
    (hroot : (tildeQuotientMatrix b' a a₁).charpoly.IsRoot r) :
    f₀ b' a a₁ r = 0 := by
  have hr_pos : 0 < r := lt_of_lt_of_le (Nat.cast_pos.mpr ha₁) hr
  have hh_pos : 0 < hPoly a a₁ r := hPoly_pos_of_le ha₁ hr
  have hP_pos : 0 < ∏ i : Fin ℓ, ((b' i : ℝ) + r) :=
    Finset.prod_pos fun i _ ↦ by positivity
  have heval : (tildeQuotientMatrix b' a a₁).charpoly.eval r = 0 := hroot
  rw [charpoly_tildeQuotientMatrix_eval b' a a₁ hh_pos.ne' (fun i ↦ by positivity)] at heval
  exact (mul_eq_zero.mp heval).resolve_left (mul_ne_zero (neg_ne_zero.mpr hP_pos.ne') hh_pos.ne')

private lemma sum_update_add_one {ℓ : ℕ} (b' : Fin ℓ → ℕ) (i₀ : Fin ℓ) :
    ∑ i : Fin ℓ, Function.update b' i₀ (b' i₀ + 1) i = ∑ i : Fin ℓ, b' i + 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hrest :
      ∑ i ∈ Finset.univ.erase i₀, Function.update b' i₀ (b' i₀ + 1) i =
        ∑ i ∈ Finset.univ.erase i₀, b' i :=
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  rw [hrest, Function.update_self]
  omega

private lemma tildeGraph_base_lt_extremalGraph {k n s ℓ a : ℕ} (hk : 2 ≤ k) (hℓ₁ : 1 ≤ ℓ)
    (hℓ₂ : ℓ ≤ k - 1) (b' : Fin ℓ → ℕ) (hb : ∀ i, 1 ≤ b' i) (hs : ∑ i : Fin ℓ, b' i + 1 ≤ s)
    (ha : 4 * s ^ 2 + 6 * s - 1 ≤ a) (hn : ∑ i : Fin ℓ, b' i + a + 3 = n) :
    (tildeGraph b' a 3).adjSpectralRadius < (extremalGraph k n s).adjSpectralRadius := by
  let i₀ : Fin ℓ := ⟨0, hℓ₁⟩
  let b'' : Fin ℓ → ℕ := Function.update b' i₀ (b' i₀ + 1)
  have hb_le : ∀ i, b' i ≤ s := fun i ↦
    le_trans (Finset.single_le_sum (f := b') (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      (by omega)
  have hs_pos : 1 ≤ s := by have := hb i₀; have := hb_le i₀; omega
  have ha_pos : 1 ≤ a := by have := Nat.one_le_pow 2 s hs_pos; omega
  let lam₀ : ℝ := (tildeGraph b' a 3).adjSpectralRadius
  have hlam₀_gt : (3 : ℝ) < lam₀ := by
    simpa only [Nat.cast_ofNat] using
      a₁_lt_tildeGraph_adjSpectralRadius (a₁ := 3) hs_pos hℓ₁ hb (by omega) (by omega) ha
  have hlam₀_pos : 0 < lam₀ := by linarith
  have hb''_pos : ∀ i, 1 ≤ b'' i := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp [b'']
    · simp [b'', hi, hb i]
  have hf₀_zero : f₀ b' a 3 lam₀ = 0 :=
    f₀_eq_zero_of_isRoot (by omega) hlam₀_gt.le
      (tildeGraph_adjSpectralRadius_isGreatest_charpoly hℓ₁ hb ha_pos (by omega)).2.1
  have hf₀_pos : 0 < f₀ b'' (a + 1) 1 lam₀ := by
    have hlt := f₀_lt_f₀_update (a₁ := 3) hs_pos i₀ (hb_le i₀) (by omega) (by omega) ha hlam₀_gt
    rwa [hf₀_zero] at hlt
  let q : Fin (ℓ + 1) → ℕ := Fin.snoc b'' (a + 2)
  have hq_pos : ∀ j : Fin (ℓ + 1), 1 ≤ q j := fun j ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [q, Fin.snoc_last]; omega
    · simp only [q, Fin.snoc_castSucc]; exact hb''_pos i
  have hf₀_eq : ∀ {r : ℝ}, 0 < r →
      f₀ b'' (a + 1) 1 r = (∑ j : Fin (ℓ + 1), (q j : ℝ) / (r + (q j : ℝ))) - 1 := by
    intro r hr
    rw [f₀_apply, hPoly_apply, Fin.sum_univ_castSucc]
    have hlast : (q (Fin.last ℓ) : ℝ) = (a : ℝ) + 2 := by simp [q, Nat.cast_add, Nat.cast_ofNat]
    have hcast : ∀ i : Fin ℓ, (q i.castSucc : ℝ) = (b'' i : ℝ) := fun i ↦ by simp [q]
    simp only [hlast, hcast, Nat.cast_one, Nat.cast_add]
    have hadd :
        ∑ i : Fin ℓ, (b'' i : ℝ) / ((b'' i : ℝ) + r) =
          ∑ i : Fin ℓ, (b'' i : ℝ) / (r + (b'' i : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [add_comm]
    rw [hadd]
    have hden1 : r ^ 2 + ((a : ℝ) + 1 + 1) * r + ((a : ℝ) + 1) * (1 - 1) ≠ 0 := by nlinarith
    have hden2 : r + ((a : ℝ) + 2) ≠ 0 := by linarith
    field_simp [hr.ne', hden1, hden2]; ring
  let F : ℝ → ℝ := fun r ↦ 1 - ∑ j : Fin (ℓ + 1), (q j : ℝ) / (r + (q j : ℝ))
  have hF_neg : F lam₀ < 0 := by dsimp only [F]; rw [hf₀_eq hlam₀_pos] at hf₀_pos; linarith
  let R : ℝ := max (lam₀ + 1) ((∑ j : Fin (ℓ + 1), (q j : ℝ)) + 1)
  have hlam₀_lt_R : lam₀ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_pos : 0 < R := lt_trans hlam₀_pos hlam₀_lt_R
  have hsum_lt_R : ∑ j : Fin (ℓ + 1), (q j : ℝ) < R :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hF_pos : 0 < F R := by
    dsimp only [F]
    have hsum_lt :
        ∑ j : Fin (ℓ + 1), (q j : ℝ) / (R + (q j : ℝ)) < ∑ j : Fin (ℓ + 1), (q j : ℝ) / R :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ by
        have hqj : (0 : ℝ) < (q j : ℝ) := Nat.cast_pos.mpr (hq_pos j)
        exact div_lt_div_of_pos_left hqj hR_pos (by linarith)
    rw [← Finset.sum_div] at hsum_lt
    have hdiv_lt : (∑ j : Fin (ℓ + 1), (q j : ℝ)) / R < 1 := (div_lt_one hR_pos).mpr hsum_lt_R
    linarith
  have hF_cont : ContinuousOn F (Set.Icc lam₀ R) :=
    continuousOn_const.sub (continuousOn_finsetSum Finset.univ fun j _ ↦
      ContinuousOn.div continuousOn_const (continuousOn_id.add continuousOn_const) fun r hr ↦ by
        have hqj : (0 : ℝ) < (q j : ℝ) := Nat.cast_pos.mpr (hq_pos j)
        linarith [hr.1])
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ :=
    intermediate_value_Icc hlam₀_lt_R.le hF_cont ⟨hF_neg.le, hF_pos.le⟩
  have hr₁_gt : lam₀ < r₁ := lt_of_le_of_ne hr₁_mem.1 (by rintro rfl; linarith)
  have hgreat :=
    adjSpectralRadius_completeMultipartiteGraphFin_isGreatest' (by omega : 1 ≤ ℓ + 1) hq_pos
  have hq_gt : lam₀ < (completeMultipartiteGraphFin q).adjSpectralRadius :=
    lt_of_lt_of_le hr₁_gt (hgreat.2 hr₁_eq)
  let p : Fin k → ℕ := fun j ↦
    if hj : j.val < ℓ then b'' ⟨j.val, hj⟩ else if j.val = k - 1 then a + 2 else 0
  have hp_iso := completeMultipartiteSnocPadIso hℓ₂ hk b'' (a + 2)
  have hsum_b'' : ∑ i : Fin ℓ, b'' i = ∑ i : Fin ℓ, b' i + 1 := sum_update_add_one b' i₀
  have hfilter_eq :
      Finset.univ.filter (fun m : Fin k ↦ m.val < k - 1) =
        Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k) := by
    ext m; have hm : m.val < k := m.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      and_true, Fin.ext_iff]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  have hsub_ℓ :
      Finset.univ.filter (fun m : Fin k ↦ m.val < ℓ) ⊆
        Finset.univ.filter (fun m : Fin k ↦ m.val < k - 1) := fun m hm ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hm).2; omega⟩
  have hsum_p_lt :
      ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ m.val < k - 1), p m = ∑ i : Fin ℓ, b'' i := by
    rw [← Finset.sum_subset hsub_ℓ (fun m hm hnot ↦ by
      have hm1 : m.val < k - 1 := (Finset.mem_filter.mp hm).2
      have hm2 : ¬ m.val < ℓ := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hm3 : m.val ≠ k - 1 := by omega
      simp [p, hm2, hm3])]
    refine Finset.sum_bij (fun (m : Fin k) hm ↦ (⟨m.val, (Finset.mem_filter.mp hm).2⟩ : Fin ℓ))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin ℓ → ℕ) h))
      (fun i _ ↦ ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩,
        Fin.ext rfl⟩)
      (fun m hm ↦ by have hm2 : m.val < ℓ := (Finset.mem_filter.mp hm).2; simp [p, hm2])
  have hsum_p_all : ∑ m : Fin k, p m = n := by
    let last : Fin k := ⟨k - 1, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ p (Finset.mem_univ last), ← hfilter_eq, hsum_p_lt,
      hsum_b'']
    have hlast : p last = a + 2 := by
      have hnot : ¬ last.val < ℓ := by simp [last]; omega
      simp [p, last, hnot]
    rw [hlast]; omega
  have hsum_p_le :
      ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ m.val < k - 1), p m ≤ s := by
    rw [hsum_p_lt, hsum_b'']; exact hs
  have h2s : 2 * s ≤ n := by have := Nat.one_le_pow 2 s hs_pos; omega
  have hext := adjSpectralRadius_completeMultipartiteGraphFin_le_extremalGraph hk p hsum_p_all
    hsum_p_le h2s
  rw [hp_iso.adjSpectralRadius_eq] at hq_gt
  exact lt_of_lt_of_le hq_gt hext

private lemma tildeGraph_succ_lt_extremalGraph (m : ℕ) :
    ∀ {k n s ℓ a : ℕ}, 2 ≤ k → 1 ≤ ℓ → ℓ ≤ k - 1 → ∀ b' : Fin ℓ → ℕ,
      (∀ i, 1 ≤ b' i) → ∑ i : Fin ℓ, b' i + (m + 1) ≤ s →
      4 * s ^ 2 + 6 * s - 1 ≤ a → ∑ i : Fin ℓ, b' i + a + (2 * (m + 1) + 1) = n →
      (tildeGraph b' a (2 * (m + 1) + 1)).adjSpectralRadius <
        (extremalGraph k n s).adjSpectralRadius := by
  induction m with
  | zero =>
    intro k n s ℓ a hk hℓ₁ hℓ₂ b' hb hs ha hn
    simpa using tildeGraph_base_lt_extremalGraph hk hℓ₁ hℓ₂ b' hb hs ha hn
  | succ m ih =>
    intro k n s ℓ a hk hℓ₁ hℓ₂ b' hb hs ha hn
    let a₁ := 2 * (m + 2) + 1
    let a₁' := 2 * (m + 1) + 1
    let i₀ : Fin ℓ := ⟨0, hℓ₁⟩
    let b'' : Fin ℓ → ℕ := Function.update b' i₀ (b' i₀ + 1)
    have hb_le : ∀ i, b' i ≤ s := fun i ↦
      le_trans (Finset.single_le_sum (f := b') (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
        (by omega)
    have hs_pos : 1 ≤ s := by have := hb i₀; have := hb_le i₀; omega
    have ha_pos : 1 ≤ a := by have := Nat.one_le_pow 2 s hs_pos; omega
    have ha₁_hi : a₁ ≤ 2 * s + 1 := by
      have := hb i₀
      have := Finset.single_le_sum (f := b') (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      omega
    have hb''_pos : ∀ i, 1 ≤ b'' i := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simp [b'']
      · simp [b'', hi, hb i]
    have hsum_b'' : ∑ i : Fin ℓ, b'' i = ∑ i : Fin ℓ, b' i + 1 := sum_update_add_one b' i₀
    let lam₀ : ℝ := (tildeGraph b' a a₁).adjSpectralRadius
    have hlam₀_gt : (a₁ : ℝ) < lam₀ :=
      a₁_lt_tildeGraph_adjSpectralRadius hs_pos hℓ₁ hb (by omega) ha₁_hi ha
    have hlam₀_pos : 0 < lam₀ := lt_trans (by positivity) hlam₀_gt
    have hf₀_zero : f₀ b' a a₁ lam₀ = 0 :=
      f₀_eq_zero_of_isRoot (by omega) hlam₀_gt.le
        (tildeGraph_adjSpectralRadius_isGreatest_charpoly (a := a) (a₁ := a₁)
          hℓ₁ hb ha_pos (by omega)).2.1
    have hf₀_pos : 0 < f₀ b'' (a + 1) a₁' lam₀ := by
      have hsub_eq : a₁ - 2 = a₁' := by omega
      have hlt := f₀_lt_f₀_update hs_pos i₀ (hb_le i₀) (by omega) ha₁_hi ha hlam₀_gt
      rwa [hf₀_zero, hsub_eq] at hlt
    have hlam₀_gt' : (a₁' : ℝ) < lam₀ :=
      lt_of_le_of_lt (by exact_mod_cast (by omega : a₁' ≤ a₁)) hlam₀_gt
    have heval_neg : (tildeQuotientMatrix b'' (a + 1) a₁').charpoly.eval lam₀ < 0 := by
      have hh_pos : 0 < hPoly (a + 1) a₁' lam₀ :=
        hPoly_pos_of_le (by omega : 1 ≤ a₁') hlam₀_gt'.le
      have hP_pos : 0 < ∏ i : Fin ℓ, ((b'' i : ℝ) + lam₀) :=
        Finset.prod_pos fun i _ ↦ by positivity
      have hb''_ne : ∀ i : Fin ℓ, (b'' i : ℝ) + lam₀ ≠ 0 := fun i ↦ by positivity
      rw [charpoly_tildeQuotientMatrix_eval b'' (a + 1) a₁' hh_pos.ne' hb''_ne]
      have hmul_pos := mul_pos (mul_pos hP_pos hh_pos) hf₀_pos
      linarith
    obtain ⟨r₁, hr₁_gt, hr₁_root⟩ :=
      exists_root_gt_of_charpoly_eval_neg (tildeQuotientMatrix b'' (a + 1) a₁') heval_neg
    have hgreat :=
      (tildeGraph_adjSpectralRadius_isGreatest_charpoly (a := a + 1) (a₁ := a₁')
        hℓ₁ hb''_pos (by omega) (by omega)).2
    have hlam₀_lt_lam₁ : lam₀ < (tildeGraph b'' (a + 1) a₁').adjSpectralRadius :=
      lt_of_lt_of_le hr₁_gt (hgreat.2 hr₁_root)
    exact lt_trans hlam₀_lt_lam₁ (ih (k := k) (n := n) (s := s) (ℓ := ℓ) (a := a + 1)
      hk hℓ₁ hℓ₂ b'' hb''_pos (by omega) (by omega) (by omega))

/-- **Claim 3 (`\label{A}`) for `1 ≤ b`**: when `2 ≤ k`, `1 ≤ t`, `1 ≤ ℓ ≤ k - 1`, all
`b' i ≥ 1`, `∑ i, b' i + t ≤ s`, `4s² + 6s - 1 ≤ a`, and `∑ i, b' i + a + (2t + 1) = n`, we have
`λ(G̃) < λ(G_k(n, s))`. -/
theorem tildeGraph_adjSpectralRadius_lt_extremalGraph {k n s ℓ t a : ℕ} (hk : 2 ≤ k)
    (ht : 1 ≤ t) (hℓ₁ : 1 ≤ ℓ) (hℓ₂ : ℓ ≤ k - 1) (b' : Fin ℓ → ℕ) (hb : ∀ i, 1 ≤ b' i)
    (hs : ∑ i : Fin ℓ, b' i + t ≤ s) (ha : 4 * s ^ 2 + 6 * s - 1 ≤ a)
    (hn : ∑ i : Fin ℓ, b' i + a + (2 * t + 1) = n) :
    (tildeGraph b' a (2 * t + 1)).adjSpectralRadius <
      (extremalGraph k n s).adjSpectralRadius := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact tildeGraph_succ_lt_extremalGraph m hk hℓ₁ hℓ₂ b' hb hs ha hn

end ShiftingAndInduction

end Papers.arxiv_2302_04695
