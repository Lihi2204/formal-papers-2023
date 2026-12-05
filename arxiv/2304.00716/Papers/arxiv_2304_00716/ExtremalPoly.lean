module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, Lihua Feng, Yuejian Peng, "A
   Spectral Extremal Problem on Non-Bipartite Triangle-Free Graphs", arXiv:2304.00716v2,
   https://arxiv.org/abs/2304.00716, DOI: https://doi.org/10.37236/12009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SubdividedBipartiteExt
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2304_00716.Defs
public import Papers.arxiv_2304_00716.ForbiddenDefs

import PaperLib.Combinatorics.SpectralGraph.Nosal
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Combinatorial Invariants and Equitable Quotient Polynomials of Extremal and Candidate Graphs

This module establishes connectedness, positive degrees, domain membership
(`IsTriangleFreeNonBipartiteOfSize`), and equitable quotient polynomials annihilating the adjacency
spectral radii of the extremal families $L_m, Y_m, T_m$ and candidate families $G_2, G_4, G_5, G_6$
and `graphSubcase12Aux` (`arXiv:2304.00716v2`, under standard Lean axioms).

## Main declarations

* `graphLm_connected`, `graphLm_isTriangleFreeNonBipartiteOfSize`,
  `subdividedCompleteBipartite_degree_le_inl_zero`: invariants of $L_m$ and max-degree check.
* `graphYm_connected`, `graphYm_isTriangleFreeNonBipartiteOfSize`: invariants of $Y_m$.
* `graphTmIsoSubdivided`, `graphTm_connected`, `graphTm_isTriangleFreeNonBipartiteOfSize`:
  isomorphism $T_m \simeq SK_{(m - 1) / 3, 3}$ and invariants of $T_m$.
* `polyY`, `polyT`, `polyL`, `polyF4`, `polyF6`: quotient polynomials for $Y_m, T_m, L_m, G_4, G_6$.

## Source correspondence

* Definition 1.6 (`2023-11-29-non-bipartite_triangle-free.tex`, lines 418–441).
* Quotient polynomials $Y(x), T(x), L(x), F_4(x), F_6(x)$
  (`2023-11-29-non-bipartite_triangle-free.tex`, lines 561–572 and 1219–1267).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_00716

open scoped Matrix Polynomial

/-! ### 1. Shared Parametric Graph Helpers -/

private lemma degree_pos_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (v : V) : 0 < G.degree v := by
  classical
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hG v w
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ u _ hadj _ =>
    rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩

private lemma degree_eq_sum_if_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : G.degree u = ∑ w : V, if G.Adj u w then 1 else 0 := by
  rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext w; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl

private lemma adjMatrix_mulVec_apply_sum_if {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V → ℝ) (u : V) :
    (G.adjMatrix ℝ *ᵥ v) u = ∑ w : V, if G.Adj u w then v w else 0 := by
  simp [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]

private abbrev IsSkTwoPendant {b : ℕ} {α : Type*}
    (G : SimpleGraph (SimpleGraph.SubdividedBipartiteVert 2 b ⊕ α)) : Prop :=
  (∀ x y, G.Adj (.inl x) (.inl y) ↔ (SimpleGraph.subdividedCompleteBipartite 2 b).Adj x y) ∧
  (∀ x r, G.Adj (.inl x) (.inr r) ↔ x = .inl 0) ∧ (∀ r s, ¬ G.Adj (.inr r) (.inr s))

private lemma IsSkTwoPendant.connected {b : ℕ} {α : Type*} (hb : 1 ≤ b)
    {G : SimpleGraph (SimpleGraph.SubdividedBipartiteVert 2 b ⊕ α)} (hG : IsSkTwoPendant G) :
    G.Connected := by
  have hSK := SimpleGraph.subdividedCompleteBipartite_connected (a := 2) (b := b) (by decide) hb
  let f : SimpleGraph.subdividedCompleteBipartite 2 b →g G := ⟨Sum.inl, fun h ↦ (hG.1 _ _).mpr h⟩
  let x₀ : SimpleGraph.SubdividedBipartiteVert 2 b ⊕ α := .inl (.inl 0)
  have hr : ∀ v, G.Reachable x₀ v := by
    rintro (x | r)
    · obtain ⟨p⟩ := hSK (.inl 0) x; exact ⟨p.map f⟩
    · exact SimpleGraph.Adj.reachable ((hG.2.1 (.inl 0) r).mpr rfl)
  have : Nonempty (SimpleGraph.SubdividedBipartiteVert 2 b ⊕ α) := ⟨x₀⟩
  exact SimpleGraph.Connected.mk fun u v ↦ (hr u).symm.trans (hr v)

private lemma IsSkTwoPendant.poly_adjSpectralRadius {b : ℕ} {α : Type*} [Fintype α] (hb : 1 ≤ b)
    {G : SimpleGraph (SimpleGraph.SubdividedBipartiteVert 2 b ⊕ α)} [DecidableRel G.Adj]
    (hG : IsSkTwoPendant G) :
    let ρ := G.adjSpectralRadius; let p : ℝ := Fintype.card α
    ρ ^ 6 - (2 * (b : ℝ) + p + 1) * ρ ^ 4 + ((p + 4) * (b : ℝ) + p - 3) * ρ ^ 2 +
      (2 - 2 * (b : ℝ)) * ρ - p * ((b : ℝ) - 1) = 0 := by
  classical
  set ρ : ℝ := G.adjSpectralRadius; let p : ℝ := Fintype.card α
  obtain ⟨v, hv_pos, -, hv_eig⟩ := (hG.connected hb).exists_pos_unit_eigenvector_adjSpectralRadius
  have hrow : ∀ u, (∑ i : Fin 2, if G.Adj u (.inl (.inl i)) then v (.inl (.inl i)) else 0) +
      ((∑ j : Fin b, if G.Adj u (.inl (.inr (.inl j))) then v (.inl (.inr (.inl j))) else 0) +
        if G.Adj u (.inl (.inr (.inr ()))) then v (.inl (.inr (.inr ()))) else 0) +
      (∑ r : α, if G.Adj u (.inr r) then v (.inr r) else 0) = ρ * v u := fun u ↦ by
    have hu := congrFun hv_eig u
    rw [adjMatrix_mulVec_apply_sum_if, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique
        (fun x : Unit ↦ if G.Adj u (.inl (.inr (.inr x))) then v (.inl (.inr (.inr x))) else 0)]
      at hu
    exact hu
  let b₀ : Fin b := ⟨0, hb⟩; let B₁ : Finset (Fin b) := Finset.univ.erase b₀
  let sA0 : ℝ := v (.inl (.inl 0)); let sA1 : ℝ := v (.inl (.inl 1))
  let sB0 : ℝ := v (.inl (.inr (.inl b₀))); let sB1 : ℝ := ∑ j ∈ B₁, v (.inl (.inr (.inl j)))
  let sS : ℝ := v (.inl (.inr (.inr ()))); let sP : ℝ := ∑ r : α, v (.inr r)
  have hB_if0 : (∑ j : Fin b, if j.1 = 0 then (0 : ℝ) else v (.inl (.inr (.inl j)))) = sB1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)]; simp only [b₀, ↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦
      ite_eq_right_iff.mpr fun h0 ↦ absurd (Fin.ext h0) (Finset.mem_erase.mp hj).1
  have hB_if1 : (∑ j : Fin b, if j.1 = 0 then v (.inl (.inr (.inl j))) else 0) = sB0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)]
    have h0 : (∑ j ∈ B₁, if j.1 = 0 then v (.inl (.inr (.inl j))) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        ite_eq_right_iff.mpr fun h0 ↦ absurd (Fin.ext h0) (Finset.mem_erase.mp hj).1
    rw [h0, add_zero]; simp [b₀, sB0]
  have hE1 : ρ * sA0 = sB1 + sS + sP := by
    have h := hrow (.inl (.inl 0))
    simp only [Fin.sum_univ_two, hG.1, hG.2.1, SimpleGraph.subdividedCompleteBipartite_adj_inl_inl,
      SimpleGraph.subdividedCompleteBipartite_adj_inl_inr_inl, Fin.val_zero, true_and, ite_not,
      SimpleGraph.subdividedCompleteBipartite_adj_inl_inr_inr, ↓reduceIte, hB_if0] at h
    dsimp [sA0, sS, sP] at h ⊢; linarith
  have hE2 : ρ * sA1 = sB0 + sB1 := by
    have h := hrow (.inl (.inl 1))
    simp only [hG.1, hG.2.1, SimpleGraph.subdividedCompleteBipartite_adj_inl_inl,
      SimpleGraph.subdividedCompleteBipartite_adj_inl_inr_inl, Fin.val_one, one_ne_zero, false_and,
      not_false_eq_true, ↓reduceIte, SimpleGraph.subdividedCompleteBipartite_adj_inl_inr_inr,
      Sum.inl.injEq, Finset.sum_const_zero] at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)] at h
    dsimp [sA1, sB0, sB1, B₁] at h ⊢; linarith
  have hE3 : ρ * sB0 = sA1 + sS := by
    have h := hrow (.inl (.inr (.inl b₀)))
    simp only [Fin.sum_univ_two, hG.1, hG.2.1,
      SimpleGraph.subdividedCompleteBipartite_adj_inr_inl_inl,
      SimpleGraph.subdividedCompleteBipartite_adj_inr_inl_inr_inl,
      SimpleGraph.subdividedCompleteBipartite_adj_inr_inl_inr_inr, b₀, Fin.val_zero, and_true,
      Fin.val_one, one_ne_zero, not_true_eq_false, not_false_eq_true, ↓reduceIte, reduceCtorEq,
      Finset.sum_const_zero] at h
    dsimp [sB0, sA1, sS, b₀] at h ⊢; linarith
  have hE4 : ρ * sB1 = ((b : ℝ) - 1) * (sA0 + sA1) := by
    have hcard : (B₁.card : ℝ) = (b : ℝ) - 1 := by
      simp only [B₁, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
      rw [Nat.cast_sub hb, Nat.cast_one]
    have hbj : ∀ j ∈ B₁, ρ * v (.inl (.inr (.inl j))) = sA0 + sA1 := fun j hj ↦ by
      have hj0 : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      have h := hrow (.inl (.inr (.inl j)))
      simp only [Fin.sum_univ_two, hG.1, hG.2.1,
        SimpleGraph.subdividedCompleteBipartite_adj_inr_inl_inl,
        SimpleGraph.subdividedCompleteBipartite_adj_inr_inl_inr_inl,
        SimpleGraph.subdividedCompleteBipartite_adj_inr_inl_inr_inr, hj0, and_false,
        not_false_eq_true, ↓reduceIte, reduceCtorEq, Finset.sum_const_zero] at h
      dsimp [sA0, sA1] at h ⊢; linarith
    rw [Finset.mul_sum, Finset.sum_congr rfl hbj, Finset.sum_const, nsmul_eq_mul, hcard]
  have hE5 : ρ * sS = sA0 + sB0 := by
    have h := hrow (.inl (.inr (.inr ())))
    simp only [Fin.sum_univ_two, hG.1, hG.2.1,
      SimpleGraph.subdividedCompleteBipartite_adj_inr_inr_inl,
      SimpleGraph.subdividedCompleteBipartite_adj_inr_inr_inr_inl,
      SimpleGraph.subdividedCompleteBipartite_adj_inr_inr_inr_inr, Fin.val_zero, Fin.val_one,
      one_ne_zero, ↓reduceIte, reduceCtorEq, Finset.sum_const_zero, hB_if1] at h
    dsimp [sA0, sS] at h ⊢; linarith
  have hE6 : ρ * sP = p * sA0 := by
    have hr_eq : ∀ r : α, ρ * v (.inr r) = sA0 := fun r ↦ by
      have h := hrow (.inr r)
      have hadj : ∀ x, G.Adj (.inr r) (.inl x) ↔ x = .inl 0 := fun x ↦ by
        rw [SimpleGraph.adj_comm, hG.2.1]
      simp only [Fin.sum_univ_two, hadj, hG.2.2, Sum.inl.injEq, ↓reduceIte, one_ne_zero,
        reduceCtorEq, Finset.sum_const_zero] at h
      dsimp [sA0] at h ⊢; linarith
    rw [Finset.mul_sum, Finset.sum_congr rfl fun r _ ↦ hr_eq r]; simp [p]
  have hA1 : ρ * sA1 - (ρ ^ 2 - 1) * sB0 + sA0 = 0 := by linear_combination -ρ * hE3 - hE5
  have hB1 : ρ * sB1 - (ρ ^ 3 - 2 * ρ) * sB0 + ρ * sA0 = 0 := by
    linear_combination -ρ * hE2 + ρ * hA1
  have hEq1 : (ρ ^ 3 - 2 * ρ + 1) * sB0 - (ρ ^ 2 + ρ - p - 1) * sA0 = 0 := by
    linear_combination -ρ * hE1 - hB1 - hE5 - hE6
  have hEq2 : (ρ ^ 4 - ((b : ℝ) + 1) * ρ ^ 2 + ((b : ℝ) - 1)) * sB0 -
      (ρ ^ 2 + ((b : ℝ) - 1) * ρ - ((b : ℝ) - 1)) * sA0 = 0 := by
    linear_combination ρ * hE4 - ρ * hB1 + ((b : ℝ) - 1) * hA1
  have hmul : (ρ ^ 6 - (2 * (b : ℝ) + p + 1) * ρ ^ 4 + ((p + 4) * (b : ℝ) + p - 3) * ρ ^ 2 +
      (2 - 2 * (b : ℝ)) * ρ - p * ((b : ℝ) - 1)) * sA0 = 0 := by
    linear_combination (ρ ^ 3 - 2 * ρ + 1) * hEq2 -
      (ρ ^ 4 - ((b : ℝ) + 1) * ρ ^ 2 + ((b : ℝ) - 1)) * hEq1
  exact (mul_eq_zero.mp hmul).resolve_right (hv_pos (.inl (.inl 0))).ne'

private abbrev IsC5BlowupJoin {k : ℕ} {α : Type*} (G : SimpleGraph (Fin 4 ⊕ Fin k ⊕ α)) : Prop :=
  ∀ u v : Fin 4 ⊕ Fin k ⊕ α, G.Adj u v ↔
    match u, v with
    | .inl a, .inl b =>
        (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2) ∨
        (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
    | .inl a, .inr (.inl _) | .inr (.inl _), .inl a => a = 0 ∨ a = 1
    | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _) => True
    | _, _ => False

private lemma IsC5BlowupJoin.connected {k : ℕ} {α : Type*} (hk : 1 ≤ k)
    {G : SimpleGraph (Fin 4 ⊕ Fin k ⊕ α)} (hG : IsC5BlowupJoin G) : G.Connected := by
  let w₀ : Fin 4 ⊕ Fin k ⊕ α := .inr (.inl ⟨0, hk⟩)
  have hw0 : G.Reachable w₀ (.inl 0) := SimpleGraph.Adj.reachable ((hG _ _).mpr (Or.inl rfl))
  have hw1 : G.Reachable w₀ (.inl 1) := SimpleGraph.Adj.reachable ((hG _ _).mpr (Or.inr rfl))
  have hr : ∀ v, G.Reachable w₀ v := by
    rintro (a | j | r)
    · fin_cases a
      exacts [hw0, hw1, hw1.trans (SimpleGraph.Adj.reachable
        ((hG _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))),
        hw0.trans (SimpleGraph.Adj.reachable ((hG _ _).mpr (Or.inl ⟨rfl, rfl⟩)))]
    · exact hw0.trans (SimpleGraph.Adj.reachable ((hG _ _).mpr (Or.inl rfl)))
    · exact SimpleGraph.Adj.reachable ((hG _ _).mpr trivial)
  have : Nonempty (Fin 4 ⊕ Fin k ⊕ α) := ⟨w₀⟩
  exact SimpleGraph.Connected.mk fun u v ↦ (hr u).symm.trans (hr v)

private lemma IsC5BlowupJoin.poly_adjSpectralRadius {k : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (hk : 1 ≤ k) {G : SimpleGraph (Fin 4 ⊕ Fin k ⊕ α)} [DecidableRel G.Adj]
    (hG : IsC5BlowupJoin G) :
    let ρ := G.adjSpectralRadius; let q : ℝ := Fintype.card α
    ρ ^ 4 - ρ ^ 3 - (1 + (q + 2) * (k : ℝ)) * ρ ^ 2 + (q + 2) * (k : ℝ) * ρ + q * (k : ℝ) = 0 := by
  classical
  set ρ : ℝ := G.adjSpectralRadius; let q : ℝ := Fintype.card α
  obtain ⟨v, hv_pos, -, hv_eig⟩ := (hG.connected hk).exists_pos_unit_eigenvector_adjSpectralRadius
  have hrow : ∀ u, (∑ w, if G.Adj u w then v w else 0) = ρ * v u := fun u ↦ by
    have hu := congrFun hv_eig u
    rwa [adjMatrix_mulVec_apply_sum_if, Pi.smul_apply, smul_eq_mul] at hu
  let s1 : ℝ := v (.inl 0) + v (.inl 1); let s2 : ℝ := v (.inl 3) + v (.inl 2)
  let sI : ℝ := ∑ j : Fin k, v (.inr (.inl j)); let sU : ℝ := ∑ r : α, v (.inr (.inr r))
  have hE1 : ρ * s1 = s2 + 2 * sI := by
    have h0 := hrow (.inl 0); have h1 := hrow (.inl 1)
    simp only [Fintype.sum_sum_type, Fin.sum_univ_four, hG] at h0 h1
    norm_num at h0 h1; dsimp [s1, s2, sI]; linarith
  have hE2 : ρ * s2 = s1 + s2 := by
    have h2 := hrow (.inl 2); have h3 := hrow (.inl 3)
    simp only [Fintype.sum_sum_type, Fin.sum_univ_four, hG] at h2 h3
    norm_num at h2 h3; dsimp [s1, s2]; linarith
  have hE3 : ρ * sI = (k : ℝ) * (s1 + sU) := by
    have hj_eq : ∀ j : Fin k, ρ * v (.inr (.inl j)) = s1 + sU := fun j ↦ by
      have h := hrow (.inr (.inl j))
      simp only [Fintype.sum_sum_type, Fin.sum_univ_four, hG] at h
      norm_num at h; dsimp [s1, sU]; linarith
    rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ hj_eq j,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hE4 : ρ * sU = q * sI := by
    have hr_eq : ∀ r : α, ρ * v (.inr (.inr r)) = sI := fun r ↦ by
      have h := hrow (.inr (.inr r))
      simp only [Fintype.sum_sum_type, Fin.sum_univ_four, hG] at h
      norm_num at h; dsimp [sI]; linarith
    rw [Finset.mul_sum, Finset.sum_congr rfl fun r _ ↦ hr_eq r]; simp [q]
  have h1 : q * (k : ℝ) * s1 - (ρ ^ 2 - q * (k : ℝ)) * sU = 0 := by
    linear_combination -q * hE3 - ρ * hE4
  have h2 : q * (ρ ^ 2 - ρ - 1) * s1 - 2 * ρ * (ρ - 1) * sU = 0 := by
    linear_combination q * (ρ - 1) * hE1 + q * hE2 - 2 * (ρ - 1) * hE4
  have hmul : (ρ ^ 4 - ρ ^ 3 - (1 + (q + 2) * (k : ℝ)) * ρ ^ 2 +
      (q + 2) * (k : ℝ) * ρ + q * (k : ℝ)) * sU = 0 := by
    linear_combination -(ρ ^ 2 - ρ - 1) * h1 + (k : ℝ) * h2
  have hsU_pos : 0 < sU := Finset.sum_pos (fun r _ ↦ hv_pos (.inr (.inr r))) Finset.univ_nonempty
  exact (mul_eq_zero.mp hmul).resolve_right hsU_pos.ne'

/-! ### 2. Combinatorial Invariants of $L_m$, $Y_m$, $T_m$, and Candidate Families -/

/-- For `6 ≤ m`, `Sum.inl 0` attains the maximum degree `(m - 2) / 2` in $SK_{2, (m - 2) / 2}$. -/
theorem subdividedCompleteBipartite_degree_le_inl_zero {m : ℕ} (hm : 6 ≤ m)
    (v : SimpleGraph.SubdividedBipartiteVert 2 ((m - 2) / 2)) :
    (SimpleGraph.subdividedCompleteBipartite 2 ((m - 2) / 2)).degree v ≤
      (SimpleGraph.subdividedCompleteBipartite 2 ((m - 2) / 2)).degree (.inl 0) := by
  have hb : 1 ≤ (m - 2) / 2 := by omega
  rw [SimpleGraph.subdividedCompleteBipartite_degree_inl hb 0]
  rcases v with i | (j | ⟨⟩)
  · rw [SimpleGraph.subdividedCompleteBipartite_degree_inl hb i]
  · rw [SimpleGraph.subdividedCompleteBipartite_degree_inr_inl (by decide) j]; omega
  · rw [SimpleGraph.subdividedCompleteBipartite_degree_subdiv (by decide) hb]; omega

private lemma isSkTwoPendant_graphLm (m : ℕ) : IsSkTwoPendant (graphLm m) :=
  ⟨graphLm_adj_inl_inl m, graphLm_adj_inl_inr m, graphLm_adj_inr_inr m⟩

private lemma isSkTwoPendant_graphG4 (m : ℕ) : IsSkTwoPendant (graphG4 m) :=
  ⟨graphG4_adj_inl_inl m, graphG4_adj_inl_inr m, graphG4_adj_inr_inr m⟩

private lemma isC5BlowupJoin_graphYm (m : ℕ) : IsC5BlowupJoin (graphYm m) :=
  fun u v ↦ by rcases u with a | j | ⟨⟩ <;> rcases v with b | j' | ⟨⟩ <;> simp

private lemma isC5BlowupJoin_graphG6 (m : ℕ) : IsC5BlowupJoin (graphG6 m) :=
  fun u v ↦ by rcases u with a | j | r <;> rcases v with b | j' | r' <;> simp

/-- For `6 ≤ m`, the extremal graph $L_m$ is connected. -/
theorem graphLm_connected {m : ℕ} (hm : 6 ≤ m) : (graphLm m).Connected :=
  (isSkTwoPendant_graphLm m).connected (by omega)

/-- For `6 ≤ m`, every vertex of $L_m$ has positive degree. -/
theorem graphLm_degree_pos {m : ℕ} (hm : 6 ≤ m) (v : LmVert m) : 0 < (graphLm m).degree v := by
  have : Nontrivial (LmVert m) := ⟨.inl (.inl 0), .inr (), by simp⟩
  exact degree_pos_of_connected (graphLm_connected hm) v

/-- For even `m ≥ 6`, the graph $L_m$ is triangle-free, non-bipartite, and has size `m`. -/
theorem graphLm_isTriangleFreeNonBipartiteOfSize {m : ℕ} (hm_even : Even m) (hm : 6 ≤ m) :
    IsTriangleFreeNonBipartiteOfSize m (graphLm m) := by
  let skHom : SimpleGraph.subdividedCompleteBipartite 2 ((m - 2) / 2) →g graphLm m :=
    ⟨Sum.inl, fun h ↦ (graphLm_adj_inl_inl m _ _).mpr h⟩
  rw [isTriangleFreeNonBipartiteOfSize_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
    have hadj_xy : (graphLm m).Adj x y := hs.isClique (by simp) (by simp) hxy
    have hadj_xz : (graphLm m).Adj x z := hs.isClique (by simp) (by simp) hxz
    have hadj_yz : (graphLm m).Adj y z := hs.isClique (by simp) (by simp) hyz
    have hpendant : ∀ u v, u = .inr () → (graphLm m).Adj u v → v = .inl (.inl 0) := by
      rintro _ (w | ⟨⟩) rfl h
      · exact congrArg Sum.inl ((graphLm_adj_inr_inl m () w).mp h)
      · exact False.elim (graphLm_adj_inr_inr m () () h)
    rcases x with x' | ⟨⟩
    · rcases y with y' | ⟨⟩
      · rcases z with z' | ⟨⟩
        · apply SimpleGraph.subdividedCompleteBipartite_cliqueFree_three 2 ((m - 2) / 2)
            {x', y', z'}
          refine ⟨fun a ha b hb hab ↦ ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
            exacts [absurd rfl hab, (graphLm_adj_inl_inl m _ _).mp hadj_xy,
              (graphLm_adj_inl_inl m _ _).mp hadj_xz, (graphLm_adj_inl_inl m _ _).mp hadj_xy.symm,
              absurd rfl hab, (graphLm_adj_inl_inl m _ _).mp hadj_yz,
              (graphLm_adj_inl_inl m _ _).mp hadj_xz.symm,
              (graphLm_adj_inl_inl m _ _).mp hadj_yz.symm, absurd rfl hab]
          · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · exact fun h ↦ hyz (congrArg Sum.inl (Finset.mem_singleton.mp h))
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h ↦ hxy (congrArg Sum.inl h), fun h ↦ hxz (congrArg Sum.inl h)⟩
        · exact hxy ((hpendant _ _ rfl hadj_xz.symm).trans (hpendant _ _ rfl hadj_yz.symm).symm)
      · exact hxz ((hpendant _ _ rfl hadj_xy.symm).trans (hpendant _ _ rfl hadj_yz).symm)
    · exact hyz ((hpendant _ _ rfl hadj_xy).trans (hpendant _ _ rfl hadj_xz).symm)
  · rintro ⟨c⟩
    exact SimpleGraph.subdividedCompleteBipartite_not_isBipartite
      (a := 2) (b := (m - 2) / 2) (by decide) (by omega) ⟨c.comp skHom⟩
  · have hdeg_inl : ∀ x : SimpleGraph.SubdividedBipartiteVert 2 ((m - 2) / 2),
        (graphLm m).degree (.inl x) =
          (SimpleGraph.subdividedCompleteBipartite 2 ((m - 2) / 2)).degree x +
            if x = .inl 0 then 1 else 0 := fun x ↦ by
      rw [degree_eq_sum_if_adj, Fintype.sum_sum_type,
        Fintype.sum_unique (fun u : Unit ↦ if (graphLm m).Adj (.inl x) (.inr u) then 1 else 0),
        degree_eq_sum_if_adj]
      simp [graphLm_adj_inl_inl, graphLm_adj_inl_inr]
    have hdeg_inr : (graphLm m).degree (.inr ()) = 1 := by
      rw [degree_eq_sum_if_adj, Fintype.sum_sum_type,
        Fintype.sum_unique (fun u : Unit ↦ if (graphLm m).Adj (.inr ()) (.inr u) then 1 else 0)]
      simp [graphLm_adj_inr_inl]
    have hsum := (graphLm m).sum_degrees_eq_twice_card_edges
    have hsumSK :=
      (SimpleGraph.subdividedCompleteBipartite 2 ((m - 2) / 2)).sum_degrees_eq_twice_card_edges
    have hcardSK := SimpleGraph.subdividedCompleteBipartite_card_edgeFinset
      (a := 2) (b := (m - 2) / 2) (by decide) (by omega)
    rw [Fintype.sum_sum_type, Fintype.sum_unique (fun u : Unit ↦ (graphLm m).degree (.inr u))]
      at hsum
    have hsum_left :
        (∑ x : SimpleGraph.SubdividedBipartiteVert 2 ((m - 2) / 2), (graphLm m).degree (.inl x)) =
          (∑ x : SimpleGraph.SubdividedBipartiteVert 2 ((m - 2) / 2),
            (SimpleGraph.subdividedCompleteBipartite 2 ((m - 2) / 2)).degree x) + 1 := by
      simp_rw [hdeg_inl, Finset.sum_add_distrib]; simp
    change _ + (graphLm m).degree (.inr ()) = _ at hsum
    rw [hsum_left, hdeg_inr, hsumSK, hcardSK] at hsum
    obtain ⟨k, rfl⟩ := hm_even; omega

/-- For `6 ≤ m`, the adjacency spectral radius of $L_m$ is at least `2`. -/
theorem two_le_adjSpectralRadius_graphLm {m : ℕ} (hm : 6 ≤ m) :
    2 ≤ (graphLm m).adjSpectralRadius := by
  let skHom : SimpleGraph.subdividedCompleteBipartite 2 ((m - 2) / 2) →g graphLm m :=
    ⟨Sum.inl, fun h ↦ (graphLm_adj_inl_inl m _ _).mpr h⟩
  exact (SimpleGraph.two_le_adjSpectralRadius_subdividedCompleteBipartite
    (a := 2) (b := (m - 2) / 2) (by decide) (by omega)).trans
      (skHom.adjSpectralRadius_le_of_injective Sum.inl_injective)

/-- For `6 ≤ m`, the extremal graph $Y_m$ is connected. -/
theorem graphYm_connected {m : ℕ} (hm : 6 ≤ m) : (graphYm m).Connected :=
  (isC5BlowupJoin_graphYm m).connected (by omega)

/-- For `6 ≤ m`, every vertex of $Y_m$ has positive degree. -/
theorem graphYm_degree_pos {m : ℕ} (hm : 6 ≤ m) (v : YmVert m) : 0 < (graphYm m).degree v := by
  have : Nontrivial (YmVert m) := ⟨.inl 0, .inl 1, by simp⟩
  exact degree_pos_of_connected (graphYm_connected hm) v

private def ymFiveColorMap (m : ℕ) : YmVert m → Fin 5
  | .inl 0 => 0 | .inl 3 => 1 | .inl 2 => 2 | .inl 1 => 3
  | .inr (.inl _) => 4 | .inr (.inr ()) => 0

/-- For `3 ∣ m` and `6 ≤ m`, the graph $Y_m$ is triangle-free, non-bipartite, and has size `m`. -/
theorem graphYm_isTriangleFreeNonBipartiteOfSize {m : ℕ} (hdvd : 3 ∣ m) (hm : 6 ≤ m) :
    IsTriangleFreeNonBipartiteOfSize m (graphYm m) := by
  rw [isTriangleFreeNonBipartiteOfSize_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
    have hmap : ∀ {u v : YmVert m}, (graphYm m).Adj u v →
        (SimpleGraph.cycleGraph 5).Adj (ymFiveColorMap m u) (ymFiveColorMap m v) := by
      intro u v h
      rcases u with a | (j | ⟨⟩) <;> rcases v with b | (j' | ⟨⟩) <;> simp only [graphYm_adj] at h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          <;> (dsimp [ymFiveColorMap]; decide)
      · rcases h with rfl | rfl <;> (dsimp [ymFiveColorMap]; decide)
      · rcases h with rfl | rfl <;> (dsimp [ymFiveColorMap]; decide)
      all_goals dsimp [ymFiveColorMap]; decide
    have c_xy := hmap (hs.isClique (by simp) (by simp) hxy)
    have c_xz := hmap (hs.isClique (by simp) (by simp) hxz)
    have c_yz := hmap (hs.isClique (by simp) (by simp) hyz)
    revert c_xy c_xz c_yz
    generalize ymFiveColorMap m x = a, ymFiveColorMap m y = b, ymFiveColorMap m z = c
    decide +revert
  · rintro ⟨c⟩
    let j₀ : Fin ((m - 3) / 3) := ⟨0, by omega⟩
    have h03 : c (.inl 0) ≠ c (.inl 3) := c.valid (by simp)
    have h32 : c (.inl 3) ≠ c (.inl 2) := c.valid (by simp)
    have h21 : c (.inl 2) ≠ c (.inl 1) := c.valid (by simp)
    have h1j : c (.inl 1) ≠ c (.inr (.inl j₀)) := c.valid (by simp)
    have hj0 : c (.inr (.inl j₀)) ≠ c (.inl 0) := c.valid (by simp)
    omega
  · have hsum_ym : ∀ f : YmVert m → ℕ, (∑ w, f w) = (∑ a : Fin 4, f (.inl a)) +
        ((∑ j : Fin ((m - 3) / 3), f (.inr (.inl j))) + f (.inr (.inr ()))) := fun f ↦ by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_unique (fun u : Unit ↦ f (.inr (.inr u)))]
    have hsum := (graphYm m).sum_degrees_eq_twice_card_edges
    simp_rw [degree_eq_sum_if_adj, hsum_ym] at hsum
    simp only [Fin.sum_univ_four, graphYm_adj] at hsum; norm_num at hsum; omega

/-- For `3 ∣ m` and `6 ≤ m`, the adjacency spectral radius of $Y_m$ is at least `2`. -/
theorem two_le_adjSpectralRadius_graphYm {m : ℕ} (_hdvd : 3 ∣ m) (hm : 6 ≤ m) :
    2 ≤ (graphYm m).adjSpectralRadius := by
  let f : SimpleGraph.cycleGraph 5 →g graphYm m :=
    { toFun := fun i ↦ match i with
        | 0 => .inl 0 | 1 => .inl 3 | 2 => .inl 2 | 3 => .inl 1 | 4 => .inr (.inl ⟨0, by omega⟩)
      map_rel' := fun {a b} hab ↦ by
        fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp }
  have hinj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
  have hc5 := SimpleGraph.subdividedCompleteBipartiteTwoTwoIsoCycleFive.adjSpectralRadius_eq.symm
  rw [SimpleGraph.adjSpectralRadius_subdividedCompleteBipartite_two_two] at hc5
  exact hc5 ▸ f.adjSpectralRadius_le_of_injective hinj

/-- Explicit graph isomorphism $T_m \simeq SK_{(m - 1) / 3, 3}$ for all `4 ≤ m`. -/
def graphTmIsoSubdivided {m : ℕ} (hm : 4 ≤ m) :
    graphTm m ≃g SimpleGraph.subdividedCompleteBipartite ((m - 1) / 3) 3 where
  toFun
    | .inl 0 => .inr (.inl 0) | .inl 1 => .inr (.inr ()) | .inl 2 => .inl ⟨0, by omega⟩
    | .inr (.inl i) => .inl ⟨i.1 + 1, by omega⟩
    | .inr (.inr j) => .inr (.inl ⟨j.1 + 1, by omega⟩)
  invFun
    | .inl i => if h0 : i.1 = 0 then .inl 2 else .inr (.inl ⟨i.1 - 1, by have := i.2; omega⟩)
    | .inr (.inl 0) => .inl 0 | .inr (.inl 1) => .inr (.inr 0) | .inr (.inl 2) => .inr (.inr 1)
    | .inr (.inr ()) => .inl 1
  left_inv u := by
    rcases u with a | i | j <;> [fin_cases a <;> rfl; simp; fin_cases j <;> rfl]
  right_inv v := by
    rcases v with i | (j | ⟨⟩)
    · dsimp only; split_ifs with h0
      exacts [congrArg Sum.inl (Fin.ext h0.symm), congrArg Sum.inl (Fin.ext (by dsimp; omega))]
    · fin_cases j <;> rfl
    · rfl
  map_rel_iff' {u v} := by
    rcases u with a | i | j <;> rcases v with b | i' | j' <;>
      (try fin_cases a) <;> (try fin_cases b) <;> (try fin_cases j) <;> (try fin_cases j') <;> simp

/-- For every `m : ℕ`, the extremal graph $T_m$ is connected. -/
theorem graphTm_connected (m : ℕ) : (graphTm m).Connected := by
  by_cases hm : 4 ≤ m
  · have hSK := SimpleGraph.subdividedCompleteBipartite_connected
      (a := (m - 1) / 3) (b := 3) (by omega) (by decide)
    let e := (graphTmIsoSubdivided hm).symm
    have : Nonempty (TmVert m) := ⟨.inl 0⟩
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    obtain ⟨p⟩ := hSK (e.symm u) (e.symm v)
    have hp : (graphTm m).Reachable (e (e.symm u)) (e (e.symm v)) := ⟨p.map e.toHom⟩
    rwa [e.apply_symm_apply, e.apply_symm_apply] at hp
  · have h0 : (m - 4) / 3 = 0 := by omega
    have h12 : (graphTm m).Reachable (.inl 1) (.inl 2) := SimpleGraph.Adj.reachable (by simp)
    have hr : ∀ v : TmVert m, (graphTm m).Reachable (.inl 1) v := by
      rintro (a | i | j)
      · fin_cases a
        exacts [SimpleGraph.Adj.reachable (by simp), SimpleGraph.Reachable.refl _, h12]
      · exact Fin.elim0 (h0 ▸ i)
      · exact h12.trans (SimpleGraph.Adj.reachable (by simp))
    have : Nonempty (TmVert m) := ⟨.inl 1⟩
    exact SimpleGraph.Connected.mk fun u v ↦ (hr u).symm.trans (hr v)

/-- Every vertex of $T_m$ has positive degree. -/
theorem graphTm_degree_pos (m : ℕ) (v : TmVert m) : 0 < (graphTm m).degree v := by
  have : Nontrivial (TmVert m) := ⟨.inl 0, .inl 1, by simp⟩
  exact degree_pos_of_connected (graphTm_connected m) v

/-- For `7 ≤ m` with `m % 3 = 1`, $T_m$ is triangle-free, non-bipartite, and has size `m`. -/
theorem graphTm_isTriangleFreeNonBipartiteOfSize {m : ℕ} (hm : 7 ≤ m) (hmod : m % 3 = 1) :
    IsTriangleFreeNonBipartiteOfSize m (graphTm m) := by
  rw [isTriangleFreeNonBipartiteOfSize_iff_of_iso (graphTmIsoSubdivided (by omega)) m,
    isTriangleFreeNonBipartiteOfSize_iff]
  refine ⟨SimpleGraph.subdividedCompleteBipartite_cliqueFree_three _ _,
    SimpleGraph.subdividedCompleteBipartite_not_isBipartite (by omega) (by decide), ?_⟩
  rw [SimpleGraph.subdividedCompleteBipartite_card_edgeFinset (by omega) (by decide)]; omega

/-- For `6 ≤ m`, the candidate graph $G_2$ is connected. -/
theorem graphG2_connected {m : ℕ} (hm : 6 ≤ m) : (graphG2 m).Connected := by
  let w₀ : G2Vert m := .inr (.inl ⟨0, by omega⟩)
  have hw0 : (graphG2 m).Reachable w₀ (.inl 0) := SimpleGraph.Adj.reachable (by simp [w₀])
  have hw1 : (graphG2 m).Reachable w₀ (.inl 1) := SimpleGraph.Adj.reachable (by simp [w₀])
  have hr : ∀ v : G2Vert m, (graphG2 m).Reachable w₀ v := by
    rintro (a | j | ⟨⟩)
    · fin_cases a; exacts [hw0, hw1, hw1.trans (SimpleGraph.Adj.reachable (by simp)),
        hw0.trans (SimpleGraph.Adj.reachable (by simp))]
    · exact hw0.trans (SimpleGraph.Adj.reachable (by simp))
    · exact SimpleGraph.Adj.reachable (by simp [w₀])
  have : Nonempty (G2Vert m) := ⟨w₀⟩
  exact SimpleGraph.Connected.mk fun u v ↦ (hr u).symm.trans (hr v)

/-- For `6 ≤ m`, the candidate graph $G_4$ is connected. -/
theorem graphG4_connected {m : ℕ} (hm : 6 ≤ m) : (graphG4 m).Connected :=
  (isSkTwoPendant_graphG4 m).connected (by omega)

/-- For `8 ≤ m`, the candidate graph $G_5$ is connected. -/
theorem graphG5_connected {m : ℕ} (hm : 8 ≤ m) : (graphG5 m).Connected := by
  let w₀ : G5Vert m := .inr (.inl ⟨0, by omega⟩)
  have hw0 : (graphG5 m).Reachable w₀ (.inl 0) := SimpleGraph.Adj.reachable (by simp [w₀])
  have hw1 : (graphG5 m).Reachable w₀ (.inl 1) := SimpleGraph.Adj.reachable (by simp [w₀])
  have hr : ∀ v : G5Vert m, (graphG5 m).Reachable w₀ v := by
    rintro (a | j | r)
    · fin_cases a; exacts [hw0, hw1, hw1.trans (SimpleGraph.Adj.reachable (by simp)),
        hw0.trans (SimpleGraph.Adj.reachable (by simp))]
    · exact hw0.trans (SimpleGraph.Adj.reachable (by simp))
    · exact SimpleGraph.Adj.reachable (by simp [w₀])
  have : Nonempty (G5Vert m) := ⟨w₀⟩
  exact SimpleGraph.Connected.mk fun u v ↦ (hr u).symm.trans (hr v)

/-- For `8 ≤ m`, the candidate graph $G_6$ is connected. -/
theorem graphG6_connected {m : ℕ} (hm : 8 ≤ m) : (graphG6 m).Connected :=
  (isC5BlowupJoin_graphG6 m).connected (by omega)

/-- For `2 ≤ a` and `1 ≤ b`, `graphSubcase12Aux a b k` is connected. -/
theorem graphSubcase12Aux_connected {a b k : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    (graphSubcase12Aux a b k).Connected := by
  have hSK := SimpleGraph.subdividedCompleteBipartite_connected (a := a) (b := b) (by omega) hb
  let f : SimpleGraph.subdividedCompleteBipartite a b →g graphSubcase12Aux a b k :=
    ⟨Sum.inl, fun h ↦ (graphSubcase12Aux_adj_inl_inl a b k _ _).mpr h⟩
  let i₁ : Fin a := ⟨1, ha⟩; let x₁ : Subcase12AuxVert a b k := .inl (.inl i₁)
  have hr : ∀ v : Subcase12AuxVert a b k, (graphSubcase12Aux a b k).Reachable x₁ v := by
    rintro (x | r)
    · obtain ⟨p⟩ := hSK (.inl i₁) x; exact ⟨p.map f⟩
    · exact SimpleGraph.Adj.reachable ((graphSubcase12Aux_adj_inl_inr a b k _ r).mpr
        ⟨i₁, by simp [i₁], rfl⟩)
  have : Nonempty (Subcase12AuxVert a b k) := ⟨x₁⟩
  exact SimpleGraph.Connected.mk fun u v ↦ (hr u).symm.trans (hr v)

/-! ### 3. Equitable Quotient Polynomials and Perron Root Annihilation -/

/-- Equitable quotient polynomial $Y(x) = x^4 - x^3 + (2 - m) x^2 + (m - 3) x + (m - 3) / 3$
for the extremal graph $Y_m$. -/
noncomputable def polyY (m : ℕ) : ℝ[X] :=
  Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.C (2 - (m : ℝ)) * Polynomial.X ^ 2 +
    Polynomial.C ((m : ℝ) - 3) * Polynomial.X + Polynomial.C (((m : ℝ) - 3) / 3)

theorem polyY_def (m : ℕ) :
    polyY m = Polynomial.X ^ 4 - Polynomial.X ^ 3 +
      Polynomial.C (2 - (m : ℝ)) * Polynomial.X ^ 2 +
      Polynomial.C ((m : ℝ) - 3) * Polynomial.X + Polynomial.C (((m : ℝ) - 3) / 3) := by rfl

@[simp] theorem eval_polyY (m : ℕ) (x : ℝ) : (polyY m).eval x =
    x ^ 4 - x ^ 3 + (2 - (m : ℝ)) * x ^ 2 + ((m : ℝ) - 3) * x + ((m : ℝ) - 3) / 3 := by
  simp [polyY_def]

/-- For `3 ∣ m` and `6 ≤ m`, `polyY m` vanishes at `(graphYm m).adjSpectralRadius`. -/
theorem eval_polyY_adjSpectralRadius_graphYm {m : ℕ} (hdvd : 3 ∣ m) (hm : 6 ≤ m) :
    (polyY m).eval (graphYm m).adjSpectralRadius = 0 := by
  have hann := (isC5BlowupJoin_graphYm m).poly_adjSpectralRadius (by omega)
  simp only [Fintype.card_unique, Nat.cast_one] at hann
  have hk_nat : 3 * ((m - 3) / 3) + 3 = m := by omega
  have hk_real : (((m - 3) / 3 : ℕ) : ℝ) = ((m : ℝ) - 3) / 3 := by
    have hcast : (3 : ℝ) * (((m - 3) / 3 : ℕ) : ℝ) + 3 = (m : ℝ) := by exact_mod_cast hk_nat
    linarith
  rw [eval_polyY]; rw [hk_real] at hann; linarith

/-- `polyY m` is strictly increasing on `[max 2 √(m - 3), ∞)`. -/
theorem strictMonoOn_eval_polyY (m : ℕ) :
    StrictMonoOn (fun x : ℝ ↦ (polyY m).eval x) (Set.Ici (max 2 (Real.sqrt ((m : ℝ) - 3)))) := by
  intro x hx y _ hxy
  rcases max_le_iff.mp (Set.mem_Ici.mp hx) with ⟨hx2, hxsqrt⟩
  have hm_le : (m : ℝ) ≤ x ^ 2 + 3 := by
    by_cases hm3 : 0 ≤ (m : ℝ) - 3
    · have hsq := Real.sq_sqrt hm3; nlinarith [Real.sqrt_nonneg ((m : ℝ) - 3)]
    · nlinarith
  set d : ℝ := y - x; have hd : 0 < d := sub_pos.mpr hxy
  have htaylor : (polyY m).eval (x + d) - (polyY m).eval x =
      d * (4 * x ^ 3 - 3 * x ^ 2 + 2 * (2 - (m : ℝ)) * x + ((m : ℝ) - 3)) +
        d ^ 2 * (6 * x ^ 2 - 3 * x + (2 - (m : ℝ))) + d ^ 3 * (4 * x - 1) + d ^ 4 := by
    simp only [eval_polyY]; ring
  have hc1 : 0 < 4 * x ^ 3 - 3 * x ^ 2 + 2 * (2 - (m : ℝ)) * x + ((m : ℝ) - 3) := by
    have hid : 4 * x ^ 3 - 3 * x ^ 2 + 2 * (2 - (m : ℝ)) * x + ((m : ℝ) - 3) =
        2 * x * (x ^ 2 - x - 1) + (2 * x - 1) * (x ^ 2 + 3 - (m : ℝ)) := by ring
    rw [hid]; nlinarith
  rw [(add_sub_cancel x y).symm]
  have hpos : 0 < (polyY m).eval (x + d) - (polyY m).eval x := by
    rw [htaylor]
    linarith [mul_pos hd hc1, mul_nonneg (sq_nonneg d) (show 0 ≤ 6 * x ^ 2 - 3 * x + (2 - (m : ℝ))
      by nlinarith), mul_nonneg (pow_nonneg hd.le 3) (show 0 ≤ 4 * x - 1 by linarith),
      pow_nonneg hd.le 4]
  linarith

/-- For `3 ∣ m` and `6 ≤ m`, `√(m - 3) < (graphYm m).adjSpectralRadius`. -/
theorem sqrt_sub_three_lt_adjSpectralRadius_graphYm {m : ℕ} (hdvd : 3 ∣ m) (hm : 6 ≤ m) :
    Real.sqrt ((m : ℝ) - 3) < (graphYm m).adjSpectralRadius := by
  set ρ : ℝ := (graphYm m).adjSpectralRadius
  have hρ2 : 2 ≤ ρ := two_le_adjSpectralRadius_graphYm hdvd hm
  have hm6 : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  by_contra! hle
  have hsq : ρ ^ 2 ≤ (m : ℝ) - 3 := by
    have h := Real.sq_sqrt (show 0 ≤ (m : ℝ) - 3 by linarith)
    nlinarith [Real.sqrt_nonneg ((m : ℝ) - 3)]
  set t : ℝ := ((m : ℝ) - 3) - ρ ^ 2
  have ht : 0 ≤ t := sub_nonneg.mpr hsq
  have hm_eq : (m : ℝ) = ρ ^ 2 + t + 3 := by dsimp [t]; ring
  have heval_neg : (polyY m).eval ρ < 0 := by
    have hid : (polyY m).eval ρ = -2 / 3 * ρ ^ 2 - t * (ρ ^ 2 - ρ - 1 / 3) := by
      rw [eval_polyY, hm_eq]; ring
    rw [hid]; nlinarith [mul_nonneg ht (show 0 ≤ ρ ^ 2 - ρ - 1 / 3 by nlinarith)]
  exact heval_neg.ne (eval_polyY_adjSpectralRadius_graphYm hdvd hm)

/-- Equitable quotient polynomial $T(x) = x^5 - m x^3 + ((7m - 22) / 3) x + (16 - 4m) / 3$
for the extremal graph $T_m$. -/
noncomputable def polyT (m : ℕ) : ℝ[X] :=
  Polynomial.X ^ 5 - Polynomial.C (m : ℝ) * Polynomial.X ^ 3 +
    Polynomial.C ((7 * (m : ℝ) - 22) / 3) * Polynomial.X + Polynomial.C ((16 - 4 * (m : ℝ)) / 3)

theorem polyT_def (m : ℕ) : polyT m = Polynomial.X ^ 5 - Polynomial.C (m : ℝ) * Polynomial.X ^ 3 +
    Polynomial.C ((7 * (m : ℝ) - 22) / 3) * Polynomial.X +
    Polynomial.C ((16 - 4 * (m : ℝ)) / 3) := by rfl

@[simp] theorem eval_polyT (m : ℕ) (x : ℝ) : (polyT m).eval x =
    x ^ 5 - (m : ℝ) * x ^ 3 + ((7 * (m : ℝ) - 22) / 3) * x + (16 - 4 * (m : ℝ)) / 3 := by
  simp [polyT_def]

/-- For `1 ≤ m` and `m % 3 = 1`, `polyT m` equals `subdividedBipartitePoly ((m - 1) / 3) 3`. -/
theorem polyT_eq_subdividedBipartitePoly {m : ℕ} (hm : 1 ≤ m) (hmod : m % 3 = 1) :
    polyT m = SimpleGraph.subdividedBipartitePoly ((m - 1) / 3) 3 := by
  have ha_nat : ((m - 1) / 3) * 3 + 1 = m := by omega
  have ha_real : (((m - 1) / 3 : ℕ) : ℝ) = ((m : ℝ) - 1) / 3 := by
    have hcast : (((m - 1) / 3 : ℕ) : ℝ) * 3 + 1 = (m : ℝ) := by exact_mod_cast ha_nat
    linarith
  refine Polynomial.funext fun x ↦ ?_
  rw [eval_polyT, SimpleGraph.eval_subdividedBipartitePoly, ha_nat, ha_real]; push_cast; ring

/-- For `7 ≤ m` with `m % 3 = 1`, `polyT m` vanishes at `(graphTm m).adjSpectralRadius`. -/
theorem eval_polyT_adjSpectralRadius_graphTm {m : ℕ} (hm : 7 ≤ m) (hmod : m % 3 = 1) :
    (polyT m).eval (graphTm m).adjSpectralRadius = 0 := by
  rw [polyT_eq_subdividedBipartitePoly (by omega) hmod,
    (graphTmIsoSubdivided (by omega)).adjSpectralRadius_eq]
  exact SimpleGraph.eval_subdividedBipartitePoly_adjSpectralRadius (by omega) (by decide)

/-- For `7 ≤ m` with `m % 3 = 1`, `polyT m` is strictly increasing on `[max 2 √(m - 3), ∞)`. -/
theorem strictMonoOn_eval_polyT {m : ℕ} (hm : 7 ≤ m) (hmod : m % 3 = 1) :
    StrictMonoOn (fun x : ℝ ↦ (polyT m).eval x) (Set.Ici (max 2 (Real.sqrt ((m : ℝ) - 3)))) := by
  have ha_nat : ((m - 1) / 3) * 3 + 1 = m := by omega
  have ha_real : ((((m - 1) / 3 : ℕ) : ℝ) * (3 : ℕ)) - 2 = (m : ℝ) - 3 := by
    have hcast : (((m - 1) / 3 : ℕ) : ℝ) * 3 + 1 = (m : ℝ) := by exact_mod_cast ha_nat
    push_cast; linarith
  simp_rw [polyT_eq_subdividedBipartitePoly (by omega) hmod, ← ha_real]
  exact SimpleGraph.strictMonoOn_eval_subdividedBipartitePoly (by omega) (by decide)

/-- Equitable quotient polynomial
$L(x) = x^6 - m x^4 + (5m / 2 - 7) x^2 + (4 - m) x + 2 - m / 2$ for the extremal graph $L_m$. -/
noncomputable def polyL (m : ℕ) : ℝ[X] :=
  Polynomial.X ^ 6 - Polynomial.C (m : ℝ) * Polynomial.X ^ 4 +
    Polynomial.C (5 * (m : ℝ) / 2 - 7) * Polynomial.X ^ 2 +
    Polynomial.C (4 - (m : ℝ)) * Polynomial.X + Polynomial.C (2 - (m : ℝ) / 2)

theorem polyL_def (m : ℕ) : polyL m = Polynomial.X ^ 6 - Polynomial.C (m : ℝ) * Polynomial.X ^ 4 +
    Polynomial.C (5 * (m : ℝ) / 2 - 7) * Polynomial.X ^ 2 +
    Polynomial.C (4 - (m : ℝ)) * Polynomial.X + Polynomial.C (2 - (m : ℝ) / 2) := by rfl

@[simp] theorem eval_polyL (m : ℕ) (x : ℝ) : (polyL m).eval x = x ^ 6 - (m : ℝ) * x ^ 4 +
    (5 * (m : ℝ) / 2 - 7) * x ^ 2 + (4 - (m : ℝ)) * x + 2 - (m : ℝ) / 2 := by
  simp [polyL_def]; ring

/-- For even `m ≥ 6`, `polyL m` vanishes at `(graphLm m).adjSpectralRadius`. -/
theorem eval_polyL_adjSpectralRadius_graphLm {m : ℕ} (hm_even : Even m) (hm : 6 ≤ m) :
    (polyL m).eval (graphLm m).adjSpectralRadius = 0 := by
  have hann := (isSkTwoPendant_graphLm m).poly_adjSpectralRadius (by omega)
  simp only [Fintype.card_unique, Nat.cast_one] at hann; obtain ⟨k, hk⟩ := hm_even
  have hb_nat : 2 * ((m - 2) / 2) + 2 = m := by omega
  have hb_real : (((m - 2) / 2 : ℕ) : ℝ) = ((m : ℝ) - 2) / 2 := by
    have hcast : (2 : ℝ) * (((m - 2) / 2 : ℕ) : ℝ) + 2 = (m : ℝ) := by exact_mod_cast hb_nat
    linarith
  rw [eval_polyL]; rw [hb_real] at hann; linarith

/-- `polyL m` is strictly increasing on `[max 2 √(m - 5 / 2), ∞)`. -/
theorem strictMonoOn_eval_polyL (m : ℕ) :
    StrictMonoOn (fun x : ℝ ↦ (polyL m).eval x)
      (Set.Ici (max 2 (Real.sqrt ((m : ℝ) - 5 / 2)))) := by
  intro x hx y _ hxy
  rcases max_le_iff.mp (Set.mem_Ici.mp hx) with ⟨hx2, hxsqrt⟩
  have hm_le : (m : ℝ) ≤ x ^ 2 + 5 / 2 := by
    by_cases hm0 : 0 ≤ (m : ℝ) - 5 / 2
    · have hsq := Real.sq_sqrt hm0; nlinarith [Real.sqrt_nonneg ((m : ℝ) - 5 / 2)]
    · nlinarith
  set t : ℝ := x ^ 2 + 5 / 2 - (m : ℝ)
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hm_eq : (m : ℝ) = x ^ 2 + 5 / 2 - t := by dsimp [t]; ring
  set d : ℝ := y - x; have hd : 0 < d := sub_pos.mpr hxy
  let c1 : ℝ := 6 * x ^ 5 - 4 * (m : ℝ) * x ^ 3 + (5 * (m : ℝ) - 14) * x + (4 - (m : ℝ))
  let c2 : ℝ := 15 * x ^ 4 - 6 * (m : ℝ) * x ^ 2 + (5 * (m : ℝ) / 2 - 7)
  let c3 : ℝ := 20 * x ^ 3 - 4 * (m : ℝ) * x; let c4 : ℝ := 15 * x ^ 2 - (m : ℝ)
  have htaylor : (polyL m).eval (x + d) - (polyL m).eval x =
      d * c1 + d ^ 2 * c2 + d ^ 3 * c3 + d ^ 4 * c4 + 6 * d ^ 5 * x + d ^ 6 := by
    simp only [eval_polyL, c1, c2, c3, c4]; ring
  have hx2_sq : 4 ≤ x ^ 2 := by nlinarith
  have hc1 : 0 < c1 := by
    have hid : c1 = (2 * x ^ 2 - 5) * x ^ 3 - x ^ 2 - 3 / 2 * x + 3 / 2 +
        (4 * x ^ 3 - 5 * x + 1) * t := by dsimp [c1]; rw [hm_eq]; ring
    nlinarith [show 8 ≤ x ^ 3 by nlinarith, show 2 * x ^ 2 ≤ x ^ 3 by nlinarith]
  have hc2 : 0 ≤ c2 := by
    have hid : c2 = 9 * (x ^ 2) ^ 2 - 25 / 2 * x ^ 2 - 3 / 4 + (6 * x ^ 2 - 5 / 2) * t := by
      dsimp [c2]; rw [hm_eq]; ring
    rw [hid]; nlinarith
  have hc3 : 0 ≤ c3 := by
    have hid : c3 = x * (16 * x ^ 2 - 10 + 4 * t) := by dsimp [c3]; rw [hm_eq]; ring
    rw [hid]; nlinarith
  have hc4 : 0 ≤ c4 := by
    have hid : c4 = 14 * x ^ 2 - 5 / 2 + t := by dsimp [c4]; rw [hm_eq]; ring
    rw [hid]; nlinarith
  rw [(add_sub_cancel x y).symm]
  have hpos : 0 < (polyL m).eval (x + d) - (polyL m).eval x := by
    rw [htaylor]
    linarith [mul_pos hd hc1, mul_nonneg (sq_nonneg d) hc2, mul_nonneg (pow_nonneg hd.le 3) hc3,
      mul_nonneg (pow_nonneg hd.le 4) hc4, show 0 ≤ 6 * d ^ 5 * x by positivity,
      pow_nonneg hd.le 6]
  linarith

/-- Equitable quotient polynomial $F_4(x)$ for the candidate graph $G_4$. -/
noncomputable def polyF4 (m : ℕ) : ℝ[X] :=
  Polynomial.X ^ 6 - Polynomial.C (m : ℝ) * Polynomial.X ^ 4 +
    Polynomial.C (7 * (m : ℝ) / 2 - 14) * Polynomial.X ^ 2 +
    Polynomial.C (6 - (m : ℝ)) * Polynomial.X + Polynomial.C (9 - 3 * (m : ℝ) / 2)

theorem polyF4_def (m : ℕ) : polyF4 m = Polynomial.X ^ 6 - Polynomial.C (m : ℝ) * Polynomial.X ^ 4 +
    Polynomial.C (7 * (m : ℝ) / 2 - 14) * Polynomial.X ^ 2 +
    Polynomial.C (6 - (m : ℝ)) * Polynomial.X + Polynomial.C (9 - 3 * (m : ℝ) / 2) := by rfl

@[simp] theorem eval_polyF4 (m : ℕ) (x : ℝ) : (polyF4 m).eval x = x ^ 6 - (m : ℝ) * x ^ 4 +
    (7 * (m : ℝ) / 2 - 14) * x ^ 2 + (6 - (m : ℝ)) * x + 9 - 3 * (m : ℝ) / 2 := by
  simp [polyF4_def]; ring

/-- For even `m ≥ 8`, `polyF4 m` vanishes at `(graphG4 m).adjSpectralRadius`. -/
theorem eval_polyF4_adjSpectralRadius_graphG4 {m : ℕ} (hm_even : Even m) (hm : 8 ≤ m) :
    (polyF4 m).eval (graphG4 m).adjSpectralRadius = 0 := by
  have hann := (isSkTwoPendant_graphG4 m).poly_adjSpectralRadius (by omega)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hann; obtain ⟨k, hk⟩ := hm_even
  have hb_nat : 2 * ((m - 4) / 2) + 4 = m := by omega
  have hb_real : (((m - 4) / 2 : ℕ) : ℝ) = ((m : ℝ) - 4) / 2 := by
    have hcast : (2 : ℝ) * (((m - 4) / 2 : ℕ) : ℝ) + 4 = (m : ℝ) := by exact_mod_cast hb_nat
    linarith
  rw [eval_polyF4]; rw [hb_real] at hann; linarith

/-- Equitable quotient polynomial $F_6(x)$ for the candidate graph $G_6$. -/
noncomputable def polyF6 (m : ℕ) : ℝ[X] :=
  Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.C (2 - (m : ℝ)) * Polynomial.X ^ 2 +
    Polynomial.C ((m : ℝ) - 3) * Polynomial.X + Polynomial.C ((3 * (m : ℝ) - 9) / 5)

theorem polyF6_def (m : ℕ) : polyF6 m = Polynomial.X ^ 4 - Polynomial.X ^ 3 +
    Polynomial.C (2 - (m : ℝ)) * Polynomial.X ^ 2 +
    Polynomial.C ((m : ℝ) - 3) * Polynomial.X + Polynomial.C ((3 * (m : ℝ) - 9) / 5) := by rfl

@[simp] theorem eval_polyF6 (m : ℕ) (x : ℝ) : (polyF6 m).eval x =
    x ^ 4 - x ^ 3 + (2 - (m : ℝ)) * x ^ 2 + ((m : ℝ) - 3) * x + (3 * (m : ℝ) - 9) / 5 := by
  simp [polyF6_def]

/-- For `8 ≤ m` with `m % 5 = 3`, `polyF6 m` vanishes at `(graphG6 m).adjSpectralRadius`. -/
theorem eval_polyF6_adjSpectralRadius_graphG6 {m : ℕ} (hmod : m % 5 = 3) (hm : 8 ≤ m) :
    (polyF6 m).eval (graphG6 m).adjSpectralRadius = 0 := by
  have hann := (isC5BlowupJoin_graphG6 m).poly_adjSpectralRadius (by omega)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hann
  have hk_nat : 5 * ((m - 3) / 5) + 3 = m := by omega
  have hk_real : (((m - 3) / 5 : ℕ) : ℝ) = ((m : ℝ) - 3) / 5 := by
    have hcast : (5 : ℝ) * (((m - 3) / 5 : ℕ) : ℝ) + 3 = (m : ℝ) := by exact_mod_cast hk_nat
    linarith
  rw [eval_polyF6]; rw [hk_real] at hann; linarith

end Papers.arxiv_2304_00716
