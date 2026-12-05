module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peisheng Yu, "On a specific problem of
   partition of graph", arXiv:2308.07349 (v1, 2023-08-14), https://arxiv.org/abs/2308.07349.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2308_07349.Defs
public import Papers.arxiv_2308_07349.Refinement

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_07349.Examples
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Counterexamples for Statement Discrepancies (`arXiv:2308.07349`)

This module formalizes compiling counterexamples on genuine `SimpleGraph` and `Finset`
types for the three statement discrepancies found in `main.tex`
(`arXiv:2308.07349` `v1`) and documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2308_07349.erratum_missing_degree_bound_disconnected`: disconnected `K_2 ⊔ K_2`
  on `Fin 4` (every vertex of `G` has degree `1`, every block in `𝒜` is `K_2` or `E_2`, hence
  `1/2`-small), violating Eq. (1), Eq. (5), and Eq. (20) when `blockDegree 𝒜 v ≤ G.degree v` is
  omitted.
- `Papers.arxiv_2308_07349.erratum_missing_degree_bound_connected`: connected 12-vertex graph
  (`K_{3,3}` and `K_{3,3}` joined by a single bridge edge) with a `2`-partition into `1/2`-small
  induced subgraphs (`K_{3,3}`, `K_2`, `E_2`), violating Eq. (1), Eq. (5), and Eq. (20) when
  `blockDegree 𝒜 v ≤ G.degree v` is omitted.
- `Papers.arxiv_2308_07349.erratum_missing_c_lt_one`: `K_4` partitioned into `{Finset.univ}`
  (`r(v) = 1 ≤ 3`, no isolated subgraphs, connected) is `c`-small for all `c ≥ 3/4`; at `c = 1`
  the bound coefficient `λ(1) = 0` is not positive (contrary to line 40) and `c^2 / (4(1-c))`
  divides by zero, and at `c = 10` the literal Eq. (18)/(20) bound fails (`92/11 > 4`).
- `Papers.arxiv_2308_07349.erratum_eq17_missing_denominator_square`: explicit witness
  `c = 1/2, e = 1, n = 1, p = 1/4` showing the literal right-hand side of Eq. (17) (`-14/11`)
  differs from the actual derivative (`-224/121`).

## Source correspondence

- `main.tex`:
  - Section 1 (lines 30, 33–40), Section 2 Eq. (5) (line 65) and Eq. (15) (line 104), and
    Section 3.2 Eq. (17)–(20) (lines 125–142).
-/

public section

namespace Papers.arxiv_2308_07349

open Finset Matrix SimpleGraph

/-! ### Helper Lemmas for Counterexample Construction -/

private lemma isCSmall_bot {V : Type*} {c : ℝ} (hc : 0 < c) :
    IsCSmall (⊥ : SimpleGraph V) c := by
  rw [isCSmall_def]
  refine ⟨hc, ?_⟩
  rw [adjMatrix_bot, sub_zero]
  have hmat : c • AssociationScheme.allOnes V ℝ = Matrix.of (fun _ _ : V => c) := by
    ext; simp
  rw [hmat]
  exact TauCeti.posSemidef_const_of_nonneg hc.le

private lemma isCSmall_top_half {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V ≤ 2) :
    IsCSmall (⊤ : SimpleGraph V) (1 / 2) := by
  rw [isCSmall_iff_forall]
  refine ⟨by norm_num, fun x => ?_⟩
  have hquad :
      (∑ i : V, ∑ j : V, if (⊤ : SimpleGraph V).Adj i j then x i * x j else 0) =
        (∑ i : V, x i) ^ 2 - ∑ i : V, x i ^ 2 := by
    have hsep : ∀ i : V,
        (∑ j : V, if i ≠ j then x i * x j else 0) =
          x i * (∑ j : V, x j) - x i ^ 2 := by
      intro i
      have hterm : ∀ j : V,
          x i * x j = (if i = j then x i * x j else 0) + (if i ≠ j then x i * x j else 0) := by
        intro j
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left_iff.mpr (fun h => False.elim (h rfl)),
            ite_eq_right_iff.mpr (fun h => False.elim (h rfl)), add_zero]
        · rw [ite_eq_right_iff.mpr (fun h => False.elim (hij h)), zero_add,
            ite_eq_left_iff.mpr (fun h => False.elim (h hij))]
      have hsum :
          ∑ j : V, x i * x j =
            x i ^ 2 + ∑ j : V, if i ≠ j then x i * x j else 0 := by
        rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_ite_eq Finset.univ i (fun j => x i * x j),
          ite_eq_left_iff.mpr (fun h => False.elim (h (Finset.mem_univ i))), sq]
      rw [← Finset.mul_sum] at hsum
      linarith
    have hsplit :
        (∑ i : V, ∑ j : V, if (⊤ : SimpleGraph V).Adj i j then x i * x j else 0) =
          ∑ i : V, (x i * (∑ j : V, x j) - x i ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [top_adj] using hsep i
    rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
  rw [hquad]
  have hsum2 : (∑ i : V, x i) ^ 2 ≤ 2 * ∑ i : V, x i ^ 2 := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := x)
    have hcardR : (#(Finset.univ : Finset V) : ℝ) ≤ 2 := by
      simpa using (Nat.cast_le.mpr hcard : (Fintype.card V : ℝ) ≤ 2)
    have hnonneg : 0 ≤ ∑ i : V, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
    exact hsq.trans (mul_le_mul_of_nonneg_right hcardR hnonneg)
  linarith

private lemma isCSmall_of_card_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : Fintype.card V ≤ 2) :
    IsCSmall G (1 / 2) := by
  classical
  rcases Nat.le_succ_iff.mp hcard with hle1 | h2
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
    have hiso : G ≃g (⊥ : SimpleGraph V) :=
      { Equiv.refl V with
        map_rel_iff' := by
          intro a b
          simp [Subsingleton.elim a b] }
    exact (isCSmall_congr hiso (1 / 2)).mpr (isCSmall_bot (by norm_num))
  · have hn : ∃ u v : V, u ≠ v ∧ ∀ w : V, w = u ∨ w = v := by
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, v, huv⟩ := exists_pair_ne V
      refine ⟨u, v, huv, fun w => ?_⟩
      by_contra! hne
      have hsub : ({u, v, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne.2.symm]
        · simp [huv, hne.1.symm]
      have hle := Finset.card_le_univ ({u, v, w} : Finset V)
      rw [hsub, h2] at hle
      omega
    obtain ⟨u, v, huv, hall⟩ := hn
    by_cases hadj : G.Adj u v
    · have hiso : G ≃g (⊤ : SimpleGraph V) :=
        { Equiv.refl V with
          map_rel_iff' := by
            intro a b
            rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
            · simp
            · simp [huv, hadj]
            · simp [huv.symm, hadj.symm]
            · simp }
      exact (isCSmall_congr hiso (1 / 2)).mpr (isCSmall_top_half hcard)
    · have hiso : G ≃g (⊥ : SimpleGraph V) :=
        { Equiv.refl V with
          map_rel_iff' := by
            intro a b
            simp only [Equiv.refl_apply, bot_adj, false_iff]
            rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
            · exact G.irrefl
            · exact hadj
            · exact fun h => hadj h.symm
            · exact G.irrefl }
      exact (isCSmall_congr hiso (1 / 2)).mpr (isCSmall_bot (by norm_num))

/-! ### Erratum 1: Missing Degree / Non-Isolation Hypothesis `r(v) ≤ G.degree v` -/

/-- Counterexample graph on `Fin 4`: `K_2 ⊔ K_2` with edges `{0, 1}` and `{2, 3}`. -/
@[expose] def disconnPairGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := by
    refine ⟨fun u v h => ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  loopless := by
    refine ⟨fun u h => ?_⟩
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)

/-- Decidable adjacency instance for `disconnPairGraph`. -/
instance instDecidableRelAdjDisconnPairGraph :
    DecidableRel disconnPairGraph.Adj := fun u v =>
  inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))

/-- Complete `2`-partition of `Fin 4` into all `6` pairs `{u, v}` (`|A| = 2`). -/
@[expose] def allPairsFin4 : Finset (Finset (Fin 4)) :=
  ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} :
    Finset (Finset (Fin 4)))

/-- **Erratum 1 (disconnected counterexample)**: `disconnPairGraph` on `Fin 4` has no isolated
vertices (`∀ v, G.degree v = 1`), `allPairsFin4` is a valid `2`-partition of `Fin 4`, every
induced subgraph `G[A]` (`A ∈ allPairsFin4`) is `(1 / 2)`-small (with `0 < 1/2 < 1`), yet for
`S = {0, 1}` we have `e(S, Sᶜ) = 0` while `e(S) = e(Sᶜ) = 1`, refuting the literal Eq. (1),
Eq. (5), and Eq. (20) statements when `r(v) ≤ G.degree v` is omitted. -/
theorem erratum_missing_degree_bound_disconnected :
    (∀ v : Fin 4, 0 < disconnPairGraph.degree v) ∧
      IsTwoPartition allPairsFin4 ∧
      (∀ A ∈ allPairsFin4, IsCSmall (disconnPairGraph.induce (A : Set (Fin 4))) (1 / 2)) ∧
      let S : Finset (Fin 4) := {0, 1}
      disconnPairGraph.edgeCutCount S = 0 ∧
        TauCeti.inducedEdgeCount disconnPairGraph S = 1 ∧
        TauCeti.inducedEdgeCount disconnPairGraph Sᶜ = 1 ∧
        (disconnPairGraph.edgeCutCount S : ℝ) <
          lambdaFactor (1 / 2) *
            min (TauCeti.inducedEdgeCount disconnPairGraph S : ℝ)
              (TauCeti.inducedEdgeCount disconnPairGraph Sᶜ : ℝ) ∧
        (disconnPairGraph.edgeCutCount S : ℝ) <
          (if (1 / 2 : ℝ) ^ 2 / (4 * (1 - 1 / 2)) * Fintype.card (Fin 4) <
              min (TauCeti.inducedEdgeCount disconnPairGraph S : ℝ)
                (TauCeti.inducedEdgeCount disconnPairGraph Sᶜ : ℝ)
            then lambdaFactor (1 / 2) *
              min (TauCeti.inducedEdgeCount disconnPairGraph S : ℝ)
                (TauCeti.inducedEdgeCount disconnPairGraph Sᶜ : ℝ) +
                (1 / 2) / 4 * Fintype.card (Fin 4)
            else 2 * (1 - 1 / 2) / (1 / 2) *
              min (TauCeti.inducedEdgeCount disconnPairGraph S : ℝ)
                (TauCeti.inducedEdgeCount disconnPairGraph Sᶜ : ℝ)) ∧
        ∃ x : Fin 4 → ℝ,
          (1 / 2 : ℝ) * ∑ v : Fin 4, (disconnPairGraph.degree v : ℝ) * x v ^ 2 +
              (1 / 2 : ℝ) * ∑ u : Fin 4, ∑ v : Fin 4, (if u ≠ v then x u * x v else 0) <
            x ⬝ᵥ (disconnPairGraph.adjMatrix ℝ *ᵥ x) := by
  have hdeg : ∀ v : Fin 4, 0 < disconnPairGraph.degree v := by
    intro v
    fin_cases v <;> decide
  have hpart : IsTwoPartition allPairsFin4 := by
    constructor
    · exact by decide
    · have huniq : ∀ u v : Fin 4, u ≠ v →
          #(allPairsFin4.filter fun A => u ∈ A ∧ v ∈ A) = 1 := by decide
      intro u v huv
      obtain ⟨A, hA⟩ := Finset.card_eq_one.mp (huniq u v huv)
      have hsing := Finset.eq_singleton_iff_unique_mem.mp hA
      exact ⟨A, Finset.mem_filter.mp hsing.1, fun B hB => hsing.2 B (Finset.mem_filter.mpr hB)⟩
  have hcsmall : ∀ A ∈ allPairsFin4,
      IsCSmall (disconnPairGraph.induce (A : Set (Fin 4))) (1 / 2) := by
    intro A hA
    apply isCSmall_of_card_le_two
    have hle : #A ≤ 2 := by
      simp only [allPairsFin4, mem_insert, mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simpa [Fintype.card_coe] using hle
  refine ⟨hdeg, hpart, hcsmall, ?_⟩
  let S : Finset (Fin 4) := {0, 1}
  have hcut : disconnPairGraph.edgeCutCount S = 0 := by
    rw [edgeCutCount_eq_card_filter]; decide
  have heS : TauCeti.inducedEdgeCount disconnPairGraph S = 1 := by
    have h2 : 2 * TauCeti.inducedEdgeCount disconnPairGraph S = 2 := by
      rw [TauCeti.two_mul_inducedEdgeCount]
      decide
    omega
  have heSc : TauCeti.inducedEdgeCount disconnPairGraph Sᶜ = 1 := by
    have h2 : 2 * TauCeti.inducedEdgeCount disconnPairGraph Sᶜ = 2 := by
      rw [TauCeti.two_mul_inducedEdgeCount]
      decide
    omega
  refine ⟨hcut, heS, heSc, ?_, ?_, ?_⟩
  · rw [hcut, heS, heSc, lambdaFactor_def]
    norm_num
  · rw [hcut, heS, heSc, lambdaFactor_def]
    norm_num
  · refine ⟨![1, 1, -1, -1], ?_⟩
    have hd : ∀ v : Fin 4, disconnPairGraph.degree v = 1 := fun v => by fin_cases v <;> decide
    have hquad :
        ![(1 : ℝ), 1, -1, -1] ⬝ᵥ (disconnPairGraph.adjMatrix ℝ *ᵥ ![1, 1, -1, -1]) = 4 := by
      rw [dotProduct_mulVec_adjMatrix]
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num [disconnPairGraph]
    rw [hquad]
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hd]
    norm_num

/-- Connected 12-vertex counterexample graph: two `K_{3,3}` components (`0..5` and `6..11`)
joined by a single bridge edge `0 ~ 6`. -/
@[expose] def bridgeBiCliqueGraph : SimpleGraph (Fin 12) where
  Adj u v :=
    (u.1 < 3 ∧ 3 ≤ v.1 ∧ v.1 < 6) ∨
    (3 ≤ u.1 ∧ u.1 < 6 ∧ v.1 < 3) ∨
    (6 ≤ u.1 ∧ u.1 < 9 ∧ 9 ≤ v.1) ∨
    (9 ≤ u.1 ∧ 6 ≤ v.1 ∧ v.1 < 9) ∨
    (u = 0 ∧ v = 6) ∨ (u = 6 ∧ v = 0)
  symm := by
    refine ⟨fun u v h => ?_⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ <;> tauto
  loopless := by
    refine ⟨fun u h => ?_⟩
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, _, h3⟩ | ⟨h1, h2, _⟩ | ⟨h1, _, h3⟩ | ⟨rfl, h⟩ |
        ⟨rfl, h⟩
    · omega
    · omega
    · omega
    · omega
    · exact absurd h (by decide)
    · exact absurd h (by decide)

/-- Decidable adjacency instance for `bridgeBiCliqueGraph`. -/
instance instDecidableRelAdjBridgeBiCliqueGraph :
    DecidableRel bridgeBiCliqueGraph.Adj := fun u v =>
  inferInstanceAs (Decidable
    ((u.1 < 3 ∧ 3 ≤ v.1 ∧ v.1 < 6) ∨
    (3 ≤ u.1 ∧ u.1 < 6 ∧ v.1 < 3) ∨
    (6 ≤ u.1 ∧ u.1 < 9 ∧ 9 ≤ v.1) ∨
    (9 ≤ u.1 ∧ 6 ≤ v.1 ∧ v.1 < 9) ∨
    (u = 0 ∧ v = 6) ∨ (u = 6 ∧ v = 0)))

/-- First 6-vertex half `{0, ..., 5}` of `bridgeBiCliqueGraph`. -/
@[expose] def blockA1 : Finset (Fin 12) := Finset.univ.filter fun i => i.1 < 6

/-- Second 6-vertex half `{6, ..., 11}` of `bridgeBiCliqueGraph`. -/
@[expose] def blockA2 : Finset (Fin 12) := Finset.univ.filter fun i => 6 ≤ i.1

/-- `2`-partition of `Fin 12` consisting of the two 6-vertex blocks `{0..5}`, `{6..11}`,
together with all `36` cross-pairs `{u, v}` (`u < 6`, `6 ≤ v`). -/
@[expose] def bridgeTwoPartition : Finset (Finset (Fin 12)) :=
  insert blockA1 (insert blockA2
    ((blockA1 ×ˢ blockA2).image fun p : Fin 12 × Fin 12 => ({p.1, p.2} : Finset (Fin 12))))

/-- **Erratum 1 (connected counterexample)**: `bridgeBiCliqueGraph` on `Fin 12` is connected,
`bridgeTwoPartition` is a valid `2`-partition of `Fin 12`, every induced subgraph `G[A]`
(`A ∈ bridgeTwoPartition`) is `(1 / 2)`-small (`G[A]` is `K_{3,3}`, `K_2`, or `E_2`), yet for
`S = {0..5}` we have `e(S, Sᶜ) = 1` while `e(S) = e(Sᶜ) = 9`, so
`1 = e(S, Sᶜ) < λ(1/2) * min(e(S), e(Sᶜ)) = (2/3) * 9 = 6` (and `< 6 + 3/2 = 15/2` in Eq. (20)),
and Eq. (5) also fails on `x = (1 on {0..5}, -1 on {6..11})` (`13 < 34`).
This proves that even connectedness of `G` and absence of isolated vertices in `G` do not rescue
Eq. (1), Eq. (5), or Eq. (20) without `blockDegree 𝒜 v ≤ G.degree v`. -/
theorem erratum_missing_degree_bound_connected :
    bridgeBiCliqueGraph.Connected ∧
      IsTwoPartition bridgeTwoPartition ∧
      (∀ A ∈ bridgeTwoPartition,
        IsCSmall (bridgeBiCliqueGraph.induce (A : Set (Fin 12))) (1 / 2)) ∧
      let S : Finset (Fin 12) := blockA1
      bridgeBiCliqueGraph.edgeCutCount S = 1 ∧
        TauCeti.inducedEdgeCount bridgeBiCliqueGraph S = 9 ∧
        TauCeti.inducedEdgeCount bridgeBiCliqueGraph Sᶜ = 9 ∧
        (bridgeBiCliqueGraph.edgeCutCount S : ℝ) <
          lambdaFactor (1 / 2) *
            min (TauCeti.inducedEdgeCount bridgeBiCliqueGraph S : ℝ)
              (TauCeti.inducedEdgeCount bridgeBiCliqueGraph Sᶜ : ℝ) ∧
        (bridgeBiCliqueGraph.edgeCutCount S : ℝ) <
          (if (1 / 2 : ℝ) ^ 2 / (4 * (1 - 1 / 2)) * Fintype.card (Fin 12) <
              min (TauCeti.inducedEdgeCount bridgeBiCliqueGraph S : ℝ)
                (TauCeti.inducedEdgeCount bridgeBiCliqueGraph Sᶜ : ℝ)
            then lambdaFactor (1 / 2) *
              min (TauCeti.inducedEdgeCount bridgeBiCliqueGraph S : ℝ)
                (TauCeti.inducedEdgeCount bridgeBiCliqueGraph Sᶜ : ℝ) +
                (1 / 2) / 4 * Fintype.card (Fin 12)
            else 2 * (1 - 1 / 2) / (1 / 2) *
              min (TauCeti.inducedEdgeCount bridgeBiCliqueGraph S : ℝ)
                (TauCeti.inducedEdgeCount bridgeBiCliqueGraph Sᶜ : ℝ)) ∧
        ∃ x : Fin 12 → ℝ,
          (1 / 2 : ℝ) * ∑ v : Fin 12, (bridgeBiCliqueGraph.degree v : ℝ) * x v ^ 2 +
              (1 / 2 : ℝ) * ∑ u : Fin 12, ∑ v : Fin 12, (if u ≠ v then x u * x v else 0) <
            x ⬝ᵥ (bridgeBiCliqueGraph.adjMatrix ℝ *ᵥ x) := by
  have hconn : bridgeBiCliqueGraph.Connected := by
    refine { preconnected := fun u v => ?_, nonempty := ⟨0⟩ }
    have hreach0 : ∀ w : Fin 12, bridgeBiCliqueGraph.Reachable 0 w := by
      intro w
      have h03 : bridgeBiCliqueGraph.Adj 0 3 := by decide
      have h06 : bridgeBiCliqueGraph.Adj 0 6 := by decide
      have h69 : bridgeBiCliqueGraph.Adj 6 9 := by decide
      fin_cases w
      · exact Reachable.refl _
      · exact (Adj.reachable h03).trans (Adj.reachable (by decide))
      · exact (Adj.reachable h03).trans (Adj.reachable (by decide))
      · exact Adj.reachable h03
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact Adj.reachable h06
      · exact (Adj.reachable h06).trans ((Adj.reachable h69).trans (Adj.reachable (by decide)))
      · exact (Adj.reachable h06).trans ((Adj.reachable h69).trans (Adj.reachable (by decide)))
      · exact (Adj.reachable h06).trans (Adj.reachable h69)
      · exact (Adj.reachable h06).trans (Adj.reachable (by decide))
      · exact (Adj.reachable h06).trans (Adj.reachable (by decide))
    exact (hreach0 u).symm.trans (hreach0 v)
  have hpart : IsTwoPartition bridgeTwoPartition := by
    constructor
    · intro A hA
      simp only [bridgeTwoPartition, mem_insert, mem_image, mem_product] at hA
      rcases hA with rfl | rfl | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      · decide
      · decide
      · have hab : a ≠ b := by
          simp only [blockA1, blockA2, mem_filter, mem_univ, true_and] at ha hb
          omega
        rw [Finset.card_pair hab]
    · intro u v huv
      by_cases hu : u.1 < 6 <;> by_cases hv : v.1 < 6
      · refine ⟨blockA1, ?_, ?_⟩
        · simp [bridgeTwoPartition, blockA1, hu, hv]
        · rintro A ⟨hA, huA, hvA⟩
          simp only [bridgeTwoPartition, mem_insert, mem_image, mem_product] at hA
          rcases hA with rfl | rfl | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
          · rfl
          · simp only [blockA2, mem_filter, mem_univ, true_and] at huA; omega
          · simp only [blockA1, blockA2, mem_filter, mem_univ, true_and] at ha hb
            simp only [mem_insert, mem_singleton] at huA hvA
            omega
      · have hv' : 6 ≤ v.1 := by omega
        refine ⟨{u, v}, ?_, ?_⟩
        · refine ⟨?_, mem_insert_self u {v}, by simp⟩
          simp only [bridgeTwoPartition, mem_insert, mem_image, mem_product]
          right; right
          refine ⟨(u, v), ⟨?_, ?_⟩, rfl⟩ <;> simp [blockA1, blockA2, hu, hv']
        · rintro A ⟨hA, huA, hvA⟩
          simp only [bridgeTwoPartition, mem_insert, mem_image, mem_product] at hA
          rcases hA with rfl | rfl | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
          · simp only [blockA1, mem_filter, mem_univ, true_and] at hvA; omega
          · simp only [blockA2, mem_filter, mem_univ, true_and] at huA; omega
          · simp only [blockA1, blockA2, mem_filter, mem_univ, true_and] at ha hb
            simp only [mem_insert, mem_singleton] at huA hvA
            rcases huA with rfl | rfl <;> rcases hvA with rfl | rfl <;>
              first | rfl | (exact absurd rfl huv) | omega
      · have hu' : 6 ≤ u.1 := by omega
        refine ⟨{v, u}, ?_, ?_⟩
        · refine ⟨?_, by simp, mem_insert_self v {u}⟩
          simp only [bridgeTwoPartition, mem_insert, mem_image, mem_product]
          right; right
          refine ⟨(v, u), ⟨?_, ?_⟩, rfl⟩ <;> simp [blockA1, blockA2, hu', hv]
        · rintro A ⟨hA, huA, hvA⟩
          simp only [bridgeTwoPartition, mem_insert, mem_image, mem_product] at hA
          rcases hA with rfl | rfl | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
          · simp only [blockA1, mem_filter, mem_univ, true_and] at huA; omega
          · simp only [blockA2, mem_filter, mem_univ, true_and] at hvA; omega
          · simp only [blockA1, blockA2, mem_filter, mem_univ, true_and] at ha hb
            simp only [mem_insert, mem_singleton] at huA hvA
            rcases huA with rfl | rfl <;> rcases hvA with rfl | rfl
            · exfalso; omega
            · rw [Finset.pair_comm]
            · rfl
            · exfalso; omega
      · have hu' : 6 ≤ u.1 := by omega
        have hv' : 6 ≤ v.1 := by omega
        refine ⟨blockA2, ?_, ?_⟩
        · simp [bridgeTwoPartition, blockA2, hu', hv']
        · rintro A ⟨hA, huA, hvA⟩
          simp only [bridgeTwoPartition, mem_insert, mem_image, mem_product] at hA
          rcases hA with rfl | rfl | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
          · simp only [blockA1, mem_filter, mem_univ, true_and] at huA; omega
          · rfl
          · simp only [blockA1, blockA2, mem_filter, mem_univ, true_and] at ha hb
            simp only [mem_insert, mem_singleton] at huA hvA
            omega
  have hcsmall : ∀ A ∈ bridgeTwoPartition,
      IsCSmall (bridgeBiCliqueGraph.induce (A : Set (Fin 12))) (1 / 2) := by
    intro A hA
    simp only [bridgeTwoPartition, mem_insert, mem_image, mem_product] at hA
    rcases hA with rfl | rfl | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    · refine isCSmall_of_completeBipartite _
        (I := {x | x.1.1 < 3}) (J := {x | 3 ≤ x.1.1}) ?_ ?_ ?_
      · constructor
        · rw [Set.disjoint_left]
          intro x hx1 hx2
          change x.1.1 < 3 at hx1
          change 3 ≤ x.1.1 at hx2
          omega
        · intro x y hxy
          rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
          simp only [induce_adj, bridgeBiCliqueGraph, Set.mem_ofPred_eq] at hxy ⊢
          simp only [mem_coe, blockA1, mem_filter, mem_univ, true_and] at hx hy
          omega
      · intro x hx y hy
        rcases x with ⟨x, hxA⟩; rcases y with ⟨y, hyA⟩
        simp only [Set.mem_ofPred_eq] at hx hy
        simp only [mem_coe, blockA1, mem_filter, mem_univ, true_and] at hxA hyA
        simp only [induce_adj, bridgeBiCliqueGraph]
        omega
      · ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
    · refine isCSmall_of_completeBipartite _
        (I := {x | x.1.1 < 9}) (J := {x | 9 ≤ x.1.1}) ?_ ?_ ?_
      · constructor
        · rw [Set.disjoint_left]
          intro x hx1 hx2
          change x.1.1 < 9 at hx1
          change 9 ≤ x.1.1 at hx2
          omega
        · intro x y hxy
          rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
          simp only [induce_adj, bridgeBiCliqueGraph, Set.mem_ofPred_eq] at hxy ⊢
          simp only [mem_coe, blockA2, mem_filter, mem_univ, true_and] at hx hy
          omega
      · intro x hx y hy
        rcases x with ⟨x, hxA⟩; rcases y with ⟨y, hyA⟩
        simp only [Set.mem_ofPred_eq] at hx hy
        simp only [mem_coe, blockA2, mem_filter, mem_univ, true_and] at hxA hyA
        simp only [induce_adj, bridgeBiCliqueGraph]
        omega
      · ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
    · apply isCSmall_of_card_le_two
      simpa [Fintype.card_coe] using Finset.card_le_two
  refine ⟨hconn, hpart, hcsmall, ?_⟩
  have hcut : bridgeBiCliqueGraph.edgeCutCount blockA1 = 1 := by
    rw [edgeCutCount_eq_card_filter]; decide
  have he1 : TauCeti.inducedEdgeCount bridgeBiCliqueGraph blockA1 = 9 := by
    have h2 : 2 * TauCeti.inducedEdgeCount bridgeBiCliqueGraph blockA1 = 18 := by
      rw [TauCeti.two_mul_inducedEdgeCount]
      decide
    omega
  have he2 : TauCeti.inducedEdgeCount bridgeBiCliqueGraph blockA1ᶜ = 9 := by
    have h2 : 2 * TauCeti.inducedEdgeCount bridgeBiCliqueGraph blockA1ᶜ = 18 := by
      rw [TauCeti.two_mul_inducedEdgeCount]
      decide
    omega
  refine ⟨hcut, he1, he2, ?_, ?_, ?_⟩
  · rw [hcut, he1, he2, lambdaFactor_def]
    norm_num
  · rw [hcut, he1, he2, lambdaFactor_def]
    norm_num
  · let xi : Fin 12 → ℤ := fun v => if v.1 < 6 then 1 else -1
    let x : Fin 12 → ℝ := fun v => (xi v : ℝ)
    refine ⟨x, ?_⟩
    have hdsum : ∑ v : Fin 12, (bridgeBiCliqueGraph.degree v : ℝ) * x v ^ 2 = 38 := by
      have hxsq : ∀ v : Fin 12, x v ^ 2 = 1 := by
        intro v
        dsimp [x, xi]
        split_ifs <;> norm_num
      simp_rw [hxsq, mul_one]
      have hnat : ∑ v : Fin 12, bridgeBiCliqueGraph.degree v = 38 := by decide
      exact_mod_cast hnat
    have hoff : (∑ u : Fin 12, ∑ v : Fin 12, if u ≠ v then x u * x v else 0) = -12 := by
      have htot : (∑ u : Fin 12, ∑ v : Fin 12, x u * x v) = 0 := by
        have hsumxi : ∑ v : Fin 12, xi v = 0 := by decide
        have hsumx : ∑ v : Fin 12, x v = 0 := by
          dsimp [x]
          rw [← Int.cast_sum, hsumxi, Int.cast_zero]
        simp_rw [← Finset.mul_sum, hsumx, mul_zero, Finset.sum_const_zero]
      have hsep : (∑ u : Fin 12, ∑ v : Fin 12, x u * x v) =
          (∑ u : Fin 12, x u ^ 2) +
            ∑ u : Fin 12, ∑ v : Fin 12, if u ≠ v then x u * x v else 0 := by
        have h1 : ∀ u : Fin 12, (∑ v : Fin 12, x u * x v) =
            x u ^ 2 + ∑ v : Fin 12, if u ≠ v then x u * x v else 0 := by
          intro u
          have hterm : ∀ v : Fin 12,
              x u * x v = (if u = v then x u * x v else 0) + (if u ≠ v then x u * x v else 0) := by
            intro v
            by_cases huv : u = v <;> simp [huv]
          rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_ite_eq Finset.univ u (fun v => x u * x v),
            ite_eq_left_iff.mpr (fun h => False.elim (h (Finset.mem_univ u))), sq]
        simp_rw [h1, Finset.sum_add_distrib]
      have hxsqsum : ∑ u : Fin 12, x u ^ 2 = 12 := by
        have hxsq : ∀ u : Fin 12, x u ^ 2 = 1 := fun u => by dsimp [x, xi]; split_ifs <;> norm_num
        simp [hxsq]
      linarith
    have hquad : x ⬝ᵥ (bridgeBiCliqueGraph.adjMatrix ℝ *ᵥ x) = 34 := by
      rw [dotProduct_mulVec_adjMatrix]
      have hquad_int :
          (∑ u : Fin 12, ∑ v : Fin 12, if bridgeBiCliqueGraph.Adj u v then xi u * xi v else 0) =
            34 := by
        decide
      have hcast :
          (∑ u : Fin 12, ∑ v : Fin 12, if bridgeBiCliqueGraph.Adj u v then x u * x v else 0) =
            ((∑ u : Fin 12, ∑ v : Fin 12,
                if bridgeBiCliqueGraph.Adj u v then xi u * xi v else 0 : ℤ) : ℝ) := by
        push_cast [x]
        rfl
      rw [hcast, hquad_int]
      norm_num
    rw [hdsum, hoff, hquad]
    norm_num

/-! ### Erratum 2: Missing Upper Bound `c < 1` -/

/-- Single-block `2`-partition `{Finset.univ}` of `Fin 4`. -/
@[expose] def wholeBlockFin4 : Finset (Finset (Fin 4)) := {Finset.univ}

/-- **Erratum 2 (missing `c < 1`)**: `K_4 = (⊤ : SimpleGraph (Fin 4))` with the single-block
`2`-partition `{Finset.univ}` is connected, satisfies `r(v) = 1 ≤ 3 = G.degree v` and
`NoIsolatedSubgraphs`, and `G[Finset.univ] ≃g K_4` is `c`-small for all `c ≥ 3/4` (in particular
for `c = 1` and `c = 10`). Yet:
1. at `c = 1`, `λ(1) = 0` is not strictly positive (contrary to Section 1 line 40);
2. at `c = 10`, with `S = {0, 1}`, Case 1 holds (`1 > 10^2 / (4 * (-9)) * 4 = -100/9`), and
   the literal Eq. (18)/(20) bound evaluates to `92/11 > 4 = e(S, Sᶜ)`. -/
theorem erratum_missing_c_lt_one :
    (⊤ : SimpleGraph (Fin 4)).Connected ∧
      IsTwoPartition wholeBlockFin4 ∧
      IsTwoPartition.NoIsolatedSubgraphs (⊤ : SimpleGraph (Fin 4)) wholeBlockFin4 ∧
      (∀ v : Fin 4, blockDegree wholeBlockFin4 v ≤ (⊤ : SimpleGraph (Fin 4)).degree v) ∧
      IsCSmall ((⊤ : SimpleGraph (Fin 4)).induce ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)))
        1 ∧
      IsCSmall ((⊤ : SimpleGraph (Fin 4)).induce ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)))
        10 ∧
      ¬ (0 < lambdaFactor 1) ∧
      let G : SimpleGraph (Fin 4) := ⊤
      let S : Finset (Fin 4) := {0, 1}
      (10 : ℝ) ^ 2 / (4 * (1 - 10)) * Fintype.card (Fin 4) <
          min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ) ∧
        (G.edgeCutCount S : ℝ) <
          lambdaFactor 10 *
              min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ) +
            (10 : ℝ) / 4 * Fintype.card (Fin 4) := by
  have hconn : (⊤ : SimpleGraph (Fin 4)).Connected := by
    refine { preconnected := fun u v => ?_, nonempty := ⟨0⟩ }
    by_cases huv : u = v
    · subst huv; exact Reachable.refl _
    · exact Adj.reachable huv
  have hpart : IsTwoPartition wholeBlockFin4 := by
    constructor
    · intro A hA
      rw [wholeBlockFin4, mem_singleton] at hA
      subst hA
      decide
    · intro u v _
      refine ⟨Finset.univ, ?_, fun A ⟨hA, _, _⟩ => ?_⟩
      · simp [wholeBlockFin4]
      · rw [wholeBlockFin4, mem_singleton] at hA
        exact hA
  have hnoiso : IsTwoPartition.NoIsolatedSubgraphs (⊤ : SimpleGraph (Fin 4)) wholeBlockFin4 := by
    rw [isTwoPartition_noIsolatedSubgraphs_def]
    intro A hA v _
    rw [wholeBlockFin4, mem_singleton] at hA
    subst hA
    fin_cases v
    · exact ⟨1, Finset.mem_univ _, by decide⟩
    · exact ⟨0, Finset.mem_univ _, by decide⟩
    · exact ⟨0, Finset.mem_univ _, by decide⟩
    · exact ⟨0, Finset.mem_univ _, by decide⟩
  have hrle : ∀ v : Fin 4, blockDegree wholeBlockFin4 v ≤ (⊤ : SimpleGraph (Fin 4)).degree v :=
    blockDegree_le_degree_of_noIsolated _ hpart hnoiso
  have hK4 : IsCSmall (⊤ : SimpleGraph (Fin 4)) (3 / 4) := by
    have he :
        (⊤ : SimpleGraph (Fin 4)) ≃g
          completeMultipartiteGraph (fun _ : Fin 4 => Unit) :=
      { toFun := fun i => ⟨i, ()⟩
        invFun := fun p => p.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, ()⟩ => rfl
        map_rel_iff' := by intro a b; simp [completeMultipartiteGraph, comap_adj] }
    have hmulti := isCSmall_completeMultipartiteGraph (fun _ : Fin 4 => Unit) (by norm_num)
    rw [isCSmall_congr he]
    convert hmulti using 1
    norm_num
  have hK4_ind :
      IsCSmall
        ((⊤ : SimpleGraph (Fin 4)).induce ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)))
        (3 / 4) := by
    have he :
        ((⊤ : SimpleGraph (Fin 4)).induce ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))) ≃g
          (⊤ : SimpleGraph (Fin 4)) :=
      { toFun := fun v => v.1
        invFun := fun v => ⟨v, Finset.mem_univ v⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by intro a b; simp }
    exact (isCSmall_congr he (3 / 4)).mpr hK4
  have h1 :
      IsCSmall
        ((⊤ : SimpleGraph (Fin 4)).induce ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))) 1 :=
    hK4_ind.mono (by norm_num)
  have h10 :
      IsCSmall
        ((⊤ : SimpleGraph (Fin 4)).induce ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))) 10 :=
    hK4_ind.mono (by norm_num)
  refine ⟨hconn, hpart, hnoiso, hrle, h1, h10, ?_, ?_⟩
  · rw [lambdaFactor_def]
    norm_num
  · have hcut : (⊤ : SimpleGraph (Fin 4)).edgeCutCount {0, 1} = 4 := by
      rw [edgeCutCount_eq_card_filter]; decide
    have heS : TauCeti.inducedEdgeCount (⊤ : SimpleGraph (Fin 4)) {0, 1} = 1 := by
      have h2 : 2 * TauCeti.inducedEdgeCount (⊤ : SimpleGraph (Fin 4)) {0, 1} = 2 := by
        rw [TauCeti.two_mul_inducedEdgeCount]
        decide
      omega
    have heSc :
        TauCeti.inducedEdgeCount (⊤ : SimpleGraph (Fin 4)) ({0, 1} : Finset (Fin 4))ᶜ = 1 := by
      have h2 :
          2 * TauCeti.inducedEdgeCount (⊤ : SimpleGraph (Fin 4))
            ({0, 1} : Finset (Fin 4))ᶜ = 2 := by
        rw [TauCeti.two_mul_inducedEdgeCount]
        decide
      omega
    dsimp only
    refine ⟨?_, ?_⟩ <;>
      simp only [hcut, heS, heSc, lambdaFactor_def, Fintype.card_fin] <;> norm_num

/-! ### Erratum 3: Missing Square in Denominator of Eq. (17) -/

/-- **Erratum 3 (missing square in denominator of Eq. (17))**:
At `c = 1/2, e = 1, n = 1, p = 1/4`, the true derivative of `refinedBoundFn (1/2) 1 1` is
`-224 / 121`, whereas the literal right-hand side stated in Section 3.2 Eq. (17) (line 125)
without the square in the denominator evaluates to `-14 / 11 ≠ -224 / 121`. -/
theorem erratum_eq17_missing_denominator_square :
    ∃ (c e n p derivTrue : ℝ),
      0 < c ∧ c < 1 ∧ 0 ≤ p ∧ p ≤ 1 ∧
        HasDerivAt (refinedBoundFn c e n) derivTrue p ∧
        derivTrue ≠
          (2 * p - 1) / (c + 2 * (1 - c) * (p - p ^ 2)) * (4 * (1 - c) * e - c ^ 2 * n) := by
  refine ⟨1 / 2, 1, 1, 1 / 4, -224 / 121, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, by norm_num⟩
  have hden : (1 / 2 : ℝ) + 2 * (1 - 1 / 2) * (1 / 4 - (1 / 4) ^ 2) ≠ 0 := by norm_num
  have hderiv := hasDerivAt_refinedBoundFn (c := 1 / 2) (e := 1) (n := 1) (p := 1 / 4) hden
  convert hderiv using 1
  norm_num

end Papers.arxiv_2308_07349
