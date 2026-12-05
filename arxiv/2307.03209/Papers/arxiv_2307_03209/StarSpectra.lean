module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pralhad M. Shinde, "Laplacian Spectra of
   Semigraphs", arXiv:2307.03209, https://arxiv.org/abs/2307.03209. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2307_03209.Defs
import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Laplacian Spectrum of the Star Semigraph `S^3_{2, n}`

This module formalizes the eigenvalue–characteristic polynomial bridge and the first part of
Section 4 of Pralhad M. Shinde, *Laplacian Spectra of Semigraphs* (`arXiv:2307.03209`):

- Equivalence between Laplacian eigenvalue multiplicities and root multiplicities of the
  characteristic polynomial `det(λ I - L)`.
- The star semigraph `S^3_{2, n}` (`starSemigraph n`, `main.tex:362-403`), its connectivity,
  exact Laplacian matrix entries, characteristic polynomial and Laplacian spectrum with exact
  multiplicities (Lemma 4.1, `main.tex:406-434`), and the `n = 5` degree and spectral bound
  `starSemigraph_five_maxEigenvalue_lt` (used to refute literal Theorem 3.1).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2307_03209

open scoped BigOperators Matrix
open Polynomial

public section

/-! ### Eigenvalues and Characteristic Polynomial Bridge -/

/-- The characteristic polynomial of the Laplacian matrix of a finite semigraph factors as the
product of linear factors over its ascending Laplacian eigenvalues. -/
theorem laplacianMatrix_charpoly_eq_prod {V : Type*} [DecidableEq V] [Fintype V]
    (G : Semigraph V) :
    G.laplacianMatrix.charpoly =
      ∏ i : Fin (Fintype.card V), (X - C (G.laplacianEigenvalues i)) := by
  rw [G.laplacianMatrix_isHermitian.charpoly_eq]
  have h1 :
      (∏ v : V, (X - C ((G.laplacianMatrix_isHermitian.eigenvalues v : ℝ)))) =
        ∏ i : Fin (Fintype.card V), (X - C (G.laplacianMatrix_isHermitian.eigenvalues₀ i)) := by
    let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    exact Fintype.prod_equiv e _ _ (fun _ ↦ rfl)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h1 ⊢
  rw [h1]
  refine Fintype.prod_equiv Fin.revPerm _ _ (fun i ↦ ?_)
  simp only [Fin.revPerm_apply, Semigraph.laplacianEigenvalues_def,
    Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀]

/-- Every ascending Laplacian eigenvalue of a finite semigraph is a root of the characteristic
polynomial of its Laplacian matrix. -/
theorem laplacianEigenvalues_isRoot_charpoly {V : Type*} [DecidableEq V] [Fintype V]
    (G : Semigraph V) (i : Fin (Fintype.card V)) :
    G.laplacianMatrix.charpoly.IsRoot (G.laplacianEigenvalues i) := by
  rw [Polynomial.IsRoot, laplacianMatrix_charpoly_eq_prod, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- The multiplicity of `μ` among the ascending Laplacian eigenvalues equals its root multiplicity
in the Laplacian characteristic polynomial. -/
theorem card_laplacianEigenvalues_eq_rootMultiplicity {V : Type*} [DecidableEq V] [Fintype V]
    (G : Semigraph V) (μ : ℝ) :
    (Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ G.laplacianEigenvalues i = μ)).card =
      G.laplacianMatrix.charpoly.rootMultiplicity μ := by
  rw [laplacianMatrix_charpoly_eq_prod]
  have hne : (∏ i : Fin (Fintype.card V), (X - C (G.laplacianEigenvalues i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  rw [← Polynomial.count_roots, Polynomial.roots_prod _ _ hne]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rw [Multiset.count_map]
  simp only [Finset.card_def, Finset.filter_val, eq_comm]

/-- Root multiplicity of a linear-factor power `(X - C a) ^ k` at `μ`. -/
lemma rootMultiplicity_X_sub_C_pow_eq (a μ : ℝ) (k : ℕ) :
    ((X - C a) ^ k).rootMultiplicity μ = if μ = a then k else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : (X - C a : Polynomial ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero a
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hne) hne),
      ih, Polynomial.rootMultiplicity_X_sub_C]
    by_cases h : μ = a
    · subst h; simp
    · simp [h]

/-! ### Star Semigraph `S^3_{2, n}` (`main.tex:362-403`) -/

private lemma starThreeEdge_nodup (n : ℕ) :
    ([(⟨1, by omega⟩ : Fin (n + 3)), ⟨0, by omega⟩, ⟨2, by omega⟩]).Nodup := by
  simp [Fin.ext_iff]

/-- The unique 3-vertex edge `(v₂, v₁, v₃)` of `S^3_{2, n}`, represented on `Fin (n + 3)` as
`[1, 0, 2]` so that `0` is the middle vertex. -/
def starThreeEdge (n : ℕ) : SemigraphEdge (Fin (n + 3)) :=
  SemigraphEdge.mk [⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩] (by simp)
    (starThreeEdge_nodup n)

private lemma starSpokeEdge_nodup (n : ℕ) (k : Fin n) :
    ([(⟨0, by omega⟩ : Fin (n + 3)), ⟨k.1 + 3, by omega⟩]).Nodup := by
  simp [Fin.ext_iff]

/-- The `k`-th 2-vertex spoke edge `(v₁, v_{4+k})` of `S^3_{2, n}`, represented on `Fin (n + 3)`
as `[0, k + 3]`. -/
def starSpokeEdge (n : ℕ) (k : Fin n) : SemigraphEdge (Fin (n + 3)) :=
  SemigraphEdge.mk [⟨0, by omega⟩, ⟨k.1 + 3, by omega⟩] (by simp)
    (starSpokeEdge_nodup n k)

private lemma mem_starThreeEdge_iff (n : ℕ) (v : Fin (n + 3)) :
    v ∈ starThreeEdge n ↔ v.1 = 1 ∨ v.1 = 0 ∨ v.1 = 2 := by
  rw [starThreeEdge, SemigraphEdge.mem_mk]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]

private lemma mem_starSpokeEdge_iff (n : ℕ) (k : Fin n) (v : Fin (n + 3)) :
    v ∈ starSpokeEdge n k ↔ v.1 = 0 ∨ v.1 = k.1 + 3 := by
  rw [starSpokeEdge, SemigraphEdge.mem_mk]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]

/-- The star semigraph `S^3_{2, n}` on `n + 3` vertices (`main.tex:362-403`), with one 3-edge
`(v₂, v₁, v₃)` and `n` 2-edges `(v₁, v_{4+k})` incident at the center vertex `v₁ = 0`. -/
def starSemigraph (n : ℕ) : Semigraph (Fin (n + 3)) where
  edges := insert (starThreeEdge n) (Finset.univ.image (starSpokeEdge n))
  linear := by
    intro e₁ he₁ e₂ he₂ hne
    have hsub : e₁.toFinset ∩ e₂.toFinset ⊆ {(⟨0, by omega⟩ : Fin (n + 3))} := by
      intro x hx
      rw [Finset.mem_inter, SemigraphEdge.mem_toFinset, SemigraphEdge.mem_toFinset] at hx
      rw [Finset.mem_singleton]
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at he₁ he₂
      rcases he₁ with rfl | ⟨k₁, rfl⟩ <;> rcases he₂ with rfl | ⟨k₂, rfl⟩
      · exact absurd rfl hne
      · rw [mem_starThreeEdge_iff, mem_starSpokeEdge_iff] at hx
        exact Fin.ext (by dsimp; omega)
      · rw [mem_starSpokeEdge_iff, mem_starThreeEdge_iff] at hx
        exact Fin.ext (by dsimp; omega)
      · rw [mem_starSpokeEdge_iff, mem_starSpokeEdge_iff] at hx
        have hkv : k₁.1 ≠ k₂.1 := fun h ↦ hne (congrArg (starSpokeEdge n) (Fin.ext h))
        exact Fin.ext (by dsimp; omega)
    calc (e₁.toFinset ∩ e₂.toFinset).card
        ≤ ({(⟨0, by omega⟩ : Fin (n + 3))} : Finset (Fin (n + 3))).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _

/-- The edge set of `starSemigraph n` is nonempty. -/
theorem starSemigraph_edges_nonempty (n : ℕ) : (starSemigraph n).edges.Nonempty :=
  ⟨starThreeEdge n, Finset.mem_insert_self _ _⟩

/-- The star semigraph `S^3_{2, n}` is connected for all `n`. -/
theorem starSemigraph_isConnected (n : ℕ) : (starSemigraph n).IsConnected := by
  have : Nontrivial (Fin (n + 3)) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  rw [Semigraph.isConnected_iff_adjGraph_connected]
  refine ⟨fun u v ↦ ?_⟩
  let v0 : Fin (n + 3) := ⟨0, by omega⟩
  have h0 : ∀ w : Fin (n + 3), (starSemigraph n).adjGraph.Reachable v0 w := by
    intro w
    by_cases hw0 : w.1 = 0
    · have hw : w = v0 := Fin.ext hw0
      rw [hw]
    · apply SimpleGraph.Adj.reachable
      rw [Semigraph.adjGraph_adj, Semigraph.adjacent_iff]
      refine ⟨fun h ↦ hw0 (congrArg Fin.val h).symm, ?_⟩
      by_cases hw12 : w.1 = 1 ∨ w.1 = 2
      · refine ⟨starThreeEdge n, Finset.mem_insert_self _ _, ?_, ?_⟩
        · rw [mem_starThreeEdge_iff]; exact Or.inr (Or.inl rfl)
        · rw [mem_starThreeEdge_iff]; omega
      · refine ⟨starSpokeEdge n ⟨w.1 - 3, by omega⟩,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_, ?_⟩
        · rw [mem_starSpokeEdge_iff]; exact Or.inl rfl
        · rw [mem_starSpokeEdge_iff]; right; dsimp; omega
  exact (h0 u).symm.trans (h0 v)

private lemma starSemigraph_isMiddleEnd_zero {n : ℕ} (hn : 1 ≤ n) :
    (starSemigraph n).IsMiddleEnd ⟨0, by omega⟩ := by
  rw [Semigraph.isMiddleEnd_iff]
  refine ⟨⟨starThreeEdge n, Finset.mem_insert_self _ _, ?_⟩,
    ⟨starSpokeEdge n ⟨0, hn⟩,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩⟩
  · rw [SemigraphEdge.isMiddle_iff]
    refine ⟨(mem_starThreeEdge_iff n _).mpr (Or.inr (Or.inl rfl)), ?_⟩
    simp [starThreeEdge, Fin.ext_iff]
  · simp [starSpokeEdge]

private lemma starSemigraph_not_isMiddleEnd_of_ne_zero (n : ℕ) {v : Fin (n + 3)} (hv : v.1 ≠ 0) :
    ¬ (starSemigraph n).IsMiddleEnd v := by
  rw [Semigraph.isMiddleEnd_iff]
  rintro ⟨⟨e, he, hmid⟩, _⟩
  simp only [starSemigraph, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at he
  rcases he with rfl | ⟨k, rfl⟩
  · rw [SemigraphEdge.isMiddle_iff] at hmid
    have hmem := (mem_starThreeEdge_iff n v).mp hmid.1
    have hnotend : v.1 ≠ 1 ∧ v.1 ≠ 2 := by
      have h := hmid.2
      rw [starThreeEdge, SemigraphEdge.isEnd_mk] at h
      simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton,
        Fin.ext_iff] at h
      push Not at h
      exact h
    omega
  · exact SemigraphEdge.not_isMiddle_of_length_two (by simp [starSpokeEdge]) v hmid

private lemma starSemigraph_adjMatrix_entry {n : ℕ} (hn : 1 ≤ n) (u v : Fin (n + 3)) :
    (starSemigraph n).adjMatrix u v =
      if u = v then 0
      else if (u.1 = 0 ∧ (v.1 = 1 ∨ v.1 = 2)) ∨ ((u.1 = 1 ∨ u.1 = 2) ∧ v.1 = 0) then 1
      else if (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) then 2
      else if (u.1 = 0 ∧ 3 ≤ v.1) ∨ (3 ≤ u.1 ∧ v.1 = 0) then (1 / 2 : ℝ)
      else 0 := by
  by_cases huv : u = v
  · subst huv; simp
  have huv' : u.1 ≠ v.1 := fun h ↦ huv (Fin.ext h)
  simp only [huv, ↓reduceIte]
  by_cases h012 : (u.1 = 0 ∧ (v.1 = 1 ∨ v.1 = 2)) ∨ ((u.1 = 1 ∨ u.1 = 2) ∧ v.1 = 0)
  · simp only [h012, ↓reduceIte]
    have hu : u ∈ starThreeEdge n := (mem_starThreeEdge_iff n u).mpr (by omega)
    have hv : v ∈ starThreeEdge n := (mem_starThreeEdge_iff n v).mpr (by omega)
    rw [(starSemigraph n).adjMatrix_eq_edgeWeight (Finset.mem_insert_self _ _) hu hv huv,
      Semigraph.edgeWeight_def]
    have hlen : (starThreeEdge n).length ≠ 2 := by simp [starThreeEdge]
    have hnotend : ¬ ((starThreeEdge n).IsEnd u ∧ (starSemigraph n).IsMiddleEnd u ∨
        (starThreeEdge n).IsEnd v ∧ (starSemigraph n).IsMiddleEnd v) := by
      rintro (⟨heu, hmu⟩ | ⟨hev, hmv⟩)
      · by_cases hu0 : u.1 = 0
        · simp [starThreeEdge, Fin.ext_iff, hu0] at heu
        · exact starSemigraph_not_isMiddleEnd_of_ne_zero n hu0 hmu
      · by_cases hv0 : v.1 = 0
        · simp [starThreeEdge, Fin.ext_iff, hv0] at hev
        · exact starSemigraph_not_isMiddleEnd_of_ne_zero n hv0 hmv
    have hdist : (starThreeEdge n).edgeDist u v = 1 := by
      rcases h012 with ⟨hu0, hv1 | hv2⟩ | ⟨hu1 | hu2, hv0⟩
      · rw [Fin.ext (show u.1 = (⟨0, by omega⟩ : Fin (n + 3)).1 from hu0),
          Fin.ext (show v.1 = (⟨1, by omega⟩ : Fin (n + 3)).1 from hv1)]
        simp [starThreeEdge, Fin.ext_iff]
      · rw [Fin.ext (show u.1 = (⟨0, by omega⟩ : Fin (n + 3)).1 from hu0),
          Fin.ext (show v.1 = (⟨2, by omega⟩ : Fin (n + 3)).1 from hv2)]
        simp [starThreeEdge, Fin.ext_iff]
      · rw [Fin.ext (show u.1 = (⟨1, by omega⟩ : Fin (n + 3)).1 from hu1),
          Fin.ext (show v.1 = (⟨0, by omega⟩ : Fin (n + 3)).1 from hv0)]
        simp [starThreeEdge, Fin.ext_iff]
      · rw [Fin.ext (show u.1 = (⟨2, by omega⟩ : Fin (n + 3)).1 from hu2),
          Fin.ext (show v.1 = (⟨0, by omega⟩ : Fin (n + 3)).1 from hv0)]
        simp [starThreeEdge, Fin.ext_iff]
    simp [hu, hv, huv, hlen, hnotend, hdist]
  simp only [h012, ↓reduceIte]
  by_cases h12 : (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1)
  · simp only [h12, ↓reduceIte]
    have hu : u ∈ starThreeEdge n := (mem_starThreeEdge_iff n u).mpr (by omega)
    have hv : v ∈ starThreeEdge n := (mem_starThreeEdge_iff n v).mpr (by omega)
    rw [(starSemigraph n).adjMatrix_eq_edgeWeight (Finset.mem_insert_self _ _) hu hv huv,
      Semigraph.edgeWeight_def]
    have hlen : (starThreeEdge n).length ≠ 2 := by simp [starThreeEdge]
    have hdist : (starThreeEdge n).edgeDist u v = 2 := by
      rcases h12 with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
      · rw [Fin.ext (show u.1 = (⟨1, by omega⟩ : Fin (n + 3)).1 from hu1),
          Fin.ext (show v.1 = (⟨2, by omega⟩ : Fin (n + 3)).1 from hv2)]
        simp [starThreeEdge, Fin.ext_iff]
      · rw [Fin.ext (show u.1 = (⟨2, by omega⟩ : Fin (n + 3)).1 from hu2),
          Fin.ext (show v.1 = (⟨1, by omega⟩ : Fin (n + 3)).1 from hv1)]
        simp [starThreeEdge, Fin.ext_iff]
    have hnotc : ¬ (starThreeEdge n).ConsecAdj u v := by
      rw [SemigraphEdge.consecAdj_iff, hdist]; decide
    simp [hu, hv, huv, hlen, hnotc, hdist]
  simp only [h12, ↓reduceIte]
  by_cases h0k : (u.1 = 0 ∧ 3 ≤ v.1) ∨ (3 ≤ u.1 ∧ v.1 = 0)
  · simp only [h0k, ↓reduceIte]
    rcases h0k with ⟨hu0, hv3⟩ | ⟨hu3, hv0⟩
    · let k : Fin n := ⟨v.1 - 3, by omega⟩
      have he : starSpokeEdge n k ∈ (starSemigraph n).edges :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      have hu : u ∈ starSpokeEdge n k := (mem_starSpokeEdge_iff n k u).mpr (Or.inl hu0)
      have hv : v ∈ starSpokeEdge n k :=
        (mem_starSpokeEdge_iff n k v).mpr (Or.inr (by dsimp [k]; omega))
      rw [(starSemigraph n).adjMatrix_eq_edgeWeight he hu hv huv, Semigraph.edgeWeight_def]
      have hmv : ¬ (starSemigraph n).IsMiddleEnd v :=
        starSemigraph_not_isMiddleEnd_of_ne_zero n (by omega)
      have hmu : (starSemigraph n).IsMiddleEnd u := by
        rw [Fin.ext (show u.1 = (⟨0, by omega⟩ : Fin (n + 3)).1 from hu0)]
        exact starSemigraph_isMiddleEnd_zero hn
      have hcu : (starSpokeEdge n k).ConsecAdj u v := by
        rw [SemigraphEdge.consecAdj_iff]
        exact SemigraphEdge.edgeDist_eq_one_of_length_two (by simp [starSpokeEdge]) hu hv huv
      have heu : (starSpokeEdge n k).IsEnd u :=
        SemigraphEdge.isEnd_of_length_two (by simp [starSpokeEdge]) hu
      simp [hu, hv, huv, hmv, hcu, heu, hmu]
    · let k : Fin n := ⟨u.1 - 3, by omega⟩
      have he : starSpokeEdge n k ∈ (starSemigraph n).edges :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      have hu : u ∈ starSpokeEdge n k :=
        (mem_starSpokeEdge_iff n k u).mpr (Or.inr (by dsimp [k]; omega))
      have hv : v ∈ starSpokeEdge n k := (mem_starSpokeEdge_iff n k v).mpr (Or.inl hv0)
      rw [(starSemigraph n).adjMatrix_eq_edgeWeight he hu hv huv, Semigraph.edgeWeight_def]
      have hmu : ¬ (starSemigraph n).IsMiddleEnd u :=
        starSemigraph_not_isMiddleEnd_of_ne_zero n (by omega)
      have hmv : (starSemigraph n).IsMiddleEnd v := by
        rw [Fin.ext (show v.1 = (⟨0, by omega⟩ : Fin (n + 3)).1 from hv0)]
        exact starSemigraph_isMiddleEnd_zero hn
      have hcu : (starSpokeEdge n k).ConsecAdj u v := by
        rw [SemigraphEdge.consecAdj_iff]
        exact SemigraphEdge.edgeDist_eq_one_of_length_two (by simp [starSpokeEdge]) hu hv huv
      have hev : (starSpokeEdge n k).IsEnd v :=
        SemigraphEdge.isEnd_of_length_two (by simp [starSpokeEdge]) hv
      simp [hu, hv, huv, hmu, hcu, hev, hmv]
  · simp only [h0k, ↓reduceIte]
    refine (starSemigraph n).adjMatrix_eq_zero_of_not_adjacent ?_
    rw [Semigraph.adjacent_iff]
    rintro ⟨_, e, he, hu, hv⟩
    simp only [starSemigraph, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at he
    rcases he with rfl | ⟨k, rfl⟩
    · rw [mem_starThreeEdge_iff] at hu hv; omega
    · rw [mem_starSpokeEdge_iff] at hu hv; omega

private lemma starSemigraph_adjMatrix_of_ne {n : ℕ} (hn : 1 ≤ n) {u v : Fin (n + 3)}
    (hne : u.1 ≠ v.1) :
    (starSemigraph n).adjMatrix u v =
      if (u.1 = 0 ∧ (v.1 = 1 ∨ v.1 = 2)) ∨ ((u.1 = 1 ∨ u.1 = 2) ∧ v.1 = 0) then 1
      else if (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) then 2
      else if (u.1 = 0 ∧ 3 ≤ v.1) ∨ (3 ≤ u.1 ∧ v.1 = 0) then (1 / 2 : ℝ)
      else 0 := by
  rw [starSemigraph_adjMatrix_entry hn]
  simp only [Fin.ne_of_val_ne hne, ↓reduceIte]

/-- Equivalence partitioning `Fin (n + 3)` into the 3-edge vertices `Fin 3` and the `n` spoke
leaves `Fin n`. -/
private def starVertexEquiv (n : ℕ) : Fin (n + 3) ≃ Fin 3 ⊕ Fin n where
  toFun v := if h : v.1 < 3 then Sum.inl ⟨v.1, h⟩ else Sum.inr ⟨v.1 - 3, by omega⟩
  invFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr k => ⟨k.1 + 3, by omega⟩
  left_inv v := by
    by_cases h : v.1 < 3
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega
  right_inv
    | Sum.inl i => by simp only [i.2, ↓reduceDIte]
    | Sum.inr k => by
        have h : ¬ k.1 + 3 < 3 := by omega
        simp only [h, ↓reduceDIte, Nat.add_sub_cancel]

private lemma starSemigraph_degree_entry {n : ℕ} (hn : 1 ≤ n) (u : Fin (n + 3)) :
    (starSemigraph n).degree u =
      if u.1 = 0 then ((n : ℝ) + 4) / 2
      else if u.1 = 1 ∨ u.1 = 2 then 3
      else (1 / 2 : ℝ) := by
  rw [Semigraph.degree_def, ← (starVertexEquiv n).symm.sum_comp, Fintype.sum_sum_type,
    Fin.sum_univ_three]
  set v0 : Fin (n + 3) := ⟨0, by omega⟩
  set v1 : Fin (n + 3) := ⟨1, by omega⟩
  set v2 : Fin (n + 3) := ⟨2, by omega⟩
  have hv0 : v0.1 = 0 := rfl
  have hv1 : v1.1 = 1 := rfl
  have hv2 : v2.1 = 2 := rfl
  change (starSemigraph n).adjMatrix u v0 + (starSemigraph n).adjMatrix u v1 +
      (starSemigraph n).adjMatrix u v2 +
      ∑ k : Fin n, (starSemigraph n).adjMatrix u ⟨k.1 + 3, by omega⟩ = _
  by_cases hu0 : u.1 = 0
  · have ha0 : (starSemigraph n).adjMatrix u v0 = 0 := by
      rw [Fin.ext (hu0.trans hv0.symm)]; exact (starSemigraph n).adjMatrix_diag _
    have ha1 : (starSemigraph n).adjMatrix u v1 = 1 := by
      rw [starSemigraph_adjMatrix_of_ne hn (by omega)]; simp [hu0, hv1]
    have ha2 : (starSemigraph n).adjMatrix u v2 = 1 := by
      rw [starSemigraph_adjMatrix_of_ne hn (by omega)]; simp [hu0, hv2]
    have hak : ∀ k : Fin n, (starSemigraph n).adjMatrix u ⟨k.1 + 3, by omega⟩ = 1 / 2 := fun k ↦ by
      rw [starSemigraph_adjMatrix_of_ne hn (by dsimp; omega)]; simp [hu0]
    rw [ha0, ha1, ha2, Finset.sum_congr rfl (fun k _ ↦ hak k)]
    simp only [hu0, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · by_cases hu1 : u.1 = 1
    · have ha0 : (starSemigraph n).adjMatrix u v0 = 1 := by
        rw [starSemigraph_adjMatrix_of_ne hn (by omega)]; simp [hu1, hv0]
      have ha1 : (starSemigraph n).adjMatrix u v1 = 0 := by
        rw [Fin.ext (hu1.trans hv1.symm)]; exact (starSemigraph n).adjMatrix_diag _
      have ha2 : (starSemigraph n).adjMatrix u v2 = 2 := by
        rw [starSemigraph_adjMatrix_of_ne hn (by omega)]; simp [hu1, hv2]
      have hak : ∀ k : Fin n, (starSemigraph n).adjMatrix u ⟨k.1 + 3, by omega⟩ = 0 := fun k ↦ by
        rw [starSemigraph_adjMatrix_of_ne hn (by dsimp; omega)]
        have hk2 : k.1 + 3 ≠ 2 := by omega
        simp [hu1, hk2]
      rw [ha0, ha1, ha2, Finset.sum_congr rfl (fun k _ ↦ hak k), Finset.sum_const_zero]
      simp [hu1]; norm_num
    · by_cases hu2 : u.1 = 2
      · have ha0 : (starSemigraph n).adjMatrix u v0 = 1 := by
          rw [starSemigraph_adjMatrix_of_ne hn (by omega)]; simp [hu2, hv0]
        have ha1 : (starSemigraph n).adjMatrix u v1 = 2 := by
          rw [starSemigraph_adjMatrix_of_ne hn (by omega)]; simp [hu2, hv1]
        have ha2 : (starSemigraph n).adjMatrix u v2 = 0 := by
          rw [Fin.ext (hu2.trans hv2.symm)]; exact (starSemigraph n).adjMatrix_diag _
        have hak : ∀ k : Fin n, (starSemigraph n).adjMatrix u ⟨k.1 + 3, by omega⟩ = 0 := fun k ↦ by
          rw [starSemigraph_adjMatrix_of_ne hn (by dsimp; omega)]
          have hk1 : k.1 + 3 ≠ 1 := by omega
          simp [hu2, hk1]
        rw [ha0, ha1, ha2, Finset.sum_congr rfl (fun k _ ↦ hak k), Finset.sum_const_zero]
        simp [hu2]; norm_num
      · have hu3 : 3 ≤ u.1 := by omega
        have ha0 : (starSemigraph n).adjMatrix u v0 = 1 / 2 := by
          rw [starSemigraph_adjMatrix_of_ne hn (by omega)]
          simp [hu0, hu1, hu2, hu3, hv0]
        have ha1 : (starSemigraph n).adjMatrix u v1 = 0 := by
          rw [starSemigraph_adjMatrix_of_ne hn (by omega)]
          simp [hu0, hu1, hu2, hv1]
        have ha2 : (starSemigraph n).adjMatrix u v2 = 0 := by
          rw [starSemigraph_adjMatrix_of_ne hn (by omega)]
          simp [hu0, hu1, hu2, hv2]
        have hak : ∀ k : Fin n, (starSemigraph n).adjMatrix u ⟨k.1 + 3, by omega⟩ = 0 := fun k ↦ by
          by_cases hkeq : u.1 = k.1 + 3
          · have hu_eq : u = ⟨k.1 + 3, by omega⟩ := Fin.ext hkeq
            rw [hu_eq]; exact (starSemigraph n).adjMatrix_diag _
          · rw [starSemigraph_adjMatrix_of_ne hn hkeq]
            simp [hu0, hu1, hu2]
        rw [ha0, ha1, ha2, Finset.sum_congr rfl (fun k _ ↦ hak k), Finset.sum_const_zero]
        simp only [hu0, hu1, hu2, or_self, ↓reduceIte]; norm_num

/-- Exact entries of the Laplacian matrix of `S^3_{2, n}` for `n ≥ 1` (`main.tex:395-403`). -/
theorem starSemigraph_laplacianMatrix_apply {n : ℕ} (hn : 1 ≤ n) (u v : Fin (n + 3)) :
    (starSemigraph n).laplacianMatrix u v =
      if u = v then
        if u.1 = 0 then ((n : ℝ) + 4) / 2
        else if u.1 = 1 ∨ u.1 = 2 then 3
        else (1 / 2 : ℝ)
      else if (u.1 = 0 ∧ (v.1 = 1 ∨ v.1 = 2)) ∨ ((u.1 = 1 ∨ u.1 = 2) ∧ v.1 = 0) then -1
      else if (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) then -2
      else if (u.1 = 0 ∧ 3 ≤ v.1) ∨ (3 ≤ u.1 ∧ v.1 = 0) then -(1 / 2 : ℝ)
      else 0 := by
  rw [Semigraph.laplacianMatrix_apply, starSemigraph_degree_entry hn,
    starSemigraph_adjMatrix_entry hn]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte, zero_sub]
    split_ifs <;> ring

/-! ### Lemma 4.1: Characteristic Polynomial and Spectrum of `S^3_{2, n}` (`main.tex:406-434`) -/

/-- The cubic factor appearing in the characteristic polynomial of `S^3_{2, n}`
(`main.tex:409, 431`). -/
noncomputable def starCubicPoly (n : ℕ) : Polynomial ℝ :=
  X ^ 3 - C (((n : ℝ) + 17) / 2) * X ^ 2 + C (19 + 3 * (n : ℝ)) * X -
    C ((5 * (n : ℝ) + 15) / 2)

/-- Factorization of `starCubicPoly n` into `(X - 5)` and an explicit quadratic factor. -/
theorem starCubicPoly_eq_mul (n : ℕ) :
    starCubicPoly n =
      (X - C 5) * (X ^ 2 - C (((n : ℝ) + 7) / 2) * X + C (((n : ℝ) + 3) / 2)) := by
  apply Polynomial.funext
  intro x
  simp [starCubicPoly]
  ring

/-- The Laplacian characteristic polynomial of the star semigraph `S^3_{2, n}` for `n ≥ 1`. -/
theorem starSemigraph_charpoly {n : ℕ} (hn : 1 ≤ n) :
    (starSemigraph n).laplacianMatrix.charpoly =
      X * (X - C (1 / 2 : ℝ)) ^ (n - 1) *
        (X ^ 3 - C (((n : ℝ) + 17) / 2) * X ^ 2 + C (19 + 3 * (n : ℝ)) * X -
          C ((5 * (n : ℝ) + 15) / 2)) := by
  let A : Matrix (Fin 3) (Fin 3) (Polynomial ℝ) :=
    !![X - C (((n : ℝ) + 4) / 2), 1, 1; 1, X - C 3, C 2; 1, C 2, X - C 3]
  let d : Polynomial ℝ := X - C (1 / 2 : ℝ)
  let B : Matrix (Fin n) (Fin n) (Polynomial ℝ) := d • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
  let u₁ : Fin 3 → Polynomial ℝ := ![C (1 / 2 : ℝ), 0, 0]
  let u₂ : Fin n → Polynomial ℝ := fun _ ↦ 1
  have hreindex :
      (starSemigraph n).laplacianMatrix.charmatrix.reindex
          (starVertexEquiv n) (starVertexEquiv n) =
        Matrix.fromBlocks A (Matrix.vecMulVec u₁ u₂) (Matrix.vecMulVec u₂ u₁) B := by
    refine Matrix.ext fun x y ↦ ?_
    rcases x with i | k <;> rcases y with j | l
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.charmatrix_apply, starSemigraph_laplacianMatrix_apply hn, starVertexEquiv,
        Equiv.coe_fn_symm_mk]
      fin_cases i <;> fin_cases j <;> simp [A, Fin.ext_iff]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.vecMulVec_apply, Matrix.charmatrix_apply, starSemigraph_laplacianMatrix_apply hn,
        starVertexEquiv, Equiv.coe_fn_symm_mk, u₂, mul_one]
      have hne : (⟨i.1, by omega⟩ : Fin (n + 3)) ≠ ⟨l.1 + 3, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      fin_cases i <;> simp [hne, u₁]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.vecMulVec_apply, Matrix.charmatrix_apply, starSemigraph_laplacianMatrix_apply hn,
        starVertexEquiv, Equiv.coe_fn_symm_mk, u₂, one_mul]
      have hne : (⟨k.1 + 3, by omega⟩ : Fin (n + 3)) ≠ ⟨j.1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      fin_cases j <;> simp [hne, u₁]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.charmatrix_apply, starSemigraph_laplacianMatrix_apply hn, starVertexEquiv,
        Equiv.coe_fn_symm_mk, B, d, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hkl : k = l
      · subst hkl
        simp
      · have hne : (⟨k.1 + 3, by omega⟩ : Fin (n + 3)) ≠ ⟨l.1 + 3, by omega⟩ := by
          intro h; apply hkl; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
        have hk1 : k.1 + 3 ≠ 1 := by omega
        have hk2 : k.1 + 3 ≠ 2 := by omega
        simp [hkl, hne, hk1, hk2]
  have hdet_eq : (starSemigraph n).laplacianMatrix.charpoly =
      A.det * B.det - (u₁ ⬝ᵥ (A.adjugate *ᵥ u₁)) * (u₂ ⬝ᵥ (B.adjugate *ᵥ u₂)) := by
    rw [Matrix.charpoly, ← Matrix.det_reindex_self (starVertexEquiv n), hreindex]
    exact Matrix.det_fromBlocks_vecMulVec A B u₁ u₁ u₂ u₂
  have hAdet : A.det =
      (X - C (((n : ℝ) + 4) / 2)) * ((X - C 3) ^ 2 - C 4) - C 2 * (X - C 5) := by
    rw [Matrix.det_fin_three]
    apply Polynomial.funext; intro x; simp [A]; ring
  have hBdet : B.det = d ^ n := by
    simp [B, Fintype.card_fin]
  have hBadj : B.adjugate = d ^ (n - 1) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) := by
    have hd : d ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hmul : B.adjugate * B = B.det • 1 := Matrix.adjugate_mul B
    have hmul' :
        d • B.adjugate = d • (d ^ (n - 1) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))) := by
      calc d • B.adjugate = B.adjugate * (d • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))) := by
            simp
        _ = B.det • 1 := hmul
        _ = d ^ n • 1 := by rw [hBdet]
        _ = (d * d ^ (n - 1)) • 1 := by rw [← pow_succ', Nat.sub_add_cancel hn]
        _ = d • (d ^ (n - 1) • 1) := by rw [mul_smul]
    refine Matrix.ext fun i j ↦ ?_
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) (Polynomial ℝ) ↦ M i j) hmul'
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    exact mul_left_cancel₀ hd hij
  have hAquad : u₁ ⬝ᵥ (A.adjugate *ᵥ u₁) = C (1 / 4 : ℝ) * ((X - C 3) ^ 2 - C 4) := by
    have hadj : A.adjugate 0 0 = (X - C 3) ^ 2 - C 4 := by
      rw [show A = !![X - C (((n : ℝ) + 4) / 2), 1, 1; 1, X - C 3, C 2; 1, C 2, X - C 3] from rfl,
        Matrix.adjugate_fin_three_of]
      apply Polynomial.funext; intro x; simp; ring
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, u₁, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, zero_mul, mul_zero, add_zero]
    rw [hadj]
    apply Polynomial.funext; intro x; simp; ring
  have hBquad : u₂ ⬝ᵥ (B.adjugate *ᵥ u₂) = C (n : ℝ) * d ^ (n - 1) := by
    rw [hBadj]
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, u₂,
      mul_one, one_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Polynomial.C_eq_natCast]
  rw [hdet_eq, hAdet, hBdet, hAquad, hBquad]
  have hd_pow : d ^ n = d * d ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [hd_pow]
  have hfac :
      ((X - C (((n : ℝ) + 4) / 2)) * ((X - C 3) ^ 2 - C 4) - C 2 * (X - C 5)) * (d * d ^ (n - 1)) -
        C (1 / 4 : ℝ) * ((X - C 3) ^ 2 - C 4) * (C (n : ℝ) * d ^ (n - 1)) =
      d ^ (n - 1) *
        (d * ((X - C (((n : ℝ) + 4) / 2)) * ((X - C 3) ^ 2 - C 4) - C 2 * (X - C 5)) -
          C (1 / 4 : ℝ) * ((X - C 3) ^ 2 - C 4) * C (n : ℝ)) := by ring
  rw [hfac]
  have hinner :
      d * ((X - C (((n : ℝ) + 4) / 2)) * ((X - C 3) ^ 2 - C 4) - C 2 * (X - C 5)) -
        C (1 / 4 : ℝ) * ((X - C 3) ^ 2 - C 4) * C (n : ℝ) =
      X * (X ^ 3 - C (((n : ℝ) + 17) / 2) * X ^ 2 + C (19 + 3 * (n : ℝ)) * X -
        C ((5 * (n : ℝ) + 15) / 2)) := by
    apply Polynomial.funext; intro x; simp [d]; ring
  rw [hinner]; ring

/-- Exact splitting of `starCubicPoly n` into three distinct real linear factors. -/
theorem starCubicPoly_splits (n : ℕ) :
    starCubicPoly n =
      (X - C 5) *
        (X - C ((((n : ℝ) + 7) - Real.sqrt ((n : ℝ) ^ 2 + 6 * (n : ℝ) + 25)) / 4)) *
        (X - C ((((n : ℝ) + 7) + Real.sqrt ((n : ℝ) ^ 2 + 6 * (n : ℝ) + 25)) / 4)) := by
  rw [starCubicPoly_eq_mul, mul_assoc]
  congr 1
  have hsq : (Real.sqrt ((n : ℝ) ^ 2 + 6 * (n : ℝ) + 25)) ^ 2 =
      (n : ℝ) ^ 2 + 6 * (n : ℝ) + 25 := Real.sq_sqrt (by positivity)
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  nlinarith

/-- Exact Laplacian eigenvalue multiplicities of the star semigraph `S^3_{2, n}` for `n ≥ 1`. -/
theorem starSemigraph_spectrum_multiplicities {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun i ↦ (starSemigraph n).laplacianEigenvalues i = 0).card = 1 ∧
    (Finset.univ.filter fun i ↦ (starSemigraph n).laplacianEigenvalues i = 1 / 2).card = n - 1 ∧
    (Finset.univ.filter fun i ↦ (starSemigraph n).laplacianEigenvalues i = 5).card = 1 ∧
    (Finset.univ.filter fun i ↦
      (starSemigraph n).laplacianEigenvalues i =
        (((n : ℝ) + 7) - Real.sqrt ((n : ℝ) ^ 2 + 6 * (n : ℝ) + 25)) / 4).card = 1 ∧
    (Finset.univ.filter fun i ↦
      (starSemigraph n).laplacianEigenvalues i =
        (((n : ℝ) + 7) + Real.sqrt ((n : ℝ) ^ 2 + 6 * (n : ℝ) + 25)) / 4).card = 1 := by
  set r₁ : ℝ := (((n : ℝ) + 7) - Real.sqrt ((n : ℝ) ^ 2 + 6 * (n : ℝ) + 25)) / 4
  set r₂ : ℝ := (((n : ℝ) + 7) + Real.sqrt ((n : ℝ) ^ 2 + 6 * (n : ℝ) + 25)) / 4
  have hchar : (starSemigraph n).laplacianMatrix.charpoly =
      (X - C 0) * (X - C (1 / 2 : ℝ)) ^ (n - 1) * (X - C 5) * (X - C r₁) * (X - C r₂) := by
    rw [starSemigraph_charpoly hn]
    change X * (X - C (1 / 2 : ℝ)) ^ (n - 1) * starCubicPoly n = _
    rw [starCubicPoly_splits n]
    simp only [map_zero, sub_zero]
    ring
  have hs_pos : 0 < Real.sqrt ((n : ℝ) ^ 2 + 6 * (n : ℝ) + 25) :=
    Real.sqrt_pos.mpr (by positivity)
  have hsq : (Real.sqrt ((n : ℝ) ^ 2 + 6 * (n : ℝ) + 25)) ^ 2 =
      (n : ℝ) ^ 2 + 6 * (n : ℝ) + 25 := Real.sq_sqrt (by positivity)
  have hquad_eval : ∀ x : ℝ, (x - r₁) * (x - r₂) = x ^ 2 - (((n : ℝ) + 7) / 2) * x +
      ((n : ℝ) + 3) / 2 := by
    intro x
    have h1 : r₁ + r₂ = ((n : ℝ) + 7) / 2 := by dsimp [r₁, r₂]; ring
    have h2 : r₁ * r₂ = ((n : ℝ) + 3) / 2 := by
      dsimp [r₁, r₂]
      have : (((n : ℝ) + 7 - Real.sqrt ((n : ℝ) ^ 2 + 6 * (n : ℝ) + 25)) / 4) *
          (((n : ℝ) + 7 + Real.sqrt ((n : ℝ) ^ 2 + 6 * (n : ℝ) + 25)) / 4) =
          (((n : ℝ) + 7) ^ 2 - (Real.sqrt ((n : ℝ) ^ 2 + 6 * (n : ℝ) + 25)) ^ 2) / 16 := by ring
      rw [this, hsq]; ring
    calc (x - r₁) * (x - r₂) = x ^ 2 - (r₁ + r₂) * x + r₁ * r₂ := by ring
      _ = x ^ 2 - (((n : ℝ) + 7) / 2) * x + ((n : ℝ) + 3) / 2 := by rw [h1, h2]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr1_ne_0 : r₁ ≠ 0 := by intro h; have := hquad_eval 0; rw [h] at this; linarith
  have hr2_ne_0 : r₂ ≠ 0 := by intro h; have := hquad_eval 0; rw [h] at this; linarith
  have hr1_ne_half : r₁ ≠ (1 / 2 : ℝ) := by
    intro h; have := hquad_eval (1 / 2); rw [h] at this; linarith
  have hr2_ne_half : r₂ ≠ (1 / 2 : ℝ) := by
    intro h; have := hquad_eval (1 / 2); rw [h] at this; linarith
  have hr1_ne_5 : r₁ ≠ 5 := by
    intro h; have := hquad_eval 5; rw [h] at this
    have h9 : (2 : ℝ) * (n : ℝ) = 9 := by linarith
    have h9n : 2 * n = 9 := by exact_mod_cast h9
    omega
  have hr2_ne_5 : r₂ ≠ 5 := by
    intro h; have := hquad_eval 5; rw [h] at this
    have h9 : (2 : ℝ) * (n : ℝ) = 9 := by linarith
    have h9n : 2 * n = 9 := by exact_mod_cast h9
    omega
  have hr1_ne_r2 : r₁ ≠ r₂ := by intro h; dsimp [r₁, r₂] at h; linarith
  have hrm : ∀ μ : ℝ, (starSemigraph n).laplacianMatrix.charpoly.rootMultiplicity μ =
      (if μ = 0 then 1 else 0) + (if μ = 1 / 2 then n - 1 else 0) +
      (if μ = 5 then 1 else 0) + (if μ = r₁ then 1 else 0) + (if μ = r₂ then 1 else 0) := by
    intro μ
    rw [hchar]
    have hne : ∀ a : ℝ, (X - C a : Polynomial ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero
    have hpne : (X - C (1 / 2 : ℝ)) ^ (n - 1) ≠ 0 := pow_ne_zero _ (hne _)
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (hne 0) hpne) (hne 5)) (hne r₁)) (hne r₂)),
      Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (hne 0) hpne)
        (hne 5)) (hne r₁)),
      Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (hne 0) hpne) (hne 5)),
      Polynomial.rootMultiplicity_mul (mul_ne_zero (hne 0) hpne),
      rootMultiplicity_X_sub_C_pow_eq,
      Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C]
  simp_rw [card_laplacianEigenvalues_eq_rootMultiplicity, hrm]
  have h0_half : (0 : ℝ) ≠ 1 / 2 := by norm_num
  have h0_5 : (0 : ℝ) ≠ 5 := by norm_num
  have hhalf_5 : (1 / 2 : ℝ) ≠ 5 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [↓reduceIte, h0_half, h0_5, hr1_ne_0.symm, hr2_ne_0.symm, add_zero]
  · simp only [h0_half.symm, ↓reduceIte, hhalf_5, hr1_ne_half.symm, hr2_ne_half.symm, zero_add,
      add_zero]
  · simp only [h0_5.symm, hhalf_5.symm, ↓reduceIte, hr1_ne_5.symm, hr2_ne_5.symm, zero_add,
      add_zero]
  · simp only [hr1_ne_0, hr1_ne_half, hr1_ne_5, ↓reduceIte, hr1_ne_r2, zero_add, add_zero]
  · simp only [hr2_ne_0, hr2_ne_half, hr2_ne_5, hr1_ne_r2.symm, ↓reduceIte, zero_add]

/-- For `n = 5`, the maximum vertex degree of `S^3_{2, 5}` is `9 / 2`. -/
theorem starSemigraph_five_maxDegree : (starSemigraph 5).maxDegree = 9 / 2 := by
  apply le_antisymm
  · obtain ⟨v, hv⟩ := (starSemigraph 5).exists_degree_eq_maxDegree
    rw [← hv, starSemigraph_degree_entry (by omega : 1 ≤ 5)]
    split_ifs <;> norm_num
  · have h0 := (starSemigraph 5).degree_le_maxDegree ⟨0, by omega⟩
    rw [starSemigraph_degree_entry (by omega : 1 ≤ 5)] at h0
    norm_num at h0
    exact h0

/-- For `n = 5`, the largest Laplacian eigenvalue of `S^3_{2, 5}` is strictly less than `Δ + 1`
(specifically `< 11 / 2`). -/
theorem starSemigraph_five_maxEigenvalue_lt :
    (starSemigraph 5).maxLaplacianEigenvalue < (starSemigraph 5).maxDegree + 1 := by
  rw [starSemigraph_five_maxDegree]
  set μ := (starSemigraph 5).maxLaplacianEigenvalue
  have hμ_eq : μ = (starSemigraph 5).laplacianEigenvalues
      (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin 8))).rev := by
    rw [show μ = (starSemigraph 5).maxLaplacianEigenvalue from rfl,
      Semigraph.maxLaplacianEigenvalue_eq_eigenvalues₀_zero,
      Semigraph.laplacianEigenvalues_def, Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀]
  have hroot : (starSemigraph 5).laplacianMatrix.charpoly.IsRoot μ := by
    rw [hμ_eq]
    exact laplacianEigenvalues_isRoot_charpoly (starSemigraph 5) _
  rw [Polynomial.IsRoot, starSemigraph_charpoly (by omega : 1 ≤ 5)] at hroot
  change (X * (X - C (1 / 2 : ℝ)) ^ (5 - 1) * starCubicPoly 5).eval μ = 0 at hroot
  rw [starCubicPoly_eq_mul] at hroot
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C] at hroot
  by_contra hge
  push Not at hge
  have h1 : μ ≠ 0 := by linarith
  have h2 : (μ - 1 / 2) ^ (5 - 1) ≠ 0 := pow_ne_zero _ (by linarith)
  have h3 : μ - 5 ≠ 0 := by linarith
  have h4 : μ ^ 2 - ((5 : ℝ) + 7) / 2 * μ + ((5 : ℝ) + 3) / 2 ≠ 0 := by
    have : μ ^ 2 - ((5 : ℝ) + 7) / 2 * μ + ((5 : ℝ) + 3) / 2 = (μ - 3) ^ 2 - 5 := by ring
    rw [this]; nlinarith
  exact mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h3 h4) hroot

end

end Papers.arxiv_2307_03209
