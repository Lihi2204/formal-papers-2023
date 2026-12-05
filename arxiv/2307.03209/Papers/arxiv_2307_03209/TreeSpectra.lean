module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pralhad M. Shinde, "Laplacian Spectra of
   Semigraphs", arXiv:2307.03209, https://arxiv.org/abs/2307.03209. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03209.StarSpectra
import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Laplacian Spectrum of the Rooted 3-Uniform Semigraph Tree `T^3_n`

This module formalizes Section 4.1 of Pralhad M. Shinde, *Laplacian Spectra of Semigraphs*
(`arXiv:2307.03209`):

- The rooted 3-uniform semigraph tree `T^3_n` (`rootedTreeSemigraph n`, `main.tex:438-471`),
  its connectivity, exact Laplacian matrix entries (confirming the negative off-diagonal signs
  used in `λ I - L` at `main.tex:480-491`), and its characteristic polynomial and Laplacian
  spectrum with exact multiplicities (Lemma 4.2, `main.tex:473-503`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2307_03209

open scoped BigOperators Matrix
open Polynomial

public section

/-! ### Rooted 3-Uniform Semigraph Tree `T^3_n` (`main.tex:438-471`) -/

private lemma treeBranchEdge_nodup (n : ℕ) (i : Fin n) :
    ([(⟨0, by omega⟩ : Fin (2 * n + 1)), ⟨2 * i.1 + 1, by omega⟩,
      ⟨2 * i.1 + 2, by omega⟩]).Nodup := by
  simp [Fin.ext_iff]

/-- The `i`-th 3-vertex branch edge `(v₁, v_{2i}, v_{2i+1})` of `T^3_n`, represented on
`Fin (2 * n + 1)` as `[0, 2*i + 1, 2*i + 2]`. -/
def treeBranchEdge (n : ℕ) (i : Fin n) : SemigraphEdge (Fin (2 * n + 1)) :=
  SemigraphEdge.mk [⟨0, by omega⟩, ⟨2 * i.1 + 1, by omega⟩, ⟨2 * i.1 + 2, by omega⟩]
    (by simp) (treeBranchEdge_nodup n i)

private lemma mem_treeBranchEdge_iff (n : ℕ) (i : Fin n) (v : Fin (2 * n + 1)) :
    v ∈ treeBranchEdge n i ↔ v.1 = 0 ∨ v.1 = 2 * i.1 + 1 ∨ v.1 = 2 * i.1 + 2 := by
  rw [treeBranchEdge, SemigraphEdge.mem_mk]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]

/-- The rooted 3-uniform semigraph tree `T^3_n` on `2n + 1` vertices with `n` 3-edges sharing the
root `0 = v₁` (`main.tex:438-471`). -/
def rootedTreeSemigraph (n : ℕ) : Semigraph (Fin (2 * n + 1)) where
  edges := Finset.univ.image (treeBranchEdge n)
  linear := by
    intro e₁ he₁ e₂ he₂ hne
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at he₁ he₂
    rcases he₁ with ⟨i₁, rfl⟩
    rcases he₂ with ⟨i₂, rfl⟩
    have hi : i₁.1 ≠ i₂.1 := fun h ↦ hne (congrArg (treeBranchEdge n) (Fin.ext h))
    have hsub : (treeBranchEdge n i₁).toFinset ∩ (treeBranchEdge n i₂).toFinset ⊆
        {(⟨0, by omega⟩ : Fin (2 * n + 1))} := by
      intro x hx
      rw [Finset.mem_inter, SemigraphEdge.mem_toFinset, SemigraphEdge.mem_toFinset,
        mem_treeBranchEdge_iff, mem_treeBranchEdge_iff] at hx
      rw [Finset.mem_singleton]
      exact Fin.ext (by dsimp; omega)
    calc ((treeBranchEdge n i₁).toFinset ∩ (treeBranchEdge n i₂).toFinset).card
        ≤ ({(⟨0, by omega⟩ : Fin (2 * n + 1))} : Finset (Fin (2 * n + 1))).card :=
          Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _

/-- The rooted 3-uniform semigraph tree `T^3_n` is connected for all `n ≥ 1`. -/
theorem rootedTreeSemigraph_isConnected {n : ℕ} (hn : 1 ≤ n) :
    (rootedTreeSemigraph n).IsConnected := by
  have : Nontrivial (Fin (2 * n + 1)) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  rw [Semigraph.isConnected_iff_adjGraph_connected]
  refine ⟨fun u v ↦ ?_⟩
  let v0 : Fin (2 * n + 1) := ⟨0, by omega⟩
  have h0 : ∀ w : Fin (2 * n + 1), (rootedTreeSemigraph n).adjGraph.Reachable v0 w := by
    intro w
    by_cases hw0 : w.1 = 0
    · have hw : w = v0 := Fin.ext hw0
      rw [hw]
    · apply SimpleGraph.Adj.reachable
      rw [Semigraph.adjGraph_adj, Semigraph.adjacent_iff]
      let i : Fin n := ⟨(w.1 - 1) / 2, by omega⟩
      refine ⟨fun h ↦ hw0 (congrArg Fin.val h).symm,
        treeBranchEdge n i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_, ?_⟩
      · rw [mem_treeBranchEdge_iff]; exact Or.inl rfl
      · rw [mem_treeBranchEdge_iff]; dsimp [i]; omega
  exact (h0 u).symm.trans (h0 v)

private lemma rootedTreeSemigraph_not_isMiddleEnd (n : ℕ) (v : Fin (2 * n + 1)) :
    ¬ (rootedTreeSemigraph n).IsMiddleEnd v := by
  rw [Semigraph.isMiddleEnd_iff]
  rintro ⟨⟨e₁, he₁, hmid⟩, ⟨e₂, he₂, hend⟩⟩
  simp only [rootedTreeSemigraph, Finset.mem_image, Finset.mem_univ, true_and] at he₁ he₂
  rcases he₁ with ⟨i₁, rfl⟩
  rcases he₂ with ⟨i₂, rfl⟩
  rw [SemigraphEdge.isMiddle_iff] at hmid
  have hm1 := (mem_treeBranchEdge_iff n i₁ v).mp hmid.1
  have hne1 : v.1 ≠ 0 ∧ v.1 ≠ 2 * i₁.1 + 2 := by
    have h := hmid.2
    rw [treeBranchEdge, SemigraphEdge.isEnd_mk] at h
    simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton,
      Fin.ext_iff] at h
    push Not at h
    exact h
  have hv_odd : v.1 = 2 * i₁.1 + 1 := by omega
  rw [treeBranchEdge, SemigraphEdge.isEnd_mk] at hend
  simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton,
    Fin.ext_iff] at hend
  omega

private lemma edgeDist_treeBranchEdge_zero_odd (n : ℕ) (i : Fin n) :
    (treeBranchEdge n i).edgeDist ⟨0, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ = 1 := by
  simp [treeBranchEdge, Fin.ext_iff]

private lemma edgeDist_treeBranchEdge_zero_even (n : ℕ) (i : Fin n) :
    (treeBranchEdge n i).edgeDist ⟨0, by omega⟩ ⟨2 * i.1 + 2, by omega⟩ = 2 := by
  simp [treeBranchEdge, Fin.ext_iff]

private lemma edgeDist_treeBranchEdge_odd_even (n : ℕ) (i : Fin n) :
    (treeBranchEdge n i).edgeDist ⟨2 * i.1 + 1, by omega⟩ ⟨2 * i.1 + 2, by omega⟩ = 1 := by
  simp [treeBranchEdge, Fin.ext_iff]

private lemma rootedTreeSemigraph_adjMatrix_entry (n : ℕ) (u v : Fin (2 * n + 1)) :
    (rootedTreeSemigraph n).adjMatrix u v =
      if u = v then 0
      else if (u.1 = 0 ∧ v.1 % 2 = 1) ∨ (v.1 = 0 ∧ u.1 % 2 = 1) then 1
      else if (u.1 = 0 ∧ v.1 ≠ 0 ∧ v.1 % 2 = 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0 ∧ u.1 % 2 = 0) then 2
      else if (u.1 % 2 = 1 ∧ v.1 = u.1 + 1) ∨ (v.1 % 2 = 1 ∧ u.1 = v.1 + 1) then 1
      else 0 := by
  by_cases huv : u = v
  · subst huv; simp
  have huv' : u.1 ≠ v.1 := fun h ↦ huv (Fin.ext h)
  simp only [huv, ↓reduceIte]
  have hweight : ∀ (i : Fin n), u ∈ treeBranchEdge n i → v ∈ treeBranchEdge n i →
      (rootedTreeSemigraph n).adjMatrix u v = ((treeBranchEdge n i).edgeDist u v : ℝ) := by
    intro i hu hv
    rw [(rootedTreeSemigraph n).adjMatrix_eq_edgeWeight
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hu hv huv, Semigraph.edgeWeight_def]
    simp [hu, hv, huv, rootedTreeSemigraph_not_isMiddleEnd]
  by_cases h1 : (u.1 = 0 ∧ v.1 % 2 = 1) ∨ (v.1 = 0 ∧ u.1 % 2 = 1)
  · simp only [h1, ↓reduceIte]
    rcases h1 with ⟨hu0, hvodd⟩ | ⟨hv0, huodd⟩
    · let i : Fin n := ⟨(v.1 - 1) / 2, by omega⟩
      rw [hweight i ((mem_treeBranchEdge_iff n i u).mpr (Or.inl hu0))
        ((mem_treeBranchEdge_iff n i v).mpr (Or.inr (Or.inl (by dsimp [i]; omega))))]
      have hd : (treeBranchEdge n i).edgeDist u v = 1 := by
        have hu : u = ⟨0, by omega⟩ := Fin.ext hu0
        have hv : v = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        exact (congrArg₂ (treeBranchEdge n i).edgeDist hu hv).trans
          (edgeDist_treeBranchEdge_zero_odd n i)
      rw [hd]; norm_num
    · let i : Fin n := ⟨(u.1 - 1) / 2, by omega⟩
      rw [hweight i ((mem_treeBranchEdge_iff n i u).mpr (Or.inr (Or.inl (by dsimp [i]; omega))))
        ((mem_treeBranchEdge_iff n i v).mpr (Or.inl hv0))]
      have hd : (treeBranchEdge n i).edgeDist u v = 1 := by
        rw [SemigraphEdge.edgeDist_symm]
        have hv : v = ⟨0, by omega⟩ := Fin.ext hv0
        have hu : u = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        exact (congrArg₂ (treeBranchEdge n i).edgeDist hv hu).trans
          (edgeDist_treeBranchEdge_zero_odd n i)
      rw [hd]; norm_num
  simp only [h1, ↓reduceIte]
  by_cases h2 : (u.1 = 0 ∧ v.1 ≠ 0 ∧ v.1 % 2 = 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0 ∧ u.1 % 2 = 0)
  · simp only [h2, ↓reduceIte]
    rcases h2 with ⟨hu0, hvne, hveven⟩ | ⟨hv0, hune, hueven⟩
    · let i : Fin n := ⟨(v.1 - 2) / 2, by omega⟩
      rw [hweight i ((mem_treeBranchEdge_iff n i u).mpr (Or.inl hu0))
        ((mem_treeBranchEdge_iff n i v).mpr (Or.inr (Or.inr (by dsimp [i]; omega))))]
      have hd : (treeBranchEdge n i).edgeDist u v = 2 := by
        have hu : u = ⟨0, by omega⟩ := Fin.ext hu0
        have hv : v = ⟨2 * i.1 + 2, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        exact (congrArg₂ (treeBranchEdge n i).edgeDist hu hv).trans
          (edgeDist_treeBranchEdge_zero_even n i)
      rw [hd]; norm_num
    · let i : Fin n := ⟨(u.1 - 2) / 2, by omega⟩
      rw [hweight i ((mem_treeBranchEdge_iff n i u).mpr (Or.inr (Or.inr (by dsimp [i]; omega))))
        ((mem_treeBranchEdge_iff n i v).mpr (Or.inl hv0))]
      have hd : (treeBranchEdge n i).edgeDist u v = 2 := by
        rw [SemigraphEdge.edgeDist_symm]
        have hv : v = ⟨0, by omega⟩ := Fin.ext hv0
        have hu : u = ⟨2 * i.1 + 2, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        exact (congrArg₂ (treeBranchEdge n i).edgeDist hv hu).trans
          (edgeDist_treeBranchEdge_zero_even n i)
      rw [hd]; norm_num
  simp only [h2, ↓reduceIte]
  by_cases h3 : (u.1 % 2 = 1 ∧ v.1 = u.1 + 1) ∨ (v.1 % 2 = 1 ∧ u.1 = v.1 + 1)
  · simp only [h3, ↓reduceIte]
    rcases h3 with ⟨huodd, hvsucc⟩ | ⟨hvodd, husucc⟩
    · let i : Fin n := ⟨(u.1 - 1) / 2, by omega⟩
      rw [hweight i ((mem_treeBranchEdge_iff n i u).mpr (Or.inr (Or.inl (by dsimp [i]; omega))))
        ((mem_treeBranchEdge_iff n i v).mpr (Or.inr (Or.inr (by dsimp [i]; omega))))]
      have hd : (treeBranchEdge n i).edgeDist u v = 1 := by
        have hu : u = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        have hv : v = ⟨2 * i.1 + 2, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        exact (congrArg₂ (treeBranchEdge n i).edgeDist hu hv).trans
          (edgeDist_treeBranchEdge_odd_even n i)
      rw [hd]; norm_num
    · let i : Fin n := ⟨(v.1 - 1) / 2, by omega⟩
      rw [hweight i ((mem_treeBranchEdge_iff n i u).mpr (Or.inr (Or.inr (by dsimp [i]; omega))))
        ((mem_treeBranchEdge_iff n i v).mpr (Or.inr (Or.inl (by dsimp [i]; omega))))]
      have hd : (treeBranchEdge n i).edgeDist u v = 1 := by
        rw [SemigraphEdge.edgeDist_symm]
        have hv : v = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        have hu : u = ⟨2 * i.1 + 2, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        exact (congrArg₂ (treeBranchEdge n i).edgeDist hv hu).trans
          (edgeDist_treeBranchEdge_odd_even n i)
      rw [hd]; norm_num
  · simp only [h3, ↓reduceIte]
    refine (rootedTreeSemigraph n).adjMatrix_eq_zero_of_not_adjacent ?_
    rw [Semigraph.adjacent_iff]
    rintro ⟨_, e, he, hu, hv⟩
    simp only [rootedTreeSemigraph, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with ⟨i, rfl⟩
    rw [mem_treeBranchEdge_iff] at hu hv
    omega

private lemma rootedTreeSemigraph_adjMatrix_of_ne (n : ℕ) {u v : Fin (2 * n + 1)}
    (hne : u.1 ≠ v.1) :
    (rootedTreeSemigraph n).adjMatrix u v =
      if (u.1 = 0 ∧ v.1 % 2 = 1) ∨ (v.1 = 0 ∧ u.1 % 2 = 1) then 1
      else if (u.1 = 0 ∧ v.1 ≠ 0 ∧ v.1 % 2 = 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0 ∧ u.1 % 2 = 0) then 2
      else if (u.1 % 2 = 1 ∧ v.1 = u.1 + 1) ∨ (v.1 % 2 = 1 ∧ u.1 = v.1 + 1) then 1
      else 0 := by
  rw [rootedTreeSemigraph_adjMatrix_entry]
  simp only [Fin.ne_of_val_ne hne, ↓reduceIte]

/-- Equivalence partitioning `Fin (2 * n + 1)` into the root `Unit` and the `n` 2-vertex
branch blocks `Fin 2 × Fin n` (matching `Matrix.blockDiagonal`). -/
private def treeVertexEquiv (n : ℕ) : Fin (2 * n + 1) ≃ Unit ⊕ (Fin 2 × Fin n) where
  toFun v :=
    if h : v.1 = 0 then Sum.inl ()
    else Sum.inr (⟨(v.1 - 1) % 2, by omega⟩, ⟨(v.1 - 1) / 2, by omega⟩)
  invFun
    | Sum.inl () => ⟨0, by omega⟩
    | Sum.inr (a, i) => ⟨2 * i.1 + a.1 + 1, by omega⟩
  left_inv v := by
    by_cases h : v.1 = 0
    · simp only [h, ↓reduceDIte]; exact Fin.ext h.symm
    · simp only [h, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
  right_inv
    | Sum.inl () => by simp
    | Sum.inr (a, i) => by
        have h : 2 * i.1 + a.1 + 1 ≠ 0 := by omega
        simp only [h, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
        fin_cases a <;> constructor <;> dsimp <;> omega

private lemma rootedTreeSemigraph_degree_entry (n : ℕ) (u : Fin (2 * n + 1)) :
    (rootedTreeSemigraph n).degree u =
      if u.1 = 0 then 3 * (n : ℝ)
      else if u.1 % 2 = 1 then 2
      else 3 := by
  rw [Semigraph.degree_def, ← (treeVertexEquiv n).symm.sum_comp, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_prod_type_right]
  simp_rw [Fin.sum_univ_two]
  let v0 : Fin (2 * n + 1) := ⟨0, by omega⟩
  change (rootedTreeSemigraph n).adjMatrix u v0 +
      ∑ i : Fin n, ((rootedTreeSemigraph n).adjMatrix u ⟨2 * i.1 + 0 + 1, by omega⟩ +
        (rootedTreeSemigraph n).adjMatrix u ⟨2 * i.1 + 1 + 1, by omega⟩) = _
  by_cases hu0 : u.1 = 0
  · have ha0 : (rootedTreeSemigraph n).adjMatrix u v0 = 0 := by
      rw [Fin.ext (show u.1 = v0.1 from hu0)]; exact (rootedTreeSemigraph n).adjMatrix_diag _
    have hai : ∀ i : Fin n,
        (rootedTreeSemigraph n).adjMatrix u ⟨2 * i.1 + 0 + 1, by omega⟩ +
          (rootedTreeSemigraph n).adjMatrix u ⟨2 * i.1 + 1 + 1, by omega⟩ = 3 := by
      intro i
      have h1 : (rootedTreeSemigraph n).adjMatrix u ⟨2 * i.1 + 0 + 1, by omega⟩ = 1 := by
        rw [rootedTreeSemigraph_adjMatrix_of_ne n (by dsimp; omega)]
        have hm : (2 * i.1 + 0 + 1) % 2 = 1 := by omega
        simp [hu0, hm]
      have h2 : (rootedTreeSemigraph n).adjMatrix u ⟨2 * i.1 + 1 + 1, by omega⟩ = 2 := by
        rw [rootedTreeSemigraph_adjMatrix_of_ne n (by dsimp; omega)]
        have hm : (2 * i.1 + 1 + 1) % 2 = 0 := by omega
        simp [hu0, hm]
      rw [h1, h2]; norm_num
    rw [ha0, Finset.sum_congr rfl (fun i _ ↦ hai i)]
    simp only [hu0, ↓reduceIte, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  · let i₀ : Fin n := ⟨(u.1 - 1) / 2, by omega⟩
    by_cases huodd : u.1 % 2 = 1
    · have ha0 : (rootedTreeSemigraph n).adjMatrix u v0 = 1 := by
        rw [rootedTreeSemigraph_adjMatrix_of_ne n (by dsimp [v0]; omega)]
        simp [huodd, v0]
      have hai : ∀ i : Fin n,
          (rootedTreeSemigraph n).adjMatrix u ⟨2 * i.1 + 0 + 1, by omega⟩ +
            (rootedTreeSemigraph n).adjMatrix u ⟨2 * i.1 + 1 + 1, by omega⟩ =
          if i = i₀ then 1 else 0 := by
        intro i
        have h1 : (rootedTreeSemigraph n).adjMatrix u ⟨2 * i.1 + 0 + 1, by omega⟩ = 0 := by
          by_cases heq : u.1 = 2 * i.1 + 0 + 1
          · have hu_eq : u = ⟨2 * i.1 + 0 + 1, by omega⟩ := Fin.ext heq
            rw [hu_eq]; exact (rootedTreeSemigraph n).adjMatrix_diag _
          · rw [rootedTreeSemigraph_adjMatrix_of_ne n heq]
            have h1' : ¬ ((u.1 = 0 ∧ (2 * i.1 + 0 + 1) % 2 = 1) ∨
                (2 * i.1 + 0 + 1 = 0 ∧ u.1 % 2 = 1)) := by omega
            have h2' : ¬ ((u.1 = 0 ∧ 2 * i.1 + 0 + 1 ≠ 0 ∧ (2 * i.1 + 0 + 1) % 2 = 0) ∨
                (2 * i.1 + 0 + 1 = 0 ∧ u.1 ≠ 0 ∧ u.1 % 2 = 0)) := by omega
            have h3' : ¬ ((u.1 % 2 = 1 ∧ 2 * i.1 + 0 + 1 = u.1 + 1) ∨
                ((2 * i.1 + 0 + 1) % 2 = 1 ∧ u.1 = 2 * i.1 + 0 + 1 + 1)) := by omega
            simp only [h1', h2', h3', ↓reduceIte]
        have h2 : (rootedTreeSemigraph n).adjMatrix u ⟨2 * i.1 + 1 + 1, by omega⟩ =
            if i = i₀ then 1 else 0 := by
          rw [rootedTreeSemigraph_adjMatrix_of_ne n (by dsimp; omega)]
          have h1' : ¬ ((u.1 = 0 ∧ (2 * i.1 + 1 + 1) % 2 = 1) ∨
              (2 * i.1 + 1 + 1 = 0 ∧ u.1 % 2 = 1)) := by omega
          have h2' : ¬ ((u.1 = 0 ∧ 2 * i.1 + 1 + 1 ≠ 0 ∧ (2 * i.1 + 1 + 1) % 2 = 0) ∨
              (2 * i.1 + 1 + 1 = 0 ∧ u.1 ≠ 0 ∧ u.1 % 2 = 0)) := by omega
          simp only [h1', h2', ↓reduceIte]
          by_cases hi : i = i₀
          · subst hi
            have h3' : (u.1 % 2 = 1 ∧ 2 * i₀.1 + 1 + 1 = u.1 + 1) ∨
                ((2 * i₀.1 + 1 + 1) % 2 = 1 ∧ u.1 = 2 * i₀.1 + 1 + 1 + 1) := by
              left; dsimp [i₀]; omega
            simp only [h3', ↓reduceIte]
          · have hne' : 2 * i.1 + 1 + 1 ≠ u.1 + 1 := fun h ↦
              hi (Fin.ext (by dsimp [i₀]; omega))
            have h3' : ¬ ((u.1 % 2 = 1 ∧ 2 * i.1 + 1 + 1 = u.1 + 1) ∨
                ((2 * i.1 + 1 + 1) % 2 = 1 ∧ u.1 = 2 * i.1 + 1 + 1 + 1)) := by omega
            simp only [h3', hi, ↓reduceIte]
        rw [h1, h2, zero_add]
      rw [ha0, Finset.sum_congr rfl (fun i _ ↦ hai i)]
      simp only [hu0, huodd, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]; norm_num
    · have hueven : u.1 % 2 = 0 := by omega
      have ha0 : (rootedTreeSemigraph n).adjMatrix u v0 = 2 := by
        rw [rootedTreeSemigraph_adjMatrix_of_ne n (by dsimp [v0]; omega)]
        simp [hu0, hueven, v0]
      have hai : ∀ i : Fin n,
          (rootedTreeSemigraph n).adjMatrix u ⟨2 * i.1 + 0 + 1, by omega⟩ +
            (rootedTreeSemigraph n).adjMatrix u ⟨2 * i.1 + 1 + 1, by omega⟩ =
          if i = i₀ then 1 else 0 := by
        intro i
        have h2 : (rootedTreeSemigraph n).adjMatrix u ⟨2 * i.1 + 1 + 1, by omega⟩ = 0 := by
          by_cases heq : u.1 = 2 * i.1 + 1 + 1
          · have hu_eq : u = ⟨2 * i.1 + 1 + 1, by omega⟩ := Fin.ext heq
            rw [hu_eq]; exact (rootedTreeSemigraph n).adjMatrix_diag _
          · rw [rootedTreeSemigraph_adjMatrix_of_ne n heq]
            have h1' : ¬ ((u.1 = 0 ∧ (2 * i.1 + 1 + 1) % 2 = 1) ∨
                (2 * i.1 + 1 + 1 = 0 ∧ u.1 % 2 = 1)) := by omega
            have h2' : ¬ ((u.1 = 0 ∧ 2 * i.1 + 1 + 1 ≠ 0 ∧ (2 * i.1 + 1 + 1) % 2 = 0) ∨
                (2 * i.1 + 1 + 1 = 0 ∧ u.1 ≠ 0 ∧ u.1 % 2 = 0)) := by omega
            have h3' : ¬ ((u.1 % 2 = 1 ∧ 2 * i.1 + 1 + 1 = u.1 + 1) ∨
                ((2 * i.1 + 1 + 1) % 2 = 1 ∧ u.1 = 2 * i.1 + 1 + 1 + 1)) := by omega
            simp only [h1', h2', h3', ↓reduceIte]
        have h1 : (rootedTreeSemigraph n).adjMatrix u ⟨2 * i.1 + 0 + 1, by omega⟩ =
            if i = i₀ then 1 else 0 := by
          rw [rootedTreeSemigraph_adjMatrix_of_ne n (by dsimp; omega)]
          have h1' : ¬ ((u.1 = 0 ∧ (2 * i.1 + 0 + 1) % 2 = 1) ∨
              (2 * i.1 + 0 + 1 = 0 ∧ u.1 % 2 = 1)) := by omega
          have h2' : ¬ ((u.1 = 0 ∧ 2 * i.1 + 0 + 1 ≠ 0 ∧ (2 * i.1 + 0 + 1) % 2 = 0) ∨
              (2 * i.1 + 0 + 1 = 0 ∧ u.1 ≠ 0 ∧ u.1 % 2 = 0)) := by omega
          simp only [h1', h2', ↓reduceIte]
          by_cases hi : i = i₀
          · subst hi
            have h3' : (u.1 % 2 = 1 ∧ 2 * i₀.1 + 0 + 1 = u.1 + 1) ∨
                ((2 * i₀.1 + 0 + 1) % 2 = 1 ∧ u.1 = 2 * i₀.1 + 0 + 1 + 1) := by
              right; dsimp [i₀]; omega
            simp only [h3', ↓reduceIte]
          · have hne' : u.1 ≠ 2 * i.1 + 0 + 1 + 1 := fun h ↦
              hi (Fin.ext (by dsimp [i₀]; omega))
            have h3' : ¬ ((u.1 % 2 = 1 ∧ 2 * i.1 + 0 + 1 = u.1 + 1) ∨
                ((2 * i.1 + 0 + 1) % 2 = 1 ∧ u.1 = 2 * i.1 + 0 + 1 + 1)) := by omega
            simp only [h3', hi, ↓reduceIte]
        rw [h1, h2, add_zero]
      rw [ha0, Finset.sum_congr rfl (fun i _ ↦ hai i)]
      simp only [hu0, huodd, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]; norm_num

/-- Exact entries of the Laplacian matrix of the rooted 3-uniform semigraph tree `T^3_n`
(`main.tex:458-491`). -/
theorem rootedTreeSemigraph_laplacianMatrix_apply (n : ℕ) (u v : Fin (2 * n + 1)) :
    (rootedTreeSemigraph n).laplacianMatrix u v =
      if u = v then
        if u.1 = 0 then 3 * (n : ℝ)
        else if u.1 % 2 = 1 then 2
        else 3
      else if (u.1 = 0 ∧ v.1 % 2 = 1) ∨ (v.1 = 0 ∧ u.1 % 2 = 1) then -1
      else if (u.1 = 0 ∧ v.1 ≠ 0 ∧ v.1 % 2 = 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0 ∧ u.1 % 2 = 0) then -2
      else if (u.1 % 2 = 1 ∧ v.1 = u.1 + 1) ∨ (v.1 % 2 = 1 ∧ u.1 = v.1 + 1) then -1
      else 0 := by
  rw [Semigraph.laplacianMatrix_apply, rootedTreeSemigraph_degree_entry n,
    rootedTreeSemigraph_adjMatrix_entry n]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte, zero_sub]
    split_ifs <;> ring

/-! ### Lemma 4.2: Characteristic Polynomial and Spectrum of `T^3_n` (`main.tex:473-503`) -/

/-- The Laplacian characteristic polynomial of the rooted 3-uniform semigraph tree `T^3_n` for
`n ≥ 1`. -/
theorem rootedTreeSemigraph_charpoly {n : ℕ} (hn : 1 ≤ n) :
    (rootedTreeSemigraph n).laplacianMatrix.charpoly =
      X * (X ^ 2 - C 5 * X + C 5) ^ (n - 1) *
        (X ^ 2 - C (3 * (n : ℝ) + 5) * X + C (10 * (n : ℝ) + 5)) := by
  let A : Matrix Unit Unit (Polynomial ℝ) := Matrix.of fun _ _ ↦ X - C (3 * (n : ℝ))
  let K : Matrix (Fin 2) (Fin 2) (Polynomial ℝ) := !![X - C 2, 1; 1, X - C 3]
  let B : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) (Polynomial ℝ) :=
    Matrix.blockDiagonal (fun _ : Fin n ↦ K)
  let u₁ : Unit → Polynomial ℝ := fun _ ↦ 1
  let w : Fin 2 → Polynomial ℝ := ![1, C 2]
  let u₂ : Fin 2 × Fin n → Polynomial ℝ := fun p ↦ w p.1
  have hreindex :
      (rootedTreeSemigraph n).laplacianMatrix.charmatrix.reindex
          (treeVertexEquiv n) (treeVertexEquiv n) =
        Matrix.fromBlocks A (Matrix.vecMulVec u₁ u₂) (Matrix.vecMulVec u₂ u₁) B := by
    refine Matrix.ext fun x y ↦ ?_
    rcases x with ⟨⟩ | ⟨a, i⟩ <;> rcases y with ⟨⟩ | ⟨b, j⟩
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.charmatrix_apply, rootedTreeSemigraph_laplacianMatrix_apply, treeVertexEquiv,
        Equiv.coe_fn_symm_mk, A, Matrix.of_apply, Matrix.diagonal_apply_eq, ↓reduceIte]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.vecMulVec_apply, Matrix.charmatrix_apply, rootedTreeSemigraph_laplacianMatrix_apply,
        treeVertexEquiv, Equiv.coe_fn_symm_mk, u₁, one_mul, u₂]
      fin_cases b
      · have hm : (2 * j.1 + 0 + 1) % 2 = 1 := by omega
        simp [hm, w]
      · have hm : (2 * j.1 + 1 + 1) % 2 = 0 := by omega
        simp [hm, w]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.vecMulVec_apply, Matrix.charmatrix_apply, rootedTreeSemigraph_laplacianMatrix_apply,
        treeVertexEquiv, Equiv.coe_fn_symm_mk, u₁, mul_one, u₂]
      fin_cases a
      · have hm : (2 * i.1 + 0 + 1) % 2 = 1 := by omega
        simp [hm, w]
      · have hm : (2 * i.1 + 1 + 1) % 2 = 0 := by omega
        simp [hm, w]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.charmatrix_apply, rootedTreeSemigraph_laplacianMatrix_apply, treeVertexEquiv,
        Equiv.coe_fn_symm_mk, B, Matrix.blockDiagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        fin_cases a <;> fin_cases b
        · have hm : (2 * i.1 + 0 + 1) % 2 = 1 := by omega
          simp [hm, K]
        · have hne : (⟨2 * i.1 + 0 + 1, by omega⟩ : Fin (2 * n + 1)) ≠
              ⟨2 * i.1 + 1 + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have hm1 : (2 * i.1 + 0 + 1) % 2 = 1 := by omega
          have heq : 2 * i.1 + 1 + 1 = 2 * i.1 + 0 + 1 + 1 := by omega
          simp [hne, hm1, heq, K]
        · have hne : (⟨2 * i.1 + 1 + 1, by omega⟩ : Fin (2 * n + 1)) ≠
              ⟨2 * i.1 + 0 + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have hm1 : (2 * i.1 + 0 + 1) % 2 = 1 := by omega
          have heq : 2 * i.1 + 1 + 1 = 2 * i.1 + 0 + 1 + 1 := by omega
          simp [hne, hm1, heq, K]
        · have hm : (2 * i.1 + 1 + 1) % 2 ≠ 1 := by omega
          simp [hm, K]
      · simp only [hij, ↓reduceIte]
        have hi : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        have ha : a.1 < 2 := a.2
        have hb : b.1 < 2 := b.2
        have hne : (⟨2 * i.1 + a.1 + 1, by omega⟩ : Fin (2 * n + 1)) ≠
            ⟨2 * j.1 + b.1 + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have h1' : ¬ ((2 * i.1 + a.1 + 1 = 0 ∧ (2 * j.1 + b.1 + 1) % 2 = 1) ∨
            (2 * j.1 + b.1 + 1 = 0 ∧ (2 * i.1 + a.1 + 1) % 2 = 1)) := by omega
        have h2' : ¬ ((2 * i.1 + a.1 + 1 = 0 ∧ 2 * j.1 + b.1 + 1 ≠ 0 ∧
              (2 * j.1 + b.1 + 1) % 2 = 0) ∨
            (2 * j.1 + b.1 + 1 = 0 ∧ 2 * i.1 + a.1 + 1 ≠ 0 ∧
              (2 * i.1 + a.1 + 1) % 2 = 0)) := by omega
        have h3' : ¬ (((2 * i.1 + a.1 + 1) % 2 = 1 ∧ 2 * j.1 + b.1 + 1 = 2 * i.1 + a.1 + 1 + 1) ∨
            ((2 * j.1 + b.1 + 1) % 2 = 1 ∧ 2 * i.1 + a.1 + 1 = 2 * j.1 + b.1 + 1 + 1)) := by omega
        simp only [hne, h1', h2', h3', ↓reduceIte, map_zero, sub_zero]
        exact Matrix.diagonal_apply_ne _ hne
  have hdet_eq : (rootedTreeSemigraph n).laplacianMatrix.charpoly =
      A.det * B.det - (u₁ ⬝ᵥ (A.adjugate *ᵥ u₁)) * (u₂ ⬝ᵥ (B.adjugate *ᵥ u₂)) := by
    rw [Matrix.charpoly, ← Matrix.det_reindex_self (treeVertexEquiv n), hreindex]
    exact Matrix.det_fromBlocks_vecMulVec A B u₁ u₁ u₂ u₂
  have hAdet : A.det = X - C (3 * (n : ℝ)) := by
    rw [Matrix.det_unique]; rfl
  have hAquad : u₁ ⬝ᵥ (A.adjugate *ᵥ u₁) = 1 := by
    have hAadj : A.adjugate = 1 := by
      refine Matrix.ext fun ⟨⟩ ⟨⟩ ↦ ?_
      rw [Matrix.adjugate_apply]
      simp [Matrix.det_unique]
    simp [hAadj, dotProduct, Matrix.mulVec, u₁]
  have hKdet : K.det = X ^ 2 - C 5 * X + C 5 := by
    rw [Matrix.det_fin_two]
    apply Polynomial.funext; intro x; simp [K]; ring
  have hBdet : B.det = (X ^ 2 - C 5 * X + C 5) ^ n := by
    rw [Matrix.det_blockDiagonal]
    simp [hKdet]
  have hBdet_ne : B.det ≠ 0 := by
    rw [hBdet]
    apply pow_ne_zero
    intro h
    have h0 := congrArg (Polynomial.eval (0 : ℝ)) h
    simp at h0
  have hBadj : B.adjugate =
      Matrix.blockDiagonal (fun _ : Fin n ↦ K.det ^ (n - 1) • K.adjugate) := by
    let Q := Matrix.blockDiagonal (fun _ : Fin n ↦ K.det ^ (n - 1) • K.adjugate)
    have hQB : Q * B = B.det • 1 := by
      dsimp [Q, B]
      rw [← Matrix.blockDiagonal_mul]
      have hblock : (fun _ : Fin n ↦ K.det ^ (n - 1) • K.adjugate * K) =
          fun _ : Fin n ↦ B.det • (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℝ)) := by
        funext _
        rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, ← pow_succ,
          Nat.sub_add_cancel hn, hBdet, hKdet]
      rw [hblock]
      refine Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_
      simp only [Matrix.blockDiagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Prod.mk.injEq]
      by_cases hij : i = j
      · subst hij; simp [hBdet, hKdet]
      · simp [hij]
    have hdiff : (Q - B.adjugate) * B = 0 := by
      rw [sub_mul, hQB, Matrix.adjugate_mul, sub_self]
    have hsmul : B.det • (Q - B.adjugate) = 0 := by
      calc B.det • (Q - B.adjugate) = (Q - B.adjugate) * (B.det • 1) := by simp
        _ = (Q - B.adjugate) * (B * B.adjugate) := by rw [Matrix.mul_adjugate]
        _ = ((Q - B.adjugate) * B) * B.adjugate := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hdiff, Matrix.zero_mul]
    refine Matrix.ext fun p q ↦ ?_
    have hpq := congrArg (fun M : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) (Polynomial ℝ) ↦ M p q)
      hsmul
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul] at hpq
    have hsub0 : Q p q - B.adjugate p q = 0 :=
      (mul_eq_zero.mp hpq).resolve_left hBdet_ne
    exact (sub_eq_zero.mp hsub0).symm
  have hKquad : w ⬝ᵥ (K.adjugate *ᵥ w) = C 5 * X - C 15 := by
    rw [show K = !![X - C 2, 1; 1, X - C 3] from rfl, Matrix.adjugate_fin_two_of]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, w, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.of_apply]
    apply Polynomial.funext; intro x; simp; ring
  have hBquad : u₂ ⬝ᵥ (B.adjugate *ᵥ u₂) =
      C (n : ℝ) * (X ^ 2 - C 5 * X + C 5) ^ (n - 1) * (C 5 * X - C 15) := by
    rw [hBadj]
    have hmul : ∀ (a : Fin 2) (i : Fin n),
        (Matrix.blockDiagonal (fun _ : Fin n ↦ K.det ^ (n - 1) • K.adjugate) *ᵥ u₂) (a, i) =
          K.det ^ (n - 1) * (K.adjugate *ᵥ w) a := by
      intro a i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right,
        Matrix.blockDiagonal_apply, Matrix.smul_apply, smul_eq_mul, u₂]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Fin.sum_univ_two]; ring
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_step :
        u₂ ⬝ᵥ (Matrix.blockDiagonal (fun _ : Fin n ↦ K.det ^ (n - 1) • K.adjugate) *ᵥ u₂) =
          ∑ _ : Fin n, K.det ^ (n - 1) * (w ⬝ᵥ (K.adjugate *ᵥ w)) := by
      simp only [dotProduct, Fintype.sum_prod_type_right, hmul, u₂]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [Fin.sum_univ_two]; ring
    rw [hsum_step, hKquad, hKdet, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Polynomial.C_eq_natCast]
    ring
  rw [hdet_eq, hAdet, hAquad, hBdet, hBquad, one_mul]
  have hpow : (X ^ 2 - C (5 : ℝ) * X + C 5) ^ n =
      (X ^ 2 - C (5 : ℝ) * X + C 5) * (X ^ 2 - C (5 : ℝ) * X + C 5) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [hpow]
  have hfac :
      (X - C (3 * (n : ℝ))) *
          ((X ^ 2 - C (5 : ℝ) * X + C 5) * (X ^ 2 - C (5 : ℝ) * X + C 5) ^ (n - 1)) -
        C (n : ℝ) * (X ^ 2 - C (5 : ℝ) * X + C 5) ^ (n - 1) * (C 5 * X - C 15) =
      (X ^ 2 - C (5 : ℝ) * X + C 5) ^ (n - 1) *
        ((X - C (3 * (n : ℝ))) * (X ^ 2 - C (5 : ℝ) * X + C 5) - C (n : ℝ) * (C 5 * X - C 15)) := by
    ring
  rw [hfac]
  have hinner :
      (X - C (3 * (n : ℝ))) * (X ^ 2 - C (5 : ℝ) * X + C 5) - C (n : ℝ) * (C 5 * X - C 15) =
      X * (X ^ 2 - C (3 * (n : ℝ) + 5) * X + C (10 * (n : ℝ) + 5)) := by
    apply Polynomial.funext; intro x; simp; ring
  rw [hinner]; ring

/-- Exact Laplacian eigenvalue multiplicities of the rooted 3-uniform semigraph tree `T^3_n` for
`n ≥ 1`. -/
theorem rootedTreeSemigraph_spectrum_multiplicities {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun i ↦ (rootedTreeSemigraph n).laplacianEigenvalues i = 0).card = 1 ∧
    (Finset.univ.filter fun i ↦
      (rootedTreeSemigraph n).laplacianEigenvalues i = (5 - Real.sqrt 5) / 2).card = n - 1 ∧
    (Finset.univ.filter fun i ↦
      (rootedTreeSemigraph n).laplacianEigenvalues i = (5 + Real.sqrt 5) / 2).card = n - 1 ∧
    (Finset.univ.filter fun i ↦
      (rootedTreeSemigraph n).laplacianEigenvalues i =
        ((3 * (n : ℝ) + 5) - Real.sqrt (9 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 5)) / 2).card = 1 ∧
    (Finset.univ.filter fun i ↦
      (rootedTreeSemigraph n).laplacianEigenvalues i =
        ((3 * (n : ℝ) + 5) + Real.sqrt (9 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 5)) / 2).card = 1 := by
  set a₁ : ℝ := (5 - Real.sqrt 5) / 2
  set a₂ : ℝ := (5 + Real.sqrt 5) / 2
  set b₁ : ℝ := ((3 * (n : ℝ) + 5) - Real.sqrt (9 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 5)) / 2
  set b₂ : ℝ := ((3 * (n : ℝ) + 5) + Real.sqrt (9 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 5)) / 2
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdisc_pos : 0 < 9 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 5 := by nlinarith
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqb : (Real.sqrt (9 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 5)) ^ 2 =
      9 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 5 := Real.sq_sqrt (le_of_lt hdisc_pos)
  have hf1 : X ^ 2 - C 5 * X + C 5 = (X - C a₁) * (X - C a₂) := by
    apply Polynomial.funext; intro x
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, a₁, a₂]
    nlinarith
  have hf2 : X ^ 2 - C (3 * (n : ℝ) + 5) * X + C (10 * (n : ℝ) + 5) =
      (X - C b₁) * (X - C b₂) := by
    apply Polynomial.funext; intro x
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, b₁, b₂]
    nlinarith
  have hchar : (rootedTreeSemigraph n).laplacianMatrix.charpoly =
      (X - C 0) * (X - C a₁) ^ (n - 1) * (X - C a₂) ^ (n - 1) * (X - C b₁) * (X - C b₂) := by
    rw [rootedTreeSemigraph_charpoly hn, hf1, hf2, mul_pow]
    simp only [map_zero, sub_zero]; ring
  have ha_eval : ∀ x : ℝ, (x - a₁) * (x - a₂) = x ^ 2 - 5 * x + 5 := by
    intro x
    have h := congrArg (Polynomial.eval x) hf1
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at h
    exact h.symm
  have hb_eval : ∀ x : ℝ, (x - b₁) * (x - b₂) =
      x ^ 2 - (3 * (n : ℝ) + 5) * x + (10 * (n : ℝ) + 5) := by
    intro x
    have h := congrArg (Polynomial.eval x) hf2
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at h
    exact h.symm
  have ha1_ne_0 : a₁ ≠ 0 := by intro h; have := ha_eval 0; rw [h] at this; norm_num at this
  have ha2_ne_0 : a₂ ≠ 0 := by intro h; have := ha_eval 0; rw [h] at this; norm_num at this
  have hb1_ne_0 : b₁ ≠ 0 := by intro h; have := hb_eval 0; rw [h] at this; linarith
  have hb2_ne_0 : b₂ ≠ 0 := by intro h; have := hb_eval 0; rw [h] at this; linarith
  have ha1_ne_a2 : a₁ ≠ a₂ := by
    intro h; dsimp [a₁, a₂] at h
    have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hb1_ne_b2 : b₁ ≠ b₂ := by
    intro h; dsimp [b₁, b₂] at h
    have hpos : 0 < Real.sqrt (9 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 5) := Real.sqrt_pos.mpr hdisc_pos
    linarith
  have hnot_common : ∀ x : ℝ, (x - a₁) * (x - a₂) = 0 → (x - b₁) * (x - b₂) = 0 → False := by
    intro x hax hbx
    rw [ha_eval] at hax
    rw [hb_eval] at hbx
    have hsub : 3 * (n : ℝ) * x = 10 * (n : ℝ) := by linarith
    have hx : x = 10 / 3 := by
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      apply mul_left_cancel₀ hn0
      linarith
    rw [hx] at hax; norm_num at hax
  have ha1_ne_b1 : a₁ ≠ b₁ := fun h ↦ hnot_common a₁ (by simp) (by rw [h]; simp)
  have ha1_ne_b2 : a₁ ≠ b₂ := fun h ↦ hnot_common a₁ (by simp) (by rw [h]; simp)
  have ha2_ne_b1 : a₂ ≠ b₁ := fun h ↦ hnot_common a₂ (by simp) (by rw [h]; simp)
  have ha2_ne_b2 : a₂ ≠ b₂ := fun h ↦ hnot_common a₂ (by simp) (by rw [h]; simp)
  have hrm : ∀ μ : ℝ, (rootedTreeSemigraph n).laplacianMatrix.charpoly.rootMultiplicity μ =
      (if μ = 0 then 1 else 0) + (if μ = a₁ then n - 1 else 0) +
      (if μ = a₂ then n - 1 else 0) + (if μ = b₁ then 1 else 0) +
      (if μ = b₂ then 1 else 0) := by
    intro μ
    rw [hchar]
    have hne : ∀ c : ℝ, (X - C c : Polynomial ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero
    have hp1 : (X - C a₁) ^ (n - 1) ≠ 0 := pow_ne_zero _ (hne _)
    have hp2 : (X - C a₂) ^ (n - 1) ≠ 0 := pow_ne_zero _ (hne _)
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (hne 0) hp1) hp2) (hne b₁)) (hne b₂)),
      Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (hne 0) hp1) hp2)
        (hne b₁)),
      Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (hne 0) hp1) hp2),
      Polynomial.rootMultiplicity_mul (mul_ne_zero (hne 0) hp1),
      rootMultiplicity_X_sub_C_pow_eq, rootMultiplicity_X_sub_C_pow_eq,
      Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_X_sub_C]
  simp_rw [card_laplacianEigenvalues_eq_rootMultiplicity, hrm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [↓reduceIte, ha1_ne_0.symm, ha2_ne_0.symm, hb1_ne_0.symm, hb2_ne_0.symm, add_zero]
  · simp only [ha1_ne_0, ↓reduceIte, ha1_ne_a2, ha1_ne_b1, ha1_ne_b2, zero_add, add_zero]
  · simp only [ha2_ne_0, ha1_ne_a2.symm, ↓reduceIte, ha2_ne_b1, ha2_ne_b2, zero_add, add_zero]
  · simp only [hb1_ne_0, ha1_ne_b1.symm, ha2_ne_b1.symm, ↓reduceIte, hb1_ne_b2, zero_add, add_zero]
  · simp only [hb2_ne_0, ha1_ne_b2.symm, ha2_ne_b2.symm, hb1_ne_b2.symm, ↓reduceIte, zero_add]

end

end Papers.arxiv_2307_03209
