module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Distribution of
   signless Laplacian eigenvalues and graph invariants", arXiv:2312.04797,
   https://arxiv.org/abs/2312.04797, DOI: https://doi.org/10.1016/j.laa.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SignlessInterlacing
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Papers.arxiv_2312_04797.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Interlacing Preliminaries, Equitable Quotient Spectra, and Diameter-Three Graphs

This module formalizes the matrix and signless Laplacian interlacing preliminaries, equitable
quotient matrix theory (including counterexamples and repairs for two source discrepancies), the
spectral
analysis of $G_{n, 3, 2, a}$, and the diameter-three eigenvalue bound of `arXiv:2312.04797` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_04797.weyl_inequality`, `Papers.arxiv_2312_04797.cauchy_interlacing`,
  `Papers.arxiv_2312_04797.signlessLap_edge_interlacing`,
  `Papers.arxiv_2312_04797.signlessLap_vertex_delete_bound`: Hermitian and signless Laplacian
  interlacing preliminaries.
* `Papers.arxiv_2312_04797.signlessQuotientMatrix`,
  `Papers.arxiv_2312_04797.IsStrictlyUpperEquitable`,
  `Papers.arxiv_2312_04797.IsEquitableSignlessPartition`,
  `Papers.arxiv_2312_04797.erratum_strictlyUpperEquitable_spectrum_not_subset`,
  `Papers.arxiv_2312_04797.equitable_quotient_spectrum_subset`: signless Laplacian quotient
  matrices, paw-graph counterexample to strictly upper-triangular equitability, and repaired
  quotient spectrum inclusion.
* `Papers.arxiv_2312_04797.erratum_graphGndra_six_three_one_one`,
  `Papers.arxiv_2312_04797.signlessLapEigenvalues_graphGndra_six_three_two_one`,
  `Papers.arxiv_2312_04797.signlessLapEigenvalues_graphGndra_three_two`: disproof of the $r = 1$
  typo on $G_{6, 3, 1, 1}$, repaired calculation on $G_{6, 3, 2, 1}$, and spectrum of
  $G_{n, 3, 2, a}$.
* `Papers.arxiv_2312_04797.signlessLapEigenvalues_graphGndt_three_two`,
  `Papers.arxiv_2312_04797.exists_spanning_gndt_or_gndra_of_diam_three`,
  `Papers.arxiv_2312_04797.signlessLapEigenvalueCount_diam_three_ge_two`: spectrum of
  $G_{n, 3, 2}$, spanning supergraphs for diameter-three graphs, and sharp lower bound
  $m_G[0, n - 3) \ge 2$ for $n \ge 7$.

## Source correspondence & errata

* `main.tex` lines 102–143, lines 154–155 and 195–255
  (`\label{Cn}`(iv)–(v)), and lines 715–743.
* **Erratum 1 (`arXiv:2312.04797v2` line 138)**: constant row sums on $1 \le i < j$
  alone do not imply quotient spectrum inclusion
  (`erratum_strictlyUpperEquitable_spectrum_not_subset` on `pawGraph`);
  `equitable_quotient_spectrum_subset` proves `\label{quo}` under equitability on all $(i, j)$.
* **Erratum 2 (`arXiv:2312.04797v2` line 154, `\label{Cn}`(iv))**: $G_{6, 3, 1, 1}$ violates
  $2 \le r \le d - 1$ (`erratum_graphGndra_six_three_one_one`: $q_4(G_{6, 3, 1, 1}) = 2 \ne 3$);
  `signlessLapEigenvalues_graphGndra_six_three_two_one` proves the intended $r = 2$ statement.
-/

public section

namespace Papers.arxiv_2312_04797

open SimpleGraph Matrix
open scoped Matrix Polynomial Finset

/-! ### 1. Matrix and Signless Laplacian Interlacing Preliminaries -/

/-- Weyl's upper eigenvalue inequality for Hermitian matrices: whenever `i.val + j.val = k.val`,
`(hA.add hB).eigenvalues₀ k ≤ hA.eigenvalues₀ i + hB.eigenvalues₀ j`. -/
theorem weyl_inequality {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j k : Fin (Fintype.card n)} (hijk : i.val + j.val = k.val) :
    (hA.add hB).eigenvalues₀ k ≤ hA.eigenvalues₀ i + hB.eigenvalues₀ j :=
  hA.eigenvalues₀_add_le hB hijk.le

/-- Cauchy's eigenvalue interlacing theorem for principal submatrices of Hermitian matrices. -/
theorem cauchy_interlacing {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {M : Matrix n n 𝕜} (hM : M.IsHermitian) (f : m ↪ n)
    (i : Fin (Fintype.card m)) :
    hM.eigenvalues₀ ⟨Fintype.card n - Fintype.card m + i.val, by
        have := Fintype.card_le_of_embedding f; omega⟩ ≤ (hM.submatrix f).eigenvalues₀ i ∧
      (hM.submatrix f).eigenvalues₀ i ≤
        hM.eigenvalues₀ (Fin.castLE (Fintype.card_le_of_embedding f) i) := by
  refine ⟨?_, hM.eigenvalues₀_submatrix_le f i⟩
  convert hM.eigenvalues₀_le_eigenvalues₀_submatrix f i using 2
  ext; dsimp only [Fin.val_cast, Fin.val_addNat]; omega

/-- Edge-deletion interlacing for ordered signless Laplacian eigenvalues when `e ∈ G.edgeSet`. -/
theorem signlessLap_edge_interlacing {V : Type*} [Fintype V] (G : SimpleGraph V)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (∀ i : Fin (Fintype.card V),
      (G.deleteEdges {e}).signlessLapEigenvalues i ≤ G.signlessLapEigenvalues i) ∧
    (∀ (i : ℕ) (hi : i + 1 < Fintype.card V),
      G.signlessLapEigenvalues ⟨i + 1, hi⟩ ≤
        (G.deleteEdges {e}).signlessLapEigenvalues ⟨i, Nat.lt_of_succ_lt hi⟩) := by
  classical
  refine ⟨G.signlessLapEigenvalues_deleteEdges_singleton_le e, fun i hi ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hab : G.Adj u v := G.mem_edgeSet.mp he
    let K : SimpleGraph V := G \ G.deleteEdges {s(u, v)}
    have hK_adj : ∀ x y : V, K.Adj x y ↔ s(x, y) = s(u, v) := fun x y ↦ by
      simp only [K, sdiff_adj, deleteEdges_adj, Set.mem_singleton_iff, not_and, not_not]
      exact ⟨fun ⟨hxy, h⟩ ↦ h hxy,
        fun h ↦ ⟨G.mem_edgeSet.mp (h.symm ▸ G.mem_edgeSet.mpr hab), fun _ ↦ h⟩⟩
    let w : V → ℝ := Pi.single u 1 + Pi.single v 1
    have hK_eq : K.signlessLapMatrix ℝ = Matrix.vecMulVec w w := by
      ext x y
      simp only [Matrix.vecMulVec_apply, w, Pi.add_apply, Pi.single_apply]
      by_cases hxy : x = y
      · subst hxy
        rw [signlessLapMatrix_apply_eq, ← card_neighborFinset_eq_degree, show
          K.neighborFinset x = if x = u then {v} else if x = v then {u} else ∅ by
            ext z; simp only [mem_neighborFinset, hK_adj, Sym2.eq_iff]
            have := G.ne_of_adj hab
            by_cases x = u <;> by_cases x = v <;> by_cases z = u <;> by_cases z = v <;> simp_all]
        have := G.ne_of_adj hab
        by_cases x = u <;> by_cases x = v <;> simp_all
      · rw [signlessLapMatrix_apply_ne K ℝ hxy]; simp only [hK_adj, Sym2.eq_iff]
        by_cases x = u <;> by_cases x = v <;> by_cases y = u <;> by_cases y = v <;> simp_all
    have hadd : G.signlessLapMatrix ℝ =
        (G.deleteEdges {s(u, v)}).signlessLapMatrix ℝ + K.signlessLapMatrix ℝ := by
      rw [← signlessLapMatrix_sub_of_le (G.deleteEdges_le {s(u, v)}), add_sub_cancel]
    have hK_zero : (K.isHermitian_signlessLapMatrix ℝ).eigenvalues₀ ⟨1, by omega⟩ = 0 :=
      K.posSemidef_signlessLapMatrix.eigenvalues₀_eq_zero_of_rank_le
        (hK_eq ▸ Matrix.rank_vecMulVec_le w w) ⟨1, by omega⟩ le_rfl
    have hweyl := weyl_inequality ((G.deleteEdges {s(u, v)}).isHermitian_signlessLapMatrix ℝ)
      (K.isHermitian_signlessLapMatrix ℝ)
      (i := ⟨i, Nat.lt_of_succ_lt hi⟩) (j := ⟨1, by omega⟩) (k := ⟨i + 1, hi⟩) rfl
    rw [hK_zero, add_zero] at hweyl
    rw [signlessLapEigenvalues_apply, signlessLapEigenvalues_apply]
    have hcongr : ∀ (M₁ M₂ : Matrix V V ℝ) (_ : M₁ = M₂) (h₁ : M₁.IsHermitian)
        (h₂ : M₂.IsHermitian), h₁.eigenvalues₀ ⟨i + 1, hi⟩ = h₂.eigenvalues₀ ⟨i + 1, hi⟩ := by
      rintro M₁ _ rfl _ _; rfl
    exact hcongr _ _ hadd _ _ ▸ hweyl

private lemma card_compl_singleton_add_one {V : Type*} [Fintype V] (v : V)
    [Fintype ({v}ᶜ : Set V)] : Fintype.card ({v}ᶜ : Set V) + 1 = Fintype.card V := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset V)) (· ∈ ({v}ᶜ : Set V))
  rwa [Finset.card_univ, ← Fintype.card_subtype (· ∈ ({v}ᶜ : Set V)),
    show (Finset.univ.filter fun x : V ↦ ¬x ∈ ({v}ᶜ : Set V)) = {v} by ext x; simp,
    Finset.card_singleton] at hpart

/-- Single-vertex deletion upper bound `q_{i + 1}(G) ≤ q_i(G - v) + 1` for signless Laplacian
eigenvalues. -/
theorem signlessLap_vertex_delete_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype ({v}ᶜ : Set V)] {i : ℕ} (hi : i + 1 < Fintype.card V) :
    G.signlessLapEigenvalues ⟨i + 1, hi⟩ ≤
      (G.induce ({v}ᶜ : Set V)).signlessLapEigenvalues
        ⟨i, by have := card_compl_singleton_add_one v; omega⟩ + 1 :=
  G.signlessLapEigenvalues_succ_le_induce_compl_singleton_add_one v hi

/-! ### 2. Quotient Matrices of `Q(G)`, Erratum 1, and Repaired Spectrum Inclusion -/

/-- The quotient matrix of `G.signlessLapMatrix ℝ` with respect to a partition `π : V → Fin m`,
whose `(i, j)`-entry is the average row sum from fiber `i` into fiber `j`. -/
noncomputable def signlessQuotientMatrix {V : Type*} [Fintype V] (G : SimpleGraph V) {m : ℕ}
    (π : V → Fin m) : Matrix (Fin m) (Fin m) ℝ :=
  let _ := Classical.decEq V; let _ := Classical.decRel G.Adj
  Matrix.of fun i j ↦
    ((Finset.univ.filter (fun u : V ↦ π u = i)).card : ℝ)⁻¹ *
      ∑ u ∈ Finset.univ.filter (fun u : V ↦ π u = i),
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), G.signlessLapMatrix ℝ u v

theorem signlessQuotientMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (π : V → Fin m) :
    signlessQuotientMatrix G π = Matrix.of fun i j ↦
      ((Finset.univ.filter (fun u : V ↦ π u = i)).card : ℝ)⁻¹ *
        ∑ u ∈ Finset.univ.filter (fun u : V ↦ π u = i),
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), G.signlessLapMatrix ℝ u v := by
  unfold signlessQuotientMatrix; congr!

@[simp]
theorem signlessQuotientMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (π : V → Fin m) (i j : Fin m) :
    signlessQuotientMatrix G π i j =
      ((Finset.univ.filter (fun u : V ↦ π u = i)).card : ℝ)⁻¹ *
        ∑ u ∈ Finset.univ.filter (fun u : V ↦ π u = i),
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), G.signlessLapMatrix ℝ u v := by
  rw [signlessQuotientMatrix_def, Matrix.of_apply]

/-- The literal strictly upper-triangular row-sum condition (`i < j` only) written in the
preliminary discussion of quotient matrices. -/
def IsStrictlyUpperEquitable {V : Type*} [Fintype V] (G : SimpleGraph V) {m : ℕ}
    (π : V → Fin m) : Prop :=
  let _ := Classical.decEq V; let _ := Classical.decRel G.Adj
  ∀ ⦃i j : Fin m⦄, i < j → ∀ ⦃u₁ u₂ : V⦄, π u₁ = i → π u₂ = i →
    (∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), G.signlessLapMatrix ℝ u₁ v) =
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), G.signlessLapMatrix ℝ u₂ v

theorem isStrictlyUpperEquitable_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (π : V → Fin m) :
    IsStrictlyUpperEquitable G π =
      ∀ ⦃i j : Fin m⦄, i < j → ∀ ⦃u₁ u₂ : V⦄, π u₁ = i → π u₂ = i →
        (∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), G.signlessLapMatrix ℝ u₁ v) =
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), G.signlessLapMatrix ℝ u₂ v := by
  unfold IsStrictlyUpperEquitable; congr!

@[simp]
theorem isStrictlyUpperEquitable_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (π : V → Fin m) :
    IsStrictlyUpperEquitable G π ↔
      ∀ ⦃i j : Fin m⦄, i < j → ∀ ⦃u₁ u₂ : V⦄, π u₁ = i → π u₂ = i →
        (∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), G.signlessLapMatrix ℝ u₁ v) =
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), G.signlessLapMatrix ℝ u₂ v :=
  of_eq (isStrictlyUpperEquitable_def G π)

/-- Equitable partition predicate for `G.signlessLapMatrix ℝ`: for all block pairs `i, j : Fin m`,
every vertex `u` in fiber `i` has the same row sum of `Q(G)` into fiber `j`. -/
def IsEquitableSignlessPartition {V : Type*} [Fintype V] (G : SimpleGraph V) {m : ℕ}
    (π : V → Fin m) : Prop :=
  let _ := Classical.decEq V; let _ := Classical.decRel G.Adj
  ∀ (i j : Fin m) ⦃u₁ u₂ : V⦄, π u₁ = i → π u₂ = i →
    (∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), G.signlessLapMatrix ℝ u₁ v) =
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), G.signlessLapMatrix ℝ u₂ v

theorem isEquitableSignlessPartition_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (π : V → Fin m) :
    IsEquitableSignlessPartition G π =
      ∀ (i j : Fin m) ⦃u₁ u₂ : V⦄, π u₁ = i → π u₂ = i →
        (∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), G.signlessLapMatrix ℝ u₁ v) =
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), G.signlessLapMatrix ℝ u₂ v := by
  unfold IsEquitableSignlessPartition; congr!

@[simp]
theorem isEquitableSignlessPartition_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (π : V → Fin m) :
    IsEquitableSignlessPartition G π ↔
      ∀ (i j : Fin m) ⦃u₁ u₂ : V⦄, π u₁ = i → π u₂ = i →
        (∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), G.signlessLapMatrix ℝ u₁ v) =
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), G.signlessLapMatrix ℝ u₂ v :=
  of_eq (isEquitableSignlessPartition_def G π)

/-- Every equitable signless partition satisfies `Matrix.IsEquitablePartition` with quotient
`signlessQuotientMatrix G π`. -/
theorem IsEquitableSignlessPartition.isEquitablePartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} {π : V → Fin m}
    (heq : IsEquitableSignlessPartition G π) :
    Matrix.IsEquitablePartition π (signlessQuotientMatrix G π) (G.signlessLapMatrix ℝ) := by
  rw [isEquitableSignlessPartition_iff] at heq
  intro u j
  rw [signlessQuotientMatrix_apply]
  have hmem : u ∈ Finset.univ.filter (fun w : V ↦ π w = π u) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
  have hcard_ne : ((Finset.univ.filter (fun w : V ↦ π w = π u)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨u, hmem⟩).ne'
  have hsum :
      (∑ w ∈ Finset.univ.filter (fun w : V ↦ π w = π u),
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), G.signlessLapMatrix ℝ w v) =
        ((Finset.univ.filter (fun w : V ↦ π w = π u)).card : ℝ) *
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), G.signlessLapMatrix ℝ u v := by
    rw [Finset.sum_congr rfl fun w hw ↦ heq (π u) j (Finset.mem_filter.mp hw).2 rfl,
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum, inv_mul_cancel_left₀ hcard_ne]

/-- Repaired equitable quotient spectrum inclusion: if `π : V → Fin m` is surjective and
`IsEquitableSignlessPartition G π` holds, then `(signlessQuotientMatrix G π).charpoly` divides
`(G.signlessLapMatrix ℝ).charpoly` and every root of `(signlessQuotientMatrix G π).charpoly` is a
signless Laplacian eigenvalue of `G`. -/
theorem equitable_quotient_spectrum_subset {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    {π : V → Fin m} (hπ : Function.Surjective π) (heq : IsEquitableSignlessPartition G π) :
    (let _ := Classical.decEq V; let _ := Classical.decRel G.Adj
      (signlessQuotientMatrix G π).charpoly ∣ (G.signlessLapMatrix ℝ).charpoly) ∧
    {μ : ℝ | (signlessQuotientMatrix G π).charpoly.IsRoot μ} ⊆
      Set.range G.signlessLapEigenvalues := by
  classical
  have hpart := heq.isEquitablePartition
  refine ⟨hpart.charpoly_dvd hπ, fun μ hμ ↦ ?_⟩
  rw [← G.isRoot_charpoly_signlessLapMatrix_iff]
  exact hpart.isRoot_charpoly hπ hμ

/-- The 4-vertex paw graph on `Fin 4`, with edges `{0, 1}`, `{0, 2}`, `{1, 2}`, and `{1, 3}`. -/
def pawGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    u ≠ v ∧ ((u.val = 0 ∧ (v.val = 1 ∨ v.val = 2)) ∨
      (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2)) ∨
      (u.val = 1 ∧ (v.val = 2 ∨ v.val = 3)) ∨
      (v.val = 1 ∧ (u.val = 2 ∨ u.val = 3)))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem pawGraph_def :
    pawGraph.Adj = fun u v ↦
      u ≠ v ∧ ((u.val = 0 ∧ (v.val = 1 ∨ v.val = 2)) ∨
        (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2)) ∨
        (u.val = 1 ∧ (v.val = 2 ∨ v.val = 3)) ∨
        (v.val = 1 ∧ (u.val = 2 ∨ u.val = 3))) := by rfl

@[simp]
theorem pawGraph_adj (u v : Fin 4) :
    pawGraph.Adj u v ↔
      u ≠ v ∧ ((u.val = 0 ∧ (v.val = 1 ∨ v.val = 2)) ∨
        (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2)) ∨
        (u.val = 1 ∧ (v.val = 2 ∨ v.val = 3)) ∨
        (v.val = 1 ∧ (u.val = 2 ∨ u.val = 3))) := by rfl

instance instDecidableRelPawGraphAdj : DecidableRel pawGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (pawGraph_adj u v).symm

/-- Two-cell partition `![0, 1, 1, 1]` of `pawGraph` into `{0}` and `{1, 2, 3}`. -/
def pawPartition : Fin 4 → Fin 2 := ![0, 1, 1, 1]

theorem pawPartition_def : pawPartition = ![0, 1, 1, 1] := by rfl

@[simp]
theorem pawPartition_apply (u : Fin 4) :
    pawPartition u = (![0, 1, 1, 1] : Fin 4 → Fin 2) u := by rfl

/-- Disproof of quotient spectrum inclusion under `IsStrictlyUpperEquitable` alone: `pawGraph` is
connected, `pawPartition` is surjective and satisfies `IsStrictlyUpperEquitable`, `4` is an
eigenvalue of `signlessQuotientMatrix pawGraph pawPartition`, yet `4` is not a signless Laplacian
eigenvalue of `pawGraph`. -/
theorem erratum_strictlyUpperEquitable_spectrum_not_subset :
    pawGraph.Connected ∧
      Function.Surjective pawPartition ∧
      IsStrictlyUpperEquitable pawGraph pawPartition ∧
      (signlessQuotientMatrix pawGraph pawPartition).charpoly.IsRoot 4 ∧
      (4 : ℝ) ∈ spectrum ℝ (signlessQuotientMatrix pawGraph pawPartition) ∧
      ¬(pawGraph.signlessLapMatrix ℝ).charpoly.IsRoot 4 ∧
      (4 : ℝ) ∉ Set.range pawGraph.signlessLapEigenvalues := by
  have hconn : pawGraph.Connected := by
    have h1 : ∀ u : Fin 4, pawGraph.Reachable 1 u := fun u ↦ by
      fin_cases u
      · exact (show pawGraph.Adj 1 0 by decide).reachable
      · exact Reachable.refl 1
      · exact (show pawGraph.Adj 1 2 by decide).reachable
      · exact (show pawGraph.Adj 1 3 by decide).reachable
    exact ⟨fun u v ↦ (h1 u).symm.trans (h1 v)⟩
  have hsurj : Function.Surjective pawPartition := fun b ↦ by
    fin_cases b <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  have hupper : IsStrictlyUpperEquitable pawGraph pawPartition := by
    rw [isStrictlyUpperEquitable_iff]; intro i j hij u₁ u₂ hu₁ hu₂
    have hi0 : i = 0 := by fin_cases i <;> fin_cases j <;> simp_all
    subst hi0
    have hu₁0 : u₁ = 0 := by fin_cases u₁ <;> simp [pawPartition_apply] at hu₁; rfl
    have hu₂0 : u₂ = 0 := by fin_cases u₂ <;> simp [pawPartition_apply] at hu₂; rfl
    rw [hu₁0, hu₂0]
  have hdeg : ∀ u : Fin 4, pawGraph.degree u = (![2, 3, 2, 1] : Fin 4 → ℕ) u := fun u ↦ by
    fin_cases u <;> decide
  have hf : ∀ b : Fin 2, (Finset.univ.filter fun u : Fin 4 ↦ pawPartition u = b) =
      if b = 0 then {0} else {1, 2, 3} := fun b ↦ by fin_cases b <;> decide
  have hB : signlessQuotientMatrix pawGraph pawPartition = !![2, 2; 2 / 3, 10 / 3] := by
    ext i j; rw [signlessQuotientMatrix_apply, hf i, hf j]
    fin_cases i <;> fin_cases j <;>
      simp [signlessLapMatrix_def, degMatrix, adjMatrix_apply, hdeg] <;> norm_num
  have hrootB : (signlessQuotientMatrix pawGraph pawPartition).charpoly.IsRoot 4 := by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, hB, Matrix.det_fin_two]
    simp [Matrix.scalar_apply]; norm_num
  have hspecB : (4 : ℝ) ∈ spectrum ℝ (signlessQuotientMatrix pawGraph pawPartition) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hrootB
  have hnotRootQ : ¬(pawGraph.signlessLapMatrix ℝ).charpoly.IsRoot 4 := by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, Matrix.det_fin_four]
    simp [Matrix.scalar_apply, signlessLapMatrix_def, degMatrix, adjMatrix_apply, hdeg]; norm_num
  have hnotRange : (4 : ℝ) ∉ Set.range pawGraph.signlessLapEigenvalues := by
    rwa [← pawGraph.isRoot_charpoly_signlessLapMatrix_iff]
  exact ⟨hconn, hsurj, hupper, hrootB, hspecB, hnotRootQ, hnotRange⟩

/-! ### 3. Private Root-Location and Block-Equitable Helpers -/

private lemma exists_root_Ioo_of_neg_pos {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (ha : p.eval a < 0) (hb : 0 < p.eval b) : ∃ r ∈ Set.Ioo a b, p.IsRoot r :=
  let ⟨r, hr, hev⟩ := intermediate_value_Ioo hab.le p.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (p.eval a) (p.eval b) from ⟨ha, hb⟩)
  ⟨r, hr, hev⟩

private lemma exists_root_Ioo_of_pos_neg {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (ha : 0 < p.eval a) (hb : p.eval b < 0) : ∃ r ∈ Set.Ioo a b, p.IsRoot r :=
  let ⟨r, hr, hev⟩ := intermediate_value_Ioo' hab.le p.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (p.eval b) (p.eval a) from ⟨hb, ha⟩)
  ⟨r, hr, hev⟩

private lemma multiset_ofList_le_of_nodup {L : List ℝ} {s : Multiset ℝ}
    (hnodup : L.Nodup) (hmem : ∀ r ∈ L, r ∈ s) : Multiset.ofList L ≤ s := by
  induction L with
  | nil => exact Multiset.zero_le s
  | cons a tl ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp
      (ih hnodup.2 fun r hr ↦ hmem r (List.mem_cons_of_mem a hr))
    have ha_u : a ∈ u := (Multiset.mem_add.mp (hmem a List.mem_cons_self)).resolve_left
      fun h1 ↦ hnodup.1 (Multiset.mem_coe.mp h1)
    obtain ⟨u', rfl⟩ := Multiset.exists_cons_of_mem ha_u
    exact Multiset.le_iff_exists_add.mpr ⟨u', by simp [← Multiset.cons_coe, add_comm]⟩

private lemma roots_eq_of_chain_isRoot {p : ℝ[X]} {L : List ℝ} (hp : p ≠ 0)
    (hdeg : p.natDegree = L.length) (hchain : List.IsChain (· > ·) L)
    (hroot : ∀ r ∈ L, p.IsRoot r) : p.roots = Multiset.ofList L := by
  have hnodup : L.Nodup := (List.isChain_iff_pairwise.mp hchain).imp ne_of_gt
  have hle : Multiset.ofList L ≤ p.roots :=
    multiset_ofList_le_of_nodup hnodup fun r hr ↦ (Polynomial.mem_roots hp).mpr (hroot r hr)
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hle
  have hcard := p.card_roots'
  rw [hu, Multiset.card_add, Multiset.coe_card, hdeg] at hcard
  have hu0 : u = 0 := Multiset.card_eq_zero.mp (by omega)
  rw [hu, hu0, add_zero]

private lemma roots_four_of_alternating {p : ℝ[X]} (hp : p ≠ 0) (hdeg : p.natDegree = 4)
    {x₀ x₁ x₂ x₃ x₄ : ℝ} (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄)
    (he0 : 0 < p.eval x₀) (he1 : p.eval x₁ < 0) (he2 : 0 < p.eval x₂)
    (he3 : p.eval x₃ < 0) (he4 : 0 < p.eval x₄) :
    ∃ r₀ r₁ r₂ r₃ : ℝ, r₃ ∈ Set.Ioo x₀ x₁ ∧ r₂ ∈ Set.Ioo x₁ x₂ ∧
      r₁ ∈ Set.Ioo x₂ x₃ ∧ r₀ ∈ Set.Ioo x₃ x₄ ∧ p.roots = ↑[r₀, r₁, r₂, r₃] := by
  obtain ⟨r₃, hr₃, hroot₃⟩ := exists_root_Ioo_of_pos_neg h01 he0 he1
  obtain ⟨r₂, hr₂, hroot₂⟩ := exists_root_Ioo_of_neg_pos h12 he1 he2
  obtain ⟨r₁, hr₁, hroot₁⟩ := exists_root_Ioo_of_pos_neg h23 he2 he3
  obtain ⟨r₀, hr₀, hroot₀⟩ := exists_root_Ioo_of_neg_pos h34 he3 he4
  refine ⟨r₀, r₁, r₂, r₃, hr₃, hr₂, hr₁, hr₀,
    roots_eq_of_chain_isRoot hp (by simpa using hdeg) ?_ ?_⟩
  · simp only [gt_iff_lt, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨by linarith [hr₀.1, hr₁.2], by linarith [hr₁.1, hr₂.2], by linarith [hr₂.1, hr₃.2]⟩
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> assumption

private lemma ofFn_signlessLapEigenvalues_eq_of_roots {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : List ℝ}
    (hroots : (G.signlessLapMatrix ℝ).charpoly.roots = Multiset.ofList L)
    (hpair : L.Pairwise (· ≥ ·)) : List.ofFn G.signlessLapEigenvalues = L := by
  rw [G.signlessLapEigenvalues_def,
    ← (G.isHermitian_signlessLapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀, hroots,
    show Multiset.map RCLike.re (Multiset.ofList L) = Multiset.ofList L by simp]
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
    (Multiset.pairwise_sort _ _) hpair
    (Multiset.coe_eq_coe.mp ((Multiset.ofList L).sort_eq (· ≥ ·)))

private lemma signlessLapEigenvalues_eq_of_getElem? {V : Type*} [Fintype V] {G : SimpleGraph V}
    {L : List ℝ} (hlist : List.ofFn G.signlessLapEigenvalues = L) (k : ℕ)
    (hk : k < Fintype.card V) {v : ℝ} (hv : L[k]? = some v) :
    G.signlessLapEigenvalues ⟨k, hk⟩ = v := by
  have hget := congrArg (·[k]?) hlist
  simpa [hk, hv] using hget

private lemma sorted_ofFn_of_four_add_replicate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r₀ r₁ r₂ r₃ c : ℝ} {m : ℕ}
    (h01 : r₁ ≤ r₀) (h1c : c ≤ r₁) (hc2 : r₂ ≤ c) (h23 : r₃ ≤ r₂)
    (hroots : (G.signlessLapMatrix ℝ).charpoly.roots =
      (↑[r₀, r₁, r₂, r₃] : Multiset ℝ) + Multiset.replicate m c) :
    List.ofFn G.signlessLapEigenvalues = [r₀, r₁] ++ List.replicate m c ++ [r₂, r₃] := by
  let L : List ℝ := [r₀, r₁] ++ List.replicate m c ++ [r₂, r₃]
  have hroots_L : (G.signlessLapMatrix ℝ).charpoly.roots = Multiset.ofList L := by
    rw [hroots]
    simp only [L, ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil,
      Multiset.coe_replicate, ← Multiset.singleton_add, add_zero]
    abel
  have hpair : L.Pairwise (· ≥ ·) := by
    dsimp only [L]
    rw [List.append_assoc, List.pairwise_append]
    refine ⟨by simp [ge_iff_le, h01], ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (.inr le_rfl), by simp [ge_iff_le, h23],
        fun x hx y hy ↦ ?_⟩
      rw [List.mem_replicate] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> linarith [hx.2]
    · intro x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hy
      rcases hx with rfl | rfl <;> rcases hy with ⟨_, rfl⟩ | rfl | rfl <;> linarith
  exact ofFn_signlessLapEigenvalues_eq_of_roots G hroots_L hpair

private lemma eigenvalues_and_count_of_sorted_list {n : ℕ} (hn : 7 ≤ n)
    (G : SimpleGraph (Fin n)) {r₀ r₁ r₂ r₃ : ℝ} (hr₂ : r₂ < (n : ℝ) - 3)
    (hlist : List.ofFn G.signlessLapEigenvalues =
      [r₀, r₁] ++ List.replicate (n - 4) ((n : ℝ) - 3) ++ [r₂, r₃]) :
    (∀ (k : ℕ) (_ : 2 ≤ k) (_ : k ≤ n - 3),
      G.signlessLapEigenvalues ⟨k, by simp; omega⟩ = (n : ℝ) - 3) ∧
    G.signlessLapEigenvalues ⟨n - 2, by simp; omega⟩ = r₂ ∧
    G.signlessLapEigenvalueCount (Set.Ico 0 ((n : ℝ) - 3)) = 2 := by
  have hrep : ∀ (k : ℕ) (_ : 2 ≤ k) (_ : k ≤ n - 3),
      G.signlessLapEigenvalues ⟨k, by simp; omega⟩ = (n : ℝ) - 3 := fun k _ _ ↦
    signlessLapEigenvalues_eq_of_getElem? hlist k (by simp; omega) (by
      simp only [List.getElem?_append, List.getElem?_replicate, List.length_append,
        List.length_cons, List.length_nil, List.length_replicate]
      split_ifs <;> first | omega | rfl)
  have hn2 : G.signlessLapEigenvalues ⟨n - 2, by simp; omega⟩ = r₂ :=
    signlessLapEigenvalues_eq_of_getElem? hlist (n - 2) (by simp; omega) (by
      rw [List.getElem?_append_right (by simp; omega),
        show n - 2 - ([r₀, r₁] ++ List.replicate (n - 4) ((n : ℝ) - 3)).length = 0 by simp; omega]
      rfl)
  have hcnt : G.signlessLapEigenvalueCount (Set.Ico 0 ((n : ℝ) - 3)) = 2 := by
    have hge2 : 2 ≤ G.signlessLapEigenvalueCount (Set.Ico 0 ((n : ℝ) - 3)) := by
      rw [G.le_signlessLapEigenvalueCount_Ico_zero_iff (by omega)]
      refine ⟨by simp; omega, ?_⟩
      have heq2 : (⟨Fintype.card (Fin n) - 2, by simp; omega⟩ : Fin (Fintype.card (Fin n))) =
          ⟨n - 2, by simp; omega⟩ := Fin.ext (by simp)
      rw [heq2, hn2]; exact hr₂
    have hlt3 : ¬3 ≤ G.signlessLapEigenvalueCount (Set.Ico 0 ((n : ℝ) - 3)) := by
      rw [G.le_signlessLapEigenvalueCount_Ico_zero_iff (by omega)]
      rintro ⟨_, hlt⟩
      have heq3 : (⟨Fintype.card (Fin n) - 3, by simp; omega⟩ : Fin (Fintype.card (Fin n))) =
          ⟨n - 3, by simp; omega⟩ := Fin.ext (by simp)
      rw [heq3, hrep (n - 3) (by omega) le_rfl] at hlt
      exact lt_irrefl _ hlt
    omega
  exact ⟨hrep, hn2, hcnt⟩

private lemma degree_cast_eq_sum_adjMatrix {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    let _ := Classical.decEq V
    (G.degree u : ℝ) = ∑ v : V, G.adjMatrix ℝ u v := by
  classical
  rw [← G.card_neighborFinset_eq_degree]; simp [adjMatrix_apply, G.neighborFinset_def]

private def graphIsoOfEq {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂) : G₁ ≃g G₂ :=
  h ▸ SimpleGraph.Iso.refl

private def pathFourBlockMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, 0]

/-! ### 4. Erratum 2 on $G_{6, 3, 1, 1}$, Repaired $G_{6, 3, 2, 1}$, and $G_{n, 3, 2, a}$ -/

/-- Disproof of the degenerate $r = 1$ typo $q_4(G_{6, 3, 1, 1}) = 3$: on `graphGndra 6 3 1 1`,
the third-largest signless Laplacian eigenvalue (`⟨2, _⟩`) equals `3`, whereas the fourth-largest
eigenvalue (`⟨3, _⟩`, 1-indexed $q_4$) equals `2 ≠ 3`. -/
theorem erratum_graphGndra_six_three_one_one :
    (graphGndra 6 3 1 1).signlessLapEigenvalues ⟨2, by decide⟩ = 3 ∧
      (graphGndra 6 3 1 1).signlessLapEigenvalues ⟨3, by decide⟩ = 2 ∧
      (graphGndra 6 3 1 1).signlessLapEigenvalues ⟨3, by decide⟩ ≠ 3 := by
  classical
  let p : Fin 4 → ℕ := ![2, 2, 1, 1]
  let d : Fin 4 → ℝ := ![3, 4, 3, 1]
  let c : Fin 4 → ℝ := ![1, 1, 0, 0]
  let f : (Σ i : Fin 4, Fin (p i)) → Fin 6
    | ⟨0, j⟩ => if j.val = 0 then 0 else 4
    | ⟨1, j⟩ => if j.val = 0 then 1 else 5
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 3
  let e : (Σ i : Fin 4, Fin (p i)) ≃ Fin 6 := Equiv.ofBijective f (by decide)
  have hdeg6 : ∀ u : Fin 6,
      (graphGndra 6 3 1 1).degree u = (![3, 4, 3, 1, 3, 4] : Fin 6 → ℕ) u :=
    fun u ↦ by fin_cases u <;> decide
  have hmat : ((graphGndra 6 3 1 1).signlessLapMatrix ℝ).submatrix e e =
      shiftedBlockEquitableMatrix p d c pathFourBlockMatrix := by
    ext ⟨i, x⟩ ⟨j, y⟩
    fin_cases i <;> fin_cases x <;> fin_cases j <;> fin_cases y <;>
      simp [e, f, p, d, c, pathFourBlockMatrix, signlessLapMatrix_def, degMatrix,
        adjMatrix_apply, hdeg6, graphGndra_adj, Sigma.ext_iff]
  have hchar_eq : ((graphGndra 6 3 1 1).signlessLapMatrix ℝ).charpoly =
      (shiftedBlockEquitableMatrix p d c pathFourBlockMatrix).charpoly := by
    rw [← hmat]
    simpa [Matrix.reindex_apply] using
      (Matrix.charpoly_reindex e.symm ((graphGndra 6 3 1 1).signlessLapMatrix ℝ)).symm
  let hcubic : ℝ[X] := Polynomial.X ^ 3 - Polynomial.C 11 * Polynomial.X ^ 2 +
    Polynomial.C 30 * Polynomial.X - Polynomial.C 12
  have hquot : (shiftedBlockEquitableQuotient p d c pathFourBlockMatrix).charpoly =
      (Polynomial.X - Polynomial.C 2) * hcubic := by
    rw [Matrix.charpoly, Matrix.det_fin_four]
    simp [Matrix.charmatrix, p, d, c, pathFourBlockMatrix, hcubic, map_ofNat]; ring
  obtain ⟨r₃, hr₃_mem, hr₃_root⟩ := exists_root_Ioo_of_neg_pos (p := hcubic)
    (a := 0) (b := 1) (by norm_num) (by norm_num [hcubic]) (by norm_num [hcubic])
  obtain ⟨r₂, hr₂_mem, hr₂_root⟩ := exists_root_Ioo_of_pos_neg (p := hcubic)
    (a := 3) (b := 4) (by norm_num) (by norm_num [hcubic]) (by norm_num [hcubic])
  obtain ⟨r₁, hr₁_mem, hr₁_root⟩ := exists_root_Ioo_of_neg_pos (p := hcubic)
    (a := 4) (b := 7) (by norm_num) (by norm_num [hcubic]) (by norm_num [hcubic])
  have hcubic_monic : hcubic.Monic := by dsimp [hcubic]; monicity!
  have hcubic_roots : hcubic.roots = ↑[r₁, r₂, r₃] := by
    refine roots_eq_of_chain_isRoot hcubic_monic.ne_zero
      (by dsimp [hcubic]; compute_degree!) ?_ ?_
    · simp only [gt_iff_lt, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨by linarith [hr₁_mem.1, hr₂_mem.2], by linarith [hr₂_mem.1, hr₃_mem.2]⟩
    · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> assumption
  have hroots_quot : (shiftedBlockEquitableQuotient p d c pathFourBlockMatrix).charpoly.roots =
      ↑[2, r₁, r₂, r₃] := by
    rw [hquot, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero 2) hcubic_monic.ne_zero),
      Polynomial.roots_X_sub_C, hcubic_roots]; rfl
  have hroots_all : ((graphGndra 6 3 1 1).signlessLapMatrix ℝ).charpoly.roots =
      ↑[r₁, r₂, 3, 2, 2, r₃] := by
    rw [hchar_eq, roots_charpoly_shiftedBlockEquitableMatrix p
      (fun i ↦ by fin_cases i <;> decide) d c pathFourBlockMatrix, hroots_quot, Fin.sum_univ_four]
    simp only [p, d, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
    simp only [← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add, add_zero]
    abel
  have hpair : ([r₁, r₂, 3, 2, 2, r₃] : List ℝ).Pairwise (· ≥ ·) := by
    rw [← List.isChain_iff_pairwise]
    simp only [ge_iff_le, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨by linarith [hr₁_mem.1, hr₂_mem.2], by linarith [hr₂_mem.1], by norm_num, le_rfl,
      by linarith [hr₃_mem.2]⟩
  have hlist := ofFn_signlessLapEigenvalues_eq_of_roots (graphGndra 6 3 1 1) hroots_all hpair
  have h2 := signlessLapEigenvalues_eq_of_getElem? hlist 2 (by decide) rfl
  have h3 := signlessLapEigenvalues_eq_of_getElem? hlist 3 (by decide) rfl
  exact ⟨h2, h3, by rw [h3]; norm_num⟩

private lemma eval_charpoly_tridiag_four (a₀ b₀ c₁ a₁ b₁ c₂ a₂ b₂ c₃ a₃ t : ℝ) :
    (!![a₀, b₀, 0, 0; c₁, a₁, b₁, 0; 0, c₂, a₂, b₂; 0, 0, c₃, a₃] :
      Matrix (Fin 4) (Fin 4) ℝ).charpoly.eval t =
      (t - a₀) * ((t - a₁) * ((t - a₂) * (t - a₃) - b₂ * c₃) - b₁ * c₂ * (t - a₃)) -
        b₀ * c₁ * ((t - a₂) * (t - a₃) - b₂ * c₃) := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_four]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, ↓reduceIte,
    Fin.reduceEq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private def gndraThreeTwoSizes (n a : ℕ) (i : Fin 4) : ℕ :=
  if i.val = 0 then 1 else if i.val = 1 then a + 1 else if i.val = 2 then n - 3 - a else 1

private noncomputable def gndraThreeTwoEquiv (n a : ℕ) (hn : 4 ≤ n) (ha : a ≤ n - 4) :
    (Σ i : Fin 4, Fin (gndraThreeTwoSizes n a i)) ≃ Fin n :=
  let f : (Σ i : Fin 4, Fin (gndraThreeTwoSizes n a i)) → Fin n := fun u ↦
    if h0 : u.1.val = 0 then ⟨0, by omega⟩
    else if h1 : u.1.val = 1 then
      if u.2.val = 0 then ⟨1, by omega⟩
      else ⟨3 + u.2.val, by
        have h := u.2.isLt; dsimp only [gndraThreeTwoSizes] at h; split_ifs at h <;> omega⟩
    else if h2 : u.1.val = 2 then
      if u.2.val = 0 then ⟨2, by omega⟩
      else ⟨3 + a + u.2.val, by
        have h := u.2.isLt; dsimp only [gndraThreeTwoSizes] at h; split_ifs at h <;> omega⟩
    else ⟨3, by omega⟩
  Equiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card f).mpr ⟨fun u v huv ↦ by
    have hval : (f u).val = (f v).val := congrArg Fin.val huv
    have hfu : ∀ w, (f w).val =
        if w.1.val = 0 then 0
        else if w.1.val = 1 then (if w.2.val = 0 then 1 else 3 + w.2.val)
        else if w.1.val = 2 then (if w.2.val = 0 then 2 else 3 + a + w.2.val)
        else 3 := fun w ↦ by dsimp only [f]; split_ifs <;> rfl
    rw [hfu u, hfu v] at hval; clear huv hfu f
    rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩
    have hx : x.val < gndraThreeTwoSizes n a i := x.isLt
    have hy : y.val < gndraThreeTwoSizes n a j := y.isLt
    fin_cases i <;> fin_cases j <;> dsimp [gndraThreeTwoSizes] at hx hy hval ⊢ <;>
      (try split_ifs at hval) <;>
      first | exact congrArg (Sigma.mk _) (Fin.ext (by omega)) | omega,
    by
      rw [Fintype.card_sigma, Fin.sum_univ_four, Fintype.card_fin]
      simp only [Fintype.card_fin]
      change 1 + (a + 1) + (n - 3 - a) + 1 = n; omega⟩

private lemma submatrix_adjMatrix_graphGndra_three_two (n a : ℕ) (hn : 4 ≤ n) (ha : a ≤ n - 4) :
    ((graphGndra n 3 2 a).adjMatrix ℝ).submatrix
      (gndraThreeTwoEquiv n a hn ha) (gndraThreeTwoEquiv n a hn ha) =
      shiftedBlockEquitableMatrix (gndraThreeTwoSizes n a) 0 ![0, 1, 1, 0]
        pathFourBlockMatrix := by
  let p := gndraThreeTwoSizes n a
  let e := gndraThreeTwoEquiv n a hn ha
  have heval : ∀ u : Σ k : Fin 4, Fin (p k), (e u).val =
      if u.1.val = 0 then 0
      else if u.1.val = 1 then (if u.2.val = 0 then 1 else 3 + u.2.val)
      else if u.1.val = 2 then (if u.2.val = 0 then 2 else 3 + a + u.2.val)
      else 3 := fun u ↦ by
    dsimp only [e, gndraThreeTwoEquiv]; rw [Equiv.ofBijective_apply]; split_ifs <;> rfl
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · have hne_val : (e u).val ≠ (e v).val := fun h ↦ huv (e.injective (Fin.ext h))
    simp only [Matrix.submatrix_apply, adjMatrix_apply, shiftedBlockEquitableMatrix_apply,
      huv, ↓reduceIte]
    have hxu := heval u; have hyv := heval v
    set u' : Fin n := e u; set v' : Fin n := e v
    clear_value u' v'
    rcases u with ⟨i, ⟨x, hx⟩⟩; rcases v with ⟨j, ⟨y, hy⟩⟩
    change x < gndraThreeTwoSizes n a i at hx
    change y < gndraThreeTwoSizes n a j at hy
    fin_cases i <;> fin_cases j <;> dsimp [gndraThreeTwoSizes] at hx hy hxu hyv ⊢ <;>
      (try split_ifs at hxu hyv) <;>
      simp [pathFourBlockMatrix, graphGndra_adj, Fin.ext_iff, hne_val] <;> omega

private lemma charpoly_graphGndra_three_two_eq (n a : ℕ) (hn : 4 ≤ n) (ha : a ≤ n - 4) :
    let p := gndraThreeTwoSizes n a
    let d : Fin 4 → ℝ := ![(a : ℝ) + 1, (n : ℝ) - 2, (n : ℝ) - 2, (n : ℝ) - 3 - (a : ℝ)]
    let c : Fin 4 → ℝ := ![0, 1, 1, 0]
    ((graphGndra n 3 2 a).signlessLapMatrix ℝ).charpoly =
      (shiftedBlockEquitableMatrix p d c pathFourBlockMatrix).charpoly := by
  intro p d c
  let e := gndraThreeTwoEquiv n a hn ha
  have hadj_sub : ((graphGndra n 3 2 a).adjMatrix ℝ).submatrix e e =
      shiftedBlockEquitableMatrix p 0 c pathFourBlockMatrix :=
    submatrix_adjMatrix_graphGndra_three_two n a hn ha
  have hdeg_e : ∀ u : Σ i : Fin 4, Fin (p i),
      ((graphGndra n 3 2 a).degree (e u) : ℝ) = d u.1 := fun u ↦ by
    rw [degree_cast_eq_sum_adjMatrix, ← e.sum_comp]
    have hpart := isEquitablePartition_shiftedBlockEquitableMatrix p 0 c pathFourBlockMatrix
    have hrow : (∑ v, (graphGndra n 3 2 a).adjMatrix ℝ (e u) (e v)) =
        ∑ j : Fin 4, shiftedBlockEquitableQuotient p 0 c pathFourBlockMatrix u.1 j :=
      (Finset.sum_congr rfl fun v _ ↦ congrFun (congrFun hadj_sub u) v).trans <|
        (Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _) _).symm.trans
          (Finset.sum_congr rfl fun j _ ↦ hpart u j)
    rw [hrow, Fin.sum_univ_four]
    rcases u with ⟨i, _⟩
    have hsub2 : ((n - 3 - a : ℕ) : ℝ) = (n : ℝ) - 3 - (a : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hsub3 : ((n - 3 - a - 1 : ℕ) : ℝ) = (n : ℝ) - 4 - (a : ℝ) := by
      rw [Nat.cast_sub (by omega), hsub2]; push_cast; ring
    fin_cases i <;>
      simp [shiftedBlockEquitableQuotient_apply, p, gndraThreeTwoSizes, d, c,
        pathFourBlockMatrix, hsub2, hsub3] <;> ring
  have hmat : ((graphGndra n 3 2 a).signlessLapMatrix ℝ).submatrix e e =
      shiftedBlockEquitableMatrix p d c pathFourBlockMatrix := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [signlessLapMatrix_apply_eq, hdeg_e]
    · have hne : e u ≠ e v := fun h ↦ huv (e.injective h)
      have hv := congrFun (congrFun hadj_sub u) v
      simp only [Matrix.submatrix_apply, adjMatrix_apply, shiftedBlockEquitableMatrix_apply,
        huv, ↓reduceIte] at hv ⊢
      rwa [signlessLapMatrix_apply_ne _ ℝ hne]
  rw [← hmat]
  simpa [Matrix.reindex_apply] using
    (Matrix.charpoly_reindex e.symm ((graphGndra n 3 2 a).signlessLapMatrix ℝ)).symm

private lemma roots_charpoly_graphGndra_three_two_eq (n a : ℕ) (hn : 4 ≤ n) (ha : a ≤ n - 4) :
    let p := gndraThreeTwoSizes n a
    let d : Fin 4 → ℝ := ![(a : ℝ) + 1, (n : ℝ) - 2, (n : ℝ) - 2, (n : ℝ) - 3 - (a : ℝ)]
    let c : Fin 4 → ℝ := ![0, 1, 1, 0]
    ((graphGndra n 3 2 a).signlessLapMatrix ℝ).charpoly.roots =
      (shiftedBlockEquitableQuotient p d c pathFourBlockMatrix).charpoly.roots +
        Multiset.replicate (n - 4) ((n : ℝ) - 3) := by
  intro p d c
  rw [charpoly_graphGndra_three_two_eq n a hn ha,
    roots_charpoly_shiftedBlockEquitableMatrix p
      (fun i ↦ by fin_cases i <;> simp [p, gndraThreeTwoSizes]; omega) d c pathFourBlockMatrix,
    Fin.sum_univ_four]
  change _ + (Multiset.replicate (1 - 1) _ + Multiset.replicate (a + 1 - 1) _ +
    Multiset.replicate (n - 3 - a - 1) _ + Multiset.replicate (1 - 1) _) = _
  have hd1 : d 1 - c 1 = (n : ℝ) - 3 := by simp [d, c]; ring
  have hd2 : d 2 - c 2 = (n : ℝ) - 3 := by simp [d, c]; ring
  rw [hd1, hd2]
  simp only [Nat.sub_self, Multiset.replicate_zero, zero_add, add_zero, Nat.add_sub_cancel,
    ← Multiset.replicate_add, show a + (n - 3 - a - 1) = n - 4 by omega]

private lemma exists_sorted_eigenvalues_graphGndra_three_two_le {n a : ℕ}
    (hn : 6 ≤ n) (ha1 : 1 ≤ a) (ha2 : 2 * a ≤ n - 4) :
    ∃ r₀ r₁ r₂ r₃ : ℝ,
      r₂ < (n : ℝ) - 3 ∧ (n = 6 → r₂ < 2) ∧
      List.ofFn (graphGndra n 3 2 a).signlessLapEigenvalues =
        [r₀, r₁] ++ List.replicate (n - 4) ((n : ℝ) - 3) ++ [r₂, r₃] := by
  let p := gndraThreeTwoSizes n a
  let d : Fin 4 → ℝ := ![(a : ℝ) + 1, (n : ℝ) - 2, (n : ℝ) - 2, (n : ℝ) - 3 - (a : ℝ)]
  let c : Fin 4 → ℝ := ![0, 1, 1, 0]
  let Q := shiftedBlockEquitableQuotient p d c pathFourBlockMatrix
  have hsub2 : ((n - 3 - a : ℕ) : ℝ) = (n : ℝ) - 3 - (a : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hsub3 : ((n - 3 - a - 1 : ℕ) : ℝ) = (n : ℝ) - 4 - (a : ℝ) := by
    rw [Nat.cast_sub (by omega), hsub2]; push_cast; ring
  have hQ_eq : Q = !![(a : ℝ) + 1, (a : ℝ) + 1, 0, 0;
      1, (n : ℝ) - 2 + (a : ℝ), (n : ℝ) - 3 - (a : ℝ), 0;
      0, (a : ℝ) + 1, 2 * (n : ℝ) - 6 - (a : ℝ), 1;
      0, 0, (n : ℝ) - 3 - (a : ℝ), (n : ℝ) - 3 - (a : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, shiftedBlockEquitableQuotient_apply, p, gndraThreeTwoSizes, d, c,
        pathFourBlockMatrix, hsub2, hsub3]; ring
  have hroots_base : ((graphGndra n 3 2 a).signlessLapMatrix ℝ).charpoly.roots =
      Q.charpoly.roots + Multiset.replicate (n - 4) ((n : ℝ) - 3) :=
    roots_charpoly_graphGndra_three_two_eq n a (by omega) (by omega)
  have ha_pos : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  rcases Nat.lt_or_eq_of_le ha2 with hlt | heq
  · have hn7 : n ≠ 6 := by omega
    let k : ℕ := n - 4 - 2 * a
    have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hn_eq : (n : ℝ) = 2 * (a : ℝ) + 4 + (k : ℝ) := by
      exact_mod_cast (show n = 2 * a + 4 + k by omega)
    have hg0 : 0 < Q.charpoly.eval 0 := by
      rw [hQ_eq, eval_charpoly_tridiag_four, hn_eq]; ring_nf; positivity
    have hga1 : Q.charpoly.eval ((a : ℝ) + 1) < 0 := by
      rw [hQ_eq, eval_charpoly_tridiag_four, hn_eq]
      nlinarith [sq_nonneg ((a : ℝ) - 1), sq_nonneg ((k : ℝ) - 1)]
    have hgn3 : 0 < Q.charpoly.eval ((n : ℝ) - 3) := by
      rw [hQ_eq, eval_charpoly_tridiag_four, hn_eq]; ring_nf; positivity
    have hgn2 : Q.charpoly.eval ((n : ℝ) - 2) < 0 := by
      rw [hQ_eq, eval_charpoly_tridiag_four, hn_eq]; nlinarith [sq_nonneg ((k : ℝ) - 1)]
    have hg2n : 0 < Q.charpoly.eval (2 * (n : ℝ)) := by
      rw [hQ_eq, eval_charpoly_tridiag_four, hn_eq]; ring_nf; positivity
    obtain ⟨r₀, r₁, r₂, r₃, hr₃, hr₂, hr₁, hr₀, hQ_roots⟩ :=
      roots_four_of_alternating (Matrix.charpoly_monic Q).ne_zero
        (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
        (by linarith) (by linarith) (by linarith) (by linarith) hg0 hga1 hgn3 hgn2 hg2n
    refine ⟨r₀, r₁, r₂, r₃, hr₂.2, fun h6 ↦ (hn7 h6).elim,
      sorted_ofFn_of_four_add_replicate (graphGndra n 3 2 a)
        (by linarith [hr₀.1, hr₁.2]) (by linarith [hr₁.1]) (by linarith [hr₂.2])
        (by linarith [hr₂.1, hr₃.2]) (hQ_roots ▸ hroots_base)⟩
  · have hn_eq : (n : ℝ) = 2 * (a : ℝ) + 4 := by exact_mod_cast (show n = 2 * a + 4 by omega)
    let hquad : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C (5 * (a : ℝ) + 4) * Polynomial.X +
      Polynomial.C ((4 * (a : ℝ) + 2) * ((a : ℝ) + 1))
    have hQ_char : Q.charpoly =
        (Polynomial.X - Polynomial.C (2 * (a : ℝ) + 2)) *
          (Polynomial.X - Polynomial.C (a : ℝ)) * hquad := by
      rw [hQ_eq, Matrix.charpoly, Matrix.det_fin_four]
      simp [Matrix.charmatrix, hn_eq, hquad, map_ofNat, map_add, map_sub, map_mul]; ring
    obtain ⟨r₂, hr₂, hroot₂⟩ := exists_root_Ioo_of_pos_neg (p := hquad)
      (a := (a : ℝ)) (b := (a : ℝ) + 1) (by linarith)
      (by simp [hquad]; linarith) (by simp [hquad]; linarith)
    obtain ⟨r₀, hr₀, hroot₀⟩ := exists_root_Ioo_of_neg_pos (p := hquad)
      (a := 2 * (a : ℝ) + 2) (b := 5 * (a : ℝ) + 4) (by linarith)
      (by simp [hquad]; nlinarith [sq_nonneg (a : ℝ)])
      (by simp [hquad]; nlinarith [sq_nonneg (a : ℝ)])
    have hquad_monic : hquad.Monic := by dsimp [hquad]; monicity!
    have hquad_roots : hquad.roots = ↑[r₀, r₂] := by
      refine roots_eq_of_chain_isRoot hquad_monic.ne_zero
        (by dsimp [hquad]; compute_degree!) ?_ ?_
      · simp only [gt_iff_lt, List.isChain_cons_cons, List.isChain_singleton, and_true]
        linarith [hr₀.1, hr₂.2]
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> assumption
    have hQ_roots : Q.charpoly.roots = ↑[r₀, 2 * (a : ℝ) + 2, r₂, (a : ℝ)] := by
      have h12 := mul_ne_zero (Polynomial.X_sub_C_ne_zero (2 * (a : ℝ) + 2))
        (Polynomial.X_sub_C_ne_zero (a : ℝ))
      rw [hQ_char, Polynomial.roots_mul (mul_ne_zero h12 hquad_monic.ne_zero),
        Polynomial.roots_mul h12, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, hquad_roots]
      simp only [← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add, add_zero]
      abel
    refine ⟨r₀, 2 * (a : ℝ) + 2, r₂, (a : ℝ), by linarith [hn_eq, hr₂.2, ha_pos], ?_,
      sorted_ofFn_of_four_add_replicate (graphGndra n 3 2 a)
        (by linarith [hr₀.1]) (by linarith [hn_eq]) (by linarith [hn_eq, hr₂.2, ha_pos])
        (by linarith [hr₂.1]) (hQ_roots ▸ hroots_base)⟩
    intro h6; have ha_eq : a = 1 := by omega
    subst ha_eq; norm_num at hr₂; exact hr₂.2

/-- Repaired spectral values on $G_{6, 3, 2, 1}$: both `q_2` and `q_3` (1-indexed $q_3, q_4$)
equal `3`, while `q_4` (1-indexed $q_5$) is strictly below `2` (and hence strictly below `4`). -/
theorem signlessLapEigenvalues_graphGndra_six_three_two_one :
    (graphGndra 6 3 2 1).signlessLapEigenvalues ⟨2, by decide⟩ = 3 ∧
      (graphGndra 6 3 2 1).signlessLapEigenvalues ⟨3, by decide⟩ = 3 ∧
      (graphGndra 6 3 2 1).signlessLapEigenvalues ⟨4, by decide⟩ < 2 ∧
      (graphGndra 6 3 2 1).signlessLapEigenvalues ⟨4, by decide⟩ < 4 := by
  obtain ⟨r₀, r₁, r₂, r₃, _, hr₂_lt, hlist⟩ :=
    exists_sorted_eigenvalues_graphGndra_three_two_le (n := 6) (a := 1)
      (by decide) (by decide) (by decide)
  have h2 := signlessLapEigenvalues_eq_of_getElem? hlist 2 (by decide) rfl
  have h3 := signlessLapEigenvalues_eq_of_getElem? hlist 3 (by decide) rfl
  have h4 := signlessLapEigenvalues_eq_of_getElem? hlist 4 (by decide) rfl
  have hr₂2 : r₂ < 2 := hr₂_lt rfl
  exact ⟨by rw [h2]; norm_num, by rw [h3]; norm_num,
    by rw [h4]; exact hr₂2, by rw [h4]; linarith⟩

/-- Signless Laplacian eigenvalues and `[0, n - 3)` multiplicity of $G_{n, 3, 2, a}$ for `7 ≤ n`
and `1 ≤ a ≤ n - 5`. -/
theorem signlessLapEigenvalues_graphGndra_three_two {n a : ℕ} (hn : 7 ≤ n) (ha1 : 1 ≤ a)
    (ha2 : a ≤ n - 5) :
    (graphGndra n 3 2 a).signlessLapEigenvalues ⟨n - 5, by simp; omega⟩ = (n : ℝ) - 3 ∧
      (graphGndra n 3 2 a).signlessLapEigenvalues ⟨n - 4, by simp; omega⟩ = (n : ℝ) - 3 ∧
      (graphGndra n 3 2 a).signlessLapEigenvalues ⟨n - 3, by simp; omega⟩ = (n : ℝ) - 3 ∧
      (graphGndra n 3 2 a).signlessLapEigenvalues ⟨n - 2, by simp; omega⟩ < (n : ℝ) - 3 ∧
      (graphGndra n 3 2 a).signlessLapEigenvalueCount (Set.Ico 0 ((n : ℝ) - 3)) = 2 := by
  wlog hle : 2 * a ≤ n - 4 generalizing a
  · let e := graphGndraRevIso (n := n) (d := 3) (r := 2) (a := a) (by omega) (by omega) (by omega)
    have harg : n - 3 - 1 - a = n - 4 - a := by omega
    have he' : graphGndra n 3 2 (n - 4 - a) ≃g graphGndra n 3 2 a :=
      (graphIsoOfEq (show graphGndra n 3 2 (n - 4 - a) =
        graphGndra n 3 (3 + 1 - 2) (n - 3 - 1 - a) by rw [harg])).trans e
    obtain ⟨h1, h2, h3, h4, h5⟩ := this (a := n - 4 - a) (by omega) (by omega) (by omega)
    have heig (k : ℕ) (hk : k < Fintype.card (Fin n)) :
        (graphGndra n 3 2 a).signlessLapEigenvalues ⟨k, hk⟩ =
          (graphGndra n 3 2 (n - 4 - a)).signlessLapEigenvalues ⟨k, hk⟩ := by
      simpa using (he'.symm.signlessLapEigenvalues_eq ⟨k, hk⟩)
    rw [heig (n - 5), heig (n - 4), heig (n - 3), heig (n - 2),
      ← he'.signlessLapEigenvalueCount_eq]
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨r₀, r₁, r₂, r₃, hr₂, _, hlist⟩ :=
    exists_sorted_eigenvalues_graphGndra_three_two_le (by omega) ha1 hle
  obtain ⟨hrep, hn2, hcnt⟩ := eigenvalues_and_count_of_sorted_list hn (graphGndra n 3 2 a)
    hr₂ hlist
  exact ⟨hrep (n - 5) (by omega) (by omega), hrep (n - 4) (by omega) (by omega),
    hrep (n - 3) (by omega) le_rfl, by rw [hn2]; exact hr₂, hcnt⟩

/-! ### 5. Diameter-Three Graphs and Extremal Eigenvalue Multiplicity Bound -/

private lemma graphGndt_three_two_eq_graphGndra {n : ℕ} (hn : 4 ≤ n) :
    graphGndt n 3 2 = graphGndra n 3 2 (n - 4) := by
  ext u v
  simp only [graphGndt_adj, graphGndra_adj, show v.val < 3 + 1 + (n - 4) by omega,
    show u.val < 3 + 1 + (n - 4) by omega, show ¬3 + 1 + (n - 4) ≤ v.val by omega,
    show ¬3 + 1 + (n - 4) ≤ u.val by omega, true_and, false_and, and_false, or_false]

/-- Signless Laplacian eigenvalues and `[0, n - 3)` multiplicity of $G_{n, 3, 2}$ for `7 ≤ n`. -/
theorem signlessLapEigenvalues_graphGndt_three_two {n : ℕ} (hn : 7 ≤ n) :
    (graphGndt n 3 2).signlessLapEigenvalues ⟨n - 3, by simp; omega⟩ = (n : ℝ) - 3 ∧
      (graphGndt n 3 2).signlessLapEigenvalues ⟨n - 2, by simp; omega⟩ < (n : ℝ) - 3 ∧
      (graphGndt n 3 2).signlessLapEigenvalueCount (Set.Ico 0 ((n : ℝ) - 3)) = 2 := by
  let a : ℕ := n - 4
  let p := gndraThreeTwoSizes n a
  let d : Fin 4 → ℝ := ![(a : ℝ) + 1, (n : ℝ) - 2, (n : ℝ) - 2, (n : ℝ) - 3 - (a : ℝ)]
  let c : Fin 4 → ℝ := ![0, 1, 1, 0]
  let B := shiftedBlockEquitableQuotient p d c pathFourBlockMatrix
  have ha_cast : (a : ℝ) = (n : ℝ) - 4 := by dsimp [a]; rw [Nat.cast_sub (by omega)]; norm_num
  have hB_eq : B = !![(n : ℝ) - 3, (n : ℝ) - 3, 0, 0;
      1, 2 * (n : ℝ) - 6, 1, 0;
      0, (n : ℝ) - 3, (n : ℝ) - 2, 1;
      0, 0, 1, 1] := by
    ext i j; have h1 : n - 3 - a = 1 := by omega
    fin_cases i <;> fin_cases j <;>
      simp [B, shiftedBlockEquitableQuotient_apply, p, gndraThreeTwoSizes, d, c,
        pathFourBlockMatrix, h1, ha_cast] <;> ring
  have hiso : graphGndt n 3 2 ≃g graphGndra n 3 2 a :=
    graphIsoOfEq (graphGndt_three_two_eq_graphGndra (by omega))
  have hroots_base : ((graphGndt n 3 2).signlessLapMatrix ℝ).charpoly.roots =
      B.charpoly.roots + Multiset.replicate (n - 4) ((n : ℝ) - 3) := by
    rw [show ((graphGndt n 3 2).signlessLapMatrix ℝ).charpoly =
      ((graphGndra n 3 2 a).signlessLapMatrix ℝ).charpoly by
        rw [← hiso.reindex_signlessLapMatrix ℝ, Matrix.charpoly_reindex]]
    exact roots_charpoly_graphGndra_three_two_eq n a (by omega) le_rfl
  let k : ℕ := n - 7
  have hn_eq : (n : ℝ) = 7 + (k : ℝ) := by exact_mod_cast (show n = 7 + k by omega)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hf0 : 0 < B.charpoly.eval 0 := by
    rw [hB_eq, eval_charpoly_tridiag_four, hn_eq]; ring_nf; positivity
  have hf2 : B.charpoly.eval 2 < 0 := by
    rw [hB_eq, eval_charpoly_tridiag_four, hn_eq]
    nlinarith [sq_nonneg (k : ℝ), mul_nonneg hk_nn (sq_nonneg (k : ℝ))]
  have hfn3 : 0 < B.charpoly.eval ((n : ℝ) - 3) := by
    rw [hB_eq, eval_charpoly_tridiag_four, hn_eq]; ring_nf; positivity
  have hfn2 : B.charpoly.eval ((n : ℝ) - 2) < 0 := by
    rw [hB_eq, eval_charpoly_tridiag_four, hn_eq]; nlinarith [sq_nonneg (k : ℝ)]
  have hf2n : 0 < B.charpoly.eval (2 * (n : ℝ)) := by
    rw [hB_eq, eval_charpoly_tridiag_four, hn_eq]; ring_nf; positivity
  obtain ⟨r₀, r₁, r₂, r₃, hr₃, hr₂, hr₁, hr₀, hB_roots⟩ :=
    roots_four_of_alternating (Matrix.charpoly_monic B).ne_zero
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
      (by norm_num) (by linarith) (by linarith) (by linarith) hf0 hf2 hfn3 hfn2 hf2n
  have hlist := sorted_ofFn_of_four_add_replicate (graphGndt n 3 2)
    (by linarith [hr₀.1, hr₁.2]) (by linarith [hr₁.1]) (by linarith [hr₂.2])
    (by linarith [hr₂.1, hr₃.2]) (hB_roots ▸ hroots_base)
  obtain ⟨hrep, hn2, hcnt⟩ :=
    eigenvalues_and_count_of_sorted_list hn (graphGndt n 3 2) hr₂.2 hlist
  exact ⟨hrep (n - 3) (by omega) le_rfl, by rw [hn2]; exact hr₂.2, hcnt⟩

/-- Every connected diameter-`3` graph `G` on `n ≥ 7` vertices is a spanning subgraph of a graph
isomorphic either to $G_{n, 3, 2}$ or to $G_{n, 3, 2, a}$ with `1 ≤ a ≤ n - 5`. -/
theorem exists_spanning_gndt_or_gndra_of_diam_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hd : G.diam = 3) (hn : 7 ≤ Fintype.card V) :
    ∃ H : SimpleGraph V, G ≤ H ∧
      (Nonempty (H ≃g graphGndt (Fintype.card V) 3 2) ∨
        ∃ a : ℕ, 1 ≤ a ∧ a ≤ Fintype.card V - 5 ∧
          Nonempty (H ≃g graphGndra (Fintype.card V) 3 2 a)) := by
  classical
  set n := Fintype.card V
  obtain ⟨v₀, hv₀⟩ := exists_isDiametralPath hconn
  let c4 : Fin 4 ≃ Fin (G.diam + 1) := finCongr (by omega)
  let v : Fin 4 ↪ V := c4.toEmbedding.trans v₀
  have hv_adj : ∀ i j : Fin 4, G.Adj (v i) (v j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    intro i j; change G.Adj (v₀ (c4 i)) (v₀ (c4 j)) ↔ _
    rw [hv₀.adj_iff]; simp only [c4, finCongr_apply, Fin.val_cast]; omega
  have hv_not_both : ∀ z : V, ¬(G.Adj z (v 0) ∧ G.Adj z (v 3)) := by
    rintro z ⟨h0, h3⟩
    have hle := hv₀.natAbs_sub_le_two_of_adj hconn h0 h3
    change Int.natAbs (((c4 0).val : ℤ) - ((c4 3).val : ℤ)) ≤ 2 at hle
    change Int.natAbs ((0 : ℤ) - (3 : ℤ)) ≤ 2 at hle; omega
  let P : Finset V := Finset.univ.map v
  let W : Finset V := Pᶜ
  let A : Finset V := W.filter fun z ↦ G.Adj z (v 0)
  let B : Finset V := W.filter fun z ↦ ¬G.Adj z (v 0)
  let a : ℕ := A.card
  have haB : a + B.card = n - 4 := by
    rw [← show W.card = n - 4 by simp [W, P, n, Finset.card_compl]]
    exact Finset.card_filter_add_card_filter_not (fun z ↦ G.Adj z (v 0))
  let eA : Fin a ≃ {z : V // z ∈ A} := (A.equivFinOfCardEq rfl).symm
  let eB : Fin (n - 4 - a) ≃ {z : V // z ∈ B} := (B.equivFinOfCardEq (by omega)).symm
  let f : Fin n → V := fun k ↦
    if hk4 : k.val < 4 then v ⟨k.val, hk4⟩
    else if hka : k.val < 4 + a then (eA ⟨k.val - 4, by omega⟩).val
    else (eB ⟨k.val - 4 - a, by omega⟩).val
  have hf_inj : Function.Injective f := fun p q hpq ↦ by
    have hnotP : ∀ {z : V}, z ∈ W → ∀ i : Fin 4, z ≠ v i := fun hz i h ↦
      Finset.mem_compl.mp hz (h ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hdisj : ∀ (x : {z : V // z ∈ A}) (y : {z : V // z ∈ B}), x.val ≠ y.val :=
      fun x y h ↦ (Finset.mem_filter.mp y.property).2 (h ▸ (Finset.mem_filter.mp x.property).2)
    by_cases hp4 : p.val < 4 <;> by_cases hq4 : q.val < 4
    · simp only [f, hp4, hq4, ↓reduceDIte] at hpq
      exact Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (v.injective hpq))
    · by_cases hqa : q.val < 4 + a <;> simp only [f, hp4, hq4, hqa, ↓reduceDIte] at hpq
      · exact (hnotP (Finset.mem_filter.mp (eA _).property).1 _ hpq.symm).elim
      · exact (hnotP (Finset.mem_filter.mp (eB _).property).1 _ hpq.symm).elim
    · by_cases hpa : p.val < 4 + a <;> simp only [f, hp4, hpa, hq4, ↓reduceDIte] at hpq
      · exact (hnotP (Finset.mem_filter.mp (eA _).property).1 _ hpq).elim
      · exact (hnotP (Finset.mem_filter.mp (eB _).property).1 _ hpq).elim
    · by_cases hpa : p.val < 4 + a <;> by_cases hqa : q.val < 4 + a <;>
        simp only [f, hp4, hpa, hq4, hqa, ↓reduceDIte] at hpq
      · have hsub := congrArg Fin.val (eA.injective (Subtype.ext hpq))
        exact Fin.ext (by dsimp at hsub; omega)
      · exact (hdisj _ _ hpq).elim
      · exact (hdisj _ _ hpq.symm).elim
      · have hsub := congrArg Fin.val (eB.injective (Subtype.ext hpq))
        exact Fin.ext (by dsimp at hsub; omega)
  let e : Fin n ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, Fintype.card_fin n⟩)
  let H : SimpleGraph V := (graphGndra n 3 2 a).map e.toEmbedding
  have hGH : G ≤ H := by
    intro x y hxy
    obtain ⟨p, rfl⟩ := e.surjective x; obtain ⟨q, rfl⟩ := e.surjective y
    have hpq_ne : p ≠ q := fun h ↦ hxy.ne (congrArg e h)
    rw [SimpleGraph.map_adj]; refine ⟨p, q, ?_, rfl, rfl⟩
    have hcross : ∀ {r s : Fin n} (hr : r.val < 4) (hs : ¬s.val < 4),
        G.Adj (e r) (e s) → (graphGndra n 3 2 a).Adj r s := by
      intro r s hr hs hrs
      have her : e r = v ⟨r.val, hr⟩ := by simp [e, f, hr]
      rw [graphGndra_adj_of_le_gt (by omega) (by omega)]
      by_cases hsa : s.val < 4 + a
      · have hes : e s ∈ A := by
          simp only [e, Equiv.ofBijective_apply, f, hs, hsa, ↓reduceDIte]; exact (eA _).property
        have hr_ne3 : r.val ≠ 3 := fun hr3 ↦ hv_not_both (e s)
          ⟨(Finset.mem_filter.mp hes).2,
            (congrArg v (show (⟨r.val, hr⟩ : Fin 4) = 3 from Fin.ext hr3)) ▸ her ▸ hrs.symm⟩
        exact .inl ⟨by omega, by omega, by omega⟩
      · have hes : e s ∈ B := by
          simp only [e, Equiv.ofBijective_apply, f, hs, hsa, ↓reduceDIte]; exact (eB _).property
        have hr_ne0 : r.val ≠ 0 := fun hr0 ↦ (Finset.mem_filter.mp hes).2
          ((congrArg v (show (⟨r.val, hr⟩ : Fin 4) = 0 from Fin.ext hr0)) ▸ her ▸ hrs.symm)
        exact .inr ⟨by omega, by omega, by omega⟩
    by_cases hp4 : p.val < 4 <;> by_cases hq4 : q.val < 4
    · have hep : e p = v ⟨p.val, hp4⟩ := by simp [e, f, hp4]
      have heq : e q = v ⟨q.val, hq4⟩ := by simp [e, f, hq4]
      rw [hep, heq, hv_adj] at hxy
      exact (graphGndra_adj_of_le_le (by omega) (by omega)).mpr hxy
    · exact hcross hp4 hq4 hxy
    · exact (hcross hq4 hp4 hxy.symm).symm
    · exact (graphGndra_adj_of_gt_gt (by omega) (by omega)).mpr hpq_ne
  have hiso_H : H ≃g graphGndra n 3 2 a := (SimpleGraph.Iso.map e (graphGndra n 3 2 a)).symm
  refine ⟨H, hGH, ?_⟩
  by_cases ha0 : a = 0
  · left
    let rev := graphGndraRevIso (n := n) (d := 3) (r := 2) (a := n - 4)
      (by omega) (by omega) (by omega)
    have harg : n - 3 - 1 - (n - 4) = a := by omega
    have h1 : graphGndra n 3 2 a = graphGndra n 3 (3 + 1 - 2) (n - 3 - 1 - (n - 4)) := by
      rw [harg]
    exact ⟨hiso_H.trans ((graphIsoOfEq h1).trans
      (rev.trans (graphIsoOfEq (graphGndt_three_two_eq_graphGndra (by omega)).symm)))⟩
  · by_cases han4 : a = n - 4
    · left
      exact ⟨hiso_H.trans (graphIsoOfEq
        (han4 ▸ (graphGndt_three_two_eq_graphGndra (by omega)).symm))⟩
    · exact .inr ⟨a, by omega, by omega, ⟨hiso_H⟩⟩

/-- Lower bound on `[0, n - 3)` signless Laplacian eigenvalue multiplicity for diameter-three
connected graphs on `n ≥ 7` vertices: `2 ≤ m_G([0, n - 3))`. -/
theorem signlessLapEigenvalueCount_diam_three_ge_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hd : G.diam = 3) (hn : 7 ≤ Fintype.card V) :
    2 ≤ G.signlessLapEigenvalueCount (Set.Ico 0 ((Fintype.card V : ℝ) - 3)) := by
  obtain ⟨H, hGH, hH⟩ := exists_spanning_gndt_or_gndra_of_diam_three hconn hd hn
  have hanti := signlessLapEigenvalueCount_Ico_zero_anti hGH ((Fintype.card V : ℝ) - 3)
  rcases hH with ⟨⟨e⟩⟩ | ⟨a, ha1, ha2, ⟨e⟩⟩
  · rwa [e.signlessLapEigenvalueCount_eq, (signlessLapEigenvalues_graphGndt_three_two hn).2.2]
      at hanti
  · rwa [e.signlessLapEigenvalueCount_eq,
      (signlessLapEigenvalues_graphGndra_three_two hn ha1 ha2).2.2.2.2] at hanti

/-- Equality in `signlessLapEigenvalueCount_diam_three_ge_two` holds when `G ≃g G_{n, 3, 2}`
(`7 ≤ n`). -/
theorem signlessLapEigenvalueCount_eq_two_of_iso_graphGndt {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hn : 7 ≤ Fintype.card V)
    (hiso : Nonempty (G ≃g graphGndt (Fintype.card V) 3 2)) :
    G.signlessLapEigenvalueCount (Set.Ico 0 ((Fintype.card V : ℝ) - 3)) = 2 := by
  obtain ⟨e⟩ := hiso
  rw [e.signlessLapEigenvalueCount_eq]
  exact (signlessLapEigenvalues_graphGndt_three_two hn).2.2

/-- Equality in `signlessLapEigenvalueCount_diam_three_ge_two` holds when `G ≃g G_{n, 3, 2, a}`
with `7 ≤ n` and `1 ≤ a ≤ n - 5`. -/
theorem signlessLapEigenvalueCount_eq_two_of_iso_graphGndra {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a : ℕ} (hn : 7 ≤ Fintype.card V) (ha1 : 1 ≤ a)
    (ha2 : a ≤ Fintype.card V - 5)
    (hiso : Nonempty (G ≃g graphGndra (Fintype.card V) 3 2 a)) :
    G.signlessLapEigenvalueCount (Set.Ico 0 ((Fintype.card V : ℝ) - 3)) = 2 := by
  obtain ⟨e⟩ := hiso
  rw [e.signlessLapEigenvalueCount_eq]
  exact (signlessLapEigenvalues_graphGndra_three_two hn ha1 ha2).2.2.2.2

/-- Concrete intended-domain non-vacuity and sharpness witnesses on `Fin 7`: `graphGndt 7 3 2`
and `graphGndra 7 3 2 1` satisfy all hypotheses of `signlessLapEigenvalueCount_diam_three_ge_two`
simultaneously (`Connected`, `diam = 3`, `7 ≤ Fintype.card (Fin 7)`) and attain exact equality
`m_G([0, 4)) = 2`. -/
theorem exists_diam_three_fin_seven_sharpness_witnesses :
    (graphGndt 7 3 2).Connected ∧ (graphGndt 7 3 2).diam = 3 ∧ 7 ≤ Fintype.card (Fin 7) ∧
      (graphGndt 7 3 2).signlessLapEigenvalueCount (Set.Ico 0 ((Fintype.card (Fin 7) : ℝ) - 3)) =
        2 ∧
      (graphGndra 7 3 2 1).Connected ∧ (graphGndra 7 3 2 1).diam = 3 ∧
      (graphGndra 7 3 2 1).signlessLapEigenvalueCount
        (Set.Ico 0 ((Fintype.card (Fin 7) : ℝ) - 3)) = 2 := by
  refine ⟨graphGndt_three_two_connected (by decide), graphGndt_three_two_diam (by decide),
    by decide, ?_, graphGndra_connected (by decide) (by decide) (by decide),
    graphGndra_diam (by decide) (by decide) (by decide), ?_⟩
  · simpa using (signlessLapEigenvalues_graphGndt_three_two (n := 7) (by decide)).2.2
  · simpa using
      (signlessLapEigenvalues_graphGndra_three_two (n := 7) (a := 1)
        (by decide) (by decide) (by decide)).2.2.2.2

end Papers.arxiv_2312_04797
