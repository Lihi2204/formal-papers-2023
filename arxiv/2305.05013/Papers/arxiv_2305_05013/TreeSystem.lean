/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, Hongyu Li,
   Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces Utilizing Graph Theory:
   Modeling, Architecture Design, and Optimization", arXiv:2305.05013 (v2),
   https://arxiv.org/abs/2305.05013v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05013.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Real-Imaginary Linear System and Leaf-Peeling Injectivity on Trees

This module formalizes the parameterization of graph-supported real symmetric susceptance matrices
and the real-imaginary linear system from Section IV.A and
Appendix C of Nerini, Shen, Li, and Clerckx (`arXiv:2305.05013v2`):

* Parameterization `symmMatrixOfParams` of real symmetric $G$-supported matrices $\mathbf{B}$ via
  diagonal variables $d \in \mathbb{R}^N$ and undirected edge weights $w \in \mathbb{R}^{|E(G)|}$
  (\eqref{eq:x}).
* Real-imaginary stacked vector `realImagVec` and coefficient matrix `treeSystemMatrix`
  $\mathbf{A}(G, \boldsymbol{\alpha}) \in \mathbb{R}^{2N \times (N + |E(G)|)}$
  (\eqref{eq:system1}--\eqref{eq:A2}), together with entrywise evaluation lemmas and equivalence
  with $\mathbf{B}\boldsymbol{\alpha} = \boldsymbol{\beta}$.
* Edge non-collinearity predicate `TreeEdgeNonCollinear` and leaf-peeling induction
  `symmMatrix_eq_zero_of_treeEdgeNonCollinear` establishing injectivity of $B \mapsto B\alpha$ on
  real symmetric $T$-supported matrices for any finite tree $T$ (Appendix C).

## Main declarations

* `Papers.arxiv_2305_05013.symmMatrixOfParams`: real symmetric $G$-supported matrix from
  diagonal and edge parameters.
* `Papers.arxiv_2305_05013.realImagVec` and `Papers.arxiv_2305_05013.treeSystemMatrix`: stacked
  real-imaginary system vector and matrix (\eqref{eq:system1}--\eqref{eq:A2}).
* `Papers.arxiv_2305_05013.TreeEdgeNonCollinear` and
  `Papers.arxiv_2305_05013.symmMatrix_eq_zero_of_treeEdgeNonCollinear`: non-degeneracy predicate
  and leaf-peeling injectivity on trees.
-/

public section

namespace Papers.arxiv_2305_05013

open Complex Matrix SimpleGraph

section Parameterization

variable {N : ℕ}

/-- Real symmetric matrix supported on a simple graph $G$ parameterized by diagonal entries
$d \in \mathbb{R}^N$ and undirected edge weights $w \in \mathbb{R}^{E(G)}$ (\eqref{eq:x}). -/
def symmMatrixOfParams (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (d : Fin N → ℝ)
    (w : G.edgeSet → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then d i
    else if h : G.Adj i j then w ⟨s(i, j), G.mem_edgeSet.mpr h⟩
    else 0

/-- Unfolding lemma for `symmMatrixOfParams`. -/
theorem symmMatrixOfParams_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (d : Fin N → ℝ)
    (w : G.edgeSet → ℝ) :
    symmMatrixOfParams G d w =
      Matrix.of fun i j ↦
        if i = j then d i
        else if h : G.Adj i j then w ⟨s(i, j), G.mem_edgeSet.mpr h⟩
        else 0 := by
  unfold symmMatrixOfParams; rfl

/-- Diagonal evaluation of `symmMatrixOfParams`. -/
@[simp]
theorem symmMatrixOfParams_apply_self (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (d : Fin N → ℝ) (w : G.edgeSet → ℝ) (i : Fin N) :
    symmMatrixOfParams G d w i i = d i := by
  simp [symmMatrixOfParams]

/-- Off-diagonal evaluation of `symmMatrixOfParams` along an edge of $G$. -/
theorem symmMatrixOfParams_apply_adj (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (d : Fin N → ℝ) (w : G.edgeSet → ℝ) {i j : Fin N} (hadj : G.Adj i j) :
    symmMatrixOfParams G d w i j = w ⟨s(i, j), G.mem_edgeSet.mpr hadj⟩ := by
  have hne : i ≠ j := G.ne_of_adj hadj
  simp [symmMatrixOfParams, hne, hadj]

/-- Off-diagonal evaluation of `symmMatrixOfParams` on a non-edge of $G$. -/
theorem symmMatrixOfParams_apply_not_adj (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (d : Fin N → ℝ) (w : G.edgeSet → ℝ) {i j : Fin N} (hne : i ≠ j) (hadj : ¬ G.Adj i j) :
    symmMatrixOfParams G d w i j = 0 := by
  simp [symmMatrixOfParams, hne, hadj]

/-- `symmMatrixOfParams G d w` is always symmetric. -/
theorem symmMatrixOfParams_isSymm (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (d : Fin N → ℝ) (w : G.edgeSet → ℝ) :
    (symmMatrixOfParams G d w).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hadj : G.Adj i j
    · rw [Matrix.transpose_apply, symmMatrixOfParams_apply_adj G d w hadj.symm,
        symmMatrixOfParams_apply_adj G d w hadj]
      congr 1
      exact Subtype.ext Sym2.eq_swap
    · rw [Matrix.transpose_apply,
        symmMatrixOfParams_apply_not_adj G d w (Ne.symm hij) (fun h ↦ hadj h.symm),
        symmMatrixOfParams_apply_not_adj G d w hij hadj]

/-- `symmMatrixOfParams G d w` is always supported on $G$. -/
theorem symmMatrixOfParams_isGraphSupported (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (d : Fin N → ℝ) (w : G.edgeSet → ℝ) :
    (symmMatrixOfParams G d w).IsGraphSupported G :=
  fun _ _ hne hadj ↦ symmMatrixOfParams_apply_not_adj G d w hne hadj

/-- Every real symmetric $G$-supported matrix arises from `symmMatrixOfParams`. -/
theorem exists_symmMatrixOfParams {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm) (hsupp : B.IsGraphSupported G) :
    ∃ (d : Fin N → ℝ) (w : G.edgeSet → ℝ), symmMatrixOfParams G d w = B := by
  refine ⟨fun i ↦ B i i,
    fun e ↦ Sym2.lift ⟨fun i j ↦ B i j, fun i j ↦ hB.apply j i⟩ e.1, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hadj : G.Adj i j
    · rw [symmMatrixOfParams_apply_adj G _ _ hadj]
      simp
    · rw [symmMatrixOfParams_apply_not_adj G _ _ hij hadj, hsupp hij hadj]

/-- Zero parameters yield the zero matrix. -/
@[simp]
theorem symmMatrixOfParams_zero (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    symmMatrixOfParams G 0 0 = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hadj : G.Adj i j
    · simp [symmMatrixOfParams_apply_adj G _ _ hadj]
    · simp [symmMatrixOfParams_apply_not_adj G _ _ hij hadj]

end Parameterization

section RealSystem

variable {N : ℕ}

/-- Real-imaginary stacked vector $\begin{bmatrix} \Re\{\beta\} \\ \Im\{\beta\} \end{bmatrix}
\in \mathbb{R}^{2N}$ (\eqref{eq:b}). -/
@[expose] def realImagVec (β : Fin N → ℂ) : Fin 2 × Fin N → ℝ
  | (0, k) => (β k).re
  | (1, k) => (β k).im

/-- Evaluation of `realImagVec` at real part `(0, k)`. -/
@[simp]
theorem realImagVec_zero (β : Fin N → ℂ) (k : Fin N) : realImagVec β (0, k) = (β k).re := by
  unfold realImagVec; rfl

/-- Evaluation of `realImagVec` at imaginary part `(1, k)`. -/
@[simp]
theorem realImagVec_one (β : Fin N → ℂ) (k : Fin N) : realImagVec β (1, k) = (β k).im := by
  unfold realImagVec; rfl

/-- Two complex vectors are equal iff their `realImagVec` representations agree. -/
theorem realImagVec_inj {β₁ β₂ : Fin N → ℂ} (h : realImagVec β₁ = realImagVec β₂) :
    β₁ = β₂ := by
  funext k
  exact Complex.ext (congrFun h (0, k)) (congrFun h (1, k))

/-- Basis symmetric matrix corresponding to unknown `col : Fin N ⊕ G.edgeSet`. -/
@[expose] def treeBasisMatrix (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    Fin N ⊕ G.edgeSet → Matrix (Fin N) (Fin N) ℝ
  | Sum.inl i => symmMatrixOfParams G (Pi.single i 1) 0
  | Sum.inr e => symmMatrixOfParams G 0 (Pi.single e 1)

/-- Diagonal basis matrix evaluation for `treeBasisMatrix`. -/
@[simp]
theorem treeBasisMatrix_inl (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (i : Fin N) :
    treeBasisMatrix G (Sum.inl i) = symmMatrixOfParams G (Pi.single i 1) 0 := rfl

/-- Edge basis matrix evaluation for `treeBasisMatrix`. -/
@[simp]
theorem treeBasisMatrix_inr (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (e : G.edgeSet) :
    treeBasisMatrix G (Sum.inr e) = symmMatrixOfParams G 0 (Pi.single e 1) := rfl

/-- Expansion of `symmMatrixOfParams` as a linear combination of `treeBasisMatrix`. -/
theorem symmMatrixOfParams_eq_sum (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N ⊕ G.edgeSet → ℝ) :
    symmMatrixOfParams G (fun i ↦ x (Sum.inl i)) (fun e ↦ x (Sum.inr e)) =
      ∑ col : Fin N ⊕ G.edgeSet, x col • treeBasisMatrix G col := by
  ext i j
  rw [Fintype.sum_sum_type, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    have hdiag :
        ∑ a : Fin N, (x (Sum.inl a) • treeBasisMatrix G (Sum.inl a)) i i = x (Sum.inl i) := by
      rw [Finset.sum_eq_single i]
      · simp [treeBasisMatrix]
      · intro a _ ha
        simp [treeBasisMatrix, ha.symm]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hedge : ∑ e : G.edgeSet, (x (Sum.inr e) • treeBasisMatrix G (Sum.inr e)) i i = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by simp [treeBasisMatrix]
    rw [symmMatrixOfParams_apply_self, hdiag, hedge, add_zero]
  · by_cases hadj : G.Adj i j
    · rw [symmMatrixOfParams_apply_adj G _ _ hadj]
      have hdiag : ∑ a : Fin N, (x (Sum.inl a) • treeBasisMatrix G (Sum.inl a)) i j = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by
          simp [treeBasisMatrix, symmMatrixOfParams_apply_adj G _ _ hadj]
      have hedge :
          ∑ e : G.edgeSet, (x (Sum.inr e) • treeBasisMatrix G (Sum.inr e)) i j =
            x (Sum.inr ⟨s(i, j), G.mem_edgeSet.mpr hadj⟩) := by
        rw [Finset.sum_eq_single ⟨s(i, j), G.mem_edgeSet.mpr hadj⟩]
        · simp [treeBasisMatrix, symmMatrixOfParams_apply_adj G _ _ hadj]
        · intro e _ he
          simp [treeBasisMatrix, symmMatrixOfParams_apply_adj G _ _ hadj, he]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [hdiag, hedge, zero_add]
    · rw [symmMatrixOfParams_apply_not_adj G _ _ hij hadj]
      have hdiag : ∑ a : Fin N, (x (Sum.inl a) • treeBasisMatrix G (Sum.inl a)) i j = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by
          simp [treeBasisMatrix, symmMatrixOfParams_apply_not_adj G _ _ hij hadj]
      have hedge : ∑ e : G.edgeSet, (x (Sum.inr e) • treeBasisMatrix G (Sum.inr e)) i j = 0 :=
        Finset.sum_eq_zero fun e _ ↦ by
          simp [treeBasisMatrix, symmMatrixOfParams_apply_not_adj G _ _ hij hadj]
      rw [hdiag, hedge, add_zero]

/-- Real coefficient matrix $\mathbf{A}(G, \boldsymbol{\alpha}) \in
\mathbb{R}^{(2N) \times (N + |E(G)|)}$ (\eqref{eq:A}--\eqref{eq:A2}). -/
noncomputable def treeSystemMatrix (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α : Fin N → ℂ) :
    Matrix (Fin 2 × Fin N) (Fin N ⊕ G.edgeSet) ℝ :=
  Matrix.of fun row col ↦ realImagVec (ofRealMatrix (treeBasisMatrix G col) *ᵥ α) row

/-- Unfolding lemma for `treeSystemMatrix`. -/
theorem treeSystemMatrix_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α : Fin N → ℂ) :
    treeSystemMatrix G α =
      Matrix.of fun row col ↦ realImagVec (ofRealMatrix (treeBasisMatrix G col) *ᵥ α) row := by
  unfold treeSystemMatrix; rfl

/-- Column evaluation of `treeSystemMatrix`. -/
theorem treeSystemMatrix_col (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α : Fin N → ℂ)
    (col : Fin N ⊕ G.edgeSet) :
    (treeSystemMatrix G α).col col = realImagVec (ofRealMatrix (treeBasisMatrix G col) *ᵥ α) := by
  unfold treeSystemMatrix; rfl

private lemma ofRealMatrix_treeBasisMatrix_inl_mulVec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α : Fin N → ℂ) (i k : Fin N) :
    (ofRealMatrix (treeBasisMatrix G (Sum.inl i)) *ᵥ α) k = if k = i then α i else 0 := by
  simp only [Matrix.mulVec, dotProduct, ofRealMatrix_apply]
  rw [Finset.sum_eq_single k]
  · simp only [treeBasisMatrix, symmMatrixOfParams_apply_self]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  · intro j _ hjk
    by_cases hadj : G.Adj k j
    · simp [treeBasisMatrix, symmMatrixOfParams_apply_adj G _ _ hadj]
    · simp [treeBasisMatrix, symmMatrixOfParams_apply_not_adj G _ _ hjk.symm hadj]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma treeBasisMatrix_inr_apply (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {u v : Fin N} (hadj : G.Adj u v) (k j : Fin N) :
    treeBasisMatrix G (Sum.inr ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩) k j =
      if (k = u ∧ j = v) ∨ (k = v ∧ j = u) then 1 else 0 := by
  by_cases h : (k = u ∧ j = v) ∨ (k = v ∧ j = u)
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    have hkj : G.Adj k j := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    have heq :
        (⟨s(k, j), G.mem_edgeSet.mpr hkj⟩ : G.edgeSet) = ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ :=
      Subtype.ext (Sym2.eq_iff.mpr h)
    simp [treeBasisMatrix, symmMatrixOfParams_apply_adj G _ _ hkj, heq]
  · rw [ite_eq_right_iff.mpr (fun hy ↦ (h hy).elim)]
    by_cases hkj_eq : k = j
    · subst hkj_eq; simp [treeBasisMatrix]
    · by_cases hkj : G.Adj k j
      · have hne :
            (⟨s(k, j), G.mem_edgeSet.mpr hkj⟩ : G.edgeSet) ≠ ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ :=
          fun heq ↦ h (Sym2.eq_iff.mp (congrArg Subtype.val heq))
        simp [treeBasisMatrix, symmMatrixOfParams_apply_adj G _ _ hkj, hne]
      · simp [treeBasisMatrix, symmMatrixOfParams_apply_not_adj G _ _ hkj_eq hkj]

private lemma ofRealMatrix_treeBasisMatrix_inr_mulVec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α : Fin N → ℂ) (k : Fin N) {u v : Fin N} (hadj : G.Adj u v) :
    (ofRealMatrix (treeBasisMatrix G (Sum.inr ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩)) *ᵥ α) k =
      if k = u then α v else if k = v then α u else 0 := by
  have huv_ne : u ≠ v := G.ne_of_adj hadj
  simp only [Matrix.mulVec, dotProduct, ofRealMatrix_apply]
  by_cases hku : k = u
  · subst hku
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Finset.sum_eq_single v]
    · rw [treeBasisMatrix_inr_apply G hadj]; simp
    · intro j _ hjv
      rw [treeBasisMatrix_inr_apply G hadj]; simp [hjv, huv_ne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hku h).elim)]
    by_cases hkv : k = v
    · subst hkv
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Finset.sum_eq_single u]
      · rw [treeBasisMatrix_inr_apply G hadj]; simp [huv_ne.symm]
      · intro j _ hju
        rw [treeBasisMatrix_inr_apply G hadj]; simp [hju, huv_ne.symm]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hkv h).elim)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [treeBasisMatrix_inr_apply G hadj]; simp [hku, hkv]

/-- Real-block diagonal column entry of `treeSystemMatrix` (\eqref{eq:A1}). -/
@[simp]
theorem treeSystemMatrix_apply_zero_inl (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α : Fin N → ℂ) (k i : Fin N) :
    treeSystemMatrix G α (0, k) (Sum.inl i) = if k = i then (α i).re else 0 := by
  simp only [treeSystemMatrix, Matrix.of_apply, realImagVec_zero,
    ofRealMatrix_treeBasisMatrix_inl_mulVec]
  split_ifs <;> rfl

/-- Imaginary-block diagonal column entry of `treeSystemMatrix` (\eqref{eq:A1}). -/
@[simp]
theorem treeSystemMatrix_apply_one_inl (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α : Fin N → ℂ) (k i : Fin N) :
    treeSystemMatrix G α (1, k) (Sum.inl i) = if k = i then (α i).im else 0 := by
  simp only [treeSystemMatrix, Matrix.of_apply, realImagVec_one,
    ofRealMatrix_treeBasisMatrix_inl_mulVec]
  split_ifs <;> rfl

/-- Real-block edge column entry of `treeSystemMatrix` (\eqref{eq:A2}). -/
@[simp]
theorem treeSystemMatrix_apply_zero_inr (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α : Fin N → ℂ) (k : Fin N) {u v : Fin N} (hadj : G.Adj u v) :
    treeSystemMatrix G α (0, k) (Sum.inr ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩) =
      if k = u then (α v).re else if k = v then (α u).re else 0 := by
  simp only [treeSystemMatrix, Matrix.of_apply, realImagVec_zero]
  rw [ofRealMatrix_treeBasisMatrix_inr_mulVec G α k hadj]
  split_ifs <;> rfl

/-- Imaginary-block edge column entry of `treeSystemMatrix` (\eqref{eq:A2}). -/
@[simp]
theorem treeSystemMatrix_apply_one_inr (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α : Fin N → ℂ) (k : Fin N) {u v : Fin N} (hadj : G.Adj u v) :
    treeSystemMatrix G α (1, k) (Sum.inr ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩) =
      if k = u then (α v).im else if k = v then (α u).im else 0 := by
  simp only [treeSystemMatrix, Matrix.of_apply, realImagVec_one]
  rw [ofRealMatrix_treeBasisMatrix_inr_mulVec G α k hadj]
  split_ifs <;> rfl

/-- Matrix-vector product $\mathbf{A}(G, \boldsymbol{\alpha}) \mathbf{x}$ equals the stacked
real/imaginary parts of $\mathbf{B}(\mathbf{x}) \boldsymbol{\alpha}$. -/
theorem treeSystemMatrix_mulVec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α : Fin N → ℂ)
    (x : Fin N ⊕ G.edgeSet → ℝ) :
    treeSystemMatrix G α *ᵥ x =
      realImagVec
        (ofRealMatrix (symmMatrixOfParams G (fun i ↦ x (Sum.inl i)) (fun e ↦ x (Sum.inr e))) *ᵥ
          α) := by
  rw [symmMatrixOfParams_eq_sum]
  unfold treeSystemMatrix
  ext ⟨p, k⟩
  fin_cases p
  · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    change ∑ col, ((ofRealMatrix (treeBasisMatrix G col) *ᵥ α) k).re * x col =
      ((ofRealMatrix (∑ col, x col • treeBasisMatrix G col) *ᵥ α) k).re
    simp only [Matrix.mulVec, dotProduct, ofRealMatrix_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, sub_zero, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun col _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    change ∑ col, ((ofRealMatrix (treeBasisMatrix G col) *ᵥ α) k).im * x col =
      ((ofRealMatrix (∑ col, x col • treeBasisMatrix G col) *ᵥ α) k).im
    simp only [Matrix.mulVec, dotProduct, ofRealMatrix_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.im_sum, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, sub_zero, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun col _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Equivalence between the real linear system $\mathbf{A}\mathbf{x} = \mathbf{b}$
(\eqref{eq:system3}) and the complex matrix equation $\mathbf{B}(\mathbf{x})\boldsymbol{\alpha}
= \boldsymbol{\beta}$ (\eqref{eq:system1}). -/
theorem treeSystemMatrix_mulVec_eq_iff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : Fin N → ℂ) (x : Fin N ⊕ G.edgeSet → ℝ) :
    treeSystemMatrix G α *ᵥ x = realImagVec β ↔
      ofRealMatrix (symmMatrixOfParams G (fun i ↦ x (Sum.inl i)) (fun e ↦ x (Sum.inr e))) *ᵥ α =
        β := by
  rw [treeSystemMatrix_mulVec]
  exact ⟨realImagVec_inj, fun h ↦ congrArg realImagVec h⟩

/-- Augmented matrix $[\mathbf{A} \mid \mathbf{b}]$. -/
@[expose] def augmentedMatrix {R I J : Type*} (A : Matrix I J R) (b : I → R) :
    Matrix I (J ⊕ Unit) R :=
  Matrix.of fun i col ↦ match col with
    | Sum.inl j => A i j
    | Sum.inr () => b i

/-- Unfolding lemma for `augmentedMatrix`. -/
theorem augmentedMatrix_def {R I J : Type*} (A : Matrix I J R) (b : I → R) :
    augmentedMatrix A b =
      Matrix.of fun i col ↦ match col with
        | Sum.inl j => A i j
        | Sum.inr () => b i := rfl

/-- Left-block evaluation of `augmentedMatrix`. -/
@[simp]
theorem augmentedMatrix_apply_inl {R I J : Type*} (A : Matrix I J R) (b : I → R)
    (i : I) (j : J) :
    augmentedMatrix A b i (Sum.inl j) = A i j := rfl

/-- Right-column evaluation of `augmentedMatrix`. -/
@[simp]
theorem augmentedMatrix_apply_inr {R I J : Type*} (A : Matrix I J R) (b : I → R) (i : I) :
    augmentedMatrix A b i (Sum.inr ()) = b i := rfl

end RealSystem

section RankAndSolvability

variable {N : ℕ}

/-- Non-degeneracy condition for full column rank of $\mathbf{A}(T, \boldsymbol{\alpha})$ on a
tree $T$: every $\alpha_v \ne 0$, and for every edge $\{u, v\} \in E(T)$, $\alpha_u$ and
$\alpha_v$ are $\mathbb{R}$-linearly independent ($\Im(\overline{\alpha_u} \alpha_v) \ne 0$). -/
@[expose] def TreeEdgeNonCollinear (T : SimpleGraph (Fin N)) (α : Fin N → ℂ) : Prop :=
  (∀ v : Fin N, α v ≠ 0) ∧ ∀ u v : Fin N, T.Adj u v → (star (α u) * α v).im ≠ 0

/-- Characterization of `TreeEdgeNonCollinear`. -/
theorem treeEdgeNonCollinear_iff (T : SimpleGraph (Fin N)) (α : Fin N → ℂ) :
    TreeEdgeNonCollinear T α ↔
      (∀ v : Fin N, α v ≠ 0) ∧ ∀ u v : Fin N, T.Adj u v → (star (α u) * α v).im ≠ 0 :=
  Iff.rfl

/-- Helper: if $\Im(\overline{z_1} z_2) \ne 0$ and $a z_1 + b z_2 = 0$ for $a, b \in \mathbb{R}$,
then $a = 0$ and $b = 0$. -/
private lemma eq_zero_of_im_star_mul_ne_zero {z₁ z₂ : ℂ} (him : (star z₁ * z₂).im ≠ 0)
    {a b : ℝ} (h : (a : ℂ) * z₁ + (b : ℂ) * z₂ = 0) :
    a = 0 ∧ b = 0 := by
  have hmul : star z₁ * ((a : ℂ) * z₁ + (b : ℂ) * z₂) = 0 := by rw [h, mul_zero]
  have him' := congrArg Complex.im hmul
  have hre_star : (star z₁ * ((a : ℂ) * z₁)).im = 0 := by
    simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [mul_add, Complex.add_im, hre_star, zero_add] at him'
  have hb_im : ((b : ℂ) * (star z₁ * z₂)).im = 0 := by
    convert him' using 2
    ring
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hb_im
  rw [← Complex.mul_im] at hb_im
  have hb : b = 0 := (mul_eq_zero.mp hb_im).resolve_right him
  subst hb
  simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_eq_zero, Complex.ofReal_eq_zero] at h
  have hz1 : z₁ ≠ 0 := by
    intro hz1
    apply him
    simp [hz1]
  exact ⟨h.resolve_right hz1, rfl⟩

/-- Leaf-peeling induction for injectivity of $B \mapsto B \alpha$ on real symmetric $T$-supported
matrices when `TreeEdgeNonCollinear T α` holds (Appendix C). -/
theorem symmMatrix_eq_zero_of_treeEdgeNonCollinear :
    ∀ {n : ℕ} {T : SimpleGraph (Fin n)} (_ : T.IsTree) {α : Fin n → ℂ}
      (_ : TreeEdgeNonCollinear T α) {B : Matrix (Fin n) (Fin n) ℝ}
      (_ : B.IsSymm) (_ : B.IsGraphSupported T) (_ : ofRealMatrix B *ᵥ α = 0),
      B = 0
  | 0, _, _, _, _, _, _, _, _ => by
    ext i; exact Fin.elim0 i
  | 1, _, _, α, hnc, B, _, _, hBα => by
    ext i j
    fin_cases i; fin_cases j
    have h0 := congrFun hBα 0
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton,
      ofRealMatrix_apply, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at h0
    exact h0.resolve_right (hnc.1 0)
  | m + 2, T, hT, α, hnc, B, hB, hsupp, hBα => by
    classical
    obtain ⟨v, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
    rw [SimpleGraph.degree, Finset.card_eq_one] at hdeg
    obtain ⟨u, hu_set⟩ := hdeg
    have huv_adj : T.Adj v u := by
      have hmem : u ∈ T.neighborFinset v := by rw [hu_set]; exact Finset.mem_singleton_self u
      exact (SimpleGraph.mem_neighborFinset T v u).mp hmem
    have honly : ∀ w : Fin (m + 2), T.Adj v w → w = u := by
      intro w hw
      have hmem : w ∈ T.neighborFinset v := (SimpleGraph.mem_neighborFinset T v w).mpr hw
      rw [hu_set, Finset.mem_singleton] at hmem
      exact hmem
    have hrow_v := congrFun hBα v
    simp only [Matrix.mulVec, dotProduct, ofRealMatrix_apply, Pi.zero_apply] at hrow_v
    have hsum_v :
        ∑ w : Fin (m + 2), (B v w : ℂ) * α w =
          (B v v : ℂ) * α v + (B v u : ℂ) * α u := by
      have huv_ne : v ≠ u := T.ne_of_adj huv_adj
      have he1 := Finset.add_sum_erase Finset.univ (fun w ↦ (B v w : ℂ) * α w) (Finset.mem_univ v)
      have he2 := Finset.add_sum_erase (Finset.univ.erase v) (fun w ↦ (B v w : ℂ) * α w)
        (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ u⟩)
      conv_lhs => rw [← he1, ← he2]
      congr 1
      have hrest :
          ∑ w ∈ (Finset.univ.erase v).erase u, (B v w : ℂ) * α w = 0 := by
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
        have hwv : w ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        have hnotadj : ¬ T.Adj v w := fun h ↦ hwu (honly w h)
        simp [hsupp hwv.symm hnotadj]
      rw [hrest, add_zero]
    rw [hsum_v] at hrow_v
    obtain ⟨hBvv, hBvu⟩ := eq_zero_of_im_star_mul_ne_zero (hnc.2 v u huv_adj) hrow_v
    have hBuv : B u v = 0 := by rw [hB.apply v u, hBvu]
    let e : Fin (m + 1) ≃ {w : Fin (m + 2) // w ≠ v} :=
      Equiv.ofBijective
        (fun i : Fin (m + 1) ↦
          (⟨v.succAbove i, Fin.succAbove_ne v i⟩ : {w : Fin (m + 2) // w ≠ v}))
        ⟨fun i j h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
         fun ⟨w, hw⟩ ↦ by
           obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hw
           exact ⟨i, rfl⟩⟩
    let T' : SimpleGraph (Fin (m + 1)) := T.comap v.succAbove
    have hInd_conn : (T.induce {v}ᶜ).Connected :=
      hT.connected.induce_compl_singleton_of_degree_eq_one
        (by rw [SimpleGraph.degree, hu_set, Finset.card_singleton])
    have hT'_conn : T'.Connected := by
      refine ⟨fun i j ↦ ?_⟩
      obtain ⟨w⟩ :=
        hInd_conn ⟨v.succAbove i, Fin.succAbove_ne v i⟩ ⟨v.succAbove j, Fin.succAbove_ne v j⟩
      let hom : (T.induce {v}ᶜ) →g T' :=
        { toFun := fun z ↦ e.symm z
          map_rel' := by
            intro z₁ z₂ hadj
            change T.Adj (v.succAbove (e.symm z₁)) (v.succAbove (e.symm z₂))
            have hz1 : v.succAbove (e.symm z₁) = z₁.1 :=
              congrArg Subtype.val (e.apply_symm_apply z₁)
            have hz2 : v.succAbove (e.symm z₂) = z₂.1 :=
              congrArg Subtype.val (e.apply_symm_apply z₂)
            rw [hz1, hz2]
            exact hadj }
      exact ⟨(w.map hom).copy (e.symm_apply_apply i) (e.symm_apply_apply j)⟩
    have hT'_acyc : T'.IsAcyclic :=
      hT.isAcyclic.comap ⟨v.succAbove, fun h ↦ h⟩ Fin.succAbove_right_injective
    have hT'_tree : T'.IsTree := ⟨hT'_conn, hT'_acyc⟩
    let α' : Fin (m + 1) → ℂ := fun i ↦ α (v.succAbove i)
    have hnc' : TreeEdgeNonCollinear T' α' :=
      ⟨fun i ↦ hnc.1 (v.succAbove i), fun i j hadj ↦ hnc.2 (v.succAbove i) (v.succAbove j) hadj⟩
    let B' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := B.submatrix v.succAbove v.succAbove
    have hB'_symm : B'.IsSymm := by
      ext i j; simp [B', hB.apply (v.succAbove j) (v.succAbove i)]
    have hB'_supp : B'.IsGraphSupported T' :=
      fun i j hne hadj ↦ hsupp (fun h ↦ hne (Fin.succAbove_right_injective h)) hadj
    have hB'α' : ofRealMatrix B' *ᵥ α' = 0 := by
      ext i
      have hi := congrFun hBα (v.succAbove i)
      simp only [Matrix.mulVec, dotProduct, ofRealMatrix_apply, Pi.zero_apply] at hi ⊢
      have he1 := Finset.add_sum_erase Finset.univ
        (fun w ↦ (B (v.succAbove i) w : ℂ) * α w) (Finset.mem_univ v)
      rw [← he1] at hi
      have hvin : B (v.succAbove i) v = 0 := by
        by_cases hiu : v.succAbove i = u
        · rw [hiu, hBuv]
        · exact hsupp (Fin.succAbove_ne v i) (fun h ↦ hiu (honly (v.succAbove i) h.symm))
      rw [hvin, Complex.ofReal_zero, zero_mul, zero_add] at hi
      rw [← hi]
      refine Finset.sum_nbij (fun j : Fin (m + 1) ↦ v.succAbove j)
        (fun j _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne v j, Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h ↦ Fin.succAbove_right_injective h)
        (fun w hw ↦ by
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hw).1
          exact ⟨j, Finset.mem_univ j, rfl⟩)
        (fun _ _ ↦ rfl)
    have hB'_zero : B' = 0 :=
      symmMatrix_eq_zero_of_treeEdgeNonCollinear hT'_tree hnc' hB'_symm hB'_supp hB'α'
    ext a b
    by_cases hav : a = v
    · subst hav
      by_cases hbv : b = a
      · subst hbv; exact hBvv
      · by_cases hbu : b = u
        · subst hbu; exact hBvu
        · exact hsupp (Ne.symm hbv) (fun h ↦ hbu (honly b h))
    · by_cases hbv : b = v
      · subst hbv
        rw [hB.apply b a]
        by_cases hau : a = u
        · subst hau; exact hBvu
        · exact hsupp (Ne.symm hav) (fun h ↦ hau (honly a h))
      · obtain ⟨ia, rfl⟩ := Fin.exists_succAbove_eq hav
        obtain ⟨ib, rfl⟩ := Fin.exists_succAbove_eq hbv
        have h0 := congrFun (congrFun hB'_zero ia) ib
        simpa [B'] using h0

end RankAndSolvability

end Papers.arxiv_2305_05013
