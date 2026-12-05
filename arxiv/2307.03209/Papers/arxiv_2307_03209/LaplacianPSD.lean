module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pralhad M. Shinde, "Laplacian Spectra of
   Semigraphs", arXiv:2307.03209, https://arxiv.org/abs/2307.03209. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03209.Defs
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Positive Semidefiniteness and Algebraic Connectivity of Semigraph Laplacians

This module formalizes Section 2 of Pralhad M. Shinde, *Laplacian Spectra of Semigraphs*
(`arXiv:2307.03209`):

- Worked 7-vertex semigraph example (Example 1.2 and Example 2.1), including exact vertex types
  and exact Laplacian matrix entries (documenting the typographical discrepancies in
  `main.tex:105` and `main.tex:134-142`).
- Quadratic form for a 2-vertex edge (Observation 2.2) and for an edge of length at least 3
  (Lemma 2.3).
- Positive semidefiniteness of the Laplacian `L` (Theorem 2.4) and of the signless Laplacian `Q`
  (Remark 2.5).
- Algebraic connectivity of a semigraph: `λ₁ = 0` and `G` is connected iff `λ₂ > 0` (Theorem 2.6).
-/

namespace Papers.arxiv_2307_03209

open scoped BigOperators Matrix

public section

namespace Semigraph

section EdgeWeights

variable {V : Type*} [DecidableEq V]

/-- The scalar weight `μ ∈ {1, 1/2, 1/4}` attached to a two-vertex edge `(u, v)` according to
whether zero, one, or both endpoints are middle-end vertices. -/
noncomputable def edgePairWeight (G : Semigraph V) (u v : V) : ℝ :=
  if G.IsMiddleEnd u ∧ G.IsMiddleEnd v then (1 / 4 : ℝ)
  else if G.IsMiddleEnd u ∨ G.IsMiddleEnd v then (1 / 2 : ℝ)
  else 1

lemma edgePairWeight_def (G : Semigraph V) (u v : V) :
    G.edgePairWeight u v =
      if G.IsMiddleEnd u ∧ G.IsMiddleEnd v then (1 / 4 : ℝ)
      else if G.IsMiddleEnd u ∨ G.IsMiddleEnd v then (1 / 2 : ℝ)
      else 1 := by
  rfl

private lemma edgeWeight_length_two (G : Semigraph V) {u v : V}
    (hl : 2 ≤ ([u, v] : List V).length) (hn : ([u, v] : List V).Nodup) :
    G.edgeWeight (SemigraphEdge.mk [u, v] hl hn) u v = G.edgePairWeight u v := by
  have huv : u ≠ v := by simpa using hn
  have hu : u ∈ SemigraphEdge.mk [u, v] hl hn := by simp
  have hv : v ∈ SemigraphEdge.mk [u, v] hl hn := by simp
  have hlen : (SemigraphEdge.mk [u, v] hl hn).length = 2 := by simp
  have hdist : (SemigraphEdge.mk [u, v] hl hn).edgeDist u v = 1 :=
    SemigraphEdge.edgeDist_eq_one_of_length_two hlen hu hv huv
  have hconsec : (SemigraphEdge.mk [u, v] hl hn).ConsecAdj u v := by
    rw [SemigraphEdge.consecAdj_iff]; exact hdist
  have heu : (SemigraphEdge.mk [u, v] hl hn).IsEnd u := by simp
  have hev : (SemigraphEdge.mk [u, v] hl hn).IsEnd v := by simp
  rw [edgeWeight_def, edgePairWeight_def]
  simp [hu, hv, huv, hlen, hconsec, heu, hev, hdist]

/-- Local pair weight `μ_{j, i}` for an edge given by vertex list `l` (0-indexed): equals `i`,
except `1/2` when `(j = 0, i = 1)` and `l[0]` is a middle-end vertex, or `(j + 1 = l.length - 1,
i = 1)` and `l[l.length - 1]` is a middle-end vertex. -/
noncomputable def edgeMu (G : Semigraph V) (l : List V) (j i : ℕ) : ℝ :=
  if (j = 0 ∧ i = 1 ∧ ∃ h : 0 < l.length, G.IsMiddleEnd (l[0]'h)) ∨
      (j + 1 = l.length - 1 ∧ i = 1 ∧
        ∃ h : l.length - 1 < l.length, G.IsMiddleEnd (l[l.length - 1]'h)) then
    (1 / 2 : ℝ)
  else (i : ℝ)

lemma edgeMu_def (G : Semigraph V) (l : List V) (j i : ℕ) :
    G.edgeMu l j i =
      if (j = 0 ∧ i = 1 ∧ ∃ h : 0 < l.length, G.IsMiddleEnd (l[0]'h)) ∨
          (j + 1 = l.length - 1 ∧ i = 1 ∧
            ∃ h : l.length - 1 < l.length, G.IsMiddleEnd (l[l.length - 1]'h)) then
        (1 / 2 : ℝ)
      else (i : ℝ) := by
  rfl

lemma edgeMu_eq (G : Semigraph V) {l : List V} (hl : 3 ≤ l.length) (j i : ℕ) :
    G.edgeMu l j i =
      if (j = 0 ∧ i = 1 ∧ G.IsMiddleEnd (l[0]'(by omega))) ∨
          (j + 1 = l.length - 1 ∧ i = 1 ∧
            G.IsMiddleEnd (l[l.length - 1]'(by omega))) then
        (1 / 2 : ℝ)
      else (i : ℝ) := by
  rw [edgeMu_def]
  have h0 : 0 < l.length := by omega
  have hlast : l.length - 1 < l.length := by omega
  simp [h0, hlast]

lemma edgeMu_pos (G : Semigraph V) (l : List V) (j : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    0 < G.edgeMu l j i := by
  rw [edgeMu_def]
  split_ifs
  · norm_num
  · exact Nat.cast_pos.mpr (by omega)

/-- On an edge of length at least `3`, the single-edge weight between `l[j]` and `l[j + i]`
coincides with `G.edgeMu l j i`. -/
lemma edgeWeight_getElem_of_length_ge_three (G : Semigraph V) {l : List V} (hl : 3 ≤ l.length)
    (hn : l.Nodup) {j i : ℕ} (hj : j < l.length - 1) (hi1 : 1 ≤ i) (hi2 : i ≤ l.length - 1 - j) :
    G.edgeWeight (SemigraphEdge.mk l (by omega) hn) (l[j]'(by omega)) (l[j + i]'(by omega)) =
      G.edgeMu l j i := by
  let e := SemigraphEdge.mk l (by omega) hn
  have hj_lt : j < l.length := by omega
  have hji_lt : j + i < l.length := by omega
  have hmem_j : l[j]'hj_lt ∈ e := SemigraphEdge.mem_mk.mpr (List.getElem_mem hj_lt)
  have hmem_ji : l[j + i]'hji_lt ∈ e := SemigraphEdge.mem_mk.mpr (List.getElem_mem hji_lt)
  have hne : l[j]'hj_lt ≠ l[j + i]'hji_lt := by
    intro heq
    have hidx := (List.Nodup.getElem_inj_iff hn).mp heq
    omega
  have hlen : e.length ≠ 2 := by
    simp only [e, SemigraphEdge.length_mk]
    omega
  have hdist : e.edgeDist (l[j]'hj_lt) (l[j + i]'hji_lt) = i := by
    simp only [e, SemigraphEdge.edgeDist_mk]
    have h1 : l[j]'hj_lt ∈ l := List.getElem_mem hj_lt
    have h2 : l[j + i]'hji_lt ∈ l := List.getElem_mem hji_lt
    simp only [h1, h2, and_self, ↓reduceIte]
    rw [List.Nodup.idxOf_getElem hn j hj_lt, List.Nodup.idxOf_getElem hn (j + i) hji_lt]
    omega
  have hconsec : e.ConsecAdj (l[j]'hj_lt) (l[j + i]'hji_lt) ↔ i = 1 := by
    rw [SemigraphEdge.consecAdj_iff, hdist]
  have hhead : l.head (by intro h; simp [h] at hl) = l[0]'(by omega) :=
    List.head_eq_getElem _
  have hlast : l.getLast (by intro h; simp [h] at hl) = l[l.length - 1]'(by omega) :=
    List.getLast_eq_getElem _
  have hend_j : e.IsEnd (l[j]'hj_lt) ↔ j = 0 := by
    rw [SemigraphEdge.isEnd_mk, hhead, hlast, List.Nodup.getElem_inj_iff hn,
      List.Nodup.getElem_inj_iff hn]
    omega
  have hend_ji : e.IsEnd (l[j + i]'hji_lt) ↔ j + i = l.length - 1 := by
    rw [SemigraphEdge.isEnd_mk, hhead, hlast, List.Nodup.getElem_inj_iff hn,
      List.Nodup.getElem_inj_iff hn]
    omega
  have hcond :
      (e.ConsecAdj (l[j]'hj_lt) (l[j + i]'hji_lt) ∧
        ((e.IsEnd (l[j]'hj_lt) ∧ G.IsMiddleEnd (l[j]'hj_lt)) ∨
         (e.IsEnd (l[j + i]'hji_lt) ∧ G.IsMiddleEnd (l[j + i]'hji_lt)))) ↔
      ((j = 0 ∧ i = 1 ∧ G.IsMiddleEnd (l[0]'(by omega))) ∨
       (j + 1 = l.length - 1 ∧ i = 1 ∧ G.IsMiddleEnd (l[l.length - 1]'(by omega)))) := by
    rw [hconsec, hend_j, hend_ji]
    constructor
    · rintro ⟨rfl, ⟨rfl, hm⟩ | ⟨hjl, hm⟩⟩
      · exact Or.inl ⟨rfl, rfl, hm⟩
      · refine Or.inr ⟨hjl, rfl, ?_⟩
        convert hm using 2
        exact hjl.symm
    · rintro (⟨rfl, rfl, hm⟩ | ⟨hjl, rfl, hm⟩)
      · exact ⟨rfl, Or.inl ⟨rfl, hm⟩⟩
      · refine ⟨rfl, Or.inr ⟨hjl, ?_⟩⟩
        convert hm using 2
  change G.edgeWeight e (l[j]'hj_lt) (l[j + i]'hji_lt) = G.edgeMu l j i
  rw [edgeWeight_def, edgeMu_eq G hl]
  simp only [hmem_j, hmem_ji, eq_true hne, and_self, ↓reduceIte, hlen, false_and, hcond, hdist]

private lemma eq_of_adjGraph_walk (G : Semigraph V) {x : V → ℝ}
    (hx : ∀ u v : V, G.Adjacent u v → x u = x v) :
    ∀ {u v : V}, G.adjGraph.Walk u v → x u = x v
  | _, _, .nil => rfl
  | _, _, .cons hadj p =>
      (hx _ _ (G.adjGraph_adj _ _ |>.mp hadj)).trans (G.eq_of_adjGraph_walk hx p)

private lemma eq_of_adjGraph_reachable (G : Semigraph V) {x : V → ℝ}
    (hx : ∀ u v : V, G.Adjacent u v → x u = x v) {u v : V}
    (hr : G.adjGraph.Reachable u v) : x u = x v :=
  let ⟨p⟩ := hr
  G.eq_of_adjGraph_walk hx p

end EdgeWeights

section QuadraticForms

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma symm_laplacian_quadForm (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) (x : V → ℝ) :
    x ⬝ᵥ (Matrix.of fun u v ↦ (if u = v then ∑ k : V, w u k else 0) - w u v) *ᵥ x =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, w u v * (x u - x v) ^ 2 := by
  have h1 :
      x ⬝ᵥ (Matrix.of fun u v ↦ (if u = v then ∑ k : V, w u k else 0) - w u v) *ᵥ x =
        ∑ u : V, ∑ v : V, w u v * x u ^ 2 - ∑ u : V, ∑ v : V, w u v * (x u * x v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_sub,
      Finset.mul_sum, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      ring
  have hswap :
      ∑ u : V, ∑ v : V, w u v * x v ^ 2 = ∑ u : V, ∑ v : V, w u v * x u ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hw v u]
  have h2 :
      ∑ u : V, ∑ v : V, w u v * (x u - x v) ^ 2 =
        ∑ u : V, ∑ v : V, w u v * x u ^ 2 -
          2 * ∑ u : V, ∑ v : V, w u v * (x u * x v) +
          ∑ u : V, ∑ v : V, w u v * x v ^ 2 := by
    have hexp : ∀ u v : V,
        w u v * (x u - x v) ^ 2 =
          w u v * x u ^ 2 - 2 * (w u v * (x u * x v)) + w u v * x v ^ 2 := by
      intro u v; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, h2, hswap]
  ring

private lemma symm_signlessLaplacian_quadForm (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u)
    (x : V → ℝ) :
    x ⬝ᵥ (Matrix.of fun u v ↦ (if u = v then ∑ k : V, w u k else 0) + w u v) *ᵥ x =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, w u v * (x u + x v) ^ 2 := by
  have h1 :
      x ⬝ᵥ (Matrix.of fun u v ↦ (if u = v then ∑ k : V, w u k else 0) + w u v) *ᵥ x =
        ∑ u : V, ∑ v : V, w u v * x u ^ 2 + ∑ u : V, ∑ v : V, w u v * (x u * x v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_add,
      Finset.mul_sum, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      ring
  have hswap :
      ∑ u : V, ∑ v : V, w u v * x v ^ 2 = ∑ u : V, ∑ v : V, w u v * x u ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hw v u]
  have h2 :
      ∑ u : V, ∑ v : V, w u v * (x u + x v) ^ 2 =
        ∑ u : V, ∑ v : V, w u v * x u ^ 2 +
          2 * ∑ u : V, ∑ v : V, w u v * (x u * x v) +
          ∑ u : V, ∑ v : V, w u v * x v ^ 2 := by
    have hexp : ∀ u v : V,
        w u v * (x u + x v) ^ 2 =
          w u v * x u ^ 2 + 2 * (w u v * (x u * x v)) + w u v * x v ^ 2 := by
      intro u v; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, h2, hswap]
  ring

/-- Quadratic form of the single-edge Laplacian matrix `L_e`. -/
theorem edgeLaplacianMatrix_quadForm (G : Semigraph V) (e : SemigraphEdge V) (x : V → ℝ) :
    x ⬝ᵥ G.edgeLaplacianMatrix e *ᵥ x =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.edgeWeight e u v * (x u - x v) ^ 2 := by
  have heq : G.edgeLaplacianMatrix e =
      Matrix.of fun u v ↦
        (if u = v then ∑ k : V, G.edgeWeight e u k else 0) - G.edgeWeight e u v := by
    ext u v; simp
  rw [heq]
  exact symm_laplacian_quadForm (G.edgeWeight e) (G.edgeWeight_symm e) x

/-- Quadratic form of the single-edge signless Laplacian matrix `Q_e`. -/
theorem edgeSignlessLaplacianMatrix_quadForm (G : Semigraph V) (e : SemigraphEdge V) (x : V → ℝ) :
    x ⬝ᵥ G.edgeSignlessLaplacianMatrix e *ᵥ x =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.edgeWeight e u v * (x u + x v) ^ 2 := by
  have heq : G.edgeSignlessLaplacianMatrix e =
      Matrix.of fun u v ↦
        (if u = v then ∑ k : V, G.edgeWeight e u k else 0) + G.edgeWeight e u v := by
    ext u v; simp
  rw [heq]
  exact symm_signlessLaplacian_quadForm (G.edgeWeight e) (G.edgeWeight_symm e) x

/-! ### Two-Vertex Edge Quadratic Form -/

/-- Quadratic form for a two-vertex semigraph edge `e = (u, v)`:
`xᵀ L_e x = μ (x u - x v)²`, where `μ = 1, 1/2, 1/4` according to endpoint types. -/
theorem edgeLaplacianMatrix_quadForm_length_two (G : Semigraph V) {u v : V}
    (hl : 2 ≤ ([u, v] : List V).length) (hn : ([u, v] : List V).Nodup) (x : V → ℝ) :
    x ⬝ᵥ G.edgeLaplacianMatrix (SemigraphEdge.mk [u, v] hl hn) *ᵥ x =
      G.edgePairWeight u v * (x u - x v) ^ 2 := by
  have huv : u ≠ v := by simpa using hn
  let e := SemigraphEdge.mk [u, v] hl hn
  rw [G.edgeLaplacianMatrix_quadForm e x]
  have hzero : ∀ a b : V, (a ≠ u ∧ a ≠ v) ∨ (b ≠ u ∧ b ≠ v) →
      G.edgeWeight e a b * (x a - x b) ^ 2 = 0 := by
    intro a b hab
    rcases hab with ⟨hau, hav⟩ | ⟨hbu, hbv⟩
    · have ha : a ∉ e := by simp [e, hau, hav]
      simp [G.edgeWeight_eq_zero_of_not_mem_left e ha]
    · have hb : b ∉ e := by simp [e, hbu, hbv]
      simp [G.edgeWeight_eq_zero_of_not_mem_right e hb]
  have houter :
      ∑ a : V, ∑ b : V, G.edgeWeight e a b * (x a - x b) ^ 2 =
        ∑ a ∈ ({u, v} : Finset V), ∑ b ∈ ({u, v} : Finset V),
          G.edgeWeight e a b * (x a - x b) ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset V))]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset V))]
      intro b _ hbn
      exact hzero a b (Or.inr (by simpa [not_or] using hbn))
    · intro a _ han
      exact Finset.sum_eq_zero fun b _ ↦ hzero a b (Or.inl (by simpa [not_or] using han))
  rw [houter, Finset.sum_pair huv, Finset.sum_pair huv, Finset.sum_pair huv]
  simp only [edgeWeight_self, zero_mul, zero_add, add_zero]
  rw [G.edgeWeight_symm e v u, edgeWeight_length_two G hl hn]
  ring

/-- Two-vertex edge quadratic form when both endpoints are pure end vertices (`μ = 1`). -/
theorem edgeLaplacianMatrix_quadForm_length_two_pureEnd (G : Semigraph V) {u v : V}
    (hl : 2 ≤ ([u, v] : List V).length) (hn : ([u, v] : List V).Nodup)
    (he : SemigraphEdge.mk [u, v] hl hn ∈ G.edges)
    (hu : G.IsPureEnd u) (hv : G.IsPureEnd v) (x : V → ℝ) :
    x ⬝ᵥ G.edgeLaplacianMatrix (SemigraphEdge.mk [u, v] hl hn) *ᵥ x = (x u - x v) ^ 2 := by
  have hnu : ¬ G.IsMiddleEnd u :=
    (G.isPureEnd_iff_not_isMiddleEnd_of_isEnd he (by simp)).mp hu
  have hnv : ¬ G.IsMiddleEnd v :=
    (G.isPureEnd_iff_not_isMiddleEnd_of_isEnd he (by simp)).mp hv
  rw [G.edgeLaplacianMatrix_quadForm_length_two hl hn x, edgePairWeight_def]
  simp [hnu, hnv]

/-- Two-vertex edge quadratic form when both endpoints are middle-end vertices (`μ = 1/4`). -/
theorem edgeLaplacianMatrix_quadForm_length_two_middleEnd (G : Semigraph V) {u v : V}
    (hl : 2 ≤ ([u, v] : List V).length) (hn : ([u, v] : List V).Nodup)
    (hu : G.IsMiddleEnd u) (hv : G.IsMiddleEnd v) (x : V → ℝ) :
    x ⬝ᵥ G.edgeLaplacianMatrix (SemigraphEdge.mk [u, v] hl hn) *ᵥ x =
      (1 / 4 : ℝ) * (x u - x v) ^ 2 := by
  rw [G.edgeLaplacianMatrix_quadForm_length_two hl hn x, edgePairWeight_def]
  simp [hu, hv]

/-- Two-vertex edge quadratic form when one endpoint is pure end and the other is middle-end
(`μ = 1/2`). -/
theorem edgeLaplacianMatrix_quadForm_length_two_half (G : Semigraph V) {u v : V}
    (hl : 2 ≤ ([u, v] : List V).length) (hn : ([u, v] : List V).Nodup)
    (he : SemigraphEdge.mk [u, v] hl hn ∈ G.edges)
    (h : (G.IsMiddleEnd u ∧ G.IsPureEnd v) ∨ (G.IsPureEnd u ∧ G.IsMiddleEnd v)) (x : V → ℝ) :
    x ⬝ᵥ G.edgeLaplacianMatrix (SemigraphEdge.mk [u, v] hl hn) *ᵥ x =
      (1 / 2 : ℝ) * (x u - x v) ^ 2 := by
  rw [G.edgeLaplacianMatrix_quadForm_length_two hl hn x, edgePairWeight_def]
  rcases h with ⟨hmu, hpv⟩ | ⟨hpu, hmv⟩
  · have hnv : ¬ G.IsMiddleEnd v :=
      (G.isPureEnd_iff_not_isMiddleEnd_of_isEnd he (by simp)).mp hpv
    simp [hmu, hnv]
  · have hnu : ¬ G.IsMiddleEnd u :=
      (G.isPureEnd_iff_not_isMiddleEnd_of_isEnd he (by simp)).mp hpu
    simp [hnu, hmv]

/-! ### Edge Quadratic Form for Length at Least 3 -/

omit [DecidableEq V] in
private lemma sum_univ_eq_sum_fin_of_not_mem {l : List V} (hn : l.Nodup) {f : V → ℝ}
    (hf : ∀ u : V, u ∉ l → f u = 0) :
    ∑ u : V, f u = ∑ a : Fin l.length, f (l[a.1]'a.2) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ l.toFinset)]
  · symm
    refine Finset.sum_nbij (fun a : Fin l.length ↦ l[a.1]'a.2) ?_ ?_ ?_ ?_
    · intro a _
      exact List.mem_toFinset.mpr (List.getElem_mem a.2)
    · intro a _ b _ hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hn).mp hab)
    · intro u hu
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu)
      exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  · intro u _ hun
    exact hf u (fun h ↦ hun (List.mem_toFinset.mpr h))

private lemma double_sum_symm_fin {k : ℕ} (g : Fin k → Fin k → ℝ)
    (hdiag : ∀ a, g a a = 0) (hsym : ∀ a b, g a b = g b a) :
    (1 / 2 : ℝ) * ∑ a : Fin k, ∑ b : Fin k, g a b =
      ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b : Fin k ↦ a < b), g a b := by
  have hsplit : ∀ a : Fin k,
      ∑ b : Fin k, g a b =
        ∑ b ∈ Finset.univ.filter (fun b : Fin k ↦ a < b), g a b +
        ∑ b ∈ Finset.univ.filter (fun b : Fin k ↦ b < a), g a b := by
    intro a
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin k ↦ a < b)]
    congr 1
    have hsub : Finset.univ.filter (fun b : Fin k ↦ b < a) ⊆
        Finset.univ.filter (fun b : Fin k ↦ ¬ a < b) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact not_lt.mpr (le_of_lt hb)
    symm
    refine Finset.sum_subset hsub ?_
    intro b hb hbn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hb hbn
    have hab : a = b := le_antisymm hbn hb
    subst hab
    exact hdiag a
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsym_sum :
      ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b : Fin k ↦ b < a), g a b =
        ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b : Fin k ↦ a < b), g a b := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp [hsym]
  rw [hsym_sum]
  ring

private lemma quadForm_of_nodup_list (G : Semigraph V) {l : List V} (hl : 2 ≤ l.length)
    (hn : l.Nodup) (x : V → ℝ) :
    x ⬝ᵥ G.edgeLaplacianMatrix (SemigraphEdge.mk l hl hn) *ᵥ x =
      ∑ j : Fin (l.length - 1), ∑ i : Fin (l.length - 1 - j.1),
        G.edgeWeight (SemigraphEdge.mk l hl hn) (l[j.1]'(by omega))
          (l[j.1 + (i.1 + 1)]'(by omega)) *
          (x (l[j.1]'(by omega)) - x (l[j.1 + (i.1 + 1)]'(by omega))) ^ 2 := by
  let e := SemigraphEdge.mk l hl hn
  rw [G.edgeLaplacianMatrix_quadForm e x]
  have h1 :
      ∑ u : V, ∑ v : V, G.edgeWeight e u v * (x u - x v) ^ 2 =
        ∑ a : Fin l.length, ∑ b : Fin l.length,
          G.edgeWeight e (l[a.1]'a.2) (l[b.1]'b.2) *
            (x (l[a.1]'a.2) - x (l[b.1]'b.2)) ^ 2 := by
    rw [sum_univ_eq_sum_fin_of_not_mem hn]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact sum_univ_eq_sum_fin_of_not_mem hn fun v hv ↦ by
        simp [G.edgeWeight_eq_zero_of_not_mem_right e (by simpa [e] using hv)]
    · intro u hu
      exact Finset.sum_eq_zero fun v _ ↦ by
        simp [G.edgeWeight_eq_zero_of_not_mem_left e (by simpa [e] using hu)]
  rw [h1, double_sum_symm_fin]
  · have hdrop :
        ∑ a : Fin l.length,
            ∑ b ∈ Finset.univ.filter (fun b : Fin l.length ↦ a < b),
              G.edgeWeight e (l[a.1]'a.2) (l[b.1]'b.2) *
                (x (l[a.1]'a.2) - x (l[b.1]'b.2)) ^ 2 =
          ∑ j : Fin (l.length - 1),
            ∑ b ∈ Finset.univ.filter (fun b : Fin l.length ↦ j.1 < b.1),
              G.edgeWeight e (l[j.1]'(by omega)) (l[b.1]'b.2) *
                (x (l[j.1]'(by omega)) - x (l[b.1]'b.2)) ^ 2 := by
      have hcard : l.length = (l.length - 1) + 1 := by omega
      let F : Fin l.length → ℝ := fun a ↦
        ∑ b ∈ Finset.univ.filter (fun b : Fin l.length ↦ a < b),
          G.edgeWeight e (l[a.1]'a.2) (l[b.1]'b.2) *
            (x (l[a.1]'a.2) - x (l[b.1]'b.2)) ^ 2
      have hlast : F ⟨l.length - 1, by omega⟩ = 0 := by
        have hempty :
            Finset.univ.filter
              (fun b : Fin l.length ↦ (⟨l.length - 1, by omega⟩ : Fin l.length) < b) = ∅ := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_lt]
          change b.1 ≤ l.length - 1
          omega
        simp [F, hempty]
      have hcast := Fin.sum_univ_castSucc (n := l.length - 1)
        (f := fun a : Fin ((l.length - 1) + 1) ↦ F (Fin.cast hcard.symm a))
      have h1' : ∑ a : Fin l.length, F a =
          ∑ a : Fin ((l.length - 1) + 1), F (Fin.cast hcard.symm a) :=
        Fintype.sum_equiv (finCongr hcard) _ _ (fun a ↦ by dsimp [finCongr])
      rw [h1', hcast]
      have hlast' : F (Fin.cast hcard.symm (Fin.last (l.length - 1))) = 0 := by
        convert hlast using 2
        exact Fin.ext rfl
      rw [hlast', add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rfl
    rw [hdrop]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    symm
    refine Finset.sum_nbij (fun i : Fin (l.length - 1 - j.1) ↦ ⟨j.1 + (i.1 + 1), by omega⟩)
      ?_ ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨⟨b.1 - j.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro i _; rfl
  · intro a; simp
  · intro a b; rw [G.edgeWeight_symm e]; ring

/-- Quadratic form for a semigraph edge `e` of length at least `3` (`Fin`-indexed form):
`xᵀ L_e x = ∑ j, ∑ i, μ_{j, i+1} (x l[j] - x l[j + i + 1])²`. -/
theorem edgeLaplacianMatrix_quadForm_of_length_ge_three (G : Semigraph V) {l : List V}
    (hl : 3 ≤ l.length) (hn : l.Nodup) (x : V → ℝ) :
    x ⬝ᵥ G.edgeLaplacianMatrix (SemigraphEdge.mk l (by omega) hn) *ᵥ x =
      ∑ j : Fin (l.length - 1), ∑ i : Fin (l.length - 1 - j.1),
        G.edgeMu l j.1 (i.1 + 1) *
          (x (l[j.1]'(by omega)) - x (l[j.1 + (i.1 + 1)]'(by omega))) ^ 2 := by
  rw [quadForm_of_nodup_list G (by omega) hn x]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [G.edgeWeight_getElem_of_length_ge_three hl hn j.2 (by omega) (by omega)]

/-- Quadratic form for a semigraph edge `e` of length at least `3` (`Finset.range`/`Finset.Icc`
form). -/
theorem edgeLaplacianMatrix_quadForm_of_length_ge_three_range (G : Semigraph V) {l : List V}
    (hl : 3 ≤ l.length) (hn : l.Nodup) (x : V → ℝ) :
    x ⬝ᵥ G.edgeLaplacianMatrix (SemigraphEdge.mk l (by omega) hn) *ᵥ x =
      ∑ j ∈ (Finset.range (l.length - 1)).attach,
        ∑ i ∈ (Finset.Icc 1 (l.length - 1 - j.1)).attach,
          G.edgeMu l j.1 i.1 *
            (x (l[j.1]'(by have := Finset.mem_range.mp j.2; omega)) -
              x (l[j.1 + i.1]'(by
                have := Finset.mem_range.mp j.2
                have := Finset.mem_Icc.mp i.2
                omega))) ^ 2 := by
  rw [G.edgeLaplacianMatrix_quadForm_of_length_ge_three hl hn x]
  refine Finset.sum_nbij (fun j : Fin (l.length - 1) ↦ ⟨j.1, Finset.mem_range.mpr j.2⟩)
    ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_attach _ _
  · intro j₁ _ j₂ _ h
    exact Fin.ext (congrArg Subtype.val h)
  · intro j _
    exact ⟨⟨j.1, Finset.mem_range.mp j.2⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  · intro j _
    refine Finset.sum_nbij
      (fun i : Fin (l.length - 1 - j.1) ↦
        ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by dsimp; omega⟩⟩)
      ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_attach _ _
    · intro i₁ _ i₂ _ h
      have hv : i₁.1 + 1 = i₂.1 + 1 := congrArg Subtype.val h
      exact Fin.ext (by omega)
    · intro i _
      have hi := Finset.mem_Icc.mp i.2
      dsimp at hi
      exact ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, Subtype.ext (by dsimp; omega)⟩
    · intro i _; rfl

/-! ### Positive Semidefiniteness of `L` and `Q` -/

/-- The Laplacian quadratic form equals the sum of the single-edge Laplacian quadratic forms. -/
theorem laplacianMatrix_quadForm_eq_sum_edges (G : Semigraph V) (x : V → ℝ) :
    x ⬝ᵥ G.laplacianMatrix *ᵥ x = ∑ e ∈ G.edges, x ⬝ᵥ G.edgeLaplacianMatrix e *ᵥ x := by
  rw [G.laplacianMatrix_eq_sum_edgeLaplacianMatrix, Matrix.sum_mulVec, dotProduct_sum]

/-- Global quadratic form of the semigraph Laplacian matrix `L`. -/
theorem laplacianMatrix_quadForm (G : Semigraph V) (x : V → ℝ) :
    x ⬝ᵥ G.laplacianMatrix *ᵥ x =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.adjMatrix u v * (x u - x v) ^ 2 := by
  have heq : G.laplacianMatrix =
      Matrix.of fun u v ↦
        (if u = v then ∑ k : V, G.adjMatrix u k else 0) - G.adjMatrix u v := by
    ext u v; simp [degree_def]
  rw [heq]
  exact symm_laplacian_quadForm G.adjMatrix (fun u v ↦ by
    simpa [Matrix.IsSymm, Matrix.transpose_apply] using congrFun (congrFun G.adjMatrix_symm v) u) x

/-- The Laplacian matrix `L` of any finite semigraph is positive semidefinite. -/
theorem laplacianMatrix_posSemidef (G : Semigraph V) : G.laplacianMatrix.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨G.laplacianMatrix_isHermitian, fun x ↦ ?_⟩
  simp only [star_trivial]
  rw [G.laplacianMatrix_quadForm x]
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
  exact mul_nonneg (G.adjMatrix_nonneg u v) (sq_nonneg _)

/-- Every Laplacian eigenvalue of a finite semigraph is nonnegative. -/
theorem laplacianEigenvalues_nonneg (G : Semigraph V) (i : Fin (Fintype.card V)) :
    0 ≤ G.laplacianEigenvalues i := by
  rw [laplacianEigenvalues_def]
  exact Matrix.PosSemidef.eigenvaluesInc_nonneg G.laplacianMatrix_posSemidef i

/-- The signless Laplacian quadratic form equals the sum of the single-edge signless Laplacian
quadratic forms. -/
theorem signlessLaplacianMatrix_quadForm_eq_sum_edges (G : Semigraph V) (x : V → ℝ) :
    x ⬝ᵥ G.signlessLaplacianMatrix *ᵥ x =
      ∑ e ∈ G.edges, x ⬝ᵥ G.edgeSignlessLaplacianMatrix e *ᵥ x := by
  rw [G.signlessLaplacianMatrix_eq_sum_edgeSignlessLaplacianMatrix, Matrix.sum_mulVec,
    dotProduct_sum]

/-- Global quadratic form of the semigraph signless Laplacian matrix `Q = D + A`. -/
theorem signlessLaplacianMatrix_quadForm (G : Semigraph V) (x : V → ℝ) :
    x ⬝ᵥ G.signlessLaplacianMatrix *ᵥ x =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.adjMatrix u v * (x u + x v) ^ 2 := by
  have heq : G.signlessLaplacianMatrix =
      Matrix.of fun u v ↦
        (if u = v then ∑ k : V, G.adjMatrix u k else 0) + G.adjMatrix u v := by
    ext u v; simp [degree_def]
  rw [heq]
  exact symm_signlessLaplacian_quadForm G.adjMatrix (fun u v ↦ by
    simpa [Matrix.IsSymm, Matrix.transpose_apply] using congrFun (congrFun G.adjMatrix_symm v) u) x

/-- The signless Laplacian matrix `Q = D + A` of any finite semigraph is positive semidefinite. -/
theorem signlessLaplacianMatrix_posSemidef (G : Semigraph V) :
    G.signlessLaplacianMatrix.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨G.signlessLaplacianMatrix_isHermitian, fun x ↦ ?_⟩
  simp only [star_trivial]
  rw [G.signlessLaplacianMatrix_quadForm x]
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
  exact mul_nonneg (G.adjMatrix_nonneg u v) (sq_nonneg _)

/-! ### Algebraic Connectivity -/

/-- The smallest Laplacian eigenvalue `λ₁` of any nonempty finite semigraph is `0`. -/
theorem laplacianEigenvalues_zero [Nonempty V] (G : Semigraph V) :
    G.laplacianEigenvalues ⟨0, Fintype.card_pos⟩ = 0 := by
  have hge : 0 ≤ G.laplacianEigenvalues ⟨0, Fintype.card_pos⟩ :=
    G.laplacianEigenvalues_nonneg ⟨0, Fintype.card_pos⟩
  have h1ne : (1 : V → ℝ) ≠ 0 := by
    obtain ⟨v⟩ := ‹Nonempty V›
    intro h
    have := congrFun h v
    simp at this
  have hle : G.laplacianEigenvalues ⟨0, Fintype.card_pos⟩ ≤
      Matrix.rayleighQuotient G.laplacianMatrix (1 : V → ℝ) := by
    rw [laplacianEigenvalues_def]
    exact G.laplacianMatrix_isHermitian.eigenvaluesInc_zero_le_rayleighQuotient h1ne
  rw [Matrix.rayleighQuotient_def, G.laplacianMatrix_mulVec_one, dotProduct_zero, zero_div] at hle
  linarith

/-- The Laplacian quadratic form vanishes at `x` iff `x` takes the same value on every pair of
adjacent vertices. -/
theorem laplacianMatrix_quadForm_eq_zero_iff (G : Semigraph V) (x : V → ℝ) :
    x ⬝ᵥ G.laplacianMatrix *ᵥ x = 0 ↔ ∀ u v : V, G.Adjacent u v → x u = x v := by
  rw [G.laplacianMatrix_quadForm x]
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [mul_eq_zero, or_iff_right hhalf]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (G.adjMatrix_nonneg u v) (sq_nonneg _))]
  constructor
  · intro h u v hadj
    have hu := h u (Finset.mem_univ u)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦
      mul_nonneg (G.adjMatrix_nonneg u w) (sq_nonneg _))] at hu
    have huv := hu v (Finset.mem_univ v)
    have hpos : 0 < G.adjMatrix u v := (G.adjMatrix_pos_iff u v).mpr hadj
    rcases mul_eq_zero.mp huv with h0 | hsq
    · linarith
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h u _
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hadj : G.Adjacent u v
    · simp [h u v hadj]
    · rw [G.adjMatrix_eq_zero_of_not_adjacent hadj]
      simp

/-- A vector `x` lies in the kernel of `L` iff `x` is constant on adjacent pairs of vertices. -/
theorem laplacianMatrix_mulVec_eq_zero_iff (G : Semigraph V) (x : V → ℝ) :
    G.laplacianMatrix *ᵥ x = 0 ↔ ∀ u v : V, G.Adjacent u v → x u = x v := by
  constructor
  · intro h
    apply (G.laplacianMatrix_quadForm_eq_zero_iff x).mp
    rw [h, dotProduct_zero]
  · intro h
    ext u
    simp only [Matrix.mulVec, dotProduct, laplacianMatrix_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, degree_def,
      Finset.sum_mul, Pi.zero_apply]
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hadj : G.Adjacent u v
    · rw [h u v hadj]
    · rw [G.adjMatrix_eq_zero_of_not_adjacent hadj]
      simp

/-- On a nontrivial finite vertex set, the kernel of the semigraph Laplacian equals the span of
the all-ones vector iff the semigraph is connected. -/
theorem ker_laplacianMatrix_eq_span_one_iff_isConnected [Nontrivial V] (G : Semigraph V) :
    LinearMap.ker G.laplacianMatrix.mulVecLin = Submodule.span ℝ {(1 : V → ℝ)} ↔
      G.IsConnected := by
  rw [G.isConnected_iff_adjGraph_connected]
  constructor
  · intro hker
    refine ⟨fun u v ↦ ?_⟩
    by_contra hnr
    classical
    let x : V → ℝ := fun w ↦ if G.adjGraph.Reachable u w then 1 else 0
    have hx_ker : x ∈ LinearMap.ker G.laplacianMatrix.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, G.laplacianMatrix_mulVec_eq_zero_iff]
      intro a b hab
      have hiff : G.adjGraph.Reachable u a ↔ G.adjGraph.Reachable u b :=
        ⟨fun h ↦ h.trans (SimpleGraph.Adj.reachable ((G.adjGraph_adj a b).mpr hab)),
         fun h ↦ h.trans (SimpleGraph.Adj.reachable ((G.adjGraph_adj b a).mpr hab.symm))⟩
      simp [x, hiff]
    rw [hker, Submodule.mem_span_singleton] at hx_ker
    rcases hx_ker with ⟨c, hc⟩
    have hu : x u = c := by
      have := congrFun hc u
      simpa using this.symm
    have hv : x v = c := by
      have := congrFun hc v
      simpa using this.symm
    have hxu : x u = 1 := by simp [x]
    have hxv : x v = 0 := by simp [x, hnr]
    linarith
  · intro hconn
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, G.laplacianMatrix_mulVec_eq_zero_iff,
      Submodule.mem_span_singleton]
    constructor
    · intro hx
      obtain ⟨v₀⟩ := ‹Nontrivial V›.to_nonempty
      refine ⟨x v₀, funext fun v ↦ ?_⟩
      simpa using (G.eq_of_adjGraph_reachable hx (hconn v₀ v))
    · rintro ⟨c, rfl⟩ u v _
      simp

/-- Algebraic connectivity of a semigraph: for `|V| ≥ 2`, `G` is connected iff its second smallest
Laplacian eigenvalue `λ₂` is strictly positive. -/
theorem isConnected_iff_second_laplacianEigenvalue_pos (G : Semigraph V)
    (hcard : 2 ≤ Fintype.card V) :
    G.IsConnected ↔ 0 < G.laplacianEigenvalues ⟨1, by omega⟩ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let j₁ : Fin (Fintype.card V) := ⟨1, by omega⟩
  have hnonneg : 0 ≤ G.laplacianEigenvalues j₁ := G.laplacianEigenvalues_nonneg j₁
  have hpos_iff : 0 < G.laplacianEigenvalues j₁ ↔ G.laplacianEigenvalues j₁ ≠ 0 :=
    ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne hnonneg (Ne.symm hne)⟩
  have hzero_iff_rank :
      G.laplacianEigenvalues j₁ = 0 ↔ G.laplacianMatrix.rank ≤ Fintype.card V - 2 := by
    have hjrev : j₁.rev.1 = Fintype.card V - 2 := by
      simp only [Fin.val_rev, j₁]
    rw [laplacianEigenvalues_def, Matrix.IsHermitian.eigenvaluesInc_def]
    constructor
    · intro h0
      rw [Matrix.PosSemidef.rank_le_iff_eigenvalues₀_eq_zero G.laplacianMatrix_posSemidef
        (Fintype.card V - 2)]
      intro i hi
      have hge0 : 0 ≤ G.laplacianMatrix_isHermitian.eigenvalues₀ i :=
        Matrix.PosSemidef.eigenvalues₀_nonneg G.laplacianMatrix_posSemidef i
      have hle : G.laplacianMatrix_isHermitian.eigenvalues₀ i ≤
          G.laplacianMatrix_isHermitian.eigenvalues₀ j₁.rev :=
        G.laplacianMatrix_isHermitian.eigenvalues₀_antitone (by
          change j₁.rev.1 ≤ i.1; omega)
      linarith
    · intro hrank
      exact Matrix.PosSemidef.eigenvalues₀_eq_zero_of_rank_le G.laplacianMatrix_posSemidef
        hrank j₁.rev (by omega)
  have hspan_le :
      Submodule.span ℝ {(1 : V → ℝ)} ≤ LinearMap.ker G.laplacianMatrix.mulVecLin := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact G.laplacianMatrix_mulVec_one
  have h1ne : (1 : V → ℝ) ≠ 0 := by
    obtain ⟨v⟩ := ‹Nontrivial V›.to_nonempty
    intro h
    have := congrFun h v
    simp at this
  have hspan_finrank : Module.finrank ℝ (Submodule.span ℝ {(1 : V → ℝ)}) = 1 :=
    finrank_span_singleton h1ne
  have hrank_nullity :
      G.laplacianMatrix.rank + Module.finrank ℝ (LinearMap.ker G.laplacianMatrix.mulVecLin) =
        Fintype.card V := by
    have hr := LinearMap.finrank_range_add_finrank_ker G.laplacianMatrix.mulVecLin
    rw [Module.finrank_pi] at hr
    simpa [Matrix.rank] using hr
  have hker_le_one :
      1 ≤ Module.finrank ℝ (LinearMap.ker G.laplacianMatrix.mulVecLin) := by
    rw [← hspan_finrank]
    exact Submodule.finrank_mono hspan_le
  have hrank_iff_ne :
      G.laplacianMatrix.rank ≤ Fintype.card V - 2 ↔
        LinearMap.ker G.laplacianMatrix.mulVecLin ≠ Submodule.span ℝ {(1 : V → ℝ)} := by
    constructor
    · intro hrank heq
      rw [heq, hspan_finrank] at hrank_nullity
      omega
    · intro hne
      have hne_fr : Module.finrank ℝ (LinearMap.ker G.laplacianMatrix.mulVecLin) ≠ 1 := by
        intro h1
        apply hne
        exact (Submodule.eq_of_le_of_finrank_eq hspan_le (by omega)).symm
      omega
  rw [hpos_iff, ← G.ker_laplacianMatrix_eq_span_one_iff_isConnected, ← not_iff_not]
  push Not
  exact hrank_iff_ne.symm.trans hzero_iff_rank.symm

end QuadraticForms

end Semigraph

/-! ### Worked 7-Vertex Semigraph Example -/

/-- Edge `(w₁, w₂, w₃, w₄)` of the 7-vertex example semigraph. -/
def exampleEdge1 : SemigraphEdge (Fin 7) :=
  SemigraphEdge.mk [0, 1, 2, 3] (by decide) (by decide)

/-- Edge `(w₂, w₅, w₆)` of the 7-vertex example semigraph. -/
def exampleEdge2 : SemigraphEdge (Fin 7) :=
  SemigraphEdge.mk [1, 4, 5] (by decide) (by decide)

/-- Edge `(w₃, w₇, w₆)` of the 7-vertex example semigraph. -/
def exampleEdge3 : SemigraphEdge (Fin 7) :=
  SemigraphEdge.mk [2, 6, 5] (by decide) (by decide)

/-- Edge `(w₅, w₇)` of the 7-vertex example semigraph. -/
def exampleEdge4 : SemigraphEdge (Fin 7) :=
  SemigraphEdge.mk [4, 6] (by decide) (by decide)

/-- The 7-vertex example semigraph on `Fin 7` (`0..6` representing `w₁..w₇`) with edge set
`{(w₁, w₂, w₃, w₄), (w₂, w₅, w₆), (w₃, w₇, w₆), (w₅, w₇)}`. -/
def exampleSemigraph : Semigraph (Fin 7) where
  edges := {exampleEdge1, exampleEdge2, exampleEdge3, exampleEdge4}
  linear := by
    intro e₁ he₁ e₂ he₂ hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl | rfl <;>
      rcases he₂ with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | (simp only [exampleEdge1, exampleEdge2, exampleEdge3, exampleEdge4,
          SemigraphEdge.toFinset_mk]; decide)

private lemma exampleEdge_ne_12 : exampleEdge1 ≠ exampleEdge2 := by decide
private lemma exampleEdge_ne_13 : exampleEdge1 ≠ exampleEdge3 := by decide
private lemma exampleEdge_ne_14 : exampleEdge1 ≠ exampleEdge4 := by decide
private lemma exampleEdge_ne_23 : exampleEdge2 ≠ exampleEdge3 := by decide
private lemma exampleEdge_ne_24 : exampleEdge2 ≠ exampleEdge4 := by decide
private lemma exampleEdge_ne_34 : exampleEdge3 ≠ exampleEdge4 := by decide

/-- Exact classification of pure end vertices in `exampleSemigraph`: `{w₁, w₄, w₆}`. -/
theorem exampleSemigraph_isPureEnd_iff (v : Fin 7) :
    exampleSemigraph.IsPureEnd v ↔ v = 0 ∨ v = 3 ∨ v = 5 := by
  fin_cases v <;> decide

/-- Exact classification of middle-end vertices in `exampleSemigraph`: `{w₂, w₃, w₅, w₇}`. -/
theorem exampleSemigraph_isMiddleEnd_iff (v : Fin 7) :
    exampleSemigraph.IsMiddleEnd v ↔ v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 6 := by
  fin_cases v <;> decide

/-- Vertex `w₃` (index `2`) is a middle-end vertex of `exampleSemigraph` (middle of `e₁`, end of
`e₃`). -/
theorem exampleSemigraph_w3_isMiddleEnd : exampleSemigraph.IsMiddleEnd 2 := by
  decide

/-- Vertex `w₃` (index `2`) is not a pure middle vertex of `exampleSemigraph`. -/
theorem exampleSemigraph_w3_not_isPureMiddle : ¬ exampleSemigraph.IsPureMiddle 2 := by
  decide

/-- The 7-vertex example semigraph is connected. -/
theorem exampleSemigraph_isConnected : exampleSemigraph.IsConnected := by
  rw [exampleSemigraph.isConnected_iff_adjGraph_connected]
  have hreach0 : ∀ v : Fin 7, exampleSemigraph.adjGraph.Reachable 0 v := by
    have h01 : exampleSemigraph.adjGraph.Adj 0 1 := by simp only [Semigraph.adjGraph_adj]; decide
    have h02 : exampleSemigraph.adjGraph.Adj 0 2 := by simp only [Semigraph.adjGraph_adj]; decide
    have h03 : exampleSemigraph.adjGraph.Adj 0 3 := by simp only [Semigraph.adjGraph_adj]; decide
    have h14 : exampleSemigraph.adjGraph.Adj 1 4 := by simp only [Semigraph.adjGraph_adj]; decide
    have h15 : exampleSemigraph.adjGraph.Adj 1 5 := by simp only [Semigraph.adjGraph_adj]; decide
    have h26 : exampleSemigraph.adjGraph.Adj 2 6 := by simp only [Semigraph.adjGraph_adj]; decide
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h02.reachable
    · exact h03.reachable
    · exact h01.reachable.trans h14.reachable
    · exact h01.reachable.trans h15.reachable
    · exact h02.reachable.trans h26.reachable
  exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

/-- Exact true Laplacian matrix of `exampleSemigraph`. -/
noncomputable def exampleLaplacianExpected : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of ![
    ![ 6,        -1,       -2,       -3,       0,        0,        0      ],
    ![-1,        13 / 2,   -1,       -2,      -(1 / 2), -2,        0      ],
    ![-2,        -1,       13 / 2,   -1,       0,       -2,       -(1 / 2)],
    ![-3,        -2,       -1,        6,       0,        0,        0      ],
    ![ 0,       -(1 / 2),   0,        0,       7 / 4,   -1,       -(1 / 4)],
    ![ 0,        -2,       -2,        0,      -1,        6,       -1      ],
    ![ 0,         0,      -(1 / 2),   0,      -(1 / 4), -1,        7 / 4  ]
  ]

private lemma exampleSemigraph_adjMatrix_eq (u v : Fin 7) :
    exampleSemigraph.adjMatrix u v =
      exampleSemigraph.edgeWeight exampleEdge1 u v +
      exampleSemigraph.edgeWeight exampleEdge2 u v +
      exampleSemigraph.edgeWeight exampleEdge3 u v +
      exampleSemigraph.edgeWeight exampleEdge4 u v := by
  rw [Semigraph.adjMatrix_apply]
  change ∑ e ∈ ({exampleEdge1, exampleEdge2, exampleEdge3, exampleEdge4} :
      Finset (SemigraphEdge (Fin 7))), exampleSemigraph.edgeWeight e u v = _
  rw [Finset.sum_insert (by simp [exampleEdge_ne_12, exampleEdge_ne_13, exampleEdge_ne_14]),
    Finset.sum_insert (by simp [exampleEdge_ne_23, exampleEdge_ne_24]),
    Finset.sum_insert (by simp [exampleEdge_ne_34]),
    Finset.sum_singleton]
  ring

private lemma exampleSemigraph_edgeWeight_eval (e : SemigraphEdge (Fin 7)) (u v : Fin 7) :
    exampleSemigraph.edgeWeight e u v =
      if u ∈ e ∧ v ∈ e ∧ u ≠ v then
        if e.length = 2 ∧ exampleSemigraph.IsMiddleEnd u ∧ exampleSemigraph.IsMiddleEnd v then
          (1 / 4 : ℝ)
        else if e.ConsecAdj u v ∧
            ((e.IsEnd u ∧ exampleSemigraph.IsMiddleEnd u) ∨
             (e.IsEnd v ∧ exampleSemigraph.IsMiddleEnd v)) then (1 / 2 : ℝ)
        else (e.edgeDist u v : ℝ)
      else 0 :=
  exampleSemigraph.edgeWeight_def e u v

/-- Full entrywise verification of the exact Laplacian matrix of `exampleSemigraph`. -/
theorem exampleSemigraph_laplacianMatrix :
    exampleSemigraph.laplacianMatrix = exampleLaplacianExpected := by
  ext u v
  rw [Semigraph.laplacianMatrix_apply, Semigraph.degree_def, Fin.sum_univ_seven]
  simp only [exampleSemigraph_adjMatrix_eq, exampleSemigraph_edgeWeight_eval]
  fin_cases u <;> fin_cases v <;>
    simp only [exampleLaplacianExpected, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Fin.isValue] <;>
    norm_num [exampleEdge1, exampleEdge2, exampleEdge3, exampleEdge4,
      exampleSemigraph_isMiddleEnd_iff, SemigraphEdge.consecAdj_iff]

/-- Entry `(w₂, w₆)` of the Laplacian of `exampleSemigraph` is `-2` (not `+2`). -/
theorem exampleSemigraph_laplacian_1_5 : exampleSemigraph.laplacianMatrix 1 5 = -2 := by
  rw [exampleSemigraph_laplacianMatrix]
  norm_num [exampleLaplacianExpected]

/-- Entry `(w₃, w₇)` of the Laplacian of `exampleSemigraph` is `-1/2` (not `-1`). -/
theorem exampleSemigraph_laplacian_2_6 : exampleSemigraph.laplacianMatrix 2 6 = -(1 / 2) := by
  rw [exampleSemigraph_laplacianMatrix]
  norm_num [exampleLaplacianExpected]

/-- Diagonal entry `(w₃, w₃)` of the Laplacian of `exampleSemigraph` is `13/2` (not `7`). -/
theorem exampleSemigraph_laplacian_2_2 : exampleSemigraph.laplacianMatrix 2 2 = 13 / 2 := by
  rw [exampleSemigraph_laplacianMatrix]
  norm_num [exampleLaplacianExpected]

/-- Diagonal entry `(w₇, w₇)` of the Laplacian of `exampleSemigraph` is `7/4` (not `9/4`). -/
theorem exampleSemigraph_laplacian_6_6 : exampleSemigraph.laplacianMatrix 6 6 = 7 / 4 := by
  rw [exampleSemigraph_laplacianMatrix]
  norm_num [exampleLaplacianExpected]

end

end Papers.arxiv_2307_03209
