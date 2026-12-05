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

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2312_04797.DiameterBounds

import PaperLib.LinearAlgebra.Matrix.EquitablePartition
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.EquivFin

/-!
# Tightness, Counterexamples, and Non-Vacuity for Diameter Eigenvalue Bounds

This module formalizes the sharpness remarks, threshold counterexamples, source-remark errata, and
non-vacuity witnesses accompanying Theorem `\label{diameter-x}` of `arXiv:2312.04797` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_04797.roots_charpoly_signlessLapMatrix_completeGraph` and
  `Papers.arxiv_2312_04797.erratum_completeGraph_eig_multiplicity`: signless Laplacian roots of
  `K_n` and refutation of the `n - 2` multiplicity typo at `main.tex` line 708.
* `Papers.arxiv_2312_04797.completeGraph_diam_one_sharpness` and
  `Papers.arxiv_2312_04797.completeGraphMinusEdge_diam_two_sharpness`: tightness of
  `diam - 1 ≤ m[0, n - 2)` for `d = 1, 2`.
* `Papers.arxiv_2312_04797.pathGraph_diam_sub_one_counterexample`,
  `Papers.arxiv_2312_04797.induced_path_pred_counterexample`,
  `Papers.arxiv_2312_04797.graphGndt_sub_two_two_induced_path_witness`, and
  `Papers.arxiv_2312_04797.erratum_induced_path_pred_ineq_counterexample`: threshold sharpness
  at `d ∈ {n - 2, n - 1}` and disproof of `m_G[0, 2) ≤ m_{P_{n - 1}}[0, 2)` at `main.tex` L711.
* `Papers.arxiv_2312_04797.diameter_bounds_nonvacuity_witness`: non-vacuity witness for
  `signlessLapEigenvalueCount_diam_piecewise_ge`.

## Source correspondence

* `main.tex` lines 707–712 (remarks after `\label{diameter-x}`).
-/

public section

namespace Papers.arxiv_2312_04797

open SimpleGraph Matrix
open scoped Matrix Polynomial Finset

/-! ### 1. Private Helpers and Auxiliary Counterexample Graph -/

private lemma eig_lt_of_le_count_Ico_zero {V : Type*} [Fintype V] (G : SimpleGraph V) {c : ℝ}
    {m : ℕ} (hm : m < Fintype.card V)
    (hcnt : Fintype.card V - m ≤ G.signlessLapEigenvalueCount (Set.Ico 0 c)) :
    G.signlessLapEigenvalues ⟨m, hm⟩ < c := by
  rw [G.le_signlessLapEigenvalueCount_Ico_zero_iff (by omega)] at hcnt
  convert hcnt.2 using 2; ext; dsimp; omega

private lemma le_count_Ico_zero_of_eig_lt {V : Type*} [Fintype V] (G : SimpleGraph V) {c : ℝ}
    {m k : ℕ} (hm : m < Fintype.card V) (hk : k ≤ Fintype.card V - m)
    (hlt : G.signlessLapEigenvalues ⟨m, hm⟩ < c) :
    k ≤ G.signlessLapEigenvalueCount (Set.Ico 0 c) := by
  have hk' : Fintype.card V - m ≤ G.signlessLapEigenvalueCount (Set.Ico 0 c) := by
    rw [G.le_signlessLapEigenvalueCount_Ico_zero_iff (by omega)]
    exact ⟨Nat.sub_le _ _, by convert hlt using 2; ext; dsimp; omega⟩
  exact hk.trans hk'

private lemma pathGraph_diam_eq {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.pathGraph n).diam = n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn := SimpleGraph.connected_pathGraph.mpr (by omega : n ≠ 0)
  have hwalk : ∀ {a k : ℕ} (_ : a + k < n),
      ∃ w : (SimpleGraph.pathGraph n).Walk ⟨a, by omega⟩ ⟨a + k, by omega⟩, w.length = k := by
    intro a k hk; induction k with
    | zero => exact ⟨.nil, rfl⟩
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih (by omega)
      exact ⟨w.concat (SimpleGraph.pathGraph_adj.mpr (.inl rfl)), by simp [hw]⟩
  have hdist_le : ∀ u v : Fin n, (SimpleGraph.pathGraph n).dist u v ≤ n - 1 := fun u v ↦ by
    wlog huv : u.val ≤ v.val generalizing u v
    · rw [SimpleGraph.dist_comm]; exact this v u (by omega)
    obtain ⟨w, hw⟩ := hwalk (a := u.val) (k := v.val - u.val) (by omega)
    have hle := SimpleGraph.dist_le
      (w.copy (show _ = u from Fin.ext rfl) (show _ = v from Fin.ext (by dsimp; omega)))
    rw [SimpleGraph.Walk.length_copy, hw] at hle; omega
  have hlip : ∀ {u v : Fin n} (w : (SimpleGraph.pathGraph n).Walk u v),
      v.val ≤ u.val + w.length := by
    intro u v w; induction w with
    | nil => simp
    | @cons x y z hxy w ih => rw [SimpleGraph.pathGraph_adj] at hxy; simp; omega
  have hlow : n - 1 ≤ (SimpleGraph.pathGraph n).diam := by
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist ⟨0, by omega⟩ ⟨n - 1, by omega⟩
    have h0 := hlip w; simp only [zero_add] at h0
    have hle := SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hconn)
      (u := (⟨0, by omega⟩ : Fin n)) (v := ⟨n - 1, by omega⟩)
    omega
  obtain ⟨u, v, huv⟩ := SimpleGraph.exists_dist_eq_diam (G := SimpleGraph.pathGraph n)
  exact le_antisymm (huv ▸ hdist_le u v) hlow

/-- The 9-vertex tree formed by the path `P_8` on vertices `0..7` together with a pendant vertex
`8` adjacent to `1`. -/
def pathGraphPlusPendant9 : SimpleGraph (Fin 9) where
  Adj u v :=
    (u.val < 8 ∧ v.val < 8 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
    (u.val = 1 ∧ v.val = 8) ∨ (u.val = 8 ∧ v.val = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, hv, hp⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [.inl ⟨hv, hu, hp.symm⟩, .inr (.inr ⟨h2, h1⟩), .inr (.inl ⟨h2, h1⟩)]⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, _, _⟩ | _ | _ <;> omega⟩

/-- Definitional characterization of `pathGraphPlusPendant9.Adj`. -/
theorem pathGraphPlusPendant9_def :
    pathGraphPlusPendant9.Adj = fun u v ↦
      (u.val < 8 ∧ v.val < 8 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
      (u.val = 1 ∧ v.val = 8) ∨ (u.val = 8 ∧ v.val = 1) := by rfl

@[simp]
theorem pathGraphPlusPendant9_adj (u v : Fin 9) :
    pathGraphPlusPendant9.Adj u v ↔
      (u.val < 8 ∧ v.val < 8 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
      (u.val = 1 ∧ v.val = 8) ∨ (u.val = 8 ∧ v.val = 1) := by rfl

instance instDecidableRelPathGraphPlusPendant9Adj : DecidableRel pathGraphPlusPendant9.Adj :=
  fun u v ↦ decidable_of_iff _ (pathGraphPlusPendant9_adj u v).symm

/-! ### 2. Complete Graph Roots and Tightness for `d = 1, 2` -/

/-- Signless Laplacian roots of `completeGraph (Fin n)` (`1 ≤ n`): `{2n - 2}` together with
`n - 1` copies of `n - 2`. -/
theorem roots_charpoly_signlessLapMatrix_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    ((SimpleGraph.completeGraph (Fin n)).signlessLapMatrix ℝ).charpoly.roots =
      {2 * (n : ℝ) - 2} + Multiset.replicate (n - 1) ((n : ℝ) - 2) := by
  let p : Fin 1 → ℕ := ![n]; let d : Fin 1 → ℝ := ![(n : ℝ) - 1]; let c : Fin 1 → ℝ := ![1]
  let e : (Σ k : Fin 1, Fin (p k)) ≃ Fin n :=
    { toFun := fun ⟨k, j⟩ ↦ Fin.cast (by fin_cases k; rfl) j
      invFun := fun j ↦ ⟨0, Fin.cast (by simp [p]) j⟩
      left_inv := fun ⟨k, j⟩ ↦ by fin_cases k; rfl
      right_inv := fun _ ↦ rfl }
  let M := shiftedBlockEquitableMatrix p d c 0
  have hsub : ((SimpleGraph.completeGraph (Fin n)).signlessLapMatrix ℝ).submatrix e e = M := by
    ext u w; by_cases huw : u = w
    · subst huw
      have hdeg : (SimpleGraph.completeGraph (Fin n)).degree (e u) = n - 1 := by
        rw [← card_neighborFinset_eq_degree,
          show (SimpleGraph.completeGraph (Fin n)).neighborFinset (e u) = Finset.univ.erase (e u)
            by ext z; simp [SimpleGraph.completeGraph_eq_top],
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      simp only [Matrix.submatrix_apply, signlessLapMatrix_apply_eq, M,
        shiftedBlockEquitableMatrix_apply, ↓reduceIte, hdeg, Nat.cast_sub hn]
      rcases u with ⟨k, _⟩; fin_cases k; simp [d]
    · have hne : e u ≠ e w := e.injective.ne huw
      have hu1 : u.1 = 0 := Fin.eq_zero u.1
      have hw1 : w.1 = 0 := Fin.eq_zero w.1
      rw [Matrix.submatrix_apply, signlessLapMatrix_apply_ne _ ℝ hne]
      dsimp only [M]
      rw [shiftedBlockEquitableMatrix_apply, ite_eq_right_iff.mpr fun h ↦ (huw h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h (hu1.trans hw1.symm)).elim, hu1]
      simp [SimpleGraph.completeGraph_eq_top, hne, c]
  have hchar : ((SimpleGraph.completeGraph (Fin n)).signlessLapMatrix ℝ).charpoly = M.charpoly := by
    rw [← hsub]
    exact (Matrix.charpoly_reindex e.symm
      ((SimpleGraph.completeGraph (Fin n)).signlessLapMatrix ℝ)).symm
  have hQ : shiftedBlockEquitableQuotient p d c 0 = Matrix.diagonal ![2 * (n : ℝ) - 2] := by
    ext a b; fin_cases a; fin_cases b
    simp [shiftedBlockEquitableQuotient_apply, p, d, c, Nat.cast_sub hn]; ring
  rw [hchar, roots_charpoly_shiftedBlockEquitableMatrix p (fun k ↦ by fin_cases k; simpa [p]) d c 0,
    Fin.sum_univ_one, hQ, Matrix.charpoly_diagonal, Fin.prod_univ_one, Polynomial.roots_X_sub_C]
  simp [p, d, c]; ring_nf

/-- Erratum disproof for `arXiv:2312.04797v1` line 708: in `σ_Q(K_n)` (`2 ≤ n`), the eigenvalue
`n - 2` has multiplicity `n - 1` rather than the printed `n - 2`. -/
theorem erratum_completeGraph_eig_multiplicity {n : ℕ} (hn : 2 ≤ n) :
    Multiset.count ((n : ℝ) - 2)
        ((SimpleGraph.completeGraph (Fin n)).signlessLapMatrix ℝ).charpoly.roots = n - 1 ∧
      Multiset.count ((n : ℝ) - 2)
        ((SimpleGraph.completeGraph (Fin n)).signlessLapMatrix ℝ).charpoly.roots ≠ n - 2 := by
  have hne : (n : ℝ) - 2 ≠ 2 * (n : ℝ) - 2 := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  have hcnt :
      Multiset.count ((n : ℝ) - 2)
          ((SimpleGraph.completeGraph (Fin n)).signlessLapMatrix ℝ).charpoly.roots = n - 1 := by
    rw [roots_charpoly_signlessLapMatrix_completeGraph (by omega), Multiset.count_add,
      Multiset.count_singleton, Multiset.count_replicate]
    simp [hne]
  exact ⟨hcnt, by rw [hcnt]; omega⟩

/-- Tightness of `diam - 1 ≤ m[0, n - 2)` for `d = 1` on `K_n` (`2 ≤ n`). -/
theorem completeGraph_diam_one_sharpness {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.completeGraph (Fin n)).diam = 1 ∧
      (SimpleGraph.completeGraph (Fin n)).signlessLapEigenvalueCount (Set.Ico 0 ((n : ℝ) - 2)) =
        0 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  refine ⟨by rw [SimpleGraph.completeGraph_eq_top]; exact SimpleGraph.diam_top, ?_⟩
  rw [SimpleGraph.signlessLapEigenvalueCount_eq_countP,
    roots_charpoly_signlessLapMatrix_completeGraph (by omega), Multiset.countP_eq_zero]
  intro μ hμ
  simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate] at hμ
  rcases hμ with rfl | ⟨_, rfl⟩ <;> [simp only [Set.mem_Ico, not_and, not_lt];
    simp only [Set.mem_Ico, not_and, not_lt]] <;> intro _ <;> linarith

/-- Tightness of `diam - 1 ≤ m[0, n - 2)` for `d = 2` on `K_n - e` (`3 ≤ n`). -/
theorem completeGraphMinusEdge_diam_two_sharpness {n : ℕ} (hn : 3 ≤ n) :
    (completeGraphMinusEdge n).diam = 2 ∧
      (completeGraphMinusEdge n).signlessLapEigenvalueCount (Set.Ico 0 ((n : ℝ) - 2)) = 1 := by
  let u₀ : Fin n := ⟨0, by omega⟩; let u₁ : Fin n := ⟨1, by omega⟩; let u₂ : Fin n := ⟨2, by omega⟩
  have h01 : u₀ ≠ u₁ := by simp [u₀, u₁, Fin.ext_iff]
  have heq := completeGraphMinusEdge_eq_deleteEdges (m := n) (by omega)
  refine ⟨?_, ?_⟩
  · let G := (⊤ : SimpleGraph (Fin n)).deleteEdges {s(u₀, u₁)}
    have : Nonempty (Fin n) := ⟨u₀⟩
    have hadj02 : G.Adj u₀ u₂ := by simp [G, u₀, u₁, u₂, Fin.ext_iff]
    have hadj12 : G.Adj u₁ u₂ := by simp [G, u₀, u₁, u₂, Fin.ext_iff]
    have hreach2 : ∀ x : Fin n, G.Reachable u₂ x := fun x ↦ by
      by_cases hx2 : x = u₂
      · subst hx2; exact SimpleGraph.Reachable.refl _
      · exact (show G.Adj u₂ x by
          simp only [G, deleteEdges_adj, top_adj, Set.mem_singleton_iff, Sym2.eq_iff]
          exact ⟨fun h ↦ hx2 h.symm, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;>
            simp [u₀, u₁, u₂, Fin.ext_iff] at h⟩).reachable
    have hconn : G.Connected := ⟨fun x y ↦ (hreach2 x).symm.trans (hreach2 y)⟩
    have hdist01 : G.dist u₀ u₁ = 2 := by
      have hle : G.dist u₀ u₁ ≤ 2 := by
        simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj02
          (SimpleGraph.Walk.cons hadj12.symm .nil))
      have hne0 : G.dist u₀ u₁ ≠ 0 := mt hconn.dist_eq_zero_iff.mp h01
      have hne1 : G.dist u₀ u₁ ≠ 1 := fun h ↦ by
        have hadj := G.dist_eq_one_iff_adj.mp h; simp [G, u₀, u₁] at hadj
      omega
    have hdist_le : ∀ x y : Fin n, G.dist x y ≤ 2 := fun x y ↦ by
      by_cases hxy : x = y
      · simp [hxy]
      · by_cases hadj : G.Adj x y
        · rw [G.dist_eq_one_iff_adj.mpr hadj]; omega
        · have hpair : (x = u₀ ∧ y = u₁) ∨ (x = u₁ ∧ y = u₀) := by
            simp only [G, deleteEdges_adj, top_adj, Set.mem_singleton_iff, Sym2.eq_iff, not_and,
              not_not] at hadj
            exact hadj hxy
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [skip; rw [SimpleGraph.dist_comm]] <;> omega
    obtain ⟨x, y, hxy⟩ := SimpleGraph.exists_dist_eq_diam (G := G)
    have hlow : 2 ≤ G.diam := hdist01 ▸ SimpleGraph.dist_le_diam
      (SimpleGraph.connected_iff_ediam_ne_top.mp hconn)
    rw [heq]; exact le_antisymm (hxy ▸ hdist_le x y) hlow
  · rw [heq]
    simpa using
      SimpleGraph.signlessLapEigenvalueCount_top_deleteEdges_singleton_Ico_zero_card_sub_two
        h01 (by simpa using hn)

/-! ### 3. Threshold Counterexamples for `d ∈ {n - 2, n - 1}` and Non-Vacuity -/

/-- Counterexample for `d = n - 1` (`6 ≤ n`): `P_n` has `m[0, 2) < diam - 1`. -/
theorem pathGraph_diam_sub_one_counterexample {n : ℕ} (hn : 6 ≤ n) :
    (SimpleGraph.pathGraph n).diam = n - 1 ∧
      (SimpleGraph.pathGraph n).signlessLapEigenvalueCount (Set.Ico 0 2) <
        (SimpleGraph.pathGraph n).diam - 1 := by
  have hdiam := pathGraph_diam_eq (by omega : 1 ≤ n)
  rw [hdiam, SimpleGraph.signlessLapEigenvalueCount_pathGraph_Ico_zero_two]
  exact ⟨rfl, by omega⟩

/-- Counterexample criterion for `d = n - 2` (`9 ≤ n`): any `n`-vertex graph with `G.diam = n - 2`
containing an induced `P_{n - 1}` satisfies `m_G[0, 2) < G.diam - 1`. (Note that `G.diam = n - 2`
with `9 ≤ n` already entails connectedness.) -/
theorem induced_path_pred_counterexample {n : ℕ} (hn : 9 ≤ n) {G : SimpleGraph (Fin n)}
    {S : Set (Fin n)} (hd : G.diam = n - 2)
    (hP : Nonempty (SimpleGraph.pathGraph (n - 1) ≃g G.induce S)) :
    G.signlessLapEigenvalueCount (Set.Ico 0 2) < G.diam - 1 := by
  classical
  obtain ⟨e⟩ := hP
  have hcardS : Fintype.card S = n - 1 := by
    rw [← Fintype.card_fin (n - 1)]; exact Fintype.card_congr e.toEquiv.symm
  by_contra! hge
  have hge' : n - 3 ≤ G.signlessLapEigenvalueCount (Set.Ico 0 2) := by omega
  have hlt3 := eig_lt_of_le_count_Ico_zero G (m := 3) (by simp; omega)
    (by rw [Fintype.card_fin]; omega)
  have hind := (G.signlessLapEigenvalues_induce_le S ⟨3, by rw [hcardS]; omega⟩).trans_lt
    (by simpa [Fin.castLE] using hlt3)
  have hcntS := le_count_Ico_zero_of_eig_lt (G.induce S) (m := 3) (k := n - 4)
    (by rw [hcardS]; omega) (by rw [hcardS]; omega) hind
  rw [← e.signlessLapEigenvalueCount_eq,
    SimpleGraph.signlessLapEigenvalueCount_pathGraph_Ico_zero_two] at hcntS
  omega

/-- Concrete witness for `induced_path_pred_counterexample`: `G_{n, n - 2, 2}` (`9 ≤ n`) is
connected, has diameter `n - 2`, contains an induced `P_{n - 1}`, and fails `m[0, 2) ≥ d - 1`. -/
theorem graphGndt_sub_two_two_induced_path_witness {n : ℕ} (hn : 9 ≤ n) :
    (graphGndt n (n - 2) 2).Connected ∧ (graphGndt n (n - 2) 2).diam = n - 2 ∧
      ∃ S : Set (Fin n),
        Nonempty (SimpleGraph.pathGraph (n - 1) ≃g (graphGndt n (n - 2) 2).induce S) ∧
        (graphGndt n (n - 2) 2).signlessLapEigenvalueCount (Set.Ico 0 2) <
          (graphGndt n (n - 2) 2).diam - 1 := by
  have hconn := graphGndt_connected (n := n) (d := n - 2) (t := 2) (by omega) le_rfl (by omega)
  have hdiam := graphGndt_diam (n := n) (d := n - 2) (t := 2) (by omega) le_rfl (by omega)
  let S : Set (Fin n) := {x : Fin n | x.val ≤ n - 2}
  let f : Fin (n - 1) → S := fun i ↦ ⟨⟨i.val, by omega⟩, by simp [S]; omega⟩
  have hf_bij : Function.Bijective f := ⟨fun _ _ h ↦ Fin.ext (by
      have := congrArg (Fin.val ∘ Subtype.val) h; simpa [f] using this),
    fun ⟨x, hx⟩ ↦ ⟨⟨x.val, by simp [S] at hx; omega⟩, rfl⟩⟩
  let iso : SimpleGraph.pathGraph (n - 1) ≃g (graphGndt n (n - 2) 2).induce S :=
    { toEquiv := Equiv.ofBijective f hf_bij
      map_rel_iff' := fun {a b} ↦ by
        change (graphGndt n (n - 2) 2).Adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ↔ _
        rw [graphGndt_adj_of_le_le (by dsimp; omega) (by dsimp; omega), SimpleGraph.pathGraph_adj] }
  exact ⟨hconn, hdiam, S, ⟨iso⟩, induced_path_pred_counterexample hn hdiam ⟨iso⟩⟩

/-- Erratum counterexample for `arXiv:2312.04797v1` line 711: `pathGraphPlusPendant9` is a
connected `9`-vertex graph of diameter `7 = 9 - 2` containing an induced `P_8`, yet
`4 = m_{P_8}[0, 2) < 5 ≤ m_G[0, 2)`, refuting the literal intermediate inequality
`m_G[0, 2) ≤ m_{P_{n - 1}}[0, 2)` while `m_G[0, 2) < G.diam - 1` still holds via Cauchy
interlacing (`induced_path_pred_counterexample`). -/
theorem erratum_induced_path_pred_ineq_counterexample :
    pathGraphPlusPendant9.Connected ∧ pathGraphPlusPendant9.diam = 9 - 2 ∧
      Nonempty (SimpleGraph.pathGraph 8 ≃g
        pathGraphPlusPendant9.induce {x : Fin 9 | x.val < 8}) ∧
      (SimpleGraph.pathGraph 8).signlessLapEigenvalueCount (Set.Ico 0 2) <
        pathGraphPlusPendant9.signlessLapEigenvalueCount (Set.Ico 0 2) ∧
      pathGraphPlusPendant9.signlessLapEigenvalueCount (Set.Ico 0 2) <
        pathGraphPlusPendant9.diam - 1 := by
  classical
  have hwalk0 : ∀ k : Fin 8, ∃ w : pathGraphPlusPendant9.Walk 0 ⟨k.val, by omega⟩,
      w.length = k.val := by
    intro ⟨k, hk⟩; induction k with
    | zero => exact ⟨.nil, rfl⟩
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih (by omega)
      exact ⟨w.concat (show pathGraphPlusPendant9.Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩ by
        simp [pathGraphPlusPendant9_adj]; omega), by simp [hw]⟩
  have hreach0 : ∀ u : Fin 9, pathGraphPlusPendant9.Reachable 0 u := fun u ↦ by
    by_cases hu8 : u.val < 8
    · exact (hwalk0 ⟨u.val, hu8⟩).choose.reachable
    · obtain rfl : u = 8 := Fin.ext (by omega)
      exact (show pathGraphPlusPendant9.Adj 0 1 by decide).reachable.trans
        (show pathGraphPlusPendant9.Adj 1 8 by decide).reachable
  have hconn : pathGraphPlusPendant9.Connected := ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩
  let φ : Fin 9 → ℕ := fun u ↦ if u.val = 8 then 1 else u.val
  have hφ_lip : ∀ {u v : Fin 9} (w : pathGraphPlusPendant9.Walk u v),
      φ v ≤ φ u + w.length := by
    intro u v w; induction w with
    | nil => simp
    | @cons x y z hxy w ih =>
      simp only [pathGraphPlusPendant9_adj] at hxy
      have hstep : φ y ≤ φ x + 1 := by
        dsimp only [φ]; rcases hxy with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> omega
      simp only [Walk.length_cons]; omega
  have hlow : 7 ≤ pathGraphPlusPendant9.diam := by
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist 0 7
    have h0 := hφ_lip w
    have h7 : 7 ≤ pathGraphPlusPendant9.dist 0 7 := by dsimp [φ] at h0; omega
    exact h7.trans (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hconn))
  have hwalk_path : ∀ (a k : ℕ) (_ : a + k < 8),
      ∃ w : pathGraphPlusPendant9.Walk ⟨a, by omega⟩ ⟨a + k, by omega⟩, w.length = k := by
    intro a k hak; induction k with
    | zero => exact ⟨.nil, rfl⟩
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih (by omega)
      exact ⟨w.concat (show pathGraphPlusPendant9.Adj ⟨a + k, by omega⟩ ⟨a + k + 1, by omega⟩ by
        simp [pathGraphPlusPendant9_adj]; omega), by simp [hw]⟩
  have hwalk_symm : ∀ a b : Fin 8,
      ∃ w : pathGraphPlusPendant9.Walk ⟨a.val, by omega⟩ ⟨b.val, by omega⟩,
        w.length ≤ if a.val ≤ b.val then b.val - a.val else a.val - b.val := by
    intro a b
    by_cases hab : a.val ≤ b.val
    · obtain ⟨w, hw⟩ := hwalk_path a.val (b.val - a.val) (by omega)
      refine ⟨w.copy rfl (Fin.ext (by dsimp; omega)), ?_⟩
      simp [hab, hw]
    · obtain ⟨w, hw⟩ := hwalk_path b.val (a.val - b.val) (by omega)
      refine ⟨(w.copy rfl (Fin.ext (by dsimp; omega))).reverse, ?_⟩
      simp [hab, hw]
  have hdist_le : ∀ u v : Fin 9, pathGraphPlusPendant9.dist u v ≤ 7 := by
    intro u v
    by_cases hu8 : u.val = 8 <;> by_cases hv8 : v.val = 8
    · rw [Fin.ext (by omega : u.val = v.val), SimpleGraph.dist_self]; omega
    · rw [show u = 8 from Fin.ext hu8]
      obtain ⟨w, hw⟩ := hwalk_symm ⟨1, by omega⟩ ⟨v.val, by omega⟩
      have hle := SimpleGraph.dist_le
        ((Walk.cons (show pathGraphPlusPendant9.Adj 8 1 by decide) w).copy rfl
          (show (⟨v.val, by omega⟩ : Fin 9) = v from Fin.ext rfl))
      simp only [Walk.length_copy, Walk.length_cons] at hle
      simp only [Fin.val_mk] at hw; split_ifs at hw <;> omega
    · rw [show v = 8 from Fin.ext hv8, SimpleGraph.dist_comm]
      obtain ⟨w, hw⟩ := hwalk_symm ⟨1, by omega⟩ ⟨u.val, by omega⟩
      have hle := SimpleGraph.dist_le
        ((Walk.cons (show pathGraphPlusPendant9.Adj 8 1 by decide) w).copy rfl
          (show (⟨u.val, by omega⟩ : Fin 9) = u from Fin.ext rfl))
      simp only [Walk.length_copy, Walk.length_cons] at hle
      simp only [Fin.val_mk] at hw; split_ifs at hw <;> omega
    · obtain ⟨w, hw⟩ := hwalk_symm ⟨u.val, by omega⟩ ⟨v.val, by omega⟩
      have hle := SimpleGraph.dist_le (w.copy
        (show (⟨u.val, by omega⟩ : Fin 9) = u from Fin.ext rfl)
        (show (⟨v.val, by omega⟩ : Fin 9) = v from Fin.ext rfl))
      simp only [Walk.length_copy] at hle; split_ifs at hw <;> omega
  have hdiam : pathGraphPlusPendant9.diam = 7 := by
    obtain ⟨x, y, hxy⟩ := SimpleGraph.exists_dist_eq_diam (G := pathGraphPlusPendant9)
    exact le_antisymm (hxy ▸ hdist_le x y) hlow
  let S : Set (Fin 9) := {x : Fin 9 | x.val < 8}
  let fS : Fin 8 → S := fun i ↦ ⟨⟨i.val, by omega⟩, by simp [S]⟩
  have hfS_bij : Function.Bijective fS := ⟨fun _ _ h ↦ Fin.ext (by
      have := congrArg (Fin.val ∘ Subtype.val) h; simpa [fS] using this),
    fun ⟨x, hx⟩ ↦ ⟨⟨x.val, show x.val < 8 from hx⟩, rfl⟩⟩
  let isoP8 : SimpleGraph.pathGraph 8 ≃g pathGraphPlusPendant9.induce S :=
    { toEquiv := Equiv.ofBijective fS hfS_bij
      map_rel_iff' := fun {a b} ↦ by
        change pathGraphPlusPendant9.Adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ↔ _
        rw [pathGraphPlusPendant9_adj, SimpleGraph.pathGraph_adj]; simp; omega }
  let gSum : Fin 4 ⊕ Fin 5 → Fin 9
    | .inl 0 => 1
    | .inl 1 => 0
    | .inl 2 => 8
    | .inl 3 => 2
    | .inr y => ⟨3 + y.val, by omega⟩
  let eSum : Fin 4 ⊕ Fin 5 ≃ Fin 9 := Equiv.ofBijective gSum (by decide)
  let H := pathGraphPlusPendant9.deleteEdges {s((2 : Fin 9), (3 : Fin 9))}
  have heSum_iso : SimpleGraph.starGraph (0 : Fin 4) ⊕g SimpleGraph.pathGraph 5 ≃g H :=
    { toEquiv := eSum
      map_rel_iff' := by
        intro p q
        rcases p with a | a <;> rcases q with b | b <;>
          fin_cases a <;> fin_cases b <;> decide }
  have hstar_cnt :
      (SimpleGraph.starGraph (0 : Fin 4)).signlessLapEigenvalueCount (Set.Ico 0 2) = 3 := by
    rw [SimpleGraph.signlessLapEigenvalueCount_eq_countP,
      SimpleGraph.roots_charpoly_signlessLapMatrix_starGraph (s := 3) (by decide),
      Multiset.countP_add]
    simp only [Nat.cast_ofNat]
    rw [show Multiset.replicate (3 - 1) (1 : ℝ) = (1 : ℝ) ::ₘ (1 : ℝ) ::ₘ 0 from rfl,
      show ({(3 : ℝ) + 1, 0} : Multiset ℝ) = ((3 : ℝ) + 1) ::ₘ 0 ::ₘ 0 from rfl,
      Multiset.countP_cons_of_neg _ (by simp; norm_num),
      Multiset.countP_cons_of_pos _ (by simp),
      Multiset.countP_cons_of_pos _ (by simp),
      Multiset.countP_cons_of_pos _ (by simp), Multiset.countP_zero]
  have hH_cnt : H.signlessLapEigenvalueCount (Set.Ico 0 2) = 6 := by
    rw [← heSum_iso.signlessLapEigenvalueCount_eq, SimpleGraph.signlessLapEigenvalueCount_sum,
      hstar_cnt, SimpleGraph.signlessLapEigenvalueCount_pathGraph_Ico_zero_two]
  have hH_eig3 : H.signlessLapEigenvalues ⟨3, by decide⟩ < 2 :=
    eig_lt_of_le_count_Ico_zero H (m := 3) (by decide) (by rw [Fintype.card_fin, hH_cnt])
  have hG_eig4 : pathGraphPlusPendant9.signlessLapEigenvalues ⟨4, by decide⟩ < 2 :=
    (pathGraphPlusPendant9.signlessLapEigenvalues_succ_le_deleteEdges_singleton
      s((2 : Fin 9), (3 : Fin 9)) (i := 3) (by decide)).trans_lt hH_eig3
  have hG_cnt5 : 5 ≤ pathGraphPlusPendant9.signlessLapEigenvalueCount (Set.Ico 0 2) :=
    le_count_Ico_zero_of_eig_lt pathGraphPlusPendant9 (m := 4) (k := 5)
      (by decide) (by decide) hG_eig4
  have hP8_cnt : (SimpleGraph.pathGraph 8).signlessLapEigenvalueCount (Set.Ico 0 2) = 4 := by
    rw [SimpleGraph.signlessLapEigenvalueCount_pathGraph_Ico_zero_two]
  exact ⟨hconn, hdiam, ⟨isoP8⟩, by omega,
    induced_path_pred_counterexample (n := 9) le_rfl hdiam ⟨isoP8⟩⟩

/-- Non-vacuity witness for `signlessLapEigenvalueCount_diam_piecewise_ge` (`graphGndt 8 3 2`). -/
theorem diameter_bounds_nonvacuity_witness :
    (graphGndt 8 3 2).Connected ∧ (graphGndt 8 3 2).diam = 3 ∧
      3 ≤ (graphGndt 8 3 2).diam ∧ (graphGndt 8 3 2).diam ≤ Fintype.card (Fin 8) - 5 ∧
      3 ≤ (graphGndt 8 3 2).signlessLapEigenvalueCount
        (Set.Ico 0 ((Fintype.card (Fin 8) : ℝ) - ((graphGndt 8 3 2).diam : ℝ) + 1)) := by
  have hconn := graphGndt_connected (n := 8) (d := 3) (t := 2) (by omega) le_rfl (by omega)
  have hdiam := graphGndt_diam (n := 8) (d := 3) (t := 2) (by omega) le_rfl (by omega)
  refine ⟨hconn, hdiam, by omega, by simp [hdiam], ?_⟩
  simpa [hdiam] using signlessLapEigenvalueCount_graphGndt_ge (n := 8) (d := 3) (t := 2)
    le_rfl (by omega) (by omega)

end Papers.arxiv_2312_04797
