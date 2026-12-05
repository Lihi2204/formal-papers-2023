module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -G. Caputo, A. Knippel, "Eigenvectors of
   graph Laplacians: a landscape", arXiv:2301.08369 (v1), https://arxiv.org/abs/2301.08369.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08369.IntegralityAndSoftness
public import PaperLib.Combinatorics.EdgeConnectivity.RainbowExtremal
public import PaperLib.Combinatorics.SpectralGraph.ConnectivityBounds
public import PaperLib.Combinatorics.SpectralGraph.HypercubeLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Eigenvalue-Shifting Graph Operators (Section 5)

Formalizes all five eigenvalue-shifting operations of Section 5 (`ck.tex:783-1016`) of Caputo
and Knippel, *Eigenvectors of graph Laplacians: a landscape* (`arXiv:2301.08369v1`):

1. **Inserting soft nodes (`ck.tex:792-828`)**: `insertSoftNodesGraph`, `insertSoftNodesWeight`,
   unweighted shift `λ ↦ λ + k` (`isLapEigenvector_insertSoftNodesGraph`), softness
   (`isLambdaSoftGraph_insertSoftNodesGraph`), and uniform-weight shift `λ ↦ λ + k * w_ins`
   (`isWeightedLapEigenvector_insertSoftNodesGraph`).
2. **Addition of a universal soft node (`ck.tex:829-889`, Das 2004)**: using canonical
   `SimpleGraph.coneGraph G` (`coneSoftVec`), proves that nonzero eigenvalues shift by `+1`
   with `none` as a soft node (`isLapEigenvector_coneGraph`, `isSoftNode_coneGraph_none`,
   `isLambdaSoftGraph_coneGraph`).
3. **Adding and deleting an alternate perfect matching (`ck.tex:891-925`, `\label{alt}`)**:
   links `SimpleGraph.Subgraph.IsPerfectMatching` (`isPerfectMatching_iff_existsUnique`) and
   `IsAlternatePerfectMatching`, proves `IsAlternatePerfectMatching.lapMatrix_mulVec`, and derives
   the `±2` shifts on `G ⊔ M` and `G \ M` (`isLapEigenvector_sup_of_isAlternatePerfectMatching`,
   `isLapEigenvector_sdiff_of_isAlternatePerfectMatching`).
4. **Cartesian product (`ck.tex:927-965`, Merris)**: on `G □ H` (`SimpleGraph.boxProd`) and
   `kroneckerVec`, proves the Kronecker-sum Laplacian identity
   `lapMatrix_boxProd_eq_kronecker`, the sum-of-eigenvalues theorem
   `isLapEigenvector_boxProd`, and the exact rectangular grid `P_n □ P_m` cosine eigenpairs.
5. **Graph complement (`ck.tex:966-1016`, `\label{complement}`)**: proves the complement shift
   `λ ↦ |V| - λ` for `λ ≠ 0` (`isLapEigenvector_compl`, `compl_adj_iff`) via
   `SimpleGraph.lapMatrix_add_compl`, verified concretely on the complementary 6-node graphs
   `6.35` and `6.101`.
-/

public section

open scoped Matrix BigOperators Kronecker SimpleGraph

namespace Papers.arxiv_2301_08369

/-! ### Section 5.3 Prerequisites & Alternate Perfect Matchings -/

section Matchings

variable {V : Type*}

/-- Definition 5.3 (`ck.tex:894-898`): a spanning subgraph `M` of `G` is a perfect matching if
and only if `M.IsPerfectMatching` (every vertex has a unique neighbor in `M`). -/
theorem isPerfectMatching_iff_existsUnique {G : SimpleGraph V} (M : G.Subgraph) :
    M.IsPerfectMatching ↔ ∀ v : V, ∃! w : V, M.Adj v w :=
  SimpleGraph.Subgraph.isPerfectMatching_iff

/-- Definition 5.4 (`ck.tex:899-903`): a simple graph `M : SimpleGraph V` is an alternate perfect
matching for `x : V → ℝ` if every nonzero vertex `x v ≠ 0` has a unique `M`-neighbor, zero
vertices have no `M`-neighbors, and every `M`-edge `{i, j}` satisfies `x i = -x j`. -/
def IsAlternatePerfectMatching (M : SimpleGraph V) (x : V → ℝ) : Prop :=
  (∀ v : V, x v ≠ 0 → ∃! w : V, M.Adj v w) ∧
    (∀ v : V, x v = 0 → ∀ w : V, ¬ M.Adj v w) ∧
    (∀ i j : V, M.Adj i j → x i = -x j)

theorem isAlternatePerfectMatching_def (M : SimpleGraph V) (x : V → ℝ) :
    IsAlternatePerfectMatching M x =
      ((∀ v : V, x v ≠ 0 → ∃! w : V, M.Adj v w) ∧
        (∀ v : V, x v = 0 → ∀ w : V, ¬ M.Adj v w) ∧
        (∀ i j : V, M.Adj i j → x i = -x j)) := by
  unfold IsAlternatePerfectMatching; rfl

@[simp]
theorem isAlternatePerfectMatching_iff (M : SimpleGraph V) (x : V → ℝ) :
    IsAlternatePerfectMatching M x ↔
      (∀ v : V, x v ≠ 0 → ∃! w : V, M.Adj v w) ∧
        (∀ v : V, x v = 0 → ∀ w : V, ¬ M.Adj v w) ∧
        (∀ i j : V, M.Adj i j → x i = -x j) := by
  rw [isAlternatePerfectMatching_def]

/-- Characterization of `IsAlternatePerfectMatching M x` as a subgraph matching of `⊤` on the
nonzero support `{v : V | x v ≠ 0}` whose spanning coercion is `M` and whose edges reverse signs. -/
theorem isAlternatePerfectMatching_iff_subgraph (M : SimpleGraph V) (x : V → ℝ) :
    IsAlternatePerfectMatching M x ↔
      ∃ S : (⊤ : SimpleGraph V).Subgraph,
        S.verts = {v : V | x v ≠ 0} ∧ S.IsMatching ∧ S.spanningCoe = M ∧
          ∀ i j : V, M.Adj i j → x i = -x j := by
  rw [isAlternatePerfectMatching_iff]
  constructor
  · rintro ⟨hmatch, hzero, hsign⟩
    let S : (⊤ : SimpleGraph V).Subgraph :=
      { verts := {v : V | x v ≠ 0}
        Adj := M.Adj
        adj_sub := fun hadj ↦ M.ne_of_adj hadj
        edge_vert := fun {u _} hadj ↦ by
          by_contra hu
          exact hzero u (by simpa using hu) _ hadj
        symm := ⟨fun _ _ h ↦ h.symm⟩ }
    refine ⟨S, rfl, ?_, ?_, hsign⟩
    · intro v hv
      exact hmatch v hv
    · ext u v
      rfl
  · rintro ⟨S, hverts, hmatch, rfl, hsign⟩
    refine ⟨fun v hv ↦ ?_, fun v hv w hadj ↦ ?_, hsign⟩
    · have hv' : v ∈ S.verts := by simpa [hverts] using hv
      simpa using hmatch hv'
    · have hv' : v ∈ S.verts := S.edge_vert hadj
      rw [hverts] at hv'
      exact hv' hv

/-- When `x` vanishes nowhere, `IsAlternatePerfectMatching M x` implies `(⊤ : M.Subgraph)` is a
canonical `SimpleGraph.Subgraph.IsPerfectMatching`. -/
theorem IsAlternatePerfectMatching.top_isPerfectMatching {M : SimpleGraph V} {x : V → ℝ}
    (hM : IsAlternatePerfectMatching M x) (hne : ∀ v : V, x v ≠ 0) :
    (⊤ : M.Subgraph).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro v
  simpa using ((isAlternatePerfectMatching_iff M x).mp hM).1 v (hne v)

/-- In an alternate perfect matching `M` for `x`, adjacent vertices carry nonzero opposite signs. -/
theorem IsAlternatePerfectMatching.ne_zero_of_adj {M : SimpleGraph V} {x : V → ℝ}
    (hM : IsAlternatePerfectMatching M x) {i j : V} (hadj : M.Adj i j) :
    x i ≠ 0 ∧ x j ≠ 0 := by
  have h := (isAlternatePerfectMatching_iff M x).mp hM
  exact ⟨fun hi ↦ h.2.1 i hi j hadj, fun hj ↦ h.2.1 j hj i hadj.symm⟩

/-- An alternate perfect matching `M` for `x` acts on `x` via `M.lapMatrix ℝ *ᵥ x = (2 : ℝ) • x`
(`ck.tex:908-915`). -/
theorem IsAlternatePerfectMatching.lapMatrix_mulVec [Fintype V] [DecidableEq V]
    {M : SimpleGraph V} [DecidableRel M.Adj] {x : V → ℝ} (hM : IsAlternatePerfectMatching M x) :
    M.lapMatrix ℝ *ᵥ x = (2 : ℝ) • x := by
  have h := (isAlternatePerfectMatching_iff M x).mp hM
  ext v
  simp only [SimpleGraph.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul]
  by_cases hv : x v = 0
  · have hnb : M.neighborFinset v = ∅ := by
      ext w
      simp [SimpleGraph.mem_neighborFinset, h.2.1 v hv w]
    rw [hnb, Finset.sum_empty, hv, mul_zero]
  · obtain ⟨w, hvw, hwuniq⟩ := h.1 v hv
    have hnb : M.neighborFinset v = {w} := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun hu ↦ hwuniq u hu, fun hu ↦ hu ▸ hvw⟩
    rw [hnb, Finset.sum_singleton, h.2.2 v w hvw]
    ring

/-- **Theorem 5.5, addition (`\label{alt}`, `ck.tex:908-915`)**: adding an edge-disjoint
alternate perfect matching `M` for `x` shifts the eigenvalue `lam` to `lam + 2`. -/
theorem isLapEigenvector_sup_of_isAlternatePerfectMatching [Fintype V] {G M : SimpleGraph V}
    {lam : ℝ} {x : V → ℝ} (hx : IsLapEigenvector G lam x) (hM : IsAlternatePerfectMatching M x)
    (hdisj : Disjoint G M) :
    IsLapEigenvector (G ⊔ M) (lam + 2) x := by
  classical
  rw [isLapEigenvector_iff]
  refine ⟨hx.ne_zero, ?_⟩
  ext v
  have hG := congr_fun hx.mulVec_eq v
  have hM' := congr_fun hM.lapMatrix_mulVec v
  simp only [SimpleGraph.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul] at hG hM' ⊢
  rw [SimpleGraph.neighborFinset_sup,
    Finset.sum_union (SimpleGraph.disjoint_neighborFinset_of_disjoint G M v hdisj), hG, hM']
  ring

/-- **Theorem 5.5, deletion (`\label{alt}`, `ck.tex:908-915`)**: deleting an alternate perfect
matching `M ≤ G` for `x` shifts the eigenvalue `lam` to `lam - 2`. -/
theorem isLapEigenvector_sdiff_of_isAlternatePerfectMatching [Fintype V] {G M : SimpleGraph V}
    {lam : ℝ} {x : V → ℝ} (hx : IsLapEigenvector G lam x) (hM : IsAlternatePerfectMatching M x)
    (hle : M ≤ G) :
    IsLapEigenvector (G \ M) (lam - 2) x := by
  classical
  rw [isLapEigenvector_iff]
  refine ⟨hx.ne_zero, ?_⟩
  ext v
  have hsub : M.neighborFinset v ⊆ G.neighborFinset v := by
    intro w hw
    exact (G.mem_neighborFinset v w).mpr (hle ((M.mem_neighborFinset v w).mp hw))
  have hG := congr_fun hx.mulVec_eq v
  have hM' := congr_fun hM.lapMatrix_mulVec v
  simp only [SimpleGraph.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul,
    SimpleGraph.neighborFinset_sdiff] at hG hM' ⊢
  have hsplit : ∑ u ∈ (G.neighborFinset v \ M.neighborFinset v), (x v - x u) +
      ∑ u ∈ M.neighborFinset v, (x v - x u) =
      ∑ u ∈ G.neighborFinset v, (x v - x u) :=
    Finset.sum_sdiff hsub
  linarith

end Matchings

/-! ### Section 5.1: Inserting Soft Nodes -/

section InsertSoftNodes

variable {V : Type*}

/-- Graph obtained from `G : SimpleGraph V` by inserting `k` degree-2 soft vertices indexed by
`Fin k` between each paired opposite-sign edge `e : P.edgeSet` (`ck.tex:792-811`). -/
def insertSoftNodesGraph (G P : SimpleGraph V) (k : ℕ) :
    SimpleGraph (V ⊕ (P.edgeSet × Fin k)) where
  Adj a b :=
    match a, b with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr (e, _) => u ∈ (e.1 : Sym2 V)
    | Sum.inr (e, _), Sum.inl v => v ∈ (e.1 : Sym2 V)
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun a b h ↦ by
    cases a with
    | inl u => cases b with
      | inl v => exact h.symm
      | inr er => exact h
    | inr er => cases b with
      | inl v => exact h
      | inr fs => exact h⟩
  loopless := ⟨fun a ↦ by
    cases a with
    | inl u => exact G.loopless.irrefl u
    | inr er => exact id⟩

theorem insertSoftNodesGraph_def (G P : SimpleGraph V) (k : ℕ)
    (a b : V ⊕ (P.edgeSet × Fin k)) :
    (insertSoftNodesGraph G P k).Adj a b =
      match a, b with
      | Sum.inl u, Sum.inl v => G.Adj u v
      | Sum.inl u, Sum.inr (e, _) => u ∈ (e.1 : Sym2 V)
      | Sum.inr (e, _), Sum.inl v => v ∈ (e.1 : Sym2 V)
      | Sum.inr _, Sum.inr _ => False := by
  unfold insertSoftNodesGraph
  cases a with
  | inl u => cases b with
    | inl v => rfl
    | inr er => rfl
  | inr er => cases b with
    | inl v => rfl
    | inr fs => rfl

@[simp]
theorem insertSoftNodesGraph_adj_inl_inl (G P : SimpleGraph V) (k : ℕ) (u v : V) :
    (insertSoftNodesGraph G P k).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := by
  rw [insertSoftNodesGraph_def]

@[simp]
theorem insertSoftNodesGraph_adj_inl_inr (G P : SimpleGraph V) (k : ℕ) (u : V)
    (e : P.edgeSet) (r : Fin k) :
    (insertSoftNodesGraph G P k).Adj (Sum.inl u) (Sum.inr (e, r)) ↔ u ∈ (e.1 : Sym2 V) := by
  rw [insertSoftNodesGraph_def]

@[simp]
theorem insertSoftNodesGraph_adj_inr_inl (G P : SimpleGraph V) (k : ℕ)
    (e : P.edgeSet) (r : Fin k) (v : V) :
    (insertSoftNodesGraph G P k).Adj (Sum.inr (e, r)) (Sum.inl v) ↔ v ∈ (e.1 : Sym2 V) := by
  rw [insertSoftNodesGraph_def]

@[simp]
theorem insertSoftNodesGraph_adj_inr_inr (G P : SimpleGraph V) (k : ℕ)
    (er fs : P.edgeSet × Fin k) :
    ¬ (insertSoftNodesGraph G P k).Adj (Sum.inr er) (Sum.inr fs) := by
  rw [insertSoftNodesGraph_def]
  exact id

/-- Weight function on `V ⊕ (P.edgeSet × Fin k)` equal to `w` on original pairs in `G` and
`w_ins` on every incident edge to an inserted soft node (`ck.tex:823-827`). -/
def insertSoftNodesWeight (P : SimpleGraph V) (k : ℕ)
    (w : V → V → ℝ) (w_ins : ℝ) :
    (V ⊕ (P.edgeSet × Fin k)) → (V ⊕ (P.edgeSet × Fin k)) → ℝ
  | Sum.inl u, Sum.inl v => w u v
  | Sum.inl _, Sum.inr _ => w_ins
  | Sum.inr _, Sum.inl _ => w_ins
  | Sum.inr _, Sum.inr _ => 0

theorem insertSoftNodesWeight_def (P : SimpleGraph V) (k : ℕ) (w : V → V → ℝ) (w_ins : ℝ) :
    insertSoftNodesWeight P k w w_ins = fun a b ↦
      match a, b with
      | Sum.inl u, Sum.inl v => w u v
      | Sum.inl _, Sum.inr _ => w_ins
      | Sum.inr _, Sum.inl _ => w_ins
      | Sum.inr _, Sum.inr _ => 0 := by
  funext a b
  unfold insertSoftNodesWeight
  cases a <;> cases b <;> rfl

@[simp]
theorem insertSoftNodesWeight_inl_inl (P : SimpleGraph V) (k : ℕ) (w : V → V → ℝ) (w_ins : ℝ)
    (u v : V) :
    insertSoftNodesWeight P k w w_ins (Sum.inl u) (Sum.inl v) = w u v := by
  rw [insertSoftNodesWeight_def]

@[simp]
theorem insertSoftNodesWeight_inl_inr (P : SimpleGraph V) (k : ℕ) (w : V → V → ℝ) (w_ins : ℝ)
    (u : V) (er : P.edgeSet × Fin k) :
    insertSoftNodesWeight P k w w_ins (Sum.inl u) (Sum.inr er) = w_ins := by
  rw [insertSoftNodesWeight_def]

@[simp]
theorem insertSoftNodesWeight_inr_inl (P : SimpleGraph V) (k : ℕ) (w : V → V → ℝ) (w_ins : ℝ)
    (er : P.edgeSet × Fin k) (v : V) :
    insertSoftNodesWeight P k w w_ins (Sum.inr er) (Sum.inl v) = w_ins := by
  rw [insertSoftNodesWeight_def]

@[simp]
theorem insertSoftNodesWeight_inr_inr (P : SimpleGraph V) (k : ℕ) (w : V → V → ℝ) (w_ins : ℝ)
    (er fs : P.edgeSet × Fin k) :
    insertSoftNodesWeight P k w w_ins (Sum.inr er) (Sum.inr fs) = 0 := by
  rw [insertSoftNodesWeight_def]

private lemma weightedLapMatrix_mulVec_apply [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i)
    (x : V → ℝ) (v : V) :
    (G.weightedLapMatrix w *ᵥ x) v =
      ∑ u : V, if G.Adj u v then w u v * (x v - x u) else 0 := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    SimpleGraph.weightedLapMatrix_apply_same]
  have hoff : ∑ u ∈ Finset.univ.erase v, G.weightedLapMatrix w v u * x u =
      ∑ u ∈ Finset.univ.erase v, if G.Adj u v then -(w u v * x u) else 0 := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [SimpleGraph.weightedLapMatrix_apply_of_ne G w (Finset.ne_of_mem_erase hu).symm]
    by_cases hadj : G.Adj u v
    · have hadj' : G.Adj v u := hadj.symm
      simp [hadj, hadj', hw u v]
    · have hadj' : ¬ G.Adj v u := fun h ↦ hadj h.symm
      simp [hadj, hadj']
  have hdiag : (∑ u : V, if G.Adj u v then w u v else 0) * x v =
      ∑ u ∈ Finset.univ.erase v, if G.Adj u v then w u v * x v else 0 := by
    rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      show (if G.Adj v v then w v v else 0) * x v = 0 by simp, zero_add]
    refine Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
  rw [hoff, hdiag, ← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    show (if G.Adj v v then w v v * (x v - x v) else 0) = 0 by simp, zero_add]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs <;> ring

private lemma sum_insert_edges_mem_eq_ite [DecidableEq V]
    {P : SimpleGraph V} [Fintype P.edgeSet] {x : V → ℝ}
    (hP : IsAlternatePerfectMatching P x) (u : V) :
    (∑ e : P.edgeSet, if u ∈ (e.1 : Sym2 V) then (1 : ℝ) else 0) =
      if x u = 0 then 0 else 1 := by
  classical
  have h := (isAlternatePerfectMatching_iff P x).mp hP
  by_cases hu : x u = 0
  · simp only [hu, ↓reduceIte]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    split_ifs with hmem
    · rcases e with ⟨e', he'⟩
      induction e' using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeSet] at he'
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · exact False.elim (h.2.1 _ hu _ he')
        · exact False.elim (h.2.1 _ hu _ he'.symm)
    · rfl
  · simp only [hu, ↓reduceIte]
    obtain ⟨w, huw, hwuniq⟩ := h.1 u hu
    let e₀ : P.edgeSet := ⟨s(u, w), huw⟩
    rw [Finset.sum_eq_single e₀]
    · simp [e₀]
    · intro e _ hene
      split_ifs with hmem
      · exfalso
        apply hene
        rcases e with ⟨e', he'⟩
        induction e' using Sym2.ind with
        | _ a b =>
          simp only [SimpleGraph.mem_edgeSet] at he'
          rcases Sym2.mem_iff.mp hmem with rfl | rfl
          · have hbw : b = w := hwuniq b he'
            subst hbw
            rfl
          · have haw : a = w := hwuniq a he'.symm
            subst haw
            exact Subtype.ext Sym2.eq_swap
      · rfl
    · intro hnot
      exact absurd (Finset.mem_univ e₀) hnot

private lemma sum_edge_endpoints_eq_zero [Fintype V] [DecidableEq V]
    {P : SimpleGraph V} {x : V → ℝ} (hP : IsAlternatePerfectMatching P x) (e : P.edgeSet) :
    (∑ u : V, if u ∈ (e.1 : Sym2 V) then x u else 0) = 0 := by
  have h := (isAlternatePerfectMatching_iff P x).mp hP
  rcases e with ⟨e', he'⟩
  induction e' using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet] at he'
    have hab : a ≠ b := P.ne_of_adj he'
    have hsum : (∑ u : V, if u ∈ (s(a, b) : Sym2 V) then x u else 0) = x a + x b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        show (if a ∈ s(a, b) then x a else 0) = x a by simp]
      have hbmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase _ _ hbmem, show (if b ∈ s(a, b) then x b else 0) = x b by simp]
      have hzero : ∑ u ∈ (Finset.univ.erase a).erase b,
          (if u ∈ s(a, b) then x u else 0) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have hub : u ≠ b := (Finset.mem_erase.mp hu).1
        have hua : u ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        simp [Sym2.mem_iff, hua, hub]
      linarith
    rw [hsum, h.2.2 a b he', neg_add_cancel]

/-- **Theorem 5.1, weighted version (`ck.tex:793-827`)**: inserting `k` soft nodes with uniform
incident edge weight `w_ins` between each opposite-sign pair `e ∈ P.edgeSet` shifts the weighted
Laplacian eigenvalue `lam` to `lam + k * w_ins` for the zero-extended eigenvector `Sum.elim x 0`.
In particular, for `k = 1`, `lam` shifts to `lam + w_ins`. -/
theorem isWeightedLapEigenvector_insertSoftNodesGraph [Fintype V]
    {G P : SimpleGraph V} [Fintype P.edgeSet] {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i)
    {lam w_ins : ℝ} {x : V → ℝ} (hx : IsWeightedLapEigenvector G w lam x)
    (hP : IsAlternatePerfectMatching P x) (k : ℕ) :
    IsWeightedLapEigenvector (insertSoftNodesGraph G P k)
      (insertSoftNodesWeight P k w w_ins) (lam + (k : ℝ) * w_ins) (Sum.elim x 0) := by
  classical
  rw [isWeightedLapEigenvector_iff] at hx ⊢
  refine ⟨fun h0 ↦ hx.1 (funext fun v ↦ congr_fun h0 (Sum.inl v)), ?_⟩
  have hsymm : ∀ a b : V ⊕ (P.edgeSet × Fin k),
      insertSoftNodesWeight P k w w_ins a b = insertSoftNodesWeight P k w w_ins b a := by
    intro a b
    cases a <;> cases b <;> simp [hw]
  ext a
  rw [weightedLapMatrix_mulVec_apply _ _ hsymm, Pi.smul_apply, smul_eq_mul]
  cases a with
  | inl u =>
    have hG := congr_fun hx.2 u
    rw [weightedLapMatrix_mulVec_apply G w hw, Pi.smul_apply, smul_eq_mul] at hG
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h1 : (∑ v : V, if (insertSoftNodesGraph G P k).Adj (Sum.inl v) (Sum.inl u) then
        insertSoftNodesWeight P k w w_ins (Sum.inl v) (Sum.inl u) *
          (Sum.elim x (0 : P.edgeSet × Fin k → ℝ) (Sum.inl u) -
            Sum.elim x (0 : P.edgeSet × Fin k → ℝ) (Sum.inl v)) else 0) = lam * x u := by
      simpa using hG
    have h2 : (∑ e : P.edgeSet, ∑ r : Fin k,
        if (insertSoftNodesGraph G P k).Adj (Sum.inr (e, r)) (Sum.inl u) then
          insertSoftNodesWeight P k w w_ins (Sum.inr (e, r)) (Sum.inl u) *
            (Sum.elim x (0 : P.edgeSet × Fin k → ℝ) (Sum.inl u) -
              Sum.elim x (0 : P.edgeSet × Fin k → ℝ) (Sum.inr (e, r))) else 0) =
        (k : ℝ) * w_ins * x u := by
      simp only [insertSoftNodesGraph_adj_inr_inl, insertSoftNodesWeight_inr_inl,
        Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, sub_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hmul : (∑ e : P.edgeSet, (k : ℝ) * (if u ∈ (e.1 : Sym2 V) then w_ins * x u else 0)) =
          (k : ℝ) * w_ins * x u * ∑ e : P.edgeSet, if u ∈ (e.1 : Sym2 V) then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        split_ifs <;> ring
      rw [hmul, sum_insert_edges_mem_eq_ite hP u]
      by_cases hu : x u = 0
      · simp [hu]
      · simp [hu]
    rw [h1, h2, Sum.elim_inl]
    ring
  | inr er =>
    rcases er with ⟨e, r⟩
    rw [Fintype.sum_sum_type]
    have h2 : (∑ fs : P.edgeSet × Fin k,
        if (insertSoftNodesGraph G P k).Adj (Sum.inr fs) (Sum.inr (e, r)) then
          insertSoftNodesWeight P k w w_ins (Sum.inr fs) (Sum.inr (e, r)) *
            (Sum.elim x (0 : P.edgeSet × Fin k → ℝ) (Sum.inr (e, r)) -
              Sum.elim x (0 : P.edgeSet × Fin k → ℝ) (Sum.inr fs)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun fs _ ↦ by simp
    have h1 : (∑ v : V, if (insertSoftNodesGraph G P k).Adj (Sum.inl v) (Sum.inr (e, r)) then
        insertSoftNodesWeight P k w w_ins (Sum.inl v) (Sum.inr (e, r)) *
          (Sum.elim x (0 : P.edgeSet × Fin k → ℝ) (Sum.inr (e, r)) -
            Sum.elim x (0 : P.edgeSet × Fin k → ℝ) (Sum.inl v)) else 0) = 0 := by
      simp only [insertSoftNodesGraph_adj_inl_inr, insertSoftNodesWeight_inl_inr,
        Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, zero_sub]
      have hmul : (∑ v : V, if v ∈ (e.1 : Sym2 V) then w_ins * -x v else 0) =
          (-w_ins) * ∑ v : V, if v ∈ (e.1 : Sym2 V) then x v else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs <;> ring
      rw [hmul, sum_edge_endpoints_eq_zero hP e, mul_zero]
    rw [h1, h2, add_zero, Sum.elim_inr, Pi.zero_apply, mul_zero]

/-- **Theorem 5.1, unweighted version (`ck.tex:793-811`)**: inserting `k` soft nodes between each
opposite-sign pair `e ∈ P.edgeSet` shifts the Laplacian eigenvalue `lam` to `lam + k` for the
zero-extended eigenvector `Sum.elim x 0`. -/
theorem isLapEigenvector_insertSoftNodesGraph [Fintype V]
    {G P : SimpleGraph V} [Fintype P.edgeSet] {lam : ℝ} {x : V → ℝ}
    (hx : IsLapEigenvector G lam x) (hP : IsAlternatePerfectMatching P x) (k : ℕ) :
    IsLapEigenvector (insertSoftNodesGraph G P k) (lam + (k : ℝ)) (Sum.elim x 0) := by
  classical
  have hwt := isWeightedLapEigenvector_insertSoftNodesGraph (w := fun _ _ ↦ (1 : ℝ))
    (w_ins := (1 : ℝ)) (fun _ _ ↦ rfl) ((isWeightedLapEigenvector_const_one_iff G).mpr hx) hP k
  rw [mul_one, isWeightedLapEigenvector_iff] at hwt
  rw [isLapEigenvector_iff]
  refine ⟨hwt.1, ?_⟩
  rw [← hwt.2]
  ext a
  simp only [SimpleGraph.lapMatrix_mulVec_apply']
  rw [weightedLapMatrix_mulVec_apply]
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun b hb ↦ ?_
    · ext b
      simp [SimpleGraph.adj_comm]
    · cases a <;> cases b <;> simp at hb ⊢
  · intro u v
    cases u <;> cases v <;> rfl

/-- For `k ≥ 1`, inserting `k` soft nodes turns any `lam`-eigenvector paired by `P` into a
`(lam + k)`-soft graph (`ck.tex:793-811`). -/
theorem isLambdaSoftGraph_insertSoftNodesGraph [Fintype V]
    {G P : SimpleGraph V} [Fintype P.edgeSet] {lam : ℝ} {x : V → ℝ}
    (hx : IsLapEigenvector G lam x) (hP : IsAlternatePerfectMatching P x)
    {k : ℕ} (hk : 1 ≤ k) :
    IsLambdaSoftGraph (insertSoftNodesGraph G P k) (lam + (k : ℝ)) := by
  have hne : ∃ v : V, x v ≠ 0 := by
    by_contra h
    push Not at h
    exact hx.ne_zero (funext h)
  obtain ⟨u, hu⟩ := hne
  obtain ⟨w, huw, _⟩ := ((isAlternatePerfectMatching_iff P x).mp hP).1 u hu
  let e₀ : P.edgeSet := ⟨s(u, w), huw⟩
  let r₀ : Fin k := ⟨0, by omega⟩
  rw [isLambdaSoftGraph_iff]
  exact ⟨Sum.elim x 0, isLapEigenvector_insertSoftNodesGraph hx hP k,
    Sum.inr (e₀, r₀), by simp⟩

end InsertSoftNodes

/-! ### Section 5.2: Addition of a Universal Soft Node (Das 2004) -/

section ConeSoftNode

variable {V : Type*}

/-- Zero-extension of `x : V → ℝ` to `Option V`, assigning `0` at the added apex `none`
(`ck.tex:834-839`). -/
def coneSoftVec (x : V → ℝ) : Option V → ℝ
  | some v => x v
  | none => 0

theorem coneSoftVec_def (x : V → ℝ) :
    coneSoftVec x = fun o : Option V ↦ match o with | some v => x v | none => 0 := by
  funext o
  cases o <;> rfl

@[simp]
theorem coneSoftVec_some (x : V → ℝ) (v : V) : coneSoftVec x (some v) = x v := by
  rw [coneSoftVec_def]

@[simp]
theorem coneSoftVec_none (x : V → ℝ) : coneSoftVec x none = 0 := by
  rw [coneSoftVec_def]

/-- **Theorem 5.2 (`ck.tex:834-839`, Das 2004)**: connecting a new apex `none` to all vertices of
`G` (canonical `SimpleGraph.coneGraph G`) shifts every nonzero eigenvalue `lam ≠ 0` to `lam + 1`,
with eigenvector `coneSoftVec x`. -/
theorem isLapEigenvector_coneGraph [Fintype V] {G : SimpleGraph V} {lam : ℝ} {x : V → ℝ}
    (hx : IsLapEigenvector G lam x) (hlam : lam ≠ 0) :
    IsLapEigenvector (SimpleGraph.coneGraph G) (lam + 1) (coneSoftVec x) := by
  classical
  rw [isLapEigenvector_iff]
  refine ⟨fun h0 ↦ hx.ne_zero (funext fun v ↦ ?_), ?_⟩
  · simpa using congr_fun h0 (some v)
  · ext o
    rw [SimpleGraph.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul]
    cases o with
    | none =>
      have hnb : (SimpleGraph.coneGraph G).neighborFinset none =
          Finset.univ.map ⟨some, Option.some_injective V⟩ := by
        ext a
        cases a with
        | none => simp
        | some v => simp
      rw [hnb, Finset.sum_map, coneSoftVec_none, mul_zero]
      simp [hx.sum_eq_zero hlam]
    | some v =>
      have hnb : (SimpleGraph.coneGraph G).neighborFinset (some v) =
          insert none ((G.neighborFinset v).map ⟨some, Option.some_injective V⟩) := by
        ext a
        cases a with
        | none => simp
        | some u => simp
      have hnot : none ∉ (G.neighborFinset v).map ⟨some, Option.some_injective V⟩ := by
        simp
      rw [hnb, Finset.sum_insert hnot, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, coneSoftVec_none, coneSoftVec_some, sub_zero]
      have hG := hx.sum_neighborFinset_sub_eq v
      linarith

/-- In `SimpleGraph.coneGraph G`, the added apex `none` is a `(lam + 1)`-soft node whenever `G`
admits a nonzero Laplacian eigenvalue `lam ≠ 0` (`ck.tex:834-839`). -/
theorem isSoftNode_coneGraph_none [Fintype V] {G : SimpleGraph V} {lam : ℝ}
    (hlam : IsLapEigenvalue G lam) (hlam0 : lam ≠ 0) :
    IsSoftNode (SimpleGraph.coneGraph G) (lam + 1) none := by
  rcases (isLapEigenvalue_iff G).mp hlam with ⟨x, hx⟩
  rw [isSoftNode_iff]
  exact ⟨coneSoftVec x, isLapEigenvector_coneGraph hx hlam0, coneSoftVec_none x⟩

/-- Any graph `G` with a nonzero Laplacian eigenvalue `lam ≠ 0` produces a `(lam + 1)`-soft
graph `SimpleGraph.coneGraph G` (`ck.tex:834-839`). -/
theorem isLambdaSoftGraph_coneGraph [Fintype V] {G : SimpleGraph V} {lam : ℝ}
    (hlam : IsLapEigenvalue G lam) (hlam0 : lam ≠ 0) :
    IsLambdaSoftGraph (SimpleGraph.coneGraph G) (lam + 1) := by
  rw [isLambdaSoftGraph_iff_exists_isSoftNode]
  exact ⟨none, isSoftNode_coneGraph_none hlam hlam0⟩

end ConeSoftNode

/-! ### Section 5.4: Cartesian Product and Rectangular Grid Eigenpairs -/

section BoxProduct

variable {V W : Type*}

/-- Kronecker product vector `(v, w) ↦ x v * y w` on `V × W` (`ck.tex:934-939`). -/
def kroneckerVec (x : V → ℝ) (y : W → ℝ) : V × W → ℝ :=
  fun p ↦ x p.1 * y p.2

theorem kroneckerVec_def (x : V → ℝ) (y : W → ℝ) :
    kroneckerVec x y = fun p ↦ x p.1 * y p.2 := by
  unfold kroneckerVec; rfl

@[simp]
theorem kroneckerVec_apply (x : V → ℝ) (y : W → ℝ) (v : V) (w : W) :
    kroneckerVec x y (v, w) = x v * y w := by
  rw [kroneckerVec_def]

/-- Kronecker-sum matrix identity for the Cartesian product `G □ H`:
`(G □ H).lapMatrix R = G.lapMatrix R ⊗ₖ 1 + 1 ⊗ₖ H.lapMatrix R` (`ck.tex:929-939`). -/
theorem lapMatrix_boxProd_eq_kronecker {R : Type*} [CommRing R] [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    (G □ H).lapMatrix R =
      G.lapMatrix R ⊗ₖ (1 : Matrix W W R) + (1 : Matrix V V R) ⊗ₖ H.lapMatrix R := by
  classical
  ext ⟨v₁, w₁⟩ ⟨v₂, w₂⟩
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.add_apply,
    Matrix.sub_apply, Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.one_apply,
    Matrix.of_apply, SimpleGraph.boxProd_adj, Prod.ext_iff]
  by_cases hv : v₁ = v₂ <;> by_cases hw : w₁ = w₂
  · subst hv; subst hw
    have hdeg_nat : (G □ H).degree (v₁, w₁) = G.degree v₁ + H.degree w₁ := by
      convert SimpleGraph.degree_boxProd (G := G) (H := H) (v₁, w₁)
    have hdeg : ((G □ H).degree (v₁, w₁) : R) = (G.degree v₁ : R) + (H.degree w₁ : R) := by
      rw [hdeg_nat, Nat.cast_add]
    simp only [↓reduceIte, G.loopless.irrefl v₁, H.loopless.irrefl w₁, false_and, or_self,
      sub_zero, mul_one, one_mul, true_and]
    convert hdeg using 1
    congr 2
    exact Subsingleton.elim _ _
  · subst hv
    simp only [hw, ↓reduceIte, and_false, G.loopless.irrefl v₁, false_or, and_true,
      mul_zero, zero_sub, one_mul, zero_add]
  · subst hw
    simp only [hv, ↓reduceIte, and_false, H.loopless.irrefl w₁, or_false, and_true,
      mul_one, zero_sub, zero_mul, add_zero]
  · simp only [hv, hw, ↓reduceIte, and_false, false_or, sub_zero, mul_zero, zero_sub]
    ring

/-- Pointwise action of `(G □ H).lapMatrix ℝ` on `kroneckerVec x y`:
`((G □ H).lapMatrix ℝ *ᵥ kroneckerVec x y) (u, w) = y w * (G.lapMatrix ℝ *ᵥ x) u +
x u * (H.lapMatrix ℝ *ᵥ y) w`. -/
theorem lapMatrix_boxProd_mulVec_kroneckerVec [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] (x : V → ℝ) (y : W → ℝ) (u : V) (w : W) :
    ((G □ H).lapMatrix ℝ *ᵥ kroneckerVec x y) (u, w) =
      y w * (G.lapMatrix ℝ *ᵥ x) u + x u * (H.lapMatrix ℝ *ᵥ y) w := by
  rw [lapMatrix_boxProd_eq_kronecker, Matrix.add_mulVec]
  have hmul : kroneckerVec x y = fun ij : V × W ↦ x ij.1 * y ij.2 := by
    ext ⟨a, b⟩
    simp
  rw [hmul, Matrix.kronecker_mulVec_mul, Matrix.kronecker_mulVec_mul, Matrix.one_mulVec,
    Matrix.one_mulVec]
  simp [mul_comm]

/-- **Theorem 5.6 (`ck.tex:934-939`, Merris)**: if `x` is a Laplacian eigenvector of `G` for `mu`
and `y` is a Laplacian eigenvector of `H` for `nu`, then `kroneckerVec x y` is a Laplacian
eigenvector of `G □ H` for `mu + nu`. -/
theorem isLapEigenvector_boxProd [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {mu nu : ℝ} {x : V → ℝ} {y : W → ℝ}
    (hx : IsLapEigenvector G mu x) (hy : IsLapEigenvector H nu y) :
    IsLapEigenvector (G □ H) (mu + nu) (kroneckerVec x y) := by
  classical
  have hx0 : ∃ v₀ : V, x v₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hx.ne_zero (funext h)
  have hy0 : ∃ w₀ : W, y w₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hy.ne_zero (funext h)
  obtain ⟨v₀, hv₀⟩ := hx0
  obtain ⟨w₀, hw₀⟩ := hy0
  rw [isLapEigenvector_iff]
  refine ⟨fun h0 ↦ mul_ne_zero hv₀ hw₀ ?_, ?_⟩
  · simpa using congr_fun h0 (v₀, w₀)
  · ext ⟨u, w⟩
    rw [lapMatrix_boxProd_mulVec_kroneckerVec, hx.mulVec_eq, hy.mulVec_eq]
    simp only [Pi.smul_apply, smul_eq_mul, kroneckerVec_apply]
    ring

/-- **Rectangular grid eigenpairs (`ck.tex:956-964`)**: on `P_n □ P_m` (`1 ≤ n`, `1 ≤ m`), for all
`i : Fin n` and `j : Fin m`, the cosine-product vector
`(p, q) ↦ cos(π i (p + 1/2) / n) * cos(π j (q + 1/2) / m)` is a Laplacian eigenvector for
`pathLaplacianEigenvalue n i.val + pathLaplacianEigenvalue m j.val`. -/
theorem isLapEigenvector_boxProd_pathGraph {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (i : Fin n) (j : Fin m) :
    IsLapEigenvector (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph m)
      (SimpleGraph.pathLaplacianEigenvalue n i.val +
        SimpleGraph.pathLaplacianEigenvalue m j.val)
      (fun pq : Fin n × Fin m ↦
        Real.cos (Real.pi * (i.val : ℝ) * ((pq.1.val : ℝ) + 1 / 2) / (n : ℝ)) *
          Real.cos (Real.pi * (j.val : ℝ) * ((pq.2.val : ℝ) + 1 / 2) / (m : ℝ))) := by
  have pathEig : ∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
      IsLapEigenvector (SimpleGraph.pathGraph N) (SimpleGraph.pathLaplacianEigenvalue N k.val)
        (fun p : Fin N ↦
          Real.cos (Real.pi * (k.val : ℝ) * ((p.val : ℝ) + 1 / 2) / (N : ℝ))) := by
    intro N hN k
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let c : ℝ := if k.val = 0 then 1 / Real.sqrt (N : ℝ) else Real.sqrt (2 / (N : ℝ))
    have hc_ne : c ≠ 0 := by
      dsimp [c]
      split_ifs <;> positivity
    have hbasis : (⇑(SimpleGraph.pathLaplacianBasis N k) : Fin N → ℝ) =
        c • fun p : Fin N ↦
          Real.cos (Real.pi * (k.val : ℝ) * ((p.val : ℝ) + 1 / 2) / (N : ℝ)) := by
      ext p
      rw [SimpleGraph.pathLaplacianBasis_apply, Pi.smul_apply, smul_eq_mul]
      dsimp [c]
      split_ifs with hk0
      · simp only [hk0, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one]
      · congr 1
        congr 1
        ring
    have heig : IsLapEigenvector (SimpleGraph.pathGraph N)
        (SimpleGraph.pathLaplacianEigenvalue N k.val)
        (⇑(SimpleGraph.pathLaplacianBasis N k)) := by
      classical
      rw [isLapEigenvector_iff]
      refine ⟨fun h0 ↦ ?_, SimpleGraph.lapMatrix_mulVec_pathLaplacianBasis N k⟩
      have hnorm := (SimpleGraph.pathLaplacianBasis N).orthonormal.ne_zero k
      apply hnorm
      ext p
      exact congr_fun h0 p
    rw [hbasis] at heig
    simpa [smul_smul, inv_mul_cancel₀ hc_ne] using heig.smul (inv_ne_zero hc_ne)
  have hprod := isLapEigenvector_boxProd (pathEig n hn i) (pathEig m hm j)
  simpa [kroneckerVec_def] using hprod

end BoxProduct

/-! ### Section 5.5: Graph Complement and Concrete `6.35` / `6.101` Example -/

section GraphComplement

variable {V : Type*}

/-- Definition 5.7 (`\label{complement}`, `ck.tex:969-975`): canonical bridge to Mathlib's
graph complement `Gᶜ : SimpleGraph V`. -/
theorem compl_adj_iff (G : SimpleGraph V) (u v : V) :
    Gᶜ.Adj u v ↔ u ≠ v ∧ ¬ G.Adj u v :=
  SimpleGraph.compl_adj G u v

/-- **Theorem 5.8 (`ck.tex:977-981`)**: if `x` is a Laplacian eigenvector of `G` affording a
nonzero eigenvalue `lam ≠ 0`, then `x` is a Laplacian eigenvector of the complement `Gᶜ` affording
`Fintype.card V - lam`. -/
theorem isLapEigenvector_compl [Fintype V] {G : SimpleGraph V} {lam : ℝ} {x : V → ℝ}
    (hx : IsLapEigenvector G lam x) (hlam : lam ≠ 0) :
    IsLapEigenvector Gᶜ ((Fintype.card V : ℝ) - lam) x := by
  classical
  rw [isLapEigenvector_iff]
  refine ⟨hx.ne_zero, ?_⟩
  have hadd := congr_arg (· *ᵥ x) (SimpleGraph.lapMatrix_add_compl ℝ G)
  rw [Matrix.add_mulVec, hx.mulVec_eq] at hadd
  have htop : (⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ x = (Fintype.card V : ℝ) • x := by
    ext v
    rw [SimpleGraph.lapMatrix_top_mulVec_apply, hx.sum_eq_zero hlam, sub_zero, Pi.smul_apply,
      smul_eq_mul]
  rw [htop] at hadd
  ext v
  have hv := congr_fun hadd v
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv ⊢
  linarith

/-- Graph `6.35` in the classification (`ck.tex:1787`, `9` edges on `6` nodes):
1-indexed edges `12, 13, 14, 15, 23, 24, 34, 45, 56` encoded on `Fin 6`. -/
def graph6_35 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet
    {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(2, 3), s(3, 4), s(4, 5)}

theorem graph6_35_adj_iff (a b : Fin 6) :
    graph6_35.Adj a b ↔
      s(a, b) ∈
          ({s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(2, 3), s(3, 4), s(4, 5)} :
            Set (Sym2 (Fin 6))) ∧
        a ≠ b := by
  unfold graph6_35
  rw [SimpleGraph.fromEdgeSet_adj]

/-- Graph `6.101` in the classification (`ck.tex:1882`, `6` edges on `6` nodes):
1-indexed edges `12, 14, 23, 34, 35, 36` encoded on `Fin 6`. -/
def graph6_101 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet
    {s(0, 1), s(0, 3), s(1, 2), s(2, 3), s(2, 4), s(2, 5)}

theorem graph6_101_adj_iff (a b : Fin 6) :
    graph6_101.Adj a b ↔
      s(a, b) ∈ ({s(0, 1), s(0, 3), s(1, 2), s(2, 3), s(2, 4), s(2, 5)} : Set (Sym2 (Fin 6))) ∧
        a ≠ b := by
  unfold graph6_101
  rw [SimpleGraph.fromEdgeSet_adj]

private instance : DecidableRel graph6_35.Adj := by
  intro a b
  exact decidable_of_iff' _ (graph6_35_adj_iff a b)

private instance : DecidableRel graph6_101.Adj := by
  intro a b
  exact decidable_of_iff' _ (graph6_101_adj_iff a b)

/-- Concrete graph isomorphism `graph6_35ᶜ ≃g graph6_101` (`Fig. 12`, `ck.tex:990-991`). -/
def complGraph6_35IsoGraph6_101 : graph6_35ᶜ ≃g graph6_101 where
  toFun := ![4, 1, 3, 5, 0, 2]
  invFun := ![4, 1, 5, 2, 0, 3]
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

@[simp]
theorem complGraph6_35IsoGraph6_101_apply (i : Fin 6) :
    complGraph6_35IsoGraph6_101 i = (![4, 1, 3, 5, 0, 2] : Fin 6 → Fin 6) i := by
  rfl

@[simp]
theorem complGraph6_35IsoGraph6_101_symm_apply (i : Fin 6) :
    complGraph6_35IsoGraph6_101.symm i = (![4, 1, 5, 2, 0, 3] : Fin 6 → Fin 6) i := by
  rfl

private lemma lapMatrix_mulVec_fin6_apply (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (x : Fin 6 → ℝ) (i : Fin 6) :
    (G.lapMatrix ℝ *ᵥ x) i = ∑ j : Fin 6, if G.Adj i j then x i - x j else 0 := by
  rw [SimpleGraph.lapMatrix_mulVec_apply', ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp

/-- Integer eigenvectors for `λ ∈ {5, 4, 3}` of `graph6_35` and `λ ∈ {1, 2, 3}` of
`graph6_35ᶜ` (`Table 1`, `ck.tex:995-1012`), together with `graph6_35ᶜ ≃g graph6_101`. -/
theorem graph6_35_compl_eigenvectors_and_iso :
    let v5 : Fin 6 → ℝ := ![1, 0, 0, -1, 0, 0]
    let v4 : Fin 6 → ℝ := ![0, 1, -1, 0, 0, 0]
    let v3 : Fin 6 → ℝ := ![1, -2, -2, 1, 4, -2]
    IsLapEigenvector graph6_35 5 v5 ∧
    IsLapEigenvector graph6_35 4 v4 ∧
    IsLapEigenvector graph6_35 3 v3 ∧
    IsLapEigenvector graph6_35ᶜ 1 v5 ∧
    IsLapEigenvector graph6_35ᶜ 2 v4 ∧
    IsLapEigenvector graph6_35ᶜ 3 v3 ∧
    IsLapEigenvector graph6_101 1 (v5 ∘ complGraph6_35IsoGraph6_101.symm) ∧
    IsLapEigenvector graph6_101 2 (v4 ∘ complGraph6_35IsoGraph6_101.symm) ∧
    IsLapEigenvector graph6_101 3 (v3 ∘ complGraph6_35IsoGraph6_101.symm) := by
  intro v5 v4 v3
  have hv5 : IsLapEigenvector graph6_35 5 v5 := by
    rw [isLapEigenvector_iff]
    refine ⟨fun h ↦ by have h0 := congr_fun h 0; norm_num [v5] at h0, ?_⟩
    ext i
    rw [lapMatrix_mulVec_fin6_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six]
    fin_cases i <;> simp [v5, graph6_35_adj_iff] <;> norm_num
  have hv4 : IsLapEigenvector graph6_35 4 v4 := by
    rw [isLapEigenvector_iff]
    refine ⟨fun h ↦ by have h1 := congr_fun h 1; norm_num [v4] at h1, ?_⟩
    ext i
    rw [lapMatrix_mulVec_fin6_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six]
    fin_cases i <;> simp [v4, graph6_35_adj_iff] <;> norm_num
  have hv3 : IsLapEigenvector graph6_35 3 v3 := by
    rw [isLapEigenvector_iff]
    refine ⟨fun h ↦ by have h0 := congr_fun h 0; norm_num [v3] at h0, ?_⟩
    ext i
    rw [lapMatrix_mulVec_fin6_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six]
    fin_cases i <;> simp [v3, graph6_35_adj_iff] <;> norm_num
  have hc1 : IsLapEigenvector graph6_35ᶜ 1 v5 := by
    have h := isLapEigenvector_compl hv5 (by norm_num)
    have hlam : (Fintype.card (Fin 6) : ℝ) - 5 = 1 := by norm_num
    rwa [hlam] at h
  have hc2 : IsLapEigenvector graph6_35ᶜ 2 v4 := by
    have h := isLapEigenvector_compl hv4 (by norm_num)
    have hlam : (Fintype.card (Fin 6) : ℝ) - 4 = 2 := by norm_num
    rwa [hlam] at h
  have hc3 : IsLapEigenvector graph6_35ᶜ 3 v3 := by
    have h := isLapEigenvector_compl hv3 (by norm_num)
    have hlam : (Fintype.card (Fin 6) : ℝ) - 3 = 3 := by norm_num
    rwa [hlam] at h
  exact ⟨hv5, hv4, hv3, hc1, hc2, hc3,
    hc1.comp_iso complGraph6_35IsoGraph6_101.symm,
    hc2.comp_iso complGraph6_35IsoGraph6_101.symm,
    hc3.comp_iso complGraph6_35IsoGraph6_101.symm⟩

/-- Remaining columns of `Table \ref{tcomp}` (`ck.tex:995-1012`): constant `λ = 0` mode and exact
irrational eigenpairs `3 ± √5` (printed as `5.2361` and `0.7639`) on `graph6_35`, `graph6_35ᶜ`,
and `graph6_101`. -/
theorem graph6_35_compl_zero_and_irrational_eigenvectors :
    let s : ℝ := Real.sqrt 5
    let vP : Fin 6 → ℝ := ![1, (1 - s) / 2, (1 - s) / 2, 1, -1, s - 2]
    let vM : Fin 6 → ℝ := ![1, (1 + s) / 2, (1 + s) / 2, 1, -1, -s - 2]
    IsLapEigenvector graph6_35 0 (1 : Fin 6 → ℝ) ∧
    IsLapEigenvector graph6_35ᶜ 0 (1 : Fin 6 → ℝ) ∧
    IsLapEigenvector graph6_101 0 (1 : Fin 6 → ℝ) ∧
    IsLapEigenvector graph6_35 (3 + s) vP ∧
    IsLapEigenvector graph6_35 (3 - s) vM ∧
    IsLapEigenvector graph6_35ᶜ (3 - s) vP ∧
    IsLapEigenvector graph6_35ᶜ (3 + s) vM ∧
    IsLapEigenvector graph6_101 (3 - s) (vP ∘ complGraph6_35IsoGraph6_101.symm) ∧
    IsLapEigenvector graph6_101 (3 + s) (vM ∘ complGraph6_35IsoGraph6_101.symm) := by
  intro s vP vM
  have hsq : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have h3p_ne : (3 : ℝ) + s ≠ 0 := by linarith
  have h3m_ne : (3 : ℝ) - s ≠ 0 := fun h ↦ by nlinarith [hsq]
  have hvP : IsLapEigenvector graph6_35 (3 + s) vP := by
    rw [isLapEigenvector_iff]
    refine ⟨fun h ↦ by have h0 := congr_fun h 0; norm_num [vP] at h0, ?_⟩
    ext i
    rw [lapMatrix_mulVec_fin6_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six]
    fin_cases i <;> simp [vP, graph6_35_adj_iff] <;> nlinarith [hsq]
  have hvM : IsLapEigenvector graph6_35 (3 - s) vM := by
    rw [isLapEigenvector_iff]
    refine ⟨fun h ↦ by have h0 := congr_fun h 0; norm_num [vM] at h0, ?_⟩
    ext i
    rw [lapMatrix_mulVec_fin6_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six]
    fin_cases i <;> simp [vM, graph6_35_adj_iff] <;> nlinarith [hsq]
  have hcP : IsLapEigenvector graph6_35ᶜ (3 - s) vP := by
    have h := isLapEigenvector_compl hvP h3p_ne
    have hlam : (Fintype.card (Fin 6) : ℝ) - (3 + s) = 3 - s := by norm_num; ring
    rwa [hlam] at h
  have hcM : IsLapEigenvector graph6_35ᶜ (3 + s) vM := by
    have h := isLapEigenvector_compl hvM h3m_ne
    have hlam : (Fintype.card (Fin 6) : ℝ) - (3 - s) = 3 + s := by norm_num; ring
    rwa [hlam] at h
  exact ⟨isLapEigenvector_one_zero graph6_35, isLapEigenvector_one_zero graph6_35ᶜ,
    isLapEigenvector_one_zero graph6_101, hvP, hvM, hcP, hcM,
    hcP.comp_iso complGraph6_35IsoGraph6_101.symm,
    hcM.comp_iso complGraph6_35IsoGraph6_101.symm⟩

/-- Connected-complement example (`ck.tex:1014-1015`): `(SimpleGraph.cycleGraph 6)ᶜ` is
connected. -/
theorem connected_compl_cycleGraph_six : (SimpleGraph.cycleGraph 6)ᶜ.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hadj : ∀ a b : Fin 6, a ≠ b → ¬ (SimpleGraph.cycleGraph 6).Adj a b →
      (SimpleGraph.cycleGraph 6)ᶜ.Adj a b := fun _ _ hne hna ↦ ⟨hne, hna⟩
  have h03 : (SimpleGraph.cycleGraph 6)ᶜ.Adj 0 3 :=
    hadj 0 3 (by decide) (by rw [SimpleGraph.cycleGraph_adj]; decide)
  have hreach0 : ∀ w : Fin 6, (SimpleGraph.cycleGraph 6)ᶜ.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact h03.reachable.trans (SimpleGraph.Adj.reachable
        (hadj 3 1 (by decide) (by rw [SimpleGraph.cycleGraph_adj]; decide)))
    · exact SimpleGraph.Adj.reachable
        (hadj 0 2 (by decide) (by rw [SimpleGraph.cycleGraph_adj]; decide))
    · exact h03.reachable
    · exact SimpleGraph.Adj.reachable
        (hadj 0 4 (by decide) (by rw [SimpleGraph.cycleGraph_adj]; decide))
    · exact h03.reachable.trans (SimpleGraph.Adj.reachable
        (hadj 3 5 (by decide) (by rw [SimpleGraph.cycleGraph_adj]; decide)))
  exact (hreach0 u).symm.trans (hreach0 v)

end GraphComplement

end Papers.arxiv_2301_08369
