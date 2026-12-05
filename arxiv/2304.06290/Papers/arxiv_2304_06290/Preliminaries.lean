module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwon Choi, Jooyeon Park, "The minimal
   spectral radius with given independence number", arXiv:2304.06290,
   https://arxiv.org/abs/2304.06290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06290.Defs
public import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
public import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import PaperLib.Combinatorics.SpectralGraph.Hofmeister
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Spectral Graph Theory Preliminaries

This module formalizes the preliminary spectral-radius lemmas and graph perturbations in Section 2
of Jinwon Choi and Jooyeon Park, *The minimal spectral radius with given independence number*
(`arXiv:2304.06290`), except Hoffman–Smith subdivision, which lives in
`Papers/arxiv_2304_06290/Subdivision.lean`:

1. **Perron–Frobenius theorem** (`perronFrobenius_simple_pos`, `existsUnique_perronVec`,
   `perronVec`, `perronFrobenius_subeig_lt`, corresponding to Lemma 2.1).
2. **Cauchy interlacing and vertex deletion** (`adjEigenvalues_induce_interlace`,
   `adjSpectralRadius_induce_le`, corresponding to Lemma 2.2).
3. **Edge deletion and join upper bound** (`adjSpectralRadius_deleteEdges_lt`,
   `adjSpectralRadius_le_join_complete_indep`, corresponding to Lemma 2.3, and
   Theorem 2.4).
4. **Wu–Xiao–Hong edge rotation** (`adjSpectralRadius_lt_rotateEdges_of_perronVec`, corresponding
   to Lemma 2.6).
5. **Vertex splitting at a cut edge and erratum counterexample** (`splitVertexAtCutEdge`,
   `adjSpectralRadius_splitVertexAtCutEdge_le`, `splitVertexWithoutCutEdge`,
   `lem27_without_cut_edge_counterexample`, corresponding to Lemma 2.7).

## Source correspondence

Corresponds to `arXiv:2304.06290` (`main.tex`, Section 2, lines
86–157).

## Formalization Notes

Lemma 2.7 (`\label{b30}`, `main.tex` line 155) omits the edge $v''w_1$ from the split graph $G'$
(though Figure 3(b) on line 422 includes $v''w_1$). Without $v''w_1$, the equality characterization
fails on $K_{1,3}$; see `lem27_without_cut_edge_counterexample` and
`README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2304_06290

open SimpleGraph

/-! ### 1. Perron–Frobenius Theorem (Lemma 2.1) -/

section PerronFrobenius

variable {V : Type*} [Fintype V]

/-- For any connected simple graph `G` on at least two vertices, `G.adjSpectralRadius` is
strictly positive and a simple root of `(G.adjMatrix ℝ).charpoly`. -/
theorem perronFrobenius_simple_pos [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    0 < G.adjSpectralRadius ∧
      (G.adjMatrix ℝ).charpoly.rootMultiplicity G.adjSpectralRadius = 1 := by
  obtain ⟨v, hv_pos, hv1, heig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
  obtain ⟨u₀⟩ := (inferInstance : Nonempty V)
  obtain ⟨w₀, hne⟩ := exists_ne u₀
  obtain ⟨p⟩ := hG u₀ w₀
  have hlen : 0 < p.length := Nat.pos_iff_ne_zero.mpr fun h ↦ hne.symm (Walk.eq_of_length_eq_zero h)
  cases p with
  | nil => simp at hlen
  | @cons _ z _ hadj _ =>
    have hrow := congrFun heig u₀
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
    have hsum_pos : 0 < ∑ w ∈ G.neighborFinset u₀, v w :=
      lt_of_lt_of_le (hv_pos z)
        (Finset.single_le_sum (fun w _ ↦ (hv_pos w).le) ((mem_neighborFinset G u₀ z).mpr hadj))
    have hρ_pos : 0 < G.adjSpectralRadius := by nlinarith [hv_pos u₀]
    exact ⟨hρ_pos, hG.isIrreducible_adjMatrix.rootMultiplicity_charpoly_eq_one hv_pos heig⟩

/-- Every connected finite simple graph admits a unique strictly positive unit eigenvector for
`G.adjSpectralRadius` (its Perron vector). -/
theorem existsUnique_perronVec {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    ∃! x : V → ℝ, (∀ v : V, 0 < x v) ∧ x ⬝ᵥ x = 1 ∧
      G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x := by
  obtain ⟨x, hx_pos, hx1, heig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
  refine ⟨x, ⟨hx_pos, hx1, heig⟩, fun y ⟨hy_pos, hy1, hy_eig⟩ ↦ ?_⟩
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain ⟨v₀⟩ := hG.nonempty
    have hx_sq : x v₀ ^ 2 = 1 := by
      have hsum : x ⬝ᵥ x = x v₀ * x v₀ := by
        simp only [dotProduct]
        exact Finset.sum_eq_single v₀ (fun v _ hv ↦ absurd (hsub.elim v v₀) hv)
          (fun h ↦ absurd (Finset.mem_univ v₀) h)
      linarith
    have hy_sq : y v₀ ^ 2 = 1 := by
      have hsum : y ⬝ᵥ y = y v₀ * y v₀ := by
        simp only [dotProduct]
        exact Finset.sum_eq_single v₀ (fun v _ hv ↦ absurd (hsub.elim v v₀) hv)
          (fun h ↦ absurd (Finset.mem_univ v₀) h)
      linarith
    have hxy : x v₀ = y v₀ := by nlinarith [hx_pos v₀, hy_pos v₀]
    ext v; rw [hsub.elim v v₀]; exact hxy.symm
  · obtain ⟨c, hc⟩ := hG.isIrreducible_adjMatrix.exists_eq_smul_of_mulVec_eq_smul
      hx_pos heig hy_eig
    obtain ⟨v₀⟩ := hG.nonempty
    have hc_pos : 0 < c := by
      have h1 := congrFun hc v₀
      rw [Pi.smul_apply, smul_eq_mul] at h1
      nlinarith [hx_pos v₀, hy_pos v₀]
    have hc_sq : c ^ 2 = 1 := by
      rw [hc, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hx1, mul_one] at hy1
      linarith
    have hc_one : c = 1 := by nlinarith
    rw [hc, hc_one, one_smul]

/-- The unique strictly positive unit Perron eigenvector of a connected finite simple graph `G`. -/
noncomputable def perronVec {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) : V → ℝ :=
  Classical.choose (existsUnique_perronVec hG)

theorem perronVec_pos {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (v : V) :
    0 < perronVec hG v :=
  (Classical.choose_spec (existsUnique_perronVec hG)).1.1 v

theorem perronVec_dotProduct_self {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    perronVec hG ⬝ᵥ perronVec hG = 1 :=
  (Classical.choose_spec (existsUnique_perronVec hG)).1.2.1

theorem adjMatrix_mulVec_perronVec {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.adjMatrix ℝ *ᵥ perronVec hG = G.adjSpectralRadius • perronVec hG :=
  (Classical.choose_spec (existsUnique_perronVec hG)).1.2.2

theorem adjMatrix_mulVec_perronVec_apply {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (v : V) :
    ∑ u ∈ G.neighborFinset v, perronVec hG u = G.adjSpectralRadius * perronVec hG v := by
  simpa [adjMatrix_mulVec_apply] using congrFun (adjMatrix_mulVec_perronVec hG) v

/-- If `G` is connected and there exists a nonzero nonnegative vector `y` and `σ : ℝ` such that
`A y ≤ σ y` entrywise with `A y ≠ σ y`, then `y > 0` entrywise and `G.adjSpectralRadius < σ`. -/
theorem perronFrobenius_subeig_lt {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {y : V → ℝ} (hy_nn : ∀ v : V, 0 ≤ y v) (hy_ne : y ≠ 0) {σ : ℝ}
    (hle : ∀ v : V, (G.adjMatrix ℝ *ᵥ y) v ≤ σ * y v)
    (hne : ∃ v : V, (G.adjMatrix ℝ *ᵥ y) v < σ * y v) :
    (∀ v : V, 0 < y v) ∧ G.adjSpectralRadius < σ := by
  let x := perronVec hG
  have hx_pos : ∀ v : V, 0 < x v := perronVec_pos hG
  obtain ⟨v₀, hv₀⟩ := hne
  have hxy_pos : 0 < x ⬝ᵥ y := by
    obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp hy_ne
    have hyw₀ : 0 < y w₀ := (hy_nn w₀).lt_of_ne' hw₀
    exact lt_of_lt_of_le (mul_pos (hx_pos w₀) hyw₀)
      (Finset.single_le_sum (fun w _ ↦ mul_nonneg (hx_pos w).le (hy_nn w)) (Finset.mem_univ w₀))
  have hdot_lt : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) < σ * (x ⬝ᵥ y) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun v _ ↦ ?_) ⟨v₀, Finset.mem_univ v₀, ?_⟩
    · rw [← mul_assoc, mul_comm σ (x v), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hle v) (hx_pos v).le
    · rw [← mul_assoc, mul_comm σ (x v₀), mul_assoc]
      exact mul_lt_mul_of_pos_left hv₀ (hx_pos v₀)
  have hsym : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = G.adjSpectralRadius * (x ⬝ᵥ y) := by
    rw [(G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm, adjMatrix_mulVec_perronVec hG,
      dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hρ_lt : G.adjSpectralRadius < σ := by
    rw [hsym] at hdot_lt
    exact lt_of_mul_lt_mul_right hdot_lt hxy_pos.le
  refine ⟨fun v ↦ ?_, hρ_lt⟩
  by_contra hnv
  have hyv0 : y v = 0 := le_antisymm (not_lt.mp hnv) (hy_nn v)
  obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp hy_ne
  obtain ⟨p⟩ := hG v w₀
  have hzero_walk : ∀ {a b : V} (q : G.Walk a b), y a = 0 → y b = 0 := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a c d hadj q' ih =>
      intro hya
      have hle_a := hle a
      rw [hya, mul_zero, adjMatrix_mulVec_apply] at hle_a
      have hyc_le : y c ≤ 0 :=
        (Finset.single_le_sum (fun u _ ↦ hy_nn u) ((mem_neighborFinset G a c).mpr hadj)).trans hle_a
      exact ih (le_antisymm hyc_le (hy_nn c))
  exact hw₀ (hzero_walk p hyv0)

end PerronFrobenius

/-! ### 2. Cauchy Interlacing and Induced-Subgraph Bounds (Lemma 2.2) -/

section Interlacing

variable {V : Type*} [Fintype V]

/-- Cauchy interlacing for adjacency matrices: the sorted real adjacency eigenvalues of any
induced subgraph `G.induce S` interlace those of `G`. -/
theorem adjEigenvalues_induce_interlace [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj]
    (i : Fin (Fintype.card S)) :
    G.adjEigenvalues
        (Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding
            (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ V)))
          (i.addNat (Fintype.card V - Fintype.card S))) ≤
      (G.induce S).adjEigenvalues i ∧
    (G.induce S).adjEigenvalues i ≤
      G.adjEigenvalues
        (Fin.castLE (Fintype.card_le_of_embedding
            (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ V)) i) := by
  let f : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsubmat : (G.induce S).adjMatrix ℝ = (G.adjMatrix ℝ).submatrix f f := by
    ext a b; simp [adjMatrix_apply, f]
  have heig_congr :
      (G.induce S).adjEigenvalues i =
        ((G.isHermitian_adjMatrix (R := ℝ)).submatrix f).eigenvalues₀ i := by
    rw [adjEigenvalues_def]
    simp only [hsubmat]
  rw [heig_congr, adjEigenvalues_def]
  exact ⟨(G.isHermitian_adjMatrix (R := ℝ)).eigenvalues₀_le_eigenvalues₀_submatrix f i,
    (G.isHermitian_adjMatrix (R := ℝ)).eigenvalues₀_submatrix_le f i⟩

/-- Removing vertices from a finite simple graph does not increase `adjSpectralRadius`. -/
theorem adjSpectralRadius_induce_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).adjSpectralRadius ≤ G.adjSpectralRadius := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · rw [adjSpectralRadius_isEmpty]; exact G.adjSpectralRadius_nonneg
  · have : Nonempty V := hS.map Subtype.val
    rw [(G.induce S).adjSpectralRadius_eq_adjEigenvalues_zero,
      G.adjSpectralRadius_eq_adjEigenvalues_zero]
    exact (adjEigenvalues_induce_interlace G S ⟨0, Fintype.card_pos⟩).2

end Interlacing

/-! ### 3. Edge Deletion and Join Upper Bound (Lemma 2.3 `\label{de}` and Theorem 2.4) -/

section EdgeDeletionAndJoin

variable {V : Type*} [Fintype V]

/-- Deleting any edge from a connected finite simple graph strictly decreases its adjacency
spectral radius. -/
theorem adjSpectralRadius_deleteEdges_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {e : Sym2 V} (he : e ∈ G.edgeSet)
    [DecidableRel (G.deleteEdges {e}).Adj] :
    (G.deleteEdges {e}).adjSpectralRadius < G.adjSpectralRadius := by
  refine hG.adjSpectralRadius_lt_of_lt_right ⟨deleteEdges_le {e}, fun hle ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : (G.deleteEdges {s(u, v)}).Adj u v := @hle u v ((SimpleGraph.mem_edgeSet G).mp he)
    exact (deleteEdges_adj.mp hadj).2 (Set.mem_singleton _)

/-- For every graph `G ∈ 𝔾_{n, α}`, `ρ(G) ≤ ρ(K_{n - α} ∨ α K₁)` with equality if and only if
`G ≅ K_{n - α} ∨ α K₁`. -/
theorem adjSpectralRadius_le_join_complete_indep {G : SimpleGraph V} [DecidableRel G.Adj]
    {n α : ℕ} (hG : IsInG G n α) :
    G.adjSpectralRadius ≤
      ((⊤ : SimpleGraph (Fin (n - α))).join (⊥ : SimpleGraph (Fin α))).adjSpectralRadius ∧
    (G.adjSpectralRadius =
        ((⊤ : SimpleGraph (Fin (n - α))).join (⊥ : SimpleGraph (Fin α))).adjSpectralRadius ↔
      Nonempty (G ≃g ((⊤ : SimpleGraph (Fin (n - α))).join (⊥ : SimpleGraph (Fin α))))) := by
  classical
  obtain ⟨hConn, hcard, hindep⟩ := hG
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  rw [hindep, isNIndepSet_iff] at hI
  obtain ⟨hI_ind, hI_card⟩ := hI
  let Hmax : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧ ¬ (u ∈ I ∧ v ∈ I)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨hv, hu⟩ ↦ h.2 ⟨hu, hv⟩⟩⟩
      loopless := ⟨fun u h ↦ h.1 rfl⟩ }
  have hGH : G ≤ Hmax := fun u v hadj ↦
    ⟨hadj.ne, fun ⟨hu, hv⟩ ↦ hI_ind hu hv hadj.ne hadj⟩
  let Scomp : Finset V := Finset.univ \ I
  have hScomp_card : Scomp.card = n - α := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hcard, hI_card]
  let e1 : Scomp ≃ Fin (n - α) :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe Scomp).trans hScomp_card)
  let e2 : I ≃ Fin α :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans hI_card)
  let eV : V ≃ Fin (n - α) ⊕ Fin α :=
    { toFun := fun v ↦ if hv : v ∈ I then Sum.inr (e2 ⟨v, hv⟩)
        else Sum.inl (e1 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)
      invFun := fun
        | Sum.inl i => (e1.symm i).1
        | Sum.inr j => (e2.symm j).1
      left_inv := fun v ↦ by dsimp only; split_ifs with hv <;> simp
      right_inv := by
        rintro (i | j)
        · have hmem : (e1.symm i).1 ∉ I := (Finset.mem_sdiff.mp (e1.symm i).2).2
          simp [hmem]
        · have hmem : (e2.symm j).1 ∈ I := (e2.symm j).2
          simp [hmem] }
  have hiso : Hmax ≃g ((⊤ : SimpleGraph (Fin (n - α))).join (⊥ : SimpleGraph (Fin α))) :=
    { toEquiv := eV
      map_rel_iff' := by
        intro u v
        dsimp only [eV, Equiv.coe_fn_mk, Hmax]
        split_ifs with hu hv hv
        · simp [SimpleGraph.join_adj_inr, hu, hv]
        · simp [SimpleGraph.join_adj_inr_inl, hu, hv, show u ≠ v from fun h ↦ hv (h ▸ hu)]
        · simp [SimpleGraph.join_adj_inl_inr, hu, hv, show u ≠ v from fun h ↦ hu (h ▸ hv)]
        · simp [SimpleGraph.join_adj_inl, hu, hv] }
  have hle_Hmax : G.adjSpectralRadius ≤ Hmax.adjSpectralRadius := adjSpectralRadius_mono hGH
  have heq_iso : Hmax.adjSpectralRadius =
      ((⊤ : SimpleGraph (Fin (n - α))).join (⊥ : SimpleGraph (Fin α))).adjSpectralRadius :=
    hiso.adjSpectralRadius_eq
  refine ⟨hle_Hmax.trans_eq heq_iso, ⟨fun hρ ↦ ?_, fun ⟨e⟩ ↦ e.adjSpectralRadius_eq⟩⟩
  have hG_eq : G = Hmax :=
    (hConn.adjSpectralRadius_eq_iff_eq_of_le_left hGH).mp (hρ.trans heq_iso.symm)
  subst hG_eq
  exact ⟨hiso⟩

end EdgeDeletionAndJoin

/-! ### 4. Wu–Xiao–Hong Edge Rotation (Lemma 2.6) -/

section EdgeRotation

variable {V : Type*} [Fintype V]

/-- Rotating a nonempty set `S ⊆ N_G(v) \ (N_G(u) ∪ {u})` of edges from `v` to `u` in a
connected graph `G` strictly increases `adjSpectralRadius` whenever
`perronVec hG v ≤ perronVec hG u`. -/
theorem adjSpectralRadius_lt_rotateEdges_of_perronVec {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {u v : V} {S : Set V} [DecidableRel (G.rotateEdges u v S).Adj]
    (hvu : perronVec hG v ≤ perronVec hG u)
    (hS : S ⊆ G.neighborSet v \ insert u (G.neighborSet u)) (hS_ne : S.Nonempty) :
    G.adjSpectralRadius < (G.rotateEdges u v S).adjSpectralRadius :=
  adjSpectralRadius_lt_rotateEdges (perronVec_pos hG) (adjMatrix_mulVec_perronVec hG) hvu hS hS_ne

end EdgeRotation

/-! ### 5. Vertex Splitting at a Cut Edge & Erratum Counterexample (Lemma 2.7) -/

section VertexSplitting

/-- Vertex splitting of `v : V` at cut edge `v w₁` into `v' = Sum.inl v` and `v'' = Sum.inr ()`,
attaching `S₁` (containing `w₁`) to `v'` and `insert w₁ S₂` (including the edge `v'' w₁`) to
`v''`. -/
def splitVertexAtCutEdge {V : Type*} (G : SimpleGraph V) (v w₁ : V) (S₁ S₂ : Set V) :
    SimpleGraph (V ⊕ Unit) where
  Adj
    | Sum.inl x, Sum.inl y =>
      (x ≠ v ∧ y ≠ v ∧ G.Adj x y) ∨
      (x = v ∧ y ∈ S₁ ∧ G.Adj v y) ∨
      (y = v ∧ x ∈ S₁ ∧ G.Adj v x)
    | Sum.inl x, Sum.inr () => x ≠ v ∧ (x = w₁ ∨ x ∈ S₂) ∧ G.Adj v x
    | Sum.inr (), Sum.inl y => y ≠ v ∧ (y = w₁ ∨ y ∈ S₂) ∧ G.Adj v y
    | Sum.inr (), Sum.inr () => False
  symm := ⟨by
    rintro (x | ⟨⟩) (y | ⟨⟩) h
    · rcases h with ⟨hx, hy, hxy⟩ | ⟨rfl, hy, hvy⟩ | ⟨rfl, hx, hvx⟩
      · exact Or.inl ⟨hy, hx, hxy.symm⟩
      · exact Or.inr (Or.inr ⟨rfl, hy, hvy⟩)
      · exact Or.inr (Or.inl ⟨rfl, hx, hvx⟩)
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with x | ⟨⟩
    · rcases h with ⟨_, _, hxx⟩ | ⟨rfl, _, hvv⟩ | ⟨rfl, _, hvv⟩
      · exact G.loopless.irrefl _ hxx
      · exact G.loopless.irrefl _ hvv
      · exact G.loopless.irrefl _ hvv
    · exact h⟩

@[simp]
theorem splitVertexAtCutEdge_adj_inl_inl {V : Type*} (G : SimpleGraph V) (v w₁ : V)
    (S₁ S₂ : Set V) (x y : V) :
    (splitVertexAtCutEdge G v w₁ S₁ S₂).Adj (Sum.inl x) (Sum.inl y) ↔
      (x ≠ v ∧ y ≠ v ∧ G.Adj x y) ∨
      (x = v ∧ y ∈ S₁ ∧ G.Adj v y) ∨
      (y = v ∧ x ∈ S₁ ∧ G.Adj v x) := Iff.rfl

@[simp]
theorem splitVertexAtCutEdge_adj_inl_inr {V : Type*} (G : SimpleGraph V) (v w₁ : V)
    (S₁ S₂ : Set V) (x : V) :
    (splitVertexAtCutEdge G v w₁ S₁ S₂).Adj (Sum.inl x) (Sum.inr ()) ↔
      x ≠ v ∧ (x = w₁ ∨ x ∈ S₂) ∧ G.Adj v x := Iff.rfl

@[simp]
theorem splitVertexAtCutEdge_adj_inr_inl {V : Type*} (G : SimpleGraph V) (v w₁ : V)
    (S₁ S₂ : Set V) (y : V) :
    (splitVertexAtCutEdge G v w₁ S₁ S₂).Adj (Sum.inr ()) (Sum.inl y) ↔
      y ≠ v ∧ (y = w₁ ∨ y ∈ S₂) ∧ G.Adj v y := Iff.rfl

theorem splitVertexAtCutEdge_adj_inr_inr {V : Type*} (G : SimpleGraph V) (v w₁ : V)
    (S₁ S₂ : Set V) :
    ¬ (splitVertexAtCutEdge G v w₁ S₁ S₂).Adj (Sum.inr ()) (Sum.inr ()) := not_false

/-- Vertex splitting of `v : V` into `v' = Sum.inl v` and `v'' = Sum.inr ()`, attaching `S₁` to
`v'` and `S₂` to `v''` without the edge connecting `v''` to `w₁`. -/
def splitVertexWithoutCutEdge {V : Type*} (G : SimpleGraph V) (v : V) (S₁ S₂ : Set V) :
    SimpleGraph (V ⊕ Unit) where
  Adj
    | Sum.inl x, Sum.inl y =>
      (x ≠ v ∧ y ≠ v ∧ G.Adj x y) ∨
      (x = v ∧ y ∈ S₁ ∧ G.Adj v y) ∨
      (y = v ∧ x ∈ S₁ ∧ G.Adj v x)
    | Sum.inl x, Sum.inr () => x ≠ v ∧ x ∈ S₂ ∧ G.Adj v x
    | Sum.inr (), Sum.inl y => y ≠ v ∧ y ∈ S₂ ∧ G.Adj v y
    | Sum.inr (), Sum.inr () => False
  symm := ⟨by
    rintro (x | ⟨⟩) (y | ⟨⟩) h
    · rcases h with ⟨hx, hy, hxy⟩ | ⟨rfl, hy, hvy⟩ | ⟨rfl, hx, hvx⟩
      · exact Or.inl ⟨hy, hx, hxy.symm⟩
      · exact Or.inr (Or.inr ⟨rfl, hy, hvy⟩)
      · exact Or.inr (Or.inl ⟨rfl, hx, hvx⟩)
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with x | ⟨⟩
    · rcases h with ⟨_, _, hxx⟩ | ⟨rfl, _, hvv⟩ | ⟨rfl, _, hvv⟩
      · exact G.loopless.irrefl _ hxx
      · exact G.loopless.irrefl _ hvv
      · exact G.loopless.irrefl _ hvv
    · exact h⟩

/-- Classical decidable adjacency on `splitVertexWithoutCutEdge G v S₁ S₂`. -/
noncomputable instance instDecidableRelSplitVertexWithoutCutEdge {V : Type*} (G : SimpleGraph V)
    (v : V) (S₁ S₂ : Set V) : DecidableRel (splitVertexWithoutCutEdge G v S₁ S₂).Adj :=
  Classical.decRel _

private lemma splitVertexAtCutEdge_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {v w₁ : V}
    {S₁ S₂ : Finset V} (hpart : Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = G.neighborFinset v)
    (hw₁ : w₁ ∈ S₁) :
    (splitVertexAtCutEdge G v w₁ (S₁ : Set V) (S₂ : Set V)).Connected := by
  let G' := splitVertexAtCutEdge G v w₁ (S₁ : Set V) (S₂ : Set V)
  have hvw₁ : G.Adj v w₁ := (mem_neighborFinset G v w₁).mp (hpart.2 ▸ Finset.mem_union_left _ hw₁)
  have hadj_vp : G'.Adj (Sum.inl w₁) (Sum.inl v) :=
    Or.inr (Or.inr ⟨rfl, hw₁, hvw₁⟩)
  have hadj_vpp : G'.Adj (Sum.inl w₁) (Sum.inr ()) :=
    ⟨hvw₁.ne.symm, Or.inl rfl, hvw₁⟩
  have hreach_v_inr : G'.Reachable (Sum.inl v) (Sum.inr ()) :=
    (Adj.reachable hadj_vp.symm).trans (Adj.reachable hadj_vpp)
  have hstep : ∀ a b : V, G.Adj a b → G'.Reachable (Sum.inl a) (Sum.inl b) := by
    intro a b hab
    by_cases hav : a = v
    · subst hav
      have hb_mem : b ∈ S₁ ∪ S₂ := hpart.2 ▸ (mem_neighborFinset G a b).mpr hab
      rcases Finset.mem_union.mp hb_mem with hb1 | hb2
      · exact Adj.reachable (Or.inr (Or.inl ⟨rfl, hb1, hab⟩))
      · exact hreach_v_inr.trans (Adj.reachable ⟨hab.ne.symm, Or.inr hb2, hab⟩)
    · by_cases hbv : b = v
      · subst hbv
        have ha_mem : a ∈ S₁ ∪ S₂ := hpart.2 ▸ (mem_neighborFinset G b a).mpr hab.symm
        rcases Finset.mem_union.mp ha_mem with ha1 | ha2
        · exact Adj.reachable (Or.inr (Or.inr ⟨rfl, ha1, hab.symm⟩))
        · exact (Adj.reachable ((splitVertexAtCutEdge_adj_inl_inr ..).mpr
            ⟨hab.ne, Or.inr ha2, hab.symm⟩)).trans hreach_v_inr.symm
      · exact Adj.reachable (Or.inl ⟨hav, hbv, hab⟩)
  have hinl : ∀ a b : V, G'.Reachable (Sum.inl a) (Sum.inl b) := by
    intro a b
    obtain ⟨p⟩ := hG a b
    induction p with
    | nil => exact Reachable.refl _
    | @cons x y z hxy _ ih => exact (hstep x y hxy).trans ih
  refine ⟨fun x y ↦ ?_⟩
  rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩
  · exact hinl a b
  · exact (hinl a v).trans hreach_v_inr
  · exact hreach_v_inr.symm.trans (hinl v b)
  · exact Reachable.refl _

/-- **Repaired Lemma 2.7 (`\label{b30}`, Hu–Huang–Lou)**: for a connected graph `G`, cut edge
`v w₁`, partition `S₁ ∪ S₂ = N_G(v)` with `w₁ ∈ S₁`, `2 ≤ S₁.card`, `1 ≤ S₂.card`, and
`x_{w₁} = min_{w ∈ N_G(v)} x_w`, splitting `v` into `v', v''` via `splitVertexAtCutEdge` (with
the edge `v'' w₁` included, as in Figure 3(b)) satisfies `ρ(G') ≤ ρ(G)`, with equality if and
only if `G.degree v = 3` and `x_w = x_{w₁}` for all `w ∈ N_G(v)`. -/
theorem adjSpectralRadius_splitVertexAtCutEdge_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {v w₁ : V}
    (hcut : G.IsBridge s(v, w₁)) {S₁ S₂ : Finset V}
    [DecidableRel (splitVertexAtCutEdge G v w₁ (S₁ : Set V) (S₂ : Set V)).Adj]
    (hpart : Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = G.neighborFinset v)
    (hw₁ : w₁ ∈ S₁) (hs₁ : 2 ≤ S₁.card) (hs₂ : 1 ≤ S₂.card)
    (hmin : ∀ w ∈ G.neighborFinset v, perronVec hG w₁ ≤ perronVec hG w) :
    (splitVertexAtCutEdge G v w₁ (S₁ : Set V) (S₂ : Set V)).adjSpectralRadius ≤
        G.adjSpectralRadius ∧
      ((splitVertexAtCutEdge G v w₁ (S₁ : Set V) (S₂ : Set V)).adjSpectralRadius =
          G.adjSpectralRadius ↔
        G.degree v = 3 ∧ ∀ w ∈ G.neighborFinset v, perronVec hG w = perronVec hG w₁) := by
  classical
  let G' := splitVertexAtCutEdge G v w₁ (S₁ : Set V) (S₂ : Set V)
  have hG' : G'.Connected := splitVertexAtCutEdge_connected hG hpart hw₁
  let ρ := G.adjSpectralRadius
  let x := perronVec hG
  have hx_pos : ∀ u : V, 0 < x u := perronVec_pos hG
  have hvw₁ : G.Adj v w₁ := (mem_neighborFinset G v w₁).mp (hpart.2 ▸ Finset.mem_union_left _ hw₁)
  have hw₁_ne_v : w₁ ≠ v := hvw₁.ne.symm
  have hw₁_not_S2 : w₁ ∉ S₂ := Finset.disjoint_left.mp hpart.1 hw₁
  let G₀ := G.deleteEdges {s(v, w₁)}
  let C₁ : V → Prop := fun u ↦ G₀.Reachable w₁ u
  have hC₁_w₁ : C₁ w₁ := Reachable.refl _
  have hC₁_v : ¬ C₁ v := fun h ↦ (isBridge_iff.mp hcut) h.symm
  have hC₁_adj : ∀ {a b : V}, G.Adj a b → s(a, b) ≠ s(v, w₁) → (C₁ a ↔ C₁ b) := by
    intro a b hab hne
    have h0 : G₀.Adj a b := deleteEdges_adj.mpr ⟨hab, Set.notMem_singleton_iff.mpr hne⟩
    exact ⟨fun ha ↦ ha.trans (Adj.reachable h0), fun hb ↦ hb.trans (Adj.reachable h0.symm)⟩
  have hC₁_nbr_v : ∀ {u : V}, G.Adj v u → u ≠ w₁ → ¬ C₁ u := by
    intro u hvu huw₁ hCu
    have hne : s(v, u) ≠ s(v, w₁) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact huw₁ rfl
      · exact G.loopless.irrefl u hvu
    exact hC₁_v ((hC₁_adj hvu hne).mpr hCu)
  have hC₁_nbr_w₁ : ∀ {u : V}, G.Adj w₁ u → u ≠ v → C₁ u := by
    intro u hw₁u huv
    have hne : s(w₁, u) ≠ s(v, w₁) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hw₁_ne_v rfl
      · exact huv rfl
    exact (hC₁_adj hw₁u hne).mp hC₁_w₁
  let y : V ⊕ Unit → ℝ := fun
    | Sum.inl u => if C₁ u then 2 * x u else x u
    | Sum.inr () => x v
  have hy_pos : ∀ z : V ⊕ Unit, 0 < y z := by
    rintro (u | ⟨⟩)
    · dsimp only [y]; split_ifs <;> linarith [hx_pos u]
    · exact hx_pos v
  have hy_ne : y ≠ 0 := fun h0 ↦ (hx_pos v).ne' (congrFun h0 (Sum.inr ()))
  have hsum_nbrs : ∑ w ∈ S₁, x w + ∑ w ∈ S₂, x w = ρ * x v := by
    rw [← Finset.sum_union hpart.1, hpart.2]
    exact adjMatrix_mulVec_perronVec_apply hG v
  -- Evaluate `(G'.adjMatrix ℝ *ᵥ y) z` at each vertex `z`.
  have hrow_v : (G'.adjMatrix ℝ *ᵥ y) (Sum.inl v) = ∑ w ∈ S₁, x w + x w₁ := by
    have hnbr : G'.neighborFinset (Sum.inl v) = S₁.image Sum.inl := by
      ext z; rw [mem_neighborFinset]; rcases z with u | u'
      · simp only [G', splitVertexAtCutEdge_adj_inl_inl, Finset.mem_image, Sum.inl.injEq,
          exists_eq_right]
        refine ⟨?_, fun hu ↦ Or.inr (Or.inl ⟨trivial, hu, (mem_neighborFinset G v u).mp
          (hpart.2 ▸ Finset.mem_union_left _ hu)⟩)⟩
        rintro (⟨hne, _, _⟩ | ⟨_, hu, _⟩ | ⟨_, _, hvv⟩)
        · exact absurd rfl hne
        · exact hu
        · exact absurd hvv (G.loopless.irrefl v)
      · cases u'; simp [G']
    rw [adjMatrix_mulVec_apply, hnbr, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
    have hsum_eq : ∑ u ∈ S₁, y (Sum.inl u) =
        y (Sum.inl w₁) + ∑ u ∈ S₁.erase w₁, y (Sum.inl u) :=
      (Finset.add_sum_erase S₁ (fun u ↦ y (Sum.inl u)) hw₁).symm
    have hsum_x : ∑ u ∈ S₁, x u = x w₁ + ∑ u ∈ S₁.erase w₁, x u :=
      (Finset.add_sum_erase S₁ x hw₁).symm
    have herase : ∑ u ∈ S₁.erase w₁, y (Sum.inl u) = ∑ u ∈ S₁.erase w₁, x u := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hne : u ≠ w₁ := (Finset.mem_erase.mp hu).1
      have hvu : G.Adj v u := (mem_neighborFinset G v u).mp
        (hpart.2 ▸ Finset.mem_union_left _ (Finset.mem_erase.mp hu).2)
      simp only [y, hC₁_nbr_v hvu hne, ↓reduceIte]
    rw [hsum_eq, herase]
    simp only [y, hC₁_w₁, ↓reduceIte]
    linarith
  have hrow_vpp : (G'.adjMatrix ℝ *ᵥ y) (Sum.inr ()) = 2 * x w₁ + ∑ w ∈ S₂, x w := by
    have hnbr : G'.neighborFinset (Sum.inr ()) = (insert w₁ S₂).image Sum.inl := by
      ext z; rw [mem_neighborFinset]; rcases z with u | u'
      · simp only [G', splitVertexAtCutEdge_adj_inr_inl, Finset.mem_image, Finset.mem_insert,
          Sum.inl.injEq, exists_eq_right]
        refine ⟨fun h ↦ h.2.1, fun h ↦ ?_⟩
        rcases h with rfl | hu2
        · exact ⟨hw₁_ne_v, Or.inl rfl, hvw₁⟩
        · have hvu : G.Adj v u := (mem_neighborFinset G v u).mp
            (hpart.2 ▸ Finset.mem_union_right _ hu2)
          exact ⟨hvu.ne.symm, Or.inr hu2, hvu⟩
      · cases u'; simp [G']
    rw [adjMatrix_mulVec_apply, hnbr, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
      Finset.sum_insert hw₁_not_S2]
    have hS2 : ∑ u ∈ S₂, y (Sum.inl u) = ∑ u ∈ S₂, x u := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hne : u ≠ w₁ := fun h ↦ hw₁_not_S2 (h ▸ hu)
      have hvu : G.Adj v u := (mem_neighborFinset G v u).mp
        (hpart.2 ▸ Finset.mem_union_right _ hu)
      simp only [y, hC₁_nbr_v hvu hne, ↓reduceIte]
    rw [hS2]
    simp only [y, hC₁_w₁, ↓reduceIte]
  have hrow_other : ∀ u : V, u ≠ v → (G'.adjMatrix ℝ *ᵥ y) (Sum.inl u) = ρ * y (Sum.inl u) := by
    intro u huv
    by_cases huw₁ : u = w₁
    · subst huw₁
      have hnbr : G'.neighborFinset (Sum.inl u) =
          insert (Sum.inr ()) ((G.neighborFinset u).image Sum.inl) := by
        ext z; rw [mem_neighborFinset]; rcases z with w | u'
        · simp only [G', splitVertexAtCutEdge_adj_inl_inl, Finset.mem_insert, reduceCtorEq,
            Finset.mem_image, mem_neighborFinset, Sum.inl.injEq, false_or, exists_eq_right]
          constructor
          · rintro (⟨_, _, huw⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, hvw⟩)
            · exact huw
            · exact absurd rfl huv
            · exact hvw.symm
          · intro huw
            by_cases hwv : w = v
            · subst hwv; exact Or.inr (Or.inr ⟨rfl, hw₁, hvw₁⟩)
            · exact Or.inl ⟨huv, hwv, huw⟩
        · cases u'; simp [G', huv, hvw₁]
      have hinr_not : (Sum.inr () : V ⊕ Unit) ∉ (G.neighborFinset u).image Sum.inl := by simp
      rw [adjMatrix_mulVec_apply, hnbr, Finset.sum_insert hinr_not,
        Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
      have hv_mem : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr hvw₁.symm
      rw [← Finset.add_sum_erase (G.neighborFinset u) (fun w ↦ y (Sum.inl w)) hv_mem]
      have herase : ∑ w ∈ (G.neighborFinset u).erase v, y (Sum.inl w) =
          2 * ∑ w ∈ (G.neighborFinset u).erase v, x w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        have huw : G.Adj u w := (mem_neighborFinset G u w).mp (Finset.mem_erase.mp hw).2
        simp only [y, hC₁_nbr_w₁ huw hwv, ↓reduceIte]
      have heig_u := adjMatrix_mulVec_perronVec_apply hG u
      rw [← Finset.add_sum_erase (G.neighborFinset u) x hv_mem] at heig_u
      rw [herase]
      simp only [y, hC₁_v, hC₁_w₁, ↓reduceIte]
      linarith
    · by_cases hCu : C₁ u
      · have hnot_adj_v : ¬ G.Adj u v := fun hadj ↦
          hC₁_nbr_v hadj.symm huw₁ hCu
        have hnbr : G'.neighborFinset (Sum.inl u) = (G.neighborFinset u).image Sum.inl := by
          ext z; rw [mem_neighborFinset]; rcases z with w | u'
          · simp only [G', splitVertexAtCutEdge_adj_inl_inl, Finset.mem_image,
              mem_neighborFinset, Sum.inl.injEq, exists_eq_right]
            constructor
            · rintro (⟨_, _, huw⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, hvu⟩)
              · exact huw
              · exact absurd rfl huv
              · exact absurd hvu.symm hnot_adj_v
            · intro huw
              have hwv : w ≠ v := fun h ↦ hnot_adj_v (h ▸ huw)
              exact Or.inl ⟨huv, hwv, huw⟩
          · cases u'; simp [G', show ¬ G.Adj v u from fun h ↦ hnot_adj_v h.symm]
        rw [adjMatrix_mulVec_apply, hnbr, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
        have hsum_eq : ∑ w ∈ G.neighborFinset u, y (Sum.inl w) =
            2 * ∑ w ∈ G.neighborFinset u, x w := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have huw : G.Adj u w := (mem_neighborFinset G u w).mp hw
          have hne_edge : s(u, w) ≠ s(v, w₁) := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact huv rfl
            · exact huw₁ rfl
          simp only [y, (hC₁_adj huw hne_edge).mp hCu, ↓reduceIte]
        rw [hsum_eq, adjMatrix_mulVec_perronVec_apply hG u]
        simp only [y, hCu, ↓reduceIte]; ring
      · have hnot_C₁_nbr : ∀ w ∈ G.neighborFinset u, ¬ C₁ w := by
          intro w hw hCw
          have huw : G.Adj u w := (mem_neighborFinset G u w).mp hw
          have hne_edge : s(u, w) ≠ s(v, w₁) := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact huv rfl
            · exact huw₁ rfl
          exact hCu ((hC₁_adj huw hne_edge).mpr hCw)
        by_cases huS2 : u ∈ S₂
        · have hvu : G.Adj v u := (mem_neighborFinset G v u).mp
            (hpart.2 ▸ Finset.mem_union_right _ huS2)
          have hu_not_S1 : u ∉ S₁ := Finset.disjoint_right.mp hpart.1 huS2
          have hnbr : G'.neighborFinset (Sum.inl u) =
              insert (Sum.inr ()) (((G.neighborFinset u).erase v).image Sum.inl) := by
            ext z; rw [mem_neighborFinset]; rcases z with w | u'
            · simp only [G', splitVertexAtCutEdge_adj_inl_inl, Finset.mem_insert, reduceCtorEq,
                Finset.mem_image, Finset.mem_erase, mem_neighborFinset, Sum.inl.injEq, false_or,
                exists_eq_right]
              constructor
              · rintro (⟨_, hwv, huw⟩ | ⟨rfl, _, _⟩ | ⟨rfl, hu1, _⟩)
                · exact ⟨hwv, huw⟩
                · exact absurd rfl huv
                · exact absurd hu1 hu_not_S1
              · rintro ⟨hwv, huw⟩; exact Or.inl ⟨huv, hwv, huw⟩
            · cases u'; simp [G', huv, huS2, hvu]
          have hinr_not :
              (Sum.inr () : V ⊕ Unit) ∉ ((G.neighborFinset u).erase v).image Sum.inl := by simp
          rw [adjMatrix_mulVec_apply, hnbr, Finset.sum_insert hinr_not,
            Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
          have herase : ∑ w ∈ (G.neighborFinset u).erase v, y (Sum.inl w) =
              ∑ w ∈ (G.neighborFinset u).erase v, x w := by
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            simp only [y, hnot_C₁_nbr w (Finset.mem_erase.mp hw).2, ↓reduceIte]
          rw [herase]
          simp only [y, hCu, ↓reduceIte]
          rw [Finset.add_sum_erase (G.neighborFinset u) x
            ((mem_neighborFinset G u v).mpr hvu.symm)]
          exact adjMatrix_mulVec_perronVec_apply hG u
        · have hnbr : G'.neighborFinset (Sum.inl u) = (G.neighborFinset u).image Sum.inl := by
            ext z; rw [mem_neighborFinset]; rcases z with w | u'
            · simp only [G', splitVertexAtCutEdge_adj_inl_inl, Finset.mem_image,
                mem_neighborFinset, Sum.inl.injEq, exists_eq_right]
              constructor
              · rintro (⟨_, _, huw⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, hvu⟩)
                · exact huw
                · exact absurd rfl huv
                · exact hvu.symm
              · intro huw
                by_cases hwv : w = v
                · subst hwv
                  have hu1 : u ∈ S₁ := by
                    have hmem : u ∈ S₁ ∪ S₂ := hpart.2 ▸ (mem_neighborFinset G w u).mpr huw.symm
                    exact (Finset.mem_union.mp hmem).resolve_right huS2
                  exact Or.inr (Or.inr ⟨rfl, hu1, huw.symm⟩)
                · exact Or.inl ⟨huv, hwv, huw⟩
            · cases u'; simp [G', huw₁, huS2]
          rw [adjMatrix_mulVec_apply, hnbr, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
          have hsum_eq : ∑ w ∈ G.neighborFinset u, y (Sum.inl w) =
              ∑ w ∈ G.neighborFinset u, x w := by
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            simp only [y, hnot_C₁_nbr w hw, ↓reduceIte]
          rw [hsum_eq, adjMatrix_mulVec_perronVec_apply hG u]
          simp only [y, hCu, ↓reduceIte]; rfl
  -- Compare `(A' y) (Sum.inl v) ≤ ρ * y (Sum.inl v)` and `(A' y) (Sum.inr ()) ≤ ρ * y (Sum.inr ())`
  have hS2_ge : x w₁ ≤ ∑ w ∈ S₂, x w := by
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hs₂
    have hmin_w₀ : x w₁ ≤ x w₀ := hmin w₀ (hpart.2 ▸ Finset.mem_union_right _ hw₀)
    exact hmin_w₀.trans (Finset.single_le_sum (fun w _ ↦ (hx_pos w).le) hw₀)
  have hS1e_ge : x w₁ ≤ ∑ w ∈ S₁.erase w₁, x w := by
    have hcard_e : 1 ≤ (S₁.erase w₁).card := by rw [Finset.card_erase_of_mem hw₁]; omega
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hcard_e
    have hmin_w₀ : x w₁ ≤ x w₀ :=
      hmin w₀ (hpart.2 ▸ Finset.mem_union_left _ (Finset.mem_erase.mp hw₀).2)
    exact hmin_w₀.trans (Finset.single_le_sum (fun w _ ↦ (hx_pos w).le) hw₀)
  have hS1_split : ∑ w ∈ S₁, x w = x w₁ + ∑ w ∈ S₁.erase w₁, x w :=
    (Finset.add_sum_erase S₁ x hw₁).symm
  have hle_v : (G'.adjMatrix ℝ *ᵥ y) (Sum.inl v) ≤ ρ * y (Sum.inl v) := by
    rw [hrow_v]; simp only [y, hC₁_v, ↓reduceIte]; linarith
  have hle_vpp : (G'.adjMatrix ℝ *ᵥ y) (Sum.inr ()) ≤ ρ * y (Sum.inr ()) := by
    rw [hrow_vpp]; dsimp only [y]; linarith
  have hle_all : ∀ z : V ⊕ Unit, (G'.adjMatrix ℝ *ᵥ y) z ≤ ρ * y z := by
    rintro (u | ⟨⟩)
    · by_cases huv : u = v
      · subst huv; exact hle_v
      · exact (hrow_other u huv).le
    · exact hle_vpp
  have hdeg_sum : G.degree v = S₁.card + S₂.card := by
    rw [← card_neighborFinset_eq_degree, ← hpart.2, Finset.card_union_of_disjoint hpart.1]
  have hle_ρ : G'.adjSpectralRadius ≤ ρ := by
    by_cases heq_all : ∀ z : V ⊕ Unit, (G'.adjMatrix ℝ *ᵥ y) z = ρ * y z
    · exact (hG'.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul (fun z ↦ (hy_pos z).le) hy_ne
        (funext fun z ↦ by simpa using heq_all z)).symm.le
    · push Not at heq_all
      obtain ⟨z₀, hz₀⟩ := heq_all
      exact (perronFrobenius_subeig_lt hG' (fun z ↦ (hy_pos z).le) hy_ne hle_all
        ⟨z₀, lt_of_le_of_ne (hle_all z₀) hz₀⟩).2.le
  refine ⟨hle_ρ, ⟨fun heq_ρ ↦ ?_, fun ⟨hdeg3, hall_eq⟩ ↦ ?_⟩⟩
  · -- Equality implies both `Sum.inl v` and `Sum.inr ()` attain equality in `A' y ≤ ρ y`.
    have heq_v : (G'.adjMatrix ℝ *ᵥ y) (Sum.inl v) = ρ * y (Sum.inl v) := by
      by_contra hne
      have hlt := (perronFrobenius_subeig_lt hG' (fun z ↦ (hy_pos z).le) hy_ne hle_all
        ⟨Sum.inl v, lt_of_le_of_ne hle_v hne⟩).2
      linarith
    have heq_vpp : (G'.adjMatrix ℝ *ᵥ y) (Sum.inr ()) = ρ * y (Sum.inr ()) := by
      by_contra hne
      have hlt := (perronFrobenius_subeig_lt hG' (fun z ↦ (hy_pos z).le) hy_ne hle_all
        ⟨Sum.inr (), lt_of_le_of_ne hle_vpp hne⟩).2
      linarith
    rw [hrow_v] at heq_v; simp only [y, hC₁_v, ↓reduceIte] at heq_v
    rw [hrow_vpp] at heq_vpp; dsimp only [y] at heq_vpp
    have hS2_eq : ∑ w ∈ S₂, x w = x w₁ := by linarith
    have hS1e_eq : ∑ w ∈ S₁.erase w₁, x w = x w₁ := by linarith
    have hcard_S2 : S₂.card = 1 := by
      by_contra hne
      have hge2 : 2 ≤ S₂.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S₂.card)
      have hsub : {a, b} ⊆ S₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hle_ab : x a + x b ≤ ∑ w ∈ S₂, x w := by
        rw [← Finset.sum_pair hab]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ ↦ (hx_pos w).le)
      have ha_ge : x w₁ ≤ x a := hmin a (hpart.2 ▸ Finset.mem_union_right _ ha)
      have hb_ge : x w₁ ≤ x b := hmin b (hpart.2 ▸ Finset.mem_union_right _ hb)
      linarith [hx_pos w₁]
    have hcard_S1e : (S₁.erase w₁).card = 1 := by
      by_contra hne
      have hge2 : 2 ≤ (S₁.erase w₁).card := by rw [Finset.card_erase_of_mem hw₁] at *; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (S₁.erase w₁).card)
      have hsub : {a, b} ⊆ S₁.erase w₁ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hle_ab : x a + x b ≤ ∑ w ∈ S₁.erase w₁, x w := by
        rw [← Finset.sum_pair hab]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ ↦ (hx_pos w).le)
      have ha_ge : x w₁ ≤ x a :=
        hmin a (hpart.2 ▸ Finset.mem_union_left _ (Finset.mem_erase.mp ha).2)
      have hb_ge : x w₁ ≤ x b :=
        hmin b (hpart.2 ▸ Finset.mem_union_left _ (Finset.mem_erase.mp hb).2)
      linarith [hx_pos w₁]
    have hcard_S1 : S₁.card = 2 := by rw [Finset.card_erase_of_mem hw₁] at hcard_S1e; omega
    refine ⟨by omega, fun w hw ↦ ?_⟩
    rw [← hpart.2, Finset.mem_union] at hw
    rcases hw with hw1 | hw2
    · by_cases hww₁ : w = w₁
      · rw [hww₁]
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard_S1e
        have hw_mem : w ∈ S₁.erase w₁ := Finset.mem_erase.mpr ⟨hww₁, hw1⟩
        rw [hu, Finset.mem_singleton] at hw_mem
        rw [hu, Finset.sum_singleton] at hS1e_eq
        rw [hw_mem]; exact hS1e_eq
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard_S2
      rw [hu, Finset.mem_singleton] at hw2
      rw [hu, Finset.sum_singleton] at hS2_eq
      rw [hw2]; exact hS2_eq
  · -- Conversely, `G.degree v = 3` and constant Perron values on `N_G(v)` give `A' y = ρ • y`.
    have hcard_S1 : S₁.card = 2 := by omega
    have hcard_S2 : S₂.card = 1 := by omega
    have hcard_S1e : (S₁.erase w₁).card = 1 := by rw [Finset.card_erase_of_mem hw₁]; omega
    obtain ⟨u₂, hu₂⟩ := Finset.card_eq_one.mp hcard_S2
    obtain ⟨u₁, hu₁⟩ := Finset.card_eq_one.mp hcard_S1e
    have hS2_eq : ∑ w ∈ S₂, x w = x w₁ := by
      rw [hu₂, Finset.sum_singleton]
      exact hall_eq u₂ (hpart.2 ▸ Finset.mem_union_right _ (hu₂ ▸ Finset.mem_singleton_self u₂))
    have hS1e_eq : ∑ w ∈ S₁.erase w₁, x w = x w₁ := by
      rw [hu₁, Finset.sum_singleton]
      have hu₁_S1 : u₁ ∈ S₁ :=
        (Finset.mem_erase.mp (hu₁ ▸ Finset.mem_singleton_self u₁)).2
      exact hall_eq u₁ (hpart.2 ▸ Finset.mem_union_left _ hu₁_S1)
    have heig_all : G'.adjMatrix ℝ *ᵥ y = ρ • y := by
      ext z; rcases z with u | ⟨⟩
      · by_cases huv : u = v
        · subst huv
          rw [hrow_v, Pi.smul_apply, smul_eq_mul]; simp only [y, hC₁_v, ↓reduceIte]; linarith
        · rw [hrow_other u huv, Pi.smul_apply, smul_eq_mul]
      · rw [hrow_vpp, Pi.smul_apply, smul_eq_mul]; dsimp only [y]; linarith
    exact (hG'.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
      (fun z ↦ (hy_pos z).le) hy_ne heig_all).symm

/-- The star graph $K_{1,3}$ on `Fin 4` centered at `0`. -/
def starGraphThree : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩

instance : DecidableRel starGraphThree.Adj := fun i j ↦ by
  dsimp only [starGraphThree]; infer_instance

/-- **Source erratum witness for Lemma 2.7 (`\label{b30}`, `main.tex` line 155)**:
On the star graph $G = K_{1,3}$ (`starGraphThree`), `G` is connected, `0 - 1` is a cut edge,
`G.degree 0 = 3`, and the Perron vector satisfies `x_w = x_1` for all `w ∈ N_G(0)`. Yet splitting
`0` into `v', v''` with `S₁ = {1, 2}` and `S₂ = {3}` **without** the edge `v''w₁` (matching the
literal text of `main.tex` line 155) yields $G' \cong P_3 \sqcup P_2$ with
`G'.adjSpectralRadius < G.adjSpectralRadius`, refuting the equality characterization in `main.tex`
line 155. -/
theorem lem27_without_cut_edge_counterexample :
    ∃ hConn : starGraphThree.Connected,
      starGraphThree.IsBridge s(0, 1) ∧
      starGraphThree.degree 0 = 3 ∧
      (∀ w ∈ starGraphThree.neighborFinset 0, perronVec hConn w = perronVec hConn 1) ∧
      (splitVertexWithoutCutEdge starGraphThree 0
        ({1, 2} : Set (Fin 4)) ({3} : Set (Fin 4))).adjSpectralRadius <
        starGraphThree.adjSpectralRadius := by
  let G := starGraphThree
  let G' := splitVertexWithoutCutEdge G 0 ({1, 2} : Set (Fin 4)) ({3} : Set (Fin 4))
  have hConn : G.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    have h0 : ∀ u : Fin 4, G.Reachable 0 u := by
      intro u
      by_cases hu : u = 0
      · subst hu; exact Reachable.refl 0
      · exact Adj.reachable (Or.inl ⟨rfl, hu⟩)
    exact (h0 a).symm.trans (h0 b)
  have hcut : G.IsBridge s(0, 1) := by
    rw [isBridge_iff]
    rintro ⟨p⟩
    have hne : ∀ u : Fin 4, (G.deleteEdges {s(0, 1)}).Adj u 1 → False := by
      intro u hu
      rw [deleteEdges_adj] at hu
      rcases hu.1 with ⟨rfl, _⟩ | ⟨h1, _⟩
      · exact hu.2 rfl
      · exact absurd h1 (by decide)
    have hlast : ∀ {a b : Fin 4} (q : (G.deleteEdges {s(0, 1)}).Walk a b),
        a ≠ 1 → b = 1 → False := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact ha hb
      | @cons x y z hxy q' ih =>
        intro hx hz
        by_cases hy : y = 1
        · subst hy; exact hne x hxy
        · exact ih hy hz
    exact hlast p (by decide) rfl
  have hdeg0 : G.degree 0 = 3 := by decide
  -- Compute exact symmetry of `perronVec hConn` on the 3 leaves `{1, 2, 3}`.
  have hperron_symm : ∀ w ∈ G.neighborFinset 0, perronVec hConn w = perronVec hConn 1 := by
    intro w hw
    have hρ_pos : 0 < G.adjSpectralRadius := (perronFrobenius_simple_pos hConn).1
    have heig_w := adjMatrix_mulVec_perronVec_apply hConn w
    have heig_1 := adjMatrix_mulVec_perronVec_apply hConn 1
    have hnbr1 : G.neighborFinset 1 = {0} := by decide
    have hnbrw : G.neighborFinset w = {0} := by
      fin_cases w
      · exact absurd hw (by decide)
      · decide
      · decide
      · decide
    rw [hnbrw, Finset.sum_singleton] at heig_w
    rw [hnbr1, Finset.sum_singleton] at heig_1
    exact mul_left_cancel₀ hρ_pos.ne' (heig_w.symm.trans heig_1)
  refine ⟨hConn, hcut, hdeg0, hperron_symm, ?_⟩
  let xG : Fin 4 → ℝ := ![2, 1, 1, 1]
  have hxG_ne : xG ≠ 0 := by
    intro h0; have := congrFun h0 0; simp [xG] at this
  have hxG_ray : (3 / 2 : ℝ) * (xG ⬝ᵥ xG) < xG ⬝ᵥ (G.adjMatrix ℝ *ᵥ xG) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, adjMatrix_apply, G, starGraphThree, xG]
    norm_num
  have hG_gt : (3 / 2 : ℝ) < G.adjSpectralRadius := by
    have hle := G.le_adjSpectralRadius_of_dotProduct_mulVec hxG_ne (r := 3 / 2) hxG_ray.le
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hray := G.adjSpectralRadius_dotProduct_mulVec_le xG
    rw [← heq] at hray
    linarith
  let yG' : Fin 4 ⊕ Unit → ℝ := fun
    | Sum.inl 0 => 3
    | Sum.inl 1 => 2
    | Sum.inl 2 => 2
    | Sum.inl 3 => 2
    | Sum.inr () => 3
  have hyG'_pos : ∀ z : Fin 4 ⊕ Unit, 0 < yG' z := by
    rintro (i | ⟨⟩)
    · fin_cases i <;> simp [yG']
    · simp [yG']
  have hyG'_sub : ∀ z : Fin 4 ⊕ Unit, (G'.adjMatrix ℝ *ᵥ yG') z ≤ (3 / 2 : ℝ) * yG' z := by
    rintro (i | u)
    · fin_cases i <;>
        (simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four,
          Fintype.sum_unique, adjMatrix_apply]
         simp [G', splitVertexWithoutCutEdge, G, starGraphThree, yG'])
      norm_num
    · cases u
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four,
        Fintype.sum_unique, adjMatrix_apply]
      simp [G', splitVertexWithoutCutEdge, G, starGraphThree, yG']
      norm_num
  obtain ⟨v, hv_nn, hv1, heig'⟩ := G'.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hyv_pos : 0 < yG' ⬝ᵥ v := by
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hv_ne
    have hvz₀ : 0 < v z₀ := (hv_nn z₀).lt_of_ne' hz₀
    exact lt_of_lt_of_le (mul_pos (hyG'_pos z₀) hvz₀)
      (Finset.single_le_sum (fun z _ ↦ mul_nonneg (hyG'_pos z).le (hv_nn z)) (Finset.mem_univ z₀))
  have hdot_le : yG' ⬝ᵥ (G'.adjMatrix ℝ *ᵥ v) ≤ (3 / 2 : ℝ) * (yG' ⬝ᵥ v) := by
    rw [(G'.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    rw [mul_comm (v z), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hyG'_sub z) (hv_nn z)
  rw [heig', dotProduct_smul, smul_eq_mul] at hdot_le
  have hG'_le : G'.adjSpectralRadius ≤ 3 / 2 := le_of_mul_le_mul_right hdot_le hyv_pos
  linarith

end VertexSplitting

end Papers.arxiv_2304_06290
