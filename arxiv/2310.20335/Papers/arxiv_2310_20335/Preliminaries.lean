module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gonzalo Contreras-Aso, Cristian Pérez-Corral, and Miguel Romance, "Uplifting edges in higher order
networks: spectral centralities for non-uniform hypergraphs", arXiv:2310.20335,
https://arxiv.org/abs/2310.20335 (published in AIMS Mathematics, DOI 10.3934/math.20241539).
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import PaperLib.LinearAlgebra.NonnegativeTensor.ZEigenvalue

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm

/-!
# Preliminaries: Pairwise Centrality, Hypergraph Adjacency Tensors, CEC, ZEC, and HEC

Formalizes Section 2 (`preliminaries.tex`) of Contreras-Aso,
Pérez-Corral, and Romance (*Uplifting edges in higher order networks: spectral centralities for
non-uniform hypergraphs*, `arXiv:2310.20335`):

* **Pairwise Eigenvector Centrality**: existence and uniqueness of the positive eigenvector of a
  connected simple graph's adjacency matrix
  (`SimpleGraph.Connected.existsUnique_pos_eigenvector_l2`,
  `SimpleGraph.Connected.existsUnique_pos_eigenvector_l1`).
* **Unnormalized and Weighted Hypergraph Adjacency Tensors**: the symmetric order-`m` adjacency
  tensor `Hypergraph.weightedAdjTensor` (putting `w(e)` on every permutation of an `m`-edge
  `e ∈ E(H)`, specializing to `Hypergraph.unweightedAdjTensor` with `w ≡ 1`), its symmetry,
  nonnegativity, exact scaling relation with Cooper–Dutle's `Hypergraph.adjTensor`, and the
  equivalence between hypergraph connectedness and weak irreducibility (and matrix irreducibility
  of `Hypermatrix.collapseMatrix`).
* **State-of-the-Art Spectral Centralities**: Clique motif Eigenvector Centrality (CEC via
  `Hypergraph.motifAdjMatrix`), $\mathcal{Z}$-Eigenvector Centrality (ZEC via
  `Hypermatrix.IsZ1Eigenpair` / `Hypermatrix.IsZ2Eigenpair`), and $\mathcal{H}$-Eigenvector
  Centrality (HEC via `Hypermatrix.IsEigenvector` and Perron–Frobenius existence and uniqueness).

## Main declarations

* `SimpleGraph.Connected.existsUnique_pos_eigenvector_l2`,
  `SimpleGraph.Connected.existsUnique_pos_eigenvector_l1`: Perron–Frobenius existence and
  uniqueness for pairwise eigenvector centrality.
* `Hypergraph.weightedAdjTensor`, `Hypergraph.unweightedAdjTensor`,
  `Hypergraph.unweightedAdjTensor_eq_smul_adjTensor`,
  `Hypergraph.not_isIrreducible_weightedAdjTensor_of_isUniform`,
  `Hypergraph.isConnected_iff_isWeaklyIrreducible_weightedAdjTensor`,
  `Hypergraph.isConnected_iff_isWeaklyIrreducible_unweightedAdjTensor`,
  `Hypergraph.isConnected_iff_isIrreducible_collapseMatrix_weightedAdjTensor`,
  `Hypergraph.isConnected_iff_isIrreducible_collapseMatrix_unweightedAdjTensor`: hypergraph
  adjacency tensor, irreducibility obstruction for uniform hypergraphs of order at least 3,
  weak irreducibility, and connectedness bridge.
* `Hypergraph.motifAdjMatrix`, `Hypergraph.IsCEC`, `Hypergraph.IsZEC`, `Hypergraph.IsHEC`,
  `Hypergraph.exists_nonneg_zec`, `Hypergraph.exists_pos_lam_nonneg_zec`,
  `Hypergraph.existsUnique_pos_hec_unitSphere`, `Hypergraph.existsUnique_pos_hec_l1`: CEC, ZEC,
  and HEC definitions together with variational `Z₂`-eigenvector centrality existence (including
  strict positivity of `lam` when `H` is connected with positive edge weights) and
  Perron–Frobenius existence and uniqueness of HEC for strongly connected uniform hypergraphs.

## Source correspondence

* `preliminaries.tex` (Section 2):
  - `\label{eq:pairwise-eigcent}` (eq. `II.1`) ->
    `SimpleGraph.Connected.existsUnique_pos_eigenvector_l2`,
    `SimpleGraph.Connected.existsUnique_pos_eigenvector_l1`;
  - Definition 2.1 (`\label{def:irreducible}`) -> `Hypermatrix.IsReducible`,
    `Hypermatrix.IsIrreducible`,
    `Hypermatrix.exists_isWeaklyIrreducible_not_isIrreducible_fin_three`,
    `Hypergraph.not_isIrreducible_weightedAdjTensor_of_isUniform`;
  - Definition 2.2 (`\label{def:weakly-irreducible}`) -> `Hypermatrix.collapseMatrix`,
    `Hypermatrix.isWeaklyIrreducible_iff_collapseMatrix`,
    `Hypergraph.isConnected_iff_isIrreducible_collapseMatrix_weightedAdjTensor`,
    `Hypergraph.isConnected_iff_isIrreducible_collapseMatrix_unweightedAdjTensor`;
  - `\label{eq:3uniform-cec}` -> `Hypergraph.motifAdjMatrix`, `Hypergraph.motifAdjMatrix_mulVec_eq`,
    `Hypergraph.IsCEC`;
  - `\label{eq:3uniform-zec}`, Remarks 2.3–2.4, & ZEC existence -> `Hypergraph.IsZEC`,
    `Hypergraph.exists_nonneg_zec`, `Hypergraph.exists_pos_lam_nonneg_zec`,
    `Hypermatrix.IsZEigenpair.smul`, `Hypermatrix.IsZ2Eigenpair.neg_of_even`,
    `Hypermatrix.IsZ2Eigenpair.neg_of_odd`;
  - `\label{eq:3uniform-hec}` -> `Hypergraph.IsHEC`,
    `Hypergraph.existsUnique_pos_hec_unitSphere`, `Hypergraph.existsUnique_pos_hec_l1`.
-/

@[expose] public section

namespace Papers.arxiv_2310_20335

open scoped BigOperators Matrix

/-! ### Section 1: Pairwise Eigenvector Centrality -/

namespace SimpleGraph

open _root_.SimpleGraph

variable {V : Type*} [Fintype V]

/-- For a connected finite simple graph `G` on a nontrivial vertex type `V`, its adjacency matrix
admits a unique strictly positive `ℓ₂`-normalized eigenvector `c`, with positive eigenvalue
`Matrix.perronRoot (G.adjMatrix ℝ)`. -/
theorem Connected.existsUnique_pos_eigenvector_l2 [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    ∃! c : V → ℝ, (∀ i, 0 < c i) ∧ c ⬝ᵥ c = 1 ∧
      ∃ lam : ℝ, (G.adjMatrix ℝ)ᵀ *ᵥ c = lam • c := by
  have hIrr : (G.adjMatrix ℝ).IsIrreducible := hG.isIrreducible_adjMatrix
  have hSymm : (G.adjMatrix ℝ)ᵀ = G.adjMatrix ℝ := G.isSymm_adjMatrix
  refine ⟨Matrix.perronVec (G.adjMatrix ℝ),
    ⟨Matrix.perronVec_pos hIrr, Matrix.perronVec_dotProduct_self hIrr,
     Matrix.perronRoot (G.adjMatrix ℝ), hSymm.symm ▸ Matrix.mulVec_perronVec hIrr⟩, ?_⟩
  rintro c ⟨hc_pos, hc_norm, lam, heig⟩
  rw [hSymm] at heig
  exact Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm hIrr (fun i ↦ (hc_pos i).le) hc_norm heig

/-- For a connected finite simple graph `G` on a nontrivial vertex type `V`, its adjacency matrix
admits a unique strictly positive `ℓ₁`-normalized eigenvector `c`. -/
theorem Connected.existsUnique_pos_eigenvector_l1 [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    ∃! c : V → ℝ, (∀ i, 0 < c i) ∧ (∑ i : V, c i = 1) ∧
      ∃ lam : ℝ, (G.adjMatrix ℝ)ᵀ *ᵥ c = lam • c := by
  have hIrr : (G.adjMatrix ℝ).IsIrreducible := hG.isIrreducible_adjMatrix
  have hSymm : (G.adjMatrix ℝ)ᵀ = G.adjMatrix ℝ := G.isSymm_adjMatrix
  set u := Matrix.perronVec (G.adjMatrix ℝ)
  have hu_pos : ∀ i, 0 < u i := Matrix.perronVec_pos hIrr
  have hS_pos : 0 < ∑ i : V, u i := Finset.sum_pos (fun i _ ↦ hu_pos i) Finset.univ_nonempty
  set u₁ : V → ℝ := (∑ i : V, u i)⁻¹ • u
  refine ⟨u₁, ⟨fun i ↦ mul_pos (inv_pos.mpr hS_pos) (hu_pos i), ?_,
    Matrix.perronRoot (G.adjMatrix ℝ), ?_⟩, ?_⟩
  · simp only [u₁, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hS_pos.ne']
  · rw [hSymm, Matrix.mulVec_smul, Matrix.mulVec_perronVec hIrr, smul_comm]
  · rintro c ⟨hc_pos, hc_sum, lam, heig⟩
    rw [hSymm] at heig
    have hc_ne : c ≠ 0 := by
      obtain ⟨v₀⟩ := ‹Nontrivial V›.to_nonempty
      exact fun h ↦ (hc_pos v₀).ne' (congrFun h v₀)
    obtain ⟨t, ht_pos, hct⟩ :=
      hIrr.exists_pos_eq_smul_of_mulVec_eq_smul hu_pos (Matrix.mulVec_perronVec hIrr)
        (fun i ↦ (hc_pos i).le) hc_ne heig
    have ht_eq : t = (∑ i : V, u i)⁻¹ := by
      have h1 : t * ∑ i : V, u i = 1 := by
        simpa [hct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] using hc_sum
      exact eq_inv_of_mul_eq_one_left h1
    rw [hct, ht_eq]

end SimpleGraph

/-! ### Section 2: Weighted and Unweighted Hypergraph Adjacency Tensors -/

namespace Hypergraph

open _root_.Hypergraph

section AdjacencyTensor

variable {V : Type*}

/-- The order-`m` symmetric weighted adjacency tensor of a hypergraph `H` with edge weight function
`w : Set V → ℝ`: its entry at `t : Fin m → V` is `w (Set.range t)` when `Set.range t ∈ E(H)` and
`0` otherwise. -/
noncomputable def weightedAdjTensor (m : ℕ) (H : Hypergraph V) (w : Set V → ℝ) :
    Hypermatrix m V ℝ :=
  fun t ↦ by classical exact if Set.range t ∈ E(H) then w (Set.range t) else 0

/-- Definitional unfolding of `Hypergraph.weightedAdjTensor`. -/
theorem weightedAdjTensor_def (m : ℕ) (H : Hypergraph V) (w : Set V → ℝ) :
    weightedAdjTensor m H w =
      fun t ↦ by classical exact if Set.range t ∈ E(H) then w (Set.range t) else 0 := rfl

@[simp, grind =]
theorem weightedAdjTensor_apply (m : ℕ) (H : Hypergraph V) (w : Set V → ℝ) (t : Fin m → V) :
    weightedAdjTensor m H w t =
      by classical exact if Set.range t ∈ E(H) then w (Set.range t) else 0 := rfl

/-- `H.weightedAdjTensor m w` is symmetric under all index permutations. -/
theorem isSymmetric_weightedAdjTensor (m : ℕ) (H : Hypergraph V) (w : Set V → ℝ) :
    (weightedAdjTensor m H w).IsSymmetric := by
  intro σ t
  classical
  have hrange : Set.range (t ∘ σ) = Set.range t := by
    rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]
  simp only [weightedAdjTensor_apply, hrange]

/-- If `w` is nonnegative on `E(H)`, then `H.weightedAdjTensor m w` is entrywise nonnegative. -/
theorem isNonneg_weightedAdjTensor (m : ℕ) (H : Hypergraph V) {w : Set V → ℝ}
    (hw : ∀ e ∈ E(H), 0 ≤ w e) : (weightedAdjTensor m H w).IsNonneg := fun t ↦ by
  classical
  rw [weightedAdjTensor_apply]
  split_ifs with h
  · exact hw _ h
  · exact le_rfl

/-- The unweighted order-`m` adjacency tensor of `H`, placing `1` on every tuple `t : Fin m → V`
with `Set.range t ∈ E(H)` and `0` otherwise. -/
noncomputable def unweightedAdjTensor (m : ℕ) (H : Hypergraph V) : Hypermatrix m V ℝ :=
  weightedAdjTensor m H (fun _ ↦ 1)

/-- Definitional unfolding of `Hypergraph.unweightedAdjTensor`. -/
theorem unweightedAdjTensor_def (m : ℕ) (H : Hypergraph V) :
    unweightedAdjTensor m H = weightedAdjTensor m H (fun _ ↦ 1) := rfl

@[simp, grind =]
theorem unweightedAdjTensor_apply (m : ℕ) (H : Hypergraph V) (t : Fin m → V) :
    unweightedAdjTensor m H t = by classical exact if Set.range t ∈ E(H) then 1 else 0 := rfl

/-- `H.unweightedAdjTensor m` is symmetric. -/
theorem isSymmetric_unweightedAdjTensor (m : ℕ) (H : Hypergraph V) :
    (unweightedAdjTensor m H).IsSymmetric :=
  isSymmetric_weightedAdjTensor m H _

/-- `H.unweightedAdjTensor m` is entrywise nonnegative. -/
theorem isNonneg_unweightedAdjTensor (m : ℕ) (H : Hypergraph V) :
    (unweightedAdjTensor m H).IsNonneg :=
  isNonneg_weightedAdjTensor m H fun _ _ ↦ zero_le_one

/-- Exact scaling relation with Cooper–Dutle's `H.adjTensor m`:
`H.unweightedAdjTensor m = ((m - 1)! : ℝ) • H.adjTensor m`. -/
theorem unweightedAdjTensor_eq_smul_adjTensor (m : ℕ) (H : Hypergraph V) :
    unweightedAdjTensor m H = (((m - 1).factorial : ℝ)) • H.adjTensor m := by
  funext t
  classical
  simp only [unweightedAdjTensor_apply, Pi.smul_apply, smul_eq_mul, adjTensor_apply]
  split_ifs
  · have hpos : ((m - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))
    field_simp
  · simp

/-- For any `m`-uniform hypergraph (`3 ≤ m`) on a nontrivial vertex type `V`, the weighted
adjacency tensor `H.weightedAdjTensor m w` is never Chang–Pearson–Zhang irreducible (for any
weight function `w`), because any tuple `t : Fin m → V` with `t 0 ∈ J` and `t k ∉ J` for `k ≠ 0`
in a cut `J = {z | z ≠ x}` has range contained in `{t 0, x}` of cardinality at most `2 < m`. -/
theorem not_isIrreducible_weightedAdjTensor_of_isUniform [Nontrivial V] {m : ℕ} (hm : 3 ≤ m)
    {H : Hypergraph V} (hU : H.IsUniform m) (w : Set V → ℝ) :
    ¬ (weightedAdjTensor m H w).IsIrreducible := by
  rw [Hypermatrix.isIrreducible_iff, not_not, Hypermatrix.isReducible_iff]
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  have hr : 0 < m := by omega
  let J : Set V := {z : V | z ≠ x}
  refine ⟨hr, J, ⟨y, hxy.symm⟩, fun huniv ↦ (huniv ▸ Set.mem_univ x : x ∈ J) rfl,
    fun t ht0 htk ↦ ?_⟩
  have hsub : Set.range t ⊆ ({t ⟨0, hr⟩, x} : Set V) := by
    rintro v ⟨k, rfl⟩
    by_cases hk : k = ⟨0, hr⟩
    · subst hk; simp
    · have htx : t k = x := not_not.mp (htk k hk)
      simp [htx]
  have hcard : (Set.range t).ncard ≤ 2 := by
    calc
      (Set.range t).ncard ≤ ({t ⟨0, hr⟩, x} : Set V).ncard :=
        Set.ncard_le_ncard hsub ((Set.finite_singleton x).insert (t ⟨0, hr⟩))
      _ ≤ ({x} : Set V).ncard + 1 := Set.ncard_insert_le (t ⟨0, hr⟩) {x}
      _ = 2 := by rw [Set.ncard_singleton]
  have hnotmem : Set.range t ∉ E(H) := fun hmem ↦ by
    have heq : (Set.range t).ncard = m := hU.ncard_eq hmem
    omega
  classical
  simp [weightedAdjTensor_apply, hnotmem]

/-- For a positively weighted `m`-uniform hypergraph (`2 ≤ m`, `V(H) = Set.univ`), connectedness is
equivalent to weak irreducibility of `H.weightedAdjTensor m w`. -/
theorem isConnected_iff_isWeaklyIrreducible_weightedAdjTensor [Nonempty V] {m : ℕ} (hm : 2 ≤ m)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform m) {w : Set V → ℝ}
    (hw : ∀ e ∈ E(H), 0 < w e) :
    H.IsConnected ↔ (weightedAdjTensor m H w).IsWeaklyIrreducible := by
  rw [H.isConnected_iff_forall_cut_adjTensor_pos hm hV hU,
    Hypermatrix.isWeaklyIrreducible_iff_of_pos (by omega)]
  refine forall₃_congr fun I _ _ ↦ ⟨?_, ?_⟩
  · rintro ⟨t, hpos, ht0, j, htj⟩
    classical
    rw [adjTensor_apply] at hpos
    have hE : Set.range t ∈ E(H) := by by_contra hnot; simp [hnot] at hpos
    refine ⟨t, ?_, ht0, j, htj⟩
    rw [weightedAdjTensor_apply, ite_eq_left hE]
    exact hw _ hE
  · rintro ⟨t, hpos, ht0, j, htj⟩
    classical
    rw [weightedAdjTensor_apply] at hpos
    have hE : Set.range t ∈ E(H) := by by_contra hnot; simp [hnot] at hpos
    refine ⟨t, ?_, ht0, j, htj⟩
    rw [adjTensor_apply, ite_eq_left hE]
    positivity

/-- For an unweighted `m`-uniform hypergraph (`2 ≤ m`, `V(H) = Set.univ`), connectedness is
equivalent to weak irreducibility of `H.unweightedAdjTensor m`. -/
theorem isConnected_iff_isWeaklyIrreducible_unweightedAdjTensor [Nonempty V] {m : ℕ} (hm : 2 ≤ m)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform m) :
    H.IsConnected ↔ (unweightedAdjTensor m H).IsWeaklyIrreducible :=
  isConnected_iff_isWeaklyIrreducible_weightedAdjTensor hm hV hU fun _ _ ↦ zero_lt_one

/-- For an `m`-uniform hypergraph (`m = k + 2`) on a nontrivial finite vertex type with
`V(H) = Set.univ` and positive weights `w`, hypergraph connectedness is equivalent to matrix
irreducibility of the mode-collapsed matrix `Hypermatrix.collapseMatrix (H.weightedAdjTensor ...)`.
-/
theorem isConnected_iff_isIrreducible_collapseMatrix_weightedAdjTensor [Fintype V] [Nontrivial V]
    {k : ℕ} {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform (k + 2)) {w : Set V → ℝ}
    (hw : ∀ e ∈ E(H), 0 < w e) :
    H.IsConnected ↔ (Hypermatrix.collapseMatrix (weightedAdjTensor (k + 2) H w)).IsIrreducible := by
  rw [isConnected_iff_isWeaklyIrreducible_weightedAdjTensor (by omega) hV hU hw]
  exact Hypermatrix.isWeaklyIrreducible_iff_collapseMatrix
    (isSymmetric_weightedAdjTensor (k + 2) H w)
    (isNonneg_weightedAdjTensor (k + 2) H fun e he ↦ (hw e he).le)

/-- For an unweighted `(k + 2)`-uniform hypergraph on a nontrivial finite vertex type with
`V(H) = Set.univ`, hypergraph connectedness is equivalent to matrix irreducibility of
`Hypermatrix.collapseMatrix (H.unweightedAdjTensor (k + 2))`. -/
theorem isConnected_iff_isIrreducible_collapseMatrix_unweightedAdjTensor [Fintype V] [Nontrivial V]
    {k : ℕ} {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform (k + 2)) :
    H.IsConnected ↔ (Hypermatrix.collapseMatrix (unweightedAdjTensor (k + 2) H)).IsIrreducible :=
  isConnected_iff_isIrreducible_collapseMatrix_weightedAdjTensor hV hU fun _ _ ↦ zero_lt_one

end AdjacencyTensor

/-! ### Section 3: CEC, ZEC, and HEC -/

section Centralities

variable {V : Type*} [Fintype V]

/-- The clique motif adjacency matrix `W` of a hypergraph `H` (for `3`-uniform and general
hypergraphs): `W i j` counts the number of hyperedges `e ∈ H.edgeFinset` containing both `i` and
`j` when `i ≠ j`, and `0` on the diagonal `i = j`. -/
noncomputable def motifAdjMatrix (H : Hypergraph V) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if i = j then 0 else ((H.edgeFinset.filter fun e ↦ i ∈ e ∧ j ∈ e).card : ℝ)

/-- Definitional unfolding of `Hypergraph.motifAdjMatrix`. -/
theorem motifAdjMatrix_def (H : Hypergraph V) :
    motifAdjMatrix H = by
      classical
      exact Matrix.of fun i j ↦
        if i = j then 0 else ((H.edgeFinset.filter fun e ↦ i ∈ e ∧ j ∈ e).card : ℝ) := rfl

/-- `H.motifAdjMatrix` is symmetric. -/
theorem motifAdjMatrix_isSymm (H : Hypergraph V) : (motifAdjMatrix H).IsSymm := by
  classical
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  simp only [motifAdjMatrix_def, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    congr 2
    ext e
    simp [and_comm]

/-- For a hypergraph `H`, multiplying `H.motifAdjMatrix` by `c` recovers the CEC sum
`∑_{e ∈ H.incEdgeFinset i} ∑_{j ∈ e.erase i} c j`. -/
theorem motifAdjMatrix_mulVec_eq [DecidableEq V] (H : Hypergraph V) (c : V → ℝ) (i : V) :
    (motifAdjMatrix H *ᵥ c) i =
      ∑ e ∈ H.incEdgeFinset i, ∑ j ∈ e.erase i, c j := by
  classical
  rw [Matrix.mulVec, dotProduct]
  have h1 :
      ∑ j : V, motifAdjMatrix H i j * c j =
        ∑ j ∈ Finset.univ.erase i,
          ∑ e ∈ H.edgeFinset.filter (fun e ↦ i ∈ e ∧ j ∈ e), c j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : motifAdjMatrix H i i * c i = 0 := by simp [motifAdjMatrix_def]
    rw [hdiag, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp only [motifAdjMatrix_def, Matrix.of_apply, hij, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
    congr 3
    ext e
    simp
  rw [h1]
  have h2 :
      ∑ j ∈ Finset.univ.erase i,
          ∑ e ∈ H.edgeFinset.filter (fun e ↦ i ∈ e ∧ j ∈ e), c j =
        ∑ j ∈ Finset.univ.erase i,
          ∑ e ∈ H.incEdgeFinset i, if j ∈ e then c j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter]
    congr 1
    ext e
    simp only [Finset.mem_filter, mem_edgeFinset, mem_incEdgeFinset]
    tauto
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp [Finset.mem_erase, and_comm]

/-- Clique motif Eigenvector Centrality (CEC): `(lam, c)` is a CEC eigenpair of `H` if `c ≠ 0` and
`H.motifAdjMatrix *ᵥ c = lam • c`. -/
def IsCEC (H : Hypergraph V) (lam : ℝ) (c : V → ℝ) : Prop :=
  c ≠ 0 ∧ motifAdjMatrix H *ᵥ c = lam • c

/-- Definitional unfolding of `Hypergraph.IsCEC`. -/
theorem isCEC_def (H : Hypergraph V) (lam : ℝ) (c : V → ℝ) :
    IsCEC H lam c = (c ≠ 0 ∧ motifAdjMatrix H *ᵥ c = lam • c) := rfl

@[simp, grind =]
theorem isCEC_iff (H : Hypergraph V) (lam : ℝ) (c : V → ℝ) :
    IsCEC H lam c ↔ c ≠ 0 ∧ motifAdjMatrix H *ᵥ c = lam • c := Iff.rfl

/-- `Z₂`-Eigenvector Centrality (ZEC) of an `m`-uniform hypergraph `H` with edge weight `w`:
`(lam, c)` is a `Z₂`-eigenpair of `H.weightedAdjTensor m w`. -/
def IsZEC (m : ℕ) (H : Hypergraph V) (w : Set V → ℝ) (lam : ℝ) (c : V → ℝ) : Prop :=
  (weightedAdjTensor m H w).IsZ2Eigenpair lam c

/-- Definitional unfolding of `Hypergraph.IsZEC`. -/
theorem isZEC_def (m : ℕ) (H : Hypergraph V) (w : Set V → ℝ) (lam : ℝ) (c : V → ℝ) :
    IsZEC m H w lam c = (weightedAdjTensor m H w).IsZ2Eigenpair lam c := rfl

@[simp, grind =]
theorem isZEC_iff (m : ℕ) (H : Hypergraph V) (w : Set V → ℝ) (lam : ℝ) (c : V → ℝ) :
    IsZEC m H w lam c ↔ (weightedAdjTensor m H w).IsZ2Eigenpair lam c := Iff.rfl

/-- Every nonnegatively weighted hypergraph on a nonempty finite vertex set (`2 ≤ m`) admits a
nonnegative `Z₂`-eigenvector centrality solution. -/
theorem exists_nonneg_zec [Nonempty V] {m : ℕ} (hm : 2 ≤ m) (H : Hypergraph V) {w : Set V → ℝ}
    (hw : ∀ e ∈ E(H), 0 ≤ w e) :
    ∃ (lam : ℝ) (c : V → ℝ), 0 ≤ lam ∧ c ∈ Hypermatrix.nonnegOrthant V ∧ IsZEC m H w lam c :=
  Hypermatrix.exists_nonneg_isZ2Eigenpair hm (isSymmetric_weightedAdjTensor m H w)
    (isNonneg_weightedAdjTensor m H hw)

/-- For a connected positively weighted `m`-uniform hypergraph (`2 ≤ m`, `V(H) = Set.univ`) on a
nontrivial finite vertex type, there exists a `Z₂`-eigenvector centrality solution `(lam, c)` with
strictly positive eigenvalue `0 < lam` and nonnegative centrality vector `c`. -/
theorem exists_pos_lam_nonneg_zec [Nontrivial V] {m : ℕ} (hm : 2 ≤ m) {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hU : H.IsUniform m) (hConn : H.IsConnected) {w : Set V → ℝ}
    (hw : ∀ e ∈ E(H), 0 < w e) :
    ∃ (lam : ℝ) (c : V → ℝ), 0 < lam ∧ c ∈ Hypermatrix.nonnegOrthant V ∧ IsZEC m H w lam c := by
  classical
  set A : Hypermatrix m V ℝ := weightedAdjTensor m H w
  have hSym : A.IsSymmetric := isSymmetric_weightedAdjTensor m H w
  have hNonneg : A.IsNonneg := isNonneg_weightedAdjTensor m H fun e he ↦ (hw e he).le
  obtain ⟨c, hc_sph, hmax⟩ := Hypermatrix.isCompact_unitSphereL2Nonneg.exists_isMaxOn
    Hypermatrix.unitSphereL2Nonneg_nonempty A.continuous_eval.continuousOn
  have hz2 : A.IsZ2Eigenpair (A.eval c) c :=
    Hypermatrix.isZ2Eigenpair_of_isMaxOn_unitSphereL2Nonneg hm hSym hNonneg hc_sph hmax
  let u : V → ℝ := fun _ ↦ (Real.sqrt (Fintype.card V : ℝ))⁻¹
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hu_pos : ∀ i : V, 0 < u i := fun _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr hcard)
  have hu_sph : u ∈ Hypermatrix.unitSphereL2Nonneg V := by
    refine ⟨fun i ↦ (hu_pos i).le, ?_⟩
    simp only [u, dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_inv,
      Real.mul_self_sqrt hcard.le, mul_inv_cancel₀ hcard.ne']
  obtain ⟨v₀, v₁, hvne⟩ := exists_pair_ne V
  have hI_univ : ({v₀} : Set V) ≠ Set.univ := fun huniv ↦
    hvne.symm (by simpa using (huniv ▸ Set.mem_univ v₁ : v₁ ∈ ({v₀} : Set V)))
  obtain ⟨t₀, ht₀_pos, _, _⟩ :=
    (H.isConnected_iff_forall_cut_adjTensor_pos hm hV hU).mp hConn {v₀} ⟨v₀, rfl⟩ hI_univ
  have hmem₀ : Set.range t₀ ∈ E(H) := by
    rw [adjTensor_apply] at ht₀_pos
    by_contra hnot
    simp [hnot] at ht₀_pos
  have hAt₀_pos : 0 < A t₀ := by
    simp [A, weightedAdjTensor_apply, hmem₀, hw _ hmem₀]
  have hterm_pos : 0 < A t₀ * ∏ j : Fin m, u (t₀ j) :=
    mul_pos hAt₀_pos (Finset.prod_pos fun j _ ↦ hu_pos (t₀ j))
  have hterm_le : A t₀ * ∏ j : Fin m, u (t₀ j) ≤ A.eval u := by
    rw [Hypermatrix.eval_def]
    exact Finset.single_le_sum
      (fun t _ ↦ mul_nonneg (hNonneg t) (Finset.prod_nonneg fun j _ ↦ (hu_pos (t j)).le))
      (Finset.mem_univ t₀)
  have hlam_pos : 0 < A.eval c := lt_of_lt_of_le (lt_of_lt_of_le hterm_pos hterm_le) (hmax hu_sph)
  exact ⟨A.eval c, c, hlam_pos, hc_sph.1, hz2⟩

/-- `H`-Eigenvector Centrality (HEC) of an `m`-uniform hypergraph `H` with edge weight `w`:
`(lam, c)` is an H-eigenpair of `H.weightedAdjTensor m w`. -/
def IsHEC (m : ℕ) (H : Hypergraph V) (w : Set V → ℝ) (lam : ℝ) (c : V → ℝ) : Prop :=
  (weightedAdjTensor m H w).IsEigenvector lam c

/-- Definitional unfolding of `Hypergraph.IsHEC`. -/
theorem isHEC_def (m : ℕ) (H : Hypergraph V) (w : Set V → ℝ) (lam : ℝ) (c : V → ℝ) :
    IsHEC m H w lam c = (weightedAdjTensor m H w).IsEigenvector lam c := rfl

@[simp, grind =]
theorem isHEC_iff (m : ℕ) (H : Hypergraph V) (w : Set V → ℝ) (lam : ℝ) (c : V → ℝ) :
    IsHEC m H w lam c ↔ (weightedAdjTensor m H w).IsEigenvector lam c := Iff.rfl

/-- Perron–Frobenius existence and uniqueness of the positive `ℓₘ`-normalized HEC vector of a
strongly connected positively weighted `m`-uniform hypergraph (`2 ≤ m`, `V(H) = Set.univ`). -/
theorem existsUnique_pos_hec_unitSphere [Nonempty V] {m : ℕ} (hm : 2 ≤ m) {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hU : H.IsUniform m) (hConn : H.IsConnected) {w : Set V → ℝ}
    (hw : ∀ e ∈ E(H), 0 < w e) :
    ∃! c : V → ℝ, c ∈ Hypermatrix.unitSphereNonneg m V ∧ c ∈ Hypermatrix.posOrthant V ∧
      ∃ lam : ℝ, IsHEC m H w lam c := by
  have hSym := isSymmetric_weightedAdjTensor m H w
  have hNonneg := isNonneg_weightedAdjTensor m H fun e he ↦ (hw e he).le
  have hIrr := (isConnected_iff_isWeaklyIrreducible_weightedAdjTensor hm hV hU hw).mp hConn
  exact Hypermatrix.existsUnique_isEigenvector_unitSphereNonneg_posOrthant hm hSym hNonneg hIrr

/-- Perron–Frobenius existence and uniqueness of the positive `ℓ₁`-normalized HEC vector of a
strongly connected positively weighted `m`-uniform hypergraph (`2 ≤ m`, `V(H) = Set.univ`). -/
theorem existsUnique_pos_hec_l1 [Nonempty V] {m : ℕ} (hm : 2 ≤ m) {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hU : H.IsUniform m) (hConn : H.IsConnected) {w : Set V → ℝ}
    (hw : ∀ e ∈ E(H), 0 < w e) :
    ∃! c : V → ℝ, (∀ i, 0 < c i) ∧ (∑ i : V, c i = 1) ∧ ∃ lam : ℝ, IsHEC m H w lam c := by
  have hSym := isSymmetric_weightedAdjTensor m H w
  have hNonneg := isNonneg_weightedAdjTensor m H fun e he ↦ (hw e he).le
  have hIrr := (isConnected_iff_isWeaklyIrreducible_weightedAdjTensor hm hV hU hw).mp hConn
  set A := weightedAdjTensor m H w
  set u := Hypermatrix.principalEigenvector hm A
  have hu_pos : u ∈ Hypermatrix.posOrthant V :=
    Hypermatrix.principalEigenvector_mem_posOrthant hm hNonneg hIrr
  have hu_eig : A.IsEigenvector A.spectralRadius u :=
    Hypermatrix.isEigenvector_principalEigenvector hm hSym hNonneg
  have hS_pos : 0 < ∑ i : V, u i := Finset.sum_pos (fun i _ ↦ hu_pos i) Finset.univ_nonempty
  set u₁ : V → ℝ := (∑ i : V, u i)⁻¹ • u
  refine ⟨u₁, ⟨fun i ↦ mul_pos (inv_pos.mpr hS_pos) (hu_pos i), ?_, A.spectralRadius, ?_⟩, ?_⟩
  · simp only [u₁, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hS_pos.ne']
  · exact hu_eig.smul (by omega) (inv_ne_zero hS_pos.ne')
  · rintro c ⟨hc_pos, hc_sum, lam, heig⟩
    obtain ⟨t, ht_pos, hct⟩ :=
      Hypermatrix.exists_pos_smul_eq_of_isEigenvector_of_mem_posOrthant hm hNonneg hIrr
        hc_pos hu_pos heig hu_eig
    have ht_eq : t = (∑ i : V, u i)⁻¹ := by
      have h1 : t * ∑ i : V, u i = 1 := by
        simpa [hct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] using hc_sum
      exact eq_inv_of_mul_eq_one_left h1
    rw [hct, ht_eq]

end Centralities

end Hypergraph

end Papers.arxiv_2310_20335
