module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iswar Mahato, M. Rajesh Kannan, "Extremal
   problems for the eccentricity matrices of complements of trees", arXiv:2301.01708 (v1),
   https://arxiv.org/abs/2301.01708. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linter.Style
import PaperLib.Combinatorics.DistanceSpectrum.Barbell
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Eccentricity Matrices, Equitable Partitions, and End-Star Path Trees

This module formalizes the foundational definitions, equitable quotient-matrix spectrum theory,
and canonical end-star path tree families from Sections 1 and 2 of Iswar Mahato and M. Rajesh
Kannan, *Extremal problems for the eccentricity matrices of complements of trees*
(`arXiv:2301.01708v1`), under standard Lean axioms:

1. **Eccentricity matrix and spectral invariants**: `eccMatrix`, ordered real Hermitian
   eigenvalues `eccEigenvalues`, `eccSpectrumMultiset`, `eccMultiplicity`, `eccSpectralRadius`
   ($\xi_1(G)$), `eccSecondEigenvalue` ($\xi_2(G)$), `eccLeastEigenvalue` ($\xi_n(G)$),
   `eccEnergy` ($E_{\mathcal{E}}(G)$), and `adjSecondEigenvalue` ($\lambda_2(G)$), together with
   symmetry, nonnegativity, trace-zero, and graph-isomorphism invariance properties.
2. **Equitable partitions and quotient matrix spectra**: block-average `quotientMatrix`,
   `IsEquitableMatrixPartition`, bridges to `Matrix.IsEquitablePartition`, and characteristic
   polynomial divisibility and root/spectrum containment.
3. **Canonical end-star path trees**: `EndStarVertex` and `endStarTree d a b` unifying
   $T_{n,3}^{a,b}$ (`treeT3`) and $D_{n,d}^{a,b}$ / $T_{n,d}^{a,b}$ (`treeD`), proving tree
   structure, exact diameters, symmetry and path isomorphisms, and the complete isomorphism
   classification and parameter uniqueness of finite trees of diameter $3$.

## Main declarations

- **Eccentricity matrix & spectral invariants**: `iso_eccent_eq`, `iso_ediam_eq`, `iso_diam_eq`,
  `eccMatrix`, `eccEigenvalues`, `eccSpectrumMultiset`, `eccMultiplicity`, `eccSpectralRadius`,
  `eccSecondEigenvalue`, `eccLeastEigenvalue`, `eccEnergy`, `adjSecondEigenvalue`.
- **Equitable partitions**: `quotientMatrix`, `IsEquitableMatrixPartition`,
  `IsEquitableMatrixPartition.isEquitablePartition`, `isEquitableMatrixPartition_of_rowSum`,
  `IsEquitableMatrixPartition.charpoly_dvd`, `IsEquitableMatrixPartition.roots_charpoly_le`,
  `IsEquitableMatrixPartition.isRoot_charpoly`, `IsEquitableMatrixPartition.spectrum_subset`.
- **End-star trees**: `EndStarVertex`, `endStarTree`, `treeT3`, `treeD`, `canonicalStarGraph`,
  `isTree_endStarTree`, `dist_pathGraph`, `diam_pathGraph`, `diam_endStarTree`,
  `endStarTreeSymmIso`, `endStarTreeZeroZeroIsoPathGraph`, `diam_eq_three_iff_exists_iso_treeT3`,
  `endStarTree_three_param_unique`.

## Source correspondence

- Section 1 (`24-12-22.tex`, lines 51–77): `eccMatrix`, `eccEigenvalues`, `eccSpectrumMultiset`,
  `eccMultiplicity`, `eccSpectralRadius`, `eccSecondEigenvalue`, `eccLeastEigenvalue`, `eccEnergy`,
  `adjSecondEigenvalue`.
- Section 2 equitable partitions (Definition 2.1 and Theorem 2.1, `24-12-22.tex`, lines 83–96):
  `quotientMatrix`, `IsEquitableMatrixPartition`, `IsEquitableMatrixPartition.charpoly_dvd`,
  `IsEquitableMatrixPartition.roots_charpoly_le`, `IsEquitableMatrixPartition.isRoot_charpoly`,
  `IsEquitableMatrixPartition.spectrum_subset`.
- Section 2 tree families (Figures 1–3, line 112): `EndStarVertex`, `endStarTree`, `treeT3`,
  `treeD`, `canonicalStarGraph`, `isTree_endStarTree`, `diam_endStarTree`,
  `diam_eq_three_iff_exists_iso_treeT3`, `endStarTree_three_param_unique`.
-/

public section

open SimpleGraph Polynomial
open scoped Matrix

namespace Papers.arxiv_2301_01708

/-! ### 1. Eccentricity Matrix and Spectral Invariants -/

section EccentricityMatrix

/-- Graph isomorphisms preserve vertex eccentricities. -/
theorem iso_eccent_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (u : V) : H.eccent (φ u) = G.eccent u := by
  rw [eccent, eccent, ← φ.toEquiv.iSup_comp]
  exact iSup_congr fun v ↦ φ.edist_eq u v

/-- Graph isomorphisms preserve extended diameter. -/
theorem iso_ediam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : H.ediam = G.ediam := by
  rw [ediam, ediam, ← φ.toEquiv.iSup_comp]
  exact iSup_congr fun u ↦ iso_eccent_eq φ u

/-- Graph isomorphisms preserve graph diameter. -/
theorem iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : H.diam = G.diam := by
  rw [diam, diam, iso_ediam_eq φ]

/-- The **eccentricity matrix** $\mathcal{E}(G)$ of a simple graph `G`, whose `(u, v)`-entry equals
`(G.dist u v : ℝ)` when `u` and `v` are at finite distance equal to
`min (G.eccent u) (G.eccent v)`, and `0` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def eccMatrix {V : Type*} (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    if G.edist u v ≠ ⊤ ∧ G.edist u v = min (G.eccent u) (G.eccent v) then (G.dist u v : ℝ) else 0

/-- Definitional unfolding of `eccMatrix`. -/
theorem eccMatrix_def {V : Type*} (G : SimpleGraph V) :
    eccMatrix G =
      Matrix.of fun u v ↦
        if G.edist u v ≠ ⊤ ∧ G.edist u v = min (G.eccent u) (G.eccent v) then (G.dist u v : ℝ)
        else 0 := by
  rfl

/-- Entrywise evaluation of `eccMatrix`. -/
@[simp, grind =]
theorem eccMatrix_apply {V : Type*} (G : SimpleGraph V) (u v : V) :
    eccMatrix G u v =
      if G.edist u v ≠ ⊤ ∧ G.edist u v = min (G.eccent u) (G.eccent v) then (G.dist u v : ℝ)
      else 0 := by
  rfl

/-- Diagonal entries of `eccMatrix` vanish. -/
@[grind =]
theorem eccMatrix_apply_self {V : Type*} (G : SimpleGraph V) (u : V) :
    eccMatrix G u u = 0 := by
  rw [eccMatrix_apply]
  split_ifs <;> simp

/-- For a connected simple graph `G`, `eccMatrix G u v` equals `(G.dist u v : ℝ)` whenever
`G.edist u v = min (G.eccent u) (G.eccent v)` and `0` otherwise. -/
theorem eccMatrix_apply_of_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (u v : V) :
    eccMatrix G u v =
      if G.edist u v = min (G.eccent u) (G.eccent v) then (G.dist u v : ℝ) else 0 := by
  have hne : G.edist u v ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hG u v)
  simp [eccMatrix_apply, hne]

/-- All entries of `eccMatrix G` are nonnegative. -/
theorem eccMatrix_nonneg {V : Type*} (G : SimpleGraph V) (u v : V) : 0 ≤ eccMatrix G u v := by
  rw [eccMatrix_apply]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- The eccentricity matrix of any simple graph is symmetric. -/
theorem isSymm_eccMatrix {V : Type*} (G : SimpleGraph V) : (eccMatrix G).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, eccMatrix_apply, edist_comm, min_comm, dist_comm]

/-- The eccentricity matrix of any simple graph is real Hermitian. -/
theorem isHermitian_eccMatrix {V : Type*} (G : SimpleGraph V) : (eccMatrix G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_eccMatrix G)

/-- Reindexing `eccMatrix G` along a graph isomorphism `φ : G ≃g H` yields `eccMatrix H`. -/
theorem reindex_eccMatrix {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    Matrix.reindex φ.toEquiv φ.toEquiv (eccMatrix G) = eccMatrix H := by
  ext u v
  change eccMatrix G (φ.symm u) (φ.symm v) = eccMatrix H u v
  rw [eccMatrix_apply, eccMatrix_apply]
  have he : G.edist (φ.symm u) (φ.symm v) = H.edist u v := by simp
  have hd : G.dist (φ.symm u) (φ.symm v) = H.dist u v := by simp
  have hu : G.eccent (φ.symm u) = H.eccent u := by
    simpa using (iso_eccent_eq φ (φ.symm u)).symm
  have hv : G.eccent (φ.symm v) = H.eccent v := by
    simpa using (iso_eccent_eq φ (φ.symm v)).symm
  rw [he, hd, hu, hv]

/-- Isomorphic finite simple graphs have identical monic eccentricity characteristic polynomials. -/
theorem charpoly_eccMatrix_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    (eccMatrix G).charpoly = (eccMatrix H).charpoly := by
  rw [← reindex_eccMatrix φ, Matrix.charpoly_reindex]

end EccentricityMatrix

section EccentricitySpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ordered real $\mathcal{E}$-eigenvalues $\xi_1(G) \ge \xi_2(G) \ge \dots \ge \xi_n(G)$ of a
finite simple graph `G`, indexed by `Fin (Fintype.card V)`. -/
@[nolint defsWithUnderscore]
noncomputable def eccEigenvalues (G : SimpleGraph V) : Fin (Fintype.card V) → ℝ :=
  (isHermitian_eccMatrix G).eigenvalues₀

/-- Definitional unfolding of `eccEigenvalues`. -/
theorem eccEigenvalues_def (G : SimpleGraph V) :
    eccEigenvalues G = (isHermitian_eccMatrix G).eigenvalues₀ := by
  rfl

/-- The $\mathcal{E}$-eigenvalue tuple `eccEigenvalues G` is antitone (nonincreasing). -/
theorem eccEigenvalues_antitone (G : SimpleGraph V) : Antitone (eccEigenvalues G) :=
  (isHermitian_eccMatrix G).eigenvalues₀_antitone

/-- The multiset of roots of `(eccMatrix G).charpoly` equals the multiset of entries of
`eccEigenvalues G`. -/
theorem roots_charpoly_eccMatrix (G : SimpleGraph V) :
    (eccMatrix G).charpoly.roots = Finset.univ.val.map (eccEigenvalues G) := by
  simpa [eccEigenvalues_def] using (isHermitian_eccMatrix G).roots_charpoly_eq_eigenvalues₀

/-- Monic linear factorization of `(eccMatrix G).charpoly` over `ℝ`. -/
theorem charpoly_eccMatrix_eq_prod (G : SimpleGraph V) :
    (eccMatrix G).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (eccEigenvalues G i)) := by
  rw [(isHermitian_eccMatrix G).charpoly_eq]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl

/-- The sum of all $\mathcal{E}$-eigenvalues of a finite simple graph vanishes. -/
theorem sum_eccEigenvalues_eq_zero (G : SimpleGraph V) :
    ∑ i : Fin (Fintype.card V), eccEigenvalues G i = 0 := by
  have hsum :
      ∑ i : Fin (Fintype.card V), eccEigenvalues G i =
        ∑ v : V, (isHermitian_eccMatrix G).eigenvalues v :=
    (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl).symm
  have htr : (eccMatrix G).trace = 0 := by simp [Matrix.trace]
  rw [hsum]
  simpa [htr] using (isHermitian_eccMatrix G).trace_eq_sum_eigenvalues.symm

/-- Uniqueness criterion for `eccEigenvalues G`: any antitone tuple whose multiset of values matches
`(eccMatrix G).charpoly.roots` equals `eccEigenvalues G`. -/
theorem eccEigenvalues_eq_of_antitone_of_roots_eq {G : SimpleGraph V}
    {f : Fin (Fintype.card V) → ℝ} (hf : Antitone f)
    (hroots : (eccMatrix G).charpoly.roots = Finset.univ.val.map f) :
    eccEigenvalues G = f := by
  have hsort := (isHermitian_eccMatrix G).sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn] at hsort
  have hcomp : (RCLike.re (K := ℝ)) ∘ f = f := rfl
  rw [hcomp, Multiset.coe_sort, List.mergeSort_of_pairwise (by
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hf.sortedGE_ofFn)] at hsort
  exact List.ofFn_inj.mp hsort.symm

/-- Graph isomorphisms preserve the ordered $\mathcal{E}$-eigenvalue tuple up to `finCongr`. -/
theorem eccEigenvalues_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    eccEigenvalues G = eccEigenvalues H ∘ finCongr (Fintype.card_congr φ.toEquiv) := by
  have hlist : List.ofFn (eccEigenvalues G) = List.ofFn (eccEigenvalues H) := by
    rw [eccEigenvalues_def, eccEigenvalues_def,
      ← (isHermitian_eccMatrix G).sort_roots_charpoly_eq_eigenvalues₀,
      ← (isHermitian_eccMatrix H).sort_roots_charpoly_eq_eigenvalues₀,
      charpoly_eccMatrix_iso φ]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr φ.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (eccEigenvalues H) (Fin.ext rfl))

/-- The $\mathcal{E}$-spectrum multiset $\mathrm{Spec}_{\mathcal{E}}(G)$ of a finite simple graph
`G`, defined as the root multiset of `(eccMatrix G).charpoly`. -/
@[nolint defsWithUnderscore]
noncomputable def eccSpectrumMultiset (G : SimpleGraph V) : Multiset ℝ :=
  (eccMatrix G).charpoly.roots

/-- Definitional unfolding of `eccSpectrumMultiset`. -/
theorem eccSpectrumMultiset_def (G : SimpleGraph V) :
    eccSpectrumMultiset G = (eccMatrix G).charpoly.roots := by
  rfl

/-- `eccSpectrumMultiset G` equals `Finset.univ.val.map (eccEigenvalues G)`. -/
theorem eccSpectrumMultiset_eq_map_eccEigenvalues (G : SimpleGraph V) :
    eccSpectrumMultiset G = Finset.univ.val.map (eccEigenvalues G) :=
  roots_charpoly_eccMatrix G

/-- The cardinality of `eccSpectrumMultiset G` equals `Fintype.card V`. -/
@[simp, grind =]
theorem card_eccSpectrumMultiset (G : SimpleGraph V) :
    (eccSpectrumMultiset G).card = Fintype.card V := by
  rw [eccSpectrumMultiset_eq_map_eccEigenvalues, Multiset.card_map]
  simp

/-- Graph isomorphisms preserve `eccSpectrumMultiset`. -/
theorem eccSpectrumMultiset_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    eccSpectrumMultiset G = eccSpectrumMultiset H := by
  rw [eccSpectrumMultiset_def, eccSpectrumMultiset_def, charpoly_eccMatrix_iso φ]

/-- The algebraic multiplicity of `ξ : ℝ` as an $\mathcal{E}$-eigenvalue of `G`. -/
@[nolint defsWithUnderscore]
noncomputable def eccMultiplicity (G : SimpleGraph V) (ξ : ℝ) : ℕ :=
  (eccSpectrumMultiset G).count ξ

/-- Definitional unfolding of `eccMultiplicity`. -/
theorem eccMultiplicity_def (G : SimpleGraph V) (ξ : ℝ) :
    eccMultiplicity G ξ = (eccSpectrumMultiset G).count ξ := by
  rfl

/-- `eccMultiplicity G ξ` counts indices `i` with `eccEigenvalues G i = ξ`. -/
theorem eccMultiplicity_eq_card_filter_eccEigenvalues (G : SimpleGraph V) (ξ : ℝ) :
    eccMultiplicity G ξ = (Finset.univ.filter fun i ↦ eccEigenvalues G i = ξ).card := by
  rw [eccMultiplicity_def, eccSpectrumMultiset_eq_map_eccEigenvalues, Multiset.count_map]
  simpa [Finset.card_def, Finset.filter_val] using
    congrArg Multiset.card (Multiset.filter_congr (p := fun i ↦ ξ = eccEigenvalues G i)
      (q := fun i ↦ eccEigenvalues G i = ξ) fun _ _ ↦ eq_comm)

/-- Graph isomorphisms preserve $\mathcal{E}$-eigenvalue multiplicities. -/
theorem eccMultiplicity_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (ξ : ℝ) :
    eccMultiplicity G ξ = eccMultiplicity H ξ := by
  rw [eccMultiplicity_def, eccMultiplicity_def, eccSpectrumMultiset_iso φ]

/-- The **$\mathcal{E}$-spectral radius** $\xi_1(G)$ of a nonempty finite simple graph `G`, defined
as its largest $\mathcal{E}$-eigenvalue `eccEigenvalues G ⟨0, Fintype.card_pos⟩`. -/
@[nolint defsWithUnderscore]
noncomputable def eccSpectralRadius [Nonempty V] (G : SimpleGraph V) : ℝ :=
  eccEigenvalues G ⟨0, Fintype.card_pos⟩

/-- Definitional unfolding of `eccSpectralRadius`. -/
theorem eccSpectralRadius_def [Nonempty V] (G : SimpleGraph V) :
    eccSpectralRadius G = eccEigenvalues G ⟨0, Fintype.card_pos⟩ := by
  rfl

/-- `eccSpectralRadius G` equals `(eccMatrix G).realSpectralRadius` via Perron–Frobenius theory for
nonnegative symmetric matrices. -/
theorem eccSpectralRadius_eq_realSpectralRadius [Nonempty V] (G : SimpleGraph V) :
    eccSpectralRadius G = (eccMatrix G).realSpectralRadius := by
  rw [(isSymm_eccMatrix G).realSpectralRadius_eq_maxEigenvalue_of_nonneg (eccMatrix_nonneg G),
    (isSymm_eccMatrix G).maxEigenvalue_eq_eigenvalues₀_zero, eccSpectralRadius_def,
    eccEigenvalues_def]

/-- The $\mathcal{E}$-spectral radius of a nonempty finite simple graph is nonnegative. -/
theorem eccSpectralRadius_nonneg [Nonempty V] (G : SimpleGraph V) : 0 ≤ eccSpectralRadius G := by
  rw [eccSpectralRadius_eq_realSpectralRadius]
  exact (eccMatrix G).realSpectralRadius_nonneg

/-- Every $\mathcal{E}$-eigenvalue of `G` has absolute value at most `eccSpectralRadius G`. -/
theorem abs_eccEigenvalues_le_eccSpectralRadius [Nonempty V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) :
    |eccEigenvalues G i| ≤ eccSpectralRadius G := by
  rw [eccSpectralRadius_eq_realSpectralRadius, eccEigenvalues_def,
    ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq (isHermitian_eccMatrix G)]
  exact (isSymm_eccMatrix G).abs_eigenvalue_le_realSpectralRadius _

/-- Graph isomorphisms preserve `eccSpectralRadius`. -/
theorem eccSpectralRadius_iso {W : Type*} [Fintype W] [DecidableEq W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    eccSpectralRadius G = eccSpectralRadius H := by
  rw [eccSpectralRadius_def, eccSpectralRadius_def, eccEigenvalues_iso φ]
  rfl

/-- The **second largest $\mathcal{E}$-eigenvalue** $\xi_2(G)$ of a nontrivial finite simple graph
`G`. -/
@[nolint defsWithUnderscore]
noncomputable def eccSecondEigenvalue [Nontrivial V] (G : SimpleGraph V) : ℝ :=
  eccEigenvalues G ⟨1, Fintype.one_lt_card⟩

/-- Definitional unfolding of `eccSecondEigenvalue`. -/
theorem eccSecondEigenvalue_def [Nontrivial V] (G : SimpleGraph V) :
    eccSecondEigenvalue G = eccEigenvalues G ⟨1, Fintype.one_lt_card⟩ := by
  rfl

/-- `eccSecondEigenvalue G ≤ eccSpectralRadius G`. -/
theorem eccSecondEigenvalue_le_eccSpectralRadius [Nontrivial V] (G : SimpleGraph V) :
    eccSecondEigenvalue G ≤ eccSpectralRadius G :=
  eccEigenvalues_antitone G (Fin.zero_le _)

/-- Graph isomorphisms preserve `eccSecondEigenvalue`. -/
theorem eccSecondEigenvalue_iso {W : Type*} [Fintype W] [DecidableEq W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    eccSecondEigenvalue G = eccSecondEigenvalue H := by
  rw [eccSecondEigenvalue_def, eccSecondEigenvalue_def, eccEigenvalues_iso φ]
  rfl

/-- The **least $\mathcal{E}$-eigenvalue** $\xi_n(G)$ of a nonempty finite simple graph `G`. -/
@[nolint defsWithUnderscore]
noncomputable def eccLeastEigenvalue [Nonempty V] (G : SimpleGraph V) : ℝ :=
  eccEigenvalues G ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Definitional unfolding of `eccLeastEigenvalue`. -/
theorem eccLeastEigenvalue_def [Nonempty V] (G : SimpleGraph V) :
    eccLeastEigenvalue G =
      eccEigenvalues G ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rfl

/-- `eccLeastEigenvalue G` equals `eccEigenvalues G (Fin.rev 0)`. -/
theorem eccLeastEigenvalue_eq_rev_zero [Nonempty V] (G : SimpleGraph V) :
    eccLeastEigenvalue G = eccEigenvalues G (Fin.rev ⟨0, Fintype.card_pos⟩) := by
  rw [eccLeastEigenvalue_def]
  exact congrArg (eccEigenvalues G) (Fin.ext (by simp [Fin.rev]))

/-- `eccLeastEigenvalue G` is bounded below by `-eccSpectralRadius G`. -/
theorem neg_eccSpectralRadius_le_eccLeastEigenvalue [Nonempty V] (G : SimpleGraph V) :
    -eccSpectralRadius G ≤ eccLeastEigenvalue G :=
  neg_le.mp ((neg_le_abs _).trans (abs_eccEigenvalues_le_eccSpectralRadius G _))

/-- Graph isomorphisms preserve `eccLeastEigenvalue`. -/
theorem eccLeastEigenvalue_iso {W : Type*} [Fintype W] [DecidableEq W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    eccLeastEigenvalue G = eccLeastEigenvalue H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  rw [eccLeastEigenvalue_def, eccLeastEigenvalue_def, eccEigenvalues_iso φ, Function.comp_apply]
  exact congrArg (eccEigenvalues H) (Fin.ext (by simp [hcard]))

/-- The **eccentricity energy** ($\mathcal{E}$-energy) $E_{\mathcal{E}}(G) = \sum_{i=1}^n |\xi_i|$
of a finite simple graph `G`. -/
@[nolint defsWithUnderscore]
noncomputable def eccEnergy (G : SimpleGraph V) : ℝ :=
  ∑ i : Fin (Fintype.card V), |eccEigenvalues G i|

/-- Definitional unfolding of `eccEnergy`. -/
theorem eccEnergy_def (G : SimpleGraph V) :
    eccEnergy G = ∑ i : Fin (Fintype.card V), |eccEigenvalues G i| := by
  rfl

/-- The $\mathcal{E}$-energy of any finite simple graph is nonnegative. -/
theorem eccEnergy_nonneg (G : SimpleGraph V) : 0 ≤ eccEnergy G :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `eccEnergy G` equals the sum of absolute values over `(eccMatrix G).charpoly.roots`. -/
theorem eccEnergy_eq_sum_abs_roots (G : SimpleGraph V) :
    eccEnergy G = (((eccMatrix G).charpoly.roots).map abs).sum := by
  rw [roots_charpoly_eccMatrix, Multiset.map_map, eccEnergy_def]
  rfl

/-- `eccEnergy G` equals the sum of absolute values over `eccSpectrumMultiset G`. -/
theorem eccEnergy_eq_sum_abs_eccSpectrumMultiset (G : SimpleGraph V) :
    eccEnergy G = ((eccSpectrumMultiset G).map abs).sum :=
  eccEnergy_eq_sum_abs_roots G

/-- Graph isomorphisms preserve `eccEnergy`. -/
theorem eccEnergy_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    eccEnergy G = eccEnergy H := by
  rw [eccEnergy_eq_sum_abs_eccSpectrumMultiset, eccEnergy_eq_sum_abs_eccSpectrumMultiset,
    eccSpectrumMultiset_iso φ]

/-- The **second largest adjacency eigenvalue** $\lambda_2(G)$ of a nontrivial finite simple graph
`G`. -/
@[nolint defsWithUnderscore]
noncomputable def adjSecondEigenvalue [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.adjEigenvalues ⟨1, Fintype.one_lt_card⟩

/-- Definitional unfolding of `adjSecondEigenvalue`. -/
theorem adjSecondEigenvalue_def [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    adjSecondEigenvalue G = G.adjEigenvalues ⟨1, Fintype.one_lt_card⟩ := by
  rfl

/-- Graph isomorphisms preserve `adjSecondEigenvalue`. -/
theorem adjSecondEigenvalue_iso {W : Type*} [Fintype W] [DecidableEq W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    adjSecondEigenvalue G = adjSecondEigenvalue H := by
  rw [adjSecondEigenvalue_def, adjSecondEigenvalue_def, φ.adjEigenvalues_eq]
  rfl

end EccentricitySpectrum

/-! ### 2. Equitable Partition and Quotient Matrix Spectrum -/

section EquitablePartition

/-- The **quotient matrix** $Q = (q_{ij})$ of a real matrix `A : Matrix V V ℝ` with respect to a
partition `π : V → K`, whose `(i, j)`-entry is the average row sum of the `(i, j)`-block of `A`. -/
@[nolint defsWithUnderscore]
noncomputable def quotientMatrix {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (A : Matrix V V ℝ) : Matrix K K ℝ :=
  Matrix.of fun i j ↦
    ((Finset.univ.filter fun u : V ↦ π u = i).card : ℝ)⁻¹ *
      ∑ u ∈ Finset.univ.filter (fun u : V ↦ π u = i),
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), A u v

/-- Definitional unfolding of `quotientMatrix`. -/
theorem quotientMatrix_def {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (A : Matrix V V ℝ) :
    quotientMatrix π A =
      Matrix.of fun i j ↦
        ((Finset.univ.filter fun u : V ↦ π u = i).card : ℝ)⁻¹ *
          ∑ u ∈ Finset.univ.filter (fun u : V ↦ π u = i),
            ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), A u v := by
  rfl

/-- Entrywise evaluation of `quotientMatrix`. -/
@[simp, grind =]
theorem quotientMatrix_apply {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (A : Matrix V V ℝ) (i j : K) :
    quotientMatrix π A i j =
      ((Finset.univ.filter fun u : V ↦ π u = i).card : ℝ)⁻¹ *
        ∑ u ∈ Finset.univ.filter (fun u : V ↦ π u = i),
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), A u v := by
  rfl

/-- A partition `π : V → K` is an **equitable matrix partition** of `A : Matrix V V ℝ` if every
cell `π⁻¹ {i}` is nonempty (`Function.Surjective π`) and every block `A_{ij}` has constant row
sums across `u ∈ π⁻¹ {i}`. -/
@[nolint defsWithUnderscore]
def IsEquitableMatrixPartition {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (A : Matrix V V ℝ) : Prop :=
  Function.Surjective π ∧
    ∀ (i j : K) (u₁ u₂ : V), π u₁ = i → π u₂ = i →
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), A u₁ v =
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), A u₂ v

/-- Definitional unfolding of `IsEquitableMatrixPartition`. -/
theorem isEquitableMatrixPartition_def {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (A : Matrix V V ℝ) :
    IsEquitableMatrixPartition π A ↔
      Function.Surjective π ∧
        ∀ (i j : K) (u₁ u₂ : V), π u₁ = i → π u₂ = i →
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), A u₁ v =
            ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), A u₂ v :=
  Iff.rfl

@[simp, grind =]
theorem isEquitableMatrixPartition_iff {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (A : Matrix V V ℝ) :
    IsEquitableMatrixPartition π A ↔
      Function.Surjective π ∧
        ∀ (i j : K) (u₁ u₂ : V), π u₁ = i → π u₂ = i →
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), A u₁ v =
            ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), A u₂ v :=
  Iff.rfl

/-- An equitable matrix partition is surjective (all partition cells are nonempty). -/
theorem IsEquitableMatrixPartition.surjective {V K : Type*} [Fintype V] [DecidableEq K]
    {π : V → K} {A : Matrix V V ℝ} (h : IsEquitableMatrixPartition π A) :
    Function.Surjective π :=
  h.1

/-- An equitable matrix partition satisfies `Matrix.IsEquitablePartition π (quotientMatrix π A) A`.
-/
theorem IsEquitableMatrixPartition.isEquitablePartition {V K : Type*} [Fintype V] [DecidableEq K]
    {π : V → K} {A : Matrix V V ℝ} (h : IsEquitableMatrixPartition π A) :
    Matrix.IsEquitablePartition π (quotientMatrix π A) A := by
  intro u₀ j
  set S := Finset.univ.filter fun u : V ↦ π u = π u₀
  have hu₀ : u₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, rfl⟩
  have hcard : (S.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨u₀, hu₀⟩).ne'
  have hsum :
      ∑ u ∈ S, ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), A u v =
        (S.card : ℝ) * ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), A u₀ v := by
    rw [Finset.sum_congr rfl fun u hu ↦ h.2 (π u₀) j u u₀ (Finset.mem_filter.mp hu).2 rfl,
      Finset.sum_const, nsmul_eq_mul]
  rw [quotientMatrix_apply, hsum, inv_mul_cancel_left₀ hcard]

/-- If `π` is surjective and `Matrix.IsEquitablePartition π M A` holds for `M : Matrix K K ℝ`,
then `IsEquitableMatrixPartition π A` holds and `quotientMatrix π A = M`. -/
theorem isEquitableMatrixPartition_of_rowSum {V K : Type*} [Fintype V] [DecidableEq K]
    {π : V → K} (hπ : Function.Surjective π) {M : Matrix K K ℝ} {A : Matrix V V ℝ}
    (hM : Matrix.IsEquitablePartition π M A) :
    IsEquitableMatrixPartition π A ∧ quotientMatrix π A = M := by
  refine ⟨⟨hπ, fun i j u₁ u₂ hu₁ hu₂ ↦ by rw [hM u₁ j, hM u₂ j, hu₁, hu₂]⟩, ?_⟩
  ext i j
  obtain ⟨u₀, hu₀⟩ := hπ i
  set S := Finset.univ.filter fun u : V ↦ π u = i
  have hmem : u₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀⟩
  have hcard : (S.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨u₀, hmem⟩).ne'
  have hsum :
      ∑ u ∈ S, ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), A u v =
        (S.card : ℝ) * M i j := by
    rw [Finset.sum_congr rfl fun u hu ↦ by rw [hM u j, (Finset.mem_filter.mp hu).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [quotientMatrix_apply, hsum, inv_mul_cancel_left₀ hcard]

/-- **Quotient matrix characteristic polynomial divisibility**: for any square real matrix `A` and
equitable partition `π`, `(quotientMatrix π A).charpoly` divides `A.charpoly`. -/
theorem IsEquitableMatrixPartition.charpoly_dvd {V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] {π : V → K} {A : Matrix V V ℝ}
    (h : IsEquitableMatrixPartition π A) :
    (quotientMatrix π A).charpoly ∣ A.charpoly :=
  h.isEquitablePartition.charpoly_dvd h.surjective

/-- Multiset containment of real characteristic roots of `quotientMatrix π A` in those of `A`
(counting algebraic multiplicities). -/
theorem IsEquitableMatrixPartition.roots_charpoly_le {V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] {π : V → K} {A : Matrix V V ℝ}
    (h : IsEquitableMatrixPartition π A) :
    (quotientMatrix π A).charpoly.roots ≤ A.charpoly.roots :=
  h.isEquitablePartition.roots_charpoly_le h.surjective

/-- Every real eigenvalue (characteristic root) of `quotientMatrix π A` is an eigenvalue of `A`. -/
theorem IsEquitableMatrixPartition.isRoot_charpoly {V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] {π : V → K} {A : Matrix V V ℝ}
    (h : IsEquitableMatrixPartition π A) (μ : ℝ)
    (hμ : Polynomial.IsRoot (quotientMatrix π A).charpoly μ) :
    Polynomial.IsRoot A.charpoly μ :=
  h.isEquitablePartition.isRoot_charpoly h.surjective hμ

/-- Complex characteristic-root spectrum containment for an equitable quotient matrix of any real
square matrix `A`. -/
theorem IsEquitableMatrixPartition.isRoot_charpoly_complex {V K : Type*} [Fintype V]
    [DecidableEq V] [Fintype K] [DecidableEq K] {π : V → K} {A : Matrix V V ℝ}
    (h : IsEquitableMatrixPartition π A) (μ : ℂ)
    (hμ : Polynomial.IsRoot ((quotientMatrix π A).map Complex.ofRealHom).charpoly μ) :
    Polynomial.IsRoot (A.map Complex.ofRealHom).charpoly μ := by
  obtain ⟨q, hq⟩ := h.charpoly_dvd
  have hmap := congrArg (Polynomial.map Complex.ofRealHom) hq
  rw [Polynomial.map_mul, ← Matrix.charpoly_map, ← Matrix.charpoly_map] at hmap
  rw [Polynomial.IsRoot.def, hmap, Polynomial.eval_mul, hμ.eq_zero, zero_mul]

/-- Spectrum inclusion `spectrum ℝ (quotientMatrix π A) ⊆ spectrum ℝ A` for an equitable matrix
partition. -/
theorem IsEquitableMatrixPartition.spectrum_subset {V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] {π : V → K} {A : Matrix V V ℝ}
    (h : IsEquitableMatrixPartition π A) :
    spectrum ℝ (quotientMatrix π A) ⊆ spectrum ℝ A := by
  intro μ hμ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ ⊢
  exact h.isRoot_charpoly μ hμ

end EquitablePartition

/-! ### 3. Canonical End-Star Path Trees $T_{n,3}^{a,b}$ and $D_{n,d}^{a,b}$ -/

section EndStarTrees

/-- Canonical star graph $K_{1, k}$ on `Option (Fin k)` (`k + 1` vertices) centered at `none`,
re-exporting `SimpleGraph.starGraph (none : Option (Fin k))`. -/
@[nolint defsWithUnderscore]
abbrev canonicalStarGraph (k : ℕ) : SimpleGraph (Option (Fin k)) :=
  SimpleGraph.starGraph (none : Option (Fin k))

/-- Definitional unfolding of `canonicalStarGraph`. -/
theorem canonicalStarGraph_def (k : ℕ) :
    canonicalStarGraph k = SimpleGraph.starGraph (none : Option (Fin k)) :=
  rfl

/-- Vertex type of the canonical end-star path tree `endStarTree d a b`, consisting of `d + 1`
spine vertices `v₀, …, v_d`, `a` left pendant leaves attached to `v_{min 1 d}`, and `b` right
pendant leaves attached to `v_{d - 1}`. -/
inductive EndStarVertex (d a b : ℕ) : Type
  | spine (i : Fin (d + 1))
  | leftLeaf (j : Fin a)
  | rightLeaf (k : Fin b)
  deriving DecidableEq, Fintype

attribute [nolint defsWithUnderscore] EndStarVertex.proxyType EndStarVertex.proxyTypeEquiv
  instDecidableEqEndStarVertex.decEq instDecidableEqEndStarVertex instFintypeEndStarVertex

/-- Equivalence between `EndStarVertex d a b` and `Fin (d + 1) ⊕ Fin a ⊕ Fin b`. -/
@[expose, nolint defsWithUnderscore] def endStarVertexEquivSum (d a b : ℕ) :
    EndStarVertex d a b ≃ Fin (d + 1) ⊕ Fin a ⊕ Fin b where
  toFun
    | .spine i => .inl i
    | .leftLeaf j => .inr (.inl j)
    | .rightLeaf k => .inr (.inr k)
  invFun
    | .inl i => .spine i
    | .inr (.inl j) => .leftLeaf j
    | .inr (.inr k) => .rightLeaf k
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with i | (j | k) <;> rfl

/-- The number of vertices in `EndStarVertex d a b` is `d + 1 + a + b`. -/
@[simp, grind =]
theorem card_endStarVertex (d a b : ℕ) :
    Fintype.card (EndStarVertex d a b) = d + 1 + a + b := by
  rw [Fintype.card_congr (endStarVertexEquivSum d a b)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

instance instNonemptyEndStarVertex (d a b : ℕ) : Nonempty (EndStarVertex d a b) :=
  ⟨.spine ⟨0, Nat.succ_pos d⟩⟩

instance instNontrivialEndStarVertex (d a b : ℕ) [NeZero d] :
    Nontrivial (EndStarVertex d a b) :=
  ⟨.spine ⟨0, Nat.succ_pos d⟩, .spine ⟨d, Nat.lt_succ_self d⟩,
    fun h ↦ NeZero.ne d (Fin.mk.inj (EndStarVertex.spine.inj h)).symm⟩

/-- The canonical end-star path tree obtained from the path `P_{d + 1} = v₀ v₁ … v_d` by attaching
`a` pendant vertices to `v_{min 1 d}` and `b` pendant vertices to `v_{d - 1}`. -/
@[expose, nolint defsWithUnderscore]
def endStarTree (d a b : ℕ) : SimpleGraph (EndStarVertex d a b) where
  Adj u v :=
    match u, v with
    | .spine i₁, .spine i₂ => (pathGraph (d + 1)).Adj i₁ i₂
    | .leftLeaf _, .spine i => i = ⟨min 1 d, by omega⟩
    | .spine i, .leftLeaf _ => i = ⟨min 1 d, by omega⟩
    | .rightLeaf _, .spine i => i = ⟨d - 1, by omega⟩
    | .spine i, .rightLeaf _ => i = ⟨d - 1, by omega⟩
    | .leftLeaf _, .leftLeaf _ => False
    | .leftLeaf _, .rightLeaf _ => False
    | .rightLeaf _, .leftLeaf _ => False
    | .rightLeaf _, .rightLeaf _ => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | spine i => exact (pathGraph (d + 1)).loopless.irrefl i h
    | leftLeaf _ => exact h
    | rightLeaf _ => exact h⟩

/-- Decidable adjacency instance for `endStarTree d a b`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelEndStarTreeAdj (d a b : ℕ) :
    DecidableRel (endStarTree d a b).Adj
  | .spine i₁, .spine i₂ => inferInstanceAs (Decidable ((pathGraph (d + 1)).Adj i₁ i₂))
  | .leftLeaf _, .spine i => inferInstanceAs (Decidable (i = ⟨min 1 d, _⟩))
  | .spine i, .leftLeaf _ => inferInstanceAs (Decidable (i = ⟨min 1 d, _⟩))
  | .rightLeaf _, .spine i => inferInstanceAs (Decidable (i = ⟨d - 1, _⟩))
  | .spine i, .rightLeaf _ => inferInstanceAs (Decidable (i = ⟨d - 1, _⟩))
  | .leftLeaf _, .leftLeaf _ => isFalse not_false
  | .leftLeaf _, .rightLeaf _ => isFalse not_false
  | .rightLeaf _, .leftLeaf _ => isFalse not_false
  | .rightLeaf _, .rightLeaf _ => isFalse not_false

@[simp, grind =]
theorem endStarTree_adj_spine_spine {d a b : ℕ} (i₁ i₂ : Fin (d + 1)) :
    (endStarTree d a b).Adj (.spine i₁) (.spine i₂) ↔ (pathGraph (d + 1)).Adj i₁ i₂ :=
  Iff.rfl

@[simp, grind =]
theorem endStarTree_adj_leftLeaf_spine {d a b : ℕ} (j : Fin a) (i : Fin (d + 1)) :
    (endStarTree d a b).Adj (.leftLeaf j) (.spine i) ↔ i = ⟨min 1 d, by omega⟩ :=
  Iff.rfl

@[simp, grind =]
theorem endStarTree_adj_spine_leftLeaf {d a b : ℕ} (i : Fin (d + 1)) (j : Fin a) :
    (endStarTree d a b).Adj (.spine i) (.leftLeaf j) ↔ i = ⟨min 1 d, by omega⟩ :=
  Iff.rfl

@[simp, grind =]
theorem endStarTree_adj_rightLeaf_spine {d a b : ℕ} (k : Fin b) (i : Fin (d + 1)) :
    (endStarTree d a b).Adj (.rightLeaf k) (.spine i) ↔ i = ⟨d - 1, by omega⟩ :=
  Iff.rfl

@[simp, grind =]
theorem endStarTree_adj_spine_rightLeaf {d a b : ℕ} (i : Fin (d + 1)) (k : Fin b) :
    (endStarTree d a b).Adj (.spine i) (.rightLeaf k) ↔ i = ⟨d - 1, by omega⟩ :=
  Iff.rfl

@[simp]
theorem not_endStarTree_adj_leftLeaf_leftLeaf {d a b : ℕ} (j₁ j₂ : Fin a) :
    ¬ (endStarTree d a b).Adj (.leftLeaf j₁) (.leftLeaf j₂) :=
  not_false

@[simp]
theorem not_endStarTree_adj_leftLeaf_rightLeaf {d a b : ℕ} (j : Fin a) (k : Fin b) :
    ¬ (endStarTree d a b).Adj (.leftLeaf j) (.rightLeaf k) :=
  not_false

@[simp]
theorem not_endStarTree_adj_rightLeaf_leftLeaf {d a b : ℕ} (k : Fin b) (j : Fin a) :
    ¬ (endStarTree d a b).Adj (.rightLeaf k) (.leftLeaf j) :=
  not_false

@[simp]
theorem not_endStarTree_adj_rightLeaf_rightLeaf {d a b : ℕ} (k₁ k₂ : Fin b) :
    ¬ (endStarTree d a b).Adj (.rightLeaf k₁) (.rightLeaf k₂) :=
  not_false

/-- The diameter-$3$ tree $T_{n,3}^{a,b}$ (`n = a + b + 4`) obtained from $P_4$ by attaching `a`
pendant vertices to $v_1$ and `b` pendant vertices to $v_2$. -/
@[nolint defsWithUnderscore]
abbrev treeT3 (a b : ℕ) : SimpleGraph (EndStarVertex 3 a b) :=
  endStarTree 3 a b

/-- Definitional unfolding of `treeT3`. -/
theorem treeT3_def (a b : ℕ) : treeT3 a b = endStarTree 3 a b :=
  rfl

/-- The tree $D_{n,d}^{a,b}$ / $T_{n,d}^{a,b}$ (`n = d + 1 + a + b`) obtained from $P_{d + 1}$ by
attaching `a` pendant vertices to $v_{\min(1, d)}$ and `b` pendant vertices to $v_{d - 1}$. -/
@[nolint defsWithUnderscore]
abbrev treeD (d a b : ℕ) : SimpleGraph (EndStarVertex d a b) :=
  endStarTree d a b

/-- Definitional unfolding of `treeD`. -/
theorem treeD_def (d a b : ℕ) : treeD d a b = endStarTree d a b :=
  rfl

/-- With zero pendant leaves on both ends, `endStarTree d 0 0` is isomorphic to `pathGraph (d + 1)`.
-/
@[expose, nolint defsWithUnderscore]
def endStarTreeZeroZeroIsoPathGraph (d : ℕ) :
    endStarTree d 0 0 ≃g pathGraph (d + 1) where
  toFun
    | .spine i => i
    | .leftLeaf j => Fin.elim0 j
    | .rightLeaf k => Fin.elim0 k
  invFun i := .spine i
  left_inv x := by
    cases x with
    | spine _ => rfl
    | leftLeaf j => exact Fin.elim0 j
    | rightLeaf k => exact Fin.elim0 k
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    cases u with
    | spine i₁ =>
      cases v with
      | spine i₂ => rfl
      | leftLeaf j => exact Fin.elim0 j
      | rightLeaf k => exact Fin.elim0 k
    | leftLeaf j => exact Fin.elim0 j
    | rightLeaf k => exact Fin.elim0 k

/-- Reversing the spine and swapping left and right leaf sets yields a graph isomorphism
`endStarTree d a b ≃g endStarTree d b a` whenever `2 ≤ d`. -/
@[expose, nolint defsWithUnderscore]
def endStarTreeSymmIso {d : ℕ} (hd : 2 ≤ d) (a b : ℕ) :
    endStarTree d a b ≃g endStarTree d b a where
  toFun
    | .spine i => .spine i.rev
    | .leftLeaf j => .rightLeaf j
    | .rightLeaf k => .leftLeaf k
  invFun
    | .spine i => .spine i.rev
    | .leftLeaf k => .rightLeaf k
    | .rightLeaf j => .leftLeaf j
  left_inv x := by cases x <;> simp
  right_inv y := by cases y <;> simp
  map_rel_iff' {u v} := by
    cases u <;> cases v <;>
      simp only [Equiv.coe_fn_mk, endStarTree_adj_spine_spine, endStarTree_adj_leftLeaf_spine,
        endStarTree_adj_spine_leftLeaf, endStarTree_adj_rightLeaf_spine,
        endStarTree_adj_spine_rightLeaf, not_endStarTree_adj_leftLeaf_leftLeaf,
        not_endStarTree_adj_leftLeaf_rightLeaf, not_endStarTree_adj_rightLeaf_leftLeaf,
        not_endStarTree_adj_rightLeaf_rightLeaf, pathGraph_adj, Fin.ext_iff, Fin.val_rev]
    all_goals omega

private def endStarTreeSuccLeftIsoBridgeJoin (d a b : ℕ) :
    endStarTree d (a + 1) b ≃g
      SimpleGraph.bridgeJoin (endStarTree d a b) (⊥ : SimpleGraph Unit)
        (.spine ⟨min 1 d, by omega⟩) () where
  toFun
    | .spine i => .inl (.spine i)
    | .leftLeaf j =>
      if h : j.1 < a then .inl (.leftLeaf ⟨j.1, h⟩) else .inr ()
    | .rightLeaf k => .inl (.rightLeaf k)
  invFun
    | .inl (.spine i) => .spine i
    | .inl (.leftLeaf j) => .leftLeaf ⟨j.1, by omega⟩
    | .inl (.rightLeaf k) => .rightLeaf k
    | .inr () => .leftLeaf ⟨a, Nat.lt_succ_self a⟩
  left_inv x := by
    cases x with
    | spine _ => rfl
    | leftLeaf j =>
      by_cases hj : j.1 < a
      · simp [hj]
      · have hjlt := j.2
        have hja : j = ⟨a, Nat.lt_succ_self a⟩ := by
          ext; dsimp; omega
        subst hja
        simp
    | rightLeaf _ => rfl
  right_inv y := by
    rcases y with (i | j | k) | ⟨⟩
    · rfl
    · simp [j.2]
    · rfl
    · simp
  map_rel_iff' {u v} := by
    cases u <;> cases v
    · simp
    · rename_i i j
      by_cases hj : j.1 < a <;> simp [hj]
    · simp
    · rename_i j i
      by_cases hj : j.1 < a <;> simp [hj]
    · rename_i j₁ j₂
      by_cases h1 : j₁.1 < a <;> by_cases h2 : j₂.1 < a <;> simp [h1, h2]
    · rename_i j k
      by_cases hj : j.1 < a <;> simp [hj]
    · simp
    · rename_i k j
      by_cases hj : j.1 < a <;> simp [hj]
    · simp

private def endStarTreeSuccRightIsoBridgeJoin (d a b : ℕ) :
    endStarTree d a (b + 1) ≃g
      SimpleGraph.bridgeJoin (endStarTree d a b) (⊥ : SimpleGraph Unit)
        (.spine ⟨d - 1, by omega⟩) () where
  toFun
    | .spine i => .inl (.spine i)
    | .leftLeaf j => .inl (.leftLeaf j)
    | .rightLeaf k =>
      if h : k.1 < b then .inl (.rightLeaf ⟨k.1, h⟩) else .inr ()
  invFun
    | .inl (.spine i) => .spine i
    | .inl (.leftLeaf j) => .leftLeaf j
    | .inl (.rightLeaf k) => .rightLeaf ⟨k.1, by omega⟩
    | .inr () => .rightLeaf ⟨b, Nat.lt_succ_self b⟩
  left_inv x := by
    cases x with
    | spine _ => rfl
    | leftLeaf _ => rfl
    | rightLeaf k =>
      by_cases hk : k.1 < b
      · simp [hk]
      · have hklt := k.2
        have hkb : k = ⟨b, Nat.lt_succ_self b⟩ := by
          ext; dsimp; omega
        subst hkb
        simp
  right_inv y := by
    rcases y with (i | j | k) | ⟨⟩
    · rfl
    · rfl
    · simp [k.2]
    · simp
  map_rel_iff' {u v} := by
    cases u <;> cases v
    · simp
    · simp
    · rename_i i k
      by_cases hk : k.1 < b <;> simp [hk]
    · simp
    · simp
    · rename_i j k
      by_cases hk : k.1 < b <;> simp [hk]
    · rename_i k i
      by_cases hk : k.1 < b <;> simp [hk]
    · rename_i k j
      by_cases hk : k.1 < b <;> simp [hk]
    · rename_i k₁ k₂
      by_cases h1 : k₁.1 < b <;> by_cases h2 : k₂.1 < b <;> simp [h1, h2]

/-- For all `d, a, b : ℕ`, `endStarTree d a b` is a tree. -/
theorem isTree_endStarTree (d a b : ℕ) : (endStarTree d a b).IsTree := by
  have hunit : (⊥ : SimpleGraph Unit).IsTree := IsTree.of_subsingleton
  have ha : ∀ n : ℕ, (endStarTree d n 0).IsTree := by
    intro n
    induction n with
    | zero => exact (endStarTreeZeroZeroIsoPathGraph d).isTree_iff.mpr (isTree_pathGraph_add_one d)
    | succ n ih =>
      exact (endStarTreeSuccLeftIsoBridgeJoin d n 0).isTree_iff.mpr
        (SimpleGraph.bridgeJoin_isTree ih hunit _ ())
  induction b with
  | zero => exact ha a
  | succ b ih =>
    exact (endStarTreeSuccRightIsoBridgeJoin d a b).isTree_iff.mpr
      (SimpleGraph.bridgeJoin_isTree ih hunit _ ())

/-- `endStarTree d a b` is connected for all `d, a, b : ℕ`. -/
theorem connected_endStarTree (d a b : ℕ) : (endStarTree d a b).Connected :=
  (isTree_endStarTree d a b).connected

private lemma pathGraph_walk_add (n i : ℕ) :
    ∀ (k : ℕ) (hk : i + k < n),
      ∃ w : (pathGraph n).Walk ⟨i, by omega⟩ ⟨i + k, hk⟩, w.length = k
  | 0, _ => ⟨Walk.nil, rfl⟩
  | k + 1, hk => by
    obtain ⟨w, hw⟩ := pathGraph_walk_add n i k (by omega)
    have hadj : (pathGraph n).Adj ⟨i + k, by omega⟩ ⟨i + (k + 1), hk⟩ :=
      pathGraph_adj.mpr (Or.inl (Nat.add_assoc i k 1).symm)
    exact ⟨w.concat hadj, by rw [Walk.length_concat, hw]⟩

private lemma pathGraph_natAbs_le_walk_length {n : ℕ} {u v : Fin n} (w : (pathGraph n).Walk u v) :
    ((u : ℤ) - (v : ℤ)).natAbs ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab q ih =>
    rw [pathGraph_adj] at hab
    rw [Walk.length_cons]
    omega

/-- Exact vertex distance in `pathGraph n`. -/
theorem dist_pathGraph {n : ℕ} (u v : Fin n) :
    (pathGraph n).dist u v = ((u : ℤ) - (v : ℤ)).natAbs := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le u.1) u.2
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (Nat.ne_of_gt hn)
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist u v
  have hlo := hw ▸ pathGraph_natAbs_le_walk_length w
  have hhi : (pathGraph n).dist u v ≤ ((u : ℤ) - (v : ℤ)).natAbs := by
    rcases le_total u.1 v.1 with huv | hvu
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le huv
      obtain ⟨q, hq⟩ := pathGraph_walk_add n u.1 k (hk ▸ v.2)
      have hd := SimpleGraph.dist_le (q.copy (Fin.ext rfl) (Fin.ext hk.symm))
      rw [Walk.length_copy, hq] at hd
      have hsub : ((u.1 : ℤ) - (v.1 : ℤ)).natAbs = k := by omega
      exact hsub ▸ hd
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hvu
      obtain ⟨q, hq⟩ := pathGraph_walk_add n v.1 k (hk ▸ u.2)
      have hd := SimpleGraph.dist_le (q.reverse.copy (Fin.ext hk.symm) (Fin.ext rfl))
      rw [Walk.length_copy, Walk.length_reverse, hq] at hd
      have hsub : ((u.1 : ℤ) - (v.1 : ℤ)).natAbs = k := by omega
      exact hsub ▸ hd
  omega

/-- The diameter of `pathGraph n` equals `n - 1` for every `n : ℕ`. -/
theorem diam_pathGraph (n : ℕ) : (pathGraph n).diam = n - 1 := by
  rcases n with _ | _ | m
  · exact diam_eq_zero_of_not_connected (by simp)
  · have : Subsingleton (Fin 1) := inferInstance
    rw [diam, ediam_eq_zero_of_subsingleton, ENat.toNat_zero]
  · change (pathGraph (m + 2)).diam = m + 1
    have hconn : (pathGraph (m + 2)).Connected := connected_pathGraph_add_one (m + 1)
    have hle : (pathGraph (m + 2)).diam ≤ m + 1 := by
      have hc := hconn.diam_le_card_sub_one
      rw [Fintype.card_fin] at hc
      omega
    have hed : (pathGraph (m + 2)).ediam ≠ ⊤ :=
      (pathGraph (m + 2)).connected_iff_ediam_ne_top.mp hconn
    have hge : m + 1 ≤ (pathGraph (m + 2)).diam := by
      let u0 : Fin (m + 2) := ⟨0, by omega⟩
      let ulast : Fin (m + 2) := ⟨m + 1, by omega⟩
      have hd := dist_le_diam hed (u := u0) (v := ulast)
      rw [dist_pathGraph] at hd
      have hu0 : (u0 : ℕ) = 0 := rfl
      have hulast : (ulast : ℕ) = m + 1 := rfl
      rw [hu0, hulast] at hd
      omega
    omega

private def endStarProjHom {d : ℕ} (hd : 2 ≤ d) (a b : ℕ) :
    endStarTree d a b →g pathGraph (d + 1) where
  toFun
    | .spine i => i
    | .leftLeaf _ => ⟨0, Nat.succ_pos d⟩
    | .rightLeaf _ => ⟨d, Nat.lt_succ_self d⟩
  map_rel' {u v} h := by
    cases u <;> cases v <;>
      simp only [endStarTree_adj_spine_spine, endStarTree_adj_leftLeaf_spine,
        endStarTree_adj_spine_leftLeaf, endStarTree_adj_rightLeaf_spine,
        endStarTree_adj_spine_rightLeaf, not_endStarTree_adj_leftLeaf_leftLeaf,
        not_endStarTree_adj_leftLeaf_rightLeaf, not_endStarTree_adj_rightLeaf_leftLeaf,
        not_endStarTree_adj_rightLeaf_rightLeaf, pathGraph_adj, Fin.ext_iff] at h ⊢
    all_goals omega

private def endStarSpineHom (d a b : ℕ) : pathGraph (d + 1) →g endStarTree d a b where
  toFun i := .spine i
  map_rel' h := h

private lemma endStarTree_dist_spine_spine {d : ℕ} (hd : 2 ≤ d) (a b : ℕ)
    (i₁ i₂ : Fin (d + 1)) :
    (endStarTree d a b).dist (.spine i₁) (.spine i₂) = ((i₁ : ℤ) - (i₂ : ℤ)).natAbs := by
  have h1 := (endStarProjHom hd a b).dist_le (connected_endStarTree d a b (.spine i₁) (.spine i₂))
  have h2 := (endStarSpineHom d a b).dist_le (connected_pathGraph_add_one d i₁ i₂)
  change (pathGraph (d + 1)).dist i₁ i₂ ≤ (endStarTree d a b).dist (.spine i₁) (.spine i₂) at h1
  change (endStarTree d a b).dist (.spine i₁) (.spine i₂) ≤ (pathGraph (d + 1)).dist i₁ i₂ at h2
  have h_eq : (endStarTree d a b).dist (.spine i₁) (.spine i₂) = (pathGraph (d + 1)).dist i₁ i₂ :=
    le_antisymm h2 h1
  rw [h_eq, dist_pathGraph]

/-- Whenever `2 ≤ d`, the diameter of `endStarTree d a b` equals `d`. -/
theorem diam_endStarTree {d : ℕ} (hd : 2 ≤ d) (a b : ℕ) :
    (endStarTree d a b).diam = d := by
  have hconn : (endStarTree d a b).Connected := connected_endStarTree d a b
  have hed : (endStarTree d a b).ediam ≠ ⊤ :=
    (endStarTree d a b).connected_iff_ediam_ne_top.mp hconn
  have hge : d ≤ (endStarTree d a b).diam := by
    let u0 : Fin (d + 1) := ⟨0, by omega⟩
    let ud : Fin (d + 1) := ⟨d, by omega⟩
    have h0d := dist_le_diam hed (u := EndStarVertex.spine u0) (v := .spine ud)
    rw [endStarTree_dist_spine_spine hd a b] at h0d
    have hu0 : (u0 : ℕ) = 0 := rfl
    have hud : (ud : ℕ) = d := rfl
    rw [hu0, hud] at h0d
    omega
  have hle : (endStarTree d a b).diam ≤ d := by
    obtain ⟨u, v, huv⟩ := (endStarTree d a b).exists_dist_eq_diam
    rw [← huv]
    let s₁ : Fin (d + 1) := ⟨min 1 d, by omega⟩
    let s₂ : Fin (d + 1) := ⟨d - 1, by omega⟩
    have hs₁ : (s₁ : ℕ) = 1 := Nat.min_eq_left (by omega)
    have hs₂ : (s₂ : ℕ) = d - 1 := rfl
    have hadj_s1_left : ∀ j : Fin a, (endStarTree d a b).Adj (.spine s₁) (.leftLeaf j) :=
      fun _ ↦ rfl
    have hadj_left_s1 : ∀ j : Fin a, (endStarTree d a b).Adj (.leftLeaf j) (.spine s₁) :=
      fun _ ↦ rfl
    have hadj_s2_right : ∀ k : Fin b, (endStarTree d a b).Adj (.spine s₂) (.rightLeaf k) :=
      fun _ ↦ rfl
    have hadj_right_s2 : ∀ k : Fin b, (endStarTree d a b).Adj (.rightLeaf k) (.spine s₂) :=
      fun _ ↦ rfl
    cases u with
    | spine i₁ =>
      cases v with
      | spine i₂ =>
        rw [endStarTree_dist_spine_spine hd a b]
        have := i₁.2; have := i₂.2; omega
      | leftLeaf j =>
        by_cases hi0 : (i₁ : ℕ) = 0
        · have hstep1 : (endStarTree d a b).Adj (.spine i₁) (.spine s₁) := by
            rw [endStarTree_adj_spine_spine, pathGraph_adj, hi0, hs₁]; left; rfl
          exact (SimpleGraph.dist_le
            (Walk.cons hstep1 (Walk.cons (hadj_s1_left j) Walk.nil))).trans hd
        · have htri := (hconn (.spine i₁) (.spine s₁)).dist_triangle_left (.leftLeaf j)
          have hadj : (endStarTree d a b).dist (.spine s₁) (.leftLeaf j) ≤ 1 :=
            SimpleGraph.dist_le (Walk.cons (hadj_s1_left j) Walk.nil)
          rw [endStarTree_dist_spine_spine hd a b, hs₁] at htri
          have := i₁.2; omega
      | rightLeaf k =>
        by_cases hid : (i₁ : ℕ) = d
        · have hstep1 : (endStarTree d a b).Adj (.spine i₁) (.spine s₂) := by
            rw [endStarTree_adj_spine_spine, pathGraph_adj, hid, hs₂]; right; omega
          exact (SimpleGraph.dist_le
            (Walk.cons hstep1 (Walk.cons (hadj_s2_right k) Walk.nil))).trans hd
        · have htri := (hconn (.spine i₁) (.spine s₂)).dist_triangle_left (.rightLeaf k)
          have hadj : (endStarTree d a b).dist (.spine s₂) (.rightLeaf k) ≤ 1 :=
            SimpleGraph.dist_le (Walk.cons (hadj_s2_right k) Walk.nil)
          rw [endStarTree_dist_spine_spine hd a b, hs₂] at htri
          have := i₁.2; omega
    | leftLeaf j₁ =>
      cases v with
      | spine i₂ =>
        rw [(endStarTree d a b).dist_comm]
        by_cases hi0 : (i₂ : ℕ) = 0
        · have hstep1 : (endStarTree d a b).Adj (.spine i₂) (.spine s₁) := by
            rw [endStarTree_adj_spine_spine, pathGraph_adj, hi0, hs₁]; left; rfl
          exact (SimpleGraph.dist_le
            (Walk.cons hstep1 (Walk.cons (hadj_s1_left j₁) Walk.nil))).trans hd
        · have htri := (hconn (.spine i₂) (.spine s₁)).dist_triangle_left (.leftLeaf j₁)
          have hadj : (endStarTree d a b).dist (.spine s₁) (.leftLeaf j₁) ≤ 1 :=
            SimpleGraph.dist_le (Walk.cons (hadj_s1_left j₁) Walk.nil)
          rw [endStarTree_dist_spine_spine hd a b, hs₁] at htri
          have := i₂.2; omega
      | leftLeaf j₂ =>
        by_cases hj : j₁ = j₂
        · subst hj; simp
        · exact (SimpleGraph.dist_le
            (Walk.cons (hadj_left_s1 j₁) (Walk.cons (hadj_s1_left j₂) Walk.nil))).trans hd
      | rightLeaf k₂ =>
        have htri1 := (hconn (.leftLeaf j₁) (.spine s₁)).dist_triangle_left (.rightLeaf k₂)
        have htri2 := (hconn (.spine s₁) (.spine s₂)).dist_triangle_left (.rightLeaf k₂)
        have hadj1 : (endStarTree d a b).dist (.leftLeaf j₁) (.spine s₁) ≤ 1 :=
          SimpleGraph.dist_le (Walk.cons (hadj_left_s1 j₁) Walk.nil)
        have hadj2 : (endStarTree d a b).dist (.spine s₂) (.rightLeaf k₂) ≤ 1 :=
          SimpleGraph.dist_le (Walk.cons (hadj_s2_right k₂) Walk.nil)
        rw [endStarTree_dist_spine_spine hd a b, hs₁, hs₂] at htri2
        omega
    | rightLeaf k₁ =>
      cases v with
      | spine i₂ =>
        rw [(endStarTree d a b).dist_comm]
        by_cases hid : (i₂ : ℕ) = d
        · have hstep1 : (endStarTree d a b).Adj (.spine i₂) (.spine s₂) := by
            rw [endStarTree_adj_spine_spine, pathGraph_adj, hid, hs₂]; right; omega
          exact (SimpleGraph.dist_le
            (Walk.cons hstep1 (Walk.cons (hadj_s2_right k₁) Walk.nil))).trans hd
        · have htri := (hconn (.spine i₂) (.spine s₂)).dist_triangle_left (.rightLeaf k₁)
          have hadj : (endStarTree d a b).dist (.spine s₂) (.rightLeaf k₁) ≤ 1 :=
            SimpleGraph.dist_le (Walk.cons (hadj_s2_right k₁) Walk.nil)
          rw [endStarTree_dist_spine_spine hd a b, hs₂] at htri
          have := i₂.2; omega
      | leftLeaf j₂ =>
        rw [(endStarTree d a b).dist_comm]
        have htri1 := (hconn (.leftLeaf j₂) (.spine s₁)).dist_triangle_left (.rightLeaf k₁)
        have htri2 := (hconn (.spine s₁) (.spine s₂)).dist_triangle_left (.rightLeaf k₁)
        have hadj1 : (endStarTree d a b).dist (.leftLeaf j₂) (.spine s₁) ≤ 1 :=
          SimpleGraph.dist_le (Walk.cons (hadj_left_s1 j₂) Walk.nil)
        have hadj2 : (endStarTree d a b).dist (.spine s₂) (.rightLeaf k₁) ≤ 1 :=
          SimpleGraph.dist_le (Walk.cons (hadj_s2_right k₁) Walk.nil)
        rw [endStarTree_dist_spine_spine hd a b, hs₁, hs₂] at htri2
        omega
      | rightLeaf k₂ =>
        by_cases hk : k₁ = k₂
        · subst hk; simp
        · exact (SimpleGraph.dist_le
            (Walk.cons (hadj_right_s2 k₁) (Walk.cons (hadj_s2_right k₂) Walk.nil))).trans hd
  omega

private lemma degree_endStarTree_three_spine_zero (a b : ℕ) :
    (endStarTree 3 a b).degree (.spine 0) = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨.spine 1, by simp [pathGraph_adj], fun w hw ↦ ?_⟩
  cases w with
  | spine i => fin_cases i <;> simp_all [pathGraph_adj]
  | leftLeaf _ => simp at hw
  | rightLeaf _ => simp at hw

private lemma degree_endStarTree_three_spine_three (a b : ℕ) :
    (endStarTree 3 a b).degree (.spine 3) = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨.spine 2, by simp [pathGraph_adj], fun w hw ↦ ?_⟩
  cases w with
  | spine i => fin_cases i <;> simp_all [pathGraph_adj]
  | leftLeaf _ => simp at hw
  | rightLeaf _ => simp at hw

private lemma degree_endStarTree_three_leftLeaf (a b : ℕ) (j : Fin a) :
    (endStarTree 3 a b).degree (.leftLeaf j) = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨.spine 1, by simp, fun w hw ↦ ?_⟩
  cases w <;> simp_all

private lemma degree_endStarTree_three_rightLeaf (a b : ℕ) (k : Fin b) :
    (endStarTree 3 a b).degree (.rightLeaf k) = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨.spine 2, by simp, fun w hw ↦ ?_⟩
  cases w <;> simp_all

private lemma degree_endStarTree_three_spine_one (a b : ℕ) :
    (endStarTree 3 a b).degree (.spine 1) = a + 2 := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (endStarTree 3 a b).neighborFinset (.spine 1) =
      insert (.spine 0) (insert (.spine 2) (Finset.univ.image EndStarVertex.leftLeaf)) := by
    ext w
    cases w with
    | spine i => fin_cases i <;> simp [pathGraph_adj]
    | leftLeaf j => simp
    | rightLeaf k => simp
  rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun _ _ h ↦ EndStarVertex.leftLeaf.inj h), Finset.card_fin]

private lemma degree_endStarTree_three_spine_two (a b : ℕ) :
    (endStarTree 3 a b).degree (.spine 2) = b + 2 := by
  let hiso := endStarTreeSymmIso (by decide : 2 ≤ 3) a b
  have hdeg := hiso.degree_eq (.spine 2)
  have himg : hiso (.spine 2) = .spine 1 :=
    congrArg EndStarVertex.spine (Fin.ext (by simp [Fin.rev]))
  rw [himg, degree_endStarTree_three_spine_one] at hdeg
  exact hdeg.symm

/-- **Uniqueness of parameters for $T_{n,3}^{a,b}$**: if `a₁ ≤ b₁`, `a₂ ≤ b₂`, and
`endStarTree 3 a₁ b₁` is isomorphic to `endStarTree 3 a₂ b₂`, then `a₁ = a₂ ∧ b₁ = b₂`. -/
theorem endStarTree_three_param_unique {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (hiso : Nonempty (endStarTree 3 a₁ b₁ ≃g endStarTree 3 a₂ b₂)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨φ⟩ := hiso
  have hcard := Fintype.card_congr φ.toEquiv
  simp only [card_endStarVertex] at hcard
  have hdeg := φ.degree_eq (.spine 1)
  rw [degree_endStarTree_three_spine_one] at hdeg
  generalize hw : φ (.spine 1) = w at hdeg
  cases w with
  | spine i =>
    fin_cases i <;> dsimp at hdeg
    · change (endStarTree 3 a₂ b₂).degree (.spine 0) = a₁ + 2 at hdeg
      rw [degree_endStarTree_three_spine_zero] at hdeg; omega
    · change (endStarTree 3 a₂ b₂).degree (.spine 1) = a₁ + 2 at hdeg
      rw [degree_endStarTree_three_spine_one] at hdeg; omega
    · change (endStarTree 3 a₂ b₂).degree (.spine 2) = a₁ + 2 at hdeg
      rw [degree_endStarTree_three_spine_two] at hdeg; omega
    · change (endStarTree 3 a₂ b₂).degree (.spine 3) = a₁ + 2 at hdeg
      rw [degree_endStarTree_three_spine_three] at hdeg; omega
  | leftLeaf j =>
    rw [degree_endStarTree_three_leftLeaf] at hdeg; omega
  | rightLeaf k =>
    rw [degree_endStarTree_three_rightLeaf] at hdeg; omega

private lemma isTree_dist_four_of_chain {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x₀ x₁ x₂ x₃ x₄ : V} (h01 : T.Adj x₀ x₁) (h12 : T.Adj x₁ x₂) (h23 : T.Adj x₂ x₃)
    (h34 : T.Adj x₃ x₄) (h02 : x₀ ≠ x₂) (h13 : x₁ ≠ x₃) (h24 : x₂ ≠ x₄) :
    T.dist x₀ x₄ = 4 := by
  let w : T.Walk x₀ x₄ :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 Walk.nil)))
  have hchain : List.IsChain (· ≠ ·) w.edges := by
    simp only [w, Walk.edges_cons, Walk.edges_nil, List.isChain_cons_cons, List.isChain_singleton,
      and_true, ne_eq, Sym2.eq_iff]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ h01.ne h1.1) h02,
      fun h ↦ h.elim (fun h1 ↦ h12.ne h1.1) h13,
      fun h ↦ h.elim (fun h1 ↦ h23.ne h1.1) h24⟩
  have hpath : w.IsPath := (hT.isAcyclic.isPath_iff_isChain w).mpr hchain
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist x₀ x₄
  have hq_path : q.IsPath := q.isPath_of_length_eq_dist hq
  have heq : q = w := (hT.existsUnique_path x₀ x₄).unique hq_path hpath
  rw [← hq, heq]
  rfl

private lemma isTree_diam_three_structure {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hdiam : T.diam = 3) :
    ∃ a b : ℕ, a ≤ b ∧ a + b + 4 = Fintype.card V ∧ Nonempty (T ≃g endStarTree 3 a b) := by
  classical
  have : Nonempty V := hT.connected.nonempty
  have hed : T.ediam ≠ ⊤ := T.connected_iff_ediam_ne_top.mp hT.connected
  obtain ⟨v₀, v₃, p, hp_len, hp_path⟩ := hT.connected.exists_walk_length_eq_diam
  rw [hdiam] at hp_len
  let v₁ : V := p.getVert 1
  let v₂ : V := p.getVert 2
  have hv₀ : p.getVert 0 = v₀ := Walk.getVert_zero p
  have hv₃ : p.getVert 3 = v₃ := by rw [← hp_len, Walk.getVert_length]
  have hadj01 : T.Adj v₀ v₁ := by simpa [hv₀, v₁] using p.adj_getVert_succ (by omega : 0 < p.length)
  have hadj12 : T.Adj v₁ v₂ := by simpa [v₁, v₂] using p.adj_getVert_succ (by omega : 1 < p.length)
  have hadj23 : T.Adj v₂ v₃ := by simpa [v₂, hv₃] using p.adj_getVert_succ (by omega : 2 < p.length)
  have hnodup := hp_path.support_nodup
  have hne_idx : ∀ i j : ℕ, i ≤ 3 → j ≤ 3 → i ≠ j → p.getVert i ≠ p.getVert j := by
    intro i j hi hj hij heq
    have hi' : i < p.support.length := by rw [Walk.length_support, hp_len]; omega
    have hj' : j < p.support.length := by rw [Walk.length_support, hp_len]; omega
    have hget : p.support[i] = p.support[j] := by
      simpa [Walk.support_getElem_eq_getVert] using heq
    exact hij ((List.Nodup.getElem_inj_iff hnodup).mp hget)
  have h01_ne : v₀ ≠ v₁ := by simpa [hv₀, v₁] using hne_idx 0 1 (by omega) (by omega) (by omega)
  have h02_ne : v₀ ≠ v₂ := by simpa [hv₀, v₂] using hne_idx 0 2 (by omega) (by omega) (by omega)
  have h03_ne : v₀ ≠ v₃ := by simpa [hv₀, hv₃] using hne_idx 0 3 (by omega) (by omega) (by omega)
  have h12_ne : v₁ ≠ v₂ := by simpa [v₁, v₂] using hne_idx 1 2 (by omega) (by omega) (by omega)
  have h13_ne : v₁ ≠ v₃ := by simpa [v₁, hv₃] using hne_idx 1 3 (by omega) (by omega) (by omega)
  have h23_ne : v₂ ≠ v₃ := by simpa [v₂, hv₃] using hne_idx 2 3 (by omega) (by omega) (by omega)
  have hv₀_leaf : ∀ x : V, T.Adj x v₀ → x = v₁ := by
    intro x hx
    by_contra hxv1
    have hd4 := isTree_dist_four_of_chain hT hx hadj01 hadj12 hadj23 hxv1 h02_ne h13_ne
    have hle := dist_le_diam hed (u := x) (v := v₃)
    omega
  have hv₃_leaf : ∀ x : V, T.Adj x v₃ → x = v₂ := by
    intro x hx
    by_contra hxv2
    have hd4 := isTree_dist_four_of_chain hT hx hadj23.symm hadj12.symm hadj01.symm
      hxv2 h13_ne.symm h02_ne.symm
    have hle := dist_le_diam hed (u := x) (v := v₀)
    omega
  have hleft_leaf : ∀ x y : V, T.Adj x v₁ → x ≠ v₂ → T.Adj y x → y = v₁ := by
    intro x y hx hxv2 hy
    by_contra hyv1
    have hd4 := isTree_dist_four_of_chain hT hy hx hadj12 hadj23 hyv1 hxv2 h13_ne
    have hle := dist_le_diam hed (u := y) (v := v₃)
    omega
  have hright_leaf : ∀ x y : V, T.Adj x v₂ → x ≠ v₁ → T.Adj y x → y = v₂ := by
    intro x y hx hxv1 hy
    by_contra hyv2
    have hd4 := isTree_dist_four_of_chain hT hy hx hadj12.symm hadj01.symm hyv2 hxv1 h02_ne.symm
    have hle := dist_le_diam hed (u := y) (v := v₀)
    omega
  have hcover : ∀ u : V, u = v₁ ∨ T.Adj u v₁ ∨ T.Adj u v₂ := by
    intro u
    obtain ⟨q, hq_path⟩ := hT.connected.exists_isPath v₁ u
    cases q with
    | nil => exact Or.inl rfl
    | @cons _ w _ hadj_v1w rest =>
      cases rest with
      | nil => exact Or.inr (Or.inl hadj_v1w.symm)
      | @cons _ z _ hadj_wz rest2 =>
        have hnodup_q := hq_path.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup_q
        have hv1_ne_z : z ≠ v₁ := fun h ↦
          hnodup_q.1 (Or.inr (h ▸ Walk.start_mem_support rest2))
        by_cases hwv2 : w = v₂
        · subst hwv2
          cases rest2 with
          | nil => exact Or.inr (Or.inr hadj_wz.symm)
          | @cons _ t _ hadj_zt rest3 =>
            have htv2 : t = v₂ := hright_leaf z t hadj_wz.symm hv1_ne_z hadj_zt.symm
            subst htv2
            exact absurd (List.mem_cons_of_mem _ (Walk.start_mem_support rest3)) hnodup_q.2.1
        · exfalso
          exact hv1_ne_z (hleft_leaf w z hadj_v1w.symm hwv2 hadj_wz.symm)
  let L : Finset V := Finset.univ.filter fun x ↦ T.Adj x v₁ ∧ x ≠ v₀ ∧ x ≠ v₂
  let R : Finset V := Finset.univ.filter fun x ↦ T.Adj x v₂ ∧ x ≠ v₁ ∧ x ≠ v₃
  have hL_not_v2 : ∀ x ∈ L, ¬ T.Adj x v₂ := by
    intro x hx hxv2
    have hx' := (Finset.mem_filter.mp hx).2
    exact h12_ne (hleft_leaf x v₂ hx'.1 hx'.2.2 hxv2.symm).symm
  have hdisj_LR : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    exact hL_not_v2 x hxL (Finset.mem_filter.mp hxR).2.1
  let eL : Fin L.card ≃ {x // x ∈ L} := (Fintype.equivFinOfCardEq (by simp)).symm
  let eR : Fin R.card ≃ {x // x ∈ R} := (Fintype.equivFinOfCardEq (by simp)).symm
  let toEndStar : V → EndStarVertex 3 L.card R.card := fun x ↦
    if hx0 : x = v₀ then .spine 0
    else if hx1 : x = v₁ then .spine 1
    else if hx2 : x = v₂ then .spine 2
    else if hx3 : x = v₃ then .spine 3
    else if hxL : x ∈ L then .leftLeaf (eL.symm ⟨x, hxL⟩)
    else .rightLeaf (eR.symm ⟨x, by
      rcases hcover x with rfl | h1 | h2
      · exact (hx1 rfl).elim
      · exact (hxL (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1, hx0, hx2⟩)).elim
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, h2, hx1, hx3⟩⟩)
  let fromEndStar : EndStarVertex 3 L.card R.card → V
    | .spine ⟨0, _⟩ => v₀
    | .spine ⟨1, _⟩ => v₁
    | .spine ⟨2, _⟩ => v₂
    | .spine ⟨3, _⟩ => v₃
    | .leftLeaf j => (eL j).1
    | .rightLeaf k => (eR k).1
  have hL_ne : ∀ j : Fin L.card,
      (eL j).1 ≠ v₀ ∧ (eL j).1 ≠ v₁ ∧ (eL j).1 ≠ v₂ ∧ (eL j).1 ≠ v₃ := by
    intro j
    have hj := (Finset.mem_filter.mp (eL j).2).2
    refine ⟨hj.2.1, hj.1.ne, hj.2.2, fun h3 ↦ ?_⟩
    have hjv3 : T.Adj v₃ v₁ := h3 ▸ hj.1
    exact h12_ne (hv₃_leaf v₁ hjv3.symm)
  have hR_ne : ∀ k : Fin R.card,
      (eR k).1 ≠ v₀ ∧ (eR k).1 ≠ v₁ ∧ (eR k).1 ≠ v₂ ∧ (eR k).1 ≠ v₃ ∧ (eR k).1 ∉ L := by
    intro k
    have hk := (Finset.mem_filter.mp (eR k).2).2
    refine ⟨fun h0 ↦ ?_, hk.2.1, hk.1.ne, hk.2.2,
      Finset.disjoint_right.mp hdisj_LR (eR k).2⟩
    have hkv0 : T.Adj v₀ v₂ := h0 ▸ hk.1
    exact h12_ne.symm (hv₀_leaf v₂ hkv0.symm)
  have hright_inv : Function.RightInverse fromEndStar toEndStar := by
    intro y
    cases y with
    | spine i =>
      fin_cases i
      · simp [fromEndStar, toEndStar]
      · simp [fromEndStar, toEndStar, h01_ne.symm]
      · simp [fromEndStar, toEndStar, h02_ne.symm, h12_ne.symm]
      · simp [fromEndStar, toEndStar, h03_ne.symm, h13_ne.symm, h23_ne.symm]
    | leftLeaf j =>
      obtain ⟨h0, h1, h2, h3⟩ := hL_ne j
      have hmem : (eL j).1 ∈ L := (eL j).2
      simp [fromEndStar, toEndStar, h0, h1, h2, h3, hmem]
    | rightLeaf k =>
      obtain ⟨h0, h1, h2, h3, hnL⟩ := hR_ne k
      simp [fromEndStar, toEndStar, h0, h1, h2, h3, hnL]
  have hleft_inv : Function.LeftInverse fromEndStar toEndStar := by
    intro x
    by_cases hx0 : x = v₀
    · subst hx0; simp [toEndStar, fromEndStar]
    by_cases hx1 : x = v₁
    · subst hx1; simp [toEndStar, fromEndStar, hx0]
    by_cases hx2 : x = v₂
    · subst hx2; simp [toEndStar, fromEndStar, hx0, hx1]
    by_cases hx3 : x = v₃
    · subst hx3; simp [toEndStar, fromEndStar, hx0, hx1, hx2]
    by_cases hxL : x ∈ L
    · simp [toEndStar, fromEndStar, hx0, hx1, hx2, hx3, hxL]
    · simp [toEndStar, fromEndStar, hx0, hx1, hx2, hx3, hxL]
  have hadj_v0_v2 : ¬ T.Adj v₀ v₂ := fun h ↦ h12_ne.symm (hv₀_leaf v₂ h.symm)
  have hadj_v2_v0 : ¬ T.Adj v₂ v₀ := fun h ↦ hadj_v0_v2 h.symm
  have hadj_v0_v3 : ¬ T.Adj v₀ v₃ := fun h ↦ h13_ne.symm (hv₀_leaf v₃ h.symm)
  have hadj_v3_v0 : ¬ T.Adj v₃ v₀ := fun h ↦ hadj_v0_v3 h.symm
  have hadj_v1_v3 : ¬ T.Adj v₁ v₃ := fun h ↦ h12_ne (hv₃_leaf v₁ h)
  have hadj_v3_v1 : ¬ T.Adj v₃ v₁ := fun h ↦ hadj_v1_v3 h.symm
  let isoRaw : endStarTree 3 L.card R.card ≃g T :=
    { toFun := fromEndStar
      invFun := toEndStar
      left_inv := hright_inv
      right_inv := hleft_inv
      map_rel_iff' := by
        intro u w
        change T.Adj (fromEndStar u) (fromEndStar w) ↔ (endStarTree 3 L.card R.card).Adj u w
        cases u with
        | spine i =>
          cases w with
          | spine i' =>
            fin_cases i <;> fin_cases i' <;>
              simp [fromEndStar, pathGraph_adj, hadj01, hadj01.symm, hadj12, hadj12.symm,
                hadj23, hadj23.symm, hadj_v0_v2, hadj_v2_v0, hadj_v0_v3, hadj_v3_v0,
                hadj_v1_v3, hadj_v3_v1]
          | leftLeaf j =>
            have hj := (Finset.mem_filter.mp (eL j).2).2
            fin_cases i <;> dsimp [fromEndStar]
            · exact ⟨fun h ↦ ((hL_ne j).2.1 (hv₀_leaf _ h.symm)).elim, fun h ↦ by simp at h⟩
            · exact ⟨fun _ ↦ by simp, fun _ ↦ hj.1.symm⟩
            · exact ⟨fun h ↦ (hL_not_v2 _ (eL j).2 h.symm).elim, fun h ↦ by simp at h⟩
            · exact ⟨fun h ↦ ((hL_ne j).2.2.1 (hv₃_leaf _ h.symm)).elim,
                fun h ↦ by simp [Fin.ext_iff] at h⟩
          | rightLeaf k =>
            have hk := (Finset.mem_filter.mp (eR k).2).2
            fin_cases i <;> dsimp [fromEndStar]
            · exact ⟨fun h ↦ ((hR_ne k).2.1 (hv₀_leaf _ h.symm)).elim,
                fun h ↦ by simp [Fin.ext_iff] at h⟩
            · exact ⟨fun h ↦ (h12_ne (hright_leaf _ v₁ hk.1 hk.2.1 h)).elim,
                fun h ↦ by simp [Fin.ext_iff] at h⟩
            · exact ⟨fun _ ↦ by simp, fun _ ↦ hk.1.symm⟩
            · exact ⟨fun h ↦ ((hR_ne k).2.2.1 (hv₃_leaf _ h.symm)).elim,
                fun h ↦ by simp [Fin.ext_iff] at h⟩
        | leftLeaf j =>
          have hj := (Finset.mem_filter.mp (eL j).2).2
          cases w with
          | spine i' =>
            fin_cases i' <;> dsimp [fromEndStar]
            · exact ⟨fun h ↦ ((hL_ne j).2.1 (hv₀_leaf _ h)).elim, fun h ↦ by simp at h⟩
            · exact ⟨fun _ ↦ by simp, fun _ ↦ hj.1⟩
            · exact ⟨fun h ↦ (hL_not_v2 _ (eL j).2 h).elim, fun h ↦ by simp at h⟩
            · exact ⟨fun h ↦ ((hL_ne j).2.2.1 (hv₃_leaf _ h)).elim,
                fun h ↦ by simp [Fin.ext_iff] at h⟩
          | leftLeaf j' =>
            simp only [fromEndStar, not_endStarTree_adj_leftLeaf_leftLeaf, iff_false]
            exact fun h ↦ (hL_ne j').2.1 (hleft_leaf _ _ hj.1 hj.2.2 h.symm)
          | rightLeaf k' =>
            simp only [fromEndStar, not_endStarTree_adj_leftLeaf_rightLeaf, iff_false]
            exact fun h ↦ (hR_ne k').2.1 (hleft_leaf _ _ hj.1 hj.2.2 h.symm)
        | rightLeaf k =>
          have hk := (Finset.mem_filter.mp (eR k).2).2
          cases w with
          | spine i' =>
            fin_cases i' <;> dsimp [fromEndStar]
            · exact ⟨fun h ↦ ((hR_ne k).2.1 (hv₀_leaf _ h)).elim,
                fun h ↦ by simp [Fin.ext_iff] at h⟩
            · exact ⟨fun h ↦ (h12_ne (hright_leaf _ v₁ hk.1 hk.2.1 h.symm)).elim,
                fun h ↦ by simp [Fin.ext_iff] at h⟩
            · exact ⟨fun _ ↦ by simp, fun _ ↦ hk.1⟩
            · exact ⟨fun h ↦ ((hR_ne k).2.2.1 (hv₃_leaf _ h)).elim,
                fun h ↦ by simp [Fin.ext_iff] at h⟩
          | leftLeaf j' =>
            simp only [fromEndStar, not_endStarTree_adj_rightLeaf_leftLeaf, iff_false]
            exact fun h ↦ (hL_ne j').2.2.1 (hright_leaf _ _ hk.1 hk.2.1 h.symm)
          | rightLeaf k' =>
            simp only [fromEndStar, not_endStarTree_adj_rightLeaf_rightLeaf, iff_false]
            exact fun h ↦ (hR_ne k').2.2.1 (hright_leaf _ _ hk.1 hk.2.1 h.symm) }
  have hcard_eq : Fintype.card V = L.card + R.card + 4 := by
    have hc := Fintype.card_congr isoRaw.symm.toEquiv
    rw [card_endStarVertex] at hc
    omega
  rcases le_total L.card R.card with hle | hge
  · exact ⟨L.card, R.card, hle, hcard_eq.symm, ⟨isoRaw.symm⟩⟩
  · exact ⟨R.card, L.card, hge, by omega,
      ⟨isoRaw.symm.trans (endStarTreeSymmIso (by decide : 2 ≤ 3) L.card R.card)⟩⟩

/-- **Classification of finite trees of diameter $3$**: a finite tree `T` has diameter `3` if and
only if it is isomorphic to `endStarTree 3 a b` (`treeT3 a b`) for some `a ≤ b` with
`a + b + 4 = Fintype.card V`. -/
theorem diam_eq_three_iff_exists_iso_treeT3 {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    T.diam = 3 ↔
      ∃ a b : ℕ, a ≤ b ∧ a + b + 4 = Fintype.card V ∧ Nonempty (T ≃g endStarTree 3 a b) := by
  refine ⟨isTree_diam_three_structure hT, ?_⟩
  rintro ⟨a, b, -, -, ⟨φ⟩⟩
  rw [← iso_diam_eq φ]
  exact diam_endStarTree (by decide : 2 ≤ 3) a b

end EndStarTrees

end Papers.arxiv_2301_01708
