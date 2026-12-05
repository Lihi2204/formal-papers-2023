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

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Graph Laplacian Notation, Definitions, Soft Nodes, and Basic Graph Classes

Formalizes the core definitions and initial properties of Section 2 (`ck.tex:174-259`) of Caputo
and Knippel, *Eigenvectors of graph Laplacians: a landscape* (`arXiv:2301.08369v1`).

All definitions are stated on canonical `Mathlib` and `PaperLib` carriers (`SimpleGraph`,
`SimpleGraph.lapMatrix`, `SimpleGraph.weightedLapMatrix`, `SimpleGraph.IsRegularOfDegree`,
`SimpleGraph.Colorable`, `SimpleGraph.cycleGraph`, `SimpleGraph.pathGraph`).

## Main declarations

- `IsLapEigenvector`, `IsLapEigenvalue`, `IsWeightedLapEigenvector`: Laplacian and weighted
  Laplacian eigenpairs on `SimpleGraph V` with complete `@[simp]` and `_def` APIs.
- `isLapEigenvector_one_zero`, `IsLapEigenvector.sum_eq_zero`,
  `IsLapEigenvector.iff_adjMatrix_of_isRegularOfDegree`: baseline zero-mode, zero-sum
  orthogonality, and regular-graph adjacency-spectrum correspondence (`ck.tex:186-220`).
- `IsSoftNode`, `IsLapEigenvector.eq_zero_of_degree_eq_card_sub_one`,
  `isSoftNode_of_degree_eq_card_sub_one`: soft nodes (`\label{def1}`, `ck.tex:223-228`) and
  Merris's degree `n - 1` vanishing theorem (`ck.tex:230-234`).
- `IsKPartite`, `IsCycle`, `IsChain`, `IsCliqueGraph`: Definitions 2.4-2.7 (`ck.tex:237-255`)
  and canonical bridges to `SimpleGraph.Colorable`, `cycleGraph`, `pathGraph`, and `⊤`.

## Source correspondence

- `ck.tex:178-220` (`\label{laplacian}`, `\label{eigenvalues}`,
  Definition 2.1): `IsLapEigenvector`, `IsLapEigenvalue`, `IsWeightedLapEigenvector`,
  `isLapEigenvector_one_zero`, `IsLapEigenvector.sum_eq_zero`,
  `IsLapEigenvector.iff_adjMatrix_of_isRegularOfDegree`.
- `ck.tex:223-234` (`\label{def1}`, Theorem 2.3): `IsSoftNode`,
  `IsLapEigenvector.eq_zero_of_degree_eq_card_sub_one`, `isSoftNode_of_degree_eq_card_sub_one`.
- `ck.tex:237-255` (Definitions 2.4-2.7): `IsKPartite`, `IsCycle`,
  `IsChain`, `IsCliqueGraph`, `isKPartite_iff_colorable`, `isCycle_cycleGraph`,
  `isChain_pathGraph`, `isCliqueGraph_iff_eq_top`.
-/

public section

open scoped Matrix BigOperators SimpleGraph

namespace Papers.arxiv_2301_08369

/-! ### Section 2: Graph Laplacian Eigenvalues, Eigenvectors, and Regularity -/

section LaplacianBasics

variable {V : Type*} [Fintype V]

/-- A vector `x : V → ℝ` is an eigenvector of the combinatorial Laplacian `G.lapMatrix ℝ` of
`G : SimpleGraph V` for eigenvalue `lam : ℝ` if `x ≠ 0` and `G.lapMatrix ℝ *ᵥ x = lam • x`. -/
def IsLapEigenvector (G : SimpleGraph V) (lam : ℝ) (x : V → ℝ) : Prop :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  x ≠ 0 ∧ G.lapMatrix ℝ *ᵥ x = lam • x

theorem isLapEigenvector_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) (x : V → ℝ) :
    IsLapEigenvector G lam x = (x ≠ 0 ∧ G.lapMatrix ℝ *ᵥ x = lam • x) := by
  unfold IsLapEigenvector
  congr!

@[simp]
theorem isLapEigenvector_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : ℝ} {x : V → ℝ} :
    IsLapEigenvector G lam x ↔ x ≠ 0 ∧ G.lapMatrix ℝ *ᵥ x = lam • x := by
  rw [isLapEigenvector_def]

/-- Extract `x ≠ 0` from `IsLapEigenvector G lam x`. -/
theorem IsLapEigenvector.ne_zero {G : SimpleGraph V} {lam : ℝ} {x : V → ℝ}
    (hx : IsLapEigenvector G lam x) : x ≠ 0 := by
  classical
  exact (isLapEigenvector_iff G).mp hx |>.1

/-- Extract `G.lapMatrix ℝ *ᵥ x = lam • x` from `IsLapEigenvector G lam x`. -/
theorem IsLapEigenvector.mulVec_eq [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℝ} {x : V → ℝ} (hx : IsLapEigenvector G lam x) :
    G.lapMatrix ℝ *ᵥ x = lam • x :=
  (isLapEigenvector_iff G).mp hx |>.2

/-- Pointwise Laplacian eigenvalue equation `∑ u ∈ G.neighborFinset v, (x v - x u) = lam * x v`. -/
theorem IsLapEigenvector.sum_neighborFinset_sub_eq {G : SimpleGraph V}
    [DecidableRel G.Adj] {lam : ℝ} {x : V → ℝ} (hx : IsLapEigenvector G lam x) (v : V) :
    ∑ u ∈ G.neighborFinset v, (x v - x u) = lam * x v := by
  classical
  have h := congr_fun hx.mulVec_eq v
  simpa [SimpleGraph.lapMatrix_mulVec_apply', Pi.smul_apply] using h

/-- Pointwise degree-minus-neighbors form `G.degree v * x v - ∑ u ∈ N(v), x u = lam * x v`. -/
theorem IsLapEigenvector.degree_mul_sub_sum_eq {G : SimpleGraph V}
    [DecidableRel G.Adj] {lam : ℝ} {x : V → ℝ} (hx : IsLapEigenvector G lam x) (v : V) :
    (G.degree v : ℝ) * x v - ∑ u ∈ G.neighborFinset v, x u = lam * x v := by
  classical
  have h := congr_fun hx.mulVec_eq v
  simpa [SimpleGraph.lapMatrix_mulVec_apply, Pi.smul_apply] using h

/-- Nonzero scalar multiples preserve `IsLapEigenvector`. -/
theorem IsLapEigenvector.smul {G : SimpleGraph V} {lam c : ℝ} {x : V → ℝ}
    (hx : IsLapEigenvector G lam x) (hc : c ≠ 0) :
    IsLapEigenvector G lam (c • x) := by
  classical
  rw [isLapEigenvector_iff] at hx ⊢
  refine ⟨smul_ne_zero hc hx.1, ?_⟩
  rw [Matrix.mulVec_smul, hx.2, smul_comm]

/-- Negation preserves `IsLapEigenvector`. -/
theorem IsLapEigenvector.neg {G : SimpleGraph V} {lam : ℝ} {x : V → ℝ}
    (hx : IsLapEigenvector G lam x) :
    IsLapEigenvector G lam (-x) := by
  simpa using hx.smul (neg_ne_zero.mpr one_ne_zero)

/-- Graph isomorphisms transport Laplacian eigenvectors via precomposition. -/
theorem IsLapEigenvector.comp_iso {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : H ≃g G) {lam : ℝ} {x : V → ℝ}
    (hx : IsLapEigenvector G lam x) :
    IsLapEigenvector H lam (x ∘ e) := by
  classical
  rw [isLapEigenvector_iff] at hx ⊢
  refine ⟨fun h0 ↦ hx.1 ?_, ?_⟩
  · funext v
    have := congr_fun h0 (e.symm v)
    simpa using this
  · ext w
    have h := congr_fun hx.2 (e w)
    simp only [SimpleGraph.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul,
      Function.comp_apply] at h ⊢
    rw [← h]
    refine Finset.sum_bij (fun u _ ↦ e u) ?_ ?_ ?_ ?_
    · intro u hu
      exact (H.mem_neighborFinset w u).mp hu |> e.map_rel_iff.mpr |>
        (G.mem_neighborFinset (e w) (e u)).mpr
    · intro u₁ _ u₂ _ heq
      exact e.injective heq
    · intro v' hv'
      refine ⟨e.symm v', ?_, by simp⟩
      rw [H.mem_neighborFinset, ← e.map_rel_iff]
      simpa using (G.mem_neighborFinset (e w) v').mp hv'
    · intros; rfl

/-- A real number `lam` is an eigenvalue of `G.lapMatrix ℝ` if it admits a Laplacian eigenvector. -/
def IsLapEigenvalue (G : SimpleGraph V) (lam : ℝ) : Prop :=
  ∃ x : V → ℝ, IsLapEigenvector G lam x

theorem isLapEigenvalue_def (G : SimpleGraph V) (lam : ℝ) :
    IsLapEigenvalue G lam = (∃ x : V → ℝ, IsLapEigenvector G lam x) := by
  unfold IsLapEigenvalue; rfl

@[simp]
theorem isLapEigenvalue_iff (G : SimpleGraph V) {lam : ℝ} :
    IsLapEigenvalue G lam ↔ ∃ x : V → ℝ, IsLapEigenvector G lam x := by
  rw [isLapEigenvalue_def]

/-- `IsLapEigenvalue` is invariant under graph isomorphism. -/
theorem IsLapEigenvalue.of_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ≃g G) {lam : ℝ} (h : IsLapEigenvalue G lam) : IsLapEigenvalue H lam := by
  rcases (isLapEigenvalue_iff G).mp h with ⟨x, hx⟩
  exact (isLapEigenvalue_iff H).mpr ⟨x ∘ e, hx.comp_iso e⟩

/-- Every ascending Laplacian eigenvalue `G.ascLapEigenvalue i` (`\label{eigenvalues}`,
`ck.tex:188-190`) is an eigenvalue of `G.lapMatrix ℝ`. -/
theorem isLapEigenvalue_ascLapEigenvalue (G : SimpleGraph V) (i : Fin (Fintype.card V)) :
    IsLapEigenvalue G (G.ascLapEigenvalue i) := by
  classical
  let hH := G.isHermitian_lapMatrix ℝ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let v : V → ℝ := ⇑(hH.eigenvectorBasis (e i.rev))
  refine (isLapEigenvalue_iff G).mpr ⟨v, (isLapEigenvector_iff G).mpr ⟨fun h0 ↦ ?_, ?_⟩⟩
  · exact hH.eigenvectorBasis.orthonormal.ne_zero (e i.rev) (by ext x; exact congr_fun h0 x)
  · simpa [v, SimpleGraph.ascLapEigenvalue_apply, Matrix.IsHermitian.eigenvalues, e] using
      hH.mulVec_eigenvectorBasis (e i.rev)

/-- Ordering of graph Laplacian eigenvalues `0 = λ_1 ≤ λ_2 ≤ … ≤ λ_n` (`\label{eigenvalues}`,
`ck.tex:188-190`). -/
theorem ascLapEigenvalue_zero_le_mono [Nonempty V] (G : SimpleGraph V) :
    G.ascLapEigenvalue ⟨0, Fintype.card_pos⟩ = 0 ∧ Monotone G.ascLapEigenvalue :=
  ⟨G.ascLapEigenvalue_zero, G.ascLapEigenvalue_mono⟩

/-- A vector `x : V → ℝ` is a weighted Laplacian eigenvector of `(G, w)` for `lam : ℝ` if `x ≠ 0`
and `G.weightedLapMatrix w *ᵥ x = lam • x`. -/
def IsWeightedLapEigenvector (G : SimpleGraph V) (w : V → V → ℝ) (lam : ℝ) (x : V → ℝ) : Prop :=
  let _ := Classical.decEq V
  x ≠ 0 ∧ G.weightedLapMatrix w *ᵥ x = lam • x

theorem isWeightedLapEigenvector_def [DecidableEq V] (G : SimpleGraph V)
    (w : V → V → ℝ) (lam : ℝ) (x : V → ℝ) :
    IsWeightedLapEigenvector G w lam x = (x ≠ 0 ∧ G.weightedLapMatrix w *ᵥ x = lam • x) := by
  unfold IsWeightedLapEigenvector
  congr!

@[simp]
theorem isWeightedLapEigenvector_iff [DecidableEq V] (G : SimpleGraph V)
    {w : V → V → ℝ} {lam : ℝ} {x : V → ℝ} :
    IsWeightedLapEigenvector G w lam x ↔ x ≠ 0 ∧ G.weightedLapMatrix w *ᵥ x = lam • x := by
  rw [isWeightedLapEigenvector_def]

/-- Unit edge weights `w ≡ 1` recover the combinatorial Laplacian `G.lapMatrix R`. -/
@[simp]
theorem weightedLapMatrix_const_one {R : Type*} [AddCommGroupWithOne R] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.weightedLapMatrix (fun _ _ ↦ (1 : R)) = G.lapMatrix R := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [SimpleGraph.weightedLapMatrix_apply_same, SimpleGraph.lapMatrix]
    simp [SimpleGraph.degMatrix, SimpleGraph.adjMatrix, SimpleGraph.degree,
      SimpleGraph.neighborFinset, SimpleGraph.adj_comm]
  · rw [SimpleGraph.weightedLapMatrix_apply_of_ne G _ hij, SimpleGraph.lapMatrix]
    simp only [SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply_ne _ hij, Matrix.of_apply, zero_sub]
    split_ifs <;> simp

@[simp]
theorem isWeightedLapEigenvector_const_one_iff (G : SimpleGraph V) {lam : ℝ} {x : V → ℝ} :
    IsWeightedLapEigenvector G (fun _ _ ↦ (1 : ℝ)) lam x ↔ IsLapEigenvector G lam x := by
  classical
  simp [isWeightedLapEigenvector_iff, isLapEigenvector_iff]

/-- The all-ones vector `1 : V → ℝ` is a Laplacian eigenvector for eigenvalue `0` on any nonempty
graph (`ck.tex:196`). -/
theorem isLapEigenvector_one_zero [Nonempty V] (G : SimpleGraph V) :
    IsLapEigenvector G 0 (1 : V → ℝ) := by
  classical
  rw [isLapEigenvector_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    intro h
    have := congr_fun h v₀
    norm_num at this
  · simp [SimpleGraph.lapMatrix_mulVec_one_eq_zero]

/-- Every Laplacian eigenvector affording a nonzero eigenvalue `lam ≠ 0` is orthogonal to the
all-ones vector, i.e., `∑ v : V, x v = 0` (`ck.tex:197-199`). -/
theorem IsLapEigenvector.sum_eq_zero {G : SimpleGraph V} {lam : ℝ} {x : V → ℝ}
    (hx : IsLapEigenvector G lam x) (hlam : lam ≠ 0) :
    ∑ v : V, x v = 0 := by
  classical
  have hsum : ∑ v : V, (G.lapMatrix ℝ *ᵥ x) v = 0 := by
    simpa [SimpleGraph.vecLap_apply, SimpleGraph.lapMatrix_mulVec_apply'] using
      SimpleGraph.sum_vecLap_eq_zero G x
  rw [hx.mulVec_eq] at hsum
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left hlam

/-- For a `d`-regular graph `G`, `x` is a Laplacian eigenvector for `lam` if and only if `x` is an
adjacency eigenvector for `d - lam` (`ck.tex:209-219`, Definition 2.1). -/
theorem IsLapEigenvector.iff_adjMatrix_of_isRegularOfDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) {lam : ℝ} {x : V → ℝ} :
    IsLapEigenvector G lam x ↔ x ≠ 0 ∧ G.adjMatrix ℝ *ᵥ x = ((d : ℝ) - lam) • x := by
  classical
  rw [isLapEigenvector_iff]
  refine and_congr_right fun _ ↦ ?_
  have hlap : G.lapMatrix ℝ *ᵥ x = (d : ℝ) • x - G.adjMatrix ℝ *ᵥ x := by
    ext v
    simp [SimpleGraph.lapMatrix, Matrix.sub_mulVec, SimpleGraph.degMatrix_mulVec_apply, hd v]
  rw [hlap]
  constructor <;> intro h <;> ext v <;> have hv := congr_fun h v <;>
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hv ⊢ <;> linarith

end LaplacianBasics

/-! ### Soft Nodes, Merris's Degree `n - 1` Theorem, and Basic Graph Classes -/

section SoftNodesAndFamilies

variable {V : Type*} [Fintype V]

/-- A vertex `s : V` is a soft node of `G` for eigenvalue `lam` if `G` admits a Laplacian
eigenvector `x` for `lam` with `x s = 0` (`\label{def1}`, `ck.tex:223-228`). -/
def IsSoftNode (G : SimpleGraph V) (lam : ℝ) (s : V) : Prop :=
  ∃ x : V → ℝ, IsLapEigenvector G lam x ∧ x s = 0

theorem isSoftNode_def (G : SimpleGraph V) (lam : ℝ) (s : V) :
    IsSoftNode G lam s = (∃ x : V → ℝ, IsLapEigenvector G lam x ∧ x s = 0) := by
  unfold IsSoftNode; rfl

@[simp]
theorem isSoftNode_iff (G : SimpleGraph V) {lam : ℝ} {s : V} :
    IsSoftNode G lam s ↔ ∃ x : V → ℝ, IsLapEigenvector G lam x ∧ x s = 0 := by
  rw [isSoftNode_def]

/-- Merris's degree `n - 1` vanishing property (`ck.tex:230-234`): if `lam ≠ 0` and
`lam ≠ Fintype.card V` (in particular `0 ≠ lam < n`), any Laplacian eigenvector `x` of `G` for
`lam` vanishes at every vertex `s` of degree `n - 1`. -/
theorem IsLapEigenvector.eq_zero_of_degree_eq_card_sub_one {G : SimpleGraph V}
    [DecidableRel G.Adj] {lam : ℝ} {x : V → ℝ} (hx : IsLapEigenvector G lam x)
    (hlam0 : lam ≠ 0) (hlamn : lam ≠ (Fintype.card V : ℝ)) {s : V}
    (hdeg : G.degree s = Fintype.card V - 1) :
    x s = 0 := by
  classical
  have hsub : G.neighborFinset s ⊆ Finset.univ.erase s := by
    intro u hu
    exact Finset.mem_erase.mpr
      ⟨(G.ne_of_adj ((G.mem_neighborFinset s u).mp hu)).symm, Finset.mem_univ u⟩
  have hcard : (G.neighborFinset s).card = (Finset.univ.erase s).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, ← hdeg,
      SimpleGraph.card_neighborFinset_eq_degree]
  have hN : G.neighborFinset s = Finset.univ.erase s :=
    Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hsum := hx.sum_eq_zero hlam0
  have herase : ∑ u ∈ Finset.univ.erase s, x u = -x s := by
    have := Finset.add_sum_erase Finset.univ x (Finset.mem_univ s)
    linarith
  have heq := hx.degree_mul_sub_sum_eq s
  rw [hN, herase, hdeg] at heq
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  rw [Nat.cast_sub hpos, Nat.cast_one] at heq
  have hmul : ((Fintype.card V : ℝ) - lam) * x s = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hlamn.symm)

/-- Direct corollary in the exact hypothesis form `0 ≠ lam < n` of Theorem 2.3 (`ck.tex:230-234`):
every vertex of degree `n - 1` is a soft node, and vanishes in every eigenvector for `lam`. -/
theorem isSoftNode_of_degree_eq_card_sub_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℝ} (hlam : IsLapEigenvalue G lam) (hlam0 : lam ≠ 0)
    (hlam_lt : lam < (Fintype.card V : ℝ)) {s : V}
    (hdeg : G.degree s = Fintype.card V - 1) :
    (∀ x : V → ℝ, IsLapEigenvector G lam x → x s = 0) ∧ IsSoftNode G lam s := by
  refine ⟨fun x hx ↦ hx.eq_zero_of_degree_eq_card_sub_one hlam0 (ne_of_lt hlam_lt) hdeg, ?_⟩
  rcases (isLapEigenvalue_iff G).mp hlam with ⟨x, hx⟩
  exact (isSoftNode_iff G).mpr
    ⟨x, hx, hx.eq_zero_of_degree_eq_card_sub_one hlam0 (ne_of_lt hlam_lt) hdeg⟩

/-- A `k`-partite graph is one whose vertex set can be partitioned into `k` pairwise disjoint
independent sets (`ck.tex:237-240`, Definition 2.4). -/
def IsKPartite {W : Type*} (G : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ P : Fin k → Set W, (⋃ i, P i) = Set.univ ∧ Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
    ∀ i : Fin k, G.IsIndepSet (P i)

theorem isKPartite_def {W : Type*} (G : SimpleGraph W) (k : ℕ) :
    IsKPartite G k = (∃ P : Fin k → Set W, (⋃ i, P i) = Set.univ ∧
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ ∀ i : Fin k, G.IsIndepSet (P i)) := by
  unfold IsKPartite; rfl

/-- Partitioning into `k` independent sets is equivalent to `k`-colorability `G.Colorable k`. -/
@[simp]
theorem isKPartite_iff_colorable {W : Type*} (G : SimpleGraph W) (k : ℕ) :
    IsKPartite G k ↔ G.Colorable k := by
  classical
  rw [isKPartite_def]
  constructor
  · rintro ⟨P, huniv, _, hind⟩
    have hex : ∀ w : W, ∃ i : Fin k, w ∈ P i := fun w ↦ by
      have : w ∈ ⋃ i, P i := huniv ▸ Set.mem_univ w
      exact Set.mem_iUnion.mp this
    refine ⟨SimpleGraph.Coloring.mk (fun w ↦ (hex w).choose) ?_⟩
    intro u v hadj heq
    have hu : u ∈ P (hex u).choose := (hex u).choose_spec
    have hv : v ∈ P (hex u).choose := heq ▸ (hex v).choose_spec
    exact hind (hex u).choose hu hv (G.ne_of_adj hadj) hadj
  · rintro ⟨c⟩
    refine ⟨fun i ↦ c ⁻¹' {i}, ?_, ?_, ?_⟩
    · ext w
      simp
    · intro i j hij
      exact Set.disjoint_left.mpr fun w hwi hwj ↦ hij (hwi.symm.trans hwj)
    · intro i u hu v hv _ hadj
      exact c.valid hadj (hu.trans hv.symm)

/-- A cycle is a connected graph in which every vertex has degree `2` (`ck.tex:245-247`,
Definition 2.5). -/
def IsCycle (G : SimpleGraph V) : Prop :=
  let _ := Classical.decRel G.Adj
  G.Connected ∧ G.IsRegularOfDegree 2

theorem isCycle_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsCycle G = (G.Connected ∧ G.IsRegularOfDegree 2) := by
  unfold IsCycle
  congr!

@[simp]
theorem isCycle_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsCycle G ↔ G.Connected ∧ G.IsRegularOfDegree 2 := by
  rw [isCycle_def]

/-- `SimpleGraph.cycleGraph n` satisfies `IsCycle` for every `n ≥ 3`. -/
theorem isCycle_cycleGraph {n : ℕ} (hn : 3 ≤ n) : IsCycle (SimpleGraph.cycleGraph n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [isCycle_iff]
  have hconn : (SimpleGraph.cycleGraph (m + 3)).Connected := by
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨0⟩ }
    have hreach : ∀ k (hk : k < m + 3),
        (SimpleGraph.cycleGraph (m + 3)).Reachable 0 ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        have hadj : (SimpleGraph.cycleGraph (m + 3)).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
          have h1 : (⟨k, by omega⟩ : Fin (m + 3)) + 1 = ⟨k + 1, hk⟩ :=
            Fin.ext (by
              rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 3),
                Nat.mod_eq_of_lt hk])
          rw [← h1, SimpleGraph.cycleGraph_adj]
          right
          abel
        exact (ih (by omega)).trans hadj.reachable
    exact (hreach u.val u.isLt).symm.trans (hreach v.val v.isLt)
  exact ⟨hconn, fun v ↦ SimpleGraph.cycleGraph_degree_three_le⟩

/-- A chain is a connected graph in which two distinct vertices have degree `1` and all remaining
vertices have degree `2` (`ck.tex:248-251`, Definition 2.6). -/
def IsChain (G : SimpleGraph V) : Prop :=
  let _ := Classical.decRel G.Adj
  G.Connected ∧ ∃ u v : V, u ≠ v ∧ G.degree u = 1 ∧ G.degree v = 1 ∧
    ∀ w : V, w ≠ u → w ≠ v → G.degree w = 2

theorem isChain_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsChain G = (G.Connected ∧ ∃ u v : V, u ≠ v ∧ G.degree u = 1 ∧ G.degree v = 1 ∧
      ∀ w : V, w ≠ u → w ≠ v → G.degree w = 2) := by
  unfold IsChain
  congr!

@[simp]
theorem isChain_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsChain G ↔ G.Connected ∧ ∃ u v : V, u ≠ v ∧ G.degree u = 1 ∧ G.degree v = 1 ∧
      ∀ w : V, w ≠ u → w ≠ v → G.degree w = 2 := by
  rw [isChain_def]

/-- `SimpleGraph.pathGraph n` satisfies `IsChain` for every `n ≥ 2`. -/
theorem isChain_pathGraph {n : ℕ} (hn : 2 ≤ n) : IsChain (SimpleGraph.pathGraph n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [isChain_iff]
  let u₀ : Fin (m + 2) := ⟨0, by omega⟩
  let u₁ : Fin (m + 2) := ⟨m + 1, by omega⟩
  refine ⟨SimpleGraph.connected_pathGraph_add_one (m + 1), u₀, u₁, ?_, ?_, ?_, ?_⟩
  · simp [u₀, u₁, Fin.ext_iff]
  · have hsub : (SimpleGraph.pathGraph (m + 2)).neighborFinset u₀ = {⟨1, by omega⟩} := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
        Finset.mem_singleton, Fin.ext_iff, u₀]
      omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub, Finset.card_singleton]
  · have hsub : (SimpleGraph.pathGraph (m + 2)).neighborFinset u₁ = {⟨m, by omega⟩} := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
        Finset.mem_singleton, Fin.ext_iff, u₁]
      have hx := x.isLt
      omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub, Finset.card_singleton]
  · intro w hw0 hwn
    have hw_pos : 0 < w.val := by
      have hw0' : w.val ≠ 0 := fun h ↦ hw0 (Fin.ext h)
      omega
    have hw_lt : w.val < m + 1 := by
      have hlt := w.isLt
      have hwn' : w.val ≠ m + 1 := fun h ↦ hwn (Fin.ext h)
      omega
    have hsub : (SimpleGraph.pathGraph (m + 2)).neighborFinset w =
        {⟨w.val - 1, by omega⟩, ⟨w.val + 1, by omega⟩} := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub, Finset.card_pair]
    simp only [ne_eq, Fin.ext_iff]
    omega

/-- A clique (complete graph) is a simple graph in which every two distinct vertices are adjacent
(`ck.tex:252-255`, Definition 2.7). -/
def IsCliqueGraph {W : Type*} (G : SimpleGraph W) : Prop :=
  ∀ u v : W, u ≠ v → G.Adj u v

theorem isCliqueGraph_def {W : Type*} (G : SimpleGraph W) :
    IsCliqueGraph G = (∀ u v : W, u ≠ v → G.Adj u v) := by
  unfold IsCliqueGraph; rfl

@[simp]
theorem isCliqueGraph_iff_eq_top {W : Type*} (G : SimpleGraph W) :
    IsCliqueGraph G ↔ G = ⊤ := by
  rw [isCliqueGraph_def]
  constructor
  · intro h
    ext u v
    exact ⟨fun hadj ↦ G.ne_of_adj hadj, fun hne ↦ h u v hne⟩
  · rintro rfl u v hne
    exact hne

end SoftNodesAndFamilies

end Papers.arxiv_2301_08369
