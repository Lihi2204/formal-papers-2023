module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yajing Liu, Christina M Cole, Chris
   Peterson, Michael Kirby, "ReLU Neural Networks, Polyhedral Decompositions, and Persistent
   Homology", arXiv:2306.17418, https://arxiv.org/abs/2306.17418v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2306_17418.ActivationRegions
public import Papers.arxiv_2306_17418.IrredundantSubsystems

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Baire.Lemmas

/-!
# Full-Dimensional Polyhedral Cells, Dual Graphs, and Hamming Distance Bounds

Formalizes full-dimensional activation polyhedra, canonical binary vectors on cells, facet-sharing
and codimension-1 intersection dual graphs, piece-affine agreement on shared facets, general-depth
bipartiteness, Hamming-distance bounds, active-bit neighbor existence, and dual-graph connectedness
under `NoCodimOneDoubleZero`, plus exact 1-hidden-layer adjacency, connectedness, and geodesic
distance equality from Section 2.3 and Section 3 of Liu–Cole–Peterson–Kirby
(`arXiv:2306.17418v1`, `arXiv.tex`).

## Main declarations

- **Cells & dual graphs**: `affineDim_eq_of_interior_nonempty`, `ReluFFNN.IsFullDimPolyhedron`,
  `ReluFFNN.FullDimCell`, `ReluFFNN.nonempty_fullDimCell`, `ReluFFNN.cellBitVec`,
  `ReluFFNN.cellBitVec_injective`, `ReluFFNN.SharesFacet`, `ReluFFNN.HasCodimOneInter`,
  `ReluFFNN.dualGraph`, `ReluFFNN.codimOneDualGraph`.
- **General-depth (`L : ℕ`) under `NoCodimOneDoubleZero`**: `ReluFFNN.NoCodimOneDoubleZero`,
  `ReluFFNN.hammingDist_cellBitVec_eq_one_of_hasCodimOneInter`,
  `ReluFFNN.isBipartiteWith_codimOneDualGraph`, `ReluFFNN.hammingDist_le_dist_dualGraph`,
  `ReluFFNN.isActiveBit_of_adj`, `ReluFFNN.exists_adj_of_isActiveBit`,
  `ReluFFNN.connected_dualGraph`.
- **1-hidden-layer (`L = 1`) exactness**: `ReluFFNN.exists_adj_of_isActiveBit_layer_one`,
  `ReluFFNN.sharesFacet_iff_hammingDist_eq_one_layer_one`,
  `ReluFFNN.connected_dualGraph_layer_one`, `ReluFFNN.dist_dualGraph_eq_hammingDist_layer_one`.

## Source correspondence

- Section 2.3 (`arXiv.tex` lines 300, 316–318) and Section 3 (lines 335–337).

## Formalization notes

For arbitrary depth `L : ℕ`, facet-adjacent cones can differ in `2` bits and form odd cycles unless
`ReluFFNN.NoCodimOneDoubleZero` rules out distinct nodes vanishing jointly on a codimension-1 set.
Under `NoCodimOneDoubleZero`, general-depth single-bit-flip adjacency, bipartiteness, Hamming
lower bounds, active-bit neighbor existence (`ReluFFNN.exists_adj_of_isActiveBit`), and dual-graph
connectedness (`ReluFFNN.connected_dualGraph`) all hold for arbitrary `L : ℕ`. For `L = 1` with
nonzero hidden weights and `NoCodimOneDoubleZero`, facet adjacency coincides with Hamming distance
`1` and dual-graph distance equals Hamming distance (see `Papers/arxiv_2306_17418/README.md`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_17418

open Set Filter Topology Matrix Optimization.LatticeFree
open scoped BigOperators

/-! ### 1. Affine Dimension and Separation Helpers -/

/-- A subset `K ⊆ ℝ^d` with nonempty interior has affine dimension `d`. -/
theorem affineDim_eq_of_interior_nonempty {d : ℕ} {K : Set (Fin d → ℝ)}
    (hint : (interior K).Nonempty) : Convex.affineDim K = d := by
  obtain ⟨x, hx⟩ := hint; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hcb : Metric.closedBall x (r / 2) ⊆ K :=
    (Metric.closedBall_subset_ball (by linarith)).trans (hball.trans interior_subset)
  refine le_antisymm ?_ ?_
  · rw [Convex.affineDim_def]; exact (Submodule.finrank_le _).trans (by simp)
  · have h1 := Convex.affineDim_closedBall_eq_finrank x (half_pos hr)
    rw [Module.finrank_pi, Fintype.card_fin] at h1; exact h1.ge.trans (Convex.affineDim_mono hcb)

private lemma affineDim_inter_le_sub_one_of_disjoint_interior {d : ℕ} {P₁ P₂ : Set (Fin d → ℝ)}
    (hconv₁ : Convex ℝ P₁) (hconv₂ : Convex ℝ P₂) (hdisj : Disjoint (interior P₁) (interior P₂))
    (hint₁ : (interior P₁).Nonempty) (hint₂ : (interior P₂).Nonempty) :
    Convex.affineDim (P₁ ∩ P₂) + 1 ≤ d := by
  obtain ⟨f, u, hf_ne, hle₁, hge₂⟩ := geometric_hahn_banach_of_nonempty_interior hconv₁
    hconv₂.interior (by simpa [interior_interior] using hdisj) hint₁ hint₂
  have hle₂ : ∀ b ∈ P₂, u ≤ f b := fun b hb ↦ by
    apply closure_minimal (fun x hx ↦ ge_iff_le.mp (hge₂ x hx))
      (isClosed_Ici.preimage f.continuous)
    simpa [hconv₂.closure_interior_eq_closure_of_nonempty_interior hint₂] using subset_closure hb
  have hsub : P₁ ∩ P₂ ⊆ {x | f x = u} := fun x ⟨hx₁, hx₂⟩ ↦ le_antisymm (hle₁ x hx₁) (hle₂ x hx₂)
  have hvec : vectorSpan ℝ (P₁ ∩ P₂) ≤ LinearMap.ker f.toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
    change f (x - y) = 0; rw [map_sub, hsub hx, hsub hy, sub_self]
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero (f := f.toLinearMap) fun h0 ↦ hf_ne
    (ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun h0 x)
  rw [Module.finrank_pi, Fintype.card_fin] at hker; rw [Convex.affineDim_def]
  exact (Nat.add_le_add_right (Submodule.finrank_mono hvec) 1).trans_eq hker

private lemma dotProduct_self_pos_of_ne_zero {d : ℕ} {w : Fin d → ℝ} (hw : w ≠ 0) :
    0 < w ⬝ᵥ w :=
  let ⟨k, hk⟩ := Function.ne_iff.mp hw
  Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (w j)) ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩

private def dotProductDual {d : ℕ} (w : Fin d → ℝ) : StrongDual ℝ (Fin d → ℝ) :=
  ∑ k : Fin d, w k • ContinuousLinearMap.proj k

private lemma dotProductDual_apply {d : ℕ} (w x : Fin d → ℝ) :
    dotProductDual w x = w ⬝ᵥ x := by simp [dotProductDual, dotProduct]

private lemma exists_pos_forall_lt {ι : Type*} {d : ℕ} (S : Finset ι)
    (a : ι → Fin d → ℝ) (b : ι → ℝ) {p v : Fin d → ℝ} (hlt : ∀ i ∈ S, a i ⬝ᵥ p < b i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i ∈ S, a i ⬝ᵥ (p + t • v) < b i := by
  have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ i ∈ S, a i ⬝ᵥ (p + t • v) < b i :=
    (Filter.eventually_all_finset S).mpr fun i hi ↦
      ((by simp only [dotProduct]; fun_prop :
        Continuous fun t : ℝ ↦ a i ⬝ᵥ (p + t • v)).continuousAt
        (x := (0 : ℝ))).eventually_lt continuousAt_const (by simpa using hlt i hi)
  exact (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    (hev.filter_mono nhdsWithin_le_nhds)).exists

private lemma continuous_dotProduct_const {d : ℕ} (w : Fin d → ℝ) :
    Continuous fun x : Fin d → ℝ ↦ w ⬝ᵥ x := by simp only [dotProduct]; fun_prop

private lemma exists_pos_add_smul_mem {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {z : Fin d → ℝ} (hz : z ∈ U) (v : Fin d → ℝ) :
    ∃ t : ℝ, 0 < t ∧ z + t • v ∈ U := by
  have hcont : Continuous fun t : ℝ ↦ z + t • v := by fun_prop
  have htend : Tendsto (fun t : ℝ ↦ z + t • v) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    simpa [zero_smul, add_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    (htend.eventually (hU.mem_nhds hz))).exists

private lemma isFace_halfspaceFacet_of_nonempty {ι : Type*} {d : ℕ} {a : ι → Fin d → ℝ}
    {b : ι → ℝ} {i : ι} (hne : (halfspaceFacet a b i).Nonempty) :
    Convex.IsFace (halfspaceInter a b) (halfspaceFacet a b i) := by
  rw [Convex.isFace_iff]; intro _; refine ⟨dotProductDual (a i), ?_⟩
  ext y; simp only [mem_halfspaceFacet_iff, mem_halfspaceInter_iff, mem_ofPred_eq,
    dotProductDual_apply]
  refine and_congr_right fun hyP ↦ ⟨fun heq z hz ↦ heq ▸ hz i, fun hmax ↦ ?_⟩
  obtain ⟨p, hp⟩ := hne
  exact le_antisymm (hyP i)
    ((mem_halfspaceFacet_iff.mp hp).2 ▸ hmax p (mem_halfspaceFacet_iff.mp hp).1)

private lemma affineDim_eq_sub_one_of_vectorSpan_eq_ker {d : ℕ} {F : Set (Fin d → ℝ)}
    {w : Fin d → ℝ} (hw : w ≠ 0)
    (hvec : vectorSpan ℝ F = LinearMap.ker (dotProductDual w).toLinearMap) :
    Convex.affineDim F + 1 = d := by
  have hf_ne : dotProductDual w ≠ 0 := fun h0 ↦ hw (funext fun k ↦ by
    simpa [dotProductDual_apply, dotProduct_single] using
      DFunLike.congr_fun h0 (Pi.single k (1 : ℝ)))
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero (f := (dotProductDual w).toLinearMap)
    fun h0 ↦ hf_ne (ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun h0 x)
  rw [Module.finrank_pi, Fintype.card_fin] at hker; rw [Convex.affineDim_def, hvec]; exact hker

private lemma exists_mem_open_forall_notMem {X ι : Type*} [TopologicalSpace X] {O : Set X}
    (hO_open : IsOpen O) (hO_ne : O.Nonempty) (S : Finset ι) (H : ι → Set X)
    (hclosed : ∀ i ∈ S, IsClosed (H i)) (hint : ∀ i ∈ S, interior (H i) = ∅) :
    ∃ x ∈ O, ∀ i ∈ S, x ∉ H i := by
  classical
  induction S using Finset.induction with
  | empty => obtain ⟨x, hx⟩ := hO_ne; exact ⟨x, hx, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert i S _ ih =>
    obtain ⟨x, hxO, hxS⟩ := ih (fun j hj ↦ hclosed j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hint j (Finset.mem_insert_of_mem hj))
    let O' : Set X := O ∩ ⋂ j ∈ S, (H j)ᶜ
    have hO'_open : IsOpen O' := hO_open.inter (isOpen_biInter_finset fun j hj ↦
      (hclosed j (Finset.mem_insert_of_mem hj)).isOpen_compl)
    have hxO' : x ∈ O' := ⟨hxO, Set.mem_iInter₂.mpr fun j hj ↦ hxS j hj⟩
    have hnot : ¬ O' ⊆ H i := fun hsub ↦ by
      have hsub_int := interior_maximal hsub hO'_open hxO'
      rw [hint i (Finset.mem_insert_self i S)] at hsub_int; exact hsub_int
    obtain ⟨y, hyO', hyHi⟩ := Set.not_subset.mp hnot
    exact ⟨y, hyO'.1, fun j hj ↦ (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ hyHi)
      (fun h ↦ Set.mem_iInter₂.mp hyO'.2 j h)⟩

private lemma interior_affineSubspace_eq_empty_of_finrank_lt {d : ℕ}
    (A : AffineSubspace ℝ (Fin d → ℝ)) (hfin : Module.finrank ℝ A.direction < d) :
    interior (A : Set (Fin d → ℝ)) = ∅ := by
  by_contra hne
  have hint : (interior (A : Set (Fin d → ℝ))).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  have hdim := affineDim_eq_of_interior_nonempty hint
  rw [Convex.affineDim_def, ← direction_affineSpan ℝ (A : Set (Fin d → ℝ)),
    AffineSubspace.affineSpan_coe] at hdim
  omega

namespace ReluFFNN

/-! ### 2. Full-Dimensional Cells, Dual Graphs, and Hamming Bounds -/

section FullDimCellsAndDualGraph

variable {L : ℕ} (N : ReluFFNN L)

/-- A subset `P ⊆ ℝ^m` is a **full-dimensional activation polyhedron** of `N` if
`P = N.polyhedron s` for some binary pattern `s` and `P` has nonempty interior. -/
@[expose] def IsFullDimPolyhedron (P : Set (Fin N.inputDim → ℝ)) : Prop :=
  (∃ s : N.HiddenNode → Bool, N.polyhedron s = P) ∧ (interior P).Nonempty

lemma isFullDimPolyhedron_def (P : Set (Fin N.inputDim → ℝ)) : N.IsFullDimPolyhedron P =
    ((∃ s : N.HiddenNode → Bool, N.polyhedron s = P) ∧ (interior P).Nonempty) := rfl

/-- The type of full-dimensional polyhedral cells `P` induced by `N`. -/
abbrev FullDimCell : Type := {P : Set (Fin N.inputDim → ℝ) // N.IsFullDimPolyhedron P}

theorem finite_isFullDimPolyhedron : {P | N.IsFullDimPolyhedron P}.Finite :=
  (Set.finite_range N.polyhedron).subset fun _ h ↦ h.1

instance instFiniteFullDimCell : Finite N.FullDimCell :=
  Set.Finite.to_subtype N.finite_isFullDimPolyhedron

/-- Every ReLU feedforward neural network admits at least one full-dimensional polyhedral cell. -/
theorem nonempty_fullDimCell : Nonempty N.FullDimCell :=
  let ⟨s, hs⟩ := nonempty_interior_of_iUnion_of_closed N.isClosed_polyhedron
    N.iUnion_polyhedron_eq_univ
  ⟨⟨N.polyhedron s, ⟨s, rfl⟩, hs⟩⟩

instance instNonemptyFullDimCell : Nonempty N.FullDimCell := N.nonempty_fullDimCell

theorem nonempty_fullDimCell_layer_one (M : ReluFFNN 1) : Nonempty M.FullDimCell :=
  M.nonempty_fullDimCell

/-- Canonical binary activation vector `N.cellBitVec C` of a full-dimensional cell `C`. -/
def cellBitVec (C : N.FullDimCell) : N.HiddenNode → Bool := N.bitVec C.2.2.some

lemma cellBitVec_def (C : N.FullDimCell) : N.cellBitVec C = N.bitVec C.2.2.some := by rfl

/-- Choice-independence: for any `x ∈ interior C.1`, `N.cellBitVec C = N.bitVec x`. -/
theorem cellBitVec_eq_of_mem_interior {C : N.FullDimCell} {x : Fin N.inputDim → ℝ}
    (hx : x ∈ interior C.1) : N.cellBitVec C = N.bitVec x := by
  rw [cellBitVec_def]; obtain ⟨s, hs⟩ := C.2.1
  exact N.bitVec_eq_of_mem_interior_polyhedron (hs.symm ▸ C.2.2.some_mem) (hs.symm ▸ hx)

/-- The polyhedron cut out by `N.cellBitVec C` recovers `C.1`. -/
@[simp] theorem polyhedron_cellBitVec (C : N.FullDimCell) :
    N.polyhedron (N.cellBitVec C) = C.1 := by
  rw [cellBitVec_def]; obtain ⟨s, hs⟩ := C.2.1
  exact (N.polyhedron_bitVec_eq_of_mem_interior_polyhedron (hs.symm ▸ C.2.2.some_mem)).trans hs

/-- Every `N.cellBitVec C` is realized by an input point (`∈ Set.range N.bitVec`). -/
theorem cellBitVec_mem_range (C : N.FullDimCell) : N.cellBitVec C ∈ Set.range N.bitVec :=
  ⟨C.2.2.some, rfl⟩

/-- Distinct full-dimensional cells have distinct binary activation vectors. -/
theorem cellBitVec_injective : Function.Injective N.cellBitVec := fun C₁ C₂ h ↦
  Subtype.ext <| (N.polyhedron_cellBitVec C₁).symm.trans <|
    (congrArg N.polyhedron h).trans (N.polyhedron_cellBitVec C₂)

/-- Distinct full-dimensional cells have disjoint interiors. -/
theorem disjoint_interior_of_ne_cells {C₁ C₂ : N.FullDimCell} (hne : C₁ ≠ C₂) :
    Disjoint (interior C₁.1) (interior C₂.1) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂; apply hne
  exact N.cellBitVec_injective <| (N.cellBitVec_eq_of_mem_interior hx₁).trans
    (N.cellBitVec_eq_of_mem_interior hx₂).symm

/-- Two sets `P₁, P₂` **share a facet** if `P₁ ≠ P₂` and there exists `F` which is a geometric
facet (`Convex.IsFacet`) of both `P₁` and `P₂`. -/
@[expose] def SharesFacet (P₁ P₂ : Set (Fin N.inputDim → ℝ)) : Prop :=
  P₁ ≠ P₂ ∧ ∃ F : Set (Fin N.inputDim → ℝ), Convex.IsFacet P₁ F ∧ Convex.IsFacet P₂ F

lemma sharesFacet_def (P₁ P₂ : Set (Fin N.inputDim → ℝ)) : N.SharesFacet P₁ P₂ =
    (P₁ ≠ P₂ ∧ ∃ F : Set (Fin N.inputDim → ℝ), Convex.IsFacet P₁ F ∧ Convex.IsFacet P₂ F) := rfl

theorem sharesFacet_symm {P₁ P₂ : Set (Fin N.inputDim → ℝ)} (h : N.SharesFacet P₁ P₂) :
    N.SharesFacet P₂ P₁ := ⟨h.1.symm, let ⟨F, hF₁, hF₂⟩ := h.2; ⟨F, hF₂, hF₁⟩⟩

/-- Two sets `P₁, P₂` have a **codimension-1 intersection** if `P₁ ≠ P₂`, `(P₁ ∩ P₂).Nonempty`,
and `Convex.affineDim (P₁ ∩ P₂) + 1 = N.inputDim`. -/
@[expose] def HasCodimOneInter (P₁ P₂ : Set (Fin N.inputDim → ℝ)) : Prop :=
  P₁ ≠ P₂ ∧ (P₁ ∩ P₂).Nonempty ∧ Convex.affineDim (P₁ ∩ P₂) + 1 = N.inputDim

lemma hasCodimOneInter_def (P₁ P₂ : Set (Fin N.inputDim → ℝ)) : N.HasCodimOneInter P₁ P₂ =
    (P₁ ≠ P₂ ∧ (P₁ ∩ P₂).Nonempty ∧ Convex.affineDim (P₁ ∩ P₂) + 1 = N.inputDim) := rfl

theorem hasCodimOneInter_symm {P₁ P₂ : Set (Fin N.inputDim → ℝ)} (h : N.HasCodimOneInter P₁ P₂) :
    N.HasCodimOneInter P₂ P₁ :=
  ⟨h.1.symm, by simpa [inter_comm] using h.2.1, by simpa [inter_comm] using h.2.2⟩

/-- Any two full-dimensional cells `C₁, C₂` sharing a geometric facet have a codimension-1
intersection `C₁.1 ∩ C₂.1`. -/
theorem hasCodimOneInter_of_sharesFacet {C₁ C₂ : N.FullDimCell} (h : N.SharesFacet C₁.1 C₂.1) :
    N.HasCodimOneInter C₁.1 C₂.1 := by
  obtain ⟨hne, F, hF₁, hF₂⟩ := h
  obtain ⟨hF₁_face, hFne, _, hdimF⟩ := Convex.isFacet_iff.mp hF₁
  have hFsub : F ⊆ C₁.1 ∩ C₂.1 := subset_inter (Convex.isFace_iff.mp hF₁_face).subset
    (Convex.isFace_iff.mp (Convex.isFacet_iff.mp hF₂).1).subset
  rw [affineDim_eq_of_interior_nonempty C₁.2.2] at hdimF
  have hle := affineDim_inter_le_sub_one_of_disjoint_interior
    (C₁.2.1.choose_spec ▸ N.convex_polyhedron _) (C₂.2.1.choose_spec ▸ N.convex_polyhedron _)
    (N.disjoint_interior_of_ne_cells (mt (congrArg Subtype.val) hne)) C₁.2.2 C₂.2.2
  have hge : Convex.affineDim F ≤ Convex.affineDim (C₁.1 ∩ C₂.1) := Convex.affineDim_mono hFsub
  exact ⟨hne, hFne.mono hFsub, by omega⟩

/-- Facet-sharing dual graph on `N.FullDimCell`. -/
@[expose] def dualGraph : SimpleGraph N.FullDimCell where
  Adj C₁ C₂ := N.SharesFacet C₁.1 C₂.1
  symm := ⟨fun _ _ h ↦ N.sharesFacet_symm h⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Codimension-1 intersection dual graph on `N.FullDimCell`. -/
@[expose] def codimOneDualGraph : SimpleGraph N.FullDimCell where
  Adj C₁ C₂ := N.HasCodimOneInter C₁.1 C₂.1
  symm := ⟨fun _ _ h ↦ N.hasCodimOneInter_symm h⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma dualGraph_adj_iff (C₁ C₂ : N.FullDimCell) :
    N.dualGraph.Adj C₁ C₂ ↔ N.SharesFacet C₁.1 C₂.1 := Iff.rfl

lemma codimOneDualGraph_adj_iff (C₁ C₂ : N.FullDimCell) :
    N.codimOneDualGraph.Adj C₁ C₂ ↔ N.HasCodimOneInter C₁.1 C₂.1 := Iff.rfl

theorem dualGraph_le_codimOneDualGraph : N.dualGraph ≤ N.codimOneDualGraph :=
  fun _ _ h ↦ N.hasCodimOneInter_of_sharesFacet h

/-- On the intersection `C₁.1 ∩ C₂.1`, `N.pieceAffineMap (N.cellBitVec C₁)` and
`N.pieceAffineMap (N.cellBitVec C₂)` agree pointwise. -/
theorem pieceAffineMap_cellBitVec_eq_on_inter {C₁ C₂ : N.FullDimCell}
    {x : Fin N.inputDim → ℝ} (hx : x ∈ C₁.1 ∩ C₂.1) :
    N.pieceAffineMap (N.cellBitVec C₁) x = N.pieceAffineMap (N.cellBitVec C₂) x :=
  N.pieceAffineMap_eq_on_inter_polyhedron (N.cellBitVec C₁) (N.cellBitVec C₂)
    ⟨(N.polyhedron_cellBitVec C₁).symm ▸ hx.1, (N.polyhedron_cellBitVec C₂).symm ▸ hx.2⟩

/-- On any shared facet `F` of `C₁.1` and `C₂.1`, `N.pieceAffineMap (N.cellBitVec C₁)` and
`N.pieceAffineMap (N.cellBitVec C₂)` agree pointwise. -/
theorem pieceAffineMap_cellBitVec_eq_on_sharedFacet {C₁ C₂ : N.FullDimCell}
    {F : Set (Fin N.inputDim → ℝ)} (hF₁ : Convex.IsFacet C₁.1 F)
    (hF₂ : Convex.IsFacet C₂.1 F) {x : Fin N.inputDim → ℝ} (hx : x ∈ F) :
    N.pieceAffineMap (N.cellBitVec C₁) x = N.pieceAffineMap (N.cellBitVec C₂) x :=
  N.pieceAffineMap_cellBitVec_eq_on_inter
    ⟨(Convex.isFace_iff.mp (Convex.isFacet_iff.mp hF₁).1).subset hx,
     (Convex.isFace_iff.mp (Convex.isFacet_iff.mp hF₂).1).subset hx⟩

/-- General-position condition on `N`: no two distinct hidden nodes `p ≠ q` vanish simultaneously
throughout a nonempty set `S` of affine dimension `N.inputDim - 1` (codimension `1`). -/
@[expose] def NoCodimOneDoubleZero : Prop :=
  ∀ p q : N.HiddenNode, p ≠ q → ∀ S : Set (Fin N.inputDim → ℝ), S.Nonempty →
    (∀ x ∈ S, N.preActivation p.1 x p.2 = 0 ∧ N.preActivation q.1 x q.2 = 0) →
    Convex.affineDim S + 1 < N.inputDim

lemma noCodimOneDoubleZero_def : N.NoCodimOneDoubleZero =
    (∀ p q : N.HiddenNode, p ≠ q → ∀ S : Set (Fin N.inputDim → ℝ), S.Nonempty →
      (∀ x ∈ S, N.preActivation p.1 x p.2 = 0 ∧ N.preActivation q.1 x q.2 = 0) →
      Convex.affineDim S + 1 < N.inputDim) := rfl

private lemma preActivation_eq_zero_of_mem_inter_diff_bit {s₁ s₂ : N.HiddenNode → Bool}
    {x : Fin N.inputDim → ℝ} (hx : x ∈ N.polyhedron s₁ ∩ N.polyhedron s₂)
    {p : N.HiddenNode} (hp : s₁ p ≠ s₂ p) : N.preActivation p.1 x p.2 = 0 := by
  have h₁ := (N.mem_polyhedron_iff.mp hx.1) p; have h₂ := (N.mem_polyhedron_iff.mp hx.2) p
  rw [constraintRow_dotProduct_le_iff, ← N.preActivation_apply_of_mem_polyhedron hx.1] at h₁
  rw [constraintRow_dotProduct_le_iff, ← N.preActivation_apply_of_mem_polyhedron hx.2] at h₂
  cases hs₁ : s₁ p <;> cases hs₂ : s₂ p <;> simp_all <;> linarith

/-- **Repaired Single-Bit-Flip Theorem (general depth)**: under `N.NoCodimOneDoubleZero`, any two
full-dimensional cells with a codimension-1 intersection (and hence any two cells adjacent in
`N.dualGraph`) have Hamming distance exactly `1`. -/
theorem hammingDist_cellBitVec_eq_one_of_hasCodimOneInter (hgp : N.NoCodimOneDoubleZero)
    {C₁ C₂ : N.FullDimCell} (h : N.HasCodimOneInter C₁.1 C₂.1) :
    hammingDist (N.cellBitVec C₁) (N.cellBitVec C₂) = 1 := by
  classical
  have hne : N.cellBitVec C₁ ≠ N.cellBitVec C₂ :=
    fun heq ↦ h.1 (congrArg Subtype.val (N.cellBitVec_injective heq))
  refine Nat.le_antisymm ?_ (hammingDist_pos.mpr hne)
  rw [hammingDist, Finset.card_le_one]; intro p hp q hq
  rw [Finset.mem_filter] at hp hq; by_contra hpq
  have hinter : ∀ x ∈ C₁.1 ∩ C₂.1,
      N.preActivation p.1 x p.2 = 0 ∧ N.preActivation q.1 x q.2 = 0 := fun x hx ↦
    ⟨N.preActivation_eq_zero_of_mem_inter_diff_bit
        ⟨(N.polyhedron_cellBitVec C₁).symm ▸ hx.1, (N.polyhedron_cellBitVec C₂).symm ▸ hx.2⟩ hp.2,
     N.preActivation_eq_zero_of_mem_inter_diff_bit
        ⟨(N.polyhedron_cellBitVec C₁).symm ▸ hx.1, (N.polyhedron_cellBitVec C₂).symm ▸ hx.2⟩ hq.2⟩
  have hlt := hgp p q hpq (C₁.1 ∩ C₂.1) h.2.1 hinter; have hdim := h.2.2; omega

/-- Corollary of `hammingDist_cellBitVec_eq_one_of_hasCodimOneInter` for `N.dualGraph`. -/
theorem hammingDist_cellBitVec_eq_one_of_sharesFacet (hgp : N.NoCodimOneDoubleZero)
    {C₁ C₂ : N.FullDimCell} (h : N.SharesFacet C₁.1 C₂.1) :
    hammingDist (N.cellBitVec C₁) (N.cellBitVec C₂) = 1 :=
  N.hammingDist_cellBitVec_eq_one_of_hasCodimOneInter hgp (N.hasCodimOneInter_of_sharesFacet h)

private lemma even_add_odd_of_hammingDist_eq_one {α : Type*} [Fintype α] {s₁ s₂ : α → Bool}
    (h : hammingDist s₁ s₂ = 1) :
    (Even (∑ p : α, if s₁ p then (1 : ℕ) else 0) ∧
      Odd (∑ p : α, if s₂ p then (1 : ℕ) else 0)) ∨
    (Odd (∑ p : α, if s₁ p then (1 : ℕ) else 0) ∧
      Even (∑ p : α, if s₂ p then (1 : ℕ) else 0)) := by
  classical
  obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp h
  have hne : s₁ p₀ ≠ s₂ p₀ := (Finset.mem_filter.mp
    (hp₀ ▸ Finset.mem_singleton_self p₀ : p₀ ∈ Finset.univ.filter fun p ↦ s₁ p ≠ s₂ p)).2
  have hrest : ∑ p ∈ Finset.univ.erase p₀, (if s₁ p then (1 : ℕ) else 0) =
      ∑ p ∈ Finset.univ.erase p₀, (if s₂ p then (1 : ℕ) else 0) :=
    Finset.sum_congr rfl fun p hp ↦ (eq_or_ne (s₁ p) (s₂ p)).elim (fun h ↦ by rw [h]) fun h ↦
      absurd (Finset.mem_singleton.mp (hp₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩))
        (Finset.ne_of_mem_erase hp)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀), hrest]
  rcases Nat.even_or_odd (∑ p ∈ Finset.univ.erase p₀, if s₂ p then (1 : ℕ) else 0) with
    h2 | h2 <;> cases hb₁ : s₁ p₀ <;> cases hb₂ : s₂ p₀ <;> simp_all

/-- **Repaired Bipartiteness Theorem**: under `N.NoCodimOneDoubleZero`, `N.codimOneDualGraph` is
bipartite with explicit Hamming-weight parity bipartition. -/
theorem isBipartiteWith_codimOneDualGraph (hgp : N.NoCodimOneDoubleZero) :
    N.codimOneDualGraph.IsBipartiteWith
      {C : N.FullDimCell | Even (∑ p : N.HiddenNode, if N.cellBitVec C p then (1 : ℕ) else 0)}
      {C : N.FullDimCell | Odd (∑ p : N.HiddenNode, if N.cellBitVec C p then (1 : ℕ) else 0)} :=
  ⟨Set.disjoint_left.mpr fun _ he ho ↦ (Nat.not_odd_iff_even.mpr he) ho,
   fun _ _ h ↦ even_add_odd_of_hammingDist_eq_one
     (N.hammingDist_cellBitVec_eq_one_of_hasCodimOneInter hgp h)⟩

theorem isBipartite_codimOneDualGraph (hgp : N.NoCodimOneDoubleZero) :
    N.codimOneDualGraph.IsBipartite :=
  (N.isBipartiteWith_codimOneDualGraph hgp).isBipartite

theorem isBipartite_dualGraph (hgp : N.NoCodimOneDoubleZero) : N.dualGraph.IsBipartite :=
  SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr
    ⟨_, _, (N.isBipartiteWith_codimOneDualGraph hgp).disjoint,
      fun _ _ h ↦ (N.isBipartiteWith_codimOneDualGraph hgp).mem_of_adj
        (N.dualGraph_le_codimOneDualGraph h)⟩

private lemma hammingDist_le_walk_length {G : SimpleGraph N.FullDimCell}
    (hadj : ∀ C₁ C₂, G.Adj C₁ C₂ → hammingDist (N.cellBitVec C₁) (N.cellBitVec C₂) = 1)
    {C₁ C₂ : N.FullDimCell} (w : G.Walk C₁ C₂) :
    hammingDist (N.cellBitVec C₁) (N.cellBitVec C₂) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons u v z huv _ ih =>
    have h1 := hadj u v huv
    have htri := hammingDist_triangle (N.cellBitVec u) (N.cellBitVec v) (N.cellBitVec z)
    rw [SimpleGraph.Walk.length_cons]; omega

/-- **Hamming Distance Geodesic Lower Bound**: under `N.NoCodimOneDoubleZero`, for any reachable
pair `C₁, C₂`, `hammingDist (N.cellBitVec C₁) (N.cellBitVec C₂) ≤ N.codimOneDualGraph.dist C₁ C₂`.
-/
theorem hammingDist_le_dist_codimOneDualGraph (hgp : N.NoCodimOneDoubleZero)
    {C₁ C₂ : N.FullDimCell} (hreach : N.codimOneDualGraph.Reachable C₁ C₂) :
    hammingDist (N.cellBitVec C₁) (N.cellBitVec C₂) ≤ N.codimOneDualGraph.dist C₁ C₂ := by
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist; rw [← hw]
  exact N.hammingDist_le_walk_length
    (fun _ _ h ↦ N.hammingDist_cellBitVec_eq_one_of_hasCodimOneInter hgp h) w

/-- **Hamming Distance Geodesic Lower Bound for `dualGraph`**: under `N.NoCodimOneDoubleZero`, for
any reachable pair `C₁, C₂` in `N.dualGraph`, `hammingDist (N.cellBitVec C₁) (N.cellBitVec C₂) ≤
N.dualGraph.dist C₁ C₂`. -/
theorem hammingDist_le_dist_dualGraph (hgp : N.NoCodimOneDoubleZero) {C₁ C₂ : N.FullDimCell}
    (hreach : N.dualGraph.Reachable C₁ C₂) :
    hammingDist (N.cellBitVec C₁) (N.cellBitVec C₂) ≤ N.dualGraph.dist C₁ C₂ := by
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist; rw [← hw]
  exact N.hammingDist_le_walk_length
    (fun _ _ h ↦ N.hammingDist_cellBitVec_eq_one_of_sharesFacet hgp h) w

/-- Under `N.NoCodimOneDoubleZero` (at arbitrary depth `L`), any `N.dualGraph`-edge `C ~ C'` flips
a unique hidden node `p`, and `p` is an active bit of `N.cellBitVec C`. -/
theorem isActiveBit_of_adj (hgp : N.NoCodimOneDoubleZero) {C C' : N.FullDimCell}
    (hadj : N.dualGraph.Adj C C') :
    ∃! p : N.HiddenNode, N.IsActiveBit (N.cellBitVec C) p ∧
      N.cellBitVec C' = Function.update (N.cellBitVec C) p (!(N.cellBitVec C p)) := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp
    (N.hammingDist_cellBitVec_eq_one_of_sharesFacet hgp hadj)
  have hp_ne : N.cellBitVec C p ≠ N.cellBitVec C' p := (Finset.mem_filter.mp
    (hp ▸ Finset.mem_singleton_self p :
      p ∈ Finset.univ.filter fun q ↦ N.cellBitVec C q ≠ N.cellBitVec C' q)).2
  have hupd : N.cellBitVec C' = Function.update (N.cellBitVec C) p (!(N.cellBitVec C p)) := by
    ext q; rcases eq_or_ne q p with rfl | hqp
    · rw [Function.update_self]; cases h1 : N.cellBitVec C q <;>
        cases h2 : N.cellBitVec C' q <;> simp_all
    · rw [Function.update_of_ne hqp]; by_contra hc
      exact hqp (Finset.mem_singleton.mp
        (hp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ q, Ne.symm hc⟩))
  obtain ⟨_, F, hF₁, hF₂⟩ := hadj
  have hFne : F.Nonempty := (Convex.isFacet_iff.mp hF₁).2.1
  have hFsub : F ⊆ C.1 ∩ C'.1 := subset_inter
    (Convex.isFace_iff.mp (Convex.isFacet_iff.mp hF₁).1).subset
    (Convex.isFace_iff.mp (Convex.isFacet_iff.mp hF₂).1).subset
  let s := N.cellBitVec C; have hP : N.polyhedron s = C.1 := N.polyhedron_cellBitVec C
  have hint_hs : (interior (halfspaceInter (N.constraintRow s)
      (N.constraintRHS s))).Nonempty := by rw [← polyhedron_def, hP]; exact C.2.2
  obtain ⟨J, hJ⟩ := exists_isMinimalIrredundantSubset (N.constraintRow s) (N.constraintRHS s)
  have hirr := isIrredundantHalfspaceRep_of_isMinimalIrredundantSubset hint_hs hJ
  have hP_eq : halfspaceInter (fun k : J ↦ N.constraintRow s k.1)
      (fun k : J ↦ N.constraintRHS s k.1) = C.1 := by
    rw [← subPolyhedron_eq_halfspaceInter, hJ.1, ← polyhedron_def, hP]
  obtain ⟨q, hq⟩ := (isFacet_halfspaceInter_iff hirr).mp (hP_eq.symm ▸ hF₁)
  have hFq : halfspaceFacet (N.constraintRow s) (N.constraintRHS s) q.1 = F :=
    (halfspaceFacet_sub_eq hJ.1 q).symm.trans hq.symm
  have hqp : q.1 = p := by
    by_contra hne_qp
    have hboth : ∀ x ∈ F,
        N.preActivation q.1.1 x q.1.2 = 0 ∧ N.preActivation p.1 x p.2 = 0 := fun x hx ↦ by
      have hxP : x ∈ N.polyhedron s := hP.symm ▸ (hFsub hx).1
      have hdot := (mem_halfspaceFacet_iff.mp (hFq.symm ▸ hx :
        x ∈ halfspaceFacet (N.constraintRow s) (N.constraintRHS s) q.1)).2
      rw [constraintRow_def, constraintRHS_def, smul_dotProduct, smul_eq_mul] at hdot
      have hmul : signOfBit (s q.1) * N.preActivation q.1.1 x q.1.2 = 0 := by
        rw [N.preActivation_apply_of_mem_polyhedron hxP q.1.1 q.1.2]; linarith
      exact ⟨(mul_eq_zero.mp hmul).resolve_left (signOfBit_ne_zero _),
        N.preActivation_eq_zero_of_mem_inter_diff_bit
          ⟨hxP, (N.polyhedron_cellBitVec C').symm ▸ (hFsub hx).2⟩ hp_ne⟩
    have hdimF := (Convex.isFacet_iff.mp hF₁).2.2.2
    rw [affineDim_eq_of_interior_nonempty C.2.2] at hdimF
    have hlt := hgp q.1 p hne_qp F hFne hboth; omega
  have hact : N.IsActiveBit s p := by rw [isActiveBit_def, hP, ← hqp, hFq]; exact hF₁
  refine ⟨p, ⟨hact, hupd⟩, fun r ⟨_, hr_upd⟩ ↦ by_contra fun hrp ↦ ?_⟩
  have hr_eq := congrFun hr_upd r
  rw [Function.update_self, hupd, Function.update_of_ne hrp] at hr_eq
  cases hb : N.cellBitVec C r <;> simp [hb] at hr_eq

private lemma continuous_layerOutput (k : Fin (L + 1)) : Continuous (N.layerOutput k) := by
  induction k using Fin.induction with
  | zero => rw [show N.layerOutput 0 = id from funext N.layerOutput_zero]; exact continuous_id
  | succ i ih =>
    have hcomp : ∀ r, Continuous fun x ↦ N.layerOutput i.castSucc x r :=
      fun r ↦ (continuous_apply r).comp ih
    have hpre : Continuous (N.preActivation i) := by
      rw [show N.preActivation i = fun x j ↦
        N.hiddenWeight i j ⬝ᵥ N.layerOutput i.castSucc x + N.hiddenBias i j from
        funext fun x ↦ funext fun j ↦ N.preActivation_apply i x j]
      refine continuous_pi fun j ↦ ?_; simp only [dotProduct]; fun_prop
    rw [show N.layerOutput i.succ = TauCeti.Neuromanifold.reluActivation () ∘ N.preActivation i
      from funext (N.layerOutput_succ i)]
    exact continuous_reluActivation.comp hpre

private lemma continuous_preActivation (p : N.HiddenNode) :
    Continuous fun x ↦ N.preActivation p.1 x p.2 := by
  have hcomp : ∀ r, Continuous fun x ↦ N.layerOutput p.1.castSucc x r :=
    fun r ↦ (continuous_apply r).comp (N.continuous_layerOutput p.1.castSucc)
  simp only [preActivation_apply, dotProduct]; fun_prop

private lemma constraintRow_dotProduct_eq_iff {s : N.HiddenNode → Bool} {p : N.HiddenNode}
    {x : Fin N.inputDim → ℝ} : N.constraintRow s p ⬝ᵥ x = N.constraintRHS s p ↔
      N.effectiveHiddenWeight s p.1 p.2 ⬝ᵥ x + N.effectiveHiddenBias s p.1 p.2 = 0 := by
  rw [constraintRow_def, constraintRHS_def, smul_dotProduct, smul_eq_mul]
  exact ⟨fun h ↦ (mul_eq_zero.mp (by linarith)).resolve_left (signOfBit_ne_zero _),
    fun h ↦ by rw [eq_neg_of_add_eq_zero_left h]⟩

private lemma mem_closure_interior_of_mem_cell {C : N.FullDimCell} {z : Fin N.inputDim → ℝ}
    (hz : z ∈ C.1) : z ∈ closure (interior C.1) := by
  have hconv : Convex ℝ C.1 := (N.polyhedron_cellBitVec C) ▸ N.convex_polyhedron _
  have hcl : IsClosed C.1 := (N.polyhedron_cellBitVec C) ▸ N.isClosed_polyhedron _
  rwa [hconv.closure_interior_eq_closure_of_nonempty_interior C.2.2, hcl.closure_eq]

private lemma eq_of_mem_interior_of_mem_cell {C₀ C : N.FullDimCell} {z : Fin N.inputDim → ℝ}
    (hz_int : z ∈ interior C₀.1) (hzC : z ∈ C.1) : C = C₀ := by
  obtain ⟨x', hx'_C₀, hx'_C⟩ :=
    mem_closure_iff.mp (N.mem_closure_interior_of_mem_cell hzC) _ isOpen_interior hz_int
  by_contra hne; exact (N.disjoint_interior_of_ne_cells hne).notMem_of_mem_left hx'_C hx'_C₀

private lemma effectivePrefix_flipBit_mulVec_add_eq {s : N.HiddenNode → Bool} {p : N.HiddenNode}
    {z : Fin N.inputDim → ℝ}
    (hz : N.effectiveHiddenWeight s p.1 p.2 ⬝ᵥ z + N.effectiveHiddenBias s p.1 p.2 = 0)
    (k : Fin (L + 1)) :
    let s' := Function.update s p (!(s p))
    N.effectivePrefixWeight s' k *ᵥ z + N.effectivePrefixBias s' k =
      N.effectivePrefixWeight s k *ᵥ z + N.effectivePrefixBias s k := by
  intro s'; induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hpre : N.effectiveHiddenWeight s' i *ᵥ z + N.effectiveHiddenBias s' i =
        N.effectiveHiddenWeight s i *ᵥ z + N.effectiveHiddenBias s i := by
      rw [effectiveHiddenWeight_def, effectiveHiddenBias_def, effectiveHiddenWeight_def,
        effectiveHiddenBias_def]
      simp only [← Matrix.mulVec_mulVec, ← add_assoc, ← Matrix.mulVec_add, ih]
    ext j; rw [effectivePrefixWeight_succ, effectivePrefixBias_succ, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_add, Matrix.mulVec_diagonal, hpre, effectivePrefixWeight_succ,
      effectivePrefixBias_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add,
      Matrix.mulVec_diagonal]
    rcases eq_or_ne (⟨i, j⟩ : N.HiddenNode) p with hij | hij
    · have hz_ij : (N.effectiveHiddenWeight s i *ᵥ z + N.effectiveHiddenBias s i) j = 0 := by
        rcases p with ⟨pi, pj⟩; cases hij; exact hz
      change bitToReal (s' ⟨i, j⟩) * _ = bitToReal (s ⟨i, j⟩) * _; rw [hz_ij, mul_zero, mul_zero]
    · dsimp only [s']; rw [Function.update_of_ne hij]

private lemma effectiveHidden_flipBit_dotProduct_eq {s : N.HiddenNode → Bool} {p : N.HiddenNode}
    {z : Fin N.inputDim → ℝ}
    (hz : N.effectiveHiddenWeight s p.1 p.2 ⬝ᵥ z + N.effectiveHiddenBias s p.1 p.2 = 0)
    (q : N.HiddenNode) :
    N.effectiveHiddenWeight (Function.update s p (!(s p))) q.1 q.2 ⬝ᵥ z +
        N.effectiveHiddenBias (Function.update s p (!(s p))) q.1 q.2 =
      N.effectiveHiddenWeight s q.1 q.2 ⬝ᵥ z + N.effectiveHiddenBias s q.1 q.2 := by
  simpa [effectiveHiddenWeight_def, effectiveHiddenBias_def, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mulVec, add_assoc] using congrArg
    (fun v ↦ (N.hiddenWeight q.1 *ᵥ v + N.hiddenBias q.1) q.2)
    (N.effectivePrefix_flipBit_mulVec_add_eq hz q.1.castSucc)

private lemma halfspaceFacet_flipBit_eq (s : N.HiddenNode → Bool) (p : N.HiddenNode) :
    halfspaceFacet (N.constraintRow s) (N.constraintRHS s) p =
      halfspaceFacet (N.constraintRow (Function.update s p (!(s p))))
        (N.constraintRHS (Function.update s p (!(s p)))) p := by
  have hsub : ∀ t : N.HiddenNode → Bool, halfspaceFacet (N.constraintRow t) (N.constraintRHS t) p ⊆
      halfspaceFacet (N.constraintRow (Function.update t p (!(t p))))
        (N.constraintRHS (Function.update t p (!(t p)))) p := fun t z hz ↦ by
    rw [mem_halfspaceFacet_iff] at hz ⊢
    have hp0 := N.constraintRow_dotProduct_eq_iff.mp hz.2
    have hq_eq := N.effectiveHidden_flipBit_dotProduct_eq hp0
    refine ⟨fun q ↦ ?_, N.constraintRow_dotProduct_eq_iff.mpr (by rw [hq_eq p, hp0])⟩
    rw [constraintRow_dotProduct_le_iff, hq_eq q]
    rcases eq_or_ne q p with rfl | hqp
    · rw [hp0, mul_zero]
    · rw [Function.update_of_ne hqp, ← constraintRow_dotProduct_le_iff]; exact hz.1 q
  refine Subset.antisymm (hsub s) ?_
  have hinv : Function.update (Function.update s p (!(s p))) p
      (!(Function.update s p (!(s p)) p)) = s := by
    ext q; rcases eq_or_ne q p with rfl | hq <;> simp [Function.update_of_ne, *]
  conv_rhs => rw [← hinv]
  exact hsub _

private def offNodeOpenNbhd (s : N.HiddenNode → Bool) (p : N.HiddenNode) :
    Set (Fin N.inputDim → ℝ) :=
  {x | ∀ r ≠ p, signOfBit (s r) * N.preActivation r.1 x r.2 < 0}

private lemma isOpen_offNodeOpenNbhd (s : N.HiddenNode → Bool) (p : N.HiddenNode) :
    IsOpen (N.offNodeOpenNbhd s p) := by
  rw [show N.offNodeOpenNbhd s p = ⋂ r : {r : N.HiddenNode // r ≠ p},
      {x | signOfBit (s r.1) * N.preActivation r.1.1 x r.1.2 < 0} by ext x; simp [offNodeOpenNbhd]]
  exact isOpen_iInter_of_finite fun r ↦
    isOpen_lt (continuous_const.mul (N.continuous_preActivation r.1)) continuous_const

private lemma mem_offNodeOpenNbhd_of_mem_polyhedron {s : N.HiddenNode → Bool}
    {p : N.HiddenNode} {y : Fin N.inputDim → ℝ} (hyP : y ∈ N.polyhedron s)
    (hy_ne : ∀ r ≠ p, N.preActivation r.1 y r.2 ≠ 0) : y ∈ N.offNodeOpenNbhd s p := fun r hr ↦ by
  have hle := (N.mem_polyhedron_iff.mp hyP) r
  rw [constraintRow_dotProduct_le_iff, ← N.preActivation_apply_of_mem_polyhedron hyP r.1 r.2] at hle
  exact lt_of_le_of_ne hle (mul_ne_zero (signOfBit_ne_zero _) (hy_ne r hr))

private lemma bitVec_eq_of_mem_offNodeOpenNbhd {s : N.HiddenNode → Bool} {p : N.HiddenNode}
    {x : Fin N.inputDim → ℝ} (hx : x ∈ N.offNodeOpenNbhd s p) {r : N.HiddenNode} (hr : r ≠ p) :
    N.bitVec x r = s r := by
  have hlt := hx r hr
  cases hb : s r <;> simp only [hb, signOfBit_false, signOfBit_true, one_mul, neg_mul,
    neg_lt_zero] at hlt
  · exact N.bitVec_eq_false_iff.mpr hlt.le
  · exact N.bitVec_eq_true_iff.mpr hlt

private lemma preActivation_eq_of_mem_offNodeOpenNbhd {s : N.HiddenNode → Bool} {p : N.HiddenNode}
    {x : Fin N.inputDim → ℝ} (hx : x ∈ N.offNodeOpenNbhd s p) :
    N.preActivation p.1 x p.2 =
      N.effectiveHiddenWeight s p.1 p.2 ⬝ᵥ x + N.effectiveHiddenBias s p.1 p.2 := by
  rw [N.preActivation_apply_of_mem_polyhedron (N.mem_polyhedron_bitVec x) p.1 p.2]
  have hcongr : ∀ i' : Fin L, i' < p.1 → ∀ j, N.bitVec x ⟨i', j⟩ = s ⟨i', j⟩ :=
    fun i' hi' j ↦ N.bitVec_eq_of_mem_offNodeOpenNbhd hx fun heq ↦ hi'.ne (congrArg Sigma.fst heq)
  rw [N.effectiveHiddenWeight_congr hcongr, N.effectiveHiddenBias_congr hcongr]

private lemma bitVec_eq_of_mem_offNodeOpenNbhd_le {s : N.HiddenNode → Bool} {p : N.HiddenNode}
    (hs : s p = false) {x : Fin N.inputDim → ℝ} (hx : x ∈ N.offNodeOpenNbhd s p)
    (hle : N.effectiveHiddenWeight s p.1 p.2 ⬝ᵥ x + N.effectiveHiddenBias s p.1 p.2 ≤ 0) :
    N.bitVec x = s := by
  ext r; rcases eq_or_ne r p with rfl | hr
  · rw [hs, N.bitVec_eq_false_iff, N.preActivation_eq_of_mem_offNodeOpenNbhd hx]; exact hle
  · exact N.bitVec_eq_of_mem_offNodeOpenNbhd hx hr

private lemma bitVec_eq_update_of_mem_offNodeOpenNbhd {s : N.HiddenNode → Bool} {p : N.HiddenNode}
    {b : Bool} {x : Fin N.inputDim → ℝ} (hx : x ∈ N.offNodeOpenNbhd s p)
    (hb : signOfBit b *
      (N.effectiveHiddenWeight s p.1 p.2 ⬝ᵥ x + N.effectiveHiddenBias s p.1 p.2) < 0) :
    N.bitVec x = Function.update s p b := by
  ext r; rcases eq_or_ne r p with rfl | hr
  · rw [Function.update_self]; rw [← N.preActivation_eq_of_mem_offNodeOpenNbhd hx] at hb
    cases b <;> simp only [signOfBit_false, signOfBit_true, one_mul, neg_mul, neg_lt_zero] at hb
    · exact N.bitVec_eq_false_iff.mpr hb.le
    · exact N.bitVec_eq_true_iff.mpr hb
  · rw [Function.update_of_ne hr]; exact N.bitVec_eq_of_mem_offNodeOpenNbhd hx hr

private lemma exists_mem_interior_update_of_offNodeOpenNbhd {s : N.HiddenNode → Bool}
    {p : N.HiddenNode} {y : Fin N.inputDim → ℝ} (hyU : y ∈ N.offNodeOpenNbhd s p)
    (hy0 : N.effectiveHiddenWeight s p.1 p.2 ⬝ᵥ y + N.effectiveHiddenBias s p.1 p.2 = 0)
    (hw₀ : N.effectiveHiddenWeight s p.1 p.2 ≠ 0) (b : Bool) :
    ∃ x' ∈ interior (N.polyhedron (Function.update s p b)),
      N.bitVec x' = Function.update s p b ∧ signOfBit b *
        (N.effectiveHiddenWeight s p.1 p.2 ⬝ᵥ x' + N.effectiveHiddenBias s p.1 p.2) < 0 := by
  let w₀ := N.effectiveHiddenWeight s p.1 p.2; let b₀ := N.effectiveHiddenBias s p.1 p.2
  have hV_sub : N.offNodeOpenNbhd s p ∩ {x | signOfBit b * (w₀ ⬝ᵥ x + b₀) < 0} ⊆
      interior (N.polyhedron (Function.update s p b)) :=
    interior_maximal (fun _ hx ↦ N.mem_polyhedron_of_bitVec_eq
      (N.bitVec_eq_update_of_mem_offNodeOpenNbhd hx.1 hx.2)) ((N.isOpen_offNodeOpenNbhd s p).inter
      (isOpen_lt (continuous_const.mul ((continuous_dotProduct_const w₀).add continuous_const))
        continuous_const))
  obtain ⟨t, ht_pos, ht_mem⟩ :=
    exists_pos_add_smul_mem (N.isOpen_offNodeOpenNbhd s p) hyU ((-signOfBit b) • w₀)
  let x' := y + t • ((-signOfBit b) • w₀)
  have hx'_neg : signOfBit b * (w₀ ⬝ᵥ x' + b₀) < 0 := by
    have hval : signOfBit b * (w₀ ⬝ᵥ x' + b₀) = -(t * (w₀ ⬝ᵥ w₀)) := by
      dsimp only [x']; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]
      calc signOfBit b * (w₀ ⬝ᵥ y + t * (-signOfBit b * (w₀ ⬝ᵥ w₀)) + b₀)
          = signOfBit b * (w₀ ⬝ᵥ y + b₀) - t * (signOfBit b * signOfBit b) * (w₀ ⬝ᵥ w₀) := by ring
        _ = -(t * (w₀ ⬝ᵥ w₀)) := by rw [hy0, mul_zero, zero_sub, signOfBit_mul_self, mul_one]
    rw [hval]; exact neg_lt_zero.mpr (mul_pos ht_pos (dotProduct_self_pos_of_ne_zero hw₀))
  exact ⟨x', hV_sub ⟨ht_mem, hx'_neg⟩,
    N.bitVec_eq_update_of_mem_offNodeOpenNbhd ht_mem hx'_neg, hx'_neg⟩

private lemma exists_facet_point_avoiding_nodes (hgp : N.NoCodimOneDoubleZero)
    {s : N.HiddenNode → Bool} {p : N.HiddenNode}
    (hF_ne : (halfspaceFacet (N.constraintRow s) (N.constraintRHS s) p).Nonempty)
    (hF_dim : Convex.affineDim (halfspaceFacet (N.constraintRow s) (N.constraintRHS s) p) + 1 =
      N.inputDim)
    (S : Finset N.HiddenNode) (hp : p ∉ S) :
    ∃ y ∈ halfspaceFacet (N.constraintRow s) (N.constraintRHS s) p,
      ∀ r ∈ S, N.preActivation r.1 y r.2 ≠ 0 := by
  classical
  let F := halfspaceFacet (N.constraintRow s) (N.constraintRHS s) p
  have hp_zero : ∀ z ∈ F, N.preActivation p.1 z p.2 = 0 := fun z hz ↦
    (N.preActivation_apply_of_mem_polyhedron (mem_halfspaceFacet_iff.mp hz).1 p.1 p.2).trans
      (N.constraintRow_dotProduct_eq_iff.mp (mem_halfspaceFacet_iff.mp hz).2)
  induction S using Finset.induction with
  | empty => obtain ⟨y, hy⟩ := hF_ne; exact ⟨y, hy, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert q S _ ih =>
    have hqp : q ≠ p := fun h ↦ hp (h ▸ Finset.mem_insert_self q S)
    obtain ⟨y, hyF, hyS⟩ := ih (fun h ↦ hp (Finset.mem_insert_of_mem h))
    by_cases hyq : N.preActivation q.1 y q.2 ≠ 0
    · exact ⟨y, hyF, fun r hr ↦ (Finset.mem_insert.mp hr).elim (fun h ↦ h ▸ hyq) (hyS r)⟩
    · push Not at hyq
      obtain ⟨xq, hxqF, hxq_ne⟩ : ∃ xq ∈ F, N.preActivation q.1 xq q.2 ≠ 0 := by
        by_contra hno; push Not at hno
        exact (hgp q p hqp F hF_ne fun z hz ↦ ⟨hno z hz, hp_zero z hz⟩).ne hF_dim
      let γ : ℝ → Fin N.inputDim → ℝ := fun t ↦ (1 - t) • y + t • xq
      have hγ : Continuous γ := by fun_prop
      have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ r ∈ S, N.preActivation r.1 (γ t) r.2 ≠ 0 :=
        (Filter.eventually_all_finset S).mpr fun r hr ↦ ((N.continuous_preActivation r).comp
          hγ).continuousAt.eventually_ne (by simpa [γ] using hyS r hr)
      obtain ⟨t, ht0, ht1, htS⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
        (((eventually_lt_nhds zero_lt_one).and hev).filter_mono nhdsWithin_le_nhds)).exists
      have hγF : γ t ∈ F := convex_halfspaceFacet (N.constraintRow s) (N.constraintRHS s) p
        hyF hxqF (sub_nonneg.mpr ht1.le) (mem_Ioi.mp ht0).le (by ring)
      have hpre_t : N.preActivation q.1 (γ t) q.2 = t * N.preActivation q.1 xq q.2 := by
        have hy_val : N.effectiveHiddenWeight s q.1 q.2 ⬝ᵥ y + N.effectiveHiddenBias s q.1 q.2 =
            0 := (N.preActivation_apply_of_mem_polyhedron (mem_halfspaceFacet_iff.mp hyF).1
              q.1 q.2).symm.trans hyq
        rw [N.preActivation_apply_of_mem_polyhedron (mem_halfspaceFacet_iff.mp hγF).1 q.1 q.2,
          N.preActivation_apply_of_mem_polyhedron (mem_halfspaceFacet_iff.mp hxqF).1 q.1 q.2]
        dsimp only [γ]; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
          smul_eq_mul]; linear_combination (1 - t) * hy_val
      refine ⟨γ t, hγF, fun r hr ↦ (Finset.mem_insert.mp hr).elim ?_ (htS r)⟩
      rintro rfl; rw [hpre_t]; exact mul_ne_zero (mem_Ioi.mp ht0).ne' hxq_ne

/-- **Active-Bit Neighbor Existence (general depth)**: under `N.NoCodimOneDoubleZero` (for
arbitrary `L : ℕ`), every active bit `p` of a full-dimensional cell `C` yields an adjacent
full-dimensional cell `C'` whose bit vector flips only `p`. -/
theorem exists_adj_of_isActiveBit (hgp : N.NoCodimOneDoubleZero) {C : N.FullDimCell}
    {p : N.HiddenNode} (hact : N.IsActiveBit (N.cellBitVec C) p) :
    ∃ C' : N.FullDimCell,
      N.cellBitVec C' = Function.update (N.cellBitVec C) p (!(N.cellBitVec C p)) ∧
      N.dualGraph.Adj C C' := by
  classical
  let s := N.cellBitVec C; let s' := Function.update s p (!(s p))
  let F := halfspaceFacet (N.constraintRow s) (N.constraintRHS s) p
  have hP : N.polyhedron s = C.1 := N.polyhedron_cellBitVec C
  have hact' : Convex.IsFacet C.1 F := hP ▸ hact
  obtain ⟨_, hF_ne, hF_neC, hF_dim⟩ := Convex.isFacet_iff.mp hact'
  rw [affineDim_eq_of_interior_nonempty C.2.2] at hF_dim
  have hw₀ : N.effectiveHiddenWeight s p.1 p.2 ≠ 0 := N.constraintRow_ne_zero_iff.mp fun h0 ↦ by
    obtain ⟨y₀, hy₀⟩ := hF_ne
    have hrhs : N.constraintRHS s p = 0 := by
      have h := (mem_halfspaceFacet_iff.mp hy₀).2; simp [h0] at h; exact h.symm
    apply hF_neC; rw [← hP]; ext z; simp [F, mem_halfspaceFacet_iff, h0, hrhs]
  obtain ⟨y, hyF, hy_er⟩ := N.exists_facet_point_avoiding_nodes hgp hF_ne hF_dim
    (Finset.univ.erase p) (Finset.notMem_erase p Finset.univ)
  have hyU : y ∈ N.offNodeOpenNbhd s p := N.mem_offNodeOpenNbhd_of_mem_polyhedron
    (mem_halfspaceFacet_iff.mp hyF).1 fun r hr ↦ hy_er r (Finset.mem_erase.mpr ⟨hr,
      Finset.mem_univ r⟩)
  obtain ⟨x', hx'_int, hx'_bit, hx'_neg⟩ := N.exists_mem_interior_update_of_offNodeOpenNbhd hyU
    (N.constraintRow_dotProduct_eq_iff.mp (mem_halfspaceFacet_iff.mp hyF).2) hw₀ (!(s p))
  let C' : N.FullDimCell := ⟨N.polyhedron s', ⟨s', rfl⟩, ⟨x', hx'_int⟩⟩
  have hx'_not_C : x' ∉ C.1 := fun hx'C ↦ by
    have hle := (N.mem_polyhedron_iff.mp (hP.symm ▸ hx'C : x' ∈ N.polyhedron s)) p
    rw [constraintRow_dotProduct_le_iff] at hle; rw [signOfBit_not] at hx'_neg; linarith
  have hF_eq : F = halfspaceFacet (N.constraintRow s') (N.constraintRHS s') p :=
    N.halfspaceFacet_flipBit_eq s p
  have hF_facet' : Convex.IsFacet C'.1 F := Convex.isFacet_iff.mpr
    ⟨by rw [hF_eq]; change Convex.IsFace (N.polyhedron s') _; rw [polyhedron_def]
        exact isFace_halfspaceFacet_of_nonempty (hF_eq ▸ hF_ne),
     hF_ne, fun h ↦ hx'_not_C (hP ▸ (mem_halfspaceFacet_iff.mp
       (h.symm ▸ (interior_subset hx'_int : x' ∈ C'.1))).1),
     by rwa [affineDim_eq_of_interior_nonempty C'.2.2]⟩
  exact ⟨C', (N.cellBitVec_eq_of_mem_interior hx'_int).trans hx'_bit,
    fun h ↦ hx'_not_C (h ▸ interior_subset hx'_int), F, hact', hF_facet'⟩

private lemma exists_open_nbhd_reachable_pair (hgp : N.NoCodimOneDoubleZero)
    {z : Fin N.inputDim → ℝ}
    (hz : ∀ p q : N.HiddenNode, p ≠ q →
      ¬ (N.preActivation p.1 z p.2 = 0 ∧ N.preActivation q.1 z q.2 = 0)) :
    ∃ (U : Set (Fin N.inputDim → ℝ)) (C₀ C₁' : N.FullDimCell),
      IsOpen U ∧ z ∈ U ∧ (C₀ = C₁' ∨ N.dualGraph.Adj C₀ C₁') ∧
        U ⊆ C₀.1 ∪ C₁'.1 ∧ ∀ C : N.FullDimCell, z ∈ C.1 → C = C₀ ∨ C = C₁' := by
  classical
  let s₀ := N.bitVec z
  have of_int (hz_int : z ∈ interior (N.polyhedron s₀)) :
      ∃ U C₀ C₁', IsOpen U ∧ z ∈ U ∧ (C₀ = C₁' ∨ N.dualGraph.Adj C₀ C₁') ∧
        U ⊆ C₀.1 ∪ C₁'.1 ∧ ∀ C, z ∈ C.1 → C = C₀ ∨ C = C₁' :=
    let C₀ : N.FullDimCell := ⟨N.polyhedron s₀, ⟨s₀, rfl⟩, ⟨z, hz_int⟩⟩
    ⟨interior C₀.1, C₀, C₀, isOpen_interior, hz_int, Or.inl rfl,
      fun _ hx ↦ Or.inl (interior_subset hx),
      fun C hC ↦ Or.inl (N.eq_of_mem_interior_of_mem_cell hz_int hC)⟩
  by_cases hzero : ∃ p₀ : N.HiddenNode, N.preActivation p₀.1 z p₀.2 = 0
  · obtain ⟨p₀, hp₀⟩ := hzero
    have hz_ne : ∀ r ≠ p₀, N.preActivation r.1 z r.2 ≠ 0 := fun r hr h0 ↦ hz r p₀ hr ⟨h0, hp₀⟩
    have hs₀_false : s₀ p₀ = false := N.bitVec_eq_false_iff.mpr hp₀.le
    have hzP : z ∈ N.polyhedron s₀ := N.mem_polyhedron_bitVec z
    have hzU : z ∈ N.offNodeOpenNbhd s₀ p₀ := N.mem_offNodeOpenNbhd_of_mem_polyhedron hzP hz_ne
    let w₀ := N.effectiveHiddenWeight s₀ p₀.1 p₀.2; let b₀ := N.effectiveHiddenBias s₀ p₀.1 p₀.2
    have hz0 : w₀ ⬝ᵥ z + b₀ = 0 :=
      (N.preActivation_apply_of_mem_polyhedron hzP p₀.1 p₀.2).symm.trans hp₀
    by_cases hw₀ : w₀ = 0
    · have hb₀ : b₀ = 0 := by rw [hw₀, zero_dotProduct, zero_add] at hz0; exact hz0
      exact of_int <| interior_maximal (fun x hx ↦
        N.mem_polyhedron_of_bitVec_eq (N.bitVec_eq_of_mem_offNodeOpenNbhd_le hs₀_false hx (by
          change w₀ ⬝ᵥ x + b₀ ≤ 0; rw [hw₀, hb₀, zero_dotProduct, add_zero])))
        (N.isOpen_offNodeOpenNbhd s₀ p₀) hzU
    · obtain ⟨x_f, hx_f_int, hx_f_bit, hx_f_neg⟩ :=
        N.exists_mem_interior_update_of_offNodeOpenNbhd hzU hz0 hw₀ false
      rw [Function.update_eq_self_iff.mpr hs₀_false.symm] at hx_f_int hx_f_bit
      let C₀ : N.FullDimCell := ⟨N.polyhedron s₀, ⟨s₀, rfl⟩, ⟨x_f, hx_f_int⟩⟩
      have hC₀_bit : N.cellBitVec C₀ = s₀ :=
        (N.cellBitVec_eq_of_mem_interior hx_f_int).trans hx_f_bit
      let F := halfspaceFacet (N.constraintRow s₀) (N.constraintRHS s₀) p₀
      have hzF : z ∈ F := mem_halfspaceFacet_iff.mpr
        ⟨N.mem_polyhedron_iff.mp hzP, N.constraintRow_dotProduct_eq_iff.mpr hz0⟩
      have hF_sub : F ⊆ {x | w₀ ⬝ᵥ x + b₀ = 0} :=
        fun _ hx ↦ N.constraintRow_dotProduct_eq_iff.mp (mem_halfspaceFacet_iff.mp hx).2
      have hvec : vectorSpan ℝ F = LinearMap.ker (dotProductDual w₀).toLinearMap := by
        refine le_antisymm ?_ fun v hv ↦ ?_
        · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
          change dotProductDual w₀ (x - y) = 0
          rw [map_sub, dotProductDual_apply, dotProductDual_apply]
          linarith [show w₀ ⬝ᵥ x + b₀ = 0 from hF_sub hx, show w₀ ⬝ᵥ y + b₀ = 0 from hF_sub hy]
        · have hfv : w₀ ⬝ᵥ v = 0 := by simpa [dotProductDual_apply] using hv
          obtain ⟨t, ht_pos, htU⟩ := exists_pos_add_smul_mem (N.isOpen_offNodeOpenNbhd s₀ p₀) hzU v
          have htH : w₀ ⬝ᵥ (z + t • v) + b₀ = 0 := by
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hfv, mul_zero, add_zero, hz0]
          have htF : z + t • v ∈ F := mem_halfspaceFacet_iff.mpr
            ⟨N.mem_polyhedron_iff.mp (N.mem_polyhedron_of_bitVec_eq
              (N.bitVec_eq_of_mem_offNodeOpenNbhd_le hs₀_false htU htH.le)),
              N.constraintRow_dotProduct_eq_iff.mpr htH⟩
          have hsmul := (vectorSpan ℝ F).smul_mem t⁻¹ (by
            simpa [vsub_eq_sub, add_sub_cancel_left] using vsub_mem_vectorSpan ℝ htF hzF)
          rwa [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at hsmul
      have hF_dim := affineDim_eq_sub_one_of_vectorSpan_eq_ker hw₀ hvec
      have hF_facet : Convex.IsFacet C₀.1 F := Convex.isFacet_iff.mpr
        ⟨by change Convex.IsFace (N.polyhedron s₀) F; rw [polyhedron_def]
            exact isFace_halfspaceFacet_of_nonempty ⟨z, hzF⟩,
         ⟨z, hzF⟩, fun h ↦ by
           have hx0 := hF_sub (by rw [h]; exact interior_subset hx_f_int)
           rw [signOfBit_false, one_mul] at hx_f_neg
           change w₀ ⬝ᵥ x_f + b₀ < 0 at hx_f_neg; exact hx0.not_lt hx_f_neg,
         by rwa [affineDim_eq_of_interior_nonempty C₀.2.2]⟩
      obtain ⟨C₁', hC₁'_bit, hadj⟩ := N.exists_adj_of_isActiveBit hgp
        (by rw [isActiveBit_def, hC₀_bit]; exact hF_facet : N.IsActiveBit (N.cellBitVec C₀) p₀)
      have hC₁'_eq : N.cellBitVec C₁' = Function.update s₀ p₀ true := by
        rw [hC₁'_bit, hC₀_bit, hs₀_false]; rfl
      refine ⟨N.offNodeOpenNbhd s₀ p₀, C₀, C₁', N.isOpen_offNodeOpenNbhd s₀ p₀, hzU,
        Or.inr hadj, fun x hxU ↦ ?_, fun C hC ↦ ?_⟩
      · by_cases hxle : w₀ ⬝ᵥ x + b₀ ≤ 0
        · exact Or.inl (N.mem_polyhedron_of_bitVec_eq
            (N.bitVec_eq_of_mem_offNodeOpenNbhd_le hs₀_false hxU hxle))
        · have hxgt : signOfBit true * (w₀ ⬝ᵥ x + b₀) < 0 := by
            rw [signOfBit_true, neg_mul, one_mul, neg_lt_zero]; exact lt_of_not_ge hxle
          have hxP' := N.mem_polyhedron_of_bitVec_eq
            (N.bitVec_eq_update_of_mem_offNodeOpenNbhd hxU hxgt)
          rw [← hC₁'_eq, N.polyhedron_cellBitVec C₁'] at hxP'; exact Or.inr hxP'
      · obtain ⟨x', hx'_U, hx'_int⟩ := mem_closure_iff.mp (N.mem_closure_interior_of_mem_cell hC)
          (N.offNodeOpenNbhd s₀ p₀) (N.isOpen_offNodeOpenNbhd s₀ p₀) hzU
        have hx'_bit : N.cellBitVec C = N.bitVec x' := N.cellBitVec_eq_of_mem_interior hx'_int
        cases hb : N.bitVec x' p₀
        · refine Or.inl (N.cellBitVec_injective ?_); rw [hx'_bit, hC₀_bit]
          ext r; rcases eq_or_ne r p₀ with rfl | hr
          · exact hb.trans hs₀_false.symm
          · exact N.bitVec_eq_of_mem_offNodeOpenNbhd hx'_U hr
        · refine Or.inr (N.cellBitVec_injective ?_); rw [hx'_bit, hC₁'_eq]
          ext r; rcases eq_or_ne r p₀ with rfl | hr
          · simp [hb]
          · simp [hr, N.bitVec_eq_of_mem_offNodeOpenNbhd hx'_U hr]
  · push Not at hzero
    exact of_int <| interior_maximal
      (fun x hx ↦ N.mem_polyhedron_of_bitVec_eq <| by
        ext p; have hp : signOfBit (s₀ p) * N.preActivation p.1 x p.2 < 0 := (mem_iInter.mp hx) p
        cases hb : s₀ p <;> simp only [hb, signOfBit_false, signOfBit_true, one_mul, neg_mul,
          neg_lt_zero] at hp
        · exact N.bitVec_eq_false_iff.mpr hp.le
        · exact N.bitVec_eq_true_iff.mpr hp)
      (isOpen_iInter_of_finite fun p ↦
        isOpen_lt (continuous_const.mul (N.continuous_preActivation p)) continuous_const)
      (mem_iInter.mpr fun p ↦ lt_of_le_of_ne (by
        have hle := (N.mem_polyhedron_iff.mp (N.mem_polyhedron_bitVec z)) p
        rwa [constraintRow_dotProduct_le_iff,
          ← N.preActivation_apply_of_mem_polyhedron (N.mem_polyhedron_bitVec z) p.1 p.2] at hle)
        (mul_ne_zero (signOfBit_ne_zero _) (hzero p)))

/-- **Dual-Graph Connectedness (general depth)**: under `N.NoCodimOneDoubleZero` (for arbitrary
`L : ℕ`), `N.dualGraph` is connected. -/
theorem connected_dualGraph (hgp : N.NoCodimOneDoubleZero) : N.dualGraph.Connected := by
  classical
  refine ⟨fun C₁ C₂ ↦ ?_⟩
  let S (τ : (N.HiddenNode → Bool) × N.HiddenNode × N.HiddenNode) : Set (Fin N.inputDim → ℝ) :=
    {x ∈ N.polyhedron τ.1 |
      N.effectiveHiddenWeight τ.1 τ.2.1.1 τ.2.1.2 ⬝ᵥ x +
        N.effectiveHiddenBias τ.1 τ.2.1.1 τ.2.1.2 = 0 ∧
      N.effectiveHiddenWeight τ.1 τ.2.2.1 τ.2.2.2 ⬝ᵥ x +
        N.effectiveHiddenBias τ.1 τ.2.2.1 τ.2.2.2 = 0}
  let Bad := Finset.univ.filter fun τ ↦ τ.2.1 ≠ τ.2.2 ∧ (S τ).Nonempty
  let H (τ) : AffineSubspace ℝ (Fin N.inputDim → ℝ) := affineSpan ℝ (S τ)
  have hH_dim : ∀ τ ∈ Bad, Module.finrank ℝ (H τ).direction + 1 < N.inputDim := by
    intro τ hτ; obtain ⟨hne, hneS⟩ := (Finset.mem_filter.mp hτ).2
    have hlt := hgp τ.2.1 τ.2.2 hne (S τ) hneS fun x hx ↦
      ⟨(N.preActivation_apply_of_mem_polyhedron hx.1 _ _).trans hx.2.1,
       (N.preActivation_apply_of_mem_polyhedron hx.1 _ _).trans hx.2.2⟩
    rwa [Convex.affineDim_def, ← direction_affineSpan ℝ (S τ)] at hlt
  obtain ⟨y₁, hy₁_int, hy₁_out⟩ := exists_mem_open_forall_notMem isOpen_interior C₁.2.2 Bad
    (fun τ ↦ (H τ : Set (Fin N.inputDim → ℝ)))
    (fun _ _ ↦ AffineSubspace.isClosed_of_finiteDimensional _)
    fun τ hτ ↦ interior_affineSubspace_eq_empty_of_finrank_lt (H τ) (by have := hH_dim τ hτ; omega)
  let K (τ) : AffineSubspace ℝ (Fin N.inputDim → ℝ) :=
    affineSpan ℝ (insert y₁ (H τ : Set (Fin N.inputDim → ℝ)))
  obtain ⟨y₂, hy₂_int, hy₂_out⟩ := exists_mem_open_forall_notMem isOpen_interior C₂.2.2 Bad
    (fun τ ↦ (K τ : Set (Fin N.inputDim → ℝ)))
    (fun _ _ ↦ AffineSubspace.isClosed_of_finiteDimensional _) fun τ hτ ↦
    interior_affineSubspace_eq_empty_of_finrank_lt (K τ) (by
      have hle := finrank_vectorSpan_insert_le (H τ) y₁
      rw [← direction_affineSpan ℝ] at hle; exact hle.trans_lt (hH_dim τ hτ))
  let γ : ℝ → Fin N.inputDim → ℝ := fun t ↦ (1 - t) • y₁ + t • y₂
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_atMostOne : ∀ t : ℝ, ∀ p q : N.HiddenNode, p ≠ q →
      ¬ (N.preActivation p.1 (γ t) p.2 = 0 ∧ N.preActivation q.1 (γ t) q.2 = 0) := by
    intro t p q hpq ⟨hp0, hq0⟩
    let τ : (N.HiddenNode → Bool) × N.HiddenNode × N.HiddenNode := (N.bitVec (γ t), p, q)
    have hγS : γ t ∈ S τ := ⟨N.mem_polyhedron_bitVec (γ t),
      (N.preActivation_apply_of_mem_polyhedron (N.mem_polyhedron_bitVec (γ t)) p.1 p.2).symm.trans
        hp0,
      (N.preActivation_apply_of_mem_polyhedron (N.mem_polyhedron_bitVec (γ t)) q.1 q.2).symm.trans
        hq0⟩
    have hτ : τ ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hpq, ⟨γ t, hγS⟩⟩
    have hγH : γ t ∈ (H τ : Set (Fin N.inputDim → ℝ)) := subset_affineSpan ℝ (S τ) hγS
    by_cases ht0 : t = 0
    · rw [ht0] at hγH; exact hy₁_out τ hτ (by simpa [γ] using hγH)
    · have hy₁K : y₁ ∈ (K τ : Set _) := subset_affineSpan ℝ _ (Set.mem_insert y₁ _)
      have hγK : γ t ∈ (K τ : Set _) := subset_affineSpan ℝ _ (Set.mem_insert_of_mem y₁ hγH)
      have hy₂_eq : t⁻¹ • (γ t -ᵥ y₁) +ᵥ y₁ = y₂ := by
        ext k; simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, γ]; field_simp; ring
      exact hy₂_out τ hτ (hy₂_eq ▸ AffineSubspace.vadd_mem_of_mem_direction
        ((K τ).direction.smul_mem t⁻¹ (AffineSubspace.vsub_mem_direction hγK hy₁K)) hy₁K)
  let R : Set ℝ := {t | ∃ C : N.FullDimCell, γ t ∈ C.1 ∧ N.dualGraph.Reachable C₁ C}
  have hR_closed : IsClosed (R ∩ Icc (0 : ℝ) 1) := by
    rw [show R ∩ Icc (0 : ℝ) 1 =
        ⋃ C ∈ {C : N.FullDimCell | N.dualGraph.Reachable C₁ C}, (γ ⁻¹' C.1 ∩ Icc 0 1) by
      ext t; simp [R]; tauto]
    exact (Set.toFinite _).isClosed_biUnion fun C _ ↦
      ((N.polyhedron_cellBitVec C ▸ N.isClosed_polyhedron _).preimage hγ_cont).inter isClosed_Icc
  have h0 : (0 : ℝ) ∈ R :=
    ⟨C₁, by simpa [γ] using interior_subset hy₁_int, SimpleGraph.Reachable.refl C₁⟩
  have hgt : ∀ t ∈ R ∩ Ico (0 : ℝ) 1, R ∈ 𝓝[>] t := by
    intro t ⟨⟨Cstar, hCstar_mem, hCstar_reach⟩, _⟩
    obtain ⟨U, C₀, C₁', hU_open, hzU, hpair, hU_sub, hcells⟩ :=
      N.exists_open_nbhd_reachable_pair hgp (hγ_atMostOne t)
    have hreach₀ : N.dualGraph.Reachable C₁ C₀ := by
      rcases hcells Cstar hCstar_mem with rfl | rfl
      · exact hCstar_reach
      · rcases hpair with rfl | hadj
        exacts [hCstar_reach, hCstar_reach.trans hadj.symm.reachable]
    have hreach₁ : N.dualGraph.Reachable C₁ C₁' := by
      rcases hpair with rfl | hadj
      exacts [hreach₀, hreach₀.trans hadj.reachable]
    refine mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
      ((hU_open.preimage hγ_cont).mem_nhds hzU) fun u hu ↦ ?_)
    rcases hU_sub hu with hu₀ | hu₁
    exacts [⟨C₀, hu₀, hreach₀⟩, ⟨C₁', hu₁, hreach₁⟩]
  obtain ⟨Cend, hCend_mem, hCend_reach⟩ :=
    hR_closed.Icc_subset_of_forall_mem_nhdsWithin h0 hgt (right_mem_Icc.mpr zero_le_one)
  exact (N.eq_of_mem_interior_of_mem_cell hy₂_int (by simpa [γ] using hCend_mem)) ▸ hCend_reach

end FullDimCellsAndDualGraph

/-! ### 3. Exact 1-Hidden-Layer Correspondence, Connectedness, and Geodesics -/

section OneHiddenLayerExact

private lemma preActivation_layerOne_eq (N : ReluFFNN 1) (z : Fin N.inputDim → ℝ)
    (j : Fin (N.hiddenWidth 0)) : N.preActivation 0 z j =
    (N.hiddenWeight 0 j : Fin N.inputDim → ℝ) ⬝ᵥ z + N.hiddenBias 0 j := by
  simp [preActivation_apply]

private lemma constraintRow_layerOne_eq (N : ReluFFNN 1) (s : N.HiddenNode → Bool)
    (j : Fin (N.hiddenWidth 0)) : N.constraintRow s ⟨0, j⟩ =
    signOfBit (s ⟨0, j⟩) • (N.hiddenWeight 0 j : Fin N.inputDim → ℝ) := by
  rw [constraintRow_def, effectiveHiddenWeight_zero]

private lemma constraintRHS_layerOne_eq (N : ReluFFNN 1) (s : N.HiddenNode → Bool)
    (j : Fin (N.hiddenWidth 0)) : N.constraintRHS s ⟨0, j⟩ =
    signOfBit (s ⟨0, j⟩) * (-N.hiddenBias 0 j) := by
  rw [constraintRHS_def, effectiveHiddenBias_zero]

private lemma constraintRow_dotProduct_le_layerOne_iff (N : ReluFFNN 1)
    (s : N.HiddenNode → Bool) (j : Fin (N.hiddenWidth 0)) (x : Fin N.inputDim → ℝ) :
    N.constraintRow s ⟨0, j⟩ ⬝ᵥ x ≤ N.constraintRHS s ⟨0, j⟩ ↔
      signOfBit (s ⟨0, j⟩) * N.preActivation 0 x j ≤ 0 := by
  rw [constraintRow_dotProduct_le_iff, effectiveHiddenWeight_zero, effectiveHiddenBias_zero,
    ← preActivation_layerOne_eq]

private lemma constraintRow_dotProduct_lt_layerOne_iff (N : ReluFFNN 1)
    (s : N.HiddenNode → Bool) (j : Fin (N.hiddenWidth 0)) (x : Fin N.inputDim → ℝ) :
    N.constraintRow s ⟨0, j⟩ ⬝ᵥ x < N.constraintRHS s ⟨0, j⟩ ↔
      signOfBit (s ⟨0, j⟩) * N.preActivation 0 x j < 0 := by
  rw [constraintRow_dotProduct_lt_iff, effectiveHiddenWeight_zero, effectiveHiddenBias_zero,
    ← preActivation_layerOne_eq]

/-- Membership characterization for `N.polyhedron s` in a 1-hidden-layer ReLU network. -/
theorem mem_polyhedron_layerOne_iff (N : ReluFFNN 1) (s : N.HiddenNode → Bool)
    (x : Fin N.inputDim → ℝ) :
    x ∈ N.polyhedron s ↔
      ∀ j : Fin (N.hiddenWidth 0), signOfBit (s ⟨0, j⟩) * N.preActivation 0 x j ≤ 0 := by
  rw [ReluFFNN.mem_polyhedron_iff]
  exact ⟨fun h j ↦ (constraintRow_dotProduct_le_layerOne_iff N s j x).mp (h ⟨0, j⟩),
    fun h ⟨i, j⟩ ↦ by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact (constraintRow_dotProduct_le_layerOne_iff N s j x).mpr (h j)⟩

/-- Interior membership characterization for `N.polyhedron s` in a 1-hidden-layer ReLU network
with nonzero hidden weight rows. -/
theorem mem_interior_polyhedron_layerOne_iff (N : ReluFFNN 1)
    (hw : ∀ j : Fin (N.hiddenWidth 0), N.hiddenWeight 0 j ≠ 0) (s : N.HiddenNode → Bool)
    (x : Fin N.inputDim → ℝ) :
    x ∈ interior (N.polyhedron s) ↔
      ∀ j : Fin (N.hiddenWidth 0), signOfBit (s ⟨0, j⟩) * N.preActivation 0 x j < 0 := by
  rw [ReluFFNN.mem_interior_polyhedron_iff]
  refine ⟨fun ⟨_, hlt⟩ j ↦ (constraintRow_dotProduct_lt_layerOne_iff N s j x).mp (hlt ⟨0, j⟩
      (N.constraintRow_ne_zero_iff.mpr (by rw [effectiveHiddenWeight_zero]; exact hw j))),
    fun h ↦ ⟨(mem_polyhedron_layerOne_iff N s x).mpr (fun j ↦ (h j).le), fun ⟨i, j⟩ _ ↦ by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact (constraintRow_dotProduct_lt_layerOne_iff N s j x).mpr (h j)⟩⟩

/-- For `N : ReluFFNN 1` with nonzero hidden weights and `NoCodimOneDoubleZero`, no two distinct
constraint rows are positive scalar multiples of one another. -/
theorem pairwiseNonPosProportional_layerOne (N : ReluFFNN 1)
    (hw : ∀ j : Fin (N.hiddenWidth 0), N.hiddenWeight 0 j ≠ 0)
    (hgp : N.NoCodimOneDoubleZero) (s : N.HiddenNode → Bool) :
    PairwiseNonPosProportional (N.constraintRow s) (N.constraintRHS s) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne ⟨r, _, hrow, hRHS⟩
  obtain rfl : i₁ = 0 := Subsingleton.elim i₁ 0
  obtain rfl : i₂ = 0 := Subsingleton.elim i₂ 0
  rw [constraintRow_layerOne_eq, constraintRow_layerOne_eq] at hrow
  rw [constraintRHS_layerOne_eq, constraintRHS_layerOne_eq] at hRHS
  have hw₁ := hw j₁
  let H := {x : Fin N.inputDim → ℝ | N.preActivation 0 x j₁ = 0}
  have hH_ne : H.Nonempty := by
    let v : Fin N.inputDim → ℝ := N.hiddenWeight 0 j₁
    refine ⟨((-N.hiddenBias 0 j₁) / (v ⬝ᵥ v)) • v, ?_⟩
    rw [mem_ofPred_eq, preActivation_layerOne_eq, dotProduct_smul, smul_eq_mul]
    dsimp [v]; rw [div_mul_cancel₀ _ (dotProduct_self_pos_of_ne_zero hw₁).ne']; ring
  have hH_both : ∀ x ∈ H, N.preActivation 0 x j₁ = 0 ∧ N.preActivation 0 x j₂ = 0 := fun x hx ↦ by
    have hx₁ : N.hiddenWeight 0 j₁ ⬝ᵥ x + N.hiddenBias 0 j₁ = 0 :=
      (preActivation_layerOne_eq N x j₁).symm.trans hx
    have hdot := congrArg (· ⬝ᵥ x) hrow
    rw [smul_dotProduct, smul_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hdot
    have hmul : signOfBit (s ⟨0, j₂⟩) * (N.hiddenWeight 0 j₂ ⬝ᵥ x + N.hiddenBias 0 j₂) = 0 := by
      linear_combination hdot - hRHS + r * signOfBit (s ⟨0, j₁⟩) * hx₁
    exact ⟨hx, (preActivation_layerOne_eq N x j₂).trans
      ((mul_eq_zero.mp hmul).resolve_left (signOfBit_ne_zero _))⟩
  have hH_dim : Convex.affineDim H + 1 = N.inputDim := by
    let f := dotProductDual (N.hiddenWeight 0 j₁)
    have hf_ne : f ≠ 0 := fun h0 ↦ hw₁ (funext fun k ↦ by
      simpa [f, dotProductDual_apply, dotProduct_single] using
        DFunLike.congr_fun h0 (Pi.single k (1 : ℝ)))
    obtain ⟨x₀, hx₀⟩ := hH_ne
    have hvec : vectorSpan ℝ H = LinearMap.ker f.toLinearMap := by
      refine le_antisymm ?_ fun v hv ↦ ?_
      · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
        change f (x - y) = 0; rw [map_sub, dotProductDual_apply, dotProductDual_apply]
        linarith [(preActivation_layerOne_eq N x j₁).symm.trans hx,
          (preActivation_layerOne_eq N y j₁).symm.trans hy]
      · have hfv : N.hiddenWeight 0 j₁ ⬝ᵥ v = 0 := by simpa [f, dotProductDual_apply] using hv
        have hx₀v : x₀ + v ∈ H := by
          rw [mem_ofPred_eq, preActivation_layerOne_eq, dotProduct_add, hfv, add_zero]
          exact (preActivation_layerOne_eq N x₀ j₁).symm.trans hx₀
        simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hx₀v hx₀
    have hker := Module.Dual.finrank_ker_add_one_of_ne_zero (f := f.toLinearMap) fun h0 ↦ hf_ne
      (ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun h0 x)
    rw [Module.finrank_pi, Fintype.card_fin] at hker; rw [Convex.affineDim_def, hvec]; exact hker
  have hlt := hgp ⟨0, j₁⟩ ⟨0, j₂⟩ hne H hH_ne hH_both; omega

/-- Every active bit of a full-dimensional cell `C` in a 1-hidden-layer network (with nonzero
hidden weights and `NoCodimOneDoubleZero`) yields an adjacent full-dimensional cell `C'` whose
bit vector flips only that bit. -/
theorem exists_adj_of_isActiveBit_layer_one (N : ReluFFNN 1)
    (hw : ∀ j : Fin (N.hiddenWidth 0), N.hiddenWeight 0 j ≠ 0)
    (hgp : N.NoCodimOneDoubleZero) {C : N.FullDimCell} {j₀ : Fin (N.hiddenWidth 0)}
    (hact : N.IsActiveBit (N.cellBitVec C) ⟨0, j₀⟩) :
    ∃ C' : N.FullDimCell,
      N.cellBitVec C' =
        Function.update (N.cellBitVec C) ⟨0, j₀⟩ (!(N.cellBitVec C ⟨0, j₀⟩)) ∧
      N.dualGraph.Adj C C' := by
  classical
  let s := N.cellBitVec C; have hP : N.polyhedron s = C.1 := N.polyhedron_cellBitVec C
  have hint_hs : (interior (halfspaceInter (N.constraintRow s)
      (N.constraintRHS s))).Nonempty := by rw [← polyhedron_def, hP]; exact C.2.2
  obtain ⟨J, hJ⟩ := exists_isMinimalIrredundantSubset (N.constraintRow s) (N.constraintRHS s)
  have hprop := pairwiseNonPosProportional_layerOne N hw hgp s
  have hj₀_mem : ⟨0, j₀⟩ ∈ J :=
    (N.isActiveBitIn_iff_isActiveBit (hP.symm ▸ C.2.2) hprop hJ ⟨0, j₀⟩).mpr hact
  have hirr := isIrredundantHalfspaceRep_of_isMinimalIrredundantSubset hint_hs hJ
  obtain ⟨p, hpk, hpj⟩ := hirr.2.2 ⟨⟨0, j₀⟩, hj₀_mem⟩
  have hpk' : N.constraintRow s ⟨0, j₀⟩ ⬝ᵥ p = N.constraintRHS s ⟨0, j₀⟩ := hpk
  have hp_j0 : N.hiddenWeight 0 j₀ ⬝ᵥ p + N.hiddenBias 0 j₀ = 0 := by
    rw [constraintRow_layerOne_eq, constraintRHS_layerOne_eq, smul_dotProduct, smul_eq_mul]
      at hpk'
    exact (mul_eq_zero.mp (by linarith)).resolve_left (signOfBit_ne_zero _)
  have hpP : p ∈ N.polyhedron s := by
    rw [polyhedron_def, ← hJ.1, mem_subPolyhedron_iff]; intro q hqJ
    exact (eq_or_ne q ⟨0, j₀⟩).elim (fun h ↦ h ▸ hpk'.le)
      fun h ↦ (hpj ⟨q, hqJ⟩ fun h' ↦ h (congrArg Subtype.val h')).le
  have hlt_all : ∀ j ≠ j₀, N.constraintRow s ⟨0, j⟩ ⬝ᵥ p < N.constraintRHS s ⟨0, j⟩ := by
    intro j hjk; by_cases hjJ : (⟨0, j⟩ : N.HiddenNode) ∈ J
    · exact hpj ⟨⟨0, j⟩, hjJ⟩ fun h ↦ hjk (Fin.ext (congrArg (fun x : J ↦ x.1.2.1) h))
    · refine lt_of_le_of_ne ((N.mem_polyhedron_iff.mp hpP) ⟨0, j⟩) fun heq ↦ ?_
      have hsub : halfspaceFacet (N.constraintRow s) (N.constraintRHS s) ⟨0, j₀⟩ ⊆
          halfspaceFacet (N.constraintRow s) (N.constraintRHS s) ⟨0, j⟩ := fun y hy ↦ by
        obtain ⟨t, ht_pos, ht_lt⟩ := exists_pos_forall_lt (J.attach.erase ⟨⟨0, j₀⟩, hj₀_mem⟩)
          (fun q ↦ N.constraintRow s q.1) (fun q ↦ N.constraintRHS s q.1) (v := p - y)
          fun q hq ↦ hpj q (Finset.ne_of_mem_erase hq)
        have hmem_s : p + t • (p - y) ∈ N.polyhedron s := by
          rw [polyhedron_def, ← hJ.1, mem_subPolyhedron_iff]; intro q hqJ
          rcases eq_or_ne q ⟨0, j₀⟩ with rfl | hq0
          · rw [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul, hpk', hy.2,
              sub_self, mul_zero, add_zero]
          · exact (ht_lt ⟨q, hqJ⟩ (Finset.mem_erase.mpr
              ⟨fun h ↦ hq0 (congrArg Subtype.val h), Finset.mem_attach _ _⟩)).le
        have hle := (N.mem_polyhedron_iff.mp hmem_s) ⟨0, j⟩
        rw [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul, heq] at hle
        exact ⟨hy.1, le_antisymm (mem_halfspaceInter_iff.mp hy.1 ⟨0, j⟩) (by nlinarith [ht_pos])⟩
      exact hprop ⟨0, j₀⟩ ⟨0, j⟩ (fun h ↦ hjk (by cases h; rfl))
        (exists_pos_proportional_of_same_facet hint_hs hJ ⟨⟨0, j₀⟩, hj₀_mem⟩
          (N.constraintRow_ne_zero_iff.mpr (by rw [effectiveHiddenWeight_zero]; exact hw j)) hsub)
  let dir : Fin N.inputDim → ℝ := (-signOfBit (!(s ⟨0, j₀⟩))) • N.hiddenWeight 0 j₀
  have hdir_sign : signOfBit (!(s ⟨0, j₀⟩)) * (N.hiddenWeight 0 j₀ ⬝ᵥ dir) < 0 := by
    rw [dotProduct_smul, smul_eq_mul, signOfBit_not]
    nlinarith [signOfBit_mul_self (s ⟨0, j₀⟩), dotProduct_self_pos_of_ne_zero (hw j₀)]
  let s' : N.HiddenNode → Bool := Function.update s ⟨0, j₀⟩ (!(s ⟨0, j₀⟩))
  have hs'_self : s' ⟨0, j₀⟩ = !(s ⟨0, j₀⟩) := Function.update_self ..
  have hs'_ne : ∀ {j}, j ≠ j₀ → s' ⟨0, j⟩ = s ⟨0, j⟩ := fun {j} hj ↦
    Function.update_of_ne (fun h ↦ hj (by cases h; rfl)) _ s
  obtain ⟨t, ht_pos, ht_lt⟩ := exists_pos_forall_lt (Finset.univ.erase j₀)
    (fun j ↦ N.constraintRow s' ⟨0, j⟩) (fun j ↦ N.constraintRHS s' ⟨0, j⟩) (v := dir)
    fun j hj ↦ by
      have hne := Finset.ne_of_mem_erase hj
      rw [constraintRow_layerOne_eq, constraintRHS_layerOne_eq, hs'_ne hne,
        ← constraintRow_layerOne_eq, ← constraintRHS_layerOne_eq]; exact hlt_all j hne
  let x' := p + t • dir
  have hpre_x' : N.preActivation 0 x' j₀ = t * (N.hiddenWeight 0 j₀ ⬝ᵥ dir) := by
    rw [preActivation_layerOne_eq, dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith
  have hx'_int : x' ∈ interior (N.polyhedron s') := by
    refine (mem_interior_polyhedron_layerOne_iff N hw s' x').mpr fun j ↦ ?_
    rcases eq_or_ne j j₀ with rfl | hj
    · rw [hpre_x', hs'_self]; nlinarith [ht_pos, hdir_sign]
    · exact (constraintRow_dotProduct_lt_layerOne_iff N s' j x').mp
        (ht_lt j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
  let C' : N.FullDimCell := ⟨N.polyhedron s', ⟨s', rfl⟩, ⟨x', hx'_int⟩⟩
  have hbit_C' : N.cellBitVec C' = s' := by
    rw [N.cellBitVec_eq_of_mem_interior hx'_int]; ext ⟨i, j⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hstrict := (mem_interior_polyhedron_layerOne_iff N hw s' x').mp hx'_int j
    cases hsj : s' ⟨0, j⟩ <;> simp only [hsj, signOfBit_false, signOfBit_true, one_mul,
      neg_mul, neg_neg_iff_pos] at hstrict
    · exact N.bitVec_mk_eq_false_iff.mpr hstrict.le
    · exact N.bitVec_mk_eq_true_iff.mpr hstrict
  have hx'_not_C : x' ∉ C.1 := fun hxC ↦ by
    have h1 := (mem_polyhedron_layerOne_iff N s x').mp (hP.symm ▸ hxC) j₀
    rw [hpre_x'] at h1; rw [signOfBit_not] at hdir_sign; nlinarith [ht_pos]
  let F := halfspaceFacet (N.constraintRow s) (N.constraintRHS s) ⟨0, j₀⟩
  have heq_iff : ∀ y, N.constraintRow s' ⟨0, j₀⟩ ⬝ᵥ y = N.constraintRHS s' ⟨0, j₀⟩ ↔
      N.constraintRow s ⟨0, j₀⟩ ⬝ᵥ y = N.constraintRHS s ⟨0, j₀⟩ := fun y ↦ by
    rw [constraintRow_layerOne_eq, constraintRHS_layerOne_eq, hs'_self, signOfBit_not, neg_smul,
      neg_dotProduct, neg_mul, neg_inj, ← constraintRow_layerOne_eq, ← constraintRHS_layerOne_eq]
  have hF_eq : F = halfspaceFacet (N.constraintRow s') (N.constraintRHS s') ⟨0, j₀⟩ := by
    ext y; simp only [F, mem_halfspaceFacet_iff, heq_iff]
    refine and_congr_left fun hy0 ↦ forall_congr' fun ⟨i, j⟩ ↦ ?_
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rcases eq_or_ne j j₀ with rfl | hj
    · exact ⟨fun _ ↦ ((heq_iff y).mpr hy0).le, fun _ ↦ hy0.le⟩
    · rw [constraintRow_layerOne_eq, constraintRHS_layerOne_eq, constraintRow_layerOne_eq,
        constraintRHS_layerOne_eq, hs'_ne hj]
  have hF_face : Convex.IsFace C'.1 F := by
    rw [hF_eq, Convex.isFace_iff]; intro _
    refine ⟨dotProductDual (N.constraintRow s' ⟨0, j₀⟩), ?_⟩
    dsimp only [C']; rw [polyhedron_def]; ext y
    simp only [mem_halfspaceFacet_iff, mem_halfspaceInter_iff, mem_ofPred_eq,
      dotProductDual_apply]
    refine and_congr_right fun hyC ↦ ⟨fun heq z hz ↦ heq ▸ hz ⟨0, j₀⟩, fun hmax ↦ ?_⟩
    have hpF' : p ∈ halfspaceFacet (N.constraintRow s') (N.constraintRHS s') ⟨0, j₀⟩ :=
      hF_eq ▸ ⟨hpP, hpk'⟩
    exact le_antisymm (hyC ⟨0, j₀⟩) (hpF'.2 ▸ hmax p hpF'.1)
  have hdimF := (Convex.isFacet_iff.mp hact).2.2.2
  rw [hP, affineDim_eq_of_interior_nonempty C.2.2] at hdimF
  exact ⟨C', hbit_C', fun heq ↦ hx'_not_C (heq ▸ interior_subset hx'_int), F, hP ▸ hact,
    Convex.isFacet_iff.mpr ⟨hF_face, ⟨p, mem_halfspaceFacet_iff.mpr ⟨hpP, hpk⟩⟩,
      fun heq ↦ hx'_not_C (hP ▸ (mem_halfspaceFacet_iff.mp
        (heq.symm ▸ (interior_subset hx'_int : x' ∈ C'.1))).1),
      by rwa [affineDim_eq_of_interior_nonempty C'.2.2]⟩⟩

/-- Every edge `N.dualGraph.Adj C C'` in a 1-hidden-layer network with `NoCodimOneDoubleZero`
flips a unique hidden node `p` (`p.1 = 0`), and `p` is an active bit of `N.cellBitVec C`. -/
theorem isActiveBit_of_adj_layer_one (N : ReluFFNN 1) (hgp : N.NoCodimOneDoubleZero)
    {C C' : N.FullDimCell} (hadj : N.dualGraph.Adj C C') :
    ∃! p : N.HiddenNode, p.1 = 0 ∧ N.IsActiveBit (N.cellBitVec C) p ∧
      N.cellBitVec C' = Function.update (N.cellBitVec C) p (!(N.cellBitVec C p)) := by
  obtain ⟨p, ⟨hact, hupd⟩, huniq⟩ := N.isActiveBit_of_adj hgp hadj
  exact ⟨p, ⟨Subsingleton.elim p.1 0, hact, hupd⟩, fun q ⟨_, hq⟩ ↦ huniq q hq⟩

private lemma exists_adj_towards_cell_layerOne (N : ReluFFNN 1)
    (hw : ∀ j : Fin (N.hiddenWidth 0), N.hiddenWeight 0 j ≠ 0)
    (hgp : N.NoCodimOneDoubleZero) {C₁ C₂ : N.FullDimCell} (hne : C₁ ≠ C₂) :
    ∃ C' : N.FullDimCell, N.dualGraph.Adj C₁ C' ∧
      hammingDist (N.cellBitVec C') (N.cellBitVec C₂) + 1 =
        hammingDist (N.cellBitVec C₁) (N.cellBitVec C₂) := by
  classical
  let s₁ := N.cellBitVec C₁; let s₂ := N.cellBitVec C₂
  have hP₁ : N.polyhedron s₁ = C₁.1 := N.polyhedron_cellBitVec C₁
  obtain ⟨J, hJ⟩ := exists_isMinimalIrredundantSubset (N.constraintRow s₁) (N.constraintRHS s₁)
  have hprop := pairwiseNonPosProportional_layerOne N hw hgp s₁
  obtain ⟨x₂, hx₂_int⟩ := C₂.2.2
  have hex_diff : ∃ j₀ : Fin (N.hiddenWidth 0),
      (⟨0, j₀⟩ : N.HiddenNode) ∈ J ∧ s₁ ⟨0, j₀⟩ ≠ s₂ ⟨0, j₀⟩ := by
    by_contra hno; push Not at hno
    have hx₂_s₂ : ∀ j, signOfBit (s₂ ⟨0, j⟩) * N.preActivation 0 x₂ j < 0 :=
      (mem_interior_polyhedron_layerOne_iff N hw s₂ x₂).mp
        ((N.polyhedron_cellBitVec C₂).symm ▸ hx₂_int)
    have hx₂_P₁ : x₂ ∈ C₁.1 := by
      rw [← hP₁, polyhedron_def, ← hJ.1, mem_subPolyhedron_iff]
      intro ⟨i, j⟩ hij; obtain rfl : i = 0 := Subsingleton.elim i 0
      exact (constraintRow_dotProduct_le_layerOne_iff N s₁ j x₂).mpr
        (by rw [hno j hij]; exact (hx₂_s₂ j).le)
    refine (N.disjoint_interior_of_ne_cells hne).notMem_of_mem_right hx₂_int
      ((hP₁ ▸ mem_interior_polyhedron_layerOne_iff N hw s₁ x₂).mpr fun j ↦ ?_)
    by_cases hjJ : (⟨0, j⟩ : N.HiddenNode) ∈ J
    · rw [hno j hjJ]; exact hx₂_s₂ j
    · refine lt_of_le_of_ne ((mem_polyhedron_layerOne_iff N s₁ x₂).mp (hP₁.symm ▸ hx₂_P₁) j)
        fun heq ↦ lt_irrefl (0 : ℝ) ?_
      have hstrict := hx₂_s₂ j
      rwa [(mul_eq_zero.mp heq).resolve_left (signOfBit_ne_zero _), mul_zero] at hstrict
  obtain ⟨j₀, hj₀_mem, hj₀_diff⟩ := hex_diff
  have hact : N.IsActiveBit s₁ ⟨0, j₀⟩ :=
    (N.isActiveBitIn_iff_isActiveBit (hP₁.symm ▸ C₁.2.2) hprop hJ ⟨0, j₀⟩).mp hj₀_mem
  obtain ⟨C', hbit', hadj⟩ := exists_adj_of_isActiveBit_layer_one N hw hgp hact
  refine ⟨C', hadj, ?_⟩
  have hcard : Finset.univ.filter (fun p : N.HiddenNode ↦ N.cellBitVec C' p ≠ s₂ p) =
      (Finset.univ.filter (fun p : N.HiddenNode ↦ s₁ p ≠ s₂ p)).erase ⟨0, j₀⟩ := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hbit']
    rcases eq_or_ne p ⟨0, j₀⟩ with rfl | hp
    · simp only [Function.update_self, ne_eq]
      cases hs₁ : s₁ ⟨0, j₀⟩ <;> cases hs₂ : s₂ ⟨0, j₀⟩ <;> simp_all [s₁, s₂]
    · simp only [Function.update_of_ne hp]; exact ⟨fun h ↦ ⟨hp, h⟩, fun ⟨_, h⟩ ↦ h⟩
  have hmem : (⟨0, j₀⟩ : N.HiddenNode) ∈ Finset.univ.filter (fun p ↦ s₁ p ≠ s₂ p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_diff⟩
  rw [hammingDist, hammingDist, hcard, Finset.card_erase_of_mem hmem]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_, hmem⟩)

/-- Clean pairwise equivalence for 1-hidden-layer networks: `N.SharesFacet C₁.1 C₂.1 ↔
hammingDist (N.cellBitVec C₁) (N.cellBitVec C₂) = 1`. -/
theorem sharesFacet_iff_hammingDist_eq_one_layer_one' (N : ReluFFNN 1)
    (hw : ∀ j : Fin (N.hiddenWidth 0), N.hiddenWeight 0 j ≠ 0)
    (hgp : N.NoCodimOneDoubleZero) (C₁ C₂ : N.FullDimCell) :
    N.SharesFacet C₁.1 C₂.1 ↔ hammingDist (N.cellBitVec C₁) (N.cellBitVec C₂) = 1 :=
  ⟨N.hammingDist_cellBitVec_eq_one_of_sharesFacet hgp, fun hham ↦ by
    obtain ⟨C', hadj, hstep⟩ :=
      exists_adj_towards_cell_layerOne N hw hgp (fun (h : C₁ = C₂) ↦ by simp [h] at hham)
    have hzero : hammingDist (N.cellBitVec C') (N.cellBitVec C₂) = 0 := by omega
    rw [hammingDist_eq_zero] at hzero; rwa [← N.cellBitVec_injective hzero]⟩

/-- **Exact Facet-Sharing vs. Hamming-1 Equivalence (1-hidden-layer)**: for `N : ReluFFNN 1` with
nonzero hidden weights and `NoCodimOneDoubleZero`, two full-dimensional cells share a facet iff
they have a codimension-1 intersection and Hamming distance `1`. -/
theorem sharesFacet_iff_hammingDist_eq_one_layer_one (N : ReluFFNN 1)
    (hw : ∀ j : Fin (N.hiddenWidth 0), N.hiddenWeight 0 j ≠ 0)
    (hgp : N.NoCodimOneDoubleZero) (C₁ C₂ : N.FullDimCell) :
    N.SharesFacet C₁.1 C₂.1 ↔ N.HasCodimOneInter C₁.1 C₂.1 ∧
      hammingDist (N.cellBitVec C₁) (N.cellBitVec C₂) = 1 :=
  ⟨fun h ↦ ⟨N.hasCodimOneInter_of_sharesFacet h,
      N.hammingDist_cellBitVec_eq_one_of_sharesFacet hgp h⟩,
   fun ⟨_, hham⟩ ↦ (N.sharesFacet_iff_hammingDist_eq_one_layer_one' hw hgp C₁ C₂).mpr hham⟩

/-- **Dual-Graph Connectedness (1-hidden-layer)**: for `N : ReluFFNN 1` with nonzero hidden
weights and `NoCodimOneDoubleZero`, `N.dualGraph` is connected. -/
theorem connected_dualGraph_layer_one (N : ReluFFNN 1)
    (hw : ∀ j : Fin (N.hiddenWidth 0), N.hiddenWeight 0 j ≠ 0)
    (hgp : N.NoCodimOneDoubleZero) : N.dualGraph.Connected := by
  refine ⟨fun C₁ C₂ ↦ ?_⟩
  induction hd : hammingDist (N.cellBitVec C₁) (N.cellBitVec C₂) generalizing C₁ with
  | zero => rw [hammingDist_eq_zero] at hd; rw [N.cellBitVec_injective hd]
  | succ k ih =>
    obtain ⟨C', hadj, hstep⟩ :=
      exists_adj_towards_cell_layerOne N hw hgp (fun (h : C₁ = C₂) ↦ by simp [h] at hd)
    exact hadj.reachable.trans (ih C' (by omega))

/-- **Exact Geodesic Distance Equality (1-hidden-layer)**: for `N : ReluFFNN 1` with nonzero
hidden weights and `NoCodimOneDoubleZero`, shortest-path distance in `N.dualGraph` equals Hamming
distance for all full-dimensional cells `C₁, C₂`. -/
theorem dist_dualGraph_eq_hammingDist_layer_one (N : ReluFFNN 1)
    (hw : ∀ j : Fin (N.hiddenWidth 0), N.hiddenWeight 0 j ≠ 0)
    (hgp : N.NoCodimOneDoubleZero) (C₁ C₂ : N.FullDimCell) :
    N.dualGraph.dist C₁ C₂ = hammingDist (N.cellBitVec C₁) (N.cellBitVec C₂) := by
  have hconn := N.connected_dualGraph_layer_one hw hgp
  refine le_antisymm ?_ (N.hammingDist_le_dist_dualGraph hgp (hconn C₁ C₂))
  induction hd : hammingDist (N.cellBitVec C₁) (N.cellBitVec C₂) generalizing C₁ with
  | zero => rw [hammingDist_eq_zero] at hd; rw [N.cellBitVec_injective hd]; simp
  | succ k ih =>
    obtain ⟨C', hadj, _⟩ :=
      exists_adj_towards_cell_layerOne N hw hgp (fun (h : C₁ = C₂) ↦ by simp [h] at hd)
    have h1 : N.dualGraph.dist C₁ C' = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have htri := (hconn C' C₂).dist_triangle_right C₁
    have ih' := ih C' (by omega); omega

end OneHiddenLayerExact

end ReluFFNN

end Papers.arxiv_2306_17418
