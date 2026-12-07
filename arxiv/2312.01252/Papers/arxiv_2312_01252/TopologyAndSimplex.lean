module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Fleischmann, Guillermo A. Gamboa Q.,
   Karthik C. S., Josef Matějka, Jakub Petr, "On Steiner Trees of the Regular Simplex",
   arXiv:2312.01252, https://arxiv.org/abs/2312.01252. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SemiRegularTree.SemiRegular
public import PaperLib.Combinatorics.SimpleGraph.SemiRegularTree.SteinerTopology
public import Papers.arxiv_2312_01252.Defs

import PaperLib.Combinatorics.SimpleGraph.SemiRegularTree.Extremality
import Papers.arxiv_2312_01252.CoordinateBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Sections 4 and 5.1: Conjectured Topologies, Chemical Graph Indices, and Simplex Symmetries

This module formalizes Section 4 (`arxiv.tex:303-387`) and Section 5.1 (`arxiv.tex:388-559`) of
Fleischmann, Gamboa, Karthik C. S., Matějka, and Petr, *On Steiner Trees of the Regular Simplex*
(`arXiv:2312.01252`), proved under standard Lean axioms:

1. **Section 4 — Good binary trees, terminal Wiener index, and semi-regularity**:
   * **Claim 4.1 (`arxiv.tex:336-338`)**: existence and uniqueness up to `BinaryTree.TreeIso` of
     good binary trees of height `k + 1` on `d` leaves (`claim_4_1_unique_goodBinary`);
   * **Wiener and terminal Wiener indices (`arxiv.tex:356-365`)**: `wienerIndex`,
     `terminalWienerIndex`, and edge-cut identity `eq_4_1_terminalWienerIndex_sum_edge_cuts`;
   * **Theorem 4.2 (`arxiv.tex:368-370`, Székely–Wang–Wu / Humphries–Wu)**: unique minimization of
     the terminal Wiener index by `(BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph`
     (`thm_4_3_unique_min_terminalWienerIndex`);
   * **Theorem 4.3 (`arxiv.tex:384-386`, Humphries–Wu)**: exact characterization of semi-regular
     full Steiner topologies (`thm_4_5_unique_semiRegular_fullSteiner`).
2. **Section 5.1 — Structural properties of Steiner trees of the regular simplex**:
   * **Definition 5.1 (`arxiv.tex:398-400`)**: `extendingLine`;
   * **Definition 5.2 (`arxiv.tex:416-424`)**: `vertexBinaryLabel`;
   * **Observation 5.2 (`arxiv.tex:430-439`)** and **Lemma 5.1 (`arxiv.tex:403-410`)**:
     child-swap topology-preserving coordinate permutations
     (`obs_5_4_swap_children_automorphism`) and coordinate equality plus centroid collinearity for
     induced full binary subtrees (`lem_5_2_induced_fullBinary_symmetries`);
   * **Corollary 5.3 (`arxiv.tex:466-468`)**: all terminals of an optimal Steiner
     tree of the regular `n`-simplex (`2 ≤ n`) are leaves (`cor_5_5_terminals_are_leaves`), paired
     with the fixed-topology counterexample `cor_5_5_counterexample_fixed_topology`;
   * **Lemma 5.4 (`arxiv.tex:474-477`)**, **Corollary 5.5 (`arxiv.tex:487-489`)**,
     **Theorem 5.6 (`arxiv.tex:500-502`)**, and **Remark 5.7 (`arxiv.tex:557-559`)**:
     simplex-face ray-exit dichotomy and the strict `1 / √3` terminal-to-Steiner edge lower bound.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_01252

open PaperLib PaperLib.EuclideanGeometry PaperLib.SimpleGraph

/-! ### 1. Section 4: Good Binary Trees, Terminal Wiener Index, and Semi-Regularity -/

/-- **Claim 4.1 (`arxiv.tex:336-338`)**:
for `k ≥ 1` (and more generally `k ≥ 0`) and `2^k < d ≤ 2^{k+1}` leaf nodes, there exists a good
binary tree of height `k + 1` with `d` leaves, unique up to planar subtree-swap isomorphism
`BinaryTree.TreeIso`. -/
theorem claim_4_1_unique_goodBinary {k d : ℕ} (_hk : 1 ≤ k)
    (hgt : 2 ^ k < d) (hle : d ≤ 2 ^ (k + 1)) :
    ∃ t : BinaryTree, t.IsGoodBinary (k + 1) ∧ t.leafCount = d ∧
      ∀ t' : BinaryTree, t'.IsGoodBinary (k + 1) → t'.leafCount = d →
        BinaryTree.TreeIso t' t :=
  BinaryTree.exists_isGoodBinary_and_unique_up_to_iso hgt hle

/-- Wiener index `W(G)` of a finite simple graph (`arxiv.tex:358`). -/
public abbrev graphWienerIndex {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) : ℕ :=
  wienerIndex G

/-- Terminal Wiener index `Γ(G)` of a finite simple graph (`arxiv.tex:364`). -/
public abbrev graphTerminalWienerIndex {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) : ℕ :=
  terminalWienerIndex G

/-- **Equation (4.1) (`arxiv.tex:364`, Gutman–Furtula–Petrović 2009)**:
for any finite tree `G`, the terminal Wiener index equals the sum over edges `(u, v) ∈ E(G)` of the
product of leaf counts `|ℓ(C_u)| * |ℓ(C_v)|` in the two edge-cut components. -/
theorem eq_4_1_terminalWienerIndex_sum_edge_cuts {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} (hG : G.IsTree) :
    terminalWienerIndex G =
      (by classical exact ∑ e ∈ G.edgeFinset, edgeLeafCutProd G e) :=
  terminalWienerIndex_eq_sum_leaf_edge_cuts hG

/-- **Theorem 4.2 (Lower Bound; `arxiv.tex:368-370`, Humphries–Wu 2013 / Székely–Wang–Wu 2011)**:
for `2^k < d ≤ 2^{k+1}`, `(BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph` has terminal Wiener
index at most that of every full Steiner topology with `d` leaves. -/
theorem thm_4_3_terminalWienerIndex_le {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} (hfull : IsFullSteinerTopology G) {k d : ℕ}
    (hd : (by classical exact (leafFinset G).card) = d)
    (hgt : 2 ^ k < d) (hle : d ≤ 2 ^ (k + 1)) :
    terminalWienerIndex (BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph ≤
      terminalWienerIndex G :=
  terminalWienerIndex_goodUnrooted_le hfull hd hgt hle

/-- **Theorem 4.2 (`arxiv.tex:368-370`, Humphries–Wu 2013 / Székely–Wang–Wu 2011)**:
among all full Steiner topologies on `V` with `d` leaves (`2^k < d ≤ 2^{k+1}`), `G` minimizes the
terminal Wiener index if and only if `G` is isomorphic to
`(BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph`. -/
theorem thm_4_3_unique_min_terminalWienerIndex {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} (hfull : IsFullSteinerTopology G) {k d : ℕ}
    (hd : (by classical exact (leafFinset G).card) = d)
    (hgt : 2 ^ k < d) (hle : d ≤ 2 ^ (k + 1)) :
    (∀ H : _root_.SimpleGraph V, IsFullSteinerTopology H →
        (by classical exact (leafFinset H).card) = d →
        terminalWienerIndex G ≤ terminalWienerIndex H) ↔
      Nonempty (G ≃g (BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph) :=
  min_terminalWienerIndex_iff_iso_goodUnrooted hfull hd hgt hle

/-- **Theorem 4.3 (`arxiv.tex:384-386`, Humphries–Wu 2013)**:
for `2^k < d ≤ 2^{k+1}`, a finite simple graph `G` with `d` leaves is a semi-regular full Steiner
topology if and only if `G` is isomorphic to `(BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph`.
-/
theorem thm_4_5_unique_semiRegular_fullSteiner {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} {k d : ℕ}
    (hd : (by classical exact (leafFinset G).card) = d)
    (hgt : 2 ^ k < d) (hle : d ≤ 2 ^ (k + 1)) :
    IsSemiRegularTree G ↔
      Nonempty (G ≃g (BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph) :=
  isSemiRegularTree_iff_iso_goodUnrooted hd hgt hle

/-! ### 2. Section 5.1: Extending Lines, Relative Minimality, and Binary-Tree Labels -/

/-- **Definition 5.1 (`Extending Line`, `arxiv.tex:398-400`)**:
the affine line `affineSpan ℝ {x, y}` extending the edge `(x, y)` in a real vector space `E`. -/
@[expose]
def extendingLine {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) : AffineSubspace ℝ E :=
  affineSpan ℝ ({x, y} : Set E)

theorem extendingLine_eq_affineSpan {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) :
    extendingLine x y = affineSpan ℝ ({x, y} : Set E) :=
  rfl

theorem left_mem_extendingLine {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) :
    x ∈ extendingLine x y :=
  subset_affineSpan ℝ ({x, y} : Set E) (by simp)

theorem right_mem_extendingLine {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) :
    y ∈ extendingLine x y :=
  subset_affineSpan ℝ ({x, y} : Set E) (by simp)

theorem extendingLine_comm {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) :
    extendingLine x y = extendingLine y x := by
  simp [extendingLine, Set.pair_comm]

/-- Any point `z` with `z - x = t • (y - x)` lies on `extendingLine x y`. -/
theorem mem_extendingLine_of_sub_eq_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x y z : E} {t : ℝ} (h : z - x = t • (y - x)) :
    z ∈ extendingLine x y := by
  have hz : z = AffineMap.lineMap x y t := by
    rw [AffineMap.lineMap_apply_module']
    calc z = x + (z - x) := by abel
      _ = x + t • (y - x) := by rw [h]
      _ = t • (y - x) + x := by abel
  rw [hz]
  exact AffineMap.lineMap_mem t (left_mem_extendingLine x y) (right_mem_extendingLine x y)

/-- A Steiner tree `T : SteinerTree P` is *relatively minimal* (`arxiv.tex:177-180, 404, 467`) if
every Steiner point has degree `3` and `T` minimizes total edge length over all placements of its
vertices that keep every terminal in `P` fixed. -/
@[expose]
def IsRelativelyMinimal {E : Type*} [PseudoMetricSpace E] {P : Finset E}
    (T : SteinerTree P) : Prop :=
  (∀ s : ↥T.vertices, (s : E) ∉ P → T.vertexDegree s = 3) ∧
    ∀ f : ↥T.vertices → E,
      (∀ p : ↥T.vertices, (p : E) ∈ P → f p = (p : E)) →
      T.cost ≤ (by classical exact ∑ e ∈ T.graph.edgeFinset, edgeLength f e)

/-- Every optimal Steiner tree on a nonempty terminal set `P` is relatively minimal. -/
theorem isRelativelyMinimal_of_isOptimal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Finset E} (hP : P.Nonempty) {T : SteinerTree P}
    (hopt : T.IsOptimal) : IsRelativelyMinimal T := by
  refine ⟨fun s hs ↦ T.vertexDegree_eq_three_of_notMem hP hopt hs, fun f hf ↦ ?_⟩
  have hfP : ∀ p ∈ P, ∃ w : ↥T.vertices, f w = p := fun p hp ↦
    ⟨⟨p, T.subset_vertices hp⟩, hf ⟨p, T.subset_vertices hp⟩ hp⟩
  obtain ⟨T', _, hT'_cost⟩ := exists_steinerTree_le_edge_sum T.graph T.isTree.connected f hfP
  exact (hopt.1 T').trans hT'_cost

/-- At every Steiner point `s` of a relatively minimal Steiner tree `T` in a real inner product
space `E`, the three incident unit direction vectors sum to `0`. -/
theorem sum_unitVec_eq_zero_of_isRelativelyMinimal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Finset E} {T : SteinerTree P} (hrel : IsRelativelyMinimal T)
    {s : ↥T.vertices} (hsP : (s : E) ∉ P) :
    (by classical exact ∑ w ∈ T.graph.neighborFinset s, unitVec (s : E) (w : E)) = (0 : E) := by
  classical
  let N : Finset ↥T.vertices := T.graph.neighborFinset s
  have hfermat : IsFermatPoint (fun w : ↥N ↦ (w.1 : E)) (s : E) := by
    rw [isFermatPoint_iff]
    intro q
    let f : ↥T.vertices → E := Function.update (Subtype.val : ↥T.vertices → E) s q
    have hf_P : ∀ p : ↥T.vertices, (p : E) ∈ P → f p = (p : E) := fun p hp ↦
      Function.update_of_ne (fun h : p = s ↦ hsP (h ▸ hp)) q (Subtype.val : ↥T.vertices → E)
    have hle := hrel.2 f hf_P
    let E_inc : Finset (Sym2 ↥T.vertices) := N.image fun w ↦ s(s, w)
    have hE_sub : E_inc ⊆ T.graph.edgeFinset := by
      intro e he
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
      exact T.graph.mem_edgeFinset.mpr ((T.graph.mem_neighborFinset _ _).mp hw)
    have hinj : Set.InjOn (fun w : ↥T.vertices ↦ s(s, w)) (N : Set ↥T.vertices) := by
      intro w₁ hw₁ w₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, hw₁s⟩
      · rfl
      · exact (T.graph.ne_of_adj ((T.graph.mem_neighborFinset _ _).mp hw₁) hw₁s.symm).elim
    have hsplit : ∀ g : ↥T.vertices → E,
        ∑ e ∈ T.graph.edgeFinset, edgeLength g e =
          (∑ w ∈ N, dist (g s) (g w)) + ∑ e ∈ T.graph.edgeFinset \ E_inc, edgeLength g e := by
      intro g
      rw [← Finset.sum_sdiff hE_sub, add_comm]
      congr 1
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun w _ ↦ edgeLength_mk g s w
    have hrest : ∑ e ∈ T.graph.edgeFinset \ E_inc, edgeLength (Subtype.val : ↥T.vertices → E) e =
        ∑ e ∈ T.graph.edgeFinset \ E_inc, edgeLength f e := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      obtain ⟨he_G, he_not⟩ := Finset.mem_sdiff.mp he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : T.graph.Adj a b := T.graph.mem_edgeFinset.mp he_G
        have has : a ≠ s := fun h ↦ he_not
          (h ▸ Finset.mem_image.mpr ⟨b, (T.graph.mem_neighborFinset _ _).mpr (h ▸ hadj), rfl⟩)
        have hbs : b ≠ s := fun h ↦ he_not
          (h ▸ Finset.mem_image.mpr ⟨a, (T.graph.mem_neighborFinset _ _).mpr (h ▸ hadj).symm,
            Sym2.eq_swap⟩)
        simp [edgeLength_mk, f, Function.update_of_ne has, Function.update_of_ne hbs]
    have hinc_f : ∑ w ∈ N, dist (f s) (f w) = ∑ w ∈ N, dist q (w : E) := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hws : w ≠ s := T.graph.ne_of_adj ((T.graph.mem_neighborFinset _ _).mp hw) |>.symm
      simp [f, Function.update_self, Function.update_of_ne hws]
    rw [T.cost_eq_sum] at hle
    rw [hsplit Subtype.val, hsplit f, hinc_f, ← hrest] at hle
    have hsum_le : ∑ w ∈ N, dist (s : E) (w : E) ≤ ∑ w ∈ N, dist q (w : E) := by linarith
    rw [fermatObjective_eq_sum, fermatObjective_eq_sum,
      Finset.sum_coe_sort N (fun w : ↥T.vertices ↦ dist (s : E) (w : E)),
      Finset.sum_coe_sort N (fun w : ↥T.vertices ↦ dist q (w : E))]
    exact hsum_le
  have hnot_range : (s : E) ∉ Set.range (fun w : ↥N ↦ (w.1 : E)) := by
    rintro ⟨w, hw⟩
    exact T.graph.ne_of_adj ((T.graph.mem_neighborFinset _ _).mp w.2) (Subtype.ext hw.symm)
  have h0 := (isFermatPoint_iff_sum_unitVec_eq_zero hnot_range).mp hfermat
  rw [← Finset.sum_coe_sort N]
  exact h0

/-- Coordinate-permutation linear isometry on `EuclideanSpace ℝ (Fin n)`:
`(permSimplex σ x) j = x (σ.symm j)`, mapping `simplexVertex n i` to `simplexVertex n (σ i)`. -/
def permSimplex {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := (WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦ x (σ.symm j)
  invFun x := (WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦ x (σ j)
  left_inv x := by ext j; change x (σ.symm (σ j)) = x j; simp
  right_inv x := by ext j; change x (σ (σ.symm j)) = x j; simp
  map_add' x y := by ext j; rfl
  map_smul' c x := by ext j; rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv σ.symm (fun j ↦ ‖x (σ.symm j)‖ ^ 2) (fun j ↦ ‖x j‖ ^ 2) fun _ ↦ rfl

@[simp]
theorem permSimplex_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    permSimplex σ x j = x (σ.symm j) := by
  rfl

@[simp]
theorem permSimplex_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permSimplex σ).symm = permSimplex σ.symm := by
  ext x j
  rfl

@[simp]
theorem permSimplex_simplexVertex {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permSimplex σ (simplexVertex n i) = simplexVertex n (σ i) := by
  ext j
  simp only [permSimplex_apply, simplexVertex_apply]
  have : (σ.symm j = i) ↔ (j = σ i) := Equiv.symm_apply_eq σ
  simp [this]

/-- Key equivariance principle from Theorem 2.5 on affinely independent terminals:
if `T` is a relatively minimal Steiner tree on an affinely independent nonempty terminal set `P`,
`U : E ≃ₗᵢ[ℝ] E` is a linear isometry equivalence, and `ψ : T.graph ≃g T.graph` is a graph
automorphism satisfying `(ψ p : E) = U (p : E)` for every terminal `p ∈ P`, then
`(ψ v : E) = U (v : E)` for **every** vertex `v` of `T` (including all Steiner points). -/
theorem relMin_automorphism_eq_of_affineIndependent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Finset E} (hP : P.Nonempty)
    (haff : AffineIndependent ℝ (Subtype.val : ↥P → E))
    {T : SteinerTree P} (hrel : IsRelativelyMinimal T)
    (U : E ≃ₗᵢ[ℝ] E) (ψ : T.graph ≃g T.graph)
    (hψP : ∀ p : ↥T.vertices, (p : E) ∈ P → (ψ p : E) = U (p : E)) :
    ∀ v : ↥T.vertices, (ψ v : E) = U (v : E) := by
  classical
  let f : ↥T.vertices → E := fun v ↦ U.symm (ψ v : E)
  have hfP : ∀ p : ↥T.vertices, (p : E) ∈ P → f p = (p : E) := fun p hp ↦ by
    simp [f, hψP p hp]
  have hf_cost : ∑ e ∈ T.graph.edgeFinset, edgeLength f e = T.cost := by
    rw [SteinerTree.cost_eq_sum]
    refine Finset.sum_bij (fun e _ ↦ Sym2.map ψ e)
      (fun e he ↦ by
        rw [_root_.SimpleGraph.mem_edgeFinset] at he ⊢
        induction e using Sym2.ind with | _ a b => exact ψ.map_rel_iff.mpr he)
      (fun e₁ _ e₂ _ h ↦ Sym2.map.injective ψ.injective h)
      (fun e he ↦ ⟨Sym2.map ψ.symm e, by
        rw [_root_.SimpleGraph.mem_edgeFinset] at he ⊢
        induction e using Sym2.ind with | _ a b => exact ψ.symm.map_rel_iff.mpr he, by
        simp [Sym2.map_map]⟩)
      (fun e _ ↦ by
        induction e using Sym2.ind with
        | _ a b =>
          have hmap : Sym2.map (⇑ψ) s(a, b) = s(ψ a, ψ b) := rfl
          rw [hmap, edgeLength_mk, edgeLength_mk]
          exact U.symm.isometry.dist_eq (ψ a : E) (ψ b : E))
  let φ : ↥T.vertices ≃ ↥P ⊕ ↥T.steinerPoints :=
    { toFun := fun v ↦
        if hv : (v : E) ∈ P then .inl ⟨(v : E), hv⟩
        else .inr ⟨(v : E), T.mem_steinerPoints.mpr ⟨v.2, hv⟩⟩
      invFun := fun w ↦ match w with
        | .inl p => ⟨(p : E), T.subset_vertices p.2⟩
        | .inr s => ⟨(s : E), (T.mem_steinerPoints.mp s.2).1⟩
      left_inv := fun v ↦ by dsimp; split_ifs <;> rfl
      right_inv := fun w ↦ by
        cases w with
        | inl p => simp [p.2]
        | inr s => simp [(T.mem_steinerPoints.mp s.2).2] }
  let G_top : _root_.SimpleGraph (↥P ⊕ ↥T.steinerPoints) := T.graph.comap φ.symm
  let hiso_top : G_top ≃g T.graph := { toEquiv := φ.symm, map_rel_iff' := Iff.rfl }
  have hG_tree : G_top.IsTree := hiso_top.isTree_iff.mpr T.isTree
  have hdeg_S : ∀ s : ↥T.steinerPoints, G_top.degree (.inr s) = 3 := by
    intro s
    have h1 : G_top.degree (.inr s) = T.graph.degree (φ.symm (.inr s)) :=
      (hiso_top.degree_eq (.inr s)).symm
    rw [h1, ← T.vertexDegree_eq_degree]
    exact hrel.1 (φ.symm (.inr s)) (T.mem_steinerPoints.mp s.2).2
  have hlen_bridge : ∀ (g : ↥T.vertices → E) (y : ↥T.steinerPoints → E),
      (∀ w : ↥P ⊕ ↥T.steinerPoints, evalPlacement P y w = g (φ.symm w)) →
      topologyLength P G_top y = ∑ e ∈ T.graph.edgeFinset, edgeLength g e := by
    intro g y hgy
    rw [topologyLength_eq_sum]
    refine Finset.sum_bij (fun e _ ↦ Sym2.map φ.symm e)
      (fun e he ↦ by
        rw [_root_.SimpleGraph.mem_edgeFinset] at he ⊢
        induction e using Sym2.ind with | _ a b => exact he)
      (fun e₁ _ e₂ _ h ↦ Sym2.map.injective φ.symm.injective h)
      (fun e he ↦ ⟨Sym2.map φ e, by
        rw [_root_.SimpleGraph.mem_edgeFinset] at he ⊢
        induction e using Sym2.ind with | _ a b => simpa [G_top, φ.symm_apply_apply] using he, by
        simp [Sym2.map_map]⟩)
      (fun e _ ↦ by
        induction e using Sym2.ind with | _ a b => simp [edgeLength_mk, hgy])
  let x₁ : ↥T.steinerPoints → E := fun s ↦ (s : E)
  let x₂ : ↥T.steinerPoints → E := fun s ↦ f (φ.symm (.inr s))
  have hx₁_eval : ∀ w, evalPlacement P x₁ w = ((φ.symm w) : E) := by
    rintro (p | s) <;> simp [evalPlacement_inl, evalPlacement_inr, φ, x₁]
  have hx₂_eval : ∀ w, evalPlacement P x₂ w = f (φ.symm w) := by
    rintro (p | s)
    · simpa [evalPlacement_inl, φ] using (hfP ⟨(p : E), T.subset_vertices p.2⟩ p.2).symm
    · simp [evalPlacement_inr, x₂]
  have hx₁_len : topologyLength P G_top x₁ = T.cost :=
    (hlen_bridge Subtype.val x₁ hx₁_eval).trans T.cost_eq_sum.symm
  have hx₂_len : topologyLength P G_top x₂ = T.cost :=
    (hlen_bridge f x₂ hx₂_eval).trans hf_cost
  have hx₁_min : IsMinTopology P G_top x₁ := by
    intro y
    let g : ↥T.vertices → E := fun v ↦ evalPlacement P y (φ v)
    have hgP : ∀ p : ↥T.vertices, (p : E) ∈ P → g p = (p : E) := fun p hp ↦ by
      simp [g, φ, hp, evalPlacement_inl]
    rw [hx₁_len, hlen_bridge g y (fun w ↦ by simp [g])]
    exact hrel.2 g hgP
  have hx₂_min : IsMinTopology P G_top x₂ := fun y ↦ by
    rw [hx₂_len, ← hx₁_len]; exact hx₁_min y
  obtain ⟨_, _, huniq⟩ :=
    thm_2_5_existsUnique_minTopology_of_affineIndependent hP haff hG_tree hdeg_S
  have hx_eq : x₂ = x₁ := (huniq x₂ hx₂_min).trans (huniq x₁ hx₁_min).symm
  intro v
  have hfv : f v = (v : E) := by
    have := congrArg (fun x ↦ evalPlacement P x (φ v)) hx_eq
    simpa [hx₁_eval, hx₂_eval] using this
  have : U (f v) = U (v : E) := congrArg U hfv
  simpa [f] using this

/-- **Definition 5.2 (`Labelling Full Binary Trees`, `arxiv.tex:416-424`)**:
label the vertices of a rooted binary tree `t` with respect to a prefix bit-string `g : List Bool`:
the root receives `g`, and left/right children extend their parent's label by `false` (`0`) and
`true` (`1`), respectively. -/
def vertexBinaryLabel : ∀ {t : BinaryTree}, List Bool → t.Vertices → List Bool
  | .leaf, g, () => g
  | .node _ _, g, .inl () => g
  | .node _ _, g, .inr (.inl x) => vertexBinaryLabel (g ++ [false]) x
  | .node _ _, g, .inr (.inr y) => vertexBinaryLabel (g ++ [true]) y

@[simp]
theorem vertexBinaryLabel_rootVertex (t : BinaryTree) (g : List Bool) :
    vertexBinaryLabel g t.rootVertex = g := by
  cases t <;> rfl

theorem vertexBinaryLabel_append : ∀ {t : BinaryTree} (g₁ g₂ : List Bool) (v : t.Vertices),
    vertexBinaryLabel (g₁ ++ g₂) v = g₁ ++ vertexBinaryLabel g₂ v
  | .leaf, g₁, g₂, () => rfl
  | .node _ _, g₁, g₂, .inl () => rfl
  | .node _ _, g₁, g₂, .inr (.inl x) => by
    rw [vertexBinaryLabel, vertexBinaryLabel, List.append_assoc,
      vertexBinaryLabel_append g₁ (g₂ ++ [false]) x]
  | .node _ _, g₁, g₂, .inr (.inr y) => by
    rw [vertexBinaryLabel, vertexBinaryLabel, List.append_assoc,
      vertexBinaryLabel_append g₁ (g₂ ++ [true]) y]

/-! ### 3. Induced Full Binary Subtrees, Observation 5.2, and Lemma 5.1 -/

/-- Vertex-degree formula for `(BinaryTree.fullBinary k).toRootedGraph`:
for `k ≥ 1`, the root has degree `2`, every leaf has degree `1`, and every non-root internal vertex
has degree `3`. -/
private lemma degree_fullBinary_toRootedGraph : ∀ {k : ℕ} (_hk : 1 ≤ k)
    (v : (BinaryTree.fullBinary k).Vertices)
    (inst : Fintype ((BinaryTree.fullBinary k).toRootedGraph.neighborSet v)),
    @_root_.SimpleGraph.degree _ (BinaryTree.fullBinary k).toRootedGraph v inst =
      if v = (BinaryTree.fullBinary k).rootVertex then 2
      else if BinaryTree.isLeafVertex v = true then 1
      else 3
  | 0, hk, _, _ => by omega
  | m + 1, _, v, inst => by
    have h := BinaryTree.degree_toRootedGraph (BinaryTree.fullBinary (m + 1)) v
    rw [Subsingleton.elim inst _]
    exact h

private lemma fullBinary_succ_adj_iff {m : ℕ}
    (a b : (BinaryTree.fullBinary (m + 1)).Vertices) :
    (BinaryTree.fullBinary (m + 1)).toRootedGraph.Adj a b ↔
      (SimpleGraph.BinaryTree.node (BinaryTree.fullBinary m)
        (BinaryTree.fullBinary m)).toRootedGraph.Adj a b :=
  Iff.rfl

private def fullBinaryInL {m : ℕ} (x : (BinaryTree.fullBinary m).Vertices) :
    (BinaryTree.fullBinary (m + 1)).Vertices :=
  Sum.inr (Sum.inl x)

private def fullBinaryInR {m : ℕ} (y : (BinaryTree.fullBinary m).Vertices) :
    (BinaryTree.fullBinary (m + 1)).Vertices :=
  Sum.inr (Sum.inr y)

/-- Child-swap involution on `(BinaryTree.fullBinary k).Vertices` at target node `v₀`. -/
def swapFullBinaryAt : ∀ {k : ℕ},
    (BinaryTree.fullBinary k).Vertices →
    (BinaryTree.fullBinary k).Vertices →
    (BinaryTree.fullBinary k).Vertices
  | 0, (), () => ()
  | _ + 1, .inl (), .inl () => .inl ()
  | _ + 1, .inl (), .inr (.inl x) => .inr (.inr x)
  | _ + 1, .inl (), .inr (.inr y) => .inr (.inl y)
  | _ + 1, .inr (.inl _), .inl () => .inl ()
  | _ + 1, .inr (.inl u₀), .inr (.inl x) => .inr (.inl (swapFullBinaryAt u₀ x))
  | _ + 1, .inr (.inl _), .inr (.inr y) => .inr (.inr y)
  | _ + 1, .inr (.inr _), .inl () => .inl ()
  | _ + 1, .inr (.inr _), .inr (.inl x) => .inr (.inl x)
  | _ + 1, .inr (.inr w₀), .inr (.inr y) => .inr (.inr (swapFullBinaryAt w₀ y))

theorem swapFullBinaryAt_involutive : ∀ {k : ℕ} (v₀ z : (BinaryTree.fullBinary k).Vertices),
    swapFullBinaryAt v₀ (swapFullBinaryAt v₀ z) = z
  | 0, (), () => rfl
  | _ + 1, .inl (), .inl () => rfl
  | _ + 1, .inl (), .inr (.inl _) => rfl
  | _ + 1, .inl (), .inr (.inr _) => rfl
  | _ + 1, .inr (.inl _), .inl () => rfl
  | _ + 1, .inr (.inl u₀), .inr (.inl x) => congrArg (Sum.inr ∘ Sum.inl)
      (swapFullBinaryAt_involutive u₀ x)
  | _ + 1, .inr (.inl _), .inr (.inr _) => rfl
  | _ + 1, .inr (.inr _), .inl () => rfl
  | _ + 1, .inr (.inr _), .inr (.inl _) => rfl
  | _ + 1, .inr (.inr w₀), .inr (.inr y) => congrArg (Sum.inr ∘ Sum.inr)
      (swapFullBinaryAt_involutive w₀ y)

theorem swapFullBinaryAt_rootVertex : ∀ {k : ℕ} (v₀ : (BinaryTree.fullBinary k).Vertices),
    swapFullBinaryAt v₀ (BinaryTree.fullBinary k).rootVertex =
      (BinaryTree.fullBinary k).rootVertex
  | 0, () => rfl
  | _ + 1, .inl () => rfl
  | _ + 1, .inr (.inl _) => rfl
  | _ + 1, .inr (.inr _) => rfl

theorem isLeafVertex_swapFullBinaryAt : ∀ {k : ℕ} (v₀ z : (BinaryTree.fullBinary k).Vertices),
    BinaryTree.isLeafVertex (swapFullBinaryAt v₀ z) = BinaryTree.isLeafVertex z
  | 0, (), () => rfl
  | _ + 1, .inl (), .inl () => rfl
  | _ + 1, .inl (), .inr (.inl _) => rfl
  | _ + 1, .inl (), .inr (.inr _) => rfl
  | _ + 1, .inr (.inl _), .inl () => rfl
  | _ + 1, .inr (.inl u₀), .inr (.inl x) => isLeafVertex_swapFullBinaryAt u₀ x
  | _ + 1, .inr (.inl _), .inr (.inr _) => rfl
  | _ + 1, .inr (.inr _), .inl () => rfl
  | _ + 1, .inr (.inr _), .inr (.inl _) => rfl
  | _ + 1, .inr (.inr w₀), .inr (.inr y) => isLeafVertex_swapFullBinaryAt w₀ y

/-- `swapFullBinaryAt v₀` as a rooted graph automorphism of
`(BinaryTree.fullBinary k).toRootedGraph`. -/
def swapFullBinaryAtIso {k : ℕ} (v₀ : (BinaryTree.fullBinary k).Vertices) :
    (BinaryTree.fullBinary k).toRootedGraph ≃g (BinaryTree.fullBinary k).toRootedGraph where
  toFun := swapFullBinaryAt v₀
  invFun := swapFullBinaryAt v₀
  left_inv := swapFullBinaryAt_involutive v₀
  right_inv := swapFullBinaryAt_involutive v₀
  map_rel_iff' := by
    have hadj : ∀ {m : ℕ} (u₀ a b : (BinaryTree.fullBinary m).Vertices),
        (BinaryTree.fullBinary m).toRootedGraph.Adj a b →
        (BinaryTree.fullBinary m).toRootedGraph.Adj
          (swapFullBinaryAt u₀ a) (swapFullBinaryAt u₀ b) := by
      intro m; induction m with
      | zero =>
        intro _ a b h
        exact False.elim ((BinaryTree.toRootedGraph_leaf_adj a b).mp h)
      | succ m ih =>
        intro u₀ a b h
        rw [fullBinary_succ_adj_iff] at h ⊢
        rcases u₀ with ⟨⟨⟩⟩ | (uL | uR) <;>
          rcases a with ⟨⟨⟩⟩ | (x₁ | y₁) <;>
          rcases b with ⟨⟨⟩⟩ | (x₂ | y₂) <;>
          dsimp only [swapFullBinaryAt] <;>
          simp only [BinaryTree.toRootedGraph_node_adj_inl_inl,
            BinaryTree.toRootedGraph_node_adj_inl_inr_inl,
            BinaryTree.toRootedGraph_node_adj_inl_inr_inr,
            BinaryTree.toRootedGraph_node_adj_inr_inl_inl,
            BinaryTree.toRootedGraph_node_adj_inr_inr_inl,
            BinaryTree.toRootedGraph_node_adj_inr_inl_inr_inl,
            BinaryTree.toRootedGraph_node_adj_inr_inr_inr_inr,
            BinaryTree.toRootedGraph_node_adj_inr_inl_inr_inr,
            BinaryTree.toRootedGraph_node_adj_inr_inr_inr_inl] at h ⊢
        all_goals try exact h
        all_goals try (rw [h]; exact swapFullBinaryAt_rootVertex _)
        all_goals exact ih _ _ _ h
    intro a b
    refine ⟨fun h ↦ ?_, hadj v₀ a b⟩
    have := hadj v₀ (swapFullBinaryAt v₀ a) (swapFullBinaryAt v₀ b) h
    rwa [swapFullBinaryAt_involutive, swapFullBinaryAt_involutive] at this

/-- Transitivity of root-fixing, leaf-preserving automorphisms of
`(BinaryTree.fullBinary k).toRootedGraph` on all pairs of leaves. -/
private lemma exists_rootFixing_iso_mapping_leaves :
    ∀ {k : ℕ} {x₁ x₂ : (BinaryTree.fullBinary k).Vertices},
      BinaryTree.isLeafVertex x₁ = true →
      BinaryTree.isLeafVertex x₂ = true →
      ∃ α : (BinaryTree.fullBinary k).toRootedGraph ≃g (BinaryTree.fullBinary k).toRootedGraph,
        α (BinaryTree.fullBinary k).rootVertex = (BinaryTree.fullBinary k).rootVertex ∧
        (∀ z, BinaryTree.isLeafVertex (α z) = BinaryTree.isLeafVertex z) ∧
        α x₁ = x₂
  | 0, (), (), _, _ => ⟨_root_.SimpleGraph.Iso.refl, rfl, fun _ ↦ rfl, rfl⟩
  | k + 1, x₁, x₂, hx₁, hx₂ => by
    let rt : (BinaryTree.fullBinary (k + 1)).Vertices := (BinaryTree.fullBinary (k + 1)).rootVertex
    let inL : (BinaryTree.fullBinary k).Vertices → (BinaryTree.fullBinary (k + 1)).Vertices :=
      fun u ↦ .inr (.inl u)
    let inR : (BinaryTree.fullBinary k).Vertices → (BinaryTree.fullBinary (k + 1)).Vertices :=
      fun w ↦ .inr (.inr w)
    have hlift : ∀ (αL αR : (BinaryTree.fullBinary k).toRootedGraph ≃g
          (BinaryTree.fullBinary k).toRootedGraph),
        αL (BinaryTree.fullBinary k).rootVertex = (BinaryTree.fullBinary k).rootVertex →
        αR (BinaryTree.fullBinary k).rootVertex = (BinaryTree.fullBinary k).rootVertex →
        (∀ z, BinaryTree.isLeafVertex (αL z) = BinaryTree.isLeafVertex z) →
        (∀ z, BinaryTree.isLeafVertex (αR z) = BinaryTree.isLeafVertex z) →
        ∃ β : (BinaryTree.fullBinary (k + 1)).toRootedGraph ≃g
            (BinaryTree.fullBinary (k + 1)).toRootedGraph,
          β.toFun rt = rt ∧
          (∀ z : (BinaryTree.fullBinary (k + 1)).Vertices,
            BinaryTree.isLeafVertex (β.toFun z) = BinaryTree.isLeafVertex z) ∧
          (∀ u, β.toFun (inL u) = inL (αL u)) ∧
          (∀ w, β.toFun (inR w) = inR (αR w)) := by
      intro αL αR hL_root hR_root hL_leaf hR_leaf
      let f_to : (BinaryTree.fullBinary (k + 1)).Vertices →
          (BinaryTree.fullBinary (k + 1)).Vertices
        | .inl () => .inl ()
        | .inr (.inl u) => .inr (.inl (αL u))
        | .inr (.inr w) => .inr (.inr (αR w))
      let f_inv : (BinaryTree.fullBinary (k + 1)).Vertices →
          (BinaryTree.fullBinary (k + 1)).Vertices
        | .inl () => .inl ()
        | .inr (.inl u) => .inr (.inl (αL.symm u))
        | .inr (.inr w) => .inr (.inr (αR.symm w))
      have hL_symm_root :
          αL.symm (BinaryTree.fullBinary k).rootVertex = (BinaryTree.fullBinary k).rootVertex :=
        αL.injective (by rw [αL.apply_symm_apply, hL_root])
      have hR_symm_root :
          αR.symm (BinaryTree.fullBinary k).rootVertex = (BinaryTree.fullBinary k).rootVertex :=
        αR.injective (by rw [αR.apply_symm_apply, hR_root])
      refine ⟨{
        toFun := f_to
        invFun := f_inv
        left_inv := fun z ↦ by
          rcases z with ⟨⟨⟩⟩ | (u | w)
          · rfl
          · exact congrArg (Sum.inr ∘ Sum.inl) (αL.symm_apply_apply u)
          · exact congrArg (Sum.inr ∘ Sum.inr) (αR.symm_apply_apply w)
        right_inv := fun z ↦ by
          rcases z with ⟨⟨⟩⟩ | (u | w)
          · rfl
          · exact congrArg (Sum.inr ∘ Sum.inl) (αL.apply_symm_apply u)
          · exact congrArg (Sum.inr ∘ Sum.inr) (αR.apply_symm_apply w)
        map_rel_iff' := fun {a b} ↦ by
          rw [fullBinary_succ_adj_iff, fullBinary_succ_adj_iff]
          change (SimpleGraph.BinaryTree.node (BinaryTree.fullBinary k)
              (BinaryTree.fullBinary k)).toRootedGraph.Adj (f_to a) (f_to b) ↔
            (SimpleGraph.BinaryTree.node (BinaryTree.fullBinary k)
              (BinaryTree.fullBinary k)).toRootedGraph.Adj a b
          rcases a with ⟨⟨⟩⟩ | (u₁ | w₁) <;> rcases b with ⟨⟨⟩⟩ | (u₂ | w₂) <;>
            dsimp only [f_to] <;>
            simp only [BinaryTree.toRootedGraph_node_adj_inl_inl,
              BinaryTree.toRootedGraph_node_adj_inl_inr_inl,
              BinaryTree.toRootedGraph_node_adj_inl_inr_inr,
              BinaryTree.toRootedGraph_node_adj_inr_inl_inl,
              BinaryTree.toRootedGraph_node_adj_inr_inr_inl,
              BinaryTree.toRootedGraph_node_adj_inr_inl_inr_inl,
              BinaryTree.toRootedGraph_node_adj_inr_inr_inr_inr,
              BinaryTree.toRootedGraph_node_adj_inr_inl_inr_inr,
              BinaryTree.toRootedGraph_node_adj_inr_inr_inr_inl]
          · exact ⟨fun h ↦ by simpa [hL_symm_root] using congrArg αL.symm h,
              fun h ↦ h ▸ hL_root⟩
          · exact ⟨fun h ↦ by simpa [hR_symm_root] using congrArg αR.symm h,
              fun h ↦ h ▸ hR_root⟩
          · exact ⟨fun h ↦ by simpa [hL_symm_root] using congrArg αL.symm h,
              fun h ↦ h ▸ hL_root⟩
          · exact αL.map_rel_iff
          · exact ⟨fun h ↦ by simpa [hR_symm_root] using congrArg αR.symm h,
              fun h ↦ h ▸ hR_root⟩
          · exact αR.map_rel_iff }, rfl,
        fun z ↦ by
          rcases z with ⟨⟨⟩⟩ | (u | w)
          · rfl
          · exact hL_leaf u
          · exact hR_leaf w,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rcases x₁ with ⟨⟨⟩⟩ | (u₁ | w₁)
    · exact nomatch hx₁
    · rcases x₂ with ⟨⟨⟩⟩ | (u₂ | w₂)
      · exact nomatch hx₂
      · obtain ⟨α, hα_root, hα_leaf, hα_eq⟩ := exists_rootFixing_iso_mapping_leaves hx₁ hx₂
        obtain ⟨β, hβ_root, hβ_leaf, hβ_L, _⟩ :=
          hlift α _root_.SimpleGraph.Iso.refl hα_root rfl hα_leaf (fun _ ↦ rfl)
        refine ⟨β, hβ_root, hβ_leaf, ?_⟩
        change β.toFun (inL u₁) = inL u₂
        rw [hβ_L, hα_eq]
      · obtain ⟨α, hα_root, hα_leaf, hα_eq⟩ := exists_rootFixing_iso_mapping_leaves hx₁ hx₂
        obtain ⟨β, hβ_root, hβ_leaf, hβ_L, _⟩ :=
          hlift α _root_.SimpleGraph.Iso.refl hα_root rfl hα_leaf (fun _ ↦ rfl)
        let γ := β.trans (swapFullBinaryAtIso rt)
        refine ⟨γ, ?_, fun z ↦ ?_, ?_⟩
        · change swapFullBinaryAt rt (β.toFun rt) = rt
          rw [hβ_root]; rfl
        · change BinaryTree.isLeafVertex (swapFullBinaryAt rt (β.toFun z)) = _
          rw [isLeafVertex_swapFullBinaryAt, hβ_leaf]
        · change swapFullBinaryAt rt (β.toFun (inL u₁)) = inR w₂
          rw [hβ_L, hα_eq]; rfl
    · rcases x₂ with ⟨⟨⟩⟩ | (u₂ | w₂)
      · exact nomatch hx₂
      · obtain ⟨α, hα_root, hα_leaf, hα_eq⟩ := exists_rootFixing_iso_mapping_leaves hx₁ hx₂
        obtain ⟨β, hβ_root, hβ_leaf, _, hβ_R⟩ :=
          hlift _root_.SimpleGraph.Iso.refl α rfl hα_root (fun _ ↦ rfl) hα_leaf
        let γ := β.trans (swapFullBinaryAtIso rt)
        refine ⟨γ, ?_, fun z ↦ ?_, ?_⟩
        · change swapFullBinaryAt rt (β.toFun rt) = rt
          rw [hβ_root]; rfl
        · change BinaryTree.isLeafVertex (swapFullBinaryAt rt (β.toFun z)) = _
          rw [isLeafVertex_swapFullBinaryAt, hβ_leaf]
        · change swapFullBinaryAt rt (β.toFun (inR w₁)) = inL u₂
          rw [hβ_R, hα_eq]; rfl
      · obtain ⟨α, hα_root, hα_leaf, hα_eq⟩ := exists_rootFixing_iso_mapping_leaves hx₁ hx₂
        obtain ⟨β, hβ_root, hβ_leaf, _, hβ_R⟩ :=
          hlift _root_.SimpleGraph.Iso.refl α rfl hα_root (fun _ ↦ rfl) hα_leaf
        refine ⟨β, hβ_root, hβ_leaf, ?_⟩
        change β.toFun (inR w₁) = inR w₂
        rw [hβ_R, hα_eq]

/-- An induced full binary subtree `T'` of height `h ≥ 1` inside a Steiner tree `T` of the regular
`n`-simplex whose `2^h` leaves are degree-`1` terminals of `T` and whose `2^h - 1` internal vertices
are Steiner points of `T` (`arxiv.tex:403-410, 428-433`). -/
structure InducedFullBinarySubtree {n : ℕ} (T : SteinerTree (regularSimplexTerminals n))
    (h : ℕ) where
  /-- Height is at least `1` so the root of `T'` is a Steiner point. -/
  one_le_height : 1 ≤ h
  /-- Induced-subgraph embedding of `(BinaryTree.fullBinary h).toRootedGraph` into `T.graph`. -/
  emb : (BinaryTree.fullBinary h).toRootedGraph ↪g T.graph
  /-- Every leaf of `fullBinary h` maps to a terminal of `regularSimplexTerminals n`. -/
  leaf_mem_terminals : ∀ x : (BinaryTree.fullBinary h).Vertices,
    BinaryTree.isLeafVertex x = true →
      ((emb x : ↥T.vertices) : EuclideanSpace ℝ (Fin n)) ∈ regularSimplexTerminals n
  /-- Every internal node of `fullBinary h` maps to a Steiner point of `T`. -/
  internal_notMem_terminals : ∀ x : (BinaryTree.fullBinary h).Vertices,
    BinaryTree.isLeafVertex x = false →
      ((emb x : ↥T.vertices) : EuclideanSpace ℝ (Fin n)) ∉ regularSimplexTerminals n
  /-- Every terminal leaf of `T'` is a leaf (`vertexDegree = 1`) in `T` (automatic when `T` is
  optimal or full). -/
  leaf_degree_one : ∀ x : (BinaryTree.fullBinary h).Vertices,
    BinaryTree.isLeafVertex x = true → T.vertexDegree (emb x) = 1

namespace InducedFullBinarySubtree

/-- Root Steiner point `r_{T'}` of `T'`. -/
@[expose]
def root {n h : ℕ} {T : SteinerTree (regularSimplexTerminals n)}
    (T' : InducedFullBinarySubtree T h) : ↥T.vertices :=
  T'.emb (BinaryTree.fullBinary h).rootVertex

/-- Set of terminals `P(T') ⊆ regularSimplexTerminals n` belonging to `T'`. -/
@[expose]
def terminals {n h : ℕ} {T : SteinerTree (regularSimplexTerminals n)}
    (T' : InducedFullBinarySubtree T h) : Finset (EuclideanSpace ℝ (Fin n)) :=
  (Finset.univ.filter fun x : (BinaryTree.fullBinary h).Vertices ↦
    BinaryTree.isLeafVertex x = true).image fun x ↦ ((T'.emb x : ↥T.vertices) : _)

/-- Centroid `(1 / |P(T')|) • ∑_{p ∈ P(T')} p` of the terminals in `T'`. -/
@[expose]
def centroid {n h : ℕ} {T : SteinerTree (regularSimplexTerminals n)}
    (T' : InducedFullBinarySubtree T h) : EuclideanSpace ℝ (Fin n) :=
  (T'.terminals.card : ℝ)⁻¹ • ∑ p ∈ T'.terminals, p

theorem root_eq {n h : ℕ} {T : SteinerTree (regularSimplexTerminals n)}
    (T' : InducedFullBinarySubtree T h) :
    T'.root = T'.emb (BinaryTree.fullBinary h).rootVertex := by rfl

theorem terminals_eq {n h : ℕ} {T : SteinerTree (regularSimplexTerminals n)}
    (T' : InducedFullBinarySubtree T h) :
    T'.terminals =
      (Finset.univ.filter fun x : (BinaryTree.fullBinary h).Vertices ↦
        BinaryTree.isLeafVertex x = true).image
        fun x ↦ ((T'.emb x : ↥T.vertices) : EuclideanSpace ℝ (Fin n)) :=
  rfl

theorem mem_terminals_iff {n h : ℕ} {T : SteinerTree (regularSimplexTerminals n)}
    (T' : InducedFullBinarySubtree T h) {p : EuclideanSpace ℝ (Fin n)} :
    p ∈ T'.terminals ↔
      ∃ x : (BinaryTree.fullBinary h).Vertices,
        BinaryTree.isLeafVertex x = true ∧
          ((T'.emb x : ↥T.vertices) : EuclideanSpace ℝ (Fin n)) = p := by
  rw [T'.terminals_eq]
  simp

theorem centroid_eq {n h : ℕ} {T : SteinerTree (regularSimplexTerminals n)}
    (T' : InducedFullBinarySubtree T h) :
    T'.centroid = (T'.terminals.card : ℝ)⁻¹ • ∑ p ∈ T'.terminals, p :=
  rfl

theorem mem_terminals_of_isLeaf {n h : ℕ} {T : SteinerTree (regularSimplexTerminals n)}
    (T' : InducedFullBinarySubtree T h) {x : (BinaryTree.fullBinary h).Vertices}
    (hx : BinaryTree.isLeafVertex x = true) :
    ((T'.emb x : ↥T.vertices) : EuclideanSpace ℝ (Fin n)) ∈ T'.terminals := by
  exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩

theorem root_notMem_terminals {n h : ℕ} {T : SteinerTree (regularSimplexTerminals n)}
    (T' : InducedFullBinarySubtree T h) :
    ((T'.root : ↥T.vertices) : EuclideanSpace ℝ (Fin n)) ∉ regularSimplexTerminals n := by
  apply T'.internal_notMem_terminals
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' T'.one_le_height
  rfl

/-- An embedding node `T'.emb x` belongs to `regularSimplexTerminals n` iff `x` is a leaf. -/
theorem mem_regularSimplexTerminals_iff_isLeaf {n h : ℕ}
    {T : SteinerTree (regularSimplexTerminals n)} (T' : InducedFullBinarySubtree T h)
    (x : (BinaryTree.fullBinary h).Vertices) :
    ((T'.emb x : ↥T.vertices) : EuclideanSpace ℝ (Fin n)) ∈ regularSimplexTerminals n ↔
      BinaryTree.isLeafVertex x = true := by
  cases hleaf : BinaryTree.isLeafVertex x
  · exact ⟨fun hm ↦ (T'.internal_notMem_terminals x hleaf hm).elim, fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ T'.leaf_mem_terminals x hleaf⟩

/-- Boundary isolation of `T'`: if every Steiner point of `T` has degree `3`, then any edge in `T`
between `T'.emb x` and a vertex `w ∉ Set.range T'.emb` must have `x = rootVertex` (`T'.emb x =
  T'.root`). -/
theorem eq_rootVertex_of_adj_outside {n h : ℕ} {T : SteinerTree (regularSimplexTerminals n)}
    (T' : InducedFullBinarySubtree T h)
    (hdeg3 : ∀ s : ↥T.vertices, s.1 ∉ regularSimplexTerminals n → T.vertexDegree s = 3)
    {x : (BinaryTree.fullBinary h).Vertices} {w : ↥T.vertices}
    (hw_out : w ∉ Set.range T'.emb) (hadj : T.graph.Adj (T'.emb x) w) :
    x = (BinaryTree.fullBinary h).rootVertex := by
  classical
  by_contra hne_root
  let N_in : Finset ↥T.vertices :=
    ((BinaryTree.fullBinary h).toRootedGraph.neighborFinset x).image T'.emb
  have hN_sub : insert w N_in ⊆ T.graph.neighborFinset (T'.emb x) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz_in
    · exact (T.graph.mem_neighborFinset _ _).mpr hadj
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz_in
      exact (T.graph.mem_neighborFinset _ _).mpr
        (T'.emb.map_rel_iff.mpr
          (((BinaryTree.fullBinary h).toRootedGraph.mem_neighborFinset _ _).mp hy))
  have hw_not_in : w ∉ N_in := fun hm ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hm
    exact hw_out ⟨y, rfl⟩
  have hcard_le := Finset.card_le_card hN_sub
  rw [Finset.card_insert_of_notMem hw_not_in,
    Finset.card_image_of_injective _ T'.emb.injective,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,
    degree_fullBinary_toRootedGraph T'.one_le_height x _] at hcard_le
  simp only [hne_root, ↓reduceIte] at hcard_le
  cases hleaf : BinaryTree.isLeafVertex x
  · have hdT : T.graph.degree (T'.emb x) = 3 :=
      (T.vertexDegree_eq_degree _).symm.trans
        (hdeg3 (T'.emb x) (T'.internal_notMem_terminals x hleaf))
    rw [hleaf] at hcard_le
    simp only [Bool.false_eq_true, ↓reduceIte] at hcard_le
    omega
  · have hdT : T.graph.degree (T'.emb x) = 1 :=
      (T.vertexDegree_eq_degree _).symm.trans (T'.leaf_degree_one x hleaf)
    rw [hleaf] at hcard_le
    simp only [↓reduceIte] at hcard_le
    omega

/-- Existence and uniqueness of the outside neighbor `u_out ∉ Set.range T'.emb` adjacent to
`T'.root` (forming the edge `e_{T'}` of Lemma 5.1, `arxiv.tex:405`). -/
theorem existsUnique_outside_neighbor {n h : ℕ} {T : SteinerTree (regularSimplexTerminals n)}
    (T' : InducedFullBinarySubtree T h)
    (hdeg3 : ∀ s : ↥T.vertices, s.1 ∉ regularSimplexTerminals n → T.vertexDegree s = 3) :
    ∃! u : ↥T.vertices, u ∉ Set.range T'.emb ∧ T.graph.Adj T'.root u := by
  classical
  let r0 := (BinaryTree.fullBinary h).rootVertex
  let N_in : Finset ↥T.vertices :=
    ((BinaryTree.fullBinary h).toRootedGraph.neighborFinset r0).image T'.emb
  have hN_eq_range : N_in =
      (T.graph.neighborFinset T'.root).filter (fun z ↦ z ∈ Set.range T'.emb) := by
    ext z
    simp only [N_in, Finset.mem_image, Finset.mem_filter, Set.mem_range, root, r0]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(T.graph.mem_neighborFinset _ _).mpr
        (T'.emb.map_rel_iff.mpr
          (((BinaryTree.fullBinary h).toRootedGraph.mem_neighborFinset _ _).mp hy)), y, rfl⟩
    · rintro ⟨hadj, y, rfl⟩
      exact ⟨y, ((BinaryTree.fullBinary h).toRootedGraph.mem_neighborFinset _ _).mpr
        (T'.emb.map_rel_iff.mp ((T.graph.mem_neighborFinset _ _).mp hadj)), rfl⟩
  have hN_in_card : N_in.card = 2 := by
    rw [Finset.card_image_of_injective _ T'.emb.injective,
      _root_.SimpleGraph.card_neighborFinset_eq_degree,
      degree_fullBinary_toRootedGraph T'.one_le_height r0 _]
    dsimp only [r0]
    simp only [↓reduceIte]
  have hN_tot : (T.graph.neighborFinset T'.root).card = 3 := by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
    exact hdeg3 T'.root T'.root_notMem_terminals
  let N_out : Finset ↥T.vertices :=
    (T.graph.neighborFinset T'.root).filter fun z ↦ z ∉ Set.range T'.emb
  have hcard_out : N_out.card = 1 := by
    have := Finset.card_filter_add_card_filter_not
      (s := T.graph.neighborFinset T'.root) (fun z ↦ z ∈ Set.range T'.emb)
    rw [← hN_eq_range] at this
    dsimp only [N_out]
    omega
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard_out
  have hu_mem : u ∈ N_out := hu_eq ▸ Finset.mem_singleton_self u
  refine ⟨u, ⟨(Finset.mem_filter.mp hu_mem).2,
      (T.graph.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hu_mem).1⟩, fun w ⟨hw1, hw2⟩ ↦ ?_⟩
  have hw_in : w ∈ N_out := Finset.mem_filter.mpr ⟨(T.graph.mem_neighborFinset _ _).mpr hw2, hw1⟩
  exact Finset.mem_singleton.mp (hu_eq ▸ hw_in)

/-- Core lifting lemma for Observation 5.2 and Lemma 5.1:
any root-fixing, leaf-preserving automorphism `α` of `(BinaryTree.fullBinary h).toRootedGraph`
extends (fixing all vertices outside `Set.range T'.emb`) to a graph automorphism `ψ` of `T.graph`
and a coordinate permutation `σ : Equiv.Perm (Fin n)` satisfying
`(ψ p : _) = permSimplex σ (p : _)` on `regularSimplexTerminals n`. -/
theorem liftRootFixingAutomorphism {n h : ℕ} {T : SteinerTree (regularSimplexTerminals n)}
    (T' : InducedFullBinarySubtree T h)
    (hdeg3 : ∀ s : ↥T.vertices, s.1 ∉ regularSimplexTerminals n → T.vertexDegree s = 3)
    (α : (BinaryTree.fullBinary h).toRootedGraph ≃g (BinaryTree.fullBinary h).toRootedGraph)
    (hα_root : α (BinaryTree.fullBinary h).rootVertex = (BinaryTree.fullBinary h).rootVertex)
    (hα_leaf : ∀ z, BinaryTree.isLeafVertex (α z) = BinaryTree.isLeafVertex z) :
    ∃ (ψ : T.graph ≃g T.graph) (σ : Equiv.Perm (Fin n)),
      (∀ z : (BinaryTree.fullBinary h).Vertices, ψ (T'.emb z) = T'.emb (α z)) ∧
      (∀ v : ↥T.vertices, v ∉ Set.range T'.emb → ψ v = v) ∧
      ψ T'.root = T'.root ∧
      (∀ p : ↥T.vertices, p.1 ∈ regularSimplexTerminals n →
        (ψ p).1 = permSimplex σ p.1) := by
  classical
  let ψ_to (v : ↥T.vertices) : ↥T.vertices :=
    if hv : v ∈ Set.range T'.emb then T'.emb (α hv.choose) else v
  let ψ_inv (v : ↥T.vertices) : ↥T.vertices :=
    if hv : v ∈ Set.range T'.emb then T'.emb (α.symm hv.choose) else v
  have hψ_emb : ∀ z, ψ_to (T'.emb z) = T'.emb (α z) := fun z ↦ by
    have hv : T'.emb z ∈ Set.range T'.emb := ⟨z, rfl⟩
    simp only [ψ_to, hv, ↓reduceDIte]
    rw [T'.emb.injective hv.choose_spec]
  have hψ_inv_emb : ∀ z, ψ_inv (T'.emb z) = T'.emb (α.symm z) := fun z ↦ by
    have hv : T'.emb z ∈ Set.range T'.emb := ⟨z, rfl⟩
    simp only [ψ_inv, hv, ↓reduceDIte]
    rw [T'.emb.injective hv.choose_spec]
  have hψ_out : ∀ v, v ∉ Set.range T'.emb → ψ_to v = v :=
    fun v hv ↦ by simp only [ψ_to, hv, ↓reduceDIte]
  have hψ_inv_out : ∀ v, v ∉ Set.range T'.emb → ψ_inv v = v :=
    fun v hv ↦ by simp only [ψ_inv, hv, ↓reduceDIte]
  have hleft : Function.LeftInverse ψ_inv ψ_to := fun v ↦ by
    by_cases hv : v ∈ Set.range T'.emb
    · obtain ⟨z, rfl⟩ := hv
      rw [hψ_emb, hψ_inv_emb, α.symm_apply_apply]
    · rw [hψ_out v hv, hψ_inv_out v hv]
  have hright : Function.RightInverse ψ_inv ψ_to := fun v ↦ by
    by_cases hv : v ∈ Set.range T'.emb
    · obtain ⟨z, rfl⟩ := hv
      rw [hψ_inv_emb, hψ_emb, α.apply_symm_apply]
    · rw [hψ_inv_out v hv, hψ_out v hv]
  have hα_symm_root :
      α.symm (BinaryTree.fullBinary h).rootVertex = (BinaryTree.fullBinary h).rootVertex :=
    α.injective (by rw [α.apply_symm_apply, hα_root])
  have hadj_map : ∀ (β : (BinaryTree.fullBinary h).toRootedGraph ≃g
        (BinaryTree.fullBinary h).toRootedGraph)
      (hβ_root : β (BinaryTree.fullBinary h).rootVertex = (BinaryTree.fullBinary h).rootVertex)
      (f : ↥T.vertices → ↥T.vertices)
      (hf_emb : ∀ z, f (T'.emb z) = T'.emb (β z))
      (hf_out : ∀ v, v ∉ Set.range T'.emb → f v = v)
      {a b : ↥T.vertices},
      T.graph.Adj a b → T.graph.Adj (f a) (f b) := by
    intro β hβ_root f hf_emb hf_out a b hab
    by_cases ha : a ∈ Set.range T'.emb
    · obtain ⟨za, rfl⟩ := ha
      by_cases hb : b ∈ Set.range T'.emb
      · obtain ⟨zb, rfl⟩ := hb
        rw [hf_emb, hf_emb]
        exact T'.emb.map_rel_iff.mpr (β.map_rel_iff.mpr (T'.emb.map_rel_iff.mp hab))
      · have hza : za = (BinaryTree.fullBinary h).rootVertex :=
          T'.eq_rootVertex_of_adj_outside hdeg3 hb hab
        subst hza
        rw [hf_emb, hβ_root, hf_out b hb]
        exact hab
    · by_cases hb : b ∈ Set.range T'.emb
      · obtain ⟨zb, rfl⟩ := hb
        have hzb : zb = (BinaryTree.fullBinary h).rootVertex :=
          T'.eq_rootVertex_of_adj_outside hdeg3 ha hab.symm
        subst hzb
        rw [hf_out a ha, hf_emb, hβ_root]
        exact hab
      · rw [hf_out a ha, hf_out b hb]
        exact hab
  let ψ : T.graph ≃g T.graph :=
    { toFun := ψ_to
      invFun := ψ_inv
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := fun {a b} ↦
        ⟨fun h ↦ by
          change T.graph.Adj (ψ_to a) (ψ_to b) at h
          have := hadj_map α.symm hα_symm_root ψ_inv hψ_inv_emb hψ_inv_out h
          rwa [hleft a, hleft b] at this,
         hadj_map α hα_root ψ_to hψ_emb hψ_out⟩ }
  -- Build coordinate permutation σ : Equiv.Perm (Fin n)
  have hψ_term : ∀ i : Fin n,
      (ψ ⟨simplexVertex n i,
        T.subset_vertices (simplexVertex_mem_regularSimplexTerminals n i)⟩).1 ∈
        regularSimplexTerminals n := by
    intro i
    let vi : ↥T.vertices :=
      ⟨simplexVertex n i, T.subset_vertices (simplexVertex_mem_regularSimplexTerminals n i)⟩
    by_cases hvi : vi ∈ Set.range T'.emb
    · obtain ⟨z, hz⟩ := hvi
      change (ψ_to vi).1 ∈ _
      rw [← hz, hψ_emb]
      have hz_leaf : BinaryTree.isLeafVertex z = true :=
        (T'.mem_regularSimplexTerminals_iff_isLeaf z).mp
          (by rw [hz]; exact simplexVertex_mem_regularSimplexTerminals n i)
      exact T'.leaf_mem_terminals (α z) (by rw [hα_leaf, hz_leaf])
    · change (ψ_to vi).1 ∈ _
      rw [hψ_out vi hvi]
      exact simplexVertex_mem_regularSimplexTerminals n i
  let σ_to (i : Fin n) : Fin n := (mem_regularSimplexTerminals_iff.mp (hψ_term i)).choose
  have hσ_spec : ∀ i : Fin n,
      simplexVertex n (σ_to i) =
        (ψ ⟨simplexVertex n i,
          T.subset_vertices (simplexVertex_mem_regularSimplexTerminals n i)⟩).1 :=
    fun i ↦ (mem_regularSimplexTerminals_iff.mp (hψ_term i)).choose_spec
  have hσ_inj : Function.Injective σ_to := fun i j hij ↦ by
    let vi : ↥T.vertices :=
      ⟨simplexVertex n i, T.subset_vertices (simplexVertex_mem_regularSimplexTerminals n i)⟩
    let vj : ↥T.vertices :=
      ⟨simplexVertex n j, T.subset_vertices (simplexVertex_mem_regularSimplexTerminals n j)⟩
    have hval : (ψ vi).1 = (ψ vj).1 := (hσ_spec i).symm.trans (hij ▸ hσ_spec j)
    have hsub : vi = vj := ψ.injective (Subtype.ext hval)
    exact simplexVertex_injective n (congrArg Subtype.val hsub)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σ_to (Finite.injective_iff_bijective.mp hσ_inj)
  refine ⟨ψ, σ, hψ_emb, hψ_out, ?_, fun p hp ↦ ?_⟩
  · change ψ_to (T'.emb (BinaryTree.fullBinary h).rootVertex) = _
    rw [hψ_emb, hα_root]; rfl
  · obtain ⟨i, hi⟩ := mem_regularSimplexTerminals_iff.mp hp
    have hp_eq : p = ⟨simplexVertex n i,
        T.subset_vertices (simplexVertex_mem_regularSimplexTerminals n i)⟩ :=
      Subtype.ext hi.symm
    rw [← hi, hp_eq, permSimplex_simplexVertex]
    exact (hσ_spec i).symm

end InducedFullBinarySubtree

/-- **Observation 5.2 (`arxiv.tex:430-439`)**:
for any Steiner tree `T` of the regular `n`-simplex with degree-`3` Steiner points, any induced full
binary subtree `T'` with degree-`1` terminal leaves, and any internal node `v₀` of `T'`, swapping
the left and right subtrees of `v₀` (`swapFullBinaryAtIso v₀`) induces a topology-preserving
coordinate permutation `(ψ, σ)` of `T` fixing `(T \ T') ∪ {r_{T'}}`. -/
theorem obs_5_4_swap_children_automorphism {n h : ℕ}
    {T : SteinerTree (regularSimplexTerminals n)}
    (hdeg3 : ∀ s : ↥T.vertices, s.1 ∉ regularSimplexTerminals n → T.vertexDegree s = 3)
    (T' : InducedFullBinarySubtree T h)
    (v₀ : (BinaryTree.fullBinary h).Vertices) :
    ∃ (ψ : T.graph ≃g T.graph) (σ : Equiv.Perm (Fin n)),
      (∀ z : (BinaryTree.fullBinary h).Vertices,
        ψ (T'.emb z) = T'.emb (swapFullBinaryAt v₀ z)) ∧
      (∀ v : ↥T.vertices, v ∉ Set.range T'.emb → ψ v = v) ∧
      ψ T'.root = T'.root ∧
      (∀ p : ↥T.vertices, p.1 ∈ regularSimplexTerminals n →
        (ψ p).1 = permSimplex σ p.1) :=
  T'.liftRootFixingAutomorphism hdeg3 (swapFullBinaryAtIso v₀)
    (swapFullBinaryAt_rootVertex v₀) (isLeafVertex_swapFullBinaryAt v₀)

/-- Helper: leaf count of `T'.terminals` is `2^h`, and `T'.centroid` equals `(2^h)⁻¹ • ∑` over leaf
vertices of `fullBinary h`. -/
private lemma terminals_card_and_centroid_eq {n h : ℕ}
    {T : SteinerTree (regularSimplexTerminals n)}
    (T' : InducedFullBinarySubtree T h) :
    T'.terminals.card = 2 ^ h ∧
      T'.centroid = ((2 : ℝ) ^ h)⁻¹ •
        ∑ x ∈ Finset.univ.filter (fun x : (BinaryTree.fullBinary h).Vertices ↦
          BinaryTree.isLeafVertex x = true), (T'.emb x).1 := by
  have hinj : Set.InjOn (fun x : (BinaryTree.fullBinary h).Vertices ↦ (T'.emb x).1)
      ↑(Finset.univ.filter fun x : (BinaryTree.fullBinary h).Vertices ↦
        BinaryTree.isLeafVertex x = true) := fun x _ y _ hxy ↦
    T'.emb.injective (Subtype.ext hxy)
  have hfilter_card :
      (Finset.univ.filter fun x : (BinaryTree.fullBinary h).Vertices ↦
        BinaryTree.isLeafVertex x = true).card = 2 ^ h := by
    rw [BinaryTree.card_filter_isLeafVertex, BinaryTree.leafCount_fullBinary]
  have hcard : T'.terminals.card = 2 ^ h := by
    rw [InducedFullBinarySubtree.terminals, Finset.card_image_of_injOn hinj, hfilter_card]
  refine ⟨hcard, ?_⟩
  simp only [InducedFullBinarySubtree.centroid, hcard, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  exact Finset.sum_image hinj

/-- **Lemma 5.1 (`arxiv.tex:403-410`)**:
let `T` be a relatively minimal Steiner tree of the regular `n`-simplex, `T'` an induced full binary
subtree of height `h ≥ 1` with degree-`1` terminal leaves, `r_{T'} = T'.root` its root Steiner
point, and `u_out` the unique neighbor of `r_{T'}` in `T` outside `T'`. Then:
1. For every vertex `s` in `(T \ T') ∪ {r_{T'}}` (in particular every Steiner point outside `T'` or
   equal to `r_{T'}`, as well as `u_out`) and all `i, j : Fin n` with
   `simplexVertex n i ∈ T'.terminals` and `simplexVertex n j ∈ T'.terminals`,
   `(s : _) i = (s : _) j`.
2. The extending line `extendingLine (T'.root : _) (u_out : _)` of the edge `e_{T'}` passes through
   `T'.centroid`. -/
theorem lem_5_2_induced_fullBinary_symmetries {n h : ℕ}
    {T : SteinerTree (regularSimplexTerminals n)} (hrel : IsRelativelyMinimal T)
    (T' : InducedFullBinarySubtree T h) :
    (∀ s : ↥T.vertices, (s ∉ Set.range T'.emb ∨ s = T'.root) →
      ∀ i j : Fin n,
        simplexVertex n i ∈ T'.terminals →
        simplexVertex n j ∈ T'.terminals →
        (s : EuclideanSpace ℝ (Fin n)) i = (s : EuclideanSpace ℝ (Fin n)) j) ∧
    ∀ u_out : ↥T.vertices, u_out ∉ Set.range T'.emb → T.graph.Adj T'.root u_out →
      T'.centroid ∈ extendingLine (T'.root : EuclideanSpace ℝ (Fin n)) (u_out : _) := by
  classical
  have hn_pos : 1 ≤ n := by
    have hcard_le : T'.terminals.card ≤ (regularSimplexTerminals n).card := by
      refine Finset.card_le_card fun p hp ↦ ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact T'.leaf_mem_terminals x (Finset.mem_filter.mp hx).2
    rw [(terminals_card_and_centroid_eq T').1, card_regularSimplexTerminals] at hcard_le
    exact (Nat.one_le_pow h 2 (by decide)).trans hcard_le
  have hP_ne := regularSimplexTerminals_nonempty hn_pos
  have haff := affineIndependent_regularSimplexTerminals n
  -- Part 1: coordinate equality on (T \ T') ∪ {r_{T'}}
  have hpart1 : ∀ s : ↥T.vertices, (s ∉ Set.range T'.emb ∨ s = T'.root) →
      ∀ i j : Fin n,
        simplexVertex n i ∈ T'.terminals →
        simplexVertex n j ∈ T'.terminals →
        (s : EuclideanSpace ℝ (Fin n)) i = (s : EuclideanSpace ℝ (Fin n)) j := by
    intro s hs i j hi hj
    obtain ⟨x₁, hx₁_f, hx₁_eq⟩ := Finset.mem_image.mp hi
    obtain ⟨x₂, hx₂_f, hx₂_eq⟩ := Finset.mem_image.mp hj
    obtain ⟨α, hα_root, hα_leaf, hα_12⟩ :=
      exists_rootFixing_iso_mapping_leaves (Finset.mem_filter.mp hx₁_f).2
        (Finset.mem_filter.mp hx₂_f).2
    obtain ⟨ψ, σ, hψ_emb, hψ_out, hψ_root, hψP⟩ :=
      T'.liftRootFixingAutomorphism hrel.1 α hα_root hα_leaf
    have hψ_all :=
      relMin_automorphism_eq_of_affineIndependent hP_ne haff hrel (permSimplex σ) ψ hψP
    have hσ_ij : σ i = j := by
      have h1 : ((ψ (T'.emb x₁) : ↥T.vertices) : EuclideanSpace ℝ (Fin n)) = simplexVertex n j := by
        rw [hψ_emb, hα_12, hx₂_eq]
      have h2 : ((ψ (T'.emb x₁) : ↥T.vertices) : EuclideanSpace ℝ (Fin n)) =
          simplexVertex n (σ i) := by
        rw [hψ_all (T'.emb x₁), hx₁_eq, permSimplex_simplexVertex]
      exact simplexVertex_injective n (h2.symm.trans h1)
    have hψ_s : ψ s = s := by
      rcases hs with hout | rfl
      · exact hψ_out s hout
      · exact hψ_root
    have hs_perm : (s : EuclideanSpace ℝ (Fin n)) = permSimplex σ (s : _) := by
      simpa [hψ_s] using hψ_all s
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hs_perm
    have hsymm_ji : σ.symm j = i := (Equiv.symm_apply_eq σ).mpr hσ_ij.symm
    simpa [permSimplex_apply, hsymm_ji] using hval.symm
  -- Part 2: induction on height h = m + 1 showing centroid - root = -α_c • unitVec root u_out
  have hpart2_ray : ∀ (m : ℕ) (S : InducedFullBinarySubtree T (m + 1)) (u_out : ↥T.vertices),
      u_out ∉ Set.range S.emb → T.graph.Adj S.root u_out →
      ∃ α_c : ℝ, 0 < α_c ∧
        S.centroid - S.root.1 = -α_c • unitVec S.root.1 u_out.1 := by
    intro m; induction m with
    | zero =>
      intro S u_out hu_out hadj_out
      let r := S.root
      let zero_root : (BinaryTree.fullBinary 0).Vertices := (BinaryTree.fullBinary 0).rootVertex
      let wL : ↥T.vertices := S.emb (.inr (.inl zero_root))
      let wR : ↥T.vertices := S.emb (.inr (.inr zero_root))
      have hrL : T.graph.Adj r wL := S.emb.map_rel_iff.mpr
        ((fullBinary_succ_adj_iff _ _).mpr
          ((BinaryTree.toRootedGraph_node_adj_inl_inr_inl _ _ () zero_root).mpr rfl))
      have hrR : T.graph.Adj r wR := S.emb.map_rel_iff.mpr
        ((fullBinary_succ_adj_iff _ _).mpr
          ((BinaryTree.toRootedGraph_node_adj_inl_inr_inr _ _ () zero_root).mpr rfl))
      have hwLR_ne : wL ≠ wR := fun h ↦ nomatch (S.emb.injective h)
      have hu_ne_L : u_out ≠ wL := fun h ↦ hu_out ⟨.inr (.inl zero_root), h.symm⟩
      have hu_ne_R : u_out ≠ wR := fun h ↦ hu_out ⟨.inr (.inr zero_root), h.symm⟩
      have hN_r : T.graph.neighborFinset r = {u_out, wL, wR} := by
        have hsub : ({u_out, wL, wR} : Finset ↥T.vertices) ⊆ T.graph.neighborFinset r := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact (T.graph.mem_neighborFinset _ _).mpr hadj_out
          · exact (T.graph.mem_neighborFinset _ _).mpr hrL
          · exact (T.graph.mem_neighborFinset _ _).mpr hrR
        have hc3 : ({u_out, wL, wR} : Finset ↥T.vertices).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hu_ne_L, hu_ne_R]),
            Finset.card_pair hwLR_ne]
        have hdeg_r : (T.graph.neighborFinset r).card = 3 := by
          rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
          exact hrel.1 r S.root_notMem_terminals
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hsum_u : unitVec r.1 u_out.1 + unitVec r.1 wL.1 + unitVec r.1 wR.1 = 0 := by
        have h0 := sum_unitVec_eq_zero_of_isRelativelyMinimal hrel S.root_notMem_terminals
        rw [hN_r, Finset.sum_insert (by simp [hu_ne_L, hu_ne_R]),
          Finset.sum_pair hwLR_ne, ← add_assoc] at h0
        exact h0
      obtain ⟨ψ, σ, hψ_emb, _, hψ_root, hψP⟩ :=
        obs_5_4_swap_children_automorphism hrel.1 S (.inl ())
      have hψ_all :=
        relMin_automorphism_eq_of_affineIndependent hP_ne haff hrel (permSimplex σ) ψ hψP
      have hperm_r : permSimplex σ r.1 = r.1 := by
        simpa [r, hψ_root] using (hψ_all r).symm
      have hperm_L : permSimplex σ wL.1 = wR.1 := by
        have := hψ_all wL
        have hswap : ψ wL = wR := hψ_emb (.inr (.inl zero_root))
        simpa [hswap] using this.symm
      have hdist_eq : dist r.1 wR.1 = dist r.1 wL.1 := by
        conv_rhs => rw [← (permSimplex σ).isometry.dist_eq r.1 wL.1, hperm_r, hperm_L]
      let d_c : ℝ := dist r.1 wL.1
      have hd_pos : 0 < d_c :=
        dist_pos.mpr fun h ↦ T.graph.ne_of_adj hrL (Subtype.ext h)
      have hc_eq : S.centroid = (2 : ℝ)⁻¹ • (wL.1 + wR.1) := by
        rw [(terminals_card_and_centroid_eq S).2]
        have hleaves : (Finset.univ.filter fun x : (BinaryTree.fullBinary 1).Vertices ↦
            BinaryTree.isLeafVertex x = true) =
            {fullBinaryInL zero_root, fullBinaryInR zero_root} := by
          ext x
          rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ⟨_, hx⟩ ↦ ?_, fun hx ↦ ⟨Finset.mem_univ x, ?_⟩⟩
          · rcases x with ⟨⟨⟩⟩ | (u | v)
            · exact nomatch hx
            · rcases u with ⟨⟩; exact Or.inl rfl
            · rcases v with ⟨⟩; exact Or.inr rfl
          · rcases hx with rfl | rfl <;> rfl
        have hne_LR : fullBinaryInL zero_root ≠ fullBinaryInR zero_root :=
          fun h ↦ nomatch h
        rw [hleaves, Finset.sum_pair hne_LR, pow_one]
        rfl
      have hsub_L : wL.1 - r.1 = d_c • unitVec r.1 wL.1 := by
        simp only [d_c, unitVec_eq_smul_sub, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      have hsub_R : wR.1 - r.1 = d_c • unitVec r.1 wR.1 := by
        have hdR_pos : 0 < dist r.1 wR.1 := hdist_eq.symm ▸ hd_pos
        rw [show d_c = dist r.1 wR.1 from hdist_eq.symm]
        simp only [unitVec_eq_smul_sub, smul_smul, mul_inv_cancel₀ hdR_pos.ne', one_smul]
      refine ⟨d_c / 2, half_pos hd_pos, ?_⟩
      have h1 : S.centroid - r.1 = (1 / 2 : ℝ) • ((wL.1 - r.1) + (wR.1 - r.1)) := by
        rw [hc_eq]; module
      have h2 : unitVec r.1 wL.1 + unitVec r.1 wR.1 = -unitVec r.1 u_out.1 := by
        calc unitVec r.1 wL.1 + unitVec r.1 wR.1
            = (unitVec r.1 u_out.1 + unitVec r.1 wL.1 + unitVec r.1 wR.1) -
                unitVec r.1 u_out.1 := by abel
          _ = -unitVec r.1 u_out.1 := by rw [hsum_u, zero_sub]
      rw [h1, hsub_L, hsub_R, ← smul_add, h2]
      module
    | succ k ih =>
      intro S u_out hu_out hadj_out
      let r := S.root
      let r_sub := (BinaryTree.fullBinary (k + 1)).rootVertex
      let wL : ↥T.vertices := S.emb (.inr (.inl r_sub))
      let wR : ↥T.vertices := S.emb (.inr (.inr r_sub))
      have hrL : T.graph.Adj r wL := S.emb.map_rel_iff.mpr
        ((fullBinary_succ_adj_iff _ _).mpr
          ((BinaryTree.toRootedGraph_node_adj_inl_inr_inl _ _ () r_sub).mpr rfl))
      have hrR : T.graph.Adj r wR := S.emb.map_rel_iff.mpr
        ((fullBinary_succ_adj_iff _ _).mpr
          ((BinaryTree.toRootedGraph_node_adj_inl_inr_inr _ _ () r_sub).mpr rfl))
      have hwLR_ne : wL ≠ wR := fun h ↦ nomatch (S.emb.injective h)
      have hu_ne_L : u_out ≠ wL := fun h ↦ hu_out ⟨.inr (.inl r_sub), h.symm⟩
      have hu_ne_R : u_out ≠ wR := fun h ↦ hu_out ⟨.inr (.inr r_sub), h.symm⟩
      have hN_r : T.graph.neighborFinset r = {u_out, wL, wR} := by
        have hsub : ({u_out, wL, wR} : Finset ↥T.vertices) ⊆ T.graph.neighborFinset r := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact (T.graph.mem_neighborFinset _ _).mpr hadj_out
          · exact (T.graph.mem_neighborFinset _ _).mpr hrL
          · exact (T.graph.mem_neighborFinset _ _).mpr hrR
        have hc3 : ({u_out, wL, wR} : Finset ↥T.vertices).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hu_ne_L, hu_ne_R]),
            Finset.card_pair hwLR_ne]
        have hdeg_r : (T.graph.neighborFinset r).card = 3 := by
          rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
          exact hrel.1 r S.root_notMem_terminals
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hsum_u : unitVec r.1 u_out.1 + unitVec r.1 wL.1 + unitVec r.1 wR.1 = 0 := by
        have h0 := sum_unitVec_eq_zero_of_isRelativelyMinimal hrel S.root_notMem_terminals
        rw [hN_r, Finset.sum_insert (by simp [hu_ne_L, hu_ne_R]),
          Finset.sum_pair hwLR_ne, ← add_assoc] at h0
        exact h0
      -- Build left and right child InducedFullBinarySubtrees SL and SR of height k + 1
      let embL : (BinaryTree.fullBinary (k + 1)).toRootedGraph ↪g T.graph :=
        { toFun := fun x ↦ S.emb (.inr (.inl x))
          inj' := fun x₁ x₂ h ↦ Sum.inl.inj (Sum.inr.inj (S.emb.injective h))
          map_rel_iff' := fun {x₁ x₂} ↦
            S.emb.map_rel_iff.trans ((fullBinary_succ_adj_iff _ _).trans
              (BinaryTree.toRootedGraph_node_adj_inr_inl_inr_inl _ _ x₁ x₂)) }
      let embR : (BinaryTree.fullBinary (k + 1)).toRootedGraph ↪g T.graph :=
        { toFun := fun y ↦ S.emb (.inr (.inr y))
          inj' := fun y₁ y₂ h ↦ Sum.inr.inj (Sum.inr.inj (S.emb.injective h))
          map_rel_iff' := fun {y₁ y₂} ↦
            S.emb.map_rel_iff.trans ((fullBinary_succ_adj_iff _ _).trans
              (BinaryTree.toRootedGraph_node_adj_inr_inr_inr_inr _ _ y₁ y₂)) }
      let SL : InducedFullBinarySubtree T (k + 1) :=
        { one_le_height := Nat.succ_le_succ (Nat.zero_le k)
          emb := embL
          leaf_mem_terminals := fun x hx ↦ S.leaf_mem_terminals (.inr (.inl x)) hx
          internal_notMem_terminals := fun x hx ↦ S.internal_notMem_terminals (.inr (.inl x)) hx
          leaf_degree_one := fun x hx ↦ S.leaf_degree_one (.inr (.inl x)) hx }
      let SR : InducedFullBinarySubtree T (k + 1) :=
        { one_le_height := Nat.succ_le_succ (Nat.zero_le k)
          emb := embR
          leaf_mem_terminals := fun y hy ↦ S.leaf_mem_terminals (.inr (.inr y)) hy
          internal_notMem_terminals := fun y hy ↦ S.internal_notMem_terminals (.inr (.inr y)) hy
          leaf_degree_one := fun y hy ↦ S.leaf_degree_one (.inr (.inr y)) hy }
      have hr_not_L : r ∉ Set.range SL.emb := by
        rintro ⟨x, hx⟩
        exact nomatch (S.emb.injective hx)
      obtain ⟨αL, hαL_pos, hSL_ray⟩ := ih SL r hr_not_L hrL.symm
      -- Root child-swap symmetry sends SL to SR and fixes r!
      obtain ⟨ψ, σ, hψ_emb, _, hψ_root, hψP⟩ :=
        obs_5_4_swap_children_automorphism hrel.1 S (.inl ())
      have hψ_all :=
        relMin_automorphism_eq_of_affineIndependent hP_ne haff hrel (permSimplex σ) ψ hψP
      have hperm_r : permSimplex σ r.1 = r.1 := by
        simpa [r, hψ_root] using (hψ_all r).symm
      have hperm_wL : permSimplex σ wL.1 = wR.1 := by
        have := hψ_all wL
        have hswap : ψ wL = wR := hψ_emb (.inr (.inl r_sub))
        simpa [hswap] using this.symm
      have hdist_eq : dist r.1 wR.1 = dist r.1 wL.1 := by
        conv_rhs => rw [← (permSimplex σ).isometry.dist_eq r.1 wL.1, hperm_r, hperm_wL]
      have hperm_cL : permSimplex σ SL.centroid = SR.centroid := by
        rw [(terminals_card_and_centroid_eq SL).2, (terminals_card_and_centroid_eq SR).2,
          map_smul, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        change permSimplex σ (S.emb (.inr (.inl x))).1 = (S.emb (.inr (.inr x))).1
        have h1 := hψ_all (S.emb (.inr (.inl x)))
        have h2 : ψ (S.emb (.inr (.inl x))) = S.emb (.inr (.inr x)) := hψ_emb (.inr (.inl x))
        rw [← h1, h2]
      have hSL_ray' : SL.centroid - wL.1 = αL • unitVec r.1 wL.1 := by
        have hsym := unitVec_symm wL.1 r.1
        change SL.centroid - wL.1 = -αL • unitVec wL.1 r.1 at hSL_ray
        rw [hSL_ray, hsym, smul_neg, neg_smul, neg_neg]
      have hSR_ray' : SR.centroid - wR.1 = αL • unitVec r.1 wR.1 := by
        have hmap := congrArg (permSimplex σ) hSL_ray'
        rw [map_sub, hperm_cL, hperm_wL, map_smul] at hmap
        have hu_map : permSimplex σ (unitVec r.1 wL.1) = unitVec r.1 wR.1 := by
          simp only [unitVec_eq_smul_sub, map_smul, map_sub, hperm_r, hperm_wL, hdist_eq]
        rwa [hu_map] at hmap
      let d_c : ℝ := dist r.1 wL.1
      have hd_pos : 0 < d_c :=
        dist_pos.mpr fun h ↦ T.graph.ne_of_adj hrL (Subtype.ext h)
      have hcL_r : SL.centroid - r.1 = (d_c + αL) • unitVec r.1 wL.1 := by
        have hsub : wL.1 - r.1 = d_c • unitVec r.1 wL.1 := by
          simp only [d_c, unitVec_eq_smul_sub, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
        calc SL.centroid - r.1 = (SL.centroid - wL.1) + (wL.1 - r.1) := by abel
          _ = (d_c + αL) • unitVec r.1 wL.1 := by rw [hSL_ray', hsub]; module
      have hcR_r : SR.centroid - r.1 = (d_c + αL) • unitVec r.1 wR.1 := by
        have hdR_pos : 0 < dist r.1 wR.1 := hdist_eq.symm ▸ hd_pos
        have hsub : wR.1 - r.1 = d_c • unitVec r.1 wR.1 := by
          rw [show d_c = dist r.1 wR.1 from hdist_eq.symm]
          simp only [unitVec_eq_smul_sub, smul_smul, mul_inv_cancel₀ hdR_pos.ne', one_smul]
        calc SR.centroid - r.1 = (SR.centroid - wR.1) + (wR.1 - r.1) := by abel
          _ = (d_c + αL) • unitVec r.1 wR.1 := by rw [hSR_ray', hsub]; module
      have hc_mid : S.centroid = (1 / 2 : ℝ) • (SL.centroid + SR.centroid) := by
        rw [(terminals_card_and_centroid_eq S).2, (terminals_card_and_centroid_eq SL).2,
          (terminals_card_and_centroid_eq SR).2]
        let FL := Finset.univ.filter fun x : (BinaryTree.fullBinary (k + 1)).Vertices ↦
          BinaryTree.isLeafVertex x = true
        let F_all := Finset.univ.filter fun z : (BinaryTree.fullBinary (k + 2)).Vertices ↦
          BinaryTree.isLeafVertex z = true
        have hinjL : Function.Injective (@fullBinaryInL (k + 1)) :=
          fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)
        have hinjR : Function.Injective (@fullBinaryInR (k + 1)) :=
          fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)
        have hsplit : F_all = FL.image fullBinaryInL ∪ FL.image fullBinaryInR := by
          ext z
          rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_image]
          refine ⟨fun ⟨_, hz⟩ ↦ ?_, fun hz ↦ ⟨Finset.mem_univ z, ?_⟩⟩
          · rcases z with ⟨⟨⟩⟩ | (x | y)
            · exact nomatch hz
            · exact Or.inl ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hz⟩, rfl⟩
            · exact Or.inr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hz⟩, rfl⟩
          · rcases hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
            · exact (Finset.mem_filter.mp hx).2
            · exact (Finset.mem_filter.mp hy).2
        have hdisj : Disjoint (FL.image fullBinaryInL) (FL.image fullBinaryInR) := by
          rw [Finset.disjoint_left]
          intro z h1 h2
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h2
          exact nomatch hy
        change ((2 : ℝ) ^ (k + 2))⁻¹ • ∑ z ∈ F_all, (S.emb z).1 =
          (1 / 2 : ℝ) • (((2 : ℝ) ^ (k + 1))⁻¹ • ∑ x ∈ FL, (S.emb (fullBinaryInL x)).1 +
            ((2 : ℝ) ^ (k + 1))⁻¹ • ∑ y ∈ FL, (S.emb (fullBinaryInR y)).1)
        rw [hsplit, Finset.sum_union hdisj,
          Finset.sum_image (fun _ _ _ _ h ↦ hinjL h),
          Finset.sum_image (fun _ _ _ _ h ↦ hinjR h)]
        have hpow : ((2 : ℝ) ^ (k + 2))⁻¹ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹ := by
          rw [pow_succ, mul_inv_rev]; ring
        rw [hpow]
        module
      refine ⟨(d_c + αL) / 2, by positivity, ?_⟩
      have h1 : S.centroid - r.1 = (1 / 2 : ℝ) • ((SL.centroid - r.1) + (SR.centroid - r.1)) := by
        rw [hc_mid]; module
      have h2 : unitVec r.1 wL.1 + unitVec r.1 wR.1 = -unitVec r.1 u_out.1 := by
        calc unitVec r.1 wL.1 + unitVec r.1 wR.1
            = (unitVec r.1 u_out.1 + unitVec r.1 wL.1 + unitVec r.1 wR.1) -
                unitVec r.1 u_out.1 := by abel
          _ = -unitVec r.1 u_out.1 := by rw [hsum_u, zero_sub]
      rw [h1, hcL_r, hcR_r, ← smul_add, h2]
      module
  refine ⟨hpart1, fun u_out hu_out hadj_out ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' T'.one_le_height
  obtain ⟨α_c, _, hray⟩ := hpart2_ray m T' u_out hu_out hadj_out
  apply mem_extendingLine_of_sub_eq_smul (t := -α_c * (dist T'.root.1 u_out.1)⁻¹)
  simpa [unitVec_eq_smul_sub, smul_smul, neg_mul] using hray

end Papers.arxiv_2312_01252
