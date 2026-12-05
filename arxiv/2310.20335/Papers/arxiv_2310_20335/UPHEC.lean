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

public import Papers.arxiv_2310_20335.Preliminaries
public import Papers.arxiv_2310_20335.Uplift

import Mathlib.Data.Finset.Powerset

/-!
# Hypergraph Projection and Uplifted-Projected $\mathcal{H}$-Eigenvector Centrality ($p$-UPHEC)

Formalizes hypergraph projection and the combined uplifted-projected $\mathcal{H}$-eigenvector
centrality ($p$-UPHEC) of Section 4 (`HEC-uplift.tex`,
`\subsection{Uplifting and projecting hypergraphs}`, Definitions 4.3–4.4, Lemma 4.5, Theorem 4.6,
Example 4.7, and eq. `(IV.9)`) of Contreras-Aso, Pérez-Corral, and Romance (*Uplifting edges in
higher order networks: spectral centralities for non-uniform hypergraphs*, `arXiv:2310.20335`):

* **Projected Hypergraph (`Hypergraph.projectedHypergraph`,
  `Hypergraph.isConnected_projectedHypergraph`, `Hypergraph.projectionCount`)**: retains hyperedges
  of size `≤ p`, decomposes every hyperedge of size `> p` into its `p`-element subsets, preserves
  strong connectedness for all `p ≥ 2`, and records subset-participation multiplicities.
* **$p$-UPHEC Tensor, Strong Connectedness, and Weak Irreducibility (`Hypergraph.uphecTensor`,
  `Hypergraph.projectedTensor`, `Hypergraph.isConnected_upliftSupport_projectedHypergraph`,
  `Hypergraph.isWeaklyIrreducible_uphecTensor`, `Hypergraph.isWeaklyIrreducible_projectedTensor`)**:
  combines subset-participation projection weights on `p`-subsets with `Hypergraph.upliftWeight` on
  hyperedges of size `< p`, proving strong connectedness of the uplifted projected hypergraph and
  weak irreducibility of the resulting uniform tensor for all `p ≥ 2`.
* **Existence, Uniqueness, Automorphism Invariance, Example, and Complexity
  (`Hypergraph.IsUPHECVec`, `Hypergraph.exists_pos_smul_of_isUPHECVec`,
  `Hypergraph.existsUnique_uphecVec_l1`, `Hypergraph.uphecVec`, `Hypergraph.uphecVec_comp_of_perm`,
  `Hypergraph.exampleUPHECHypergraph`, `Hypergraph.exampleUPHEC_c3_eq_c4`,
  `Hypergraph.tensorCreationOps_eq`)**: establishes Perron–Frobenius existence and uniqueness of
  the `p`-UPHEC vector, verifies equality of nodes `4` and `5` (`3` and `4` in `Fin 6`) across all
  `p ≥ 2` in Example 4.7, and proves the exact tensor-creation operation-count identity.

## Main declarations

* `Hypergraph.projectedHypergraph`, `Hypergraph.isConnected_projectedHypergraph`,
  `Hypergraph.projectionCount`, `Hypergraph.projectionCount_pos_iff`: order-`p` hypergraph
  projection, connectedness preservation, and subset-participation counts.
* `Hypergraph.uphecTensor`, `Hypergraph.projectedTensor`,
  `Hypergraph.isConnected_upliftSupport_projectedHypergraph`,
  `Hypergraph.isWeaklyIrreducible_uphecTensor`, `Hypergraph.isWeaklyIrreducible_projectedTensor`:
  combined uplifted-projected and pure-projected tensors, strong connectedness, and weak
  irreducibility.
* `Hypergraph.IsUPHECVec`, `Hypergraph.exists_pos_smul_of_isUPHECVec`,
  `Hypergraph.existsUnique_uphecVec_l1`, `Hypergraph.uphecVec`, `Hypergraph.uphecVec_spec`,
  `Hypergraph.uphecVec_comp_of_perm`: `p`-UPHEC definition, existence, uniqueness, and automorphism
  equivariance.
* `Hypergraph.exampleUPHECHypergraph`, `Hypergraph.hasNonemptyEdges_exampleUPHECHypergraph`,
  `Hypergraph.isConnected_exampleUPHECHypergraph`, `Hypergraph.exampleUPHEC_c3_eq_c4`,
  `Hypergraph.tensorCreationOps_eq`: Example 4.7 verification and computational complexity
  identity.

## Source correspondence

* `HEC-uplift.tex` (`\subsection{Uplifting and projecting hypergraphs}`):
  - Definition 4.3 (`\label{def:projection}`, eq. `(IV.5)`) -> `Hypergraph.projectedHypergraph`,
    `Hypergraph.projectedHypergraph_vertexSet`, `Hypergraph.mem_projectedHypergraph_edgeSet`,
    `Hypergraph.isConnected_projectedHypergraph`, `Hypergraph.projectionCount`,
    `Hypergraph.projectionCount_pos_iff`;
  - Definition 4.4 (`\label{def:p-UPHEC}`) -> `Hypergraph.uphecTensor`,
    `Hypergraph.projectedTensor`, `Hypergraph.isSymmetric_uphecTensor`,
    `Hypergraph.isNonneg_uphecTensor`, `Hypergraph.isSymmetric_projectedTensor`,
    `Hypergraph.isNonneg_projectedTensor`, `Hypergraph.IsUPHECVec`;
  - Lemma 4.5 (`\label{lem:projected-connected}`) ->
    `Hypergraph.isConnected_upliftSupport_projectedHypergraph`,
    `Hypergraph.isWeaklyIrreducible_uphecTensor`, `Hypergraph.isWeaklyIrreducible_projectedTensor`;
  - Theorem 4.6 (Existence and uniqueness of UPHEC, titled `UHEC` in source typo) ->
    `Hypergraph.exists_pos_smul_of_isUPHECVec`, `Hypergraph.existsUnique_uphecVec_l1`,
    `Hypergraph.uphecVec`, `Hypergraph.uphecVec_spec`, `Hypergraph.uphecVec_comp_of_perm`;
  - Example 4.7 (`\label{ex:UPHEC}`, eqs. `(IV.6)`–`(IV.8)`, Table 1 `\label{tab:example_UHEC}`) ->
    `Hypergraph.exampleUPHECHypergraph`, `Hypergraph.hasNonemptyEdges_exampleUPHECHypergraph`,
    `Hypergraph.isConnected_exampleUPHECHypergraph`, `Hypergraph.exampleUPHEC_c3_eq_c4`;
  - Computational complexity (`\paragraph{Notes on computational complexity}`, eq. `(IV.9)`) ->
    `Hypergraph.tensorCreationOps_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2310_20335

open scoped BigOperators Finset

namespace Hypergraph

open _root_.Hypergraph

/-! ### Section 1: Hypergraph Projection and $p$-UPHEC -/

section ProjectionAndUPHEC

/-- The order-`p` projected hypergraph of `H`: retains all hyperedges of `H` of cardinality at most
`p` and replaces every hyperedge of cardinality strictly greater than `p` by all of its `p`-element
subsets. -/
noncomputable def projectedHypergraph {V : Type*} (p : ℕ) (H : Hypergraph V) : Hypergraph V where
  vertexSet := V(H)
  edgeSet :=
    {e ∈ E(H) | e.ncard ≤ p} ∪
      {s : Set V | ∃ e ∈ E(H), p < e.ncard ∧ s ⊆ e ∧ s.ncard = p}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro s (⟨hs, -⟩ | ⟨e, he, -, hse, -⟩)
    · exact H.subset_vertexSet_of_mem_edgeSet hs
    · exact hse.trans (H.subset_vertexSet_of_mem_edgeSet he)

/-- The vertex set of `projectedHypergraph p H` equals `V(H)`. -/
@[simp, grind =]
theorem projectedHypergraph_vertexSet {V : Type*} (p : ℕ) (H : Hypergraph V) :
    V(projectedHypergraph p H) = V(H) := rfl

/-- Membership characterization of `E(projectedHypergraph p H)`. -/
@[simp, grind =]
theorem mem_projectedHypergraph_edgeSet {V : Type*} {p : ℕ} {H : Hypergraph V} {s : Set V} :
    s ∈ E(projectedHypergraph p H) ↔
      (s ∈ E(H) ∧ s.ncard ≤ p) ∨ (∃ e ∈ E(H), p < e.ncard ∧ s ⊆ e ∧ s.ncard = p) := Iff.rfl

private lemma exists_subset_card_eq_of_pair {V : Type*} {p : ℕ} (hp : 2 ≤ p)
    {e : Finset V} (he : p ≤ #e) {u v : V} (hu : u ∈ e) (hv : v ∈ e) (huv : u ≠ v) :
    ∃ s : Finset V, s ⊆ e ∧ #s = p ∧ u ∈ s ∧ v ∈ s := by
  classical
  have hy_er : v ∈ e.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  set rest : Finset V := (e.erase u).erase v
  have hcard_rest : p - 2 ≤ #rest := by
    dsimp only [rest]; rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem hu]; omega
  obtain ⟨r, hr_sub, hr_card⟩ := Finset.exists_subset_card_eq hcard_rest
  have hu_not : u ∉ r := fun hur ↦
    (Finset.mem_erase.mp (Finset.erase_subset _ _ (hr_sub hur))).1 rfl
  have hv_not : v ∉ r := fun hvr ↦ (Finset.mem_erase.mp (hr_sub hvr)).1 rfl
  have hu_not_ins : u ∉ insert v r := by simp [huv, hu_not]
  refine ⟨insert u (insert v r), fun z hz ↦ ?_, ?_, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  · rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hu
    · rcases Finset.mem_insert.mp hz' with rfl | hzr
      · exact hv
      · exact Finset.erase_subset _ _ (Finset.erase_subset _ _ (hr_sub hzr))
  · rw [Finset.card_insert_of_notMem hu_not_ins, Finset.card_insert_of_notMem hv_not, hr_card]
    omega

private lemma exists_inj_tuple_of_card_eq {α : Type*} [DecidableEq α] {p : ℕ} (hp : 2 ≤ p)
    {s : Finset α} (hs : #s = p) {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    ∃ t : Fin p → α, Finset.univ.image t = s ∧ t ⟨0, by omega⟩ = x ∧ t ⟨1, by omega⟩ = y := by
  have hy_er : y ∈ s.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  set rest : Finset α := (s.erase x).erase y
  have hcard_rest : #rest = p - 2 := by
    dsimp only [rest]; rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem hx, hs]; omega
  let eqv : Fin (p - 2) ≃ rest := (Fintype.equivFinOfCardEq (by simp [hcard_rest])).symm
  let t : Fin p → α := fun j ↦
    if _h0 : j.val = 0 then x else if _h1 : j.val = 1 then y else (eqv ⟨j.val - 2, by omega⟩ : α)
  refine ⟨t, ?_, by simp [t], by simp [t]⟩
  ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]; refine ⟨?_, ?_⟩
  · rintro ⟨j, rfl⟩
    by_cases h0 : j.val = 0
    · simp [t, h0, hx]
    · by_cases h1 : j.val = 1
      · simp [t, h1, hy]
      · simp only [t, h0, h1, ↓reduceDIte]
        exact Finset.erase_subset _ _ (Finset.erase_subset _ _ (eqv _).2)
  · intro hzs
    by_cases hzx : z = x
    · exact ⟨⟨0, by omega⟩, by simp [t, hzx]⟩
    · by_cases hzy : z = y
      · exact ⟨⟨1, by omega⟩, by simp [t, hzy]⟩
      · let k := eqv.symm ⟨z, Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hzs⟩⟩⟩
        have hk0 : k.val + 2 ≠ 0 := by omega
        have hk1 : k.val + 2 ≠ 1 := by omega
        refine ⟨⟨k.val + 2, by omega⟩, ?_⟩
        simp only [t, hk0, hk1, ↓reduceDIte, Nat.add_sub_cancel]
        exact congrArg Subtype.val (eqv.apply_symm_apply _)

/-- If `H` is strongly connected on a nonempty finite vertex type `V` (`V(H) = Set.univ`) and
`2 ≤ p`, then `projectedHypergraph p H` is strongly connected. -/
theorem isConnected_projectedHypergraph {V : Type*} [Finite V] [Nonempty V] {p : ℕ} (hp : 2 ≤ p)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hConn : H.IsConnected) :
    (projectedHypergraph p H).IsConnected := by
  classical
  rw [isConnected_iff_forall_cut (by rw [projectedHypergraph_vertexSet, hV])]
  intro I hIne hIuniv
  obtain ⟨e, heE, ⟨x, hxe, hxI⟩, ⟨y, hye, hyI⟩⟩ :=
    (H.isConnected_iff_forall_cut hV).mp hConn I hIne hIuniv
  have hfin : e.Finite := Set.toFinite e
  rcases le_or_gt e.ncard p with hle | hgt
  · exact ⟨e, mem_projectedHypergraph_edgeSet.mpr (Or.inl ⟨heE, hle⟩), ⟨x, hxe, hxI⟩, ⟨y, hye, hyI⟩⟩
  · set ef := hfin.toFinset
    have hcard_ef : #ef = e.ncard := (Set.ncard_eq_toFinset_card e hfin).symm
    have hxy : x ≠ y := fun heq ↦ hyI (heq ▸ hxI)
    obtain ⟨s, hse, hscard, hxs, hys⟩ := exists_subset_card_eq_of_pair (e := ef) hp (by omega)
      (by simpa [ef] using hxe) (by simpa [ef] using hye) hxy
    refine ⟨(s : Set V), mem_projectedHypergraph_edgeSet.mpr (Or.inr ⟨e, heE, hgt, ?_, ?_⟩),
      ⟨x, hxs, hxI⟩, ⟨y, hys, hyI⟩⟩
    · intro z hz; exact (Set.Finite.mem_toFinset hfin).mp (hse hz)
    · simpa [Set.ncard_coe_finset] using hscard

variable {V : Type*} [Fintype V]

/-- The number of hyperedges `e ∈ H.edgeFinset` of cardinality at least `p` that contain a finite
vertex subset `s : Finset V`. -/
noncomputable def projectionCount (p : ℕ) (H : Hypergraph V) (s : Finset V) : ℕ := by
  classical
  exact #(H.edgeFinset.filter fun e ↦ p ≤ #e ∧ s ⊆ e)

/-- Definitional unfolding of `Hypergraph.projectionCount`. -/
theorem projectionCount_def (p : ℕ) (H : Hypergraph V) (s : Finset V) :
    projectionCount p H s = by
      classical exact #(H.edgeFinset.filter fun e ↦ p ≤ #e ∧ s ⊆ e) := rfl

/-- Positivity characterization of `Hypergraph.projectionCount`: `0 < projectionCount p H s` if
and only if some hyperedge `e ∈ H.edgeFinset` of cardinality `p ≤ #e` contains `s`. -/
theorem projectionCount_pos_iff {p : ℕ} {H : Hypergraph V} {s : Finset V} :
    0 < projectionCount p H s ↔ ∃ e ∈ H.edgeFinset, p ≤ #e ∧ s ⊆ e := by
  classical
  rw [projectionCount_def, Finset.card_pos, Finset.Nonempty]
  simp only [Finset.mem_filter]

/-- The order-`p` uplifted-projected tensor `uphecTensor p H` on `Option V`:
* on a tuple `t : Fin p → Option V` containing no `none` whose entries span a `p`-element vertex
  subset `s : Finset V`, its entry is `(projectionCount p H s : ℝ)`;
* on a tuple whose multiset is `upliftEdge p e` for some `e ∈ H.edgeFinset` with `#e < p`, its
  entry is `upliftWeight p (Multiset.count none (tupleMultiset t))`;
* `0` otherwise. -/
noncomputable def uphecTensor (p : ℕ) (H : Hypergraph V) : Hypermatrix p (Option V) ℝ :=
  fun t ↦ by
    classical
    exact if Multiset.count (none : Option V) (tupleMultiset t) = 0 then
      let s : Finset V := (Finset.univ.image t).biUnion fun x ↦
        match x with | none => ∅ | some v => {v}
      if #s = p then (projectionCount p H s : ℝ) else 0
    else if tupleMultiset t ∈ (H.edgeFinset.filter (fun e ↦ #e < p)).image (upliftEdge p) then
      upliftWeight p (Multiset.count (none : Option V) (tupleMultiset t))
    else 0

/-- Definitional unfolding of `Hypergraph.uphecTensor`. -/
theorem uphecTensor_def (p : ℕ) (H : Hypergraph V) :
    uphecTensor p H = fun t ↦ by
      classical
      exact if Multiset.count (none : Option V) (tupleMultiset t) = 0 then
        let s : Finset V := (Finset.univ.image t).biUnion fun x ↦
          match x with | none => ∅ | some v => {v}
        if #s = p then (projectionCount p H s : ℝ) else 0
      else if tupleMultiset t ∈ (H.edgeFinset.filter (fun e ↦ #e < p)).image (upliftEdge p) then
        upliftWeight p (Multiset.count (none : Option V) (tupleMultiset t))
      else 0 := rfl

/-- The order-`p` projected tensor `projectedTensor p H` on `V`, assigning
`(projectionCount p H s : ℝ)` to each tuple `t : Fin p → V` whose image `s = Finset.univ.image t`
has cardinality `p`, and `0` otherwise. -/
noncomputable def projectedTensor (p : ℕ) (H : Hypergraph V) : Hypermatrix p V ℝ :=
  fun t ↦ by
    classical
    let s : Finset V := Finset.univ.image t
    exact if #s = p then (projectionCount p H s : ℝ) else 0

/-- Definitional unfolding of `Hypergraph.projectedTensor`. -/
theorem projectedTensor_def (p : ℕ) (H : Hypergraph V) :
    projectedTensor p H = fun t ↦ by
      classical
      let s : Finset V := Finset.univ.image t
      exact if #s = p then (projectionCount p H s : ℝ) else 0 := rfl

/-- `uphecTensor p H` is symmetric under all index permutations. -/
theorem isSymmetric_uphecTensor (p : ℕ) (H : Hypergraph V) :
    (uphecTensor p H).IsSymmetric := by
  intro σ t
  classical
  have himg : Finset.univ.image (t ∘ σ) = Finset.univ.image t := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩
  simp only [uphecTensor_def, tupleMultiset_comp_perm, himg]

/-- `uphecTensor p H` is entrywise nonnegative. -/
theorem isNonneg_uphecTensor (p : ℕ) (H : Hypergraph V) :
    (uphecTensor p H).IsNonneg := fun t ↦ by
  classical
  dsimp only [uphecTensor_def]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl
  · exact (upliftWeight_pos _ _).le
  · exact le_rfl

/-- `projectedTensor p H` is symmetric under all index permutations. -/
theorem isSymmetric_projectedTensor (p : ℕ) (H : Hypergraph V) :
    (projectedTensor p H).IsSymmetric := by
  intro σ t
  classical
  have himg : Finset.univ.image (t ∘ σ) = Finset.univ.image t := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩
  simp only [projectedTensor_def, himg]

/-- `projectedTensor p H` is entrywise nonnegative. -/
theorem isNonneg_projectedTensor (p : ℕ) (H : Hypergraph V) :
    (projectedTensor p H).IsNonneg := fun t ↦ by
  classical
  dsimp only [projectedTensor_def]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- If `H` is strongly connected with nonempty hyperedges on a nontrivial finite vertex type `V`
(`V(H) = Set.univ`), `2 ≤ p`, and `H` has at least one hyperedge of cardinality strictly less than
`p`, then the uplifted projected hypergraph `upliftSupport p (projectedHypergraph p H)` is strongly
connected. -/
theorem isConnected_upliftSupport_projectedHypergraph [Nontrivial V] {p : ℕ} (hp : 2 ≤ p)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hConn : H.IsConnected)
    (hNE : H.HasNonemptyEdges) (hbelow : ∃ e ∈ H.edgeFinset, #e < p) :
    (upliftSupport p (projectedHypergraph p H)).IsConnected := by
  obtain ⟨e₀, he₀, hlt⟩ := hbelow
  have he₀_ne : e₀.Nonempty := Finset.coe_nonempty.mp (hNE _ (mem_edgeFinset.mp he₀))
  have he₀_proj : e₀ ∈ (projectedHypergraph p H).edgeFinset := by
    rw [mem_edgeFinset, mem_projectedHypergraph_edgeSet]
    exact Or.inl ⟨mem_edgeFinset.mp he₀, by rw [Set.ncard_coe_finset]; omega⟩
  exact isConnected_upliftSupport_of_exists_lt
    ((projectedHypergraph_vertexSet p H).trans hV)
    (isConnected_projectedHypergraph hp hV hConn)
    ⟨e₀, he₀_proj, he₀_ne, hlt⟩

/-- If `H` is strongly connected with nonempty hyperedges on a nontrivial finite vertex type `V`
(`V(H) = Set.univ`), `2 ≤ p`, and `H` has at least one hyperedge of cardinality strictly less than
`p`, then `uphecTensor p H` is weakly irreducible on `Option V`. -/
theorem isWeaklyIrreducible_uphecTensor [Nontrivial V] {p : ℕ} (hp : 2 ≤ p)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hConn : H.IsConnected)
    (hNE : H.HasNonemptyEdges) (hbelow : ∃ e ∈ H.edgeFinset, #e < p) :
    (uphecTensor p H).IsWeaklyIrreducible := by
  classical
  rw [Hypermatrix.isWeaklyIrreducible_iff_of_pos (by omega)]
  intro I ⟨u, huI⟩ hIuniv
  obtain ⟨e₀, he₀, he₀_lt⟩ := hbelow
  obtain ⟨v₀, hv₀⟩ : e₀.Nonempty := Finset.coe_nonempty.mp (hNE _ (mem_edgeFinset.mp he₀))
  have hup_e₀ : ∀ {a b : Option V}, a ∈ upliftEdge p e₀ → b ∈ upliftEdge p e₀ → a ≠ b →
      a ∈ I → b ∉ I →
      ∃ t : Fin p → Option V, 0 < uphecTensor p H t ∧ t ⟨0, by omega⟩ ∈ I ∧
        ∃ j : Fin p, t j ∉ I := by
    intro a b ha hb hab haI hbI
    obtain ⟨_, t, ht_ms, ht0, ht1⟩ :=
      exists_tuple_tupleMultiset_eq_upliftEdge he₀_lt.le ha hb hab
    have hcnt_pos : Multiset.count (none : Option V) (tupleMultiset t) ≠ 0 := by
      rw [ht_ms, count_none_upliftEdge]; omega
    have hmem_filt : tupleMultiset t ∈
        (H.edgeFinset.filter (fun e ↦ #e < p)).image (upliftEdge p) :=
      Finset.mem_image.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, he₀_lt⟩, ht_ms.symm⟩
    have hpos : 0 < uphecTensor p H t := by
      simp only [uphecTensor_def, hcnt_pos, ↓reduceIte, hmem_filt]
      exact upliftWeight_pos _ _
    exact ⟨t, hpos, ht0.symm ▸ haI, ⟨1, by omega⟩, ht1.symm ▸ hbI⟩
  have hnone_mem : (none : Option V) ∈ upliftEdge p e₀ := by
    rw [← Multiset.count_pos, count_none_upliftEdge]; omega
  have hv₀_mem : some v₀ ∈ upliftEdge p e₀ := by
    rw [← Multiset.count_pos, count_some_upliftEdge, ite_eq_left hv₀]; exact Nat.one_pos
  by_cases hcross0 : (none ∈ I ∧ some v₀ ∉ I) ∨ (some v₀ ∈ I ∧ none ∉ I)
  · rcases hcross0 with ⟨hnI, hvI⟩ | ⟨hvI, hnI⟩
    · exact hup_e₀ hnone_mem hv₀_mem (Option.some_ne_none v₀).symm hnI hvI
    · exact hup_e₀ hv₀_mem hnone_mem (Option.some_ne_none v₀) hvI hnI
  · have hsame : none ∈ I ↔ some v₀ ∈ I := by tauto
    let IV : Set V := {v : V | some v ∈ I}
    have hIV_ne : IV.Nonempty := by
      cases u with
      | none => exact ⟨v₀, hsame.mp huI⟩
      | some v => exact ⟨v, huI⟩
    have hIV_univ : IV ≠ Set.univ := fun hall ↦ hIuniv <| by
      ext w; simp only [Set.mem_univ, iff_true]
      cases w with
      | some v => exact (hall ▸ Set.mem_univ v : v ∈ IV)
      | none => exact hsame.mpr (hall ▸ Set.mem_univ v₀ : v₀ ∈ IV)
    obtain ⟨e, heE, ⟨x, hxe, hxI⟩, ⟨y, hye, hyI⟩⟩ :=
      (H.isConnected_iff_forall_cut hV).mp hConn IV hIV_ne hIV_univ
    have hxI' : some x ∈ I := hxI
    have hyI' : some y ∉ I := hyI
    set ef : Finset V := (Set.toFinite e).toFinset
    have hef : ef ∈ H.edgeFinset := by rw [mem_edgeFinset]; simpa [ef] using heE
    have hxe' : x ∈ ef := by simpa [ef] using hxe
    have hye' : y ∈ ef := by simpa [ef] using hye
    have hxy : x ≠ y := fun heq ↦ hyI (heq ▸ hxI)
    rcases lt_or_ge #ef p with hlt_ef | hge_ef
    · have hx_up : some x ∈ upliftEdge p ef := by
        rw [← Multiset.count_pos, count_some_upliftEdge, ite_eq_left hxe']; exact Nat.one_pos
      have hy_up : some y ∈ upliftEdge p ef := by
        rw [← Multiset.count_pos, count_some_upliftEdge, ite_eq_left hye']; exact Nat.one_pos
      obtain ⟨_, t, ht_ms, ht0, ht1⟩ :=
        exists_tuple_tupleMultiset_eq_upliftEdge hlt_ef.le hx_up hy_up
          (Option.some_injective V |>.ne hxy)
      have hcnt_pos : Multiset.count (none : Option V) (tupleMultiset t) ≠ 0 := by
        rw [ht_ms, count_none_upliftEdge]; omega
      have hmem_filt : tupleMultiset t ∈
          (H.edgeFinset.filter (fun e' ↦ #e' < p)).image (upliftEdge p) :=
        Finset.mem_image.mpr ⟨ef, Finset.mem_filter.mpr ⟨hef, hlt_ef⟩, ht_ms.symm⟩
      have hpos : 0 < uphecTensor p H t := by
        simp only [uphecTensor_def, hcnt_pos, ↓reduceIte, hmem_filt]
        exact upliftWeight_pos _ _
      exact ⟨t, hpos, ht0.symm ▸ hxI', ⟨1, by omega⟩, ht1.symm ▸ hyI'⟩
    · obtain ⟨s, hse, hscard, hxs, hys⟩ :=
        exists_subset_card_eq_of_pair hp hge_ef hxe' hye' hxy
      obtain ⟨t₀, ht₀_img, ht₀0, ht₀1⟩ :=
        exists_inj_tuple_of_card_eq hp hscard hxs hys hxy
      let t : Fin p → Option V := fun j ↦ some (t₀ j)
      have hcnt0 : Multiset.count (none : Option V) (tupleMultiset t) = 0 := by
        rw [count_tupleMultiset, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj
        exact Option.some_ne_none _ (Finset.mem_filter.mp hj).2
      have hs_eq : ((Finset.univ.image t).biUnion fun w ↦
          match w with | none => ∅ | some v => ({v} : Finset V)) = s := by
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, t]
        constructor
        · rintro ⟨w, ⟨j, rfl⟩, hzw⟩
          rw [← ht₀_img]
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, (Finset.mem_singleton.mp hzw).symm⟩
        · intro hzs
          rw [← ht₀_img] at hzs
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzs
          exact ⟨some (t₀ j), ⟨j, rfl⟩, Finset.mem_singleton_self _⟩
      have hpc_pos : 0 < projectionCount p H s :=
        projectionCount_pos_iff.mpr ⟨ef, hef, hge_ef, hse⟩
      have hpos : 0 < uphecTensor p H t := by
        simp only [uphecTensor_def, hcnt0, ↓reduceIte, hs_eq, hscard]
        exact Nat.cast_pos.mpr hpc_pos
      have ht0_eq : t ⟨0, by omega⟩ = some x := congrArg Option.some ht₀0
      have ht1_eq : t ⟨1, by omega⟩ = some y := congrArg Option.some ht₀1
      exact ⟨t, hpos, ht0_eq.symm ▸ hxI', ⟨1, by omega⟩, ht1_eq.symm ▸ hyI'⟩

/-- If `H` is strongly connected on a nontrivial finite vertex type `V` (`V(H) = Set.univ`),
`2 ≤ p`, and every hyperedge `e ∈ H.edgeFinset` satisfies `p ≤ #e`, then `projectedTensor p H` is
weakly irreducible on `V`. -/
theorem isWeaklyIrreducible_projectedTensor [Nontrivial V] {p : ℕ} (hp : 2 ≤ p)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hConn : H.IsConnected)
    (hge : ∀ e ∈ H.edgeFinset, p ≤ #e) :
    (projectedTensor p H).IsWeaklyIrreducible := by
  classical
  rw [Hypermatrix.isWeaklyIrreducible_iff_of_pos (by omega)]
  intro I hIne hIuniv
  obtain ⟨e, heE, ⟨x, hxe, hxI⟩, ⟨y, hye, hyI⟩⟩ :=
    (H.isConnected_iff_forall_cut hV).mp hConn I hIne hIuniv
  set ef : Finset V := (Set.toFinite e).toFinset
  have hef : ef ∈ H.edgeFinset := by rw [mem_edgeFinset]; simpa [ef] using heE
  have hxe' : x ∈ ef := by simpa [ef] using hxe
  have hye' : y ∈ ef := by simpa [ef] using hye
  have hxy : x ≠ y := fun heq ↦ hyI (heq ▸ hxI)
  obtain ⟨s, hse, hscard, hxs, hys⟩ :=
    exists_subset_card_eq_of_pair hp (hge ef hef) hxe' hye' hxy
  obtain ⟨t, ht_img, ht0, ht1⟩ := exists_inj_tuple_of_card_eq hp hscard hxs hys hxy
  have hpc_pos : 0 < projectionCount p H s :=
    projectionCount_pos_iff.mpr ⟨ef, hef, hge ef hef, hse⟩
  have hpos : 0 < projectedTensor p H t := by
    simp only [projectedTensor_def, ht_img, hscard, ↓reduceIte]
    exact Nat.cast_pos.mpr hpc_pos
  exact ⟨t, hpos, ht0.symm ▸ hxI, ⟨1, by omega⟩, ht1.symm ▸ hyI⟩

/-- Unnormalized positive order-`p` uplifted-projected $\mathcal{H}$-eigenvector centrality
predicate on `V`:
* when `H` contains a hyperedge of cardinality strictly less than `p`, `c` is the `V`-restriction
  `fun v ↦ cTil (some v)` of a strictly positive $\mathcal{H}$-eigenvector `cTil : Option V → ℝ`
  of `uphecTensor p H`;
* when every hyperedge has cardinality at least `p`, `c` is a strictly positive
  $\mathcal{H}$-eigenvector of `projectedTensor p H`. -/
def IsUPHECVec (p : ℕ) (H : Hypergraph V) (c : V → ℝ) : Prop :=
  ((∃ e ∈ H.edgeFinset, #e < p) ∧
    ∃ (lam : ℝ) (cTil : Option V → ℝ),
      cTil ∈ Hypermatrix.posOrthant (Option V) ∧
      (uphecTensor p H).IsEigenvector lam cTil ∧
      c = fun v ↦ cTil (some v)) ∨
  (¬ (∃ e ∈ H.edgeFinset, #e < p) ∧
    c ∈ Hypermatrix.posOrthant V ∧
    ∃ lam : ℝ, (projectedTensor p H).IsEigenvector lam c)

/-- Definitional unfolding of `Hypergraph.IsUPHECVec`. -/
theorem isUPHECVec_def (p : ℕ) (H : Hypergraph V) (c : V → ℝ) :
    IsUPHECVec p H c =
      (((∃ e ∈ H.edgeFinset, #e < p) ∧
        ∃ (lam : ℝ) (cTil : Option V → ℝ),
          cTil ∈ Hypermatrix.posOrthant (Option V) ∧
          (uphecTensor p H).IsEigenvector lam cTil ∧
          c = fun v ↦ cTil (some v)) ∨
      (¬ (∃ e ∈ H.edgeFinset, #e < p) ∧
        c ∈ Hypermatrix.posOrthant V ∧
        ∃ lam : ℝ, (projectedTensor p H).IsEigenvector lam c)) := rfl

/-- Every vector satisfying `IsUPHECVec p H c` has strictly positive entries. -/
theorem IsUPHECVec.mem_posOrthant {p : ℕ} {H : Hypergraph V} {c : V → ℝ}
    (hc : IsUPHECVec p H c) : c ∈ Hypermatrix.posOrthant V := by
  rcases hc with ⟨_, _, cTil, hpos, _, rfl⟩ | ⟨_, hpos, _⟩
  · exact fun v ↦ hpos (some v)
  · exact hpos

/-- For `1 ≤ p`, positive scalar multiples preserve `IsUPHECVec p H`. -/
theorem IsUPHECVec.smul {p : ℕ} (hp : 1 ≤ p) {H : Hypergraph V} {c : V → ℝ}
    (hc : IsUPHECVec p H c) {α : ℝ} (hα : 0 < α) : IsUPHECVec p H (α • c) := by
  rcases hc with ⟨hb, lam, cTil, hpos, heig, rfl⟩ | ⟨hnb, hpos, lam, heig⟩
  · exact Or.inl ⟨hb, lam, α • cTil, fun x ↦ mul_pos hα (hpos x), heig.smul hp hα.ne', rfl⟩
  · exact Or.inr ⟨hnb, fun v ↦ mul_pos hα (hpos v), lam, heig.smul hp hα.ne'⟩

/-- **Existence and uniqueness up to positive scaling of the order-`p` uplifted-projected
$\mathcal{H}$-eigenvector centrality**: for any strongly connected hypergraph `H` with nonempty
hyperedges on a nontrivial finite vertex type `V` (`V(H) = Set.univ`) and any order `2 ≤ p`, a
vector satisfying `IsUPHECVec p H` exists and any two such vectors are positive scalar multiples of
one another. -/
theorem exists_pos_smul_of_isUPHECVec [Nontrivial V] {p : ℕ} (hp : 2 ≤ p)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hConn : H.IsConnected)
    (hNE : H.HasNonemptyEdges) :
    (∃ c : V → ℝ, IsUPHECVec p H c) ∧
      ∀ c₁ c₂ : V → ℝ, IsUPHECVec p H c₁ → IsUPHECVec p H c₂ →
        ∃ α : ℝ, 0 < α ∧ c₁ = α • c₂ := by
  by_cases hbelow : ∃ e ∈ H.edgeFinset, #e < p
  · have hSym := isSymmetric_uphecTensor p H
    have hNonneg := isNonneg_uphecTensor p H
    have hIrr := isWeaklyIrreducible_uphecTensor hp hV hConn hNE hbelow
    set u := Hypermatrix.principalEigenvector hp (uphecTensor p H)
    have hu_pos := Hypermatrix.principalEigenvector_mem_posOrthant hp hNonneg hIrr
    have hu_eig := Hypermatrix.isEigenvector_principalEigenvector hp hSym hNonneg
    refine ⟨⟨fun v ↦ u (some v), Or.inl ⟨hbelow, _, u, hu_pos, hu_eig, rfl⟩⟩, ?_⟩
    intro c₁ c₂ hc₁ hc₂
    rcases hc₁ with ⟨_, lam₁, u₁, hu₁_pos, hu₁_eig, rfl⟩ | ⟨hnb, _⟩
    · rcases hc₂ with ⟨_, lam₂, u₂, hu₂_pos, hu₂_eig, rfl⟩ | ⟨hnb, _⟩
      · obtain ⟨α, hα, hu_eq⟩ :=
          Hypermatrix.exists_pos_smul_eq_of_isEigenvector_of_mem_posOrthant hp hNonneg hIrr
            hu₁_pos hu₂_pos hu₁_eig hu₂_eig
        exact ⟨α, hα, funext fun v ↦ congrFun hu_eq (some v)⟩
      · exact absurd hbelow hnb
    · exact absurd hbelow hnb
  · have hge : ∀ e ∈ H.edgeFinset, p ≤ #e := fun e he ↦
      not_lt.mp fun hlt ↦ hbelow ⟨e, he, hlt⟩
    have hSym := isSymmetric_projectedTensor p H
    have hNonneg := isNonneg_projectedTensor p H
    have hIrr := isWeaklyIrreducible_projectedTensor hp hV hConn hge
    set u := Hypermatrix.principalEigenvector hp (projectedTensor p H)
    have hu_pos := Hypermatrix.principalEigenvector_mem_posOrthant hp hNonneg hIrr
    have hu_eig := Hypermatrix.isEigenvector_principalEigenvector hp hSym hNonneg
    refine ⟨⟨u, Or.inr ⟨hbelow, hu_pos, _, hu_eig⟩⟩, ?_⟩
    intro c₁ c₂ hc₁ hc₂
    rcases hc₁ with ⟨hb, _⟩ | ⟨_, hc₁_pos, lam₁, hc₁_eig⟩
    · exact absurd hb hbelow
    · rcases hc₂ with ⟨hb, _⟩ | ⟨_, hc₂_pos, lam₂, hc₂_eig⟩
      · exact absurd hb hbelow
      · exact Hypermatrix.exists_pos_smul_eq_of_isEigenvector_of_mem_posOrthant hp hNonneg hIrr
          hc₁_pos hc₂_pos hc₁_eig hc₂_eig

/-- **Existence and uniqueness of the `ℓ₁`-normalized order-`p` uplifted-projected
$\mathcal{H}$-eigenvector centrality**: for any strongly connected hypergraph `H` with nonempty
hyperedges on a nontrivial finite vertex type `V` (`V(H) = Set.univ`) and any order `2 ≤ p`, there
exists a unique vector `c : V → ℝ` satisfying `IsUPHECVec p H c` and `∑ v, c v = 1`. -/
theorem existsUnique_uphecVec_l1 [Nontrivial V] {p : ℕ} (hp : 2 ≤ p)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hConn : H.IsConnected)
    (hNE : H.HasNonemptyEdges) :
    ∃! c : V → ℝ, IsUPHECVec p H c ∧ ∑ v : V, c v = 1 := by
  obtain ⟨⟨c₀, hc₀⟩, huniq⟩ := exists_pos_smul_of_isUPHECVec hp hV hConn hNE
  have hc₀_pos := hc₀.mem_posOrthant
  have hS_pos : 0 < ∑ v : V, c₀ v := Finset.sum_pos (fun v _ ↦ hc₀_pos v) Finset.univ_nonempty
  set c₁ : V → ℝ := (∑ v : V, c₀ v)⁻¹ • c₀
  refine ⟨c₁, ⟨hc₀.smul (by omega) (inv_pos.mpr hS_pos), ?_⟩, ?_⟩
  · simp only [c₁, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hS_pos.ne']
  · rintro c ⟨hc, hc_sum⟩
    obtain ⟨α, _, rfl⟩ := huniq c c₁ hc (hc₀.smul (by omega) (inv_pos.mpr hS_pos))
    have h1 : ∑ v : V, c₁ v = 1 := by
      simp only [c₁, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hS_pos.ne']
    have hα1 : α = 1 := by
      simpa [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h1] using hc_sum
    rw [hα1, one_smul]

/-- The canonical `ℓ₁`-normalized order-`p` uplifted-projected $\mathcal{H}$-eigenvector centrality
vector of `H` (`0` when no `ℓ₁`-normalized vector satisfying `IsUPHECVec p H` exists). -/
noncomputable def uphecVec (p : ℕ) (H : Hypergraph V) : V → ℝ :=
  @dite _ (∃ c : V → ℝ, IsUPHECVec p H c ∧ ∑ v : V, c v = 1) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `Hypergraph.uphecVec`. -/
theorem uphecVec_def (p : ℕ) (H : Hypergraph V) :
    uphecVec p H =
      @dite _ (∃ c : V → ℝ, IsUPHECVec p H c ∧ ∑ v : V, c v = 1) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- For a strongly connected hypergraph `H` with nonempty hyperedges on a nontrivial finite vertex
type `V` (`V(H) = Set.univ`) and `2 ≤ p`, `uphecVec p H` satisfies `IsUPHECVec p H` and sums to
`1`. -/
theorem uphecVec_spec [Nontrivial V] {p : ℕ} (hp : 2 ≤ p) {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hConn : H.IsConnected) (hNE : H.HasNonemptyEdges) :
    IsUPHECVec p H (uphecVec p H) ∧ ∑ v : V, uphecVec p H v = 1 := by
  obtain ⟨c, hc, _⟩ := existsUnique_uphecVec_l1 hp hV hConn hNE
  have hex : ∃ c : V → ℝ, IsUPHECVec p H c ∧ ∑ v : V, c v = 1 := ⟨c, hc⟩
  rw [uphecVec_def, dite_eq_left hex]
  exact hex.choose_spec

private lemma permute_uphecTensor_of_perm {p : ℕ} {H : Hypergraph V} {σ : Equiv.Perm V}
    (hmem_edge : ∀ e : Finset V, e.map σ.toEmbedding ∈ H.edgeFinset ↔ e ∈ H.edgeFinset)
    (hpc : ∀ s : Finset V, projectionCount p H (s.map σ.toEmbedding) = projectionCount p H s) :
    Hypermatrix.permute (Equiv.optionCongr σ) (uphecTensor p H) = uphecTensor p H := by
  classical
  let σOpt : Equiv.Perm (Option V) := Equiv.optionCongr σ
  funext t
  have hms_map : tupleMultiset (σOpt ∘ t) = (tupleMultiset t).map σOpt := by
    rw [tupleMultiset_def, tupleMultiset_def, Multiset.map_map]
  have hcnt_none :
      Multiset.count (none : Option V) (tupleMultiset (σOpt ∘ t)) =
        Multiset.count (none : Option V) (tupleMultiset t) := by
    rw [count_tupleMultiset, count_tupleMultiset]
    congr 1; ext j; cases t j <;> simp [σOpt]
  let sOf (q : Fin p → Option V) : Finset V :=
    (Finset.univ.image q).biUnion fun x ↦ match x with | none => ∅ | some v => {v}
  have hs_map : sOf (σOpt ∘ t) = (sOf t).map σ.toEmbedding := by
    ext w
    simp only [sOf, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply, Finset.mem_map, Equiv.toEmbedding_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨j, hx⟩, hw⟩
      cases htj : t j with
      | none => rw [htj] at hx; subst hx; simp [σOpt] at hw
      | some v =>
        rw [htj] at hx; subst hx
        exact ⟨v, ⟨some v, ⟨j, htj⟩, Finset.mem_singleton_self _⟩,
          (Finset.mem_singleton.mp hw).symm⟩
    · rintro ⟨v, ⟨_, ⟨j, hx⟩, hv⟩, rfl⟩
      cases htj : t j with
      | none => rw [htj] at hx; subst hx; simp at hv
      | some v' =>
        rw [htj] at hx; subst hx; simp only [Finset.mem_singleton] at hv; subst hv
        exact ⟨some (σ v), ⟨j, by simp [htj, σOpt]⟩, Finset.mem_singleton_self _⟩
  have huplift_map (e : Finset V) :
      (upliftEdge p e).map σOpt = upliftEdge p (e.map σ.toEmbedding) := by
    ext x; cases x with
    | none =>
      have hnone_eq : σOpt none = none := rfl
      conv_lhs => rw [← hnone_eq]
      rw [Multiset.count_map_eq_count' _ _ σOpt.injective,
        count_none_upliftEdge, count_none_upliftEdge, Finset.card_map]
    | some w =>
      have hsw : some w = σOpt (some (σ.symm w)) := by simp [σOpt]
      conv_lhs => rw [hsw]
      rw [Multiset.count_map_eq_count' _ _ σOpt.injective,
        count_some_upliftEdge, count_some_upliftEdge]
      by_cases hw : σ.symm w ∈ e
      · rw [ite_eq_left hw, ite_eq_left (Finset.mem_map.mpr ⟨σ.symm w, hw, by simp⟩)]
      · have hw' : w ∉ e.map σ.toEmbedding := fun h ↦ by
          rcases Finset.mem_map.mp h with ⟨u, hu, rfl⟩; exact hw (by simpa using hu)
        rw [ite_eq_right hw, ite_eq_right hw']
  have hup_mem :
      (tupleMultiset (σOpt ∘ t) ∈
        (H.edgeFinset.filter (fun e ↦ #e < p)).image (upliftEdge p)) ↔
        (tupleMultiset t ∈ (H.edgeFinset.filter (fun e ↦ #e < p)).image (upliftEdge p)) := by
    simp only [Finset.mem_image, Finset.mem_filter]
    refine ⟨?_, fun ⟨e, ⟨heE, hlt⟩, heq⟩ ↦ ⟨e.map σ.toEmbedding,
      ⟨(hmem_edge e).mpr heE, by simpa using hlt⟩, by rw [hms_map, ← heq, huplift_map]⟩⟩
    rintro ⟨e, ⟨heE, hlt⟩, heq⟩
    refine ⟨e.map σ.symm.toEmbedding, ⟨?_, by simpa using hlt⟩, ?_⟩
    · apply (hmem_edge (e.map σ.symm.toEmbedding)).mp
      have hmap : (e.map σ.symm.toEmbedding).map σ.toEmbedding = e := by ext z; simp
      rwa [hmap]
    · apply Multiset.map_injective σOpt.injective
      rw [← hms_map, ← heq, huplift_map]; congr 1; ext z; simp
  change uphecTensor p H (σOpt ∘ t) = uphecTensor p H t
  simp only [uphecTensor_def, hcnt_none]
  by_cases hc0 : Multiset.count (none : Option V) (tupleMultiset t) = 0
  · simp only [hc0, ↓reduceIte]
    change (if #(sOf (σOpt ∘ t)) = p then (projectionCount p H (sOf (σOpt ∘ t)) : ℝ) else 0) =
      (if #(sOf t) = p then (projectionCount p H (sOf t) : ℝ) else 0)
    rw [hs_map, Finset.card_map, hpc]
  · simp only [hc0, ↓reduceIte, hup_mem]

/-- Automorphism invariance of `Hypergraph.uphecVec`: for a strongly connected hypergraph `H` with
nonempty hyperedges on a nontrivial finite vertex type `V` (`V(H) = Set.univ`) and `2 ≤ p`, if a
vertex permutation `σ : Equiv.Perm V` preserves `E(H)` (`∀ s, σ '' s ∈ E(H) ↔ s ∈ E(H)`), then
`uphecVec p H ∘ σ = uphecVec p H`. -/
theorem uphecVec_comp_of_perm [Nontrivial V] {p : ℕ} (hp : 2 ≤ p) {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hConn : H.IsConnected) (hNE : H.HasNonemptyEdges)
    {σ : Equiv.Perm V} (hσ : ∀ s : Set V, σ '' s ∈ E(H) ↔ s ∈ E(H)) :
    uphecVec p H ∘ σ = uphecVec p H := by
  classical
  obtain ⟨hc, hsum⟩ := uphecVec_spec hp hV hConn hNE
  obtain ⟨u, _, huniq⟩ := existsUnique_uphecVec_l1 hp hV hConn hNE
  have heq_u : uphecVec p H = u := huniq _ ⟨hc, hsum⟩
  refine (huniq (uphecVec p H ∘ σ) ⟨?_, ?_⟩).trans heq_u.symm
  · have hmem_edge (e : Finset V) :
        e.map σ.toEmbedding ∈ H.edgeFinset ↔ e ∈ H.edgeFinset := by
      rw [mem_edgeFinset, mem_edgeFinset, Finset.coe_map, Equiv.coe_toEmbedding, hσ]
    have hpc (s : Finset V) :
        projectionCount p H (s.map σ.toEmbedding) = projectionCount p H s := by
      rw [projectionCount_def, projectionCount_def]
      refine Finset.card_bij (fun e _ ↦ e.map σ.symm.toEmbedding)
        (fun e he ↦ by
          rcases Finset.mem_filter.mp he with ⟨heE, hpe, hse⟩
          refine Finset.mem_filter.mpr ⟨?_, by simpa using hpe, fun z hz ↦ ?_⟩
          · apply (hmem_edge (e.map σ.symm.toEmbedding)).mp
            have hmap : (e.map σ.symm.toEmbedding).map σ.toEmbedding = e := by ext w; simp
            rwa [hmap]
          · exact Finset.mem_map.mpr ⟨σ z, hse (Finset.mem_map.mpr ⟨z, hz, rfl⟩), by simp⟩)
        (fun e₁ _ e₂ _ h ↦ by ext w; simpa using Finset.ext_iff.mp h (σ.symm w))
        (fun e he ↦ by
          rcases Finset.mem_filter.mp he with ⟨heE, hpe, hse⟩
          refine ⟨e.map σ.toEmbedding, Finset.mem_filter.mpr
            ⟨(hmem_edge e).mpr heE, by simpa using hpe, fun w hw ↦ ?_⟩, by ext w; simp⟩
          rcases Finset.mem_map.mp hw with ⟨z, hz, rfl⟩
          exact Finset.mem_map.mpr ⟨z, hse hz, rfl⟩)
    rcases hc with ⟨hbelow, lam, cTil, hpos, heig, hceq⟩ | ⟨hnb, hpos, lam, heig⟩
    · let σOpt : Equiv.Perm (Option V) := Equiv.optionCongr σ
      have hperm_up := permute_uphecTensor_of_perm (p := p) hmem_edge hpc
      refine Or.inl ⟨hbelow, lam, cTil ∘ σOpt, fun x ↦ hpos (σOpt x), ?_,
        by funext v; simp [hceq, σOpt]⟩
      refine ⟨fun h0 ↦ heig.1 (funext fun x ↦ by simpa using congrFun h0 (σOpt.symm x)), ?_⟩
      calc Hypermatrix.contract (uphecTensor p H) (cTil ∘ σOpt)
          = Hypermatrix.contract (Hypermatrix.permute σOpt (uphecTensor p H)) (cTil ∘ σOpt) := by
              rw [hperm_up]
        _ = (Hypermatrix.contract (uphecTensor p H) cTil) ∘ σOpt :=
              Hypermatrix.contract_permute σOpt _ _
        _ = lam • Hypermatrix.powVec (p - 1) (cTil ∘ σOpt) := by
              funext x
              simpa [Function.comp_apply, Pi.smul_apply, smul_eq_mul,
                Hypermatrix.powVec_apply] using congrFun heig.2 (σOpt x)
    · have hperm_proj : Hypermatrix.permute σ (projectedTensor p H) = projectedTensor p H := by
        funext t
        have himg : Finset.univ.image (σ ∘ t) = (Finset.univ.image t).map σ.toEmbedding := by
          ext z
          simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and,
            Finset.mem_map, Equiv.toEmbedding_apply]
          exact ⟨fun ⟨a, ha⟩ ↦ ⟨t a, ⟨a, rfl⟩, ha⟩, fun ⟨w, ⟨a, haw⟩, hw⟩ ↦ ⟨a, haw ▸ hw⟩⟩
        change projectedTensor p H (σ ∘ t) = projectedTensor p H t
        simp only [projectedTensor_def, himg, Finset.card_map, hpc]
      refine Or.inr ⟨hnb, fun v ↦ hpos (σ v), lam,
        ⟨fun h0 ↦ heig.1 (funext fun v ↦ by simpa using congrFun h0 (σ.symm v)), ?_⟩⟩
      calc Hypermatrix.contract (projectedTensor p H) (uphecVec p H ∘ σ)
          = Hypermatrix.contract (Hypermatrix.permute σ (projectedTensor p H))
              (uphecVec p H ∘ σ) := by rw [hperm_proj]
        _ = (Hypermatrix.contract (projectedTensor p H) (uphecVec p H)) ∘ σ :=
              Hypermatrix.contract_permute σ _ _
        _ = lam • Hypermatrix.powVec (p - 1) (uphecVec p H ∘ σ) := by
              funext v
              simpa [Function.comp_apply, Pi.smul_apply, smul_eq_mul,
                Hypermatrix.powVec_apply] using congrFun heig.2 (σ v)
  · simpa [Function.comp_apply] using (Equiv.sum_comp σ (uphecVec p H)).trans hsum

end ProjectionAndUPHEC

/-! ### Section 2: Six-Vertex Non-Uniform Example and Tensor-Construction Complexity -/

section ExampleAndComplexity

/-- The six-vertex non-uniform hypergraph on `Fin 6` with vertex set `Set.univ` and hyperedges
`{0, 1}`, `{1, 2, 3, 4}`, and `{3, 4, 5}`. -/
def exampleUPHECHypergraph : Hypergraph (Fin 6) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {1, 2, 3, 4}, {3, 4, 5}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- `exampleUPHECHypergraph` has nonempty hyperedges. -/
theorem hasNonemptyEdges_exampleUPHECHypergraph :
    exampleUPHECHypergraph.HasNonemptyEdges := by
  rw [hasNonemptyEdges_def]
  rintro e (rfl | rfl | rfl)
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨3, by simp⟩

/-- `exampleUPHECHypergraph` is strongly connected. -/
theorem isConnected_exampleUPHECHypergraph :
    exampleUPHECHypergraph.IsConnected := by
  rw [exampleUPHECHypergraph.isConnected_iff_forall_cut rfl]
  intro I ⟨u, huI⟩ hIuniv
  obtain ⟨v, hvI⟩ : ∃ v : Fin 6, v ∉ I := by
    by_contra hall; push Not at hall; exact hIuniv (Set.eq_univ_iff_forall.mpr hall)
  have hmem01 : ({0, 1} : Set (Fin 6)) ∈ E(exampleUPHECHypergraph) := Or.inl rfl
  have hmem1234 : ({1, 2, 3, 4} : Set (Fin 6)) ∈ E(exampleUPHECHypergraph) := Or.inr (Or.inl rfl)
  have hmem345 : ({3, 4, 5} : Set (Fin 6)) ∈ E(exampleUPHECHypergraph) := Or.inr (Or.inr rfl)
  by_cases h1 : (1 : Fin 6) ∈ I
  · fin_cases v
    · exact ⟨{0, 1}, hmem01, ⟨1, by simp, h1⟩, ⟨0, by simp, hvI⟩⟩
    · exact absurd h1 hvI
    · exact ⟨{1, 2, 3, 4}, hmem1234, ⟨1, by simp, h1⟩, ⟨2, by simp, hvI⟩⟩
    · exact ⟨{1, 2, 3, 4}, hmem1234, ⟨1, by simp, h1⟩, ⟨3, by simp, hvI⟩⟩
    · exact ⟨{1, 2, 3, 4}, hmem1234, ⟨1, by simp, h1⟩, ⟨4, by simp, hvI⟩⟩
    · by_cases h3 : (3 : Fin 6) ∈ I
      · exact ⟨{3, 4, 5}, hmem345, ⟨3, by simp, h3⟩, ⟨5, by simp, hvI⟩⟩
      · exact ⟨{1, 2, 3, 4}, hmem1234, ⟨1, by simp, h1⟩, ⟨3, by simp, h3⟩⟩
  · fin_cases u
    · exact ⟨{0, 1}, hmem01, ⟨0, by simp, huI⟩, ⟨1, by simp, h1⟩⟩
    · exact absurd huI h1
    · exact ⟨{1, 2, 3, 4}, hmem1234, ⟨2, by simp, huI⟩, ⟨1, by simp, h1⟩⟩
    · exact ⟨{1, 2, 3, 4}, hmem1234, ⟨3, by simp, huI⟩, ⟨1, by simp, h1⟩⟩
    · exact ⟨{1, 2, 3, 4}, hmem1234, ⟨4, by simp, huI⟩, ⟨1, by simp, h1⟩⟩
    · by_cases h3 : (3 : Fin 6) ∈ I
      · exact ⟨{1, 2, 3, 4}, hmem1234, ⟨3, by simp, h3⟩, ⟨1, by simp, h1⟩⟩
      · exact ⟨{3, 4, 5}, hmem345, ⟨5, by simp, huI⟩, ⟨3, by simp, h3⟩⟩

/-- For every target order `2 ≤ p`, vertices `3` and `4` of `exampleUPHECHypergraph` have identical
`ℓ₁`-normalized order-`p` uplifted-projected $\mathcal{H}$-eigenvector centrality scores. -/
theorem exampleUPHEC_c3_eq_c4 {p : ℕ} (hp : 2 ≤ p) :
    uphecVec p exampleUPHECHypergraph 3 = uphecVec p exampleUPHECHypergraph 4 := by
  let σ : Equiv.Perm (Fin 6) := Equiv.swap 3 4
  have hσ : ∀ s : Set (Fin 6), σ '' s ∈ E(exampleUPHECHypergraph) ↔
      s ∈ E(exampleUPHECHypergraph) := by
    have himg (a : Finset (Fin 6)) (ha : a.image σ = a) :
        σ '' (a : Set (Fin 6)) = (a : Set (Fin 6)) := by
      rw [← Finset.coe_image, ha]
    have himg01 : σ '' ({0, 1} : Set (Fin 6)) = {0, 1} := by
      simpa using himg {0, 1} (by decide)
    have himg1234 : σ '' ({1, 2, 3, 4} : Set (Fin 6)) = {1, 2, 3, 4} := by
      simpa using himg {1, 2, 3, 4} (by decide)
    have himg345 : σ '' ({3, 4, 5} : Set (Fin 6)) = {3, 4, 5} := by
      simpa using himg {3, 4, 5} (by decide)
    have hfwd : ∀ t : Set (Fin 6), t ∈ E(exampleUPHECHypergraph) →
        σ '' t ∈ E(exampleUPHECHypergraph) := by
      rintro t (rfl | rfl | rfl)
      · rw [himg01]; exact Or.inl rfl
      · rw [himg1234]; exact Or.inr (Or.inl rfl)
      · rw [himg345]; exact Or.inr (Or.inr rfl)
    intro s
    refine ⟨fun hs ↦ ?_, hfwd s⟩
    have hss : σ '' (σ '' s) = s := by ext x; simp [σ, Equiv.swap_apply_self]
    exact hss ▸ hfwd (σ '' s) hs
  have hcomp := uphecVec_comp_of_perm hp rfl
    isConnected_exampleUPHECHypergraph hasNonemptyEdges_exampleUPHECHypergraph hσ
  have h3 := congrFun hcomp 3
  simpa [Function.comp_apply, σ] using h3.symm

/-- For any target order `m` and finite hyperedge families `E_u` (nonempty, with average hyperedge
cardinality `avgSize = (∑ e ∈ E_u, #e) / #E_u`) and `E_p`,
`(∑ e ∈ E_u, (m - #e)) + ∑ e ∈ E_p, m * (#e).choose m` equals
`#E_u * (m - avgSize) + ∑ e ∈ E_p, m * (#e).choose m` over `ℝ`. -/
theorem tensorCreationOps_eq {V : Type*} (m : ℕ) (E_u E_p : Finset (Finset V))
    (hEu : E_u.Nonempty) :
    let avgSize : ℝ := (∑ e ∈ E_u, (#e : ℝ)) / (#E_u : ℝ)
    (∑ e ∈ E_u, ((m : ℝ) - (#e : ℝ))) + ∑ e ∈ E_p, (m : ℝ) * ((#e).choose m : ℝ) =
      (#E_u : ℝ) * ((m : ℝ) - avgSize) + ∑ e ∈ E_p, (m : ℝ) * ((#e).choose m : ℝ) := by
  dsimp only
  congr 1
  have hne : (#E_u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hEu.card_pos.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
    mul_div_cancel₀ _ hne]

end ExampleAndComplexity

end Hypergraph

end Papers.arxiv_2310_20335
