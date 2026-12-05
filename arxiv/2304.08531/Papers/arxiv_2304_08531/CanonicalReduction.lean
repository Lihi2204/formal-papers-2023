module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Trevyn Larson, Sarah Jones,
   Ray W. Simmonds, András Gyenis, Andrew Lucas, "Symplectic geometry and circuit quantization",
   arXiv:2304.08531 (v1), https://arxiv.org/abs/2304.08531, DOI:
   https://doi.org/10.1103/PRXQuantum.5.020309. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08531.CircuitGraph
public import Papers.arxiv_2304_08531.SymplecticMechanics

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Spanning-Forest Fundamental Path Matrices and Canonical Coordinates

This module formalizes Section 2.5 (`\label{sec:tree}`) and the first half of Appendix A.2,
Theorem 10 (`\label{thm330}`, Eqs. (A15)–(A20)) of Andrew Osborne, Trevyn Larson, Sarah Jones,
Ray W. Simmonds, András Gyenis, and Andrew Lucas, *"Symplectic geometry and circuit quantization"*
(`arXiv:2304.08531v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2304.08531».forestVertexEquiv`,
  `Papers.«arxiv-2304.08531».fundPath`,
  `Papers.«arxiv-2304.08531».fundPath_eq_of_isPath`: vertex equivalences and unique spanning-forest
  paths for capacitive branches.
* `Papers.«arxiv-2304.08531».fundPathMatrix`,
  `Papers.«arxiv-2304.08531».fundPathMatrix_mem_neg_one_zero_one`,
  `Papers.«arxiv-2304.08531».fundPathMatrix_of_mem_forest`,
  `Papers.«arxiv-2304.08531».capIncidenceMatrix_eq_fundPathMatrix_mul`,
  `Papers.«arxiv-2304.08531».capIncidenceMatrix_real_eq_fundPathMatrix_mul`: fundamental path
  matrix $K_{ef}(F) \in \{-1, 0, 1\}$ and incidence factorization $\Omega = K(F)\,\Omega_F$.
* `Papers.«arxiv-2304.08531».forestCharges`,
  `Papers.«arxiv-2304.08531».forestFluxes`,
  `Papers.«arxiv-2304.08531».dotProduct_capIncidenceMatrix_mulVec_eq_forest`,
  `Papers.«arxiv-2304.08531».kineticPairing_eq_forest_pairing`: canonical spanning-forest
  charges $Q_f$ and fluxes $\Phi_f$, and kinetic-pairing invariance
  $\sum_{e,v} q_e \Omega_{ev} \dot{\phi}_v = \sum_{f \in \mathcal{T}} Q_f \dot{\Phi}_f$.
* `Papers.«arxiv-2304.08531».extendForestCharge`,
  `Papers.«arxiv-2304.08531».forestCharges_surjective`,
  `Papers.«arxiv-2304.08531».liftForestFlux`,
  `Papers.«arxiv-2304.08531».forestFluxes_surjective`,
  `Papers.«arxiv-2304.08531».forestCharges_eq_zero_iff`,
  `Papers.«arxiv-2304.08531».forestFluxes_eq_zero_iff`: independence, surjectivity, and kernel
  identifications with $\ker(\Omega^{\mathrm{T}})$ and $\ker(\Omega)$.
* `Papers.«arxiv-2304.08531».card_edgeSet_spanningForest_capSubgraph`,
  `Papers.«arxiv-2304.08531».card_edgeSet_spanningForest_eq_sub_capCycleRank`,
  `Papers.«arxiv-2304.08531».exists_forestCoordinates`: branch-count identity
  $|\mathcal{T}| = |\mathcal{V}| - |\Gamma_I| = |\mathcal{C}| - b_1(C)$ and existence of canonical
  spanning-forest coordinates on any finite circuit.

## Source correspondence

* Section 2.5 (`\label{sec:tree}`) and Appendix A.2, Theorem 10 (`\label{thm330}`),
  Eqs. (A15)–(A20): `fundPath`, `fundPathMatrix`, `capIncidenceMatrix_eq_fundPathMatrix_mul`,
  `forestCharges`, `forestFluxes`, `kineticPairing_eq_forest_pairing`,
  `forestCharges_surjective`, `forestFluxes_surjective`, `forestCharges_eq_zero_iff`,
  `forestFluxes_eq_zero_iff`, `card_edgeSet_spanningForest_capSubgraph`,
  `card_edgeSet_spanningForest_eq_sub_capCycleRank`, `exists_forestCoordinates`.
* Spanning-forest transitions and exchange connectivity (Eqs. (A21)–(A30)) are formalized in
  `Papers.«arxiv-2304.08531».ForestTransition`; presymplectic reduction, periodic flux quotients,
  and Noether charges (Section 3, Observations 11–12, Theorem 13) in
  `Papers.«arxiv-2304.08531».SymplecticReduction`.
-/

@[expose] public section

open Set Function Matrix
open scoped Graph

namespace Papers.arxiv_2304_08531

/-! ### Scoped `Fintype` Instances for Restricted Subgraphs -/

section SubgraphInstances

variable {α β : Type*}

/-- Scoped `Fintype` instance on vertices of a restricted multigraph (`scoped` to
`Papers.«arxiv-2304.08531»` so no global instance is registered on `Graph.restrict`). -/
scoped instance instFintypeVertexSetRestrict (G : Graph α β) [Fintype V(G)] (S : Set β) :
    Fintype V(G.restrict S) := by
  rw [G.vertexSet_restrict S]; infer_instance

/-- Scoped `Fintype` instance on edges of a restricted multigraph (`scoped` to
`Papers.«arxiv-2304.08531»` so no global instance is registered on `Graph.restrict`). -/
noncomputable scoped instance instFintypeEdgeSetRestrict (G : Graph α β) [Fintype E(G)]
    (S : Set β) : Fintype E(G.restrict S) := by
  classical
  exact ((Set.toFinite E(G)).subset (by rw [G.edgeSet_restrict]; exact inter_subset_left)).fintype

end SubgraphInstances

/-! ### 1. Capacitive Spanning Forests and Fundamental Path Matrix K(T) -/

section SpanningForestCoordinates

variable {α β : Type*}

private theorem walkChain_mem_neg_one_zero_one {G : Graph α β} [DecidableEq β]
    (o : G.Orientation) {u w : α} {p : G.Walk u w} (hp : p.IsPath) (f : E(G)) :
    walkChain o p f = 1 ∨ walkChain o p f = 0 ∨ walkChain o p f = -1 := by
  classical
  induction p with
  | nil => exact Or.inr (Or.inl rfl)
  | @cons x y z e h q ih =>
    have hq := (Graph.Walk.isPath_cons e h q).mp hp
    have he_not : e ∉ q.edges := by
      have hnd := (Graph.Walk.isTrail_def (Graph.Walk.cons e h q)).mp hp.isTrail
      rw [Graph.Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1
    rw [walkChain_cons, Pi.add_apply]
    by_cases hfe : f.1 = e
    · have hf_eq : f = ⟨e, h.edge_mem⟩ := Subtype.ext hfe
      have hq0 : walkChain o q f = 0 :=
        walkChain_apply_eq_zero_of_notMem_edges o q (hfe ▸ he_not)
      rw [hq0, add_zero, hf_eq]
      split_ifs <;> simp [Pi.single_eq_same]
    · have hne : f ≠ ⟨e, h.edge_mem⟩ := fun hEq ↦ hfe (congrArg Subtype.val hEq)
      let e' : E(G) := ⟨e, h.edge_mem⟩
      have hs0 : (if (o.tail e' : α) = x ∧ (o.head e' : α) = y
          then Pi.single (M := fun _ : E(G) ↦ ℤ) e' 1
          else -Pi.single (M := fun _ : E(G) ↦ ℤ) e' 1) f = 0 := by
        split_ifs
        · exact Pi.single_eq_of_ne (M := fun _ : E(G) ↦ ℤ) hne (1 : ℤ)
        · exact neg_eq_zero.mpr (Pi.single_eq_of_ne (M := fun _ : E(G) ↦ ℤ) hne (1 : ℤ))
      rw [hs0, zero_add]
      exact ih hq.1

private theorem vecMul_fullIncidenceMatrix_eq_zero_of_forest {F : Graph α β}
    [Finite V(F)] [Fintype E(F)] (hF : F.IsForest) (oF : F.Orientation) (yF : E(F) → ℝ)
    (hker : yF ᵥ* fullIncidenceMatrix oF ℝ = 0) : yF = 0 := by
  classical
  have _ : Fintype V(F) := Fintype.ofFinite V(F)
  obtain ⟨φF, hφF⟩ := exists_nodeFlux_of_kvl oF yF fun _ hp hcyc ↦
    False.elim (Graph.isForest_def.mp hF hp hcyc)
  have hmul : yF = fullIncidenceMatrix oF ℝ *ᵥ φF := by
    rw [hφF, branchFluxOfNodeFlux_def]
  have hdot : yF ⬝ᵥ yF = 0 := by
    calc yF ⬝ᵥ yF = yF ⬝ᵥ (fullIncidenceMatrix oF ℝ *ᵥ φF) := by nth_rw 2 [hmul]
      _ = (yF ᵥ* fullIncidenceMatrix oF ℝ) ⬝ᵥ φF := Matrix.dotProduct_mulVec yF _ φF
      _ = 0 := by rw [hker, zero_dotProduct]
  exact dotProduct_self_eq_zero.mp hdot

private theorem vecMul_fullIncidenceMatrix_int_eq_zero_of_forest {F : Graph α β}
    [Finite V(F)] [Fintype E(F)] (hF : F.IsForest) (oF : F.Orientation) (yF : E(F) → ℤ)
    (hker : yF ᵥ* fullIncidenceMatrix oF ℤ = 0) : yF = 0 := by
  classical
  have _ : Fintype V(F) := Fintype.ofFinite V(F)
  have hR : (fun e : E(F) ↦ (yF e : ℝ)) ᵥ* fullIncidenceMatrix oF ℝ = 0 := by
    ext v
    have hv := congrFun hker v
    have hmap : ((yF ᵥ* fullIncidenceMatrix oF ℤ) v : ℝ) =
        ((fun e ↦ (yF e : ℝ)) ᵥ* fullIncidenceMatrix oF ℝ) v := by
      simp [vecMul, dotProduct, fullIncidenceMatrix_apply]
    rw [← hmap, hv, Pi.zero_apply, Int.cast_zero, Pi.zero_apply]
  have h0 := vecMul_fullIncidenceMatrix_eq_zero_of_forest hF oF _ hR
  ext e; exact Int.cast_eq_zero.mp (congrFun h0 e)

private theorem walkChain_closed_of_forest {F : Graph α β} [Finite V(F)] [Finite E(F)]
    [DecidableEq β] (hF : F.IsForest) (oF : F.Orientation) {u : α} (c : F.Walk u u) :
    walkChain oF c = 0 := by
  have _ : Fintype E(F) := Fintype.ofFinite E(F)
  exact vecMul_fullIncidenceMatrix_int_eq_zero_of_forest hF oF _
    (walkChain_mul_fullIncidenceMatrix_eq_zero oF c)

/-- Vertex equivalence `V(F) ≃ V(C.capSubgraph)` for a spanning forest `F` of `C.capSubgraph`. -/
def forestVertexEquiv (C : Circuit α β) {F : Graph α β}
    (hF : F.IsSpanningForest C.capSubgraph) : V(F) ≃ V(C.capSubgraph) where
  toFun v := ⟨v.1, hF.vertexSet_eq ▸ v.2⟩
  invFun v := ⟨v.1, hF.vertexSet_eq.symm ▸ v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def forestGraphVertexEquiv (C : Circuit α β) {F : Graph α β}
    (hF : F.IsSpanningForest C.capSubgraph) : V(F) ≃ V(C.graph) where
  toFun v := ⟨v.1, by rw [← C.vertexSet_capSubgraph, ← hF.vertexSet_eq]; exact v.2⟩
  invFun v := ⟨v.1, by rw [hF.vertexSet_eq, C.vertexSet_capSubgraph]; exact v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible]
private noncomputable def fintypeEdgeSetOfSpanningForest (C : Circuit α β) [Fintype E(C.graph)]
    {F : Graph α β} (hF : F.IsSpanningForest C.capSubgraph) : Fintype E(F) :=
  ((Set.toFinite E(C.capSubgraph)).subset hF.le.edgeSet_mono).fintype

@[instance_reducible]
private noncomputable def fintypeVertexSetOfSpanningForest (C : Circuit α β) [Fintype V(C.graph)]
    {F : Graph α β} (hF : F.IsSpanningForest C.capSubgraph) : Fintype V(F) :=
  Fintype.ofEquiv V(C.graph) (forestGraphVertexEquiv C hF).symm

/-- Unique path in a spanning forest `F` of `C.capSubgraph` between the endpoints of a capacitive
branch `e`. -/
@[no_expose] noncomputable def fundPath (C : Circuit α β) {F : Graph α β}
    (hF : F.IsSpanningForest C.capSubgraph) (e : E(C.capSubgraph)) :
    F.Walk (C.capOrientation.tail e).1 (C.capOrientation.head e).1 :=
  (hF.reachable_iff.mpr (C.capOrientation.isLink e).reachable).exists_isPath.choose

theorem fundPath_isPath (C : Circuit α β) {F : Graph α β}
    (hF : F.IsSpanningForest C.capSubgraph) (e : E(C.capSubgraph)) :
    (fundPath C hF e).IsPath :=
  (hF.reachable_iff.mpr (C.capOrientation.isLink e).reachable).exists_isPath.choose_spec

theorem fundPath_eq_of_isPath (C : Circuit α β) {F : Graph α β}
    (hF : F.IsSpanningForest C.capSubgraph) (e : E(C.capSubgraph))
    {p : F.Walk (C.capOrientation.tail e).1 (C.capOrientation.head e).1} (hp : p.IsPath) :
    fundPath C hF e = p :=
  hF.isForest.eq_of_isPath (fundPath_isPath C hF e) hp

/-- The fundamental path matrix `K_{ef}(F) ∈ {-1, 0, 1}` of a capacitive spanning forest `F`,
encoding each capacitive branch `e` as the unique signed path in `F` from `tail e` to `head e`. -/
noncomputable def fundPathMatrix (C : Circuit α β) [DecidableEq β] {F : Graph α β}
    (hF : F.IsSpanningForest C.capSubgraph) : Matrix E(C.capSubgraph) E(F) ℤ :=
  fun e f ↦ walkChain (C.capOrientation.restrict hF.le) (fundPath C hF e) f

theorem fundPathMatrix_def (C : Circuit α β) [DecidableEq β] {F : Graph α β}
    (hF : F.IsSpanningForest C.capSubgraph) :
    fundPathMatrix C hF =
      fun e f ↦ walkChain (C.capOrientation.restrict hF.le) (fundPath C hF e) f := rfl

/-- Every entry of the fundamental path matrix `K_{ef}(F)` lies in `{-1, 0, 1}`. -/
theorem fundPathMatrix_mem_neg_one_zero_one (C : Circuit α β) [DecidableEq β] {F : Graph α β}
    (hF : F.IsSpanningForest C.capSubgraph) (e : E(C.capSubgraph)) (f : E(F)) :
    fundPathMatrix C hF e f = 1 ∨ fundPathMatrix C hF e f = 0 ∨ fundPathMatrix C hF e f = -1 :=
  walkChain_mem_neg_one_zero_one _ (fundPath_isPath C hF e) f

/-- On forest branches `f ∈ E(F)`, `K_{f, f'}(F) = δ_{f, f'}`. -/
@[simp, grind =]
theorem fundPathMatrix_of_mem_forest (C : Circuit α β) [DecidableEq β] {F : Graph α β}
    (hF : F.IsSpanningForest C.capSubgraph) (f f' : E(F)) :
    fundPathMatrix C hF ⟨f.1, hF.le.edgeSet_mono f.2⟩ f' = if f = f' then 1 else 0 := by
  classical
  let oF := C.capOrientation.restrict hF.le
  let fC : E(C.capSubgraph) := ⟨f.1, hF.le.edgeSet_mono f.2⟩
  have hlink : F.IsLink f.1 (C.capOrientation.tail fC).1 (C.capOrientation.head fC).1 := by
    simpa only [oF, Graph.Orientation.coe_restrict_tail, Graph.Orientation.coe_restrict_head]
      using oF.isLink f
  have hne : (C.capOrientation.tail fC).1 ≠ (C.capOrientation.head fC).1 :=
    fun hEq ↦ hF.isForest.loopless.not_isLoopAt f.1 _ (hEq ▸ hlink)
  have hpath : fundPath C hF fC = hlink.toWalk :=
    fundPath_eq_of_isPath C hF fC (hlink.isPath_toWalk_iff.mpr hne)
  change walkChain oF (fundPath C hF fC) f' = _
  rw [hpath, Graph.IsLink.toWalk_eq_cons, walkChain_cons, walkChain_nil, add_zero]
  let e' : E(F) := ⟨f.1, hlink.edge_mem⟩
  have hf_eq : e' = f := Subtype.ext rfl
  have hcond : (oF.tail e' : α) = (C.capOrientation.tail fC).1 ∧
      (oF.head e' : α) = (C.capOrientation.head fC).1 := by
    simp only [oF, e', Graph.Orientation.coe_restrict_tail, Graph.Orientation.coe_restrict_head]
    exact ⟨rfl, rfl⟩
  have hite : (if (oF.tail e' : α) = (C.capOrientation.tail fC).1 ∧
      (oF.head e' : α) = (C.capOrientation.head fC).1
      then Pi.single (M := fun _ : E(F) ↦ ℤ) e' 1
      else -Pi.single (M := fun _ : E(F) ↦ ℤ) e' 1) =
      Pi.single (M := fun _ : E(F) ↦ ℤ) f 1 := by
    split_ifs
    rw [hf_eq]
  rw [hite]
  simp [Pi.single_apply, eq_comm]

/-- `K_{ef}(F) = 0` whenever `f` does not lie on the fundamental path of `e` in `F`. -/
theorem fundPathMatrix_apply_eq_zero_of_notMem_edges (C : Circuit α β) [DecidableEq β]
    {F : Graph α β} (hF : F.IsSpanningForest C.capSubgraph) (e : E(C.capSubgraph)) (f : E(F))
    (hf : f.1 ∉ (fundPath C hF e).edges) :
    fundPathMatrix C hF e f = 0 :=
  walkChain_apply_eq_zero_of_notMem_edges _ _ hf

/-- Factoring the capacitive incidence matrix through the fundamental path matrix and the
restricted forest incidence matrix over `ℤ` (with vertex reindexing `V(F) ≃ V(C.capSubgraph)`). -/
theorem capIncidenceMatrix_submatrix_vertexEquiv_eq (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    (C.capIncidenceMatrix ℤ).submatrix id (forestVertexEquiv C hF) =
      fundPathMatrix C hF * fullIncidenceMatrix (C.capOrientation.restrict hF.le) ℤ := by
  classical
  have _ : Finite V(F) := Finite.of_equiv V(C.graph) (forestGraphVertexEquiv C hF).symm
  have _ : Fintype V(F) := Fintype.ofFinite V(F)
  ext e v
  change C.capIncidenceMatrix ℤ e (forestVertexEquiv C hF v) =
    ∑ f : E(F), walkChain (C.capOrientation.restrict hF.le) (fundPath C hF e) f *
      fullIncidenceMatrix (C.capOrientation.restrict hF.le) ℤ f v
  have hu : (C.capOrientation.tail e).1 ∈ V(F) :=
    hF.vertexSet_eq.symm ▸ (C.capOrientation.tail e).2
  have hbd := congrFun (walkChain_mul_fullIncidenceMatrix (C.capOrientation.restrict hF.le)
    (fundPath C hF e) hu) v
  simp only [vecMul, dotProduct, Pi.sub_apply, Pi.single_apply] at hbd
  rw [hbd, C.capIncidenceMatrix_apply]
  have hh_iff : v = ⟨(C.capOrientation.head e).1,
      (fundPath C hF e).end_mem_vertexSet hu⟩ ↔
      C.capOrientation.head e = forestVertexEquiv C hF v := by
    simp only [eq_comm, Subtype.ext_iff, forestVertexEquiv, Equiv.coe_fn_mk]
  have ht_iff : v = ⟨(C.capOrientation.tail e).1, hu⟩ ↔
      C.capOrientation.tail e = forestVertexEquiv C hF v := by
    simp only [eq_comm, Subtype.ext_iff, forestVertexEquiv, Equiv.coe_fn_mk]
  simp only [hh_iff, ht_iff]

/-- Matrix factorization `Ω = K(F) * Ω_F` over `ℤ`. -/
theorem capIncidenceMatrix_eq_fundPathMatrix_mul (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    C.capIncidenceMatrix ℤ =
      fundPathMatrix C hF *
        (fullIncidenceMatrix (C.capOrientation.restrict hF.le) ℤ).submatrix id
          (forestVertexEquiv C hF).symm := by
  ext e v
  have h := congrFun (congrFun (capIncidenceMatrix_submatrix_vertexEquiv_eq C hF) e)
    ((forestVertexEquiv C hF).symm v)
  simpa [Matrix.mul_apply] using h

/-- Matrix factorization `Ω = K(F) * Ω_F` over `ℝ`. -/
theorem capIncidenceMatrix_real_eq_fundPathMatrix_mul (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    C.capIncidenceMatrix ℝ =
      (fundPathMatrix C hF).map Int.cast *
        (fullIncidenceMatrix (C.capOrientation.restrict hF.le) ℝ).submatrix id
          (forestVertexEquiv C hF).symm := by
  have hmap := congrArg (Matrix.map · (Int.castRingHom ℝ))
    (capIncidenceMatrix_eq_fundPathMatrix_mul C hF)
  rw [C.map_capIncidenceMatrix (Int.castRingHom ℝ)] at hmap
  rw [hmap]
  ext e v
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, eq_intCast,
    Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hf := congrFun (congrFun (map_fullIncidenceMatrix
    (C.capOrientation.restrict hF.le) (Int.castRingHom ℝ)) f) ((forestVertexEquiv C hF).symm v)
  simp only [Matrix.map_apply, eq_intCast] at hf
  rw [hf]

/-- Canonical spanning-forest charges `Q_f = ∑_{e ∈ C} K_{ef}(F) q_e`. -/
noncomputable def forestCharges (C : Circuit α β) [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (q : E(C.capSubgraph) → ℝ) : E(F) → ℝ :=
  fun f ↦ ∑ e : E(C.capSubgraph), (fundPathMatrix C hF e f : ℝ) * q e

theorem forestCharges_def (C : Circuit α β) [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} (hF : F.IsSpanningForest C.capSubgraph) (q : E(C.capSubgraph) → ℝ) :
    forestCharges C hF q =
      fun f ↦ ∑ e : E(C.capSubgraph), (fundPathMatrix C hF e f : ℝ) * q e := rfl

@[simp, grind =]
theorem forestCharges_apply (C : Circuit α β) [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (q : E(C.capSubgraph) → ℝ) (f : E(F)) :
    forestCharges C hF q f = ∑ e : E(C.capSubgraph), (fundPathMatrix C hF e f : ℝ) * q e := rfl

/-- Canonical spanning-forest branch fluxes `Φ_f = φ_{head(f)} - φ_{tail(f)}`. -/
noncomputable def forestFluxes (C : Circuit α β) {F : Graph α β}
    (hF : F.IsSpanningForest C.capSubgraph) (φ : V(C.capSubgraph) → ℝ) : E(F) → ℝ :=
  fun f ↦ φ (C.capOrientation.head ⟨f.1, hF.le.edgeSet_mono f.2⟩) -
    φ (C.capOrientation.tail ⟨f.1, hF.le.edgeSet_mono f.2⟩)

theorem forestFluxes_def (C : Circuit α β) {F : Graph α β}
    (hF : F.IsSpanningForest C.capSubgraph) (φ : V(C.capSubgraph) → ℝ) :
    forestFluxes C hF φ =
      fun f ↦ φ (C.capOrientation.head ⟨f.1, hF.le.edgeSet_mono f.2⟩) -
        φ (C.capOrientation.tail ⟨f.1, hF.le.edgeSet_mono f.2⟩) := rfl

@[simp, grind =]
theorem forestFluxes_apply (C : Circuit α β) {F : Graph α β}
    (hF : F.IsSpanningForest C.capSubgraph) (φ : V(C.capSubgraph) → ℝ) (f : E(F)) :
    forestFluxes C hF φ f = φ (C.capOrientation.head ⟨f.1, hF.le.edgeSet_mono f.2⟩) -
      φ (C.capOrientation.tail ⟨f.1, hF.le.edgeSet_mono f.2⟩) := rfl

theorem forestFluxes_eq_fullIncidenceMatrix_mulVec (C : Circuit α β) [Fintype V(C.graph)]
    {F : Graph α β} (hF : F.IsSpanningForest C.capSubgraph) (φ : V(C.capSubgraph) → ℝ) :
    forestFluxes C hF φ =
      (fullIncidenceMatrix (C.capOrientation.restrict hF.le) ℝ).submatrix id
        (forestVertexEquiv C hF).symm *ᵥ φ := by
  have _ : Finite V(F) := Finite.of_equiv V(C.graph) (forestGraphVertexEquiv C hF).symm
  have _ : Fintype V(F) := Fintype.ofFinite V(F)
  ext f
  rw [forestFluxes_apply]
  have h1 := fullIncidenceMatrix_mulVec_apply (C.capOrientation.restrict hF.le)
    (φ ∘ forestVertexEquiv C hF) f
  have hsub : ((fullIncidenceMatrix (C.capOrientation.restrict hF.le) ℝ).submatrix id
      (forestVertexEquiv C hF).symm *ᵥ φ) f =
      (fullIncidenceMatrix (C.capOrientation.restrict hF.le) ℝ *ᵥ
        (φ ∘ forestVertexEquiv C hF)) f := by
    simp only [mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    exact (Fintype.sum_equiv (forestVertexEquiv C hF) _ _ fun v ↦ by simp).symm
  rw [hsub, h1]
  simp only [Function.comp_apply, forestVertexEquiv, Equiv.coe_fn_mk,
    Graph.Orientation.coe_restrict_head, Graph.Orientation.coe_restrict_tail, Subtype.coe_eta]

/-- Every capacitive branch flux `(Ω φ)_e` expands as `∑_{f ∈ E(F)} K_{ef}(F) Φ_f`. -/
theorem branchFluxOfNodeFlux_cap_eq_fundPathMatrix_mulVec (C : Circuit α β) [Fintype V(C.graph)]
    [DecidableEq β] {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph)
    (φ : V(C.capSubgraph) → ℝ) :
    branchFluxOfNodeFlux C.capOrientation φ =
      (fundPathMatrix C hF).map Int.cast *ᵥ forestFluxes C hF φ := by
  rw [branchFluxOfNodeFlux_def, ← C.capIncidenceMatrix_def,
    capIncidenceMatrix_real_eq_fundPathMatrix_mul C hF,
    forestFluxes_eq_fullIncidenceMatrix_mulVec C hF φ, Matrix.mulVec_mulVec]

/-- Dot-product invariance `q ⬝ᵥ (Ω *ᵥ φ̇) = Q(F) ⬝ᵥ Φ̇(F)`. -/
theorem dotProduct_capIncidenceMatrix_mulVec_eq_forest (C : Circuit α β) [Fintype V(C.graph)]
    [Fintype E(C.graph)] [DecidableEq β] {F : Graph α β} [Fintype E(F)]
    (hF : F.IsSpanningForest C.capSubgraph) (q : E(C.capSubgraph) → ℝ)
    (φ_dot : V(C.capSubgraph) → ℝ) :
    q ⬝ᵥ (C.capIncidenceMatrix ℝ *ᵥ φ_dot) =
      forestCharges C hF q ⬝ᵥ forestFluxes C hF φ_dot := by
  have hmul : C.capIncidenceMatrix ℝ *ᵥ φ_dot =
      (fundPathMatrix C hF).map Int.cast *ᵥ forestFluxes C hF φ_dot := by
    rw [C.capIncidenceMatrix_def, ← branchFluxOfNodeFlux_def]
    exact branchFluxOfNodeFlux_cap_eq_fundPathMatrix_mulVec C hF φ_dot
  rw [hmul, Matrix.dotProduct_mulVec]
  congr 1
  ext f
  simp [vecMul, dotProduct, forestCharges_apply, mul_comm]

/-- Kinetic pairing identity `∑_{e, v} q_e Ω_{ev} φ̇_v = ∑_{f ∈ E(F)} Q_f Φ̇_f`. -/
theorem kineticPairing_eq_forest_pairing (C : Circuit α β) [Fintype V(C.graph)]
    [Fintype E(C.graph)] [DecidableEq β] {F : Graph α β} [Fintype E(F)]
    (hF : F.IsSpanningForest C.capSubgraph) (q : E(C.capSubgraph) → ℝ)
    (φ_dot : V(C.capSubgraph) → ℝ) :
    ∑ e : E(C.capSubgraph), ∑ v : V(C.capSubgraph),
        q e * C.capIncidenceMatrix ℝ e v * φ_dot v =
      ∑ f : E(F), forestCharges C hF q f * forestFluxes C hF φ_dot f := by
  have h := dotProduct_capIncidenceMatrix_mulVec_eq_forest C hF q φ_dot
  simp only [dotProduct, mulVec] at h
  convert h using 2 with e _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

/-- Extending a forest charge vector `Q : E(F) → ℝ` by zero on co-tree capacitive branches. -/
noncomputable def extendForestCharge (C : Circuit α β) {F : Graph α β}
    [DecidablePred (· ∈ E(F))] (_hF : F.IsSpanningForest C.capSubgraph) (Q : E(F) → ℝ) :
    E(C.capSubgraph) → ℝ :=
  fun e ↦ if h : e.1 ∈ E(F) then Q ⟨e.1, h⟩ else 0

@[simp]
theorem forestCharges_extendForestCharge (C : Circuit α β) [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} [DecidablePred (· ∈ E(F))] (hF : F.IsSpanningForest C.capSubgraph)
    (Q : E(F) → ℝ) :
    forestCharges C hF (extendForestCharge C hF Q) = Q := by
  classical
  have _ : Fintype E(F) := fintypeEdgeSetOfSpanningForest C hF
  ext f
  rw [forestCharges_apply]
  let CoEdge := {e : E(C.capSubgraph) // e.1 ∉ E(F)}
  let eEquiv : E(F) ⊕ CoEdge ≃ E(C.capSubgraph) :=
    { toFun := fun | Sum.inl e => ⟨e.1, hF.le.edgeSet_mono e.2⟩ | Sum.inr e => e.1
      invFun := fun e ↦ if h : e.1 ∈ E(F) then Sum.inl ⟨e.1, h⟩ else Sum.inr ⟨e, h⟩
      left_inv := fun | Sum.inl e => by simp [e.2] | Sum.inr e => by simp [e.2]
      right_inv := fun e ↦ by dsimp only; split_ifs with h <;> rfl }
  have hsum : ∑ e : E(C.capSubgraph),
      (fundPathMatrix C hF e f : ℝ) * extendForestCharge C hF Q e =
      ∑ e : E(F), (fundPathMatrix C hF ⟨e.1, hF.le.edgeSet_mono e.2⟩ f : ℝ) * Q e := by
    rw [← Fintype.sum_equiv eEquiv _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
    have h0 : ∑ e : CoEdge,
        (fundPathMatrix C hF (eEquiv (Sum.inr e)) f : ℝ) *
          extendForestCharge C hF Q (eEquiv (Sum.inr e)) = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      simp [eEquiv, extendForestCharge, e.2]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [eEquiv, extendForestCharge, e.2]
  rw [hsum]
  simp only [fundPathMatrix_of_mem_forest, Int.cast_ite, Int.cast_one, Int.cast_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Surjectivity of `forestCharges C hF` onto `E(F) → ℝ`. -/
theorem forestCharges_surjective (C : Circuit α β) [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} (hF : F.IsSpanningForest C.capSubgraph) :
    Function.Surjective (forestCharges C hF) := by
  classical
  exact fun Q ↦ ⟨extendForestCharge C hF Q, forestCharges_extendForestCharge C hF Q⟩

/-- Root vertex chosen in each connected component of a spanning forest `F`. -/
@[no_expose] noncomputable def forestRootVertex {F : Graph α β} (K : F.ConnectedComponent) : α :=
  K.property.nonempty.choose

private theorem forestRootVertex_mem {F : Graph α β} (K : F.ConnectedComponent) :
    forestRootVertex K ∈ V(K.1) :=
  K.property.nonempty.choose_spec

/-- Unique path in a spanning forest `F` from the chosen root of `v`'s component to `v`. -/
@[no_expose] noncomputable def forestRootPath {F : Graph α β} (v : V(F)) :
    F.Walk (forestRootVertex (F.connectedComponentOf v.1 v.2)) v.1 :=
  ((F.connectedComponentOf v.1 v.2).property.connected.reachable (forestRootVertex_mem _)
    (Graph.mem_vertexSet_connectedComponentOf_self v.2)).mono
      (F.connectedComponentOf v.1 v.2).property.le |>.exists_isPath.choose

private theorem forestRootPath_isPath {F : Graph α β} (v : V(F)) :
    (forestRootPath v).IsPath :=
  ((F.connectedComponentOf v.1 v.2).property.connected.reachable (forestRootVertex_mem _)
    (Graph.mem_vertexSet_connectedComponentOf_self v.2)).mono
      (F.connectedComponentOf v.1 v.2).property.le |>.exists_isPath.choose_spec

/-- Linear lift of spanning-forest branch fluxes `Φ : E(F) → ℝ` to node fluxes
`V(C.capSubgraph) → ℝ` vanishing at the chosen root vertex in each component of `F`. -/
noncomputable def liftForestFlux (C : Circuit α β) [DecidableEq β] {F : Graph α β}
    [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) (Φ : E(F) → ℝ) :
    V(C.capSubgraph) → ℝ :=
  fun v ↦
    ∑ f : E(F),
      (walkChain (C.capOrientation.restrict hF.le)
        (forestRootPath ⟨v.1, hF.vertexSet_eq.symm ▸ v.2⟩) f : ℝ) * Φ f

@[simp]
theorem forestFluxes_liftForestFlux (C : Circuit α β) [Finite V(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) (Φ : E(F) → ℝ) :
    forestFluxes C hF (liftForestFlux C hF Φ) = Φ := by
  classical
  have _ : Finite V(F) := Finite.of_equiv V(C.graph) (forestGraphVertexEquiv C hF).symm
  have _ : Fintype V(F) := Fintype.ofFinite V(F)
  let oF := C.capOrientation.restrict hF.le
  ext f₀
  rw [forestFluxes_apply]
  let u := C.capOrientation.tail ⟨f₀.1, hF.le.edgeSet_mono f₀.2⟩
  let w := C.capOrientation.head ⟨f₀.1, hF.le.edgeSet_mono f₀.2⟩
  let uF : V(F) := ⟨u.1, hF.vertexSet_eq.symm ▸ u.2⟩
  let wF : V(F) := ⟨w.1, hF.vertexSet_eq.symm ▸ w.2⟩
  have hlink : F.IsLink f₀.1 u.1 w.1 := by
    simpa only [oF, Graph.Orientation.coe_restrict_tail, Graph.Orientation.coe_restrict_head]
      using oF.isLink f₀
  have hK : F.connectedComponentOf wF.1 wF.2 = F.connectedComponentOf uF.1 uF.2 :=
    Graph.ConnectedComponent.eq_of_mem_of_mem
      (Graph.mem_vertexSet_connectedComponentOf_self wF.2)
      ((Graph.mem_vertexSet_connectedComponentOf_iff (G := F) uF.2).mpr
        hlink.reachable)
  let r := forestRootVertex (F.connectedComponentOf uF.1 uF.2)
  have hru : F.Reachable r uF.1 :=
    ((F.connectedComponentOf uF.1 uF.2).property.connected.reachable (forestRootVertex_mem _)
      (Graph.mem_vertexSet_connectedComponentOf_self uF.2)).mono
        (F.connectedComponentOf uF.1 uF.2).property.le
  let pw : F.Walk r wF.1 :=
    (hru.trans hlink.reachable).exists_isPath.choose
  have hpw_isPath : pw.IsPath := (hru.trans hlink.reachable).exists_isPath.choose_spec
  have hpw_chain : walkChain oF (forestRootPath wF) = walkChain oF pw := by
    have hgen : ∀ (K₁ K₂ : F.ConnectedComponent) (hEq : K₁ = K₂)
        (p₁ : F.Walk (forestRootVertex K₁) wF.1) (hp₁ : p₁.IsPath)
        (p₂ : F.Walk (forestRootVertex K₂) wF.1) (hp₂ : p₂.IsPath),
        walkChain oF p₁ = walkChain oF p₂ := by
      intro K₁ K₂ hEq; subst hEq; intro p₁ hp₁ p₂ hp₂
      rw [hF.isForest.eq_of_isPath hp₁ hp₂]
    exact hgen _ _ hK _ (forestRootPath_isPath wF) pw hpw_isPath
  have hw_eq : liftForestFlux C hF Φ w =
      ∑ f : E(F), (walkChain oF pw f : ℝ) * Φ f := by
    change ∑ f : E(F), (walkChain oF (forestRootPath wF) f : ℝ) * Φ f = _
    rw [hpw_chain]
  have hu_eq : liftForestFlux C hF Φ u =
      ∑ f : E(F), (walkChain oF (forestRootPath uF) f : ℝ) * Φ f := rfl
  rw [hw_eq, hu_eq, ← Finset.sum_sub_distrib]
  let c : F.Walk r r :=
    (forestRootPath uF).append (hlink.toWalk.append pw.reverse)
  have hc0 : walkChain oF c = 0 := walkChain_closed_of_forest hF.isForest oF c
  rw [walkChain_append, walkChain_append, walkChain_reverse_of_isPath oF hpw_isPath] at hc0
  have hdiff : ∀ f : E(F), walkChain oF pw f - walkChain oF (forestRootPath uF) f =
      walkChain oF hlink.toWalk f := by
    intro f
    have hcf := congrFun hc0 f
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hcf
    linarith
  have hstep : ∀ f : E(F), walkChain oF hlink.toWalk f = if f = f₀ then 1 else 0 := by
    intro f
    rw [Graph.IsLink.toWalk_eq_cons, walkChain_cons, walkChain_nil, add_zero]
    let e' : E(F) := ⟨f₀.1, hlink.edge_mem⟩
    have hf_eq : e' = f₀ := Subtype.ext rfl
    have hcond : (oF.tail e' : α) = u.1 ∧ (oF.head e' : α) = w.1 := by
      simp only [oF, e', Graph.Orientation.coe_restrict_tail, Graph.Orientation.coe_restrict_head]
      exact ⟨rfl, rfl⟩
    have hite : (if (oF.tail e' : α) = u.1 ∧ (oF.head e' : α) = w.1
        then Pi.single (M := fun _ : E(F) ↦ ℤ) e' 1
        else -Pi.single (M := fun _ : E(F) ↦ ℤ) e' 1) =
        Pi.single (M := fun _ : E(F) ↦ ℤ) f₀ 1 := by
      split_ifs
      rw [hf_eq]
    rw [hite]
    simp [Pi.single_apply, eq_comm]
  calc ∑ f : E(F), ((walkChain oF pw f : ℝ) * Φ f -
          (walkChain oF (forestRootPath uF) f : ℝ) * Φ f)
      = ∑ f : E(F), ((walkChain oF pw f -
          walkChain oF (forestRootPath uF) f : ℤ) : ℝ) * Φ f := by
        refine Finset.sum_congr rfl fun f _ ↦ by push_cast; ring
    _ = ∑ f : E(F), ((if f = f₀ then (1 : ℤ) else 0 : ℤ) : ℝ) * Φ f := by
        refine Finset.sum_congr rfl fun f _ ↦ by rw [hdiff f, hstep f]
    _ = Φ f₀ := by
        simp [ite_mul, one_mul, zero_mul]

/-- Surjectivity of `forestFluxes C hF` onto `E(F) → ℝ`. -/
theorem forestFluxes_surjective (C : Circuit α β) [Finite V(C.graph)] [Finite E(C.graph)]
    {F : Graph α β} (hF : F.IsSpanningForest C.capSubgraph) :
    Function.Surjective (forestFluxes C hF) := by
  classical
  have _ : Fintype E(C.graph) := Fintype.ofFinite E(C.graph)
  have _ : Fintype E(F) := fintypeEdgeSetOfSpanningForest C hF
  exact fun Φ ↦ ⟨liftForestFlux C hF Φ, forestFluxes_liftForestFlux C hF Φ⟩

/-- Exact characterization of `ker(forestCharges C hF)` as `ker(Ωᵀ)`. -/
theorem forestCharges_eq_zero_iff (C : Circuit α β) [Finite V(C.graph)] [Fintype E(C.graph)]
    [DecidableEq β] {F : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (q : E(C.capSubgraph) → ℝ) :
    forestCharges C hF q = 0 ↔ (C.capIncidenceMatrix ℝ)ᵀ *ᵥ q = 0 := by
  classical
  have _ : Finite V(F) := Finite.of_equiv V(C.graph) (forestGraphVertexEquiv C hF).symm
  have _ : Fintype V(F) := Fintype.ofFinite V(F)
  have _ : Fintype E(F) := fintypeEdgeSetOfSpanningForest C hF
  rw [Matrix.mulVec_transpose]
  constructor
  · intro hq
    ext v
    have hmul := capIncidenceMatrix_real_eq_fundPathMatrix_mul C hF
    rw [hmul, ← Matrix.vecMul_vecMul]
    have hqF : q ᵥ* (fundPathMatrix C hF).map Int.cast = 0 := by
      ext f; simpa [vecMul, dotProduct, forestCharges_apply, mul_comm] using congrFun hq f
    rw [hqF, Matrix.zero_vecMul, Pi.zero_apply]
  · intro hker
    have hmul := capIncidenceMatrix_real_eq_fundPathMatrix_mul C hF
    rw [hmul, ← Matrix.vecMul_vecMul] at hker
    have hqF : (q ᵥ* (fundPathMatrix C hF).map Int.cast) ᵥ*
        fullIncidenceMatrix (C.capOrientation.restrict hF.le) ℝ = 0 := by
      ext v
      have hv := congrFun hker (forestVertexEquiv C hF v)
      simpa [vecMul, dotProduct] using hv
    have h0 := vecMul_fullIncidenceMatrix_eq_zero_of_forest hF.isForest _ _ hqF
    ext f
    simpa [vecMul, dotProduct, forestCharges_apply, mul_comm] using congrFun h0 f

/-- Exact characterization of `ker(forestFluxes C hF)` as `ker(Ω)`. -/
theorem forestFluxes_eq_zero_iff (C : Circuit α β) [Fintype V(C.graph)] [Finite E(C.graph)]
    {F : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (φ : V(C.capSubgraph) → ℝ) :
    forestFluxes C hF φ = 0 ↔ C.capIncidenceMatrix ℝ *ᵥ φ = 0 := by
  classical
  have _ : Fintype E(C.graph) := Fintype.ofFinite E(C.graph)
  have _ : Fintype E(F) := fintypeEdgeSetOfSpanningForest C hF
  constructor
  · intro hφ
    have hbr := branchFluxOfNodeFlux_cap_eq_fundPathMatrix_mulVec C hF φ
    rw [branchFluxOfNodeFlux_def, ← C.capIncidenceMatrix_def] at hbr
    rw [hbr, hφ, Matrix.mulVec_zero]
  · intro hker
    ext f
    rw [forestFluxes_apply, ← branchFluxOfNodeFlux_apply, branchFluxOfNodeFlux_def,
      ← C.capIncidenceMatrix_def]
    exact congrFun hker ⟨f.1, hF.le.edgeSet_mono f.2⟩

/-- Number of spanning-forest branches `|E(F)| = |V| - |Γ_I|`. -/
theorem card_edgeSet_spanningForest_capSubgraph (C : Circuit α β) [Fintype V(C.graph)]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    Fintype.card E(F) = Fintype.card V(C.graph) - Fintype.card C.indShuntedIslands := by
  have _ : Fintype V(F) := fintypeVertexSetOfSpanningForest C hF
  have hnc := hF.isForest.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
  have hVF : V(F).ncard = Fintype.card V(C.graph) := by
    rw [hF.vertexSet_eq, C.vertexSet_capSubgraph, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have hEF : E(F).ncard = Fintype.card E(F) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  rw [hVF, hEF, hF.componentCount_eq, ← C.card_indShuntedIslands_eq_componentCount] at hnc
  omega

/-- Number of spanning-forest branches `|E(F)| = |C| - b_1(C)` in terms of the capacitive cycle
rank `b_1(C) = C.capCycleRank`. -/
theorem card_edgeSet_spanningForest_eq_sub_capCycleRank (C : Circuit α β)
    [Finite V(C.graph)] [Fintype E(C.graph)]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    Fintype.card E(F) = Fintype.card E(C.capSubgraph) - C.capCycleRank := by
  classical
  have _ : Fintype V(C.graph) := Fintype.ofFinite V(C.graph)
  have hcyc := C.capCycleRank_eq
  have hcard := card_edgeSet_spanningForest_capSubgraph C hF
  have hle : Fintype.card V(C.graph) - Fintype.card C.indShuntedIslands ≤
      Fintype.card E(C.capSubgraph) := by
    rw [← C.rank_capIncidenceMatrix_eq]
    exact (C.capIncidenceMatrix ℝ).rank_le_card_height
  omega

/-- Every finite circuit admits a capacitive spanning forest `F` of size `|C| - b_1(C)` whose
canonical coordinates `(Q_f, Φ_f)` satisfy `∑_{e,v} q_e Ω_{ev} φ̇_v = ∑_{f ∈ E(F)} Q_f Φ̇_f`,
surject onto `E(F) → ℝ`, characterize `ker(Ωᵀ)` and `ker(Ω)`, and satisfy canonical Poisson
brackets `{Φ_f, Q_{f'}} = δ_{f, f'}`. -/
theorem exists_forestCoordinates (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] [DecidableEq β] :
    ∃ (F : Graph α β) (hF : F.IsSpanningForest C.capSubgraph),
      E(F).ncard = Fintype.card E(C.capSubgraph) - C.capCycleRank ∧
        (∀ [Fintype E(F)],
          Fintype.card E(F) = Fintype.card E(C.capSubgraph) - C.capCycleRank ∧
          (∀ (q : E(C.capSubgraph) → ℝ) (φ_dot : V(C.capSubgraph) → ℝ),
            ∑ e : E(C.capSubgraph), ∑ v : V(C.capSubgraph),
                q e * C.capIncidenceMatrix ℝ e v * φ_dot v =
              ∑ f : E(F), forestCharges C hF q f * forestFluxes C hF φ_dot f) ∧
          Function.Surjective (forestCharges C hF) ∧
          Function.Surjective (forestFluxes C hF) ∧
          (∀ q : E(C.capSubgraph) → ℝ,
            forestCharges C hF q = 0 ↔ (C.capIncidenceMatrix ℝ)ᵀ *ᵥ q = 0) ∧
          (∀ φ : V(C.capSubgraph) → ℝ,
            forestFluxes C hF φ = 0 ↔ C.capIncidenceMatrix ℝ *ᵥ φ = 0) ∧
          (∀ (i j : E(F)) (z : (E(F) → ℝ) × (E(F) → ℝ)),
            (@noncanonicalSymplecticForm E(F) _ _ 1 invertibleOne).poissonBracket
                (fun w ↦ w.1 i) (fun w ↦ w.2 j) z = (if i = j then 1 else 0) ∧
            (@noncanonicalSymplecticForm E(F) _ _ 1 invertibleOne).poissonBracket
                (fun w ↦ w.1 i) (fun w ↦ w.1 j) z = 0 ∧
            (@noncanonicalSymplecticForm E(F) _ _ 1 invertibleOne).poissonBracket
                (fun w ↦ w.2 i) (fun w ↦ w.2 j) z = 0)) := by
  classical
  obtain ⟨F, hF⟩ := C.capSubgraph.exists_isSpanningForest
  have _ : Fintype E(F) := fintypeEdgeSetOfSpanningForest C hF
  have hncard : E(F).ncard = Fintype.card E(C.capSubgraph) - C.capCycleRank := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    exact card_edgeSet_spanningForest_eq_sub_capCycleRank C hF
  refine ⟨F, hF, hncard, ?_⟩
  refine ⟨card_edgeSet_spanningForest_eq_sub_capCycleRank C hF,
    kineticPairing_eq_forest_pairing C hF,
    forestCharges_surjective C hF,
    forestFluxes_surjective C hF,
    forestCharges_eq_zero_iff C hF,
    forestFluxes_eq_zero_iff C hF, fun i j z ↦ ?_⟩
  simpa [inv_one, Matrix.one_apply] using
    @poissonBracket_coord_noncanonical E(F) _ _ (1 : Matrix E(F) E(F) ℝ) invertibleOne i j z

end SpanningForestCoordinates

end Papers.arxiv_2304_08531
