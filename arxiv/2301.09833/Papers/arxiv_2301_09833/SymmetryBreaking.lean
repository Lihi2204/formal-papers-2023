module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moshe Y. Vardi, Zhiwei Zhang, "Solving
   Quantum-Inspired Perfect Matching Problems via Tutte's Theorem-Based Hybrid Boolean
   Constraints", arXiv:2301.09833 (v2), https://arxiv.org/abs/2301.09833v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2301_09833.Optimizations

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Section 5.3.2: Input-Graph Symmetry Breaking (`GraphSymmetryBreaking`)

Formalizes the second symmetry-breaking optimization (`GS`) from Section 5.3
of Vardi and Zhang (2023), `arXiv:2301.09833v2`, under standard Lean axioms:

- `IsBicoloredAut G π` and `inducedColorGraphIsoOfAut`: bicolored graph automorphisms induce
  `SimpleGraph.Iso` between `G_c` and `G_{c ∘ π⁻¹}`.
- `IsSymmetricVertexSet G C U`: vertex subsets `U` invariant under all permutations supported on `U`
  (both as automorphisms of `G` and preserving `C`).
- `graphSymmetryBreakingConstraints` and `optGraphSymmetryBreakingConstraints`: lexicographic
  Tutte-set symmetry-breaking clauses `{ T_{u_{i+1}} → T_{u_i} }` along `U`.
- `tutteEncoding_gs_isSatisfiable_iff_not_forallPMVC` and
  `tutteOptEncoding_gs_isSatisfiable_iff_not_forallPMVC`: equisatisfiability of `TutteEncoding + GS`
  and `TutteEncoding + Opt + GS` with `¬ G.SatisfiesForallPMVC C`.

## Source correspondence

- `mainPaper.tex`:
  - Section 5.3.2 (`\label{para:gs}`, `mainPaper.tex:410-418`) and Section 6 (`mainPaper.tex:438`):
    `IsBicoloredAut`, `IsSymmetricVertexSet`, `graphSymmetryBreakingConstraints`,
    `tutteEncoding_gs_isSatisfiable_iff_not_forallPMVC`, `optGraphSymmetryBreakingConstraints`,
    `tutteOptEncoding_gs_isSatisfiable_iff_not_forallPMVC`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2301_09833

open Finset PropositionalLogic
open scoped Graph

/-! ### 1. Bicolored Automorphisms and Symmetric Vertex Sets -/

/-- A permutation `π : Equiv.Perm V` is a bicolored graph automorphism of `G` if there is a
matching edge bijection `πE : E(G.toGraph) ≃ E(G.toGraph)` preserving incidence and endpoint
colors. -/
def IsBicoloredAut {V β : Type*} {d : ℕ} (G : BicoloredGraph V β d)
    (π : Equiv.Perm V) : Prop :=
  ∃ πE : E(G.toGraph) ≃ E(G.toGraph),
    (∀ (e : E(G.toGraph)) (u v : V),
      G.toGraph.IsLink e.1 u v ↔ G.toGraph.IsLink (πE e).1 (π u) (π v)) ∧
    (∀ (e : E(G.toGraph)) (u : V),
      G.toGraph.Inc e.1 u → G.endpointColor (πE e).1 (π u) = G.endpointColor e.1 u)

theorem isBicoloredAut_def {V β : Type*} {d : ℕ} (G : BicoloredGraph V β d)
    (π : Equiv.Perm V) :
    IsBicoloredAut G π =
      (∃ πE : E(G.toGraph) ≃ E(G.toGraph),
        (∀ (e : E(G.toGraph)) (u v : V),
          G.toGraph.IsLink e.1 u v ↔ G.toGraph.IsLink (πE e).1 (π u) (π v)) ∧
        (∀ (e : E(G.toGraph)) (u : V),
          G.toGraph.Inc e.1 u → G.endpointColor (πE e).1 (π u) = G.endpointColor e.1 u)) := by
  rfl

@[simp, grind =]
theorem isBicoloredAut_iff {V β : Type*} {d : ℕ} {G : BicoloredGraph V β d}
    {π : Equiv.Perm V} :
    IsBicoloredAut G π ↔
      ∃ πE : E(G.toGraph) ≃ E(G.toGraph),
        (∀ (e : E(G.toGraph)) (u v : V),
          G.toGraph.IsLink e.1 u v ↔ G.toGraph.IsLink (πE e).1 (π u) (π v)) ∧
        (∀ (e : E(G.toGraph)) (u : V),
          G.toGraph.Inc e.1 u → G.endpointColor (πE e).1 (π u) = G.endpointColor e.1 u) := by
  rfl

/-- Every permutation `π` that is a bicolored automorphism induces a `SimpleGraph.Iso` between
`G_c` and `G_{c ∘ π⁻¹}`. -/
def inducedColorGraphIsoOfAut {V β : Type*} {d : ℕ} (G : BicoloredGraph V β d)
    {π : Equiv.Perm V} (hπ : IsBicoloredAut G π) (c : V → Fin d) :
    (G.inducedColorGraph c).toGraph.toSimpleGraph ≃g
      (G.inducedColorGraph (c ∘ π.symm)).toGraph.toSimpleGraph where
  toFun x := ⟨π x.1, (G.inducedColorGraph (c ∘ π.symm)).mem_vertexSet (π x.1)⟩
  invFun y := ⟨π.symm y.1, (G.inducedColorGraph c).mem_vertexSet (π.symm y.1)⟩
  left_inv x := Subtype.ext (π.left_inv x.1)
  right_inv y := Subtype.ext (π.right_inv y.1)
  map_rel_iff' := by
    intro x y
    obtain ⟨πE, hlink, hcol⟩ := hπ
    let _ : (G.inducedColorGraph c).toGraph.Loopless := (G.inducedColorGraph c).loopless
    let _ : (G.inducedColorGraph (c ∘ π.symm)).toGraph.Loopless :=
      (G.inducedColorGraph (c ∘ π.symm)).loopless
    rw [Graph.toSimpleGraph_adj_iff, Graph.toSimpleGraph_adj_iff]
    constructor
    · rintro ⟨e', he'⟩
      have he'G := he'
      rw [BicoloredGraph.inducedColorGraph_isLink_iff] at he'G
      let e'' : E(G.toGraph) := ⟨e', he'G.1.edge_mem⟩
      let e := πE.symm e''
      have hee'' : πE e = e'' := πE.apply_symm_apply e''
      have hlink_e : G.toGraph.IsLink e.1 x.1 y.1 := by
        rw [hlink e x.1 y.1, hee'']
        exact he'G.1
      refine ⟨e.1, (G.inducedColorGraph_isLink_iff c).mpr ⟨hlink_e, ?_, ?_⟩⟩
      · have hx := hcol e x.1 hlink_e.inc_left
        rw [hee''] at hx
        simpa [e'', hx] using he'G.2.1
      · have hy := hcol e y.1 hlink_e.inc_right
        rw [hee''] at hy
        simpa [e'', hy] using he'G.2.2
    · rintro ⟨e, he⟩
      have heG := he
      rw [BicoloredGraph.inducedColorGraph_isLink_iff] at heG
      let e₀ : E(G.toGraph) := ⟨e, heG.1.edge_mem⟩
      refine ⟨(πE e₀).1, (G.inducedColorGraph_isLink_iff (c ∘ π.symm)).mpr
        ⟨(hlink e₀ x.1 y.1).mp heG.1, ?_, ?_⟩⟩
      · have hx := hcol e₀ x.1 heG.1.inc_left
        simpa [hx] using heG.2.1
      · have hy := hcol e₀ y.1 heG.1.inc_right
        simpa [hy] using heG.2.2

/-- A subset `U : Set V` is symmetric for `(G, C)` if every permutation supported on `U` is a
bicolored automorphism of `G` and preserves `C`. -/
def IsSymmetricVertexSet {V β : Type*} {d : ℕ} (G : BicoloredGraph V β d)
    (C : Set (V → Fin d)) (U : Set V) : Prop :=
  ∀ π : Equiv.Perm V, (∀ v, v ∉ U → π v = v) →
    IsBicoloredAut G π ∧ (∀ c ∈ C, c ∘ π.symm ∈ C)

theorem isSymmetricVertexSet_def {V β : Type*} {d : ℕ} (G : BicoloredGraph V β d)
    (C : Set (V → Fin d)) (U : Set V) :
    IsSymmetricVertexSet G C U =
      (∀ π : Equiv.Perm V, (∀ v, v ∉ U → π v = v) →
        IsBicoloredAut G π ∧ (∀ c ∈ C, c ∘ π.symm ∈ C)) := by
  rfl

@[simp, grind =]
theorem isSymmetricVertexSet_iff {V β : Type*} {d : ℕ} {G : BicoloredGraph V β d}
    {C : Set (V → Fin d)} {U : Set V} :
    IsSymmetricVertexSet G C U ↔
      ∀ π : Equiv.Perm V, (∀ v, v ∉ U → π v = v) →
        IsBicoloredAut G π ∧ (∀ c ∈ C, c ∘ π.symm ∈ C) := by
  rfl

/-- `GraphSymmetryBreaking` (`mainPaper.tex:414`) on `TutteVar V β d G`:
`{ T_{u_{i+1}} → T_{u_i} }` along vertex list `U`. -/
def graphSymmetryBreakingConstraints {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) (U : List V) : HybridFormula (TutteVar V β d G) :=
  { c | ∃ (i : ℕ) (h : i + 1 < U.length),
    c = HybridConstraint.prop
      (PropositionalLogic.imp (.var (.inTutte U[i + 1])) (.var (.inTutte U[i]))) }

/-- `GraphSymmetryBreaking` (`mainPaper.tex:414`) on `TutteOptVar n G`. -/
def optGraphSymmetryBreakingConstraints {n : ℕ} {β : Type*} {d : ℕ}
    (G : BicoloredGraph (Fin n) β d) (U : List (Fin n)) : HybridFormula (TutteOptVar n G) :=
  { c | ∃ (i : ℕ) (h : i + 1 < U.length),
    c = HybridConstraint.prop
      (PropositionalLogic.imp (.var (.inTutte U[i + 1])) (.var (.inTutte U[i]))) }

private lemma exists_perm_prefix_of_nodup {V : Type*} [DecidableEq V]
    (U : List V) (hnd : U.Nodup) (S : Finset V) :
    ∃ π : Equiv.Perm V,
      (∀ v, v ∉ U → π v = v) ∧
      (∀ (i : ℕ) (h : i + 1 < U.length),
        U[i + 1] ∈ S.image π → U[i] ∈ S.image π) := by
  classical
  let k : ℕ := (S ∩ U.toFinset).card
  have hk_le : k ≤ U.length := by
    have hcard := Finset.card_le_card (Finset.inter_subset_right : S ∩ U.toFinset ⊆ U.toFinset)
    rwa [List.toFinset_card_of_nodup hnd] at hcard
  let P : Finset V := (U.take k).toFinset
  have hP_sub : P ⊆ U.toFinset := fun v hv ↦ by
    simp only [P, List.mem_toFinset] at hv ⊢
    exact List.mem_of_mem_take hv
  have hP_card : P.card = k := by
    rw [List.toFinset_card_of_nodup hnd.take, List.length_take_of_le hk_le]
  let A₁ : Finset V := S ∩ U.toFinset
  let A₂ : Finset V := U.toFinset \ A₁
  let B₁ : Finset V := P
  let B₂ : Finset V := U.toFinset \ P
  have hcard1 : A₁.card = B₁.card := hP_card.symm
  have hcard2 : A₂.card = B₂.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hP_sub, hP_card]
  let e₁ : A₁ ≃ B₁ := Finset.equivOfCardEq hcard1
  let e₂ : A₂ ≃ B₂ := Finset.equivOfCardEq hcard2
  let eU : U.toFinset ≃ U.toFinset :=
    { toFun := fun x ↦
        if h : x.1 ∈ A₁ then ⟨(e₁ ⟨x.1, h⟩).1, hP_sub (e₁ ⟨x.1, h⟩).2⟩
        else ⟨(e₂ ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, h⟩⟩).1,
          (Finset.mem_sdiff.mp (e₂ ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, h⟩⟩).2).1⟩
      invFun := fun y ↦
        if h : y.1 ∈ B₁ then ⟨(e₁.symm ⟨y.1, h⟩).1, (Finset.mem_inter.mp (e₁.symm ⟨y.1, h⟩).2).2⟩
        else ⟨(e₂.symm ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, h⟩⟩).1,
          (Finset.mem_sdiff.mp (e₂.symm ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, h⟩⟩).2).1⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        by_cases h : x ∈ A₁
        · have hb : (e₁ ⟨x, h⟩).1 ∈ B₁ := (e₁ ⟨x, h⟩).2
          simp [h, hb]
        · have hb : (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨hx, h⟩⟩).1 ∉ B₁ :=
            (Finset.mem_sdiff.mp (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨hx, h⟩⟩).2).2
          simp [h, hb]
      right_inv := fun ⟨y, hy⟩ ↦ by
        by_cases h : y ∈ B₁
        · have ha : (e₁.symm ⟨y, h⟩).1 ∈ A₁ := (e₁.symm ⟨y, h⟩).2
          simp [h, ha]
        · have ha : (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨hy, h⟩⟩).1 ∉ A₁ :=
            (Finset.mem_sdiff.mp (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨hy, h⟩⟩).2).2
          simp [h, ha] }
  let π : Equiv.Perm V :=
    { toFun := fun v ↦ if h : v ∈ U.toFinset then (eU ⟨v, h⟩).1 else v
      invFun := fun v ↦ if h : v ∈ U.toFinset then (eU.symm ⟨v, h⟩).1 else v
      left_inv := fun v ↦ by
        by_cases h : v ∈ U.toFinset
        · have hmem : (eU ⟨v, h⟩).1 ∈ U.toFinset := (eU ⟨v, h⟩).2
          simp only [h, ↓reduceDIte, hmem]
          exact congrArg Subtype.val (eU.left_inv ⟨v, h⟩)
        · simp [h]
      right_inv := fun v ↦ by
        by_cases h : v ∈ U.toFinset
        · have hmem : (eU.symm ⟨v, h⟩).1 ∈ U.toFinset := (eU.symm ⟨v, h⟩).2
          simp only [h, ↓reduceDIte, hmem]
          exact congrArg Subtype.val (eU.right_inv ⟨v, h⟩)
        · simp [h] }
  refine ⟨π, fun v hv ↦ ?_, fun i hi hmem ↦ ?_⟩
  · have hnot : v ∉ U.toFinset := by simpa [List.mem_toFinset] using hv
    simp only [π, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
  · have hmem_P : ∀ {w : V}, w ∈ U.toFinset → (w ∈ S.image π ↔ w ∈ P) := fun {w} hw ↦ by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hxS, rfl⟩
        have hxU : x ∈ U.toFinset := by
          by_contra hxnot
          have hxfix : π x = x := by simp only [π, Equiv.coe_fn_mk, hxnot, ↓reduceDIte]
          rw [hxfix] at hw
          exact hxnot hw
        have hxA : x ∈ A₁ := Finset.mem_inter.mpr ⟨hxS, hxU⟩
        simp only [π, Equiv.coe_fn_mk, hxU, ↓reduceDIte, eU, hxA]
        exact (e₁ ⟨x, hxA⟩).2
      · intro hwP
        let x := (e₁.symm ⟨w, hwP⟩).1
        have hxA : x ∈ A₁ := (e₁.symm ⟨w, hwP⟩).2
        have hxS : x ∈ S := (Finset.mem_inter.mp hxA).1
        have hxU : x ∈ U.toFinset := (Finset.mem_inter.mp hxA).2
        refine ⟨x, hxS, ?_⟩
        simp only [π, Equiv.coe_fn_mk, hxU, ↓reduceDIte, eU, hxA, x]
        exact congrArg Subtype.val (e₁.apply_symm_apply ⟨w, hwP⟩)
    have hi1_U : U[i + 1] ∈ U.toFinset := List.mem_toFinset.mpr (List.getElem_mem hi)
    have hi_U : U[i] ∈ U.toFinset := List.mem_toFinset.mpr (List.getElem_mem (by omega))
    have hP1 := (hmem_P hi1_U).mp hmem
    simp only [P, List.mem_toFinset] at hP1
    have hidx1 : i + 1 < k := by
      rw [List.mem_iff_getElem] at hP1
      obtain ⟨j, hjlen, hjval⟩ := hP1
      have hjk : j < k := lt_of_lt_of_le hjlen (List.length_take_le k U)
      rw [List.getElem_take] at hjval
      have heq : j = i + 1 := (hnd.getElem_inj_iff).mp hjval
      omega
    have hidx : i < k := by omega
    rw [hmem_P hi_U]
    simp only [P, List.mem_toFinset]
    have htake : i < (U.take k).length := by rw [List.length_take_of_le hk_le]; exact hidx
    simpa [List.getElem_take] using List.getElem_mem htake

/-! ### 2. Equisatisfiability with `GraphSymmetryBreaking` -/

private lemma tutteEncoding_satisfies_of_tutteSet {V β : Type*} [Fintype V] {d : ℕ}
    (G : BicoloredGraph V β d) {C : Set (V → Fin d)} {legalF : HybridFormula (V × Fin d)}
    (hrep : RepresentsLegalColorings C legalF) (c : V → Fin d) (hcC : c ∈ C)
    (S : Finset V) (hS_tutte :
      S.card < oddComponentsCount (G.inducedColorGraph c).toGraph
        (G.inducedColorGraph c).vertexSet_eq_univ S) :
    ∃ σ : TutteVar V β d G → Bool,
      SatisfiesFormula σ (tutteEncoding G legalF) ∧
      (∀ v : V, σ (.inTutte v) = true ↔ v ∈ S) := by
  classical
  rw [representsLegalColorings_iff] at hrep
  let Gc := (G.inducedColorGraph c).toGraph
  let hV : V(Gc) = Set.univ := (G.inducedColorGraph c).vertexSet_eq_univ
  let _ : Gc.Loopless := (G.inducedColorGraph c).loopless
  obtain ⟨m, A, hdisjS, hpair, hcov, hconn, hno⟩ := exists_components_deleteVerts Gc hV S
  have hrep_j : ∀ j : Fin m, ∃ v : V, v ∈ A j := fun j ↦ by
    obtain ⟨x⟩ := (hconn j).nonempty
    have hxA : x.1.1 ∈ A j := by
      simpa [Finset.mem_coe, Finset.mem_map, Subtype.ext_iff, vertexSetEmb_apply] using x.2
    exact ⟨x.1.1, hxA⟩
  let rep : Fin m → V := fun j ↦ (hrep_j j).choose
  have hrep_mem : ∀ j : Fin m, rep j ∈ A j := fun j ↦ (hrep_j j).choose_spec
  have hrep_inj : Function.Injective rep := fun j₁ j₂ heq ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (hpair hne) (hrep_mem j₁) (heq ▸ hrep_mem j₂)
  let σ : TutteVar V β d G → Bool
    | .vc v i => decide (c v = i)
    | .inTutte v => decide (v ∈ S)
    | .remEdge e =>
        decide (∀ u v : V, G.toGraph.IsLink e.1 u v →
          u ∉ S ∧ v ∉ S ∧ G.endpointColor e.1 u = c u ∧ G.endpointColor e.1 v = c v)
    | .cc v i => decide (∃ j : Fin m, rep j = i ∧ v ∈ A j)
    | .oddComp i => decide (∃ j : Fin m, rep j = i ∧ Odd (A j).card)
  refine ⟨σ, ?_, fun v ↦ by simp [σ]⟩
  rw [tutteEncoding_def]
  simp only [satisfiesFormula_union]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [satisfiesFormula_map, satisfiesFormula_validColoringFormula_iff]
    exact ⟨c, fun _ _ ↦ rfl⟩
  · rw [satisfiesFormula_map]
    exact (hrep _ c fun _ _ ↦ rfl).mpr hcC
  · rw [satisfiesFormula_iff, remainingEdgesConstraints_def]
    rintro k ⟨e, u, v, hlink, rfl⟩
    simp only [HybridConstraint.satisfies_prop, eval_iff, eval_var, eval_and, eval_neg,
      beq_iff_eq]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', σ, decide_eq_true_eq,
      decide_eq_false_iff_not]
    constructor
    · intro hall
      obtain ⟨huS, hvS, hcu, hcv⟩ := hall u v hlink
      exact ⟨huS, hvS, hcu.symm, hcv.symm⟩
    · rintro ⟨huS, hvS, hcu, hcv⟩ x y hxy
      rcases Graph.IsLink.eq_and_eq_or_eq_and_eq hlink hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨huS, hvS, hcu.symm, hcv.symm⟩
      · exact ⟨hvS, huS, hcv.symm, hcu.symm⟩
  · rw [satisfiesFormula_iff, connectedComponentConstraints_def]
    rintro k ⟨e, u, v, hlink, rfl⟩
    simp only [HybridConstraint.satisfies_prop, eval_imp, eval_var, Bool.or_eq_true,
      Bool.not_eq_true']
    by_cases hrem : σ (.remEdge e) = true
    · right
      rw [eval_conjList_eq_true_iff]
      rintro _ hmem
      rw [List.mem_map] at hmem
      obtain ⟨i, _, rfl⟩ := hmem
      simp only [eval_iff, eval_var, beq_iff_eq]
      obtain ⟨huS, hvS, hcu, hcv⟩ := of_decide_eq_true hrem u v hlink
      rcases hcov u with h | ⟨j₁, hj₁⟩; · exact (huS h).elim
      rcases hcov v with h | ⟨j₂, hj₂⟩; · exact (hvS h).elim
      have hj12 : j₁ = j₂ := by
        by_contra hne
        have hadj : Gc.Adj u v :=
          ⟨e.1, (G.inducedColorGraph_isLink_iff c).mpr ⟨hlink, hcu, hcv⟩⟩
        exact hno hne hj₁ hj₂ hadj
      subst hj12
      apply Bool.eq_iff_iff.mpr
      simp only [σ, decide_eq_true_eq]
      constructor
      · rintro ⟨j, hji, hvj⟩
        have heq : j = j₁ := by
          by_contra hne; exact Finset.disjoint_left.mp (hpair hne) hvj hj₂
        exact ⟨j₁, heq ▸ hji, hj₁⟩
      · rintro ⟨j, hji, huj⟩
        have heq : j = j₁ := by
          by_contra hne; exact Finset.disjoint_left.mp (hpair hne) huj hj₁
        exact ⟨j₁, heq ▸ hji, hj₂⟩
    · left; exact Bool.eq_false_iff.mpr hrem
  · rw [satisfiesFormula_iff, validComponentConstraints_def]
    rintro k ⟨v, rfl⟩
    simp only [HybridConstraint.satisfies_exactK, List.filter_append, List.length_append,
      List.filter_map, List.length_map, Function.comp_def, List.filter_cons, List.filter_nil]
    rw [length_filter_univ_toList (fun i ↦ σ (.cc v i))]
    rcases hcov v with hvS | ⟨j₀, hj₀⟩
    · have hemp : (Finset.univ.filter fun i : V ↦ σ (.cc v i) = true) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ, decide_eq_true_eq] at hi
        obtain ⟨j, _, hvj⟩ := hi
        exact Finset.disjoint_left.mp (hdisjS j) hvS hvj
      rw [hemp, Finset.card_empty]
      simp [σ, hvS]
    · have hvS : v ∉ S := fun hS ↦ Finset.disjoint_left.mp (hdisjS j₀) hS hj₀
      have hsing : (Finset.univ.filter fun i : V ↦ σ (.cc v i) = true) = {rep j₀} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, σ,
          decide_eq_true_eq]
        constructor
        · rintro ⟨j, rfl, hvj⟩
          have heq : j = j₀ := by
            by_contra hne; exact Finset.disjoint_left.mp (hpair hne) hvj hj₀
          exact congrArg rep heq
        · rintro rfl; exact ⟨j₀, rfl, hj₀⟩
      rw [hsing, Finset.card_singleton]
      simp [σ, hvS]
  · rw [satisfiesFormula_iff, oddConstraints_def]
    rintro k ⟨i, rfl⟩
    simp only [HybridConstraint.satisfies_iffXor, List.filter_map, List.length_map,
      Function.comp_def]
    rw [length_filter_univ_toList (fun v ↦ σ (.cc v i))]
    by_cases hi : ∃ j : Fin m, rep j = i
    · obtain ⟨j, rfl⟩ := hi
      have hset : (Finset.univ.filter fun v : V ↦ σ (.cc v (rep j)) = true) = A j := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ, decide_eq_true_eq]
        exact ⟨fun ⟨j', hj', hvj'⟩ ↦ hrep_inj hj' ▸ hvj', fun hv ↦ ⟨j, rfl, hv⟩⟩
      rw [hset]
      simp only [σ, decide_eq_true_eq]
      exact ⟨fun ⟨j', hj', hoddj⟩ ↦ hrep_inj hj' ▸ hoddj, fun hoddj ↦ ⟨j, rfl, hoddj⟩⟩
    · have hemp : (Finset.univ.filter fun v : V ↦ σ (.cc v i) = true) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ, decide_eq_true_eq] at hv
        exact hi ⟨hv.choose, hv.choose_spec.1⟩
      rw [hemp, Finset.card_empty]
      simp only [σ, decide_eq_true_eq, Nat.not_odd_zero, iff_false]
      rintro ⟨j, hj, _⟩; exact hi ⟨j, hj⟩
  · rw [satisfies_tutteCondition_iff]
    have hS_eq : (Finset.univ.filter fun v : V ↦ σ (.inTutte v) = true) = S := by
      ext v; simp [σ]
    have hodd_card : (Finset.univ.filter fun i : V ↦ σ (.oddComp i) = true).card =
        (Finset.univ.filter fun j : Fin m ↦ Odd (A j).card).card := by
      let oddJ : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ Odd (A j).card
      let oddI : Finset V := Finset.univ.filter fun i : V ↦ σ (.oddComp i) = true
      have himg : oddJ.image rep = oddI := by
        ext i
        simp only [oddI, oddJ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          σ, decide_eq_true_eq]
        exact ⟨fun ⟨j, hj, hij⟩ ↦ ⟨j, hij, hj⟩, fun ⟨j, hij, hj⟩ ↦ ⟨j, hj, hij⟩⟩
      change oddI.card = oddJ.card
      rw [← himg, Finset.card_image_of_injective _ hrep_inj]
    have hcount := oddComponentsCount_eq_card_filter_odd_of_components Gc hV hdisjS hpair hcov
      hconn (fun i j hij u hu v hv hadj ↦ hno hij hu hv hadj)
    rw [hS_eq, hodd_card, ← hcount]
    exact hS_tutte

/-- Equisatisfiability of `tutteEncoding G legalF ∪ graphSymmetryBreakingConstraints G U` with
`¬ G.SatisfiesForallPMVC C` whenever `U` is a duplicate-free list forming a symmetric vertex
set for `(G, C)`. -/
theorem tutteEncoding_gs_isSatisfiable_iff_not_forallPMVC {V β : Type*} [Fintype V] {d : ℕ}
    (G : BicoloredGraph V β d) {C : Set (V → Fin d)} {legalF : HybridFormula (V × Fin d)}
    (hrep : RepresentsLegalColorings C legalF)
    (U : List V) (hnd : U.Nodup) (hsym : IsSymmetricVertexSet G C {v | v ∈ U}) :
    IsSatisfiableFormula (tutteEncoding G legalF ∪ graphSymmetryBreakingConstraints G U) ↔
      ¬ G.SatisfiesForallPMVC C := by
  classical
  constructor
  · rw [isSatisfiableFormula_iff]
    rintro ⟨σ, hσ⟩
    rw [satisfiesFormula_union] at hσ
    exact (tutteEncoding_isSatisfiable_iff_not_forallPMVC G hrep).mp
      (isSatisfiableFormula_iff.mpr ⟨σ, hσ.1⟩)
  · intro hnot
    rw [BicoloredGraph.satisfiesForallPMVC_iff] at hnot
    push Not at hnot
    obtain ⟨c, hcC, hno_col⟩ := hnot
    let Gc := (G.inducedColorGraph c).toGraph
    let hV : V(Gc) = Set.univ := (G.inducedColorGraph c).vertexSet_eq_univ
    let _ : Gc.Loopless := (G.inducedColorGraph c).loopless
    have hno_pm : ¬ ∃ M : Set E(Gc), Gc.IsPerfectMatching M := by
      rwa [← G.hasPerfectMatchingWithColoring_iff_inducedColorGraph c]
    rw [not_exists_isPerfectMatching_iff_exists_tutteSet Gc hV] at hno_pm
    obtain ⟨S, hS_tutte⟩ := hno_pm
    obtain ⟨π, hfix, hpref⟩ := exists_perm_prefix_of_nodup U hnd S
    obtain ⟨hπ_aut, hπ_C⟩ := hsym π hfix
    let c' : V → Fin d := c ∘ π.symm
    have hc'C : c' ∈ C := hπ_C c hcC
    let S' : Finset V := S.image π
    have hS'_card : S'.card = S.card := Finset.card_image_of_injective S π.injective
    let Gc' := (G.inducedColorGraph c').toGraph
    let hV' : V(Gc') = Set.univ := (G.inducedColorGraph c').vertexSet_eq_univ
    let φ := inducedColorGraphIsoOfAut G hπ_aut c
    have hmap : (S.map (vertexSetEmb Gc hV)).map φ.toEquiv.toEmbedding =
        S'.map (vertexSetEmb Gc' hV') := by
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      constructor
      · rintro ⟨x, ⟨v, hvS, rfl⟩, rfl⟩
        refine ⟨π v, Finset.mem_image_of_mem π hvS, Subtype.ext ?_⟩
        simp [φ, inducedColorGraphIsoOfAut, vertexSetEmb_apply]
      · rintro ⟨w, hwS', rfl⟩
        obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hwS'
        refine ⟨vertexSetEmb Gc hV v, ⟨v, hvS, rfl⟩, Subtype.ext ?_⟩
        simp [φ, inducedColorGraphIsoOfAut, vertexSetEmb_apply]
    have hodd_eq : oddComponentsCount Gc hV S = oddComponentsCount Gc' hV' S' :=
      oddComponentsCount_congr hV hV' φ S S' hmap
    have hS'_tutte : S'.card < oddComponentsCount Gc' hV' S' := by
      rw [hS'_card, ← hodd_eq]; exact hS_tutte
    obtain ⟨σ, hσ, hσT⟩ := tutteEncoding_satisfies_of_tutteSet G hrep c' hc'C S' hS'_tutte
    rw [isSatisfiableFormula_iff]
    refine ⟨σ, (satisfiesFormula_union _ _ _).mpr ⟨hσ, ?_⟩⟩
    rw [satisfiesFormula_iff]
    rintro k ⟨i, hi, rfl⟩
    simp only [HybridConstraint.satisfies_prop, eval_imp, eval_var, Bool.or_eq_true,
      Bool.not_eq_true']
    by_cases hmem : U[i + 1] ∈ S'
    · right; rw [hσT]; exact hpref i hi hmem
    · left; exact Bool.eq_false_iff.mpr (mt (hσT _).mp hmem)

/-- Joint equisatisfiability of `TutteEncoding + Opt + GS` (`mainPaper.tex:438`) with
`¬ G.SatisfiesForallPMVC C`. -/
theorem tutteOptEncoding_gs_isSatisfiable_iff_not_forallPMVC {n : ℕ} {β : Type*} {d : ℕ}
    (G : BicoloredGraph (Fin n) β d) {C : Set (Fin n → Fin d)}
    {legalF : HybridFormula (Fin n × Fin d)} (hrep : RepresentsLegalColorings C legalF)
    (U : List (Fin n)) (hnd : U.Nodup) (hsym : IsSymmetricVertexSet G C {v | v ∈ U}) :
    IsSatisfiableFormula (tutteOptEncoding G legalF ∪ optGraphSymmetryBreakingConstraints G U) ↔
      ¬ G.SatisfiesForallPMVC C := by
  classical
  constructor
  · rw [isSatisfiableFormula_iff]
    rintro ⟨τ, hτ⟩
    rw [satisfiesFormula_union] at hτ
    exact (tutteOptEncoding_isSatisfiable_iff_not_forallPMVC G hrep).mp
      (isSatisfiableFormula_iff.mpr ⟨τ, hτ.1⟩)
  · intro hnot
    rw [BicoloredGraph.satisfiesForallPMVC_iff] at hnot
    push Not at hnot
    obtain ⟨c, hcC, hno_col⟩ := hnot
    let Gc := (G.inducedColorGraph c).toGraph
    let hV : V(Gc) = Set.univ := (G.inducedColorGraph c).vertexSet_eq_univ
    let _ : Gc.Loopless := (G.inducedColorGraph c).loopless
    have hno_pm : ¬ ∃ M : Set E(Gc), Gc.IsPerfectMatching M := by
      rwa [← G.hasPerfectMatchingWithColoring_iff_inducedColorGraph c]
    rw [not_exists_isPerfectMatching_iff_exists_tutteSet Gc hV] at hno_pm
    obtain ⟨S, hS_tutte⟩ := hno_pm
    obtain ⟨π, hfix, hpref⟩ := exists_perm_prefix_of_nodup U hnd S
    obtain ⟨hπ_aut, hπ_C⟩ := hsym π hfix
    let c' : Fin n → Fin d := c ∘ π.symm
    have hc'C : c' ∈ C := hπ_C c hcC
    let S' : Finset (Fin n) := S.image π
    have hS'_card : S'.card = S.card := Finset.card_image_of_injective S π.injective
    let Gc' := (G.inducedColorGraph c').toGraph
    let hV' : V(Gc') = Set.univ := (G.inducedColorGraph c').vertexSet_eq_univ
    let φ := inducedColorGraphIsoOfAut G hπ_aut c
    have hmap : (S.map (vertexSetEmb Gc hV)).map φ.toEquiv.toEmbedding =
        S'.map (vertexSetEmb Gc' hV') := by
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      constructor
      · rintro ⟨x, ⟨v, hvS, rfl⟩, rfl⟩
        refine ⟨π v, Finset.mem_image_of_mem π hvS, Subtype.ext ?_⟩
        simp [φ, inducedColorGraphIsoOfAut, vertexSetEmb_apply]
      · rintro ⟨w, hwS', rfl⟩
        obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hwS'
        refine ⟨vertexSetEmb Gc hV v, ⟨v, hvS, rfl⟩, Subtype.ext ?_⟩
        simp [φ, inducedColorGraphIsoOfAut, vertexSetEmb_apply]
    have hodd_eq : oddComponentsCount Gc hV S = oddComponentsCount Gc' hV' S' :=
      oddComponentsCount_congr hV hV' φ S S' hmap
    have hS'_tutte : S'.card < oddComponentsCount Gc' hV' S' := by
      rw [hS'_card, ← hodd_eq]; exact hS_tutte
    obtain ⟨τ, hτ, hτT⟩ := tutteOptEncoding_satisfies_of_tutteSet G hrep c' hc'C S' hS'_tutte
    rw [isSatisfiableFormula_iff]
    refine ⟨τ, (satisfiesFormula_union _ _ _).mpr ⟨hτ, ?_⟩⟩
    rw [satisfiesFormula_iff]
    rintro k ⟨i, hi, rfl⟩
    simp only [HybridConstraint.satisfies_prop, eval_imp, eval_var, Bool.or_eq_true,
      Bool.not_eq_true']
    by_cases hmem : U[i + 1] ∈ S'
    · right; rw [hτT]; exact hpref i hi hmem
    · left; exact Bool.eq_false_iff.mpr (mt (hτT _).mp hmem)

end Papers.arxiv_2301_09833
