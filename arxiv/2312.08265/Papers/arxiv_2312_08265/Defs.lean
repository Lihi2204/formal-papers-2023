module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Quentin Dubroff, Benjamin Gunby, Bhargav Narayanan, and Sam Spiro, "Clique Supersaturation",
arXiv:2312.08265 (2023), https://arxiv.org/abs/2312.08265, published in SIAM J. Discrete Math.
(2025), DOI https://doi.org/10.1137/24m1642172. Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Core Definitions and Conjectures for Clique Supersaturation (`arXiv:2312.08265`)

This module introduces the foundational graph invariants, structural predicates, parameters, and
open conjecture statements used in the formalization of Dubroff–Gunby–Narayanan–Spiro, *Clique
Supersaturation* (`Temp_Clique_Supersaturation.tex`,
`arXiv:2312.08265`, SIAM J. Discrete Math. 2025), all isolated inside `namespace
Papers.arxiv_2312_08265`:

1. **Clique counts (`cliqueCount`)**: the unlabelled `r`-clique count
   `G.copyCount (⊤ : SimpleGraph (Fin r))`, proved equal to `#(G.cliqueFinset r)`, bounded above
   by `(Fintype.card V).choose r`, evaluated on `⊤`, `⊥`, `0`, `1`, and `2`, bounded above by
   `G.copyCount F` for any `r`-vertex graph `F`, and shown monotone and isomorphism-invariant.
2. **`2`-balanced graphs (`IsTwoBalanced`)**: graphs `F` maximizing
   `(e(J) - 1) / (v(J) - 2)` over all subgraphs `J` with at least `3` vertices, with equivalence
   to induced subgraphs, absence of isolated vertices when `2 ≤ e(F)`, degree-sum bounds
   `v(F) ≤ 2 * e(F)` (strict if some vertex has degree at least `2`), and `2`-balancedness of
   `K_{2, t}` for `1 ≤ t`.
3. **Supersaturation exponent parameter (`betaParam`)**: the parameter
   `β_r(F) = (v(F) - 2) / ((r - 2)(e(F) - 1) + (v(F) - 2))` governing the random-clique upper
   bound, with positivity, `< 1` bound, and exact evaluation on `K_{2, t}`.
4. **Canonical open conjectures**: `ErdosSimonovitsSupersatConjecture`,
   `C4CliqueSupersatConjecture`, `KstCliqueSupersatConjecture`, and `K3tCliqueSupersatConjecture`,
   together with the specialization `kstCliqueSupersatConjecture_implies_k3t`.
5. **Concrete witnesses**: `K_{2, 3}` is `2`-balanced, while `K₃` plus an isolated vertex on
   `Fin 4` is not `2`-balanced.

## Main declarations

- Clique counts: `cliqueCount`, `cliqueCount_def`, `cliqueCount_eq_card_cliqueFinset`,
  `cliqueCount_le_choose`, `cliqueCount_top_eq_choose`, `cliqueCount_top`, `cliqueCount_mono`,
  `cliqueCount_iso_congr`, `cliqueCount_zero`, `cliqueCount_one`, `cliqueCount_bot`,
  `cliqueCount_eq_zero`, `cliqueCount_pos`, `cliqueCount_eq_zero_of_card_lt`,
  `cliqueCount_two_eq_card_edgeFinset`, `cliqueCount_le_copyCount_of_card_eq`.
- `2`-balanced graphs: `IsTwoBalanced`, `isTwoBalanced_def`, `isTwoBalanced_iff`,
  `isTwoBalanced_iff_forall_induce`, `isTwoBalanced_iso_congr`, `IsTwoBalanced.le_of_subgraph`,
  `IsTwoBalanced.le_of_induce`, `IsTwoBalanced.no_isolated_of_two_le_edges`,
  `IsTwoBalanced.card_le_two_mul_edges`,
  `IsTwoBalanced.card_lt_two_mul_edges_of_two_le_degree`,
  `isTwoBalanced_completeBipartiteGraph`.
- Exponent parameter: `betaParam`, `betaParam_def`, `betaParam_iso_congr`, `betaParam_pos`,
  `betaParam_lt_one`, `betaParam_completeBipartiteGraph_two`.
- Open conjectures: `ErdosSimonovitsSupersatConjecture`, `erdosSimonovitsSupersatConjecture_def`,
  `C4CliqueSupersatConjecture`, `c4CliqueSupersatConjecture_def`, `KstCliqueSupersatConjecture`,
  `kstCliqueSupersatConjecture_def`, `K3tCliqueSupersatConjecture`,
  `k3tCliqueSupersatConjecture_def`, `kstCliqueSupersatConjecture_implies_k3t`.
- Concrete witnesses: `isTwoBalanced_completeBipartiteGraph_two_three`, `triangleAddIsolated`,
  `triangleAddIsolated_adj`, `not_isTwoBalanced_triangle_add_isolated`.

## Source correspondence

Corresponds to `Temp_Clique_Supersaturation.tex`:

- Lines 153–155 (`\N(F, G)`): `SimpleGraph.copyCount` and `cliqueCount` (`F = K_r`).
- Lines 166–169: `ErdosSimonovitsSupersatConjecture`,
  `erdosSimonovitsSupersatConjecture_def`.
- Line 187 (`2`-balanced definition in Subsection 1.1): `IsTwoBalanced`, `isTwoBalanced_def`,
  `isTwoBalanced_iff`, `isTwoBalanced_iff_forall_induce`, `IsTwoBalanced.le_of_subgraph`,
  `IsTwoBalanced.le_of_induce`.
- Lines 193 and 199 (`\fff` in `\label{thm:randomCliques}` and `K_{2, t}` example):
  `betaParam`, `betaParam_def`, `betaParam_pos`, `isTwoBalanced_completeBipartiteGraph`,
  `betaParam_completeBipartiteGraph_two`.
- Lines 478–479 (proof of `\label{thm:randomCliques}`):
  `IsTwoBalanced.no_isolated_of_two_le_edges`, `IsTwoBalanced.card_le_two_mul_edges`,
  `IsTwoBalanced.card_lt_two_mul_edges_of_two_le_degree`.
- Lines 594–597: `C4CliqueSupersatConjecture`,
  `c4CliqueSupersatConjecture_def`.
- Lines 633–636: `KstCliqueSupersatConjecture`,
  `kstCliqueSupersatConjecture_def`.
- Lines 639–643 (`\label{conj:K3t}` and observation): `K3tCliqueSupersatConjecture`,
  `k3tCliqueSupersatConjecture_def`, `kstCliqueSupersatConjecture_implies_k3t`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_08265

open Filter Finset SimpleGraph
open scoped Topology Asymptotics

/-! ### Private Cardinality Helpers -/

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = #G.edgeFinset := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma ncard_edgeSet_le_of_copy {V W : Type*} [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (f : Copy H G) : H.edgeSet.ncard ≤ G.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f.mapEdgeSet f.mapEdgeSet.injective

private lemma iso_ncard_edgeSet_eq {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard :=
  le_antisymm (ncard_edgeSet_le_of_copy e.toCopy) (ncard_edgeSet_le_of_copy e.symm.toCopy)

private lemma ncard_edgeSet_le_card_choose_two {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ (Nat.card V).choose 2 := by
  have := Fintype.ofFinite V
  classical
  rw [ncard_edgeSet_eq_card_edgeFinset, Nat.card_eq_fintype_card]
  exact G.card_edgeFinset_le_card_choose_two

private lemma ncard_edgeSet_completeBipartiteGraph {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] :
    (completeBipartiteGraph V₁ V₂).edgeSet.ncard = Nat.card V₁ * Nat.card V₂ := by
  rw [Set.ncard_def, encard_edgeSet_completeBipartiteGraph, ENat.card_eq_coe_natCard,
    ENat.card_eq_coe_natCard, ← Nat.cast_mul, ENat.toNat_natCast]

/-! ### 1. Unlabelled Clique Counts -/

section CliqueCount

/-- The number of unlabelled copies of `K_r` in a finite simple graph `G`. -/
noncomputable def cliqueCount {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) : ℕ :=
  G.copyCount (⊤ : SimpleGraph (Fin r))

/-- Definitional unfolding of `cliqueCount`. -/
lemma cliqueCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    cliqueCount G r = G.copyCount (⊤ : SimpleGraph (Fin r)) := rfl

/-- The number of unlabelled `r`-cliques in `G` equals the cardinality of `G.cliqueFinset r`. -/
theorem cliqueCount_eq_card_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    cliqueCount G r = #(G.cliqueFinset r) := by
  have haut : Nat.card ((⊤ : SimpleGraph (Fin r)) ≃g (⊤ : SimpleGraph (Fin r))) = r.factorial := by
    let e : ((⊤ : SimpleGraph (Fin r)) ≃g (⊤ : SimpleGraph (Fin r))) ≃ Equiv.Perm (Fin r) :=
      { toFun := fun σ ↦ σ.toEquiv
        invFun := fun σ ↦ ⟨σ, fun {a b} ↦ by simp [σ.injective.eq_iff]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hlab := labelledCopyCount_top (V := Fin r) G
  rw [Fintype.card_fin] at hlab
  have horb := labelledCopyCount_eq_card_iso_mul_copyCount G (⊤ : SimpleGraph (Fin r))
  rw [haut, hlab] at horb
  exact Nat.mul_left_cancel (Nat.factorial_pos r) horb.symm

/-- A finite simple graph on `V` has at most `(Fintype.card V).choose r` cliques of size `r`. -/
theorem cliqueCount_le_choose {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    cliqueCount G r ≤ (Fintype.card V).choose r := by
  classical
  rw [cliqueCount_eq_card_cliqueFinset]
  exact G.card_cliqueFinset_le

/-- The complete graph on `V` has `(Fintype.card V).choose r` cliques of size `r`. -/
theorem cliqueCount_top_eq_choose {V : Type*} [Fintype V] (r : ℕ) :
    cliqueCount (⊤ : SimpleGraph V) r = (Fintype.card V).choose r := by
  classical
  rw [cliqueCount_eq_card_cliqueFinset]
  have hfin : (⊤ : SimpleGraph V).cliqueFinset r = Finset.univ.powersetCard r := by
    ext s
    simp [mem_cliqueFinset_iff, isNClique_iff]
  rw [hfin, Finset.card_powersetCard, Finset.card_univ]

/-- The complete graph on `Fin n` has `n.choose r` cliques of size `r`. -/
@[simp]
theorem cliqueCount_top (n r : ℕ) :
    cliqueCount (⊤ : SimpleGraph (Fin n)) r = n.choose r := by
  simpa only [Fintype.card_fin] using cliqueCount_top_eq_choose (V := Fin n) r

/-- Monotonicity of `cliqueCount` with respect to the subgraph order. -/
@[gcongr]
theorem cliqueCount_mono {V : Type*} [Fintype V] {H G : SimpleGraph V} (h : H ≤ G) (r : ℕ) :
    cliqueCount H r ≤ cliqueCount G r := by
  classical
  rw [cliqueCount_eq_card_cliqueFinset, cliqueCount_eq_card_cliqueFinset]
  exact Finset.card_le_card (cliqueFinset_mono (G := H) G h)

/-- Isomorphic finite simple graphs have the same `r`-clique count. -/
theorem cliqueCount_iso_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (r : ℕ) :
    cliqueCount G₁ r = cliqueCount G₂ r := by
  rw [cliqueCount_def, cliqueCount_def]
  exact copyCount_iso_congr e .refl

/-- A finite simple graph has `0`-clique count equal to `1`. -/
@[simp]
theorem cliqueCount_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    cliqueCount G 0 = 1 := by
  rw [cliqueCount_def, copyCount_of_isEmpty]

/-- A finite simple graph has `1`-clique count equal to `Fintype.card V`. -/
@[simp]
theorem cliqueCount_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    cliqueCount G 1 = Fintype.card V := by
  classical
  rw [cliqueCount_eq_card_cliqueFinset]
  have h1 : G.cliqueFinset 1 = Finset.univ.image singleton := by
    ext s
    simp [mem_cliqueFinset_iff, isNClique_one, eq_comm]
  rw [h1, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]

/-- The edgeless graph has zero `r`-cliques whenever `2 ≤ r`. -/
@[simp]
theorem cliqueCount_bot {V : Type*} [Fintype V] {r : ℕ} (hr : 2 ≤ r) :
    cliqueCount (⊥ : SimpleGraph V) r = 0 := by
  classical
  rw [cliqueCount_eq_card_cliqueFinset, cliqueFinset_eq_empty_iff.mpr (cliqueFree_bot hr),
    Finset.card_empty]

/-- `cliqueCount G r = 0` if and only if `G` is `r`-clique-free. -/
@[simp]
theorem cliqueCount_eq_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    cliqueCount G r = 0 ↔ G.CliqueFree r := by
  rw [cliqueCount_def, copyCount_eq_zero, cliqueFree_iff_free_top_fin]

/-- `0 < cliqueCount G r` if and only if `G` contains a copy of `K_r`. -/
@[simp]
theorem cliqueCount_pos {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    0 < cliqueCount G r ↔ (⊤ : SimpleGraph (Fin r)) ⊑ G := by
  rw [cliqueCount_def, copyCount_pos]

/-- If `Fintype.card V < r`, then `G` has `0` cliques of size `r`. -/
theorem cliqueCount_eq_zero_of_card_lt {V : Type*} [Fintype V] (G : SimpleGraph V) {r : ℕ}
    (h : Fintype.card V < r) : cliqueCount G r = 0 := by
  rw [cliqueCount_eq_zero]
  exact cliqueFree_of_card_lt h

/-- The `2`-clique count of a finite simple graph equals the cardinality of its edge finset. -/
theorem cliqueCount_two_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : cliqueCount G 2 = #G.edgeFinset := by
  rw [cliqueCount_def]
  exact copyCount_top_fin_two G

/-- Every `s`-clique in `G` contains at least one spanning copy of any `s`-vertex graph `F`, so
`cliqueCount G s ≤ G.copyCount F`. -/
theorem cliqueCount_le_copyCount_of_card_eq {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (F : SimpleGraph W) {s : ℕ} (hs : Fintype.card W = s) :
    cliqueCount G s ≤ G.copyCount F := by
  classical
  let eW : W ≃ Fin s := Fintype.equivFinOfCardEq hs
  let spanHom : F →g (⊤ : SimpleGraph (Fin s)) :=
    ⟨eW, fun {a b} hab ↦ by
      rw [top_adj]
      exact fun h ↦ F.loopless.irrefl a (eW.injective h ▸ hab)⟩
  let spanCopy : Copy F (⊤ : SimpleGraph (Fin s)) := ⟨spanHom, eW.injective⟩
  let T_K := {H : G.Subgraph // Nonempty ((⊤ : SimpleGraph (Fin s)) ≃g H.coe)}
  let T_F := {H : G.Subgraph // Nonempty (F ≃g H.coe)}
  let mapSub : T_K → T_F := fun K ↦
    let φ : (⊤ : SimpleGraph (Fin s)) ≃g K.1.coe := K.2.some
    let f : Copy F G := K.1.coeCopy.comp (φ.toCopy.comp spanCopy)
    ⟨f.toSubgraph, ⟨f.isoToSubgraph⟩⟩
  have hinj : Function.Injective mapSub := by
    intro K₁ K₂ heq
    have hsub : (mapSub K₁).1 = (mapSub K₂).1 := congrArg Subtype.val heq
    have hverts : K₁.1.verts = K₂.1.verts := by
      have hv := congrArg Subgraph.verts hsub
      have himg (K : T_K) : (mapSub K).1.verts = K.1.verts := by
        ext v
        simp only [mapSub, Copy.toSubgraph, Subgraph.map_verts, Set.mem_image]
        constructor
        · rintro ⟨w, _, rfl⟩; exact (K.2.some (spanCopy w)).2
        · intro hvK
          obtain ⟨i, hi⟩ := K.2.some.surjective ⟨v, hvK⟩
          refine ⟨eW.symm i, Set.mem_univ _, ?_⟩
          have hsp : spanCopy (eW.symm i) = i := eW.apply_symm_apply i
          change ((K.2.some (spanCopy (eW.symm i)) : V)) = v
          rw [hsp, hi]
      rwa [himg K₁, himg K₂] at hv
    apply Subtype.ext
    ext u v
    · exact Set.ext_iff.mp hverts u
    · constructor
      · intro hadj
        have hu : u ∈ K₁.1.verts := K₁.1.edge_vert hadj
        have hv : v ∈ K₁.1.verts := K₁.1.edge_vert hadj.symm
        have hu2 : u ∈ K₂.1.verts := hverts ▸ hu
        have hv2 : v ∈ K₂.1.verts := hverts ▸ hv
        have htop : (⊤ : SimpleGraph (Fin s)).Adj (K₂.2.some.symm ⟨u, hu2⟩)
            (K₂.2.some.symm ⟨v, hv2⟩) := by
          rw [top_adj]
          intro h
          have huv : u = v := congrArg Subtype.val (K₂.2.some.symm.injective h)
          exact K₁.1.loopless.irrefl u (huv ▸ hadj)
        have h2 := K₂.2.some.map_rel_iff.mpr htop
        rw [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at h2
        exact h2
      · intro hadj
        have hu : u ∈ K₂.1.verts := K₂.1.edge_vert hadj
        have hv : v ∈ K₂.1.verts := K₂.1.edge_vert hadj.symm
        have hu1 : u ∈ K₁.1.verts := hverts.symm ▸ hu
        have hv1 : v ∈ K₁.1.verts := hverts.symm ▸ hv
        have htop : (⊤ : SimpleGraph (Fin s)).Adj (K₁.2.some.symm ⟨u, hu1⟩)
            (K₁.2.some.symm ⟨v, hv1⟩) := by
          rw [top_adj]
          intro h
          have huv : u = v := congrArg Subtype.val (K₁.2.some.symm.injective h)
          exact K₂.1.loopless.irrefl u (huv ▸ hadj)
        have h1 := K₁.2.some.map_rel_iff.mpr htop
        rw [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at h1
        exact h1
  rw [cliqueCount_def, copyCount, copyCount, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_le_of_injective mapSub hinj

end CliqueCount

/-! ### 2. `2`-Balanced Graphs -/

section IsTwoBalanced

/-- A finite simple graph `F` is *`2`-balanced* if every subgraph `J` with at least `3` vertices
satisfies `(e(J) - 1) / (v(J) - 2) ≤ (e(F) - 1) / (v(F) - 2)`. -/
def IsTwoBalanced {W : Type*} (F : SimpleGraph W) : Prop :=
  ∀ J : F.Subgraph, 3 ≤ J.verts.ncard →
    ((J.coe.edgeSet.ncard : ℝ) - 1) / ((J.verts.ncard : ℝ) - 2) ≤
      ((F.edgeSet.ncard : ℝ) - 1) / ((Nat.card W : ℝ) - 2)

/-- Definitional expansion of `IsTwoBalanced`. -/
lemma isTwoBalanced_def {W : Type*} (F : SimpleGraph W) :
    IsTwoBalanced F =
      (∀ J : F.Subgraph, 3 ≤ J.verts.ncard →
        ((J.coe.edgeSet.ncard : ℝ) - 1) / ((J.verts.ncard : ℝ) - 2) ≤
          ((F.edgeSet.ncard : ℝ) - 1) / ((Nat.card W : ℝ) - 2)) := rfl

/-- Characterization of `IsTwoBalanced` by all subgraphs on at least `3` vertices. -/
@[simp, grind =]
theorem isTwoBalanced_iff {W : Type*} (F : SimpleGraph W) :
    IsTwoBalanced F ↔
      ∀ J : F.Subgraph, 3 ≤ J.verts.ncard →
        ((J.edgeSet.ncard : ℝ) - 1) / ((J.verts.ncard : ℝ) - 2) ≤
          ((F.edgeSet.ncard : ℝ) - 1) / ((Nat.card W : ℝ) - 2) := by
  have hcoe (J : F.Subgraph) : J.coe.edgeSet.ncard = J.edgeSet.ncard := by
    rw [← J.image_coe_edgeSet_coe]
    exact (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
  simp_rw [isTwoBalanced_def, hcoe]

private lemma isTwoBalanced_of_iso {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂} (e : F₁ ≃g F₂) (hF₁ : IsTwoBalanced F₁) :
    IsTwoBalanced F₂ := by
  intro J₂ hJ₂
  let J₁ : F₁.Subgraph := J₂.map e.symm.toHom
  have hverts : J₁.verts.ncard = J₂.verts.ncard := by
    change (e.symm '' J₂.verts).ncard = J₂.verts.ncard
    exact Set.ncard_image_of_injective J₂.verts e.symm.injective
  have heq_sub : J₁.coe.edgeSet.ncard = J₂.coe.edgeSet.ncard :=
    (iso_ncard_edgeSet_eq (e.symm.toCopy.isoSubgraphMap J₂)).symm
  have heq_tot : F₁.edgeSet.ncard = F₂.edgeSet.ncard := iso_ncard_edgeSet_eq e
  have hcard : Nat.card W₁ = Nat.card W₂ := Nat.card_congr e.toEquiv
  have hle := hF₁ J₁ (hverts ▸ hJ₂)
  rwa [hverts, heq_sub, heq_tot, hcard] at hle

/-- Graph isomorphisms preserve `IsTwoBalanced`. -/
theorem isTwoBalanced_iso_congr {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂} (e : F₁ ≃g F₂) :
    IsTwoBalanced F₁ ↔ IsTwoBalanced F₂ :=
  ⟨isTwoBalanced_of_iso e, isTwoBalanced_of_iso e.symm⟩

/-- Applying `IsTwoBalanced` to an arbitrary subgraph `J` on at least `3` vertices. -/
theorem IsTwoBalanced.le_of_subgraph {W : Type*} {F : SimpleGraph W}
    (hF : IsTwoBalanced F) (J : F.Subgraph) (hJ : 3 ≤ J.verts.ncard) :
    ((J.coe.edgeSet.ncard : ℝ) - 1) / ((J.verts.ncard : ℝ) - 2) ≤
      ((F.edgeSet.ncard : ℝ) - 1) / ((Nat.card W : ℝ) - 2) :=
  hF J hJ

/-- Applying `IsTwoBalanced` to the subgraph induced by a finset `S` with `3 ≤ #S`. -/
theorem IsTwoBalanced.le_of_induce {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hF : IsTwoBalanced F) (S : Finset W) (hS : 3 ≤ #S) :
    (((F.induce (S : Set W)).edgeSet.ncard : ℝ) - 1) / ((#S : ℝ) - 2) ≤
      ((F.edgeSet.ncard : ℝ) - 1) / ((Fintype.card W : ℝ) - 2) := by
  let J : F.Subgraph := (⊤ : F.Subgraph).induce (S : Set W)
  have hJverts : J.verts.ncard = #S := by
    simp [J, Set.ncard_coe_finset]
  have hJcoe : J.coe = F.induce (S : Set W) := (induce_eq_coe_induce_top (S : Set W)).symm
  have hle := hF J (by rw [hJverts]; exact hS)
  rw [hJcoe, hJverts, Nat.card_eq_fintype_card] at hle
  exact hle

/-- A finite simple graph is `2`-balanced if and only if its density bound holds on all induced
subgraphs of at least `3` vertices. -/
theorem isTwoBalanced_iff_forall_induce {W : Type*} [Fintype W] (F : SimpleGraph W) :
    IsTwoBalanced F ↔
      ∀ S : Finset W, 3 ≤ #S →
        (((F.induce (S : Set W)).edgeSet.ncard : ℝ) - 1) / ((#S : ℝ) - 2) ≤
          ((F.edgeSet.ncard : ℝ) - 1) / ((Fintype.card W : ℝ) - 2) := by
  refine ⟨fun hF S hS ↦ hF.le_of_induce S hS, fun h J hJ ↦ ?_⟩
  classical
  let S : Finset W := J.verts.toFinset
  have hScard : #S = J.verts.ncard := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hS3 : 3 ≤ #S := hScard ▸ hJ
  let fHom : J.coe →g F.induce (S : Set W) :=
    ⟨fun x ↦ ⟨x.1, Set.mem_toFinset.mpr x.2⟩, fun hadj ↦ J.adj_sub hadj⟩
  let f : Copy J.coe (F.induce (S : Set W)) :=
    ⟨fHom, fun _ _ heq ↦ Subtype.ext (congrArg (fun z : (S : Set W) ↦ z.1) heq)⟩
  have hedge : J.coe.edgeSet.ncard ≤ (F.induce (S : Set W)).edgeSet.ncard :=
    ncard_edgeSet_le_of_copy f
  have hden : (0 : ℝ) < (J.verts.ncard : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (J.verts.ncard : ℝ) := by exact_mod_cast hJ
    linarith
  have h1 :
      ((J.coe.edgeSet.ncard : ℝ) - 1) / ((J.verts.ncard : ℝ) - 2) ≤
        (((F.induce (S : Set W)).edgeSet.ncard : ℝ) - 1) / ((#S : ℝ) - 2) := by
    rw [hScard]
    gcongr
  have h2 := h S hS3
  rw [Nat.card_eq_fintype_card]
  exact h1.trans h2

/-- A `2`-balanced graph with at least `2` edges has no isolated vertices. -/
theorem IsTwoBalanced.no_isolated_of_two_le_edges {W : Type*} [Fintype W] {F : SimpleGraph W}
    [DecidableRel F.Adj] (hF : IsTwoBalanced F) (he : 2 ≤ F.edgeSet.ncard) (v : W) :
    1 ≤ F.degree v := by
  by_contra hdeg
  have hdeg0 : F.degree v = 0 := by omega
  have hiso : F.IsIsolated v := (F.degree_eq_zero v).mp hdeg0
  let s : Set W := {x | x ≠ v}
  let J : F.Subgraph := (⊤ : F.Subgraph).induce s
  have hJcoe : J.coe = F.induce s := (induce_eq_coe_induce_top s).symm
  have he_eq : J.coe.edgeSet.ncard = F.edgeSet.ncard := by
    rw [hJcoe, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    let m : (F.induce s).edgeSet → F.edgeSet :=
      (Embedding.induce (G := F) s).toCopy.mapEdgeSet
    have hbij : Function.Bijective m := by
      refine ⟨(Embedding.induce (G := F) s).toCopy.mapEdgeSet.injective, fun ⟨e, heF⟩ ↦ ?_⟩
      induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeSet] at heF
      have ha : a ∈ s := fun h ↦ hiso b (h ▸ heF)
      have hb : b ∈ s := fun h ↦ hiso a (h ▸ heF.symm)
      exact ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), heF⟩, rfl⟩
    exact Nat.card_congr (Equiv.ofBijective m hbij)
  have hle_choose : F.edgeSet.ncard ≤ J.verts.ncard.choose 2 := by
    rw [← he_eq, ← Nat.card_coe_set_eq (s := J.verts)]
    exact ncard_edgeSet_le_card_choose_two J.coe
  have hJ3 : 3 ≤ J.verts.ncard := by
    have h2c : 2 ≤ J.verts.ncard.choose 2 := he.trans hle_choose
    by_contra hlt
    have hle2 : J.verts.ncard = 0 ∨ J.verts.ncard = 1 ∨ J.verts.ncard = 2 := by omega
    rcases hle2 with h0 | h1 | h2
    · rw [h0] at h2c; norm_num at h2c
    · rw [h1] at h2c; norm_num at h2c
    · rw [h2] at h2c; norm_num at h2c
  have hW_eq : Nat.card W = J.verts.ncard + 1 := by
    have hJs : J.verts = ({v} : Set W)ᶜ := by ext x; simp [J, s]
    have hcard_compl : ({v} : Set W)ᶜ.ncard = Fintype.card W - 1 := by
      rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]
    have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨v⟩
    rw [hJs, hcard_compl, Nat.card_eq_fintype_card]
    omega
  have hbal := hF.le_of_subgraph J hJ3
  rw [he_eq, hW_eq] at hbal
  have hJ3R : (3 : ℝ) ≤ (J.verts.ncard : ℝ) := by exact_mod_cast hJ3
  have heR : (2 : ℝ) ≤ (F.edgeSet.ncard : ℝ) := by exact_mod_cast he
  have hden1 : (0 : ℝ) < (J.verts.ncard : ℝ) - 2 := by linarith
  have hden2 : (0 : ℝ) < ((J.verts.ncard + 1 : ℕ) : ℝ) - 2 := by push_cast; linarith
  rw [div_le_div_iff₀ hden1 hden2] at hbal
  push_cast at hbal
  nlinarith

/-- In a `2`-balanced graph with at least `2` edges, `v(F) ≤ 2 * e(F)`. -/
theorem IsTwoBalanced.card_le_two_mul_edges {W : Type*} [Finite W] {F : SimpleGraph W}
    (hF : IsTwoBalanced F) (he : 2 ≤ F.edgeSet.ncard) :
    Nat.card W ≤ 2 * F.edgeSet.ncard := by
  have := Fintype.ofFinite W
  classical
  have hdeg : ∀ v : W, 1 ≤ F.degree v := hF.no_isolated_of_two_le_edges he
  have hsum : Fintype.card W ≤ ∑ v : W, F.degree v := by
    calc Fintype.card W = ∑ _v : W, 1 := by simp
      _ ≤ ∑ v : W, F.degree v := Finset.sum_le_sum fun v _ ↦ hdeg v
  rw [F.sum_degrees_eq_twice_card_edges, ← ncard_edgeSet_eq_card_edgeFinset] at hsum
  rwa [Nat.card_eq_fintype_card]

/-- In a `2`-balanced graph having a vertex of degree at least `2`, `v(F) < 2 * e(F)`. -/
theorem IsTwoBalanced.card_lt_two_mul_edges_of_two_le_degree {W : Type*} [Fintype W]
    {F : SimpleGraph W} [DecidableRel F.Adj] (hF : IsTwoBalanced F)
    (hv : ∃ v : W, 2 ≤ F.degree v) :
    Nat.card W < 2 * F.edgeSet.ncard := by
  obtain ⟨v₀, hv₀⟩ := hv
  have he : 2 ≤ F.edgeSet.ncard := by
    rw [ncard_edgeSet_eq_card_edgeFinset]
    exact hv₀.trans (F.degree_le_card_edgeFinset v₀)
  have hdeg : ∀ v : W, 1 ≤ F.degree v := hF.no_isolated_of_two_le_edges he
  have hsum : Fintype.card W < ∑ v : W, F.degree v := by
    calc Fintype.card W = ∑ _v : W, 1 := by simp
      _ < ∑ v : W, F.degree v :=
        Finset.sum_lt_sum (fun v _ ↦ hdeg v) ⟨v₀, Finset.mem_univ v₀, by omega⟩
  rw [F.sum_degrees_eq_twice_card_edges, ← ncard_edgeSet_eq_card_edgeFinset] at hsum
  rwa [Nat.card_eq_fintype_card]

/-- The complete bipartite graph `K_{2, t}` is `2`-balanced for every `1 ≤ t`. -/
theorem isTwoBalanced_completeBipartiteGraph (t : ℕ) (ht : 1 ≤ t) :
    IsTwoBalanced (completeBipartiteGraph (Fin 2) (Fin t)) := by
  classical
  rw [isTwoBalanced_iff_forall_induce]
  intro S hS
  let F := completeBipartiteGraph (Fin 2) (Fin t)
  let L := {x : Fin 2 // Sum.inl x ∈ S}
  let R := {y : Fin t // Sum.inr y ∈ S}
  let e : F.induce (S : Set (Fin 2 ⊕ Fin t)) ≃g completeBipartiteGraph L R :=
    { toFun := fun p ↦ match p.1, p.2 with
        | .inl x, hx => .inl ⟨x, hx⟩
        | .inr y, hy => .inr ⟨y, hy⟩
      invFun := fun q ↦ match q with
        | .inl x => ⟨.inl x.1, x.2⟩
        | .inr y => ⟨.inr y.1, y.2⟩
      left_inv := fun p ↦ by rcases p with ⟨x | y, h⟩ <;> rfl
      right_inv := fun q ↦ by rcases q with x | y <;> rfl
      map_rel_iff' := by rintro ⟨x₁ | y₁, h₁⟩ ⟨x₂ | y₂, h₂⟩ <;> simp [F] }
  let a := Fintype.card L
  let b := Fintype.card R
  have hScard : #S = a + b := by
    calc #S = Fintype.card (S : Set (Fin 2 ⊕ Fin t)) := (Fintype.card_coe S).symm
      _ = Fintype.card (L ⊕ R) := Fintype.card_congr e.toEquiv
      _ = a + b := Fintype.card_sum
  have hSedge : (F.induce (S : Set (Fin 2 ⊕ Fin t))).edgeSet.ncard = a * b := by
    rw [iso_ncard_edgeSet_eq e, ncard_edgeSet_completeBipartiteGraph, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
  have hFedge : F.edgeSet.ncard = 2 * t := by
    rw [ncard_edgeSet_completeBipartiteGraph, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
  have hFcard : Fintype.card (Fin 2 ⊕ Fin t) = 2 + t := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have ha_le : a ≤ 2 := by
    simpa [a, L] using Fintype.card_subtype_le (fun x : Fin 2 ↦ Sum.inl x ∈ S)
  have hb_le : b ≤ t := by
    simpa [b, R] using Fintype.card_subtype_le (fun y : Fin t ↦ Sum.inr y ∈ S)
  rw [hSedge, hScard, hFedge, hFcard]
  have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hbR : (b : ℝ) ≤ (t : ℝ) := by exact_mod_cast hb_le
  have hden1 : (0 : ℝ) < ((a + b : ℕ) : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hScard ▸ hS
    linarith
  have hden2 : (0 : ℝ) < ((2 + t : ℕ) : ℝ) - 2 := by push_cast; linarith
  rw [div_le_div_iff₀ hden1 hden2]
  push_cast
  have h3ab : 3 ≤ a + b := hScard ▸ hS
  have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases ha_cases with ha0 | ha1 | ha2
  · have hb3 : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 3 ≤ b)
    rw [ha0]; push_cast; nlinarith
  · have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 2 ≤ b)
    rw [ha1]; push_cast; nlinarith
  · have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
    rw [ha2]; push_cast; nlinarith

end IsTwoBalanced

/-! ### 3. The Supersaturation Exponent Parameter `betaParam` -/

section BetaParam

/-- The supersaturation exponent parameter
`β_r(F) = (v(F) - 2) / ((r - 2)(e(F) - 1) + (v(F) - 2))`. -/
noncomputable def betaParam {W : Type*} (r : ℕ) (F : SimpleGraph W) : ℝ :=
  ((Nat.card W : ℝ) - 2) /
    (((r : ℝ) - 2) * ((F.edgeSet.ncard : ℝ) - 1) + ((Nat.card W : ℝ) - 2))

/-- Definitional unfolding of `betaParam`. -/
lemma betaParam_def {W : Type*} (r : ℕ) (F : SimpleGraph W) :
    betaParam r F =
      ((Nat.card W : ℝ) - 2) /
        (((r : ℝ) - 2) * ((F.edgeSet.ncard : ℝ) - 1) + ((Nat.card W : ℝ) - 2)) := rfl

/-- Graph isomorphisms preserve `betaParam`. -/
theorem betaParam_iso_congr {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂} (e : F₁ ≃g F₂) (r : ℕ) :
    betaParam r F₁ = betaParam r F₂ := by
  rw [betaParam_def, betaParam_def, Nat.card_congr e.toEquiv, iso_ncard_edgeSet_eq e]

/-- Positivity of `betaParam r F` whenever `2 ≤ r`, `3 ≤ Nat.card W`, and
`1 ≤ F.edgeSet.ncard`. -/
theorem betaParam_pos {W : Type*} {r : ℕ} {F : SimpleGraph W}
    (hr : 2 ≤ r) (hW : 3 ≤ Nat.card W) (he : 1 ≤ F.edgeSet.ncard) :
    0 < betaParam r F := by
  rw [betaParam_def]
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hWR : (3 : ℝ) ≤ (Nat.card W : ℝ) := by exact_mod_cast hW
  have heR : (1 : ℝ) ≤ (F.edgeSet.ncard : ℝ) := by exact_mod_cast he
  have hnum : (0 : ℝ) < (Nat.card W : ℝ) - 2 := by linarith
  have hprod : 0 ≤ ((r : ℝ) - 2) * ((F.edgeSet.ncard : ℝ) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  exact div_pos hnum (by linarith)

/-- Strict upper bound `betaParam r F < 1` whenever `3 ≤ r`, `3 ≤ Nat.card W`, and
`2 ≤ F.edgeSet.ncard`. -/
theorem betaParam_lt_one {W : Type*} {r : ℕ} {F : SimpleGraph W}
    (hr : 3 ≤ r) (hW : 3 ≤ Nat.card W) (he : 2 ≤ F.edgeSet.ncard) :
    betaParam r F < 1 := by
  rw [betaParam_def]
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hWR : (3 : ℝ) ≤ (Nat.card W : ℝ) := by exact_mod_cast hW
  have heR : (2 : ℝ) ≤ (F.edgeSet.ncard : ℝ) := by exact_mod_cast he
  have hprod : 0 < ((r : ℝ) - 2) * ((F.edgeSet.ncard : ℝ) - 1) :=
    mul_pos (by linarith) (by linarith)
  have hden : 0 < ((r : ℝ) - 2) * ((F.edgeSet.ncard : ℝ) - 1) + ((Nat.card W : ℝ) - 2) := by
    linarith
  rw [div_lt_one hden]
  linarith

/-- Exact evaluation of `betaParam` on `K_{2, t}`. -/
theorem betaParam_completeBipartiteGraph_two (r t : ℕ) :
    betaParam r (completeBipartiteGraph (Fin 2) (Fin t)) =
      (t : ℝ) / (((r : ℝ) - 2) * (2 * (t : ℝ) - 1) + (t : ℝ)) := by
  rw [betaParam_def]
  have hcard : Nat.card (Fin 2 ⊕ Fin t) = 2 + t := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hedge : (completeBipartiteGraph (Fin 2) (Fin t)).edgeSet.ncard = 2 * t := by
    rw [ncard_edgeSet_completeBipartiteGraph, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
  rw [hcard, hedge]
  push_cast
  ring_nf

end BetaParam

/-! ### 4. Canonical Open Conjectures -/

section OpenConjectures

/-- **Erdős–Simonovits Supersaturation Conjecture** (1984, open): if a finite graph `F` satisfies
`ex(n, F) = O(n ^ α)`, then there exist constants `k₀ > 0` and `c > 0` such that for all
sufficiently large `n`, every `n`-vertex graph `G` with `k * n ^ α` edges (`k ≥ k₀`) contains
at least `c * k ^ e(F) * n ^ (v(F) - (2 - α) * e(F))` copies of `F`.

Reference: P. Erdős and M. Simonovits, *Cube-supersaturated graphs and related problems*, in
*Progress in Graph Theory* (Waterloo, Ont., 1982), Academic Press, 1984, pp. 203–218. -/
def ErdosSimonovitsSupersatConjecture : Prop :=
  ∀ {W : Type} [Fintype W] (F : SimpleGraph W) (α : ℝ),
    (fun n : ℕ ↦ (extremalNumber n F : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ α) →
      ∃ k₀ : ℝ, 0 < k₀ ∧ ∃ c : ℝ, 0 < c ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          ∀ (G : SimpleGraph (Fin n)) (k : ℝ),
            k₀ ≤ k →
            (G.edgeSet.ncard : ℝ) = k * (n : ℝ) ^ α →
            c * k ^ F.edgeSet.ncard *
                (n : ℝ) ^ ((Fintype.card W : ℝ) - (2 - α) * (F.edgeSet.ncard : ℝ)) ≤
              (G.copyCount F : ℝ)

/-- Definitional expansion of `ErdosSimonovitsSupersatConjecture`. -/
lemma erdosSimonovitsSupersatConjecture_def :
    ErdosSimonovitsSupersatConjecture =
      (∀ {W : Type} [Fintype W] (F : SimpleGraph W) (α : ℝ),
        (fun n : ℕ ↦ (extremalNumber n F : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ α) →
          ∃ k₀ : ℝ, 0 < k₀ ∧ ∃ c : ℝ, 0 < c ∧
            ∀ᶠ n : ℕ in Filter.atTop,
              ∀ (G : SimpleGraph (Fin n)) (k : ℝ),
                k₀ ≤ k →
                (G.edgeSet.ncard : ℝ) = k * (n : ℝ) ^ α →
                c * k ^ F.edgeSet.ncard *
                    (n : ℝ) ^ ((Fintype.card W : ℝ) - (2 - α) * (F.edgeSet.ncard : ℝ)) ≤
                  (G.copyCount F : ℝ)) := rfl

/-- **`K_{2, t}` Triangle Supersaturation Upper-Bound Conjecture** (Dubroff–Gunby–Narayanan–Spiro
2023, open): there exists `t₀` such that for all `t ≥ t₀` and all `1 ≤ k ≤ n ^ (1 / (2t))`, for
sufficiently large `n` there exists an `n`-vertex graph `G` with `Ω(k * n ^ (3 / 2))` triangles
and at most `k ^ t * n ^ (3 / 2 + o(1))` copies of `K_{2, t}`. -/
def C4CliqueSupersatConjecture : Prop :=
  ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ k : ℝ, 1 ≤ k → k ≤ (n : ℝ) ^ (1 / (2 * (t : ℝ))) →
          ∃ G : SimpleGraph (Fin n),
            c * k * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (cliqueCount G 3 : ℝ) ∧
            (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) ≤
              k ^ t * (n : ℝ) ^ ((3 : ℝ) / 2 + ε n)

/-- Definitional expansion of `C4CliqueSupersatConjecture`. -/
lemma c4CliqueSupersatConjecture_def :
    C4CliqueSupersatConjecture =
      (∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
        ∃ c : ℝ, 0 < c ∧ ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
          ∀ᶠ n : ℕ in Filter.atTop,
            ∀ k : ℝ, 1 ≤ k → k ≤ (n : ℝ) ^ (1 / (2 * (t : ℝ))) →
              ∃ G : SimpleGraph (Fin n),
                c * k * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (cliqueCount G 3 : ℝ) ∧
                (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) ≤
                  k ^ t * (n : ℝ) ^ ((3 : ℝ) / 2 + ε n)) := rfl

/-- **`K_{s, t}` Clique Supersaturation Conjecture** (Dubroff–Gunby–Narayanan–Spiro 2023, open):
if `2 ≤ r ≤ s ≤ t`, then there exists `k₀ > 0` such that every sufficiently large `n`-vertex
graph `G` with `k * n ^ (r - r.choose 2 / s)` copies of `K_r` (`k ≥ k₀`) contains at least
`k ^ (s * t / r.choose 2) * n ^ (s - o(1))` copies of `K_{s, t}`. -/
def KstCliqueSupersatConjecture : Prop :=
  ∀ r s t : ℕ, 2 ≤ r → r ≤ s → s ≤ t →
    ∃ k₀ : ℝ, 0 < k₀ ∧ ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ (G : SimpleGraph (Fin n)) (k : ℝ),
          k₀ ≤ k →
          (cliqueCount G r : ℝ) = k * (n : ℝ) ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) →
          k ^ (((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((s : ℝ) - ε n) ≤
            (G.copyCount (completeBipartiteGraph (Fin s) (Fin t)) : ℝ)

/-- Definitional expansion of `KstCliqueSupersatConjecture`. -/
lemma kstCliqueSupersatConjecture_def :
    KstCliqueSupersatConjecture =
      (∀ r s t : ℕ, 2 ≤ r → r ≤ s → s ≤ t →
        ∃ k₀ : ℝ, 0 < k₀ ∧ ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
          ∀ᶠ n : ℕ in Filter.atTop,
            ∀ (G : SimpleGraph (Fin n)) (k : ℝ),
              k₀ ≤ k →
              (cliqueCount G r : ℝ) =
                k * (n : ℝ) ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) →
              k ^ (((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((s : ℝ) - ε n) ≤
                (G.copyCount (completeBipartiteGraph (Fin s) (Fin t)) : ℝ)) := rfl

/-- **`K_{3, t}` Triangle Supersaturation Conjecture** (Dubroff–Gunby–Narayanan–Spiro 2023,
open): for all `t ≥ 3`, there exists `k₀ > 0` such that every sufficiently large `n`-vertex graph
`G` with `k * n ^ 2` triangles (`k ≥ k₀`) contains at least `k ^ t * n ^ (3 - o(1))` copies of
`K_{3, t}`. -/
def K3tCliqueSupersatConjecture : Prop :=
  ∀ t : ℕ, 3 ≤ t →
    ∃ k₀ : ℝ, 0 < k₀ ∧ ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ (G : SimpleGraph (Fin n)) (k : ℝ),
          k₀ ≤ k →
          (cliqueCount G 3 : ℝ) = k * (n : ℝ) ^ (2 : ℕ) →
          k ^ t * (n : ℝ) ^ ((3 : ℝ) - ε n) ≤
            (G.copyCount (completeBipartiteGraph (Fin 3) (Fin t)) : ℝ)

/-- Definitional expansion of `K3tCliqueSupersatConjecture`. -/
lemma k3tCliqueSupersatConjecture_def :
    K3tCliqueSupersatConjecture =
      (∀ t : ℕ, 3 ≤ t →
        ∃ k₀ : ℝ, 0 < k₀ ∧ ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
          ∀ᶠ n : ℕ in Filter.atTop,
            ∀ (G : SimpleGraph (Fin n)) (k : ℝ),
              k₀ ≤ k →
              (cliqueCount G 3 : ℝ) = k * (n : ℝ) ^ (2 : ℕ) →
              k ^ t * (n : ℝ) ^ ((3 : ℝ) - ε n) ≤
                (G.copyCount (completeBipartiteGraph (Fin 3) (Fin t)) : ℝ)) := rfl

/-- `KstCliqueSupersatConjecture` implies `K3tCliqueSupersatConjecture` by taking `r = s = 3`. -/
theorem kstCliqueSupersatConjecture_implies_k3t :
    KstCliqueSupersatConjecture → K3tCliqueSupersatConjecture := by
  intro h t ht
  obtain ⟨k₀, hk₀, ε, hε, hev⟩ := h 3 3 t (by decide) le_rfl ht
  refine ⟨k₀, hk₀, ε, hε, ?_⟩
  filter_upwards [hev] with n hn G k hk hclq
  have hexp1 : ((3 : ℕ) : ℝ) - (((3 : ℕ).choose 2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = (2 : ℝ) := by
    norm_num
  have hexp2 : (((3 * t : ℕ) : ℝ) / (((3 : ℕ).choose 2 : ℕ) : ℝ)) = (t : ℝ) := by
    push_cast; norm_num
  have hclq' : (cliqueCount G 3 : ℝ) =
      k * (n : ℝ) ^ (((3 : ℕ) : ℝ) - (((3 : ℕ).choose 2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) := by
    rw [hexp1, Real.rpow_two]
    simpa [pow_two] using hclq
  have hres := hn G k hk hclq'
  rw [hexp2, Real.rpow_natCast] at hres
  exact hres

end OpenConjectures

/-! ### 5. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `K_{2, 3}` is `2`-balanced. -/
theorem isTwoBalanced_completeBipartiteGraph_two_three :
    IsTwoBalanced (completeBipartiteGraph (Fin 2) (Fin 3)) :=
  isTwoBalanced_completeBipartiteGraph 3 (by decide)

/-- `K₃` plus an isolated vertex on `Fin 4`: vertices `0, 1, 2` form a triangle and `3` is
isolated. -/
def triangleAddIsolated : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ i.val < 3 ∧ j.val < 3
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency for `triangleAddIsolated`. -/
local instance instDecidableRelTriangleAddIsolated : DecidableRel triangleAddIsolated.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Adjacency characterization of `triangleAddIsolated`. -/
theorem triangleAddIsolated_adj (i j : Fin 4) :
    triangleAddIsolated.Adj i j ↔ i ≠ j ∧ i.val < 3 ∧ j.val < 3 := Iff.rfl

/-- Negative witness: `K₃` plus an isolated vertex on `Fin 4` is not `2`-balanced. -/
theorem not_isTwoBalanced_triangle_add_isolated :
    ¬ IsTwoBalanced triangleAddIsolated := by
  intro hbal
  have hsub : ({s((0 : Fin 4), 1), s((0 : Fin 4), 2)} : Set (Sym2 (Fin 4))) ⊆
      triangleAddIsolated.edgeSet := by
    intro e he
    rcases he with rfl | rfl
    · rw [mem_edgeSet, triangleAddIsolated_adj]; decide
    · rw [mem_edgeSet, triangleAddIsolated_adj]; decide
  have h2 : ({s((0 : Fin 4), 1), s((0 : Fin 4), 2)} : Set (Sym2 (Fin 4))).ncard = 2 :=
    Set.ncard_pair (by decide)
  have he : 2 ≤ triangleAddIsolated.edgeSet.ncard := by
    rw [← h2]
    exact Set.ncard_le_ncard hsub
  have hdeg := hbal.no_isolated_of_two_le_edges he 3
  have hdeg0 : triangleAddIsolated.degree 3 = 0 := by
    rw [degree_eq_zero]
    intro w hw
    rw [triangleAddIsolated_adj] at hw
    omega
  omega

end Witnesses

end Papers.arxiv_2312_08265
