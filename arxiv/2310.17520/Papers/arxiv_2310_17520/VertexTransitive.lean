

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenbo Li, Shiping Liu, "On the nontrivial
   extremal eigenvalues of graphs", arXiv:2310.17520v2, https://arxiv.org/abs/2310.17520v2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

import PaperLib.Geometry.Group.WordMetric
import Mathlib.GroupTheory.IndexNormal

/-!
# Vertex-Transitive Simple-Eigenvalue Rationality and Cayley Multiplicity Elimination

Formalization of the symmetry, simple-eigenvalue rationality, and Cayley-graph multiplicity
arguments from Wenbo Li and Shiping Liu, *On the nontrivial extremal eigenvalues of graphs*
(`main.tex`, Section 1 lines 48–59 and Section 4 lines 296–328):

1. **Vertex-transitive regularity, non-bipartiteness bounds, and automorphism equivariance**:
   degree regularity `IsVertexTransitive.isRegularOfDegree_degree` and
   `IsVertexTransitive.isRegularOfDegree_maxDegree`, order lower bound `3 ≤ |V|` and degree lower
   bound `2 ≤ d` for non-bipartite graphs, and invariance of `degInner`, `degNorm`, and
   `normWalkMatrix` under graph automorphisms (`Iso.degInner_comp`, `Iso.degNorm_comp`,
   `Iso.normWalkMatrix_mulVec_comp`).
2. **Eigenspace multiplicity, simple-eigenvalue rationality, and spectral dichotomy**:
   geometric-algebraic multiplicity equality `finrank_eigenspace_normWalkMatrix_eq_card_filter`,
   rationality `μ = 2k / d - 1` (`0 ≤ k ≤ d`) of simple eigenvalues on connected vertex-transitive
   graphs with `2 ≤ |V|`
   (`IsVertexTransitive.exists_int_eq_two_mul_div_sub_one_of_simple` and
   `IsVertexTransitive.exists_int_eq_two_mul_div_maxDegree_sub_one`), the
   singleton counterexample `singleton_vertexTransitive_simple_eigenvalue_counterexample`, and the
   non-bipartite dichotomy `IsVertexTransitive.normAdjEigenvalue_last_eq_penultimate_or_two_div_le`.
3. **Cayley simple-eigenvalue elimination, errata disproofs, and intended-domain witnesses**:
   triviality of `±1`-characters `eq_one_of_monoidHom_units_int`, elimination of non-unit simple
   eigenvalues `mulCayley_eq_one_of_simple_eigenvalue`, joint non-bipartiteness and bottom
   multiplicity `mulCayley_not_isBipartite_and_normAdjEigenvalue_last_eq_penultimate`,
   counterexamples on `Multiplicative (ZMod 2)` and `Unit`, and non-bipartite connected Cayley
   witnesses on `Multiplicative (ZMod 3)` and the non-abelian simple group
   `alternatingGroup (Fin 5)`.

## Main declarations

- `SimpleGraph.IsVertexTransitive.isRegularOfDegree_degree`,
  `SimpleGraph.IsVertexTransitive.isRegularOfDegree_maxDegree`,
  `SimpleGraph.IsVertexTransitive.exists_isRegularOfDegree`.
- `SimpleGraph.three_le_card_of_not_isBipartite`,
  `SimpleGraph.two_le_of_isRegularOfDegree_of_not_isBipartite`.
- `SimpleGraph.Iso.degInner_comp`, `SimpleGraph.Iso.degNorm_comp`,
  `SimpleGraph.Iso.normWalkMatrix_mulVec_comp`.
- `SimpleGraph.finrank_eigenspace_normWalkMatrix_eq_card_filter`,
  `SimpleGraph.IsVertexTransitive.exists_int_eq_two_mul_div_sub_one_of_simple`,
  `SimpleGraph.IsVertexTransitive.exists_int_eq_two_mul_div_maxDegree_sub_one`,
  `SimpleGraph.singleton_vertexTransitive_simple_eigenvalue_counterexample`,
  `SimpleGraph.IsVertexTransitive.normAdjEigenvalue_last_eq_penultimate_or_two_div_le`.
- `SimpleGraph.eq_one_of_monoidHom_units_int`,
  `SimpleGraph.mulCayley_eq_one_of_simple_eigenvalue`,
  `SimpleGraph.mulCayley_not_isBipartite_and_normAdjEigenvalue_last_eq_penultimate`,
  `SimpleGraph.zmod_two_mulCayley_bipartite_counterexample`,
  `SimpleGraph.unit_mulCayley_odd_card_counterexample`,
  `SimpleGraph.zmod_three_mulCayley_witness`,
  `SimpleGraph.alternatingGroup_five_mulCayley_witness`.

## Source correspondence

- `main.tex` Section 1 (`\label{26}`, lines 48–59, 86–89):
  `IsVertexTransitive.isRegularOfDegree_degree`, `IsVertexTransitive.isRegularOfDegree_maxDegree`,
  `IsVertexTransitive.exists_isRegularOfDegree`, `three_le_card_of_not_isBipartite`,
  `two_le_of_isRegularOfDegree_of_not_isBipartite`,
  `IsVertexTransitive.normAdjEigenvalue_last_eq_penultimate_or_two_div_le`.
- `main.tex` Section 4 (`\label{thm:vertextransitive}`,
  lines 296–309):
  `Iso.degInner_comp`, `Iso.degNorm_comp`, `Iso.normWalkMatrix_mulVec_comp`,
  `finrank_eigenspace_normWalkMatrix_eq_card_filter`,
  `IsVertexTransitive.exists_int_eq_two_mul_div_sub_one_of_simple`,
  `IsVertexTransitive.exists_int_eq_two_mul_div_maxDegree_sub_one`,
  `singleton_vertexTransitive_simple_eigenvalue_counterexample`.
- `main.tex` Section 4 (`\label{16}`, lines 312–327):
  `eq_one_of_monoidHom_units_int`, `mulCayley_eq_one_of_simple_eigenvalue`,
  `mulCayley_not_isBipartite_and_normAdjEigenvalue_last_eq_penultimate`,
  `zmod_two_mulCayley_bipartite_counterexample`, `unit_mulCayley_odd_card_counterexample`,
  `zmod_three_mulCayley_witness`, `alternatingGroup_five_mulCayley_witness`.

## Formalization notes

- **Note 4 (`main.tex` lines 298–308)**: On the single-vertex edgeless
  graph `⊥ : SimpleGraph (Fin 1)`, `G` is connected, vertex-transitive, and `0`-regular, `0` is a
  simple eigenvalue of `normWalkMatrix` and `1` is a simple eigenvalue of `normSymmAdjMatrix`, yet
  `2k / 0 - 1 = -1` under `0⁻¹ = 0` for `0 ≤ k ≤ 0`
  (`singleton_vertexTransitive_simple_eigenvalue_counterexample`). Repaired with the sharp guard
  `2 ≤ Fintype.card V`.
- **Note 5 (`main.tex` lines 314–327)**: On `G = Multiplicative (ZMod 2)` with
  `S = {Multiplicative.ofAdd 1}`, `G` is simple and `mulCayley S` is connected (`≃g K₂`), yet
  `mulCayley S` is bipartite with `μ_n = -1` and `h = 1`
  (`zmod_two_mulCayley_bipartite_counterexample`), and on `G = Unit` with `S = ∅`, `|G| = 1` is odd
  and `mulCayley S` is connected yet `|G| < 2` (`unit_mulCayley_odd_card_counterexample`). Repaired
  with the sharp guard `3 ≤ Fintype.card G`, proving `¬ (mulCayley S).IsBipartite` and `-1 < μ_n`
  rather than assuming them.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2310_17520

open SimpleGraph

/-! ### 1. Vertex-Transitive Regularity, Non-Bipartiteness, and Automorphism Equivariance -/

section RegularityAndEquivariance

variable {V : Type*} [Fintype V]

/-- Every finite vertex-transitive graph is regular of degree `G.degree v₀` for any vertex `v₀`. -/
theorem IsVertexTransitive.isRegularOfDegree_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hvt : G.IsVertexTransitive) (v₀ : V) :
    G.IsRegularOfDegree (G.degree v₀) := fun v ↦ by
  obtain ⟨φ, hφ⟩ := isVertexTransitive_iff.mp hvt v v₀
  rw [← hφ, φ.degree_eq v]

/-- Every finite vertex-transitive graph on a nonempty vertex type is regular of degree
`G.maxDegree`. -/
theorem IsVertexTransitive.isRegularOfDegree_maxDegree [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hvt : G.IsVertexTransitive) :
    G.IsRegularOfDegree G.maxDegree := by
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  rw [hv₀]
  exact IsVertexTransitive.isRegularOfDegree_degree hvt v₀

/-- Every finite vertex-transitive graph is `d`-regular for some natural number `d`. -/
theorem IsVertexTransitive.exists_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hvt : G.IsVertexTransitive) :
    ∃ d : ℕ, G.IsRegularOfDegree d := by
  by_cases hne : Nonempty V
  · exact ⟨G.maxDegree, IsVertexTransitive.isRegularOfDegree_maxDegree hvt⟩
  · exact ⟨0, fun v ↦ (hne ⟨v⟩).elim⟩

/-- Any finite non-bipartite simple graph has at least `3` vertices. -/
theorem three_le_card_of_not_isBipartite (G : SimpleGraph V) (hnbip : ¬ G.IsBipartite) :
    3 ≤ Fintype.card V := by
  by_contra hlt
  let e := Fintype.equivFin V
  refine hnbip ⟨Coloring.mk (fun v ↦ (⟨(e v).val, by have := (e v).is_lt; omega⟩ : Fin 2)) ?_⟩
  intro u v hadj hcol
  have heq : (e u).val = (e v).val := congrArg (Fin.val (n := 2)) hcol
  exact hadj.ne (e.injective (Fin.ext heq))

/-- Any finite `d`-regular non-bipartite simple graph has degree `2 ≤ d`. -/
theorem two_le_of_isRegularOfDegree_of_not_isBipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    (hnbip : ¬ G.IsBipartite) {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    2 ≤ d := by
  classical
  by_contra hlt
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
  · refine hnbip ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) ?_⟩
    intro u v hadj
    have hpos : 0 < G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
    have h0 : G.degree u = 0 := hreg u
    omega
  · have hcard1 : ∀ u : V, (G.neighborFinset u).card = 1 := fun u ↦
      (G.card_neighborFinset_eq_degree u).trans (hreg u)
    let π : V → V := fun u ↦ (Finset.card_eq_one.mp (hcard1 u)).choose
    have hπ : ∀ u : V, G.neighborFinset u = {π u} := fun u ↦
      (Finset.card_eq_one.mp (hcard1 u)).choose_spec
    have hπ_adj : ∀ {u v : V}, G.Adj u v → π u = v := fun {u v} hadj ↦ by
      have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
      rw [hπ u, Finset.mem_singleton] at hv
      exact hv.symm
    let e := Fintype.equivFin V
    refine hnbip ⟨Coloring.mk (fun u ↦ if (e u).val < (e (π u)).val then (0 : Fin 2) else 1) ?_⟩
    intro u v hadj
    have hπu : π u = v := hπ_adj hadj
    have hπv : π v = u := hπ_adj hadj.symm
    have hne : (e u).val ≠ (e v).val := fun h ↦ hadj.ne (e.injective (Fin.ext h))
    change (if (e u).val < (e (π u)).val then (0 : Fin 2) else 1) ≠
      if (e v).val < (e (π v)).val then 0 else 1
    rw [hπu, hπv]
    rcases lt_or_gt_of_ne hne with huv | hvu
    · simp [huv, not_lt.mpr huv.le]
    · simp [hvu, not_lt.mpr hvu.le]

/-- Graph automorphisms preserve the degree-weighted inner product `G.degInner`. -/
theorem Iso.degInner_comp {G : SimpleGraph V} [DecidableRel G.Adj] (φ : G ≃g G) (f g : V → ℝ) :
    G.degInner (f ∘ φ) (g ∘ φ) = G.degInner f g := by
  rw [G.degInner_def, G.degInner_def]
  have hdeg : ∀ u : V,
      (f ∘ φ) u * (g ∘ φ) u * (G.degree u : ℝ) =
        f (φ u) * g (φ u) * (G.degree (φ u) : ℝ) := fun u ↦ by
    simp [φ.degree_eq u]
  simp_rw [hdeg]
  exact Equiv.sum_comp φ.toEquiv (fun v ↦ f v * g v * (G.degree v : ℝ))

/-- Graph automorphisms preserve the degree-weighted norm `G.degNorm`. -/
theorem Iso.degNorm_comp {G : SimpleGraph V} [DecidableRel G.Adj] (φ : G ≃g G) (f : V → ℝ) :
    G.degNorm (f ∘ φ) = G.degNorm f := by
  rw [G.degNorm_def, G.degNorm_def, Iso.degInner_comp φ f f]

/-- Graph automorphisms intertwine the random-walk normalized adjacency operator
`G.normWalkMatrix`. -/
theorem Iso.normWalkMatrix_mulVec_comp {G : SimpleGraph V} [DecidableRel G.Adj] (φ : G ≃g G)
    (f : V → ℝ) :
    G.normWalkMatrix *ᵥ (f ∘ φ) = (G.normWalkMatrix *ᵥ f) ∘ φ := by
  ext u
  simp only [Function.comp_apply, G.normWalkMatrix_mulVec_apply, ← φ.degree_eq u]
  congr 1
  refine Finset.sum_bij (fun v _ ↦ φ v) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro v hv
    exact (G.mem_neighborFinset (φ u) (φ v)).mpr
      (φ.map_adj_iff.mpr ((G.mem_neighborFinset u v).mp hv))
  · intro v₁ _ v₂ _ h
    exact φ.injective h
  · intro w hw
    refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
    have hadj : G.Adj (φ u) w := (G.mem_neighborFinset (φ u) w).mp hw
    exact (G.mem_neighborFinset u (φ.symm w)).mpr
      (φ.map_adj_iff.mp (by simpa only [φ.apply_symm_apply] using hadj))

end RegularityAndEquivariance

/-! ### 2. Simple Eigenvalues, Rationality Formula, and Non-Bipartite Spectral Dichotomy -/

section SimpleEigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When every vertex of `G` has positive degree, the geometric multiplicity of `μ` as an
eigenvalue of `G.normWalkMatrix` equals its multiplicity in the sorted spectrum
`G.normAdjEigenvalue`. -/
theorem finrank_eigenspace_normWalkMatrix_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace G.normWalkMatrix.toLin' μ) =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.normAdjEigenvalue i = μ).card := by
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin G.normSymmAdjMatrix
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normSymmAdjMatrix
  have hcard := hT.card_filter_eigenvalues_eq (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) μ
  let e : Module.End.eigenspace G.normWalkMatrix.toLin' μ ≃ₗ[ℝ] Module.End.eigenspace T μ :=
    { toFun := fun f ↦ ⟨WithLp.toLp 2 (G.sqrtDegMatrix *ᵥ f.1), by
        have hf : G.normWalkMatrix *ᵥ f.1 = μ • f.1 := by
          simpa only [Matrix.toLin'_apply] using Module.End.mem_eigenspace_iff.mp f.2
        have hsf := (G.normWalkMatrix_mulVec_eq_smul_iff hdeg f.1 μ).mp hf
        rw [Module.End.mem_eigenspace_iff]
        apply WithLp.ofLp_injective 2
        simpa only [T, Matrix.toLpLin_apply, WithLp.ofLp_smul, WithLp.ofLp_toLp] using hsf⟩
      invFun := fun y ↦ ⟨G.invSqrtDegMatrix *ᵥ y.1.ofLp, by
        have hy : G.normSymmAdjMatrix *ᵥ y.1.ofLp = μ • y.1.ofLp := by
          simpa only [T, Matrix.toLpLin_apply, WithLp.ofLp_smul, WithLp.ofLp_toLp] using
            congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp y.2)
        have hiy := (G.normSymmAdjMatrix_mulVec_eq_smul_iff hdeg y.1.ofLp μ).mp hy
        rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
        exact hiy⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext <| WithLp.ofLp_injective 2 <| by
        dsimp only
        rw [Submodule.coe_add, Submodule.coe_add, WithLp.ofLp_add, WithLp.ofLp_toLp,
          WithLp.ofLp_toLp, Matrix.mulVec_add]
      map_smul' := fun c x ↦ Subtype.ext <| WithLp.ofLp_injective 2 <| by
        dsimp only
        rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, WithLp.ofLp_smul,
          WithLp.ofLp_toLp, Matrix.mulVec_smul, RingHom.id_apply]
      left_inv := fun f ↦ Subtype.ext <| by
        dsimp only
        rw [Matrix.mulVec_mulVec, G.invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one hdeg,
          Matrix.one_mulVec]
      right_inv := fun y ↦ Subtype.ext <| by
        apply WithLp.ofLp_injective 2
        dsimp only
        rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
          G.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg, Matrix.one_mulVec] }
  simp_rw [G.normAdjEigenvalue_def]
  exact e.finrank_eq.trans hcard.symm

/-- Helper: on a vertex-transitive graph with positive degrees, any simple `μ`-eigenspace of
`G.normWalkMatrix` admits an eigenfunction normalized to `1` at any chosen basepoint `a : V`, taking
values in `{1, -1}` everywhere and transforming by a `±1` scalar under every automorphism. -/
private lemma exists_pm_one_eigenfunction_of_simple_eigenvalue {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) (hvt : G.IsVertexTransitive)
    {μ : ℝ} (hsimple : Module.finrank ℝ (Module.End.eigenspace G.normWalkMatrix.toLin' μ) = 1)
    (a : V) :
    ∃ f : V → ℝ,
      G.normWalkMatrix *ᵥ f = μ • f ∧
      f a = 1 ∧
      (∀ u : V, f u = 1 ∨ f u = -1) ∧
      (∀ φ : G ≃g G, ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ f ∘ φ = c • f) := by
  let E := Module.End.eigenspace G.normWalkMatrix.toLin' μ
  have hpos_dim : 0 < Module.finrank ℝ E := by
    change 0 < Module.finrank ℝ (Module.End.eigenspace G.normWalkMatrix.toLin' μ)
    omega
  have hnt : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp hpos_dim
  obtain ⟨v₀, hv₀_ne⟩ := exists_ne (0 : E)
  have hg₀_ne : v₀.1 ≠ 0 := fun h ↦ hv₀_ne (Subtype.ext h)
  have hspan : Submodule.span ℝ ({v₀} : Set E) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hv₀_ne, hsimple]
  have hauto₀ : ∀ φ : G ≃g G, ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ v₀.1 ∘ φ = c • v₀.1 := by
    intro φ
    have hv₀_eig : G.normWalkMatrix *ᵥ v₀.1 = μ • v₀.1 := by
      simpa only [Matrix.toLin'_apply] using Module.End.mem_eigenspace_iff.mp v₀.2
    have hcomp_eig : v₀.1 ∘ φ ∈ E := by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Iso.normWalkMatrix_mulVec_comp φ,
        hv₀_eig]
      rfl
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hspan ▸ (Submodule.mem_top : (⟨v₀.1 ∘ φ, hcomp_eig⟩ : E) ∈ ⊤))
    have hfun : v₀.1 ∘ φ = c • v₀.1 := (congrArg Subtype.val hc).symm
    have hnorm_pos : 0 < G.degNorm v₀.1 := G.degNorm_pos_of_ne_zero hdeg hg₀_ne
    have hnorm_eq : G.degNorm v₀.1 = |c| * G.degNorm v₀.1 := by
      calc G.degNorm v₀.1 = G.degNorm (v₀.1 ∘ φ) := (Iso.degNorm_comp φ v₀.1).symm
        _ = G.degNorm (c • v₀.1) := by rw [hfun]
        _ = |c| * G.degNorm v₀.1 := G.degNorm_smul c v₀.1
    have habs : |c| = 1 := by
      have hmul : |c| * G.degNorm v₀.1 = 1 * G.degNorm v₀.1 := by linarith
      exact mul_right_cancel₀ hnorm_pos.ne' hmul
    have hc_pm : c = 1 ∨ c = -1 := by
      rcases le_or_gt 0 c with hc0 | hc0
      · left; rwa [abs_of_nonneg hc0] at habs
      · right; rw [abs_of_neg hc0] at habs; linarith
    exact ⟨c, hc_pm, hfun⟩
  obtain ⟨b, hb_ne⟩ := Function.ne_iff.mp hg₀_ne
  obtain ⟨φ_ba, hφ_ba⟩ := isVertexTransitive_iff.mp hvt a b
  obtain ⟨c_ba, _, hfun_ba⟩ := hauto₀ φ_ba
  have ha_ne : v₀.1 a ≠ 0 := by
    have hval : v₀.1 b = c_ba * v₀.1 a := by
      simpa only [Function.comp_apply, hφ_ba, Pi.smul_apply, smul_eq_mul] using
        congrFun hfun_ba a
    intro ha0
    rw [ha0, mul_zero] at hval
    exact hb_ne hval
  let f : V → ℝ := (v₀.1 a)⁻¹ • v₀.1
  have hf_eig : G.normWalkMatrix *ᵥ f = μ • f := by
    have hv₀_eig : G.normWalkMatrix *ᵥ v₀.1 = μ • v₀.1 := by
      simpa only [Matrix.toLin'_apply] using Module.End.mem_eigenspace_iff.mp v₀.2
    rw [Matrix.mulVec_smul, hv₀_eig, smul_comm]
  have hfa : f a = 1 := inv_mul_cancel₀ ha_ne
  have hauto : ∀ φ : G ≃g G, ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ f ∘ φ = c • f := by
    intro φ
    obtain ⟨c, hc, hcf⟩ := hauto₀ φ
    refine ⟨c, hc, ?_⟩
    ext u
    simp only [f, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    have hu := congrFun hcf u
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hu
    rw [hu]
    ring
  refine ⟨f, hf_eig, hfa, fun u ↦ ?_, hauto⟩
  obtain ⟨φ_au, hφ_au⟩ := isVertexTransitive_iff.mp hvt a u
  obtain ⟨c, hc, hcf⟩ := hauto φ_au
  have hfu : f u = c := by
    have hu := congrFun hcf a
    simpa only [Function.comp_apply, hφ_au, Pi.smul_apply, smul_eq_mul, hfa, mul_one] using hu
  rwa [hfu]

/-- Every simple eigenvalue `μ` of the random-walk normalized adjacency matrix `G.normWalkMatrix`
of a finite connected `d`-regular vertex-transitive graph on `2 ≤ Fintype.card V` vertices has the
form `μ = 2k / d - 1` for an integer `0 ≤ k ≤ d`. -/
theorem IsVertexTransitive.exists_int_eq_two_mul_div_sub_one_of_simple
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    (hcard : 2 ≤ Fintype.card V) {d : ℕ} (hreg : G.IsRegularOfDegree d) {μ : ℝ}
    (hsimple : Module.finrank ℝ (Module.End.eigenspace G.normWalkMatrix.toLin' μ) = 1) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ (d : ℤ) ∧ μ = 2 * (k : ℝ) / (d : ℝ) - 1 := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ hconn.preconnected.degree_pos_of_nontrivial v
  obtain ⟨a⟩ := hconn.nonempty
  have hd_pos : 0 < d := hreg a ▸ hdeg a
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  obtain ⟨f, hf_eig, hfa, hpm, _⟩ :=
    exists_pm_one_eigenfunction_of_simple_eigenvalue hdeg hvt hsimple a
  let P : Finset V := (G.neighborFinset a).filter fun v ↦ f v = 1
  let N : Finset V := (G.neighborFinset a).filter fun v ↦ ¬ f v = 1
  have hcard_add : P.card + N.card = d := by
    have h1 := Finset.card_filter_add_card_filter_not (s := G.neighborFinset a)
      (fun v ↦ f v = 1)
    rwa [G.card_neighborFinset_eq_degree, hreg a] at h1
  have hsum_P : ∑ v ∈ P, f v = (P.card : ℝ) := by
    have hcongr : ∑ v ∈ P, f v = ∑ _v ∈ P, (1 : ℝ) :=
      Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum_N : ∑ v ∈ N, f v = -(N.card : ℝ) := by
    have hcongr : ∑ v ∈ N, f v = ∑ _v ∈ N, (-1 : ℝ) :=
      Finset.sum_congr rfl fun v hv ↦
        (hpm v).resolve_left (Finset.mem_filter.mp hv).2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hsum_nb : ∑ v ∈ G.neighborFinset a, f v = 2 * (P.card : ℝ) - (d : ℝ) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (G.neighborFinset a)
      (fun v ↦ f v = 1) f).symm
    have hN_real : (N.card : ℝ) = (d : ℝ) - (P.card : ℝ) := by
      have hcast : (P.card : ℝ) + (N.card : ℝ) = (d : ℝ) := by exact_mod_cast hcard_add
      linarith
    calc ∑ v ∈ G.neighborFinset a, f v
        = (∑ v ∈ P, f v) + ∑ v ∈ N, f v := hsplit
      _ = (P.card : ℝ) + -(N.card : ℝ) := by rw [hsum_P, hsum_N]
      _ = 2 * (P.card : ℝ) - (d : ℝ) := by rw [hN_real]; ring
  have heval : (G.normWalkMatrix *ᵥ f) a = μ := by
    have ha := congrFun hf_eig a
    simpa only [Pi.smul_apply, smul_eq_mul, hfa, mul_one] using ha
  rw [G.normWalkMatrix_mulVec_apply, hreg a, hsum_nb] at heval
  have hPle : P.card ≤ d := by omega
  refine ⟨(P.card : ℤ), Nat.cast_nonneg _, by exact_mod_cast hPle, ?_⟩
  rw [Int.cast_natCast, ← heval]
  field_simp [hd_ne]

/-- Specialization of simple-eigenvalue rationality on a finite connected vertex-transitive graph
with `2 ≤ Fintype.card V` to its canonical degree `G.maxDegree`. -/
theorem IsVertexTransitive.exists_int_eq_two_mul_div_maxDegree_sub_one
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    (hcard : 2 ≤ Fintype.card V) {μ : ℝ}
    (hsimple : Module.finrank ℝ (Module.End.eigenspace G.normWalkMatrix.toLin' μ) = 1) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ (G.maxDegree : ℤ) ∧
      μ = 2 * (k : ℝ) / (G.maxDegree : ℝ) - 1 := by
  have : Nonempty V := hconn.nonempty
  exact IsVertexTransitive.exists_int_eq_two_mul_div_sub_one_of_simple hconn hvt hcard
    (IsVertexTransitive.isRegularOfDegree_maxDegree hvt) hsimple

/-- Counterexample showing sharpness of `2 ≤ Fintype.card V` in simple-eigenvalue rationality:
the single-vertex edgeless graph `⊥ : SimpleGraph (Fin 1)` is connected, vertex-transitive, and
`0`-regular, `0` is a simple eigenvalue of `normWalkMatrix` and `1` is a simple eigenvalue of
`normSymmAdjMatrix`, yet neither `0` nor `1` equals `2 * k / 0 - 1` for `0 ≤ k ≤ 0`. -/
theorem singleton_vertexTransitive_simple_eigenvalue_counterexample :
    let G : SimpleGraph (Fin 1) := ⊥
    G.Connected ∧ G.IsVertexTransitive ∧ G.IsRegularOfDegree 0 ∧
      Module.finrank ℝ (Module.End.eigenspace G.normWalkMatrix.toLin' 0) = 1 ∧
      Module.finrank ℝ (Module.End.eigenspace G.normSymmAdjMatrix.toLin' 1) = 1 ∧
      ¬ (∃ k : ℤ, 0 ≤ k ∧ k ≤ (0 : ℤ) ∧ (0 : ℝ) = 2 * (k : ℝ) / (0 : ℝ) - 1) ∧
      ¬ (∃ k : ℤ, 0 ≤ k ∧ k ≤ (0 : ℤ) ∧ (1 : ℝ) = 2 * (k : ℝ) / (0 : ℝ) - 1) := by
  intro G
  have hbot := normSymmAdjMatrix_bot_fin_one
  have hconn : G.Connected := ⟨fun u v ↦ Subsingleton.elim u v ▸ Reachable.refl u⟩
  have hvt : G.IsVertexTransitive :=
    isVertexTransitive_iff.mpr fun u v ↦ ⟨Iso.refl, Subsingleton.elim u v⟩
  have hreg : G.IsRegularOfDegree 0 := IsRegularOfDegree.bot
  have heig0 : Module.End.eigenspace G.normWalkMatrix.toLin' 0 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hbot.2.1, Matrix.zero_mulVec,
      zero_smul]
  have heig1 : Module.End.eigenspace G.normSymmAdjMatrix.toLin' 1 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hbot.1, Matrix.one_mulVec, one_smul]
  refine ⟨hconn, hvt, hreg, ?_, ?_, ?_, ?_⟩
  · rw [heig0, finrank_top, Module.finrank_fin_fun]
  · rw [heig1, finrank_top, Module.finrank_fin_fun]
  · rintro ⟨k, _, _, hk⟩
    rw [div_zero, zero_sub] at hk
    norm_num at hk
  · rintro ⟨k, _, _, hk⟩
    rw [div_zero, zero_sub] at hk
    norm_num at hk

/-- On any finite connected non-bipartite `d`-regular vertex-transitive graph, either the smallest
sorted normalized adjacency eigenvalue `μ_{n-1}` has multiplicity at least `2`
(`μ_{n-1} = μ_{n-2}`) or `2 / d ≤ 1 + μ_{n-1}`. -/
theorem IsVertexTransitive.normAdjEigenvalue_last_eq_penultimate_or_two_div_le
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hnbip : ¬ G.IsBipartite)
    (hvt : G.IsVertexTransitive) {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    let hcard := three_le_card_of_not_isBipartite G hnbip
    G.normAdjEigenvalue ⟨Fintype.card V - 1, by omega⟩ =
      G.normAdjEigenvalue ⟨Fintype.card V - 2, by omega⟩ ∨
      2 / (d : ℝ) ≤ 1 + G.normAdjEigenvalue ⟨Fintype.card V - 1, by omega⟩ := by
  intro hcard
  let ilast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  let ipen : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  rw [or_iff_not_imp_left]
  intro hne
  have hlt : G.normAdjEigenvalue ilast < G.normAdjEigenvalue ipen :=
    (G.normAdjEigenvalue_antitone (Fin.mk_le_mk.mpr (by omega))).lt_of_ne hne
  have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
      G.normAdjEigenvalue i = G.normAdjEigenvalue ilast) = {ilast} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hi ↦ ?_, fun hi ↦ hi ▸ rfl⟩
    by_contra hne_i
    have hle_pen : i ≤ ipen := by
      have hilt := i.is_lt
      have hne_val : i.val ≠ Fintype.card V - 1 := fun hv ↦ hne_i (Fin.ext hv)
      exact Fin.mk_le_mk.mpr (by omega)
    linarith [G.normAdjEigenvalue_antitone hle_pen, hi]
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ hconn.preconnected.degree_pos_of_nontrivial v
  have hsimple :
      Module.finrank ℝ
        (Module.End.eigenspace G.normWalkMatrix.toLin' (G.normAdjEigenvalue ilast)) = 1 := by
    rw [finrank_eigenspace_normWalkMatrix_eq_card_filter G hdeg, hfilt, Finset.card_singleton]
  obtain ⟨k, hk0, _, hmu⟩ :=
    IsVertexTransitive.exists_int_eq_two_mul_div_sub_one_of_simple hconn hvt (by omega) hreg hsimple
  have hmu_ne_neg_one : G.normAdjEigenvalue ilast ≠ -1 :=
    mt (hconn.normAdjEigenvalue_last_eq_neg_one_iff (by omega)).mp hnbip
  have hk_ne : k ≠ 0 := by
    rintro rfl
    apply hmu_ne_neg_one
    rw [hmu]
    norm_num
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hd2 : 2 ≤ d := two_le_of_isRegularOfDegree_of_not_isBipartite hnbip hreg
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [hmu]
  have hdiv : 2 / (d : ℝ) ≤ 2 * (k : ℝ) / (d : ℝ) := by
    rw [div_le_div_iff_of_pos_right hd_pos]
    linarith
  linarith

end SimpleEigenvalues

/-! ### 3. Cayley Simple-Eigenvalue Elimination, Counterexamples, and Concrete Witnesses -/

section CayleyGraphs

/-- Every group homomorphism `χ : G →* Units ℤ` from a finite group `G` of order at least `3`
that is either simple or of odd order is trivial (`∀ g, χ g = 1`). -/
theorem eq_one_of_monoidHom_units_int {G : Type*} [Group G] [Fintype G]
    (hcard : 3 ≤ Fintype.card G) (hG : IsSimpleGroup G ∨ Odd (Fintype.card G))
    (χ : G →* Units ℤ) :
    ∀ g : G, χ g = 1 := by
  rcases hG with hsimple | ⟨m, hm⟩
  · rcases hsimple.eq_bot_or_eq_top_of_normal χ.ker with hbot | htop
    · have hinj : Function.Injective χ := fun a b hab ↦ by
        have hmem : a * b⁻¹ ∈ χ.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hab, mul_inv_cancel]
        rw [hbot, Subgroup.mem_bot, mul_inv_eq_one] at hmem
        exact hmem
      have hle : Fintype.card G ≤ Fintype.card (Units ℤ) := Fintype.card_le_of_injective χ hinj
      have hu2 : Fintype.card (Units ℤ) = 2 := by decide
      omega
    · intro g
      exact MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top g)
  · intro g
    calc χ g = ((χ g) ^ 2) ^ m * χ g := by rw [Int.units_sq, one_pow, one_mul]
      _ = (χ g) ^ (2 * m + 1) := by rw [← pow_mul, ← pow_succ]
      _ = χ (g ^ Fintype.card G) := by rw [← hm, map_pow]
      _ = 1 := by rw [pow_card_eq_one, map_one]

/-- On a connected Cayley graph `mulCayley S` (`Subgroup.closure S = ⊤`) of a finite group `G` of
order `3 ≤ Fintype.card G` that is either simple or of odd order, the only possible simple
eigenvalue of `(mulCayley S).normWalkMatrix` is `1`. -/
theorem mulCayley_eq_one_of_simple_eigenvalue {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} [DecidableRel (mulCayley S).Adj] (hgen : Subgroup.closure S = ⊤)
    (hG : IsSimpleGroup G ∨ Odd (Fintype.card G)) (hcard : 3 ≤ Fintype.card G) {μ : ℝ}
    (hsimple :
      Module.finrank ℝ (Module.End.eigenspace (mulCayley S).normWalkMatrix.toLin' μ) = 1) :
    μ = 1 := by
  have hconn : (mulCayley S).Connected := mulCayley_connected_iff.mpr hgen
  let _ : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg : ∀ g : G, 0 < (mulCayley S).degree g :=
    fun g ↦ hconn.preconnected.degree_pos_of_nontrivial g
  obtain ⟨f, hf_eig, hf1, hpm, hauto⟩ :=
    exists_pm_one_eigenfunction_of_simple_eigenvalue hdeg (mulCayley_isVertexTransitive S)
      hsimple (1 : G)
  have hmul : ∀ g x : G, f (g * x) = f g * f x := by
    intro g x
    obtain ⟨c, _, hcf⟩ := hauto (mulCayleyLeftIso S g)
    have hc1 : f g = c := by
      have h1 := congrFun hcf 1
      simpa only [Function.comp_apply, mulCayleyLeftIso_apply, mul_one, Pi.smul_apply,
        smul_eq_mul, hf1] using h1
    have hcx := congrFun hcf x
    simpa only [Function.comp_apply, mulCayleyLeftIso_apply, Pi.smul_apply, smul_eq_mul,
      ← hc1] using hcx
  let χ_fun : G → Units ℤ := fun g ↦ if f g = 1 then 1 else -1
  have hχ_cast : ∀ g : G, ((χ_fun g : ℤ) : ℝ) = f g := fun g ↦ by
    rcases hpm g with h1 | hm1
    · simp [χ_fun, h1]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [χ_fun, hm1, hne]
  have hinj_cast : Function.Injective (fun u : Units ℤ ↦ ((u : ℤ) : ℝ)) :=
    fun _ _ h ↦ Units.ext (Int.cast_injective h)
  let χ : G →* Units ℤ :=
    { toFun := χ_fun
      map_one' := hinj_cast (by simp [hχ_cast, hf1])
      map_mul' := fun g₁ g₂ ↦ hinj_cast (by simp [hχ_cast, hmul]) }
  have hχ1 := eq_one_of_monoidHom_units_int hcard hG χ
  have hf_const : f = 1 := funext fun g ↦ by
    have hg := hχ_cast g
    change (((χ g : Units ℤ) : ℤ) : ℝ) = f g at hg
    rw [hχ1 g] at hg
    simpa using hg.symm
  rw [hf_const, (mulCayley S).normWalkMatrix_mulVec_one hdeg] at hf_eig
  have heval := congrFun hf_eig 1
  simpa using heval.symm

/-- For any connected Cayley graph `mulCayley S` (`Subgroup.closure S = ⊤`) of a finite group `G`
with `3 ≤ Fintype.card G` that is either simple or of odd order, `mulCayley S` is non-bipartite,
its smallest normalized adjacency eigenvalue satisfies `-1 < μ_{n-1}`, and `μ_{n-1}` has
multiplicity at least `2` (`μ_{n-1} = μ_{n-2}`). -/
theorem mulCayley_not_isBipartite_and_normAdjEigenvalue_last_eq_penultimate
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {S : Set G}
    [DecidableRel (mulCayley S).Adj] (hgen : Subgroup.closure S = ⊤)
    (hG : IsSimpleGroup G ∨ Odd (Fintype.card G)) (hcard : 3 ≤ Fintype.card G) :
    ¬ (mulCayley S).IsBipartite ∧
      -1 < (mulCayley S).normAdjEigenvalue ⟨Fintype.card G - 1, by omega⟩ ∧
      (mulCayley S).normAdjEigenvalue ⟨Fintype.card G - 1, by omega⟩ =
        (mulCayley S).normAdjEigenvalue ⟨Fintype.card G - 2, by omega⟩ := by
  let H := mulCayley S
  have hconn : H.Connected := mulCayley_connected_iff.mpr hgen
  let _ : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg : ∀ g : G, 0 < H.degree g := fun g ↦ hconn.preconnected.degree_pos_of_nontrivial g
  have hnbip : ¬ H.IsBipartite := by
    rintro ⟨c⟩
    let sgn : Fin 2 → Units ℤ := fun i ↦ if i = c 1 then 1 else -1
    have hsgn_ne : ∀ {i j : Fin 2}, i ≠ j → sgn j = -sgn i := by
      have hk : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
      intro i j hij
      rcases hk i with rfl | rfl <;> rcases hk j with rfl | rfl <;>
        rcases hk (c 1) with hc1 | hc1 <;> simp_all [sgn]
    have hwalk : ∀ {u v : G}, H.Walk u v → ∀ a : G,
        sgn (c (a * v)) * sgn (c (a * u)) = sgn (c v) * sgn (c u) := by
      intro u v p
      induction p with
      | nil =>
          intro a
          rw [← sq, Int.units_sq, ← sq, Int.units_sq]
      | @cons u w v hadj q ih =>
          intro a
          have hadj_a : H.Adj (a * u) (a * w) :=
            (mulCayleyLeftIso S a).map_adj_iff.mpr hadj
          have hcw : sgn (c w) = -sgn (c u) := hsgn_ne (c.valid hadj)
          have hcaw : sgn (c (a * w)) = -sgn (c (a * u)) := hsgn_ne (c.valid hadj_a)
          have hq := ih a
          rw [hcw, hcaw, mul_neg, mul_neg] at hq
          exact neg_inj.mp hq
    let χ : G →* Units ℤ :=
      { toFun := fun g ↦ sgn (c g)
        map_one' := by simp [sgn]
        map_mul' := fun a b ↦ by
          obtain ⟨p⟩ := hconn 1 b
          have hp := hwalk p a
          simp only [mul_one, show sgn (c 1) = 1 from by simp [sgn]] at hp
          calc sgn (c (a * b))
              = sgn (c (a * b)) * (sgn (c a) * sgn (c a)) := by rw [← sq, Int.units_sq, mul_one]
            _ = (sgn (c (a * b)) * sgn (c a)) * sgn (c a) := (mul_assoc _ _ _).symm
            _ = sgn (c b) * sgn (c a) := by rw [hp]
            _ = sgn (c a) * sgn (c b) := mul_comm _ _ }
    have hχ1 := eq_one_of_monoidHom_units_int hcard hG χ
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (H.card_neighborFinset_eq_degree 1 ▸ hdeg 1)
    have hadj1w : H.Adj 1 w := (H.mem_neighborFinset 1 w).mp hw
    have hcw : sgn (c w) = -1 := by
      rw [hsgn_ne (c.valid hadj1w)]
      simp [sgn]
    have h1w : sgn (c w) = 1 := hχ1 w
    rw [hcw] at h1w
    exact absurd h1w (by decide)
  let ilast : Fin (Fintype.card G) := ⟨Fintype.card G - 1, by omega⟩
  let ipen : Fin (Fintype.card G) := ⟨Fintype.card G - 2, by omega⟩
  have hgt_neg_one : -1 < H.normAdjEigenvalue ilast :=
    (H.neg_one_le_normAdjEigenvalue ilast).lt_of_ne'
      (mt (hconn.normAdjEigenvalue_last_eq_neg_one_iff (by omega)).mp hnbip)
  have heq_pen : H.normAdjEigenvalue ilast = H.normAdjEigenvalue ipen := by
    by_contra hne
    have hlt : H.normAdjEigenvalue ilast < H.normAdjEigenvalue ipen :=
      (H.normAdjEigenvalue_antitone (Fin.mk_le_mk.mpr (by omega))).lt_of_ne hne
    have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card G) ↦
        H.normAdjEigenvalue i = H.normAdjEigenvalue ilast) = {ilast} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hi ↦ ?_, fun hi ↦ hi ▸ rfl⟩
      by_contra hne_i
      have hle_pen : i ≤ ipen := by
        have hilt := i.is_lt
        have hne_val : i.val ≠ Fintype.card G - 1 := fun hv ↦ hne_i (Fin.ext hv)
        exact Fin.mk_le_mk.mpr (by omega)
      linarith [H.normAdjEigenvalue_antitone hle_pen, hi]
    have hsimple :
        Module.finrank ℝ
          (Module.End.eigenspace H.normWalkMatrix.toLin' (H.normAdjEigenvalue ilast)) = 1 := by
      rw [finrank_eigenspace_normWalkMatrix_eq_card_filter H hdeg, hfilt, Finset.card_singleton]
    have hmu1 : H.normAdjEigenvalue ilast = 1 :=
      mulCayley_eq_one_of_simple_eigenvalue hgen hG hcard hsimple
    have hle1 : H.normAdjEigenvalue ilast ≤ H.normAdjEigenvalue ⟨1, by omega⟩ :=
      H.normAdjEigenvalue_antitone (Fin.mk_le_mk.mpr (by omega))
    linarith [hconn.normAdjEigenvalue_one_lt_one (by omega)]
  exact ⟨hnbip, hgt_neg_one, heq_pen⟩

/-- Counterexample showing sharpness of `3 ≤ Fintype.card G` for simple groups: on
`G := Multiplicative (ZMod 2)` with `S := {Multiplicative.ofAdd 1}`, `G` is a simple group and
`mulCayley S` is connected (`Subgroup.closure S = ⊤`), yet `mulCayley S` is bipartite with
`cheegerConstant = 1` and smallest eigenvalue `μ₁ = -1`. -/
theorem zmod_two_mulCayley_bipartite_counterexample :
    let G := Multiplicative (ZMod 2)
    let S : Set G := {Multiplicative.ofAdd 1}
    IsSimpleGroup G ∧ Subgroup.closure S = ⊤ ∧ (mulCayley S).Connected ∧
      (mulCayley S).IsBipartite ∧ (mulCayley S).cheegerConstant = 1 ∧
      (mulCayley S).normAdjEigenvalue ⟨1, by decide⟩ = -1 := by
  intro G S
  have hsimple : IsSimpleGroup G :=
    isSimpleGroup_of_prime_card (hp := ⟨Nat.prime_two⟩) (by rw [Nat.card_eq_fintype_card]; decide)
  have hgen : Subgroup.closure S = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro x
    rcases (by revert x; decide : x = 1 ∨ x = Multiplicative.ofAdd 1) with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Set.mem_singleton _)
  have hconn : (mulCayley S).Connected := mulCayley_connected_iff.mpr hgen
  let e : mulCayley S ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := Multiplicative.toAdd
      map_rel_iff' := by
        intro a b
        revert a b
        decide }
  have hbip : (mulCayley S).IsBipartite :=
    ⟨(Coloring.mk id fun {_ _} hadj ↦ hadj).comp e.toHom⟩
  have hcc : (mulCayley S).cheegerConstant = 1 :=
    e.cheegerConstant_eq.symm.trans cheegerConstant_top_fin_two.1
  have hmu : (mulCayley S).normAdjEigenvalue ⟨1, by decide⟩ = -1 := by
    have heq := e.normAdjEigenvalue_eq ⟨1, by decide⟩
    have htop : (⊤ : SimpleGraph (Fin 2)).normAdjEigenvalue ⟨1, by decide⟩ = -1 := by
      change (⊤ : SimpleGraph (Fin 2)).normAdjEigenvalue 1 = -1
      rw [normAdjEigenvalue_top_fin_two]
      norm_num
    have hidx : finCongr (Fintype.card_congr e.toEquiv).symm ⟨1, by decide⟩ = ⟨1, by decide⟩ :=
      Fin.ext rfl
    rw [hidx] at heq
    exact heq.symm.trans htop
  exact ⟨hsimple, hgen, hconn, hbip, hcc, hmu⟩

/-- Counterexample showing sharpness of `3 ≤ Fintype.card G` for odd-order groups: on `G := Unit`
with `S := ∅`, `Fintype.card Unit = 1` is odd and `mulCayley S` is connected
(`Subgroup.closure S = ⊤`), yet `Fintype.card Unit < 2`. -/
theorem unit_mulCayley_odd_card_counterexample :
    let S : Set Unit := ∅
    Odd (Fintype.card Unit) ∧ Subgroup.closure S = ⊤ ∧
      (mulCayley S).Connected ∧ Fintype.card Unit < 2 := by
  intro S
  have hgen : Subgroup.closure S = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro u
    exact Subsingleton.elim 1 u ▸ Subgroup.one_mem _
  exact ⟨⟨0, by simp⟩, hgen, mulCayley_connected_iff.mpr hgen, by simp⟩

/-- Concrete odd-order simple abelian Cayley witness: on `G := Multiplicative (ZMod 3)` with
`S := {Multiplicative.ofAdd 1}`, `G` is simple of odd order `3`, `S` generates `G`, `mulCayley S`
is non-bipartite, and `(mulCayley S).cheegerConstant = 1`. -/
theorem zmod_three_mulCayley_witness :
    let G := Multiplicative (ZMod 3)
    let S : Set G := {Multiplicative.ofAdd 1}
    Odd (Fintype.card G) ∧ IsSimpleGroup G ∧ 3 ≤ Fintype.card G ∧
      Subgroup.closure S = ⊤ ∧ ¬ (mulCayley S).IsBipartite ∧
      (mulCayley S).cheegerConstant = 1 := by
  intro G S
  have hcard : 3 ≤ Fintype.card G := by decide
  have hodd : Odd (Fintype.card G) := ⟨1, by decide⟩
  have hsimple : IsSimpleGroup G :=
    isSimpleGroup_of_prime_card (hp := ⟨Nat.prime_three⟩) (by rw [Nat.card_eq_fintype_card]; decide)
  have hgen : Subgroup.closure S = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro x
    have h1 : Multiplicative.ofAdd (1 : ZMod 3) ∈ Subgroup.closure S :=
      Subgroup.subset_closure (Set.mem_singleton _)
    rcases (by revert x; decide :
        x = 1 ∨ x = Multiplicative.ofAdd 1 ∨
          x = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) with rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact h1
    · exact Subgroup.mul_mem _ h1 h1
  have hnbip : ¬ (mulCayley S).IsBipartite :=
    (mulCayley_not_isBipartite_and_normAdjEigenvalue_last_eq_penultimate hgen
      (Or.inl hsimple) hcard).1
  let e : mulCayley S ≃g (⊤ : SimpleGraph (Fin 3)) :=
    { toEquiv := Multiplicative.toAdd
      map_rel_iff' := by
        intro a b
        revert a b
        decide }
  have hcc : (mulCayley S).cheegerConstant = 1 :=
    e.cheegerConstant_eq.symm.trans cheegerConstant_top_fin_three.1
  exact ⟨hodd, hsimple, hcard, hgen, hnbip, hcc⟩

/-- Concrete non-abelian simple even-order Cayley witness: on `alternatingGroup (Fin 5)` with
generators `g₂ = (0 1)(2 3)` and `g₅ = (0 1 2 3 4)`, the group is simple, non-abelian, and of even
order `60 ≥ 3`, `S = {g₂, g₅}` generates `alternatingGroup (Fin 5)`, and `mulCayley S` is a
non-complete, non-bipartite connected Cayley graph. -/
theorem alternatingGroup_five_mulCayley_witness :
    let g₂ : alternatingGroup (Fin 5) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
          Equiv.Perm.sign_swap (by decide)]
        decide⟩
    let g₅ : alternatingGroup (Fin 5) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_mul,
          Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
          Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
        decide⟩
    let S : Set (alternatingGroup (Fin 5)) := {g₂, g₅}
    IsSimpleGroup (alternatingGroup (Fin 5)) ∧
      ¬ Odd (Fintype.card (alternatingGroup (Fin 5))) ∧
      (¬ ∀ a b : alternatingGroup (Fin 5), a * b = b * a) ∧
      3 ≤ Fintype.card (alternatingGroup (Fin 5)) ∧
      Subgroup.closure S = ⊤ ∧
      mulCayley S ≠ ⊤ ∧
      ¬ (mulCayley S).IsBipartite := by
  classical
  intro g₂ g₅ S
  have hg₂_val : ∀ i : Fin 5, (g₂ : Equiv.Perm (Fin 5)) i = ![1, 0, 3, 2, 4] i := fun i ↦ by
    fin_cases i <;> simp [g₂, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have hg₅_val : ∀ i : Fin 5, (g₅ : Equiv.Perm (Fin 5)) i = ![1, 2, 3, 4, 0] i := fun i ↦ by
    fin_cases i <;> simp [g₅, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have hg₃_0 : ((g₂ * g₅ : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) 0 = 0 := by
    simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, hg₂_val, hg₅_val]
  have hg₃_1 : ((g₂ * g₅ : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) 1 = 3 := by
    simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, hg₂_val, hg₅_val]
  have hcard60 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
    have h2 := two_mul_card_alternatingGroup (α := Fin 5)
    rw [Fintype.card_perm, Fintype.card_fin] at h2
    have hfac : Nat.factorial 5 = 120 := by decide
    omega
  have hnodd : ¬ Odd (Fintype.card (alternatingGroup (Fin 5))) := by
    rw [hcard60]
    rintro ⟨k, hk⟩
    omega
  have hcard3 : 3 ≤ Fintype.card (alternatingGroup (Fin 5)) := by
    rw [hcard60]
    omega
  have hnonab : ¬ ∀ a b : alternatingGroup (Fin 5), a * b = b * a := by
    intro hab
    have heq : ((g₂ * g₅ : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) 0 =
        ((g₅ * g₂ : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) 0 :=
      congrArg (fun x : alternatingGroup (Fin 5) ↦ (x : Equiv.Perm (Fin 5)) 0) (hab g₂ g₅)
    rw [hg₃_0] at heq
    simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, hg₂_val, hg₅_val] at heq
  have hgen : Subgroup.closure S = ⊤ := by
    let H := Subgroup.closure S
    have hg₂_mem : g₂ ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
    have hg₅_mem : g₅ ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    let h₂ : H := ⟨g₂, hg₂_mem⟩
    let h₅ : H := ⟨g₅, hg₅_mem⟩
    let h₃ : H := ⟨g₂ * g₅, H.mul_mem hg₂_mem hg₅_mem⟩
    have hg₂_sq : (g₂ : Equiv.Perm (Fin 5)) ^ 2 = 1 :=
      Equiv.Perm.ext fun i ↦ by fin_cases i <;> simp [sq, Equiv.Perm.mul_apply, hg₂_val]
    have hh₂_sq : h₂ ^ 2 = 1 := Subtype.ext <| Subtype.ext <| by
      simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using hg₂_sq
    have hh₂_ne : h₂ ≠ 1 := fun h ↦ by
      have h0 : (g₂ : Equiv.Perm (Fin 5)) 0 = (1 : Equiv.Perm (Fin 5)) 0 :=
        congrArg (fun x : H ↦ (x.1 : Equiv.Perm (Fin 5)) 0) h
      simp [hg₂_val] at h0
    have hg₅_pow : (g₅ : Equiv.Perm (Fin 5)) ^ 5 = 1 :=
      Equiv.Perm.ext fun i ↦ by fin_cases i <;> simp [pow_succ, Equiv.Perm.mul_apply, hg₅_val]
    have hh₅_pow : h₅ ^ 5 = 1 := Subtype.ext <| Subtype.ext <| by
      simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using hg₅_pow
    have hh₅_ne : h₅ ≠ 1 := fun h ↦ by
      have h0 : (g₅ : Equiv.Perm (Fin 5)) 0 = (1 : Equiv.Perm (Fin 5)) 0 :=
        congrArg (fun x : H ↦ (x.1 : Equiv.Perm (Fin 5)) 0) h
      simp [hg₅_val] at h0
    have hg₃_pow : ((g₂ * g₅ : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) ^ 3 = 1 :=
      Equiv.Perm.ext fun i ↦ by
        fin_cases i <;>
          simp [pow_succ, Subgroup.coe_mul, Equiv.Perm.mul_apply, hg₂_val, hg₅_val]
    have hh₃_pow : h₃ ^ 3 = 1 := Subtype.ext <| Subtype.ext <| by
      simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using hg₃_pow
    have hh₃_ne : h₃ ≠ 1 := fun h ↦ by
      have h1 : ((g₂ * g₅ : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) 1 =
          (1 : Equiv.Perm (Fin 5)) 1 :=
        congrArg (fun x : H ↦ (x.1 : Equiv.Perm (Fin 5)) 1) h
      rw [hg₃_1] at h1
      simp at h1
    have hdvd2 : 2 ∣ Nat.card H := by
      have hd := orderOf_dvd_natCard h₂
      rwa [orderOf_eq_prime hh₂_sq hh₂_ne (hp := ⟨Nat.prime_two⟩)] at hd
    have hdvd3 : 3 ∣ Nat.card H := by
      have hd := orderOf_dvd_natCard h₃
      rwa [orderOf_eq_prime hh₃_pow hh₃_ne (hp := ⟨Nat.prime_three⟩)] at hd
    have hdvd5 : 5 ∣ Nat.card H := by
      have hd := orderOf_dvd_natCard h₅
      rwa [orderOf_eq_prime hh₅_pow hh₅_ne (hp := ⟨by decide⟩)] at hd
    have hdvd6 : 6 ∣ Nat.card H :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) hdvd2 hdvd3
    have hdvd30 : 30 ∣ Nat.card H :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 6 5) hdvd6 hdvd5
    have hmul_idx : H.index * Nat.card H = 60 := by
      rw [H.index_mul_card, Nat.card_eq_fintype_card, hcard60]
    obtain ⟨q, hq⟩ := hdvd30
    rw [hq] at hmul_idx
    have hq_pos : 0 < q := by
      rcases q with _ | q
      · rw [mul_zero, mul_zero] at hmul_idx; omega
      · omega
    have hidx_pos : 0 < H.index := by
      rcases h : H.index with _ | k
      · rw [h, zero_mul] at hmul_idx; omega
      · omega
    have hidx_le : H.index * 30 ≤ H.index * (30 * q) :=
      Nat.mul_le_mul_left H.index (Nat.le_mul_of_pos_right 30 hq_pos)
    have hidx_cases : H.index = 1 ∨ H.index = 2 := by omega
    rcases hidx_cases with hidx1 | hidx2
    · exact Subgroup.index_eq_one.mp hidx1
    · have _ : H.Normal := H.normal_of_index_eq_two hidx2
      rcases (alternatingGroup.isSimpleGroup (by simp)).eq_bot_or_eq_top_of_normal H with
        hbot | htop
      · rw [hbot, Subgroup.card_bot] at hq
        omega
      · exact htop
  have hne_top : mulCayley S ≠ ⊤ := by
    intro htop
    have h1_ne : (1 : alternatingGroup (Fin 5)) ≠ g₂ * g₅ := fun h ↦ by
      have h1 : (1 : Equiv.Perm (Fin 5)) 1 =
          ((g₂ * g₅ : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) 1 :=
        congrArg (fun x : alternatingGroup (Fin 5) ↦ (x : Equiv.Perm (Fin 5)) 1) h
      rw [hg₃_1] at h1
      simp at h1
    have hadj : (mulCayley S).Adj 1 (g₂ * g₅) := by
      rw [htop]
      exact h1_ne
    obtain ⟨_, hmem | hmem⟩ := (mulCayley_adj S 1 (g₂ * g₅)).mp hadj
    · rw [inv_one, one_mul] at hmem
      rcases hmem with heq | heq
      · have h0 := congrArg (fun x : alternatingGroup (Fin 5) ↦ (x : Equiv.Perm (Fin 5)) 0) heq
        rw [hg₃_0, hg₂_val 0] at h0
        simp at h0
      · have h0 := congrArg (fun x : alternatingGroup (Fin 5) ↦ (x : Equiv.Perm (Fin 5)) 0)
          (Set.mem_singleton_iff.mp heq)
        rw [hg₃_0, hg₅_val 0] at h0
        simp at h0
    · rw [mul_one] at hmem
      rcases hmem with heq | heq
      · have hmul : (1 : alternatingGroup (Fin 5)) = g₂ * (g₂ * g₅) :=
          (inv_mul_cancel (g₂ * g₅)).symm.trans (congrArg (· * (g₂ * g₅)) heq)
        have h0 := congrArg (fun x : alternatingGroup (Fin 5) ↦ (x : Equiv.Perm (Fin 5)) 0) hmul
        rw [OneMemClass.coe_one, Subgroup.coe_mul, Equiv.Perm.mul_apply, hg₃_0, hg₂_val 0] at h0
        simp at h0
      · have hmul : (1 : alternatingGroup (Fin 5)) = g₅ * (g₂ * g₅) :=
          (inv_mul_cancel (g₂ * g₅)).symm.trans
            (congrArg (· * (g₂ * g₅)) (Set.mem_singleton_iff.mp heq))
        have h0 := congrArg (fun x : alternatingGroup (Fin 5) ↦ (x : Equiv.Perm (Fin 5)) 0) hmul
        rw [OneMemClass.coe_one, Subgroup.coe_mul, Equiv.Perm.mul_apply, hg₃_0, hg₅_val 0] at h0
        simp at h0
  have hnbip : ¬ (mulCayley S).IsBipartite :=
    (mulCayley_not_isBipartite_and_normAdjEigenvalue_last_eq_penultimate hgen
      (Or.inl (alternatingGroup.isSimpleGroup (by simp))) hcard3).1
  exact ⟨alternatingGroup.isSimpleGroup (by simp), hnodd, hnonab, hcard3, hgen, hne_top, hnbip⟩

end CayleyGraphs

end Papers.arxiv_2310_17520
