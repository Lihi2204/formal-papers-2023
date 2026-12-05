module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Curry, Washington Mio, Tom Needham,
   Osman Berat Okutan, Florian Russold, "Stability and Approximations for Decorated Reeb
   Spaces", arXiv:2312.01982, https://arxiv.org/abs/2312.01982. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_01982/README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.Interleaving
public import PaperLib.AlgebraicTopology.PersistentHomology.SublevelStability
public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity
public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import PaperLib.Geometry.Metric.GromovHausdorff.Correspondence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Topology.EMetricSpace.Defs
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps

import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# 2-Parameter Vietoris-Rips Filtrations, Homotopy Interleavings, and 1-Parameter Slice Stability

This module formalizes the multiparameter simplicial and homological persistence stability pipeline
from Section 2.4 (lines 330–345) and Section 3.3 (lines 446–495) of Curry, Mio, Needham, Okutan,
and Russold, *Stability and Approximations for Decorated Reeb Spaces* (`arXiv:2312.01982`), in
Lean with standard axioms:

1. **2-parameter simplicial filtrations and Vietoris-Rips sublevel filtrations**
   (`SimplicialFiltration2D`, `twoParamVRFiltration`): for a real-valued function
   $f : X \to \mathbb{R}$ on a pseudometric space $X$, the functor
   $(t, u) \mapsto S_f^{t, u} = \mathrm{VR}^t(\{x \in X \mid f(x) \le u\})$ on
   $\mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0}$.
2. **$(r, s)$-homotopy interleavings of 2-parameter simplicial filtrations**
   (`SimplicialHomotopyInterleaving`): bidegree-shifted simplicial maps commuting on active
   vertices with filtration inclusions whose two-step composites are homotopic on weak geometric
   realizations to the $(2r, 2s)$-shift inclusions, together with reflexivity and symmetry.
3. **Correspondence stability of 2-parameter Vietoris-Rips filtrations**
   (`simplicialHomotopyInterleavingOfCorrespondence`,
   `nonempty_simplicialHomotopyInterleaving_of_correspondence`): an $(r, s)$-correspondence between
   $(X, f)$ and $(Y, g)$ induces a $(2r, s)$-homotopy interleaving between $S_f^{*,*}$ and
   $S_g^{*,*}$ via simplicial contiguity.
4. **Homotopy invariance of persistent singular homology** (`vertexRealizationFunctor`,
   `simplicialPHFunctor`, `twoParamPH`, `interleavingOfSimplicialHomotopyInterleaving`,
   `twoParamPHInterleavingOfCorrespondence`): passing to weak geometric realizations of
   active-vertex complexes and applying singular homology turns an $(r, s)$-homotopy interleaving of
   simplicial filtrations into a strict $(r, s)$-interleaving of 2-parameter persistence modules.
5. **1-parameter persistence modules, slice barcodes, and slice stability**
   (`PersistenceModule1D`, `nnrealInterleavingDist`, `instPseudoEMetricSpacePersistenceModule1D`,
   `sliceBarcode`, `sliceInterleaving`, `edist_sliceBarcode_le`, `edist_sliceBarcode_le_of_real`,
   `oneParamVRSublevelFiltration`, `oneParamVRSublevelPH_eq_sliceBarcode`): the extended
   interleaving pseudometric on 1-parameter persistence modules, the affine slice functor
   $B_P^{\lambda, c}(t) = P^{t, \lambda t + c}$, its $\max(r, s / \lambda)$ interleaving stability
   for $\lambda > 0$, the definitional identification (`rfl`) of the 1-parameter Vietoris-Rips
   sublevel persistent homology with the $(\lambda, c)$-slice of $PH_k(S_h^{*,*})$, and concrete
   separation and sharpness witnesses over $\mathrm{ModuleCat}(\mathbb{Z}/2\mathbb{Z})$ and
   $\{0, 1\} \subset \mathbb{R}$.

## Main declarations

- `Papers.arxiv_2312_01982.SimplicialFiltration2D`,
  `Papers.arxiv_2312_01982.twoParamVRFiltration`: 2-parameter simplicial filtrations on
  `ℝ≥0 × ℝ≥0` and the Vietoris-Rips sublevel filtration $S_f^{*,*}$.
- `Papers.arxiv_2312_01982.SimplicialHomotopyInterleaving`,
  `Papers.arxiv_2312_01982.simplicialHomotopyInterleavingOfCorrespondence`,
  `Papers.arxiv_2312_01982.nonempty_simplicialHomotopyInterleaving_of_correspondence`:
  $(r, s)$-homotopy interleavings and correspondence stability of $S_f^{*,*}$.
- `Papers.arxiv_2312_01982.vertexRealizationFunctor`,
  `Papers.arxiv_2312_01982.simplicialPHFunctor`,
  `Papers.arxiv_2312_01982.twoParamPH`,
  `Papers.arxiv_2312_01982.interleavingOfSimplicialHomotopyInterleaving`,
  `Papers.arxiv_2312_01982.twoParamPHInterleavingOfCorrespondence`: functorial weak realization,
  persistent singular homology, and homotopy invariance from homotopy interleavings to module
  interleavings.
- `Papers.arxiv_2312_01982.PersistenceModule1D`,
  `Papers.arxiv_2312_01982.nnrealInterleavingDist`,
  `Papers.arxiv_2312_01982.instPseudoEMetricSpacePersistenceModule1D`,
  `Papers.arxiv_2312_01982.sliceBarcode`,
  `Papers.arxiv_2312_01982.sliceInterleaving`,
  `Papers.arxiv_2312_01982.edist_sliceBarcode_le`,
  `Papers.arxiv_2312_01982.edist_sliceBarcode_le_of_real`: 1-parameter persistence modules with
  their extended interleaving pseudometric and $(\lambda, c)$-slice stability.
- `Papers.arxiv_2312_01982.oneParamVRSublevelFiltration`,
  `Papers.arxiv_2312_01982.oneParamVRSublevelPH_eq_sliceBarcode`,
  `Papers.arxiv_2312_01982.edist_oneParamVRSublevelPH_eq_zero`,
  `Papers.arxiv_2312_01982.edist_oneParamVRSublevelPH_le_of_correspondence`: definitional and
  metric equivalence between 1-parameter Vietoris-Rips sublevel persistent homology and the
  $(\lambda, c)$-slice of 2-parameter persistent homology.
- `Papers.arxiv_2312_01982.rayIndicatorModule1D`,
  `Papers.arxiv_2312_01982.bidegreeIndicatorModule2D`,
  `Papers.arxiv_2312_01982.edist_rayIndicatorModule1D_add`,
  `Papers.arxiv_2312_01982.edist_sliceBarcode_bidegreeIndicatorModule2D_zero`,
  `Papers.arxiv_2312_01982.finTwoStepField_simplicialAndPH_nonvacuity`: concrete separation,
  bound-sharpness, and correspondence non-vacuity benchmarks.

## Source correspondence

In `socg_submission.tex` (`arXiv:2312.01982`):
- Section 2.4 (, lines 330–345, ,
  Remark 9): `SimplicialFiltration2D`, `PersistenceModule1D`, `nnrealInterleavingDist`,
  `instPseudoEMetricSpacePersistenceModule1D`, `oneParamVRSublevelFiltration`.
- Section 3.3, Definition 17 (lines 450–452): `twoParamVRFiltration`, `twoParamVRFiltration_def`,
  `twoParamVRFiltration_obj`, `twoParamVRFiltration_map`, `mem_twoParamVRFiltration_obj_iff`.
- Section 3.3, Definition 18 (lines 457–459): `le_add_twice_nnreal`,
  `SimplicialHomotopyInterleaving`, `SimplicialHomotopyInterleaving.refl`,
  `SimplicialHomotopyInterleaving.symm`.
- Section 3.3, Proposition 19 (, lines 461–466):
  `simplicialHomotopyInterleavingOfCorrespondence`,
  `nonempty_simplicialHomotopyInterleaving_of_correspondence`.
- Section 3.3, Homotopy invariance of persistent homology (lines 468–469):
  `vertexRealizationFunctor`, `simplicialPHFunctor`, `twoParamPH`,
  `interleavingOfSimplicialHomotopyInterleaving`, `twoParamPHInterleavingOfCorrespondence`.
- Section 3.3, Definition 20 & line 494 (lines 472–474, 494): `sliceRayFunctor`, `sliceBarcode`,
  `oneParamVRSublevelPH_eq_sliceBarcode`, `oneParamVRSublevelPHIsoSliceBarcode`,
  `edist_oneParamVRSublevelPH_eq_zero`.
- Section 3.3, Proposition 21 (, lines 478–492):
  `sliceInterleaving`, `edist_sliceBarcode_le_coe`, `edist_sliceBarcode_le`,
  `edist_sliceBarcode_le_of_real`, `edist_oneParamVRSublevelPH_le_of_correspondence`.

## Formalization Notes

None.
-/

public section

open scoped NNReal ENNReal
open CategoryTheory

universe w v u u'

namespace Papers.arxiv_2312_01982

attribute [local instance] Classical.decEq

/-! ### 1. 2-Parameter Simplicial Filtrations and Vietoris-Rips Sublevel Bifiltrations -/

section TwoParamVRFiltration

/-- A 2-parameter simplicial filtration on an ambient vertex type `X`, modeled as a functor from
the product poset `ℝ≥0 × ℝ≥0` (with its thin preorder category structure) to
`PreAbstractSimplicialComplex X`. -/
abbrev SimplicialFiltration2D (X : Type u) :=
  PaperLib.CategoryTheory.Preorder.Diagram (ℝ≥0 × ℝ≥0) (PreAbstractSimplicialComplex X)

/-- Two-step shift inequality `q ≤ q + (r, s) + (r, s)` in `ℝ≥0 × ℝ≥0` matching
`CategoryTheory.Interleaving`. -/
lemma le_add_twice_nnreal (q : ℝ≥0 × ℝ≥0) (r s : ℝ≥0) :
    q ≤ q + (r, s) + (r, s) :=
  (le_add_of_nonneg_right (Prod.mk_le_mk.mpr ⟨zero_le, zero_le⟩)).trans
    (le_add_of_nonneg_right (Prod.mk_le_mk.mpr ⟨zero_le, zero_le⟩))

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- The 2-parameter Vietoris-Rips sublevel filtration $S_f^{*,*}$ associated to a real-valued
function $f : X \to \mathbb{R}$ on a pseudometric space $X$, sending
$(t, u) \in \mathbb{R}_{\ge 0}^2$ to $\mathrm{VR}^t(\{x \in X \mid f(x) \le u\})$. -/
@[expose] def twoParamVRFiltration {X : Type u} [PseudoMetricSpace X] (f : X → ℝ) :
    SimplicialFiltration2D X where
  obj q := PaperLib.PreAbstractSimplicialComplex.functionRips f (q.1 : ℝ) (q.2 : ℝ)
  map h := by
    exact homOfLE (PaperLib.PreAbstractSimplicialComplex.functionRips_mono f
      (NNReal.coe_le_coe.mpr h.le.1) (NNReal.coe_le_coe.mpr h.le.2))

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Definitional unfolding of `twoParamVRFiltration`. -/
lemma twoParamVRFiltration_def {X : Type u} [PseudoMetricSpace X] (f : X → ℝ) :
    twoParamVRFiltration f =
      { obj := fun q ↦ PaperLib.PreAbstractSimplicialComplex.functionRips f (q.1 : ℝ) (q.2 : ℝ)
        map := fun h ↦ homOfLE (PaperLib.PreAbstractSimplicialComplex.functionRips_mono f
          (NNReal.coe_le_coe.mpr h.le.1) (NNReal.coe_le_coe.mpr h.le.2)) } :=
  rfl

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
@[simp, grind =]
lemma twoParamVRFiltration_obj {X : Type u} [PseudoMetricSpace X] (f : X → ℝ)
    (q : ℝ≥0 × ℝ≥0) :
    (twoParamVRFiltration f).obj q =
      PaperLib.PreAbstractSimplicialComplex.functionRips f (q.1 : ℝ) (q.2 : ℝ) :=
  rfl

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
@[simp]
lemma twoParamVRFiltration_map {X : Type u} [PseudoMetricSpace X] (f : X → ℝ)
    {q₁ q₂ : ℝ≥0 × ℝ≥0} (h : q₁ ⟶ q₂) :
    (twoParamVRFiltration f).map h =
      homOfLE (PaperLib.PreAbstractSimplicialComplex.functionRips_mono f
        (NNReal.coe_le_coe.mpr h.le.1) (NNReal.coe_le_coe.mpr h.le.2)) :=
  rfl

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Face membership characterization for `(twoParamVRFiltration f).obj q`: a finite subset `σ` of
`X` belongs to $S_f^{t, u}$ if and only if `σ` is nonempty, has pairwise distances at most `q.1`,
and satisfies `f x ≤ q.2` on `σ`. -/
theorem mem_twoParamVRFiltration_obj_iff {X : Type u} [PseudoMetricSpace X] {f : X → ℝ}
    {q : ℝ≥0 × ℝ≥0} {σ : Finset X} :
    σ ∈ (twoParamVRFiltration f).obj q ↔
      σ.Nonempty ∧ (∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ (q.1 : ℝ)) ∧ ∀ x ∈ σ, f x ≤ (q.2 : ℝ) :=
  Iff.rfl

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Active-vertex characterization for `(twoParamVRFiltration f).obj q`: `x` is an active vertex of
$S_f^{t, u}$ if and only if `f x ≤ q.2`. -/
theorem mem_vertices_twoParamVRFiltration_obj_iff {X : Type u} [PseudoMetricSpace X] {f : X → ℝ}
    {q : ℝ≥0 × ℝ≥0} {x : X} :
    x ∈ ((twoParamVRFiltration f).obj q).vertices ↔ f x ≤ (q.2 : ℝ) := by
  rw [PreAbstractSimplicialComplex.mem_vertices, twoParamVRFiltration_obj,
    PaperLib.PreAbstractSimplicialComplex.singleton_mem_functionRips_iff_of_nonneg f
      (NNReal.coe_nonneg q.1)]

end TwoParamVRFiltration

/-! ### 2. $(r, s)$-Homotopy Interleavings of 2-Parameter Simplicial Filtrations -/

section SimplicialHomotopyInterleaving

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- An $(r, s)$-homotopy interleaving between 2-parameter simplicial filtrations `S` and `T`
consists of bidegree-shifted simplicial maps `φ q : S.obj q → T.obj (q + (r, s))` and
`ψ q : T.obj q → S.obj (q + (r, s))` that commute with structure inclusions on active vertices and
whose two-step compositions are homotopic on weak geometric realizations of active-vertex complexes
to the $(2r, 2s)$-shift structure inclusions. -/
structure SimplicialHomotopyInterleaving {X : Type u} {Y : Type u'}
    (S : SimplicialFiltration2D X) (T : SimplicialFiltration2D Y) (r s : ℝ≥0) where
  /-- Forward family of simplicial maps `S^{t, u} → T^{t + r, u + s}`. -/
  φ : ∀ q : ℝ≥0 × ℝ≥0,
    PreAbstractSimplicialComplex.SimplicialMap (S.obj q) (T.obj (q + (r, s)))
  /-- Backward family of simplicial maps `T^{t, u} → S^{t + r, u + s}`. -/
  ψ : ∀ q : ℝ≥0 × ℝ≥0,
    PreAbstractSimplicialComplex.SimplicialMap (T.obj q) (S.obj (q + (r, s)))
  /-- Commutativity of `φ` with structure inclusions on active vertices for `q₁ ≤ q₂`. -/
  naturality_φ : ∀ {q₁ q₂ : ℝ≥0 × ℝ≥0}, q₁ ≤ q₂ →
    ∀ ⦃x : X⦄, x ∈ (S.obj q₁).vertices → φ q₂ x = φ q₁ x
  /-- Commutativity of `ψ` with structure inclusions on active vertices for `q₁ ≤ q₂`. -/
  naturality_ψ : ∀ {q₁ q₂ : ℝ≥0 × ℝ≥0}, q₁ ≤ q₂ →
    ∀ ⦃y : Y⦄, y ∈ (T.obj q₁).vertices → ψ q₂ y = ψ q₁ y
  /-- Left homotopy triangle on weak geometric realizations of active-vertex complexes. -/
  homotopic_ψ_φ : ∀ q : ℝ≥0 × ℝ≥0,
    ContinuousMap.Homotopic
      ((ψ (q + (r, s))).comp (φ q)).onVertexComplex.realizationMap
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (leOfHom (S.map (homOfLE (le_add_twice_nnreal q r s))))).onVertexComplex.realizationMap
  /-- Right homotopy triangle on weak geometric realizations of active-vertex complexes. -/
  homotopic_φ_ψ : ∀ q : ℝ≥0 × ℝ≥0,
    ContinuousMap.Homotopic
      ((φ (q + (r, s))).comp (ψ q)).onVertexComplex.realizationMap
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (leOfHom (T.map (homOfLE (le_add_twice_nnreal q r s))))).onVertexComplex.realizationMap

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Reflexive $(0, 0)$-homotopy interleaving of any 2-parameter simplicial filtration `S` with
itself. -/
noncomputable def SimplicialHomotopyInterleaving.refl {X : Type u} (S : SimplicialFiltration2D X) :
    SimplicialHomotopyInterleaving S S 0 0 where
  φ q := PreAbstractSimplicialComplex.SimplicialMap.inclusion
    (leOfHom (S.map (homOfLE (show q ≤ q + (0, 0) by simp))))
  ψ q := PreAbstractSimplicialComplex.SimplicialMap.inclusion
    (leOfHom (S.map (homOfLE (show q ≤ q + (0, 0) by simp))))
  naturality_φ := by intro _ _ _ _ _; simp
  naturality_ψ := by intro _ _ _ _ _; simp
  homotopic_ψ_φ q := by
    have heq :
        ((PreAbstractSimplicialComplex.SimplicialMap.inclusion
            (leOfHom (S.map (homOfLE (show q + (0, 0) ≤ q + (0, 0) + (0, 0) by simp))))).comp
          (PreAbstractSimplicialComplex.SimplicialMap.inclusion
            (leOfHom (S.map (homOfLE (show q ≤ q + (0, 0) by simp)))))) =
        PreAbstractSimplicialComplex.SimplicialMap.inclusion
          (leOfHom (S.map (homOfLE (le_add_twice_nnreal q 0 0)))) :=
      DFunLike.ext _ _ fun _ ↦ by simp
    rw [heq]
  homotopic_φ_ψ q := by
    have heq :
        ((PreAbstractSimplicialComplex.SimplicialMap.inclusion
            (leOfHom (S.map (homOfLE (show q + (0, 0) ≤ q + (0, 0) + (0, 0) by simp))))).comp
          (PreAbstractSimplicialComplex.SimplicialMap.inclusion
            (leOfHom (S.map (homOfLE (show q ≤ q + (0, 0) by simp)))))) =
        PreAbstractSimplicialComplex.SimplicialMap.inclusion
          (leOfHom (S.map (homOfLE (le_add_twice_nnreal q 0 0)))) :=
      DFunLike.ext _ _ fun _ ↦ by simp
    rw [heq]

/-- Symmetry of $(r, s)$-homotopy interleavings, swapping the forward and backward families. -/
def SimplicialHomotopyInterleaving.symm {X : Type u} {Y : Type u'}
    {S : SimplicialFiltration2D X} {T : SimplicialFiltration2D Y} {r s : ℝ≥0}
    (H : SimplicialHomotopyInterleaving S T r s) :
    SimplicialHomotopyInterleaving T S r s where
  φ := H.ψ
  ψ := H.φ
  naturality_φ := H.naturality_ψ
  naturality_ψ := H.naturality_φ
  homotopic_ψ_φ := H.homotopic_φ_ψ
  homotopic_φ_ψ := H.homotopic_ψ_φ

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- On active-vertex complexes, `H.φ` commutes strictly with structure inclusions for `q₁ ≤ q₂`. -/
theorem SimplicialHomotopyInterleaving.onVertexComplex_φ_comp_inclusion
    {X : Type u} {Y : Type u'} {S : SimplicialFiltration2D X} {T : SimplicialFiltration2D Y}
    {r s : ℝ≥0} (H : SimplicialHomotopyInterleaving S T r s)
    {q₁ q₂ : ℝ≥0 × ℝ≥0} (hq : q₁ ≤ q₂) :
    (H.φ q₂).onVertexComplex.comp
        (PreAbstractSimplicialComplex.SimplicialMap.inclusion
          (leOfHom (S.map (homOfLE hq)))).onVertexComplex =
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion
          (leOfHom (T.map (homOfLE (add_le_add_left hq (r, s)))))).onVertexComplex.comp
        (H.φ q₁).onVertexComplex := by
  refine DFunLike.ext _ _ fun v ↦ Subtype.ext ?_
  simp only [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
    PreAbstractSimplicialComplex.SimplicialMap.onVertexComplex_apply,
    PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply]
  exact H.naturality_φ hq v.2

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- On active-vertex complexes, `H.ψ` commutes strictly with structure inclusions for `q₁ ≤ q₂`. -/
theorem SimplicialHomotopyInterleaving.onVertexComplex_ψ_comp_inclusion
    {X : Type u} {Y : Type u'} {S : SimplicialFiltration2D X} {T : SimplicialFiltration2D Y}
    {r s : ℝ≥0} (H : SimplicialHomotopyInterleaving S T r s)
    {q₁ q₂ : ℝ≥0 × ℝ≥0} (hq : q₁ ≤ q₂) :
    (H.ψ q₂).onVertexComplex.comp
        (PreAbstractSimplicialComplex.SimplicialMap.inclusion
          (leOfHom (T.map (homOfLE hq)))).onVertexComplex =
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion
          (leOfHom (S.map (homOfLE (add_le_add_left hq (r, s)))))).onVertexComplex.comp
        (H.ψ q₁).onVertexComplex :=
  H.symm.onVertexComplex_φ_comp_inclusion hq

end SimplicialHomotopyInterleaving

/-! ### 3. Correspondence Stability of 2-Parameter Vietoris-Rips Filtrations -/

section SimplicialCorrespondenceStability

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
private def vrCorrespondenceSimplicialMap {X : Type u} {Y : Type u'}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → ℝ} {g : Y → ℝ} {r s : ℝ≥0}
    (F : X → Y)
    (hdist : ∀ x₁ x₂ : X, dist (F x₁) (F x₂) ≤ dist x₁ x₂ + 2 * (r : ℝ))
    (hval : ∀ x : X, g (F x) ≤ f x + (s : ℝ)) (q : ℝ≥0 × ℝ≥0) :
    PreAbstractSimplicialComplex.SimplicialMap
      ((twoParamVRFiltration f).obj q) ((twoParamVRFiltration g).obj (q + (2 * r, s))) where
  toFun := F
  map_face' σ hσ := by
    rcases mem_twoParamVRFiltration_obj_iff.mp hσ with ⟨hne, hd, hf⟩
    refine mem_twoParamVRFiltration_obj_iff.mpr ⟨hne.image F, ?_, ?_⟩
    · intro y₁ hy₁ y₂ hy₂
      rcases Finset.mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨x₂, hx₂, rfl⟩
      calc
        dist (F x₁) (F x₂) ≤ dist x₁ x₂ + 2 * (r : ℝ) := hdist x₁ x₂
        _ ≤ (q.1 : ℝ) + 2 * (r : ℝ) := add_le_add_left (hd x₁ hx₁ x₂ hx₂) (2 * (r : ℝ))
        _ = (((q + (2 * r, s)).1 : ℝ≥0) : ℝ) := by
          simp only [Prod.fst_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      calc
        g (F x) ≤ f x + (s : ℝ) := hval x
        _ ≤ (q.2 : ℝ) + (s : ℝ) := add_le_add_left (hf x hx) (s : ℝ)
        _ = (((q + (2 * r, s)).2 : ℝ≥0) : ℝ) := by
          simp only [Prod.snd_add, NNReal.coe_add]

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
@[simp]
private lemma vrCorrespondenceSimplicialMap_apply {X : Type u} {Y : Type u'}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → ℝ} {g : Y → ℝ} {r s : ℝ≥0}
    (F : X → Y)
    (hdist : ∀ x₁ x₂ : X, dist (F x₁) (F x₂) ≤ dist x₁ x₂ + 2 * (r : ℝ))
    (hval : ∀ x : X, g (F x) ≤ f x + (s : ℝ)) (q : ℝ≥0 × ℝ≥0) (x : X) :
    vrCorrespondenceSimplicialMap F hdist hval q x = F x :=
  rfl

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
private lemma vrCorrespondence_areContiguous {X : Type u} {Y : Type u'}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → ℝ} {g : Y → ℝ} {r s : ℝ≥0}
    {R : Set (X × Y)} (F : X → Y) (G : Y → X)
    (hF : ∀ x : X, (x, F x) ∈ R) (hG : ∀ y : Y, (G y, y) ∈ R)
    (hdist : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * (r : ℝ))
    (hval : ∀ p ∈ R, |f p.1 - g p.2| ≤ (s : ℝ))
    (hdistF : ∀ x₁ x₂ : X, dist (F x₁) (F x₂) ≤ dist x₁ x₂ + 2 * (r : ℝ))
    (hvalF : ∀ x : X, g (F x) ≤ f x + (s : ℝ))
    (hdistG : ∀ y₁ y₂ : Y, dist (G y₁) (G y₂) ≤ dist y₁ y₂ + 2 * (r : ℝ))
    (hvalG : ∀ y : Y, f (G y) ≤ g y + (s : ℝ)) (q : ℝ≥0 × ℝ≥0) :
    PreAbstractSimplicialComplex.AreContiguous
      ((vrCorrespondenceSimplicialMap G hdistG hvalG (q + (2 * r, s))).comp
        (vrCorrespondenceSimplicialMap F hdistF hvalF q))
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (leOfHom ((twoParamVRFiltration f).map (homOfLE (le_add_twice_nnreal q (2 * r) s))))) := by
  intro σ hσ
  rcases mem_twoParamVRFiltration_obj_iff.mp hσ with ⟨hne, hd, hf⟩
  have hmemR : ∀ z ∈ σ.image
        (⇑((vrCorrespondenceSimplicialMap G hdistG hvalG (q + (2 * r, s))).comp
          (vrCorrespondenceSimplicialMap F hdistF hvalF q))) ∪
      σ.image (⇑(PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (leOfHom ((twoParamVRFiltration f).map (homOfLE (le_add_twice_nnreal q (2 * r) s)))))),
      ∃ x ∈ σ, (z, F x) ∈ R := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz₁ | hz₂
    · rcases Finset.mem_image.mp hz₁ with ⟨x, hx, rfl⟩
      simp only [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        vrCorrespondenceSimplicialMap_apply]
      exact ⟨x, hx, hG (F x)⟩
    · rcases Finset.mem_image.mp hz₂ with ⟨x, hx, rfl⟩
      simp only [PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply]
      exact ⟨x, hx, hF x⟩
  refine mem_twoParamVRFiltration_obj_iff.mpr
    ⟨(hne.image _).mono Finset.subset_union_left, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂
    rcases hmemR z₁ hz₁ with ⟨x₁, hx₁, hR₁⟩
    rcases hmemR z₂ hz₂ with ⟨x₂, hx₂, hR₂⟩
    have hd₁ : dist z₁ z₂ ≤ dist (F x₁) (F x₂) + 2 * (r : ℝ) :=
      sub_le_iff_le_add'.mp
        ((le_abs_self (dist z₁ z₂ - dist (F x₁) (F x₂))).trans (hdist _ hR₁ _ hR₂))
    calc
      dist z₁ z₂ ≤ dist (F x₁) (F x₂) + 2 * (r : ℝ) := hd₁
      _ ≤ (dist x₁ x₂ + 2 * (r : ℝ)) + 2 * (r : ℝ) := add_le_add_left (hdistF x₁ x₂) (2 * (r : ℝ))
      _ ≤ ((q.1 : ℝ) + 2 * (r : ℝ)) + 2 * (r : ℝ) :=
        add_le_add_left (add_le_add_left (hd x₁ hx₁ x₂ hx₂) (2 * (r : ℝ))) (2 * (r : ℝ))
      _ = (((q + (2 * r, s) + (2 * r, s)).1 : ℝ≥0) : ℝ) := by
        simp only [Prod.fst_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
  · intro z hz
    rcases hmemR z hz with ⟨x, hx, hRz⟩
    have hfz : f z ≤ g (F x) + (s : ℝ) :=
      sub_le_iff_le_add'.mp ((le_abs_self (f z - g (F x))).trans (hval _ hRz))
    calc
      f z ≤ g (F x) + (s : ℝ) := hfz
      _ ≤ (f x + (s : ℝ)) + (s : ℝ) := add_le_add_left (hvalF x) (s : ℝ)
      _ ≤ ((q.2 : ℝ) + (s : ℝ)) + (s : ℝ) :=
        add_le_add_left (add_le_add_left (hf x hx) (s : ℝ)) (s : ℝ)
      _ = (((q + (2 * r, s) + (2 * r, s)).2 : ℝ≥0) : ℝ) := by
        simp only [Prod.snd_add, NNReal.coe_add]

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- An $(r, s)$-correspondence $R \subseteq X \times Y$ between real-valued metric fields
$f : X \to \mathbb{R}$ and $g : Y \to \mathbb{R}$ (meaning metric distortion at most $2r$ on $R$
and function discrepancy $|f(x) - g(y)| \le s$ on $R$) induces a $(2r, s)$-homotopy interleaving
between the 2-parameter Vietoris-Rips filtrations $S_f^{*,*}$ and $S_g^{*,*}$. -/
noncomputable def simplicialHomotopyInterleavingOfCorrespondence
    {X : Type u} {Y : Type u'} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → ℝ} {g : Y → ℝ} {r s : ℝ≥0} {R : Set (X × Y)}
    (hR : GromovHausdorff.IsMetricCorrespondence R)
    (hdist : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * (r : ℝ))
    (hval : ∀ p ∈ R, |f p.1 - g p.2| ≤ (s : ℝ)) :
    SimplicialHomotopyInterleaving (twoParamVRFiltration f) (twoParamVRFiltration g) (2 * r) s :=
  let hR' := GromovHausdorff.isMetricCorrespondence_iff.mp hR
  let F : X → Y := fun x ↦ (hR'.1 x).choose
  let G : Y → X := fun y ↦ (hR'.2 y).choose
  have hF : ∀ x : X, (x, F x) ∈ R := fun x ↦ (hR'.1 x).choose_spec
  have hG : ∀ y : Y, (G y, y) ∈ R := fun y ↦ (hR'.2 y).choose_spec
  have hdistF : ∀ x₁ x₂ : X, dist (F x₁) (F x₂) ≤ dist x₁ x₂ + 2 * (r : ℝ) := fun x₁ x₂ ↦
    sub_le_iff_le_add'.mp ((neg_sub (dist x₁ x₂) (dist (F x₁) (F x₂)) ▸
      neg_le_abs (dist x₁ x₂ - dist (F x₁) (F x₂))).trans (hdist _ (hF x₁) _ (hF x₂)))
  have hvalF : ∀ x : X, g (F x) ≤ f x + (s : ℝ) := fun x ↦
    sub_le_iff_le_add'.mp
      ((neg_sub (f x) (g (F x)) ▸ neg_le_abs (f x - g (F x))).trans (hval _ (hF x)))
  have hdistG : ∀ y₁ y₂ : Y, dist (G y₁) (G y₂) ≤ dist y₁ y₂ + 2 * (r : ℝ) := fun y₁ y₂ ↦
    sub_le_iff_le_add'.mp
      ((le_abs_self (dist (G y₁) (G y₂) - dist y₁ y₂)).trans (hdist _ (hG y₁) _ (hG y₂)))
  have hvalG : ∀ y : Y, f (G y) ≤ g y + (s : ℝ) := fun y ↦
    sub_le_iff_le_add'.mp ((le_abs_self (f (G y) - g y)).trans (hval _ (hG y)))
  { φ := vrCorrespondenceSimplicialMap F hdistF hvalF
    ψ := vrCorrespondenceSimplicialMap G hdistG hvalG
    naturality_φ := fun _ _ _ ↦ rfl
    naturality_ψ := fun _ _ _ ↦ rfl
    homotopic_ψ_φ := fun q ↦
      (vrCorrespondence_areContiguous F G hF hG hdist hval
        hdistF hvalF hdistG hvalG q).onVertexComplex.homotopic_realizationMap
    homotopic_φ_ψ := fun q ↦ by
      have hdistSwap : ∀ p ∈ Prod.swap ⁻¹' R, ∀ q' ∈ Prod.swap ⁻¹' R,
          |dist p.1 q'.1 - dist p.2 q'.2| ≤ 2 * (r : ℝ) := fun p hp q' hq' ↦ by
        rw [abs_sub_comm]
        exact hdist p.swap hp q'.swap hq'
      have hvalSwap : ∀ p ∈ Prod.swap ⁻¹' R, |g p.1 - f p.2| ≤ (s : ℝ) := fun p hp ↦ by
        rw [abs_sub_comm]
        exact hval p.swap hp
      exact (vrCorrespondence_areContiguous (R := Prod.swap ⁻¹' R) G F hG hF hdistSwap hvalSwap
        hdistG hvalG hdistF hvalF q).onVertexComplex.homotopic_realizationMap }

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Real-parameter existence version of `simplicialHomotopyInterleavingOfCorrespondence`: for real
`0 ≤ r` and `0 ≤ s`, any $(r, s)$-correspondence between $(X, f)$ and $(Y, g)$ yields a
$(2r, s)$-homotopy interleaving between `twoParamVRFiltration f` and `twoParamVRFiltration g`. -/
theorem nonempty_simplicialHomotopyInterleaving_of_correspondence
    {X : Type u} {Y : Type u'} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → ℝ} {g : Y → ℝ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {R : Set (X × Y)}
    (hR : GromovHausdorff.IsMetricCorrespondence R)
    (hdist : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * r)
    (hval : ∀ p ∈ R, |f p.1 - g p.2| ≤ s) :
    Nonempty (SimplicialHomotopyInterleaving
      (twoParamVRFiltration f) (twoParamVRFiltration g) (2 * ⟨r, hr⟩) ⟨s, hs⟩) :=
  ⟨simplicialHomotopyInterleavingOfCorrespondence hR hdist hval⟩

end SimplicialCorrespondenceStability

/-! ### 4. Homotopy Invariance Bridge to 2-Parameter Persistent Homology -/

section SimplicialPHAndHomotopyInvariance

/-- Functor sending a pre-abstract simplicial complex `K` on `X` to the weak geometric realization
`Realization K.vertexComplex` in `TopCat.{u}`, and subcomplex inclusions `K ≤ L` to the induced
affine continuous realization maps on active-vertex complexes. -/
@[expose] noncomputable def vertexRealizationFunctor (X : Type u) :
    PreAbstractSimplicialComplex X ⥤ TopCat.{u} where
  obj K := TopCat.of (AbstractSimplicialComplex.Realization K.vertexComplex)
  map h := TopCat.ofHom
    (PreAbstractSimplicialComplex.SimplicialMap.inclusion
      (leOfHom h)).onVertexComplex.realizationMap
  map_id K := by
    have hid :
        PreAbstractSimplicialComplex.SimplicialMap.inclusion (leOfHom (𝟙 K)) =
          PreAbstractSimplicialComplex.SimplicialMap.id K :=
      DFunLike.ext _ _ fun _ ↦ by simp
    rw [hid, PreAbstractSimplicialComplex.SimplicialMap.onVertexComplex_id,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]
    rfl
  map_comp {K L M} f g := by
    have hcomp :
        PreAbstractSimplicialComplex.SimplicialMap.inclusion (leOfHom (f ≫ g)) =
          (PreAbstractSimplicialComplex.SimplicialMap.inclusion (leOfHom g)).comp
            (PreAbstractSimplicialComplex.SimplicialMap.inclusion (leOfHom f)) :=
      DFunLike.ext _ _ fun _ ↦ by simp
    rw [hcomp, PreAbstractSimplicialComplex.SimplicialMap.onVertexComplex_comp,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]
    rfl

/-- Definitional unfolding of `vertexRealizationFunctor`. -/
lemma vertexRealizationFunctor_def (X : Type u) :
    vertexRealizationFunctor X =
      { obj := fun K ↦ TopCat.of (AbstractSimplicialComplex.Realization K.vertexComplex)
        map := fun h ↦ TopCat.ofHom (PreAbstractSimplicialComplex.SimplicialMap.inclusion
          (leOfHom h)).onVertexComplex.realizationMap
        map_id := (vertexRealizationFunctor X).map_id
        map_comp := (vertexRealizationFunctor X).map_comp } :=
  rfl

@[simp]
lemma vertexRealizationFunctor_obj (X : Type u) (K : PreAbstractSimplicialComplex X) :
    (vertexRealizationFunctor X).obj K =
      TopCat.of (AbstractSimplicialComplex.Realization K.vertexComplex) :=
  rfl

@[simp]
lemma vertexRealizationFunctor_map (X : Type u) {K L : PreAbstractSimplicialComplex X}
    (h : K ⟶ L) :
    (vertexRealizationFunctor X).map h = TopCat.ofHom
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (leOfHom h)).onVertexComplex.realizationMap :=
  rfl

section WithHomologyCategory

variable (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
  [CategoryWithHomology C] (coeff : C) (k : ℕ)

/-- Degree-`k` singular homology functor on `PreAbstractSimplicialComplex X` with coefficients in
`coeff : C`, defined by composing `vertexRealizationFunctor X` with
`(AlgebraicTopology.singularHomologyFunctor C k).obj coeff`. -/
@[expose] noncomputable def simplicialPHFunctor {X : Type u} :
    PreAbstractSimplicialComplex X ⥤ C :=
  vertexRealizationFunctor X ⋙ (AlgebraicTopology.singularHomologyFunctor C k).obj coeff

/-- Definitional unfolding of `simplicialPHFunctor`. -/
lemma simplicialPHFunctor_def {X : Type u} :
    simplicialPHFunctor (X := X) C coeff k =
      vertexRealizationFunctor X ⋙ (AlgebraicTopology.singularHomologyFunctor C k).obj coeff :=
  rfl

@[simp]
lemma simplicialPHFunctor_obj {X : Type u} (K : PreAbstractSimplicialComplex X) :
    (simplicialPHFunctor C coeff k).obj K =
      ((AlgebraicTopology.singularHomologyFunctor C k).obj coeff).obj
        (TopCat.of (AbstractSimplicialComplex.Realization K.vertexComplex)) :=
  rfl

@[simp]
lemma simplicialPHFunctor_map {X : Type u} {K L : PreAbstractSimplicialComplex X} (h : K ⟶ L) :
    (simplicialPHFunctor C coeff k).map h =
      ((AlgebraicTopology.singularHomologyFunctor C k).obj coeff).map
        (TopCat.ofHom (PreAbstractSimplicialComplex.SimplicialMap.inclusion
          (leOfHom h)).onVertexComplex.realizationMap) :=
  rfl

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- The 2-parameter persistent homology module $PH_k(S)$ of a 2-parameter simplicial filtration
`S : SimplicialFiltration2D X` with coefficients in `coeff : C`. -/
@[expose] noncomputable def twoParamPH {X : Type u} (S : SimplicialFiltration2D X) :
    PaperLib.CategoryTheory.Preorder.Diagram (ℝ≥0 × ℝ≥0) C :=
  S ⋙ simplicialPHFunctor C coeff k

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Definitional unfolding of `twoParamPH`. -/
lemma twoParamPH_def {X : Type u} (S : SimplicialFiltration2D X) :
    twoParamPH C coeff k S = S ⋙ simplicialPHFunctor C coeff k :=
  rfl

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
@[simp]
lemma twoParamPH_obj {X : Type u} (S : SimplicialFiltration2D X) (q : ℝ≥0 × ℝ≥0) :
    (twoParamPH C coeff k S).obj q = (simplicialPHFunctor C coeff k).obj (S.obj q) :=
  rfl

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
@[simp]
lemma twoParamPH_map {X : Type u} (S : SimplicialFiltration2D X) {q₁ q₂ : ℝ≥0 × ℝ≥0}
    (h : q₁ ⟶ q₂) :
    (twoParamPH C coeff k S).map h = (simplicialPHFunctor C coeff k).map (S.map h) :=
  rfl

private lemma singularHomologyFunctor_map_eq_of_homotopic {A B : TopCat.{u}} {f g : A ⟶ B}
    (hfg : ContinuousMap.Homotopic f.hom g.hom) :
    ((AlgebraicTopology.singularHomologyFunctor C k).obj coeff).map f =
      ((AlgebraicTopology.singularHomologyFunctor C k).obj coeff).map g := by
  obtain ⟨H⟩ := hfg
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H coeff k

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Homotopy invariance of persistent homology: if two 2-parameter simplicial filtrations `S` and
`T` are $(r, s)$-homotopy interleaved, then their 2-parameter persistent homology modules
`twoParamPH C coeff k S` and `twoParamPH C coeff k T` are strictly $(r, s)$-interleaved. -/
noncomputable def interleavingOfSimplicialHomotopyInterleaving {X Y : Type u}
    {S : SimplicialFiltration2D X} {T : SimplicialFiltration2D Y} {r s : ℝ≥0}
    (H : SimplicialHomotopyInterleaving S T r s) :
    PaperLib.CategoryTheory.Interleaving (twoParamPH C coeff k S) (twoParamPH C coeff k T)
      (Prod.mk_le_mk.mpr ⟨zero_le, zero_le⟩ : (0 : ℝ≥0 × ℝ≥0) ≤ (r, s)) where
  φ q := ((AlgebraicTopology.singularHomologyFunctor C k).obj coeff).map
    (TopCat.ofHom (H.φ q).onVertexComplex.realizationMap)
  ψ q := ((AlgebraicTopology.singularHomologyFunctor C k).obj coeff).map
    (TopCat.ofHom (H.ψ q).onVertexComplex.realizationMap)
  naturality_φ {q₁ q₂} hq := by
    dsimp only [twoParamPH, simplicialPHFunctor, vertexRealizationFunctor, Functor.comp_obj,
      Functor.comp_map]
    rw [← ((AlgebraicTopology.singularHomologyFunctor C k).obj coeff).map_comp,
      ← ((AlgebraicTopology.singularHomologyFunctor C k).obj coeff).map_comp]
    refine congrArg (((AlgebraicTopology.singularHomologyFunctor C k).obj coeff).map) ?_
    change TopCat.ofHom
        ((H.φ q₂).onVertexComplex.realizationMap.comp
          (PreAbstractSimplicialComplex.SimplicialMap.inclusion
            (leOfHom (S.map (homOfLE hq)))).onVertexComplex.realizationMap) =
      TopCat.ofHom
        ((PreAbstractSimplicialComplex.SimplicialMap.inclusion
          (leOfHom (T.map (homOfLE (add_le_add_left hq (r, s)))))).onVertexComplex.realizationMap
          |>.comp (H.φ q₁).onVertexComplex.realizationMap)
    rw [← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
      ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
      H.onVertexComplex_φ_comp_inclusion hq]
  naturality_ψ {q₁ q₂} hq := by
    dsimp only [twoParamPH, simplicialPHFunctor, vertexRealizationFunctor, Functor.comp_obj,
      Functor.comp_map]
    rw [← ((AlgebraicTopology.singularHomologyFunctor C k).obj coeff).map_comp,
      ← ((AlgebraicTopology.singularHomologyFunctor C k).obj coeff).map_comp]
    refine congrArg (((AlgebraicTopology.singularHomologyFunctor C k).obj coeff).map) ?_
    change TopCat.ofHom
        ((H.ψ q₂).onVertexComplex.realizationMap.comp
          (PreAbstractSimplicialComplex.SimplicialMap.inclusion
            (leOfHom (T.map (homOfLE hq)))).onVertexComplex.realizationMap) =
      TopCat.ofHom
        ((PreAbstractSimplicialComplex.SimplicialMap.inclusion
          (leOfHom (S.map (homOfLE (add_le_add_left hq (r, s)))))).onVertexComplex.realizationMap
          |>.comp (H.ψ q₁).onVertexComplex.realizationMap)
    rw [← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
      ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
      H.onVertexComplex_ψ_comp_inclusion hq]
  φ_ψ q := by
    dsimp only [twoParamPH, simplicialPHFunctor, vertexRealizationFunctor, Functor.comp_obj,
      Functor.comp_map]
    rw [← ((AlgebraicTopology.singularHomologyFunctor C k).obj coeff).map_comp]
    refine singularHomologyFunctor_map_eq_of_homotopic C coeff k ?_
    change ContinuousMap.Homotopic
      ((H.ψ (q + (r, s))).onVertexComplex.realizationMap.comp
        (H.φ q).onVertexComplex.realizationMap)
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (leOfHom (S.map (homOfLE (le_add_twice_nnreal q r s))))).onVertexComplex.realizationMap
    rw [← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
      ← PreAbstractSimplicialComplex.SimplicialMap.onVertexComplex_comp]
    exact H.homotopic_ψ_φ q
  ψ_φ q := by
    dsimp only [twoParamPH, simplicialPHFunctor, vertexRealizationFunctor, Functor.comp_obj,
      Functor.comp_map]
    rw [← ((AlgebraicTopology.singularHomologyFunctor C k).obj coeff).map_comp]
    refine singularHomologyFunctor_map_eq_of_homotopic C coeff k ?_
    change ContinuousMap.Homotopic
      ((H.φ (q + (r, s))).onVertexComplex.realizationMap.comp
        (H.ψ q).onVertexComplex.realizationMap)
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (leOfHom (T.map (homOfLE (le_add_twice_nnreal q r s))))).onVertexComplex.realizationMap
    rw [← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
      ← PreAbstractSimplicialComplex.SimplicialMap.onVertexComplex_comp]
    exact H.homotopic_φ_ψ q

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Composed correspondence stability for 2-parameter persistent homology: an
$(r, s)$-correspondence between real-valued metric fields $(X, f)$ and $(Y, g)$ induces a
$(2r, s)$-interleaving between $PH_k(S_f^{*,*})$ and $PH_k(S_g^{*,*})$. -/
noncomputable def twoParamPHInterleavingOfCorrespondence
    {X Y : Type u} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → ℝ} {g : Y → ℝ} {r s : ℝ≥0} {R : Set (X × Y)}
    (hR : GromovHausdorff.IsMetricCorrespondence R)
    (hdist : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * (r : ℝ))
    (hval : ∀ p ∈ R, |f p.1 - g p.2| ≤ (s : ℝ)) :
    PaperLib.CategoryTheory.Interleaving
      (twoParamPH C coeff k (twoParamVRFiltration f))
      (twoParamPH C coeff k (twoParamVRFiltration g))
      (Prod.mk_le_mk.mpr ⟨zero_le, zero_le⟩ : (0 : ℝ≥0 × ℝ≥0) ≤ (2 * r, s)) :=
  interleavingOfSimplicialHomotopyInterleaving C coeff k
    (simplicialHomotopyInterleavingOfCorrespondence hR hdist hval)

end WithHomologyCategory

end SimplicialPHAndHomotopyInvariance

/-! ### 5. 1-Parameter Persistence Modules, Extended Pseudometric, and Slice Stability -/

section SliceBarcodeStability

/-- A 1-parameter persistence module in `C` indexed by nonnegative real scales `ℝ≥0`. -/
abbrev PersistenceModule1D (C : Type v) [Category.{w} C] :=
  PaperLib.CategoryTheory.Preorder.Diagram ℝ≥0 C

/-- Extended interleaving distance in `ℝ≥0∞` between 1-parameter persistence modules `V` and `W`
along the identity shift ray `AddMonoidHom.id ℝ≥0`. -/
@[expose] noncomputable def nnrealInterleavingDist {C : Type v} [Category.{w} C]
    (V W : PersistenceModule1D C) : ℝ≥0∞ :=
  PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id ℝ≥0) monotone_id V W

/-- Definitional unfolding of `nnrealInterleavingDist`. -/
lemma nnrealInterleavingDist_def {C : Type v} [Category.{w} C]
    (V W : PersistenceModule1D C) :
    nnrealInterleavingDist V W =
      PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id ℝ≥0) monotone_id V W :=
  rfl

/-- Any `δ`-interleaving between 1-parameter persistence modules `V` and `W` bounds
`nnrealInterleavingDist V W` above by `(δ : ℝ≥0∞)`. -/
theorem nnrealInterleavingDist_le_of_interleaving {C : Type v} [Category.{w} C]
    {V W : PersistenceModule1D C} {δ : ℝ≥0}
    (I : PaperLib.CategoryTheory.Interleaving V W (zero_le : 0 ≤ δ)) :
    nnrealInterleavingDist V W ≤ (δ : ℝ≥0∞) :=
  PaperLib.CategoryTheory.interleavingDist_le_of_interleaving (σ := AddMonoidHom.id ℝ≥0)
    (hσ := monotone_id) I

/-- Scoped extended pseudometric space structure on `PersistenceModule1D C` induced by the
1-parameter interleaving distance `nnrealInterleavingDist`. -/
noncomputable scoped instance instPseudoEMetricSpacePersistenceModule1D
    {C : Type v} [Category.{w} C] : PseudoEMetricSpace (PersistenceModule1D C) where
  edist := nnrealInterleavingDist
  edist_self V :=
    PaperLib.CategoryTheory.interleavingDist_eq_zero_of_iso (AddMonoidHom.id ℝ≥0) monotone_id
      (Iso.refl V)
  edist_comm V W := by
    exact PaperLib.CategoryTheory.interleavingDist_comm (AddMonoidHom.id ℝ≥0) monotone_id V W
  edist_triangle U V W := by
    exact PaperLib.CategoryTheory.interleavingDist_triangle
      (AddMonoidHom.id ℝ≥0) monotone_id U V W

/-- On `PersistenceModule1D C`, `edist` agrees definitionally with `nnrealInterleavingDist`. -/
theorem edist_persistenceModule1D {C : Type v} [Category.{w} C]
    (V W : PersistenceModule1D C) :
    edist V W = nnrealInterleavingDist V W :=
  rfl

/-- Naturally isomorphic 1-parameter persistence modules have `edist` equal to `0`. -/
theorem edist_persistenceModule1D_eq_zero_of_iso {C : Type v} [Category.{w} C]
    {V W : PersistenceModule1D C} (e : V ≅ W) :
    edist V W = 0 :=
  PaperLib.CategoryTheory.interleavingDist_eq_zero_of_iso (AddMonoidHom.id ℝ≥0) monotone_id e

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Order-preserving affine slice ray functor `t ↦ (t, lam * t + c)` from `ℝ≥0` to `ℝ≥0 × ℝ≥0`. -/
@[expose] def sliceRayFunctor (lam c : ℝ≥0) :
    PaperLib.CategoryTheory.Preorder.Diagram ℝ≥0 (ℝ≥0 × ℝ≥0) where
  obj t := (t, lam * t + c)
  map h := by
    exact homOfLE (Prod.mk_le_mk.mpr
      ⟨h.le, add_le_add_left (mul_le_mul_of_nonneg_left h.le zero_le) c⟩)

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
@[simp]
lemma sliceRayFunctor_obj (lam c t : ℝ≥0) :
    (sliceRayFunctor lam c).obj t = (t, lam * t + c) :=
  rfl

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
@[simp]
lemma sliceRayFunctor_map (lam c : ℝ≥0) {t₁ t₂ : ℝ≥0} (h : t₁ ⟶ t₂) :
    (sliceRayFunctor lam c).map h = homOfLE (Prod.mk_le_mk.mpr
      ⟨h.le, add_le_add_left (mul_le_mul_of_nonneg_left h.le zero_le) c⟩) :=
  rfl

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- The 1-parameter slice persistence module $B_P^{\lambda, c}$ of a 2-parameter persistence module
`P : Preorder.Diagram (ℝ≥0 × ℝ≥0) C` along the affine ray $t \mapsto (t, \lambda t + c)$. -/
@[expose] def sliceBarcode {C : Type v} [Category.{w} C]
    (P : PaperLib.CategoryTheory.Preorder.Diagram (ℝ≥0 × ℝ≥0) C) (lam c : ℝ≥0) :
    PersistenceModule1D C :=
  sliceRayFunctor lam c ⋙ P

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Definitional unfolding of `sliceBarcode`. -/
lemma sliceBarcode_def {C : Type v} [Category.{w} C]
    (P : PaperLib.CategoryTheory.Preorder.Diagram (ℝ≥0 × ℝ≥0) C) (lam c : ℝ≥0) :
    sliceBarcode P lam c = sliceRayFunctor lam c ⋙ P :=
  rfl

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
@[simp]
lemma sliceBarcode_obj {C : Type v} [Category.{w} C]
    (P : PaperLib.CategoryTheory.Preorder.Diagram (ℝ≥0 × ℝ≥0) C) (lam c t : ℝ≥0) :
    (sliceBarcode P lam c).obj t = P.obj (t, lam * t + c) :=
  rfl

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
@[simp]
lemma sliceBarcode_map {C : Type v} [Category.{w} C]
    (P : PaperLib.CategoryTheory.Preorder.Diagram (ℝ≥0 × ℝ≥0) C) (lam c : ℝ≥0) {t₁ t₂ : ℝ≥0}
    (h : t₁ ⟶ t₂) :
    (sliceBarcode P lam c).map h = P.map (homOfLE (Prod.mk_le_mk.mpr
      ⟨h.le, add_le_add_left (mul_le_mul_of_nonneg_left h.le zero_le) c⟩)) :=
  rfl

private lemma slice_shift_le {r s lam : ℝ≥0} (hlam : 0 < lam) (c t : ℝ≥0) :
    (t, lam * t + c) + (r, s) ≤ (t + max r (s / lam), lam * (t + max r (s / lam)) + c) := by
  refine Prod.mk_le_mk.mpr ⟨add_le_add_right (le_max_left r (s / lam)) t, ?_⟩
  have hs : s ≤ lam * max r (s / lam) := by
    calc
      s = lam * (s / lam) := (mul_div_cancel₀ s hlam.ne').symm
      _ ≤ lam * max r (s / lam) := mul_le_mul_of_nonneg_left (le_max_right r (s / lam)) zero_le
  calc
    lam * t + c + s = lam * t + s + c := add_right_comm (lam * t) c s
    _ ≤ lam * t + lam * max r (s / lam) + c :=
      add_le_add_left (add_le_add_right hs (lam * t)) c
    _ = lam * (t + max r (s / lam)) + c := by rw [mul_add]

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Explicit $\max(r, s / \lambda)$-interleaving between the 1-parameter slices
`sliceBarcode P lam c` and `sliceBarcode Q lam c` induced by an $(r, s)$-interleaving between
2-parameter persistence modules `P` and `Q` for `0 < lam`. -/
noncomputable def sliceInterleaving {C : Type v} [Category.{w} C]
    {P Q : PaperLib.CategoryTheory.Preorder.Diagram (ℝ≥0 × ℝ≥0) C} {r s lam : ℝ≥0}
    (I : PaperLib.CategoryTheory.Interleaving P Q
      (Prod.mk_le_mk.mpr ⟨zero_le, zero_le⟩ : (0 : ℝ≥0 × ℝ≥0) ≤ (r, s)))
    (hlam : 0 < lam) (c : ℝ≥0) :
    PaperLib.CategoryTheory.Interleaving (sliceBarcode P lam c) (sliceBarcode Q lam c)
      (zero_le : 0 ≤ max r (s / lam)) where
  φ t := I.φ (t, lam * t + c) ≫ Q.map (homOfLE (slice_shift_le hlam c t))
  ψ t := I.ψ (t, lam * t + c) ≫ P.map (homOfLE (slice_shift_le hlam c t))
  naturality_φ {t₁ t₂} ht := by
    have hray : (t₁, lam * t₁ + c) ≤ (t₂, lam * t₂ + c) :=
      Prod.mk_le_mk.mpr ⟨ht, add_le_add_left (mul_le_mul_of_nonneg_left ht zero_le) c⟩
    dsimp only [sliceBarcode, sliceRayFunctor, Functor.comp_obj, Functor.comp_map]
    simp_rw [Category.assoc]
    rw [I.naturality_φ_assoc hray, ← Q.map_comp, ← Q.map_comp, homOfLE_comp, homOfLE_comp]
  naturality_ψ {t₁ t₂} ht := by
    have hray : (t₁, lam * t₁ + c) ≤ (t₂, lam * t₂ + c) :=
      Prod.mk_le_mk.mpr ⟨ht, add_le_add_left (mul_le_mul_of_nonneg_left ht zero_le) c⟩
    dsimp only [sliceBarcode, sliceRayFunctor, Functor.comp_obj, Functor.comp_map]
    simp_rw [Category.assoc]
    rw [I.naturality_ψ_assoc hray, ← P.map_comp, ← P.map_comp, homOfLE_comp, homOfLE_comp]
  φ_ψ t := by
    dsimp only [sliceBarcode, sliceRayFunctor, Functor.comp_obj, Functor.comp_map]
    simp_rw [Category.assoc]
    rw [I.naturality_ψ_assoc (slice_shift_le hlam c t), I.φ_ψ_assoc,
      ← P.map_comp, ← P.map_comp, homOfLE_comp, homOfLE_comp]
  ψ_φ t := by
    dsimp only [sliceBarcode, sliceRayFunctor, Functor.comp_obj, Functor.comp_map]
    simp_rw [Category.assoc]
    rw [I.naturality_φ_assoc (slice_shift_le hlam c t), I.ψ_φ_assoc,
      ← Q.map_comp, ← Q.map_comp, homOfLE_comp, homOfLE_comp]

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- `ℝ≥0`-coercion form of 1-parameter slice stability: if `P` and `Q` are $(r, s)$-interleaved and
`0 < lam`, then `edist (sliceBarcode P lam c) (sliceBarcode Q lam c) ≤ max r (s / lam)`. -/
theorem edist_sliceBarcode_le_coe {C : Type v} [Category.{w} C]
    {P Q : PaperLib.CategoryTheory.Preorder.Diagram (ℝ≥0 × ℝ≥0) C} {r s lam : ℝ≥0}
    (hPQ : Nonempty (PaperLib.CategoryTheory.Interleaving P Q
      (Prod.mk_le_mk.mpr ⟨zero_le, zero_le⟩ : (0 : ℝ≥0 × ℝ≥0) ≤ (r, s))))
    (hlam : 0 < lam) (c : ℝ≥0) :
    edist (sliceBarcode P lam c) (sliceBarcode Q lam c) ≤ ((max r (s / lam) : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨I⟩ := hPQ
  exact nnrealInterleavingDist_le_of_interleaving (sliceInterleaving I hlam c)

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Extended interleaving stability of 1-parameter slices: if 2-parameter persistence modules `P`
and `Q` are $(r, s)$-interleaved and `0 < lam`, then for every `c : ℝ≥0`,
`edist (sliceBarcode P lam c) (sliceBarcode Q lam c) ≤ ENNReal.ofReal (max r (s / lam))`. -/
theorem edist_sliceBarcode_le {C : Type v} [Category.{w} C]
    {P Q : PaperLib.CategoryTheory.Preorder.Diagram (ℝ≥0 × ℝ≥0) C} {r s lam : ℝ≥0}
    (hPQ : Nonempty (PaperLib.CategoryTheory.Interleaving P Q
      (Prod.mk_le_mk.mpr ⟨zero_le, zero_le⟩ : (0 : ℝ≥0 × ℝ≥0) ≤ (r, s))))
    (hlam : 0 < lam) (c : ℝ≥0) :
    edist (sliceBarcode P lam c) (sliceBarcode Q lam c) ≤
      ENNReal.ofReal (max (r : ℝ) ((s : ℝ) / (lam : ℝ))) := by
  have hcoe :
      ((max r (s / lam) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (max (r : ℝ) ((s : ℝ) / (lam : ℝ))) := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_max, NNReal.coe_div]
  rw [← hcoe]
  exact edist_sliceBarcode_le_coe hPQ hlam c

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Real-parameter wrapper for `edist_sliceBarcode_le`: if `0 ≤ r`, `0 ≤ s`, `0 < lam`, and
`0 ≤ c`, then $(r, s)$-interleaved 2-parameter persistence modules `P` and `Q` have slice distance
at most `ENNReal.ofReal (max r (s / lam))`. -/
theorem edist_sliceBarcode_le_of_real {C : Type v} [Category.{w} C]
    {P Q : PaperLib.CategoryTheory.Preorder.Diagram (ℝ≥0 × ℝ≥0) C} {r s lam c : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hlam : 0 < lam) (hc : 0 ≤ c)
    (hPQ : Nonempty (PaperLib.CategoryTheory.Interleaving P Q
      (Prod.mk_le_mk.mpr ⟨zero_le, zero_le⟩ : (0 : ℝ≥0 × ℝ≥0) ≤ (⟨r, hr⟩, ⟨s, hs⟩)))) :
    edist (sliceBarcode P ⟨lam, hlam.le⟩ ⟨c, hc⟩) (sliceBarcode Q ⟨lam, hlam.le⟩ ⟨c, hc⟩) ≤
      ENNReal.ofReal (max r (s / lam)) := by
  have hlam' : (0 : ℝ≥0) < ⟨lam, hlam.le⟩ := NNReal.coe_lt_coe.mp hlam
  exact edist_sliceBarcode_le hPQ hlam' ⟨c, hc⟩

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- The 1-parameter Vietoris-Rips sublevel simplicial filtration
$\{\mathrm{VR}^t(\{y \in X \mid h(y) \le \lambda t + c\})\}_{t \ge 0}$ associated to a real-valued
function $h : X \to \mathbb{R}$ on a pseudometric space $X$ and parameters $\lambda, c \ge 0$. -/
@[expose] def oneParamVRSublevelFiltration {X : Type u} [PseudoMetricSpace X]
    (h : X → ℝ) (lam c : ℝ≥0) :
    PaperLib.CategoryTheory.Preorder.Diagram ℝ≥0 (PreAbstractSimplicialComplex X) :=
  sliceRayFunctor lam c ⋙ twoParamVRFiltration h

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Definitional unfolding of `oneParamVRSublevelFiltration`. -/
lemma oneParamVRSublevelFiltration_def {X : Type u} [PseudoMetricSpace X]
    (h : X → ℝ) (lam c : ℝ≥0) :
    oneParamVRSublevelFiltration h lam c = sliceRayFunctor lam c ⋙ twoParamVRFiltration h :=
  rfl

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
@[simp]
lemma oneParamVRSublevelFiltration_obj {X : Type u} [PseudoMetricSpace X]
    (h : X → ℝ) (lam c t : ℝ≥0) :
    (oneParamVRSublevelFiltration h lam c).obj t =
      PaperLib.PreAbstractSimplicialComplex.functionRips h (t : ℝ)
        ((lam * t + c : ℝ≥0) : ℝ) :=
  rfl

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
@[simp]
lemma oneParamVRSublevelFiltration_map {X : Type u} [PseudoMetricSpace X]
    (h : X → ℝ) (lam c : ℝ≥0) {t₁ t₂ : ℝ≥0} (f : t₁ ⟶ t₂) :
    (oneParamVRSublevelFiltration h lam c).map f =
      homOfLE (PaperLib.PreAbstractSimplicialComplex.functionRips_mono h
        (NNReal.coe_le_coe.mpr f.le)
        (NNReal.coe_le_coe.mpr
          (add_le_add_left (mul_le_mul_of_nonneg_left f.le zero_le) c))) :=
  rfl

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Face membership characterization for `(oneParamVRSublevelFiltration h lam c).obj t`. -/
theorem mem_oneParamVRSublevelFiltration_obj_iff {X : Type u} [PseudoMetricSpace X]
    {h : X → ℝ} {lam c t : ℝ≥0} {σ : Finset X} :
    σ ∈ (oneParamVRSublevelFiltration h lam c).obj t ↔
      σ.Nonempty ∧ (∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ (t : ℝ)) ∧
        ∀ x ∈ σ, h x ≤ (lam : ℝ) * (t : ℝ) + (c : ℝ) := by
  change σ ∈ PaperLib.PreAbstractSimplicialComplex.functionRips h (t : ℝ)
    ((lam * t + c : ℝ≥0) : ℝ) ↔ _
  rw [PaperLib.PreAbstractSimplicialComplex.mem_functionRips_iff]
  push_cast
  rfl

section SliceSublevelIdentification

variable (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
  [CategoryWithHomology C] (coeff : C) (k : ℕ)

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Definitional identity (`rfl`): the degree-`k` persistent homology of
`oneParamVRSublevelFiltration h lam c` equals
`sliceBarcode (twoParamPH C coeff k (twoParamVRFiltration h)) lam c`. -/
theorem oneParamVRSublevelPH_eq_sliceBarcode {X : Type u} [PseudoMetricSpace X]
    (h : X → ℝ) (lam c : ℝ≥0) :
    oneParamVRSublevelFiltration h lam c ⋙ simplicialPHFunctor C coeff k =
      sliceBarcode (twoParamPH C coeff k (twoParamVRFiltration h)) lam c :=
  rfl

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Canonical natural isomorphism witnessing `oneParamVRSublevelPH_eq_sliceBarcode`. -/
noncomputable def oneParamVRSublevelPHIsoSliceBarcode {X : Type u} [PseudoMetricSpace X]
    (h : X → ℝ) (lam c : ℝ≥0) :
    oneParamVRSublevelFiltration h lam c ⋙ simplicialPHFunctor C coeff k ≅
      sliceBarcode (twoParamPH C coeff k (twoParamVRFiltration h)) lam c :=
  Iso.refl _

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- The extended interleaving distance between the persistent homology of
`oneParamVRSublevelFiltration h lam c` and
`sliceBarcode (twoParamPH C coeff k (twoParamVRFiltration h)) lam c` is `0`. -/
@[simp]
theorem edist_oneParamVRSublevelPH_eq_zero {X : Type u} [PseudoMetricSpace X]
    (h : X → ℝ) (lam c : ℝ≥0) :
    edist (oneParamVRSublevelFiltration h lam c ⋙ simplicialPHFunctor C coeff k)
      (sliceBarcode (twoParamPH C coeff k (twoParamVRFiltration h)) lam c) = 0 :=
  edist_self _

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- End-to-end correspondence stability for 1-parameter Vietoris-Rips sublevel persistent homology:
an $(r, s)$-correspondence between $(X, f)$ and $(Y, g)$ bounds the extended interleaving distance
between the persistent homology modules of `oneParamVRSublevelFiltration f lam c` and
`oneParamVRSublevelFiltration g lam c` by `ENNReal.ofReal (max (2 * r) (s / lam))` for `0 < lam`. -/
theorem edist_oneParamVRSublevelPH_le_of_correspondence
    {X Y : Type u} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → ℝ} {g : Y → ℝ} {r s lam : ℝ≥0} {R : Set (X × Y)}
    (hR : GromovHausdorff.IsMetricCorrespondence R)
    (hdist : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * (r : ℝ))
    (hval : ∀ p ∈ R, |f p.1 - g p.2| ≤ (s : ℝ))
    (hlam : 0 < lam) (c : ℝ≥0) :
    edist (oneParamVRSublevelFiltration f lam c ⋙ simplicialPHFunctor C coeff k)
      (oneParamVRSublevelFiltration g lam c ⋙ simplicialPHFunctor C coeff k) ≤
      ENNReal.ofReal (max (2 * (r : ℝ)) ((s : ℝ) / (lam : ℝ))) := by
  rw [oneParamVRSublevelPH_eq_sliceBarcode, oneParamVRSublevelPH_eq_sliceBarcode]
  have hcast : (((2 * r : ℝ≥0) : ℝ)) = 2 * (r : ℝ) := by push_cast; rfl
  rw [← hcast]
  exact edist_sliceBarcode_le
    ⟨twoParamPHInterleavingOfCorrespondence C coeff k hR hdist hval⟩ hlam c

end SliceSublevelIdentification

end SliceBarcodeStability

/-! ### 6. Concrete Separation, Sharpness, and Non-Vacuity Benchmarks -/

section Benchmarks

private lemma ofHom_lmapDomain_id_plift (P : Prop) :
    ModuleCat.ofHom
        (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun x : PLift P ↦ (⟨x.down⟩ : PLift P))) =
      𝟙 (ModuleCat.of (ZMod 2) (PLift P →₀ ZMod 2)) := by
  refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_)
  simp

private lemma ofHom_lmapDomain_comp_plift {P Q R : Prop}
    (f : PLift P → PLift Q) (g : PLift Q → PLift R) (h : PLift P → PLift R) :
    (ModuleCat.ofHom (Finsupp.lmapDomain (ZMod 2) (ZMod 2) f) :
        ModuleCat.of (ZMod 2) (PLift P →₀ ZMod 2) ⟶ ModuleCat.of (ZMod 2) (PLift Q →₀ ZMod 2)) ≫
      ModuleCat.ofHom (Finsupp.lmapDomain (ZMod 2) (ZMod 2) g) =
      ModuleCat.ofHom (Finsupp.lmapDomain (ZMod 2) (ZMod 2) h) := by
  refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_)
  have hgh : g (f x) = h x := Subsingleton.elim _ _
  simp [hgh]

private lemma ofHom_lmapDomain_comm_plift {P Q₁ Q₂ R : Prop}
    (f₁ : PLift P → PLift Q₁) (g₁ : PLift Q₁ → PLift R)
    (f₂ : PLift P → PLift Q₂) (g₂ : PLift Q₂ → PLift R) :
    (ModuleCat.ofHom (Finsupp.lmapDomain (ZMod 2) (ZMod 2) f₁) :
        ModuleCat.of (ZMod 2) (PLift P →₀ ZMod 2) ⟶ ModuleCat.of (ZMod 2) (PLift Q₁ →₀ ZMod 2)) ≫
      ModuleCat.ofHom (Finsupp.lmapDomain (ZMod 2) (ZMod 2) g₁) =
    (ModuleCat.ofHom (Finsupp.lmapDomain (ZMod 2) (ZMod 2) f₂) :
        ModuleCat.of (ZMod 2) (PLift P →₀ ZMod 2) ⟶ ModuleCat.of (ZMod 2) (PLift Q₂ →₀ ZMod 2)) ≫
      ModuleCat.ofHom (Finsupp.lmapDomain (ZMod 2) (ZMod 2) g₂) :=
  (ofHom_lmapDomain_comp_plift f₁ g₁ (g₁ ∘ f₁)).trans
    (ofHom_lmapDomain_comp_plift f₂ g₂ (g₁ ∘ f₁)).symm

/-- 1-parameter ray-indicator persistence module over `ZMod 2` born at scale `a : ℝ≥0`, sending `t`
to the free `ZMod 2`-module `(PLift (a ≤ t) →₀ ZMod 2)` (zero for `t < a` and 1-dimensional for
`a ≤ t`). -/
@[expose] noncomputable def rayIndicatorModule1D (a : ℝ≥0) :
    PersistenceModule1D (ModuleCat.{0} (ZMod 2)) where
  obj t := ModuleCat.of (ZMod 2) (PLift (a ≤ t) →₀ ZMod 2)
  map h := ModuleCat.ofHom (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
    (fun x : PLift (a ≤ _) ↦ (⟨x.down.trans h.le⟩ : PLift (a ≤ _))))
  map_id t := by exact ofHom_lmapDomain_id_plift (a ≤ t)
  map_comp _ _ := by exact (ofHom_lmapDomain_comp_plift _ _ _).symm

/-- Canonical `δ`-interleaving between `rayIndicatorModule1D a` and
`rayIndicatorModule1D (a + δ)`. -/
noncomputable def rayIndicatorInterleaving1D (a δ : ℝ≥0) :
    PaperLib.CategoryTheory.Interleaving (rayIndicatorModule1D a)
      (rayIndicatorModule1D (a + δ)) (zero_le : 0 ≤ δ) where
  φ t := ModuleCat.ofHom (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
    (fun x : PLift (a ≤ t) ↦ (⟨add_le_add_left x.down δ⟩ : PLift (a + δ ≤ t + δ))))
  ψ t := ModuleCat.ofHom (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
    (fun x : PLift (a + δ ≤ t) ↦
      (⟨(le_add_of_nonneg_right zero_le).trans (x.down.trans
        (le_add_of_nonneg_right zero_le))⟩ : PLift (a ≤ t + δ))))
  naturality_φ _ := by exact ofHom_lmapDomain_comm_plift _ _ _ _
  naturality_ψ _ := by exact ofHom_lmapDomain_comm_plift _ _ _ _
  φ_ψ _ := by exact ofHom_lmapDomain_comp_plift _ _ _
  ψ_φ _ := by exact ofHom_lmapDomain_comp_plift _ _ _

/-- Exact extended interleaving distance computation in `PersistenceModule1D (ModuleCat (ZMod 2))`:
shifting the birth threshold `a` by `δ` yields `edist = δ`. -/
theorem edist_rayIndicatorModule1D_add (a δ : ℝ≥0) :
    edist (rayIndicatorModule1D a) (rayIndicatorModule1D (a + δ)) = (δ : ℝ≥0∞) := by
  refine le_antisymm (nnrealInterleavingDist_le_of_interleaving (rayIndicatorInterleaving1D a δ)) ?_
  rw [edist_persistenceModule1D, nnrealInterleavingDist_def,
    PaperLib.CategoryTheory.interleavingDist_def, le_sInf_iff]
  rintro _ ⟨ε, ⟨I⟩, rfl⟩
  rw [ENNReal.coe_le_coe]
  by_contra! hlt
  have hnotle : ¬ a + δ ≤ a + ε := not_le_of_gt (add_lt_add_right hlt a)
  let v₀ : PLift (a ≤ a) →₀ ZMod 2 := Finsupp.single ⟨le_rfl⟩ (1 : ZMod 2)
  have hzero_mid : (I.φ a).hom v₀ = 0 := by
    refine Finsupp.ext fun x ↦ ?_
    exact (hnotle x.down).elim
  have hcomp_eq :
      (I.φ a ≫ I.ψ (a + (AddMonoidHom.id ℝ≥0) ε)).hom v₀ =
        ((rayIndicatorModule1D a).map
          (homOfLE ((le_add_of_nonneg_right (zero_le : 0 ≤ ε)).trans
            (le_add_of_nonneg_right (zero_le : 0 ≤ ε))))).hom v₀ :=
    congrArg (fun m ↦ m.hom v₀) (I.φ_ψ a)
  have hlhs : (I.φ a ≫ I.ψ (a + (AddMonoidHom.id ℝ≥0) ε)).hom v₀ = 0 := by
    change (I.ψ (a + ε)).hom ((I.φ a).hom v₀) = 0
    rw [hzero_mid, map_zero]
  rw [hlhs] at hcomp_eq
  have hrhs := congrArg
    (fun w : PLift (a ≤ a + ε + ε) →₀ ZMod 2 ↦
      w ⟨(le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)⟩) hcomp_eq
  change (0 : ZMod 2) =
    (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
      (fun x : PLift (a ≤ a) ↦
        (⟨x.down.trans ((le_add_of_nonneg_right zero_le).trans
          (le_add_of_nonneg_right zero_le))⟩ : PLift (a ≤ a + ε + ε))) v₀)
      ⟨(le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)⟩ at hrhs
  simp only [v₀, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.single_eq_same] at hrhs
  exact zero_ne_one hrhs

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- 2-parameter bidegree-indicator persistence module over `ZMod 2` born at `(a, b) : ℝ≥0 × ℝ≥0`. -/
@[expose] noncomputable def bidegreeIndicatorModule2D (a b : ℝ≥0) :
    PaperLib.CategoryTheory.Preorder.Diagram (ℝ≥0 × ℝ≥0) (ModuleCat.{0} (ZMod 2)) where
  obj q := ModuleCat.of (ZMod 2) (PLift ((a, b) ≤ q) →₀ ZMod 2)
  map h := ModuleCat.ofHom (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
    (fun x : PLift ((a, b) ≤ _) ↦ (⟨x.down.trans h.le⟩ : PLift ((a, b) ≤ _))))
  map_id q := by exact ofHom_lmapDomain_id_plift ((a, b) ≤ q)
  map_comp _ _ := by exact (ofHom_lmapDomain_comp_plift _ _ _).symm

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Canonical `(r, s)`-interleaving between `bidegreeIndicatorModule2D 0 0` and
`bidegreeIndicatorModule2D r s`. -/
noncomputable def bidegreeIndicatorInterleaving2D (r s : ℝ≥0) :
    PaperLib.CategoryTheory.Interleaving (bidegreeIndicatorModule2D 0 0)
      (bidegreeIndicatorModule2D r s)
      (Prod.mk_le_mk.mpr ⟨zero_le, zero_le⟩ : (0 : ℝ≥0 × ℝ≥0) ≤ (r, s)) where
  φ q := ModuleCat.ofHom (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
    (fun _ : PLift ((0, 0) ≤ q) ↦
      (⟨Prod.mk_le_mk.mpr ⟨le_add_self, le_add_self⟩⟩ : PLift ((r, s) ≤ q + (r, s)))))
  ψ q := ModuleCat.ofHom (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
    (fun _ : PLift ((r, s) ≤ q) ↦
      (⟨Prod.mk_le_mk.mpr ⟨zero_le, zero_le⟩⟩ : PLift ((0, 0) ≤ q + (r, s)))))
  naturality_φ _ := by exact ofHom_lmapDomain_comm_plift _ _ _ _
  naturality_ψ _ := by exact ofHom_lmapDomain_comm_plift _ _ _ _
  φ_ψ _ := by exact ofHom_lmapDomain_comp_plift _ _ _
  ψ_φ _ := by exact ofHom_lmapDomain_comp_plift _ _ _

private lemma bidegree_slice_zero_iff {r s lam t : ℝ≥0} (hlam : 0 < lam) :
    (r, s) ≤ (t, lam * t + 0) ↔ max r (s / lam) ≤ t := by
  rw [Prod.mk_le_mk, add_zero, max_le_iff, div_le_iff₀' hlam]

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Natural isomorphism identifying the `(lam, 0)`-slice of `bidegreeIndicatorModule2D r s` (for
`0 < lam`) with `rayIndicatorModule1D (max r (s / lam))`. -/
noncomputable def sliceBidegreeIndicatorIsoRay (r s : ℝ≥0) {lam : ℝ≥0} (hlam : 0 < lam) :
    sliceBarcode (bidegreeIndicatorModule2D r s) lam 0 ≅
      rayIndicatorModule1D (max r (s / lam)) :=
  NatIso.ofComponents
    (fun t ↦
      { hom := ModuleCat.ofHom (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
          (fun x : PLift ((r, s) ≤ (t, lam * t + 0)) ↦
            (⟨(bidegree_slice_zero_iff hlam).mp x.down⟩ : PLift (max r (s / lam) ≤ t))))
        inv := ModuleCat.ofHom (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
          (fun x : PLift (max r (s / lam) ≤ t) ↦
            (⟨(bidegree_slice_zero_iff hlam).mpr x.down⟩ : PLift ((r, s) ≤ (t, lam * t + 0)))))
        hom_inv_id := by
          exact (ofHom_lmapDomain_comp_plift _ _ _).trans (ofHom_lmapDomain_id_plift _)
        inv_hom_id := by
          exact (ofHom_lmapDomain_comp_plift _ _ _).trans (ofHom_lmapDomain_id_plift _) })
    (fun _ ↦ by exact ofHom_lmapDomain_comm_plift _ _ _ _)

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Sharpness of the slice stability bound `max(r, s / lam)` over `ModuleCat (ZMod 2)`: for any
`r, s : ℝ≥0` and `0 < lam`, `bidegreeIndicatorModule2D 0 0` and `bidegreeIndicatorModule2D r s` are
`(r, s)`-interleaved and their `(lam, 0)`-slice distance equals `ENNReal.ofReal (max r (s / lam))`
exactly. -/
theorem edist_sliceBarcode_bidegreeIndicatorModule2D_zero (r s : ℝ≥0) {lam : ℝ≥0}
    (hlam : 0 < lam) :
    edist (sliceBarcode (bidegreeIndicatorModule2D 0 0) lam 0)
      (sliceBarcode (bidegreeIndicatorModule2D r s) lam 0) =
      ENNReal.ofReal (max (r : ℝ) ((s : ℝ) / (lam : ℝ))) := by
  have hiso₀ := edist_persistenceModule1D_eq_zero_of_iso (sliceBidegreeIndicatorIsoRay 0 0 hlam)
  have hiso₁ := edist_persistenceModule1D_eq_zero_of_iso (sliceBidegreeIndicatorIsoRay r s hlam)
  have hmax₀ : max (0 : ℝ≥0) (0 / lam) = 0 := by simp
  rw [edist_congr_right hiso₀, edist_congr_left hiso₁, hmax₀]
  simpa only [zero_add, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_max, NNReal.coe_div] using
    edist_rayIndicatorModule1D_add 0 (max r (s / lam))

attribute [-instance] CategoryTheory.prod CategoryTheory.prod' CategoryTheory.uniformProd in
/-- Discrete 2-point metric field benchmark on `{0, 1} ⊂ ℝ` (`dist 0 1 = 1` and `f 0 = 0, f 1 = 1`),
demonstrating joint non-vacuity of `twoParamVRFiltration`,
`simplicialHomotopyInterleavingOfCorrespondence`, `interleavingOfSimplicialHomotopyInterleaving`,
and `edist_oneParamVRSublevelPH_le_of_correspondence` with `ModuleCat (ZMod 2)` coefficients. -/
theorem finTwoStepField_simplicialAndPH_nonvacuity :
    let X := ({(0 : ℝ), 1} : Set ℝ)
    let x₀ : X := ⟨0, Set.mem_insert 0 {1}⟩
    let x₁ : X := ⟨1, Set.mem_insert_of_mem 0 rfl⟩
    let f : X → ℝ := Subtype.val
    let g : X → ℝ := fun x ↦ x.1 + (1 / 2 : ℝ)
    ({x₀, x₁} : Finset X) ∉ (twoParamVRFiltration f).obj (0, 1) ∧
      ({x₀, x₁} : Finset X) ∉ (twoParamVRFiltration f).obj (1, 0) ∧
      ({x₀, x₁} : Finset X) ∈ (twoParamVRFiltration f).obj (1, 1) ∧
      edist
        (oneParamVRSublevelFiltration f 2 0 ⋙
          simplicialPHFunctor (ModuleCat.{0} (ZMod 2)) (ModuleCat.of (ZMod 2) (ZMod 2)) 0)
        (oneParamVRSublevelFiltration g 2 0 ⋙
          simplicialPHFunctor (ModuleCat.{0} (ZMod 2)) (ModuleCat.of (ZMod 2) (ZMod 2)) 0) ≤
        ENNReal.ofReal (1 / 4 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_twoParamVRFiltration_obj_iff]
    rintro ⟨_, hdist, _⟩
    have h01 : dist (⟨0, Set.mem_insert 0 {1}⟩ : ({(0 : ℝ), 1} : Set ℝ))
        ⟨1, Set.mem_insert_of_mem 0 rfl⟩ ≤ 0 :=
      hdist _ (Finset.mem_insert_self _ _) _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    change dist (0 : ℝ) 1 ≤ 0 at h01
    norm_num [Real.dist_eq] at h01
  · rw [mem_twoParamVRFiltration_obj_iff]
    rintro ⟨_, _, hf⟩
    have h1 : (1 : ℝ) ≤ 0 :=
      hf ⟨1, Set.mem_insert_of_mem 0 rfl⟩
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    norm_num at h1
  · rw [mem_twoParamVRFiltration_obj_iff]
    refine ⟨⟨⟨0, Set.mem_insert 0 {1}⟩, Finset.mem_insert_self _ _⟩,
      fun u hu v hv ↦ ?_, fun u hu ↦ ?_⟩
    · rcases Finset.mem_insert.mp hu with rfl | hu1 <;>
        rcases Finset.mem_insert.mp hv with rfl | hv1
      · simp
      · rw [Finset.mem_singleton.mp hv1]
        change dist (0 : ℝ) 1 ≤ 1
        norm_num [Real.dist_eq]
      · rw [Finset.mem_singleton.mp hu1]
        change dist (1 : ℝ) 0 ≤ 1
        norm_num [Real.dist_eq]
      · rw [Finset.mem_singleton.mp hu1, Finset.mem_singleton.mp hv1]
        simp
    · rcases Finset.mem_insert.mp hu with rfl | hu1
      · norm_num
      · rw [Finset.mem_singleton.mp hu1]
        norm_num
  · have hR : GromovHausdorff.IsMetricCorrespondence
        ({p : ({(0 : ℝ), 1} : Set ℝ) × ({(0 : ℝ), 1} : Set ℝ) | p.1 = p.2}) :=
      GromovHausdorff.isMetricCorrespondence_iff.mpr ⟨fun x ↦ ⟨x, rfl⟩, fun y ↦ ⟨y, rfl⟩⟩
    have hbound := edist_oneParamVRSublevelPH_le_of_correspondence
      (ModuleCat.{0} (ZMod 2)) (ModuleCat.of (ZMod 2) (ZMod 2)) 0
      (f := Subtype.val) (g := fun x : ({(0 : ℝ), 1} : Set ℝ) ↦ x.1 + (1 / 2 : ℝ))
      (r := (0 : ℝ≥0)) (s := ⟨1 / 2, by norm_num⟩) (lam := (2 : ℝ≥0))
      hR
      (fun p hp q hq ↦ by
        change p.1 = p.2 at hp
        change q.1 = q.2 at hq
        rw [hp, hq]
        simp)
      (fun p hp ↦ by
        change p.1 = p.2 at hp
        rw [hp]
        change |p.2.1 - (p.2.1 + 1 / 2)| ≤ ((⟨1 / 2, by norm_num⟩ : ℝ≥0) : ℝ)
        norm_num)
      (by norm_num) 0
    have hmax : max (2 * ((0 : ℝ≥0) : ℝ))
        (((⟨1 / 2, by norm_num⟩ : ℝ≥0) : ℝ) / ((2 : ℝ≥0) : ℝ)) = (1 / 4 : ℝ) := by
      norm_num
    exact hbound.trans_eq (congrArg ENNReal.ofReal hmax)

end Benchmarks

end Papers.arxiv_2312_01982
