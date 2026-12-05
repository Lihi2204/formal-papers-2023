module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Cesa, Arash Behboodi, "Algebraic
   Topological Networks via the Persistent Local Homology Sheaf", arXiv:2311.10156 (v1),
   https://arxiv.org/abs/2311.10156. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import PaperLib.AlgebraicTopology.SimplicialComplex.Hodge
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2311_10156.SimplicialAlexandrov
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex

/-!
# Relative Simplicial Homology, Hodge Laplacians, and Open-Set Excision

This module formalizes Section 2 and Appendix B.1–B.2 of Gabriele Cesa and Arash Behboodi,
*Algebraic Topological Networks via the Persistent Local Homology Sheaf* (`arXiv:2311.10156v1`):
* simplicial chains `C_k(S; 𝔽)`, homology `H_k(S; 𝔽)` bridged to
  `AbstractSimplicialComplex.bettiNumber` (`PaperLib`), and the Hodge Laplacian
  `Δ_k = ∂_kᵀ ∂_k + ∂_{k+1} ∂_{k+1}ᵀ` bridged to `AbstractSimplicialComplex.hodgeLaplacian`
  over `ℝ`;
* subcomplex chain submodules `C_k(A; 𝔽)` and relative chain complexes `C_•(K, B; 𝔽)` and
  `C_•(S, A; 𝔽)`, proved isomorphic to chains supported on `K \ B` (respectively `S \ A`),
  yielding relative homology `H_k(S, A; 𝔽)` and the long exact sequence of `(S, A)` (Eq. 4);
* open-set local excision `H_k(S, S \ U; 𝔽) ≅ H_k(cl U, ∂ U; 𝔽)` and general Alexandrov-open
  excision `H_k(S, B; 𝔽) ≅ H_k(S \ A, B \ A; 𝔽)` (Section 2).
-/

public section

open CategoryTheory Finsupp

namespace Papers.arxiv_2311_10156

universe u v

section ChainsAndHodge

variable {V : Type u} [LinearOrder V]

/-- The `k`-th simplicial homology space `H_k(S; 𝔽)` of an abstract simplicial complex `S`
over a field `𝔽`, defined on `TauCeti.orderedSimplicialChainComplex`. -/
noncomputable abbrev SimplicialHomology (S : AbstractSimplicialComplex V)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) : ModuleCat.{max u v} 𝔽 :=
  (TauCeti.orderedSimplicialChainComplex S 𝔽).homology k

/-- Dimension of `SimplicialHomology S 𝔽 k` agrees with `AbstractSimplicialComplex.bettiNumber`
from `PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare` (Appendix B.1). -/
theorem finrank_simplicialHomology_eq_bettiNumber (S : AbstractSimplicialComplex V)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    Module.finrank 𝔽 (SimplicialHomology S 𝔽 k) = S.bettiNumber 𝔽 k :=
  S.finrank_orderedSimplicialChainComplex_homology 𝔽 k

/-- Transpose of the `(k + 1)`-st boundary operator `∂_{k+1} : C_{k+1}(S; 𝔽) → C_k(S; 𝔽)`
with respect to the canonical simplex cell basis (Section 2 and Appendix B.1). -/
@[expose]
noncomputable def boundaryTranspose (S : AbstractSimplicialComplex V) (𝔽 : Type v) [Field 𝔽]
    (k : ℕ) [Finite (S.RealizationCell (k + 1))] :
    TauCeti.OrderedSimplicialChain S 𝔽 k →ₗ[𝔽] TauCeti.OrderedSimplicialChain S 𝔽 (k + 1) :=
  let _ : Fintype (S.RealizationCell (k + 1)) := Fintype.ofFinite _
  { toFun := fun f => ∑ c : S.RealizationCell (k + 1),
      (∑ d ∈ (TauCeti.OrderedSimplicialChain.boundary 𝔽 k (single c 1)).support,
        TauCeti.OrderedSimplicialChain.boundary 𝔽 k (single c 1) d * f d) • single c 1
    map_add' := fun f g => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← add_smul, ← Finset.sum_add_distrib]
      refine congrArg (· • single c 1) (Finset.sum_congr rfl fun d _ => ?_)
      simp [mul_add]
    map_smul' := fun r f => by
      simp only [RingHom.id_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.smul_sum,
        smul_smul]
      refine Finset.sum_congr rfl fun c _ => congrArg (· • single c 1) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring }

theorem boundaryTranspose_apply_cell (S : AbstractSimplicialComplex V) (𝔽 : Type v) [Field 𝔽]
    (k : ℕ) [Finite (S.RealizationCell (k + 1))]
    (f : TauCeti.OrderedSimplicialChain S 𝔽 k) (c : S.RealizationCell (k + 1)) :
    boundaryTranspose S 𝔽 k f c =
      ∑ d ∈ (TauCeti.OrderedSimplicialChain.boundary 𝔽 k (single c 1)).support,
        TauCeti.OrderedSimplicialChain.boundary 𝔽 k (single c 1) d * f d := by
  classical
  let : Fintype (S.RealizationCell (k + 1)) := Fintype.ofFinite _
  simp only [boundaryTranspose, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'
    simp [hc']
  · simp

/-- Adjointness relation `⟪∂_{k+1} x, y⟫ = ⟪x, ∂_{k+1}ᵀ y⟫` in the standard cell basis. -/
theorem sum_boundary_mul_eq_sum_mul_boundaryTranspose (S : AbstractSimplicialComplex V)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ)
    [Fintype (S.RealizationCell (k + 1))] [Fintype (S.RealizationCell k)]
    (x : TauCeti.OrderedSimplicialChain S 𝔽 (k + 1))
    (y : TauCeti.OrderedSimplicialChain S 𝔽 k) :
    ∑ d : S.RealizationCell k, TauCeti.OrderedSimplicialChain.boundary 𝔽 k x d * y d =
      ∑ c : S.RealizationCell (k + 1), x c * boundaryTranspose S 𝔽 k y c := by
  classical
  have hx : x = ∑ c : S.RealizationCell (k + 1), x c • single c 1 := by
    ext c
    simp
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    Finset.sum_mul, boundaryTranspose_apply_cell]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  have hsub : (TauCeti.OrderedSimplicialChain.boundary 𝔽 k (single c 1)).support ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d _ => by ring
  · intro d _ hd
    rw [Finsupp.notMem_support_iff.mp hd]
    ring

/-- The `k`-th combinatorial Hodge Laplacian `Δ_k = ∂_kᵀ ∂_k + ∂_{k+1} ∂_{k+1}ᵀ : C_k → C_k`
(Section 2 and Appendix B.1). For `k = 0`, `Δ_0 = ∂_1 ∂_1ᵀ` is the graph Laplacian. -/
@[expose]
noncomputable def hodgeLaplacian (S : AbstractSimplicialComplex V)
    [∀ m, Finite (S.RealizationCell m)] (𝔽 : Type v) [Field 𝔽] :
    (k : ℕ) → TauCeti.OrderedSimplicialChain S 𝔽 k →ₗ[𝔽] TauCeti.OrderedSimplicialChain S 𝔽 k
  | 0 =>
      TauCeti.OrderedSimplicialChain.boundary 𝔽 0 ∘ₗ boundaryTranspose S 𝔽 0
  | k + 1 =>
      boundaryTranspose S 𝔽 k ∘ₗ TauCeti.OrderedSimplicialChain.boundary 𝔽 k +
        TauCeti.OrderedSimplicialChain.boundary 𝔽 (k + 1) ∘ₗ boundaryTranspose S 𝔽 (k + 1)

theorem hodgeLaplacian_zero_def (S : AbstractSimplicialComplex V)
    [∀ m, Finite (S.RealizationCell m)] (𝔽 : Type v) [Field 𝔽] :
    hodgeLaplacian S 𝔽 0 =
      TauCeti.OrderedSimplicialChain.boundary 𝔽 0 ∘ₗ boundaryTranspose S 𝔽 0 :=
  rfl

theorem hodgeLaplacian_succ_def (S : AbstractSimplicialComplex V)
    [∀ m, Finite (S.RealizationCell m)] (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    hodgeLaplacian S 𝔽 (k + 1) =
      boundaryTranspose S 𝔽 k ∘ₗ TauCeti.OrderedSimplicialChain.boundary 𝔽 k +
        TauCeti.OrderedSimplicialChain.boundary 𝔽 (k + 1) ∘ₗ boundaryTranspose S 𝔽 (k + 1) :=
  rfl

omit [LinearOrder V] in
private theorem weightScaleEquiv_unit_apply (S : AbstractSimplicialComplex V)
    [Finite (TauCeti.SetLike.Face S)] (k : ℕ) (x : S.HilbertChain k)
    (c : S.RealizationCell k) :
    S.weightScaleEquiv S.isPositiveSimplicialWeight_unitSimplicialWeight k x c = x c := by
  simp

private theorem weightScaleEquiv_unit_weightedBoundary_hilbertBasis
    (S : AbstractSimplicialComplex V) [Finite (TauCeti.SetLike.Face S)] (m : ℕ)
    (c : S.RealizationCell (m + 1)) (d : S.RealizationCell m) :
    (S.weightedBoundary S.isPositiveSimplicialWeight_unitSimplicialWeight m
      (S.hilbertBasis (m + 1) c)) d =
      TauCeti.OrderedSimplicialChain.boundary ℝ m (single c 1) d := by
  have h1 := congrArg (fun z : S.RealizationCell m →₀ ℝ => z d)
    (S.weightScaleEquiv_weightedBoundary S.isPositiveSimplicialWeight_unitSimplicialWeight m
      (S.hilbertBasis (m + 1) c))
  rw [S.weightScaleEquiv_hilbertBasis] at h1
  simp only [AbstractSimplicialComplex.unitSimplicialWeight_apply, Real.sqrt_one, inv_one,
    one_smul] at h1
  rwa [← weightScaleEquiv_unit_apply S m _ d]

private theorem weightScaleEquiv_unit_adjoint (S : AbstractSimplicialComplex V)
    [Finite (TauCeti.SetLike.Face S)] (m : ℕ) (x : S.HilbertChain m) :
    S.weightScaleEquiv S.isPositiveSimplicialWeight_unitSimplicialWeight (m + 1)
        (ContinuousLinearMap.adjoint
          (S.weightedBoundary S.isPositiveSimplicialWeight_unitSimplicialWeight m) x) =
      boundaryTranspose S ℝ m
        (S.weightScaleEquiv S.isPositiveSimplicialWeight_unitSimplicialWeight m x) := by
  classical
  let _ : Fintype (S.RealizationCell (m + 1)) := Fintype.ofFinite _
  let _ : Fintype (S.RealizationCell m) := Fintype.ofFinite _
  ext c
  rw [weightScaleEquiv_unit_apply, ← S.inner_hilbertBasis_left (m + 1) c,
    ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, tsum_fintype,
    boundaryTranspose_apply_cell]
  have hsub :
      (TauCeti.OrderedSimplicialChain.boundary ℝ m (single c 1)).support ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d _ => ?_
    have hinner := weightScaleEquiv_unit_weightedBoundary_hilbertBasis S m c d
    change inner ℝ ((S.weightedBoundary S.isPositiveSimplicialWeight_unitSimplicialWeight m
      (S.hilbertBasis (m + 1) c)) d) (x d) = _
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hinner, mul_comm, weightScaleEquiv_unit_apply]
  · intro d _ hd
    have hzero : TauCeti.OrderedSimplicialChain.boundary ℝ m (single c 1) d = 0 :=
      Finsupp.notMem_support_iff.mp hd
    have hinner := weightScaleEquiv_unit_weightedBoundary_hilbertBasis S m c d
    change inner ℝ ((S.weightedBoundary S.isPositiveSimplicialWeight_unitSimplicialWeight m
      (S.hilbertBasis (m + 1) c)) d) (x d) = 0
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hinner, hzero, mul_zero]

/-- Over `ℝ`, under the canonical coordinate equivalence `S.weightScaleEquiv`, the combinatorial
`hodgeLaplacian S ℝ k` coincides with `PaperLib`'s unit-weight
`AbstractSimplicialComplex.hodgeLaplacian`. -/
theorem weightScaleEquiv_hodgeLaplacian_unit (S : AbstractSimplicialComplex V)
    [Finite (TauCeti.SetLike.Face S)] (k : ℕ) (x : S.HilbertChain k) :
    S.weightScaleEquiv S.isPositiveSimplicialWeight_unitSimplicialWeight k
      (S.hodgeLaplacian S.isPositiveSimplicialWeight_unitSimplicialWeight k x) =
    hodgeLaplacian S ℝ k
      (S.weightScaleEquiv S.isPositiveSimplicialWeight_unitSimplicialWeight k x) := by
  cases k with
  | zero =>
    rw [S.hodgeLaplacian_zero, hodgeLaplacian_zero_def]
    simp only [ContinuousLinearMap.comp_apply, LinearMap.comp_apply]
    rw [S.weightScaleEquiv_weightedBoundary, weightScaleEquiv_unit_adjoint]
  | succ m =>
    rw [S.hodgeLaplacian_succ, hodgeLaplacian_succ_def, _root_.add_apply,
      map_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    simp only [S.weightScaleEquiv_weightedBoundary, weightScaleEquiv_unit_adjoint]
    exact add_comm _ _

end ChainsAndHodge

section RelativeChainsAndHomology

variable {V : Type u} [LinearOrder V]

/-- The submodule of `k`-chains supported on a subset `A ⊆ S.faces` (Appendix B.1). -/
@[expose]
noncomputable def faceSupportedChains (S : AbstractSimplicialComplex V) (A : Set (Finset V))
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    Submodule 𝔽 (TauCeti.OrderedSimplicialChain S 𝔽 k) :=
  Finsupp.supported 𝔽 𝔽 {c : S.RealizationCell k | c.1.1 ∈ A}

omit [LinearOrder V] in
lemma mem_faceSupportedChains_iff {S : AbstractSimplicialComplex V} {A : Set (Finset V)}
    {𝔽 : Type v} [Field 𝔽] {k : ℕ} {x : TauCeti.OrderedSimplicialChain S 𝔽 k} :
    x ∈ faceSupportedChains S A 𝔽 k ↔ ∀ c ∈ x.support, c.1.1 ∈ A :=
  Finsupp.mem_supported 𝔽 x

omit [LinearOrder V] in
theorem faceSupportedChains_mono {S : AbstractSimplicialComplex V} {A B : Set (Finset V)}
    (hAB : A ⊆ B) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    faceSupportedChains S A 𝔽 k ≤ faceSupportedChains S B 𝔽 k :=
  Finsupp.supported_mono fun _ hc => hAB hc

omit [LinearOrder V] in
theorem faceSupportedChains_empty (S : AbstractSimplicialComplex V) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    faceSupportedChains S ∅ 𝔽 k = ⊥ := by
  ext x
  rw [Submodule.mem_bot, mem_faceSupportedChains_iff]
  exact ⟨fun h => Finsupp.ext fun c => by_contra fun hc => h c (Finsupp.mem_support_iff.mpr hc),
    fun h c hc => by simp [h] at hc⟩

omit [LinearOrder V] in
theorem faceSupportedChains_faces (S : AbstractSimplicialComplex V) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    faceSupportedChains S S.faces 𝔽 k = ⊤ := by
  ext x
  simp only [Submodule.mem_top, mem_faceSupportedChains_iff, iff_true]
  intro c _
  exact c.1.2

omit [LinearOrder V] in
theorem faceSupportedChains_inter (S : AbstractSimplicialComplex V) (A B : Set (Finset V))
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    faceSupportedChains S (A ∩ B) 𝔽 k =
      faceSupportedChains S A 𝔽 k ⊓ faceSupportedChains S B 𝔽 k := by
  ext x
  simp only [mem_faceSupportedChains_iff, Set.mem_inter_iff, Submodule.mem_inf]
  exact ⟨fun h => ⟨fun c hc => (h c hc).1, fun c hc => (h c hc).2⟩,
    fun ⟨hA, hB⟩ c hc => ⟨hA c hc, hB c hc⟩⟩

omit [LinearOrder V] in
theorem faceSupportedChains_union (S : AbstractSimplicialComplex V) (A B : Set (Finset V))
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    faceSupportedChains S (A ∪ B) 𝔽 k =
      faceSupportedChains S A 𝔽 k ⊔ faceSupportedChains S B 𝔽 k := by
  classical
  refine le_antisymm ?_ (sup_le (faceSupportedChains_mono Set.subset_union_left 𝔽 k)
    (faceSupportedChains_mono Set.subset_union_right 𝔽 k))
  intro x hx
  rw [mem_faceSupportedChains_iff] at hx
  have hsum : x.filter (fun c => c.1.1 ∈ A) + x.filter (fun c => ¬c.1.1 ∈ A) = x :=
    Finsupp.filter_add_filter_not x (fun c : S.RealizationCell k => c.1.1 ∈ A)
  have hxA : x.filter (fun c => c.1.1 ∈ A) ∈ faceSupportedChains S A 𝔽 k := by
    rw [mem_faceSupportedChains_iff]
    intro c hc
    rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hc
    by_cases h : c.1.1 ∈ A
    · exact h
    · simp [h] at hc
  have hxB : x.filter (fun c => ¬c.1.1 ∈ A) ∈ faceSupportedChains S B 𝔽 k := by
    rw [mem_faceSupportedChains_iff]
    intro c hc
    rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hc
    have hcSupp : c ∈ x.support := by
      rw [Finsupp.mem_support_iff]
      intro h0
      simp [h0] at hc
    by_cases h : c.1.1 ∈ A
    · simp [h] at hc
    · exact (hx c hcSupp).resolve_left h
  rw [← hsum]
  exact Submodule.add_mem_sup hxA hxB

/-- When `A` is a closed subcomplex of `S`, the boundary operator `∂_k` preserves
`faceSupportedChains S A 𝔽` (Appendix B.1). -/
theorem boundary_mapsTo_faceSupportedChains {S : AbstractSimplicialComplex V}
    {A : Set (Finset V)} (hA : IsAlexandrovClosed S A) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    ∀ x ∈ faceSupportedChains S A 𝔽 (k + 1),
      TauCeti.OrderedSimplicialChain.boundary 𝔽 k x ∈ faceSupportedChains S A 𝔽 k := by
  intro x hx
  rw [mem_faceSupportedChains_iff] at hx ⊢
  intro d hd
  have hx_eq : x = ∑ c ∈ x.support, x c • Finsupp.single c 1 := by
    ext a
    simp [Finsupp.single_apply]
  rw [hx_eq, map_sum] at hd
  by_contra hdA
  have hzero : (∑ c ∈ x.support,
      (TauCeti.OrderedSimplicialChain.boundary 𝔽 k) (x c • Finsupp.single c 1)) d = 0 := by
    have hsum_apply : ∀ (s : Finset (S.RealizationCell (k + 1)))
        (g : S.RealizationCell (k + 1) → TauCeti.OrderedSimplicialChain S 𝔽 k),
        (∑ c ∈ s, g c) d = ∑ c ∈ s, g c d := fun s g => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has _ => simp [has]
    rw [hsum_apply]
    refine Finset.sum_eq_zero fun c hcSupp => ?_
    rw [map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
      smul_eq_mul]
    suffices hcb : TauCeti.OrderedSimplicialChain.boundaryCell 𝔽 c d = 0 by simp [hcb]
    by_contra hne
    have hd_b : d ∈ (TauCeti.OrderedSimplicialChain.boundaryCell 𝔽 c).support :=
      Finsupp.mem_support_iff.mpr hne
    rw [TauCeti.OrderedSimplicialChain.support_boundaryCell, Finset.mem_image] at hd_b
    rcases hd_b with ⟨j, _, rfl⟩
    have hsub : (c.face j).1.1 ⊆ c.1.1 := by
      simpa [AbstractSimplicialComplex.RealizationCell.face_val] using
        Finset.erase_subset (c.vertexEmbedding j) c.1.1
    exact hdA (hA.2 (hx c hcSupp) (S.isRelLowerSet_faces (c.face j).1.2).1 hsub)
  exact Finsupp.mem_support_iff.mp hd hzero

/-- The relative chain space `C_k(S, A; 𝔽) = C_k(S; 𝔽) / C_k(A; 𝔽)` for a closed subcomplex
`A ⊆ S` (Appendix B.1, Eq. 3–4). -/
noncomputable abbrev RelativeChain (S : AbstractSimplicialComplex V) (A : Set (Finset V))
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) : Type (max u v) :=
  TauCeti.OrderedSimplicialChain S 𝔽 k ⧸ faceSupportedChains S A 𝔽 k

/-- The relative chain space `C_k(S, A; 𝔽)` is canonically linearly equivalent to the subspace
of `k`-chains supported on `S \ A` (Appendix B.1, line 94). -/
@[expose]
noncomputable def relativeChainEquivDiff (S : AbstractSimplicialComplex V) (A : Set (Finset V))
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    RelativeChain S A 𝔽 k ≃ₗ[𝔽] faceSupportedChains S (S.faces \ A) 𝔽 k := by
  classical
  have hcompl : IsCompl (faceSupportedChains S A 𝔽 k)
      (faceSupportedChains S (S.faces \ A) 𝔽 k) := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [_root_.disjoint_iff, ← faceSupportedChains_inter]
      have : A ∩ (S.faces \ A) = ∅ := Set.inter_sdiff_self A S.faces
      rw [this, faceSupportedChains_empty]
    · rw [_root_.codisjoint_iff, ← faceSupportedChains_union]
      ext x
      simp only [mem_faceSupportedChains_iff, Set.mem_union, Set.mem_sdiff, Submodule.mem_top,
        iff_true]
      intro c _
      by_cases hcA : c.1.1 ∈ A
      · exact Or.inl hcA
      · exact Or.inr ⟨c.1.2, hcA⟩
  exact Submodule.quotientEquivOfIsCompl _ _ hcompl

/-- Relative boundary operator `∂_k : C_k(S, A; 𝔽) → C_{k-1}(S, A; 𝔽)` induced on the
quotient by a closed subcomplex `A` (Appendix B.1). -/
@[expose]
noncomputable def relativeBoundary (S : AbstractSimplicialComplex V) {A : Set (Finset V)}
    (hA : IsAlexandrovClosed S A) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    RelativeChain S A 𝔽 (k + 1) →ₗ[𝔽] RelativeChain S A 𝔽 k :=
  Submodule.mapQ (faceSupportedChains S A 𝔽 (k + 1)) (faceSupportedChains S A 𝔽 k)
    (TauCeti.OrderedSimplicialChain.boundary 𝔽 k) (boundary_mapsTo_faceSupportedChains hA 𝔽 k)

theorem relativeBoundary_mk {S : AbstractSimplicialComplex V} {A : Set (Finset V)}
    (hA : IsAlexandrovClosed S A) (𝔽 : Type v) [Field 𝔽] (k : ℕ)
    (x : TauCeti.OrderedSimplicialChain S 𝔽 (k + 1)) :
    relativeBoundary S hA 𝔽 k (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (TauCeti.OrderedSimplicialChain.boundary 𝔽 k x) :=
  rfl

theorem relativeBoundary_comp_relativeBoundary (S : AbstractSimplicialComplex V)
    {A : Set (Finset V)} (hA : IsAlexandrovClosed S A) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    (relativeBoundary S hA 𝔽 k).comp (relativeBoundary S hA 𝔽 (k + 1)) = 0 := by
  refine LinearMap.ext fun q => ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, relativeBoundary_mk,
    LinearMap.zero_apply]
  have h0 : TauCeti.OrderedSimplicialChain.boundary 𝔽 k
      (TauCeti.OrderedSimplicialChain.boundary 𝔽 (k + 1) x) = 0 :=
    LinearMap.congr_fun (TauCeti.OrderedSimplicialChain.boundary_boundary 𝔽 k) x
  rw [h0, Submodule.Quotient.mk_zero]

/-- The relative chain complex `C_•(S, A; 𝔽)` of a simplicial complex `S` relative to a closed
subcomplex `A` (Appendix B.1). -/
@[expose]
noncomputable def relativeChainComplex (S : AbstractSimplicialComplex V) {A : Set (Finset V)}
    (hA : IsAlexandrovClosed S A) (𝔽 : Type v) [Field 𝔽] :
    ChainComplex (ModuleCat.{max u v} 𝔽) ℕ :=
  ChainComplex.of (fun k => ModuleCat.of 𝔽 (RelativeChain S A 𝔽 k))
    (fun k => ModuleCat.ofHom (relativeBoundary S hA 𝔽 k)) fun k => by
      rw [← ModuleCat.ofHom_comp, relativeBoundary_comp_relativeBoundary]
      rfl

@[simp]
theorem relativeChainComplex_X (S : AbstractSimplicialComplex V) {A : Set (Finset V)}
    (hA : IsAlexandrovClosed S A) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    (relativeChainComplex S hA 𝔽).X k = ModuleCat.of 𝔽 (RelativeChain S A 𝔽 k) :=
  rfl

@[simp]
theorem relativeChainComplex_d (S : AbstractSimplicialComplex V) {A : Set (Finset V)}
    (hA : IsAlexandrovClosed S A) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    (relativeChainComplex S hA 𝔽).d (k + 1) k =
      eqToHom (relativeChainComplex_X S hA 𝔽 (k + 1)) ≫
        ModuleCat.ofHom (relativeBoundary S hA 𝔽 k) ≫
          eqToHom (relativeChainComplex_X S hA 𝔽 k).symm := by
  simp only [relativeChainComplex, ChainComplex.of_d]
  rfl

/-- Relative chain space `C_k(K, B; 𝔽) = C_k(K; 𝔽) / C_k(B; 𝔽)` for a nested pair of closed
subcomplexes `B ⊆ K ⊆ S` (Section 2 and Appendix B.3). -/
noncomputable abbrev PairRelativeChain (S : AbstractSimplicialComplex V) (K B : Set (Finset V))
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) : Type (max u v) :=
  faceSupportedChains S K 𝔽 k ⧸
    (faceSupportedChains S B 𝔽 k).comap (faceSupportedChains S K 𝔽 k).subtype

/-- Relative boundary operator on `C_•(K, B; 𝔽)` for nested closed subcomplexes `B ⊆ K ⊆ S`. -/
@[expose]
noncomputable def pairRelativeBoundary (S : AbstractSimplicialComplex V) {K B : Set (Finset V)}
    (hK : IsAlexandrovClosed S K) (hB : IsAlexandrovClosed S B) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    PairRelativeChain S K B 𝔽 (k + 1) →ₗ[𝔽] PairRelativeChain S K B 𝔽 k :=
  ((faceSupportedChains S B 𝔽 (k + 1)).comap (faceSupportedChains S K 𝔽 (k + 1)).subtype).liftQ
    (((faceSupportedChains S B 𝔽 k).comap (faceSupportedChains S K 𝔽 k).subtype).mkQ ∘ₗ
      (TauCeti.OrderedSimplicialChain.boundary 𝔽 k).restrict
        (boundary_mapsTo_faceSupportedChains hK 𝔽 k))
    (by
      intro x hx
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.coe_subtype]
      exact boundary_mapsTo_faceSupportedChains hB 𝔽 k x.1 hx)

/-- The relative chain complex `C_•(K, B; 𝔽)` of a nested pair of closed subcomplexes
`B ⊆ K ⊆ S`. -/
@[expose]
noncomputable def pairRelativeChainComplex (S : AbstractSimplicialComplex V) {K B : Set (Finset V)}
    (hK : IsAlexandrovClosed S K) (hB : IsAlexandrovClosed S B) (𝔽 : Type v) [Field 𝔽] :
    ChainComplex (ModuleCat.{max u v} 𝔽) ℕ :=
  ChainComplex.of (fun k => ModuleCat.of 𝔽 (PairRelativeChain S K B 𝔽 k))
    (fun k => ModuleCat.ofHom (pairRelativeBoundary S hK hB 𝔽 k)) fun k => by
      rw [← ModuleCat.ofHom_comp]
      refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      simp only [Submodule.mkQ_apply, pairRelativeBoundary]
      have h0 : TauCeti.OrderedSimplicialChain.boundary 𝔽 k
          (TauCeti.OrderedSimplicialChain.boundary 𝔽 (k + 1) x.1) = 0 :=
        LinearMap.congr_fun (TauCeti.OrderedSimplicialChain.boundary_boundary 𝔽 k) x.1
      change Submodule.Quotient.mk
          (((TauCeti.OrderedSimplicialChain.boundary 𝔽 k).restrict
            (boundary_mapsTo_faceSupportedChains hK 𝔽 k))
            (((TauCeti.OrderedSimplicialChain.boundary 𝔽 (k + 1)).restrict
              (boundary_mapsTo_faceSupportedChains hK 𝔽 (k + 1))) x)) =
        Submodule.Quotient.mk 0
      congr 1
      exact Subtype.ext h0

@[simp]
theorem pairRelativeChainComplex_X (S : AbstractSimplicialComplex V) {K B : Set (Finset V)}
    (hK : IsAlexandrovClosed S K) (hB : IsAlexandrovClosed S B) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    (pairRelativeChainComplex S hK hB 𝔽).X k = ModuleCat.of 𝔽 (PairRelativeChain S K B 𝔽 k) :=
  rfl

theorem pairRelativeChainComplex_d (S : AbstractSimplicialComplex V) {K B : Set (Finset V)}
    (hK : IsAlexandrovClosed S K) (hB : IsAlexandrovClosed S B) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    (pairRelativeChainComplex S hK hB 𝔽).d (k + 1) k =
      eqToHom (pairRelativeChainComplex_X S hK hB 𝔽 (k + 1)) ≫
        ModuleCat.ofHom (pairRelativeBoundary S hK hB 𝔽 k) ≫
          eqToHom (pairRelativeChainComplex_X S hK hB 𝔽 k).symm := by
  simp only [pairRelativeChainComplex, ChainComplex.of_d]
  rfl

/-- Relative simplicial homology `H_k(K, B; 𝔽)` of a pair of closed subcomplexes `B ⊆ K ⊆ S`. -/
noncomputable abbrev PairRelativeHomology (S : AbstractSimplicialComplex V) {K B : Set (Finset V)}
    (hK : IsAlexandrovClosed S K) (hB : IsAlexandrovClosed S B) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    ModuleCat.{max u v} 𝔽 :=
  (pairRelativeChainComplex S hK hB 𝔽).homology k

/-- `C_k(K, B; 𝔽)` is linearly equivalent to chains supported on `K \ B` whenever `B ⊆ K`. -/
@[expose]
noncomputable def pairRelativeChainEquivDiff (S : AbstractSimplicialComplex V)
    {K B : Set (Finset V)} (hBK : B ⊆ K) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    PairRelativeChain S K B 𝔽 k ≃ₗ[𝔽] faceSupportedChains S (K \ B) 𝔽 k := by
  let p := (faceSupportedChains S B 𝔽 k).comap (faceSupportedChains S K 𝔽 k).subtype
  let q := (faceSupportedChains S (K \ B) 𝔽 k).comap (faceSupportedChains S K 𝔽 k).subtype
  have hcompl : IsCompl p q := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [_root_.disjoint_iff]
      ext x
      simp only [p, q, Submodule.mem_inf, Submodule.mem_comap, Submodule.coe_subtype,
        Submodule.mem_bot]
      constructor
      · rintro ⟨hxB, hxKB⟩
        have : x.1 ∈ faceSupportedChains S (B ∩ (K \ B)) 𝔽 k := by
          rw [faceSupportedChains_inter]
          exact ⟨hxB, hxKB⟩
        rw [Set.inter_sdiff_self, faceSupportedChains_empty, Submodule.mem_bot] at this
        exact Subtype.ext this
      · rintro rfl
        simp
    · rw [_root_.codisjoint_iff]
      ext x
      simp only [Submodule.mem_top, iff_true]
      have hxUnion : x.1 ∈ faceSupportedChains S (B ∪ (K \ B)) 𝔽 k := by
        have hxK := x.2
        rwa [Set.union_sdiff_cancel hBK]
      rw [faceSupportedChains_union] at hxUnion
      rcases Submodule.mem_sup.mp hxUnion with ⟨b, hb, d, hd, hbd⟩
      have hbK : b ∈ faceSupportedChains S K 𝔽 k := faceSupportedChains_mono hBK 𝔽 k hb
      have hdK : d ∈ faceSupportedChains S K 𝔽 k :=
        faceSupportedChains_mono Set.sdiff_subset 𝔽 k hd
      have hsub : x = (⟨b, hbK⟩ : faceSupportedChains S K 𝔽 k) + ⟨d, hdK⟩ := Subtype.ext hbd.symm
      rw [hsub]
      exact Submodule.add_mem_sup hb hd
  have hq : q ≃ₗ[𝔽] faceSupportedChains S (K \ B) 𝔽 k :=
    Submodule.comapSubtypeEquivOfLe (faceSupportedChains_mono Set.sdiff_subset 𝔽 k)
  exact (Submodule.quotientEquivOfIsCompl _ _ hcompl).trans hq

/-- The subcomplex chain complex `C_•(A; 𝔽)` for a closed subcomplex `A ⊆ S`. -/
@[expose]
noncomputable def subcomplexChainComplex (S : AbstractSimplicialComplex V) {A : Set (Finset V)}
    (hA : IsAlexandrovClosed S A) (𝔽 : Type v) [Field 𝔽] :
    ChainComplex (ModuleCat.{max u v} 𝔽) ℕ :=
  ChainComplex.of (fun k => ModuleCat.of 𝔽 (faceSupportedChains S A 𝔽 k))
    (fun k => ModuleCat.ofHom ((TauCeti.OrderedSimplicialChain.boundary 𝔽 k).restrict
      (boundary_mapsTo_faceSupportedChains hA 𝔽 k))) fun k => by
      rw [← ModuleCat.ofHom_comp]
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      have h0 : TauCeti.OrderedSimplicialChain.boundary 𝔽 k
          (TauCeti.OrderedSimplicialChain.boundary 𝔽 (k + 1) x.1) = 0 :=
        LinearMap.congr_fun (TauCeti.OrderedSimplicialChain.boundary_boundary 𝔽 k) x.1
      exact Subtype.ext h0

@[simp]
theorem subcomplexChainComplex_X (S : AbstractSimplicialComplex V) {A : Set (Finset V)}
    (hA : IsAlexandrovClosed S A) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    (subcomplexChainComplex S hA 𝔽).X k = ModuleCat.of 𝔽 (faceSupportedChains S A 𝔽 k) :=
  rfl

theorem subcomplexChainComplex_d (S : AbstractSimplicialComplex V) {A : Set (Finset V)}
    (hA : IsAlexandrovClosed S A) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    (subcomplexChainComplex S hA 𝔽).d (k + 1) k =
      eqToHom (subcomplexChainComplex_X S hA 𝔽 (k + 1)) ≫
        ModuleCat.ofHom ((TauCeti.OrderedSimplicialChain.boundary 𝔽 k).restrict
          (boundary_mapsTo_faceSupportedChains hA 𝔽 k)) ≫
          eqToHom (subcomplexChainComplex_X S hA 𝔽 k).symm := by
  simp only [subcomplexChainComplex, ChainComplex.of_d]
  rfl

/-- Relative simplicial homology `H_k(S, A; 𝔽)` of a simplicial complex `S` modulo a closed
subcomplex `A` (Section 2 and Appendix B.1). -/
noncomputable abbrev RelativeSimplicialHomology (S : AbstractSimplicialComplex V)
    {A : Set (Finset V)} (hA : IsAlexandrovClosed S A) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    ModuleCat.{max u v} 𝔽 :=
  (relativeChainComplex S hA 𝔽).homology k

/-- Canonical inclusion chain map `C_•(A; 𝔽) ⟶ C_•(S; 𝔽)`. -/
@[expose]
noncomputable def subcomplexToAmbientChainMap (S : AbstractSimplicialComplex V)
    {A : Set (Finset V)} (hA : IsAlexandrovClosed S A) (𝔽 : Type v) [Field 𝔽] :
    subcomplexChainComplex S hA 𝔽 ⟶ TauCeti.orderedSimplicialChainComplex S 𝔽 :=
  ChainComplex.ofHom
    (fun k => eqToHom (subcomplexChainComplex_X S hA 𝔽 k) ≫
      ModuleCat.ofHom (faceSupportedChains S A 𝔽 k).subtype ≫
      eqToHom (TauCeti.orderedSimplicialChainComplex_X 𝔽 k).symm)
    fun _ => by
      simp only [subcomplexChainComplex_d, TauCeti.orderedSimplicialChainComplex_d,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      apply ModuleCat.hom_ext
      ext _
      rfl

/-- Canonical quotient chain map `C_•(S; 𝔽) ⟶ C_•(S, A; 𝔽)`. -/
@[expose]
noncomputable def ambientToRelativeChainMap (S : AbstractSimplicialComplex V)
    {A : Set (Finset V)} (hA : IsAlexandrovClosed S A) (𝔽 : Type v) [Field 𝔽] :
    TauCeti.orderedSimplicialChainComplex S 𝔽 ⟶ relativeChainComplex S hA 𝔽 :=
  ChainComplex.ofHom
    (fun k => eqToHom (TauCeti.orderedSimplicialChainComplex_X 𝔽 k) ≫
      ModuleCat.ofHom (faceSupportedChains S A 𝔽 k).mkQ ≫
      eqToHom (relativeChainComplex_X S hA 𝔽 k).symm)
    fun _ => by
      simp only [relativeChainComplex_d, TauCeti.orderedSimplicialChainComplex_d,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      apply ModuleCat.hom_ext
      ext x
      rfl

/-- The short exact sequence of chain complexes `0 → C_•(A) → C_•(S) → C_•(S, A) → 0`
(Appendix B.2, Eq. 4). -/
noncomputable def pairChainShortComplex (S : AbstractSimplicialComplex V)
    {A : Set (Finset V)} (hA : IsAlexandrovClosed S A) (𝔽 : Type v) [Field 𝔽] :
    ShortComplex (ChainComplex (ModuleCat.{max u v} 𝔽) ℕ) :=
  ShortComplex.mk (subcomplexToAmbientChainMap S hA 𝔽) (ambientToRelativeChainMap S hA 𝔽) (by
    refine HomologicalComplex.hom_ext _ _ fun k => ?_
    dsimp [subcomplexToAmbientChainMap, ambientToRelativeChainMap, ChainComplex.ofHom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hzero : ModuleCat.ofHom (faceSupportedChains S A 𝔽 k).subtype ≫
        ModuleCat.ofHom (faceSupportedChains S A 𝔽 k).mkQ = 0 := by
      rw [← ModuleCat.ofHom_comp]
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      exact (Submodule.Quotient.mk_eq_zero _).mpr x.2
    rw [← Category.assoc (ModuleCat.ofHom (faceSupportedChains S A 𝔽 k).subtype),
      hzero, Limits.zero_comp, Limits.comp_zero]
    rfl)

theorem moduleCat_shortExact_of_inj_surj_exact {𝔽 : Type v} [Field 𝔽]
    {S : ShortComplex (ModuleCat.{max u v} 𝔽)}
    (hf : Function.Injective S.f.hom) (hg : Function.Surjective S.g.hom)
    (hex : LinearMap.ker S.g.hom = LinearMap.range S.f.hom) :
    S.ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff S).mpr fun x => by
    change x ∈ LinearMap.ker S.g.hom → x ∈ LinearMap.range S.f.hom
    rw [hex]
    exact id
  mono_f := (ModuleCat.mono_iff_injective S.f).mpr hf
  epi_g := (ModuleCat.epi_iff_surjective S.g).mpr hg

theorem pairChainShortComplex_shortExact (S : AbstractSimplicialComplex V)
    {A : Set (Finset V)} (hA : IsAlexandrovClosed S A) (𝔽 : Type v) [Field 𝔽] :
    (pairChainShortComplex S hA 𝔽).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun k => ?_
  let sc := (pairChainShortComplex S hA 𝔽).map
    (HomologicalComplex.eval (ModuleCat.{max u v} 𝔽) (ComplexShape.down ℕ) k)
  let e₀ := eqToIso (subcomplexChainComplex_X S hA 𝔽 k)
  let e₁ := eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := S) 𝔽 k)
  let e₂ := eqToIso (relativeChainComplex_X S hA 𝔽 k)
  refine moduleCat_shortExact_of_inj_surj_exact ?_ ?_ ?_
  · dsimp [sc, pairChainShortComplex, subcomplexToAmbientChainMap, ChainComplex.ofHom]
    intro x₁ x₂ h
    have h1 := (ConcreteCategory.bijective_of_isIso e₁.symm.hom).1 h
    have h2 := Submodule.injective_subtype (faceSupportedChains S A 𝔽 k) h1
    exact (ConcreteCategory.bijective_of_isIso e₀.hom).1 h2
  · dsimp [sc, pairChainShortComplex, ambientToRelativeChainMap, ChainComplex.ofHom]
    intro q
    obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso e₂.symm.hom).2 q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (faceSupportedChains S A 𝔽 k) y
    obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso e₁.hom).2 x
    refine ⟨z, ?_⟩
    change e₂.symm.hom.hom ((faceSupportedChains S A 𝔽 k).mkQ (e₁.hom.hom z)) = q
    rw [hz, hy]
  · refine SetLike.coe_injective (Set.ext fun x => ?_)
    dsimp [sc, pairChainShortComplex, subcomplexToAmbientChainMap, ambientToRelativeChainMap,
      ChainComplex.ofHom] at x ⊢
    constructor
    · intro hx
      have hx0 : (faceSupportedChains S A 𝔽 k).mkQ (e₁.hom.hom x) = 0 := by
        apply (ConcreteCategory.bijective_of_isIso e₂.symm.hom).1
        rwa [map_zero]
      have hxA : e₁.hom.hom x ∈ faceSupportedChains S A 𝔽 k :=
        (Submodule.Quotient.mk_eq_zero _).mp hx0
      refine ⟨e₀.inv.hom ⟨e₁.hom.hom x, hxA⟩, ?_⟩
      change e₁.symm.hom.hom (e₀.hom.hom (e₀.inv.hom ⟨e₁.hom.hom x, hxA⟩)).1 = x
      have hcancel : e₀.hom.hom (e₀.inv.hom ⟨e₁.hom.hom x, hxA⟩) = ⟨e₁.hom.hom x, hxA⟩ := by
        simp only [← ConcreteCategory.comp_apply, Iso.inv_hom_id]
        rfl
      rw [hcancel]
      change e₁.symm.hom.hom (e₁.hom.hom x) = x
      simp only [← ConcreteCategory.comp_apply, Iso.symm_hom, Iso.hom_inv_id,
        ConcreteCategory.id_apply]
    · rintro ⟨z, rfl⟩
      change e₂.symm.hom.hom ((faceSupportedChains S A 𝔽 k).mkQ
        (e₁.hom.hom (e₁.symm.hom.hom (e₀.hom.hom z).1))) = 0
      have hcancel : e₁.hom.hom (e₁.symm.hom.hom (e₀.hom.hom z).1) = (e₀.hom.hom z).1 := by
        simp only [← ConcreteCategory.comp_apply, Iso.symm_hom, Iso.inv_hom_id,
          ConcreteCategory.id_apply]
      rw [hcancel, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr (e₀.hom.hom z).2, map_zero]

/-- Long exact sequence of relative homology for the pair `(S, A)` (Appendix B.2, Eq. 4):
exactness at `H_k(S)`, `H_k(S, A)`, and `H_{k-1}(A)`. -/
theorem pairHomologyLES_exact (S : AbstractSimplicialComplex V)
    {A : Set (Finset V)} (hA : IsAlexandrovClosed S A) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    (ShortComplex.mk
      (HomologicalComplex.homologyMap (pairChainShortComplex S hA 𝔽).f k)
      (HomologicalComplex.homologyMap (pairChainShortComplex S hA 𝔽).g k)
      (by
        rw [← HomologicalComplex.homologyMap_comp, (pairChainShortComplex S hA 𝔽).zero,
          HomologicalComplex.homologyMap_zero])).Exact ∧
    (ShortComplex.mk
      (HomologicalComplex.homologyMap (pairChainShortComplex S hA 𝔽).g (k + 1))
      ((pairChainShortComplex_shortExact S hA 𝔽).δ (k + 1) k rfl)
      (ShortComplex.ShortExact.comp_δ (pairChainShortComplex_shortExact S hA 𝔽)
        (k + 1) k rfl)).Exact ∧
    (ShortComplex.mk
      ((pairChainShortComplex_shortExact S hA 𝔽).δ (k + 1) k rfl)
      (HomologicalComplex.homologyMap (pairChainShortComplex S hA 𝔽).f k)
      (ShortComplex.ShortExact.δ_comp (pairChainShortComplex_shortExact S hA 𝔽)
        (k + 1) k rfl)).Exact := by
  have hS := pairChainShortComplex_shortExact S hA 𝔽
  exact ⟨hS.homology_exact₂ k, hS.homology_exact₃ (k + 1) k rfl, hS.homology_exact₁ (k + 1) k rfl⟩

/-- Functoriality of relative homology: an inclusion of closed subcomplexes `B ⊆ A` induces
a canonical chain map `C_•(S, B; 𝔽) ⟶ C_•(S, A; 𝔽)` and hence a map on relative homology. -/
@[expose]
noncomputable def relativeChainMapOfSubcomplexLE (S : AbstractSimplicialComplex V)
    {B A : Set (Finset V)} (hB : IsAlexandrovClosed S B) (hA : IsAlexandrovClosed S A)
    (hBA : B ⊆ A) (𝔽 : Type v) [Field 𝔽] :
    relativeChainComplex S hB 𝔽 ⟶ relativeChainComplex S hA 𝔽 :=
  ChainComplex.ofHom
    (fun k => eqToHom (relativeChainComplex_X S hB 𝔽 k) ≫
      ModuleCat.ofHom (Submodule.mapQ _ _ LinearMap.id (faceSupportedChains_mono hBA 𝔽 k)) ≫
      eqToHom (relativeChainComplex_X S hA 𝔽 k).symm)
    fun k => by
      simp only [relativeChainComplex_d, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
      congr 1
      rw [← Category.assoc, ← Category.assoc, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
      refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      rfl

theorem relativeChainMapOfSubcomplexLE_f_apply (S : AbstractSimplicialComplex V)
    {B A : Set (Finset V)} (hB : IsAlexandrovClosed S B) (hA : IsAlexandrovClosed S A)
    (hBA : B ⊆ A) (𝔽 : Type v) [Field 𝔽] (m : ℕ)
    (x : TauCeti.OrderedSimplicialChain S 𝔽 m) :
    ((relativeChainMapOfSubcomplexLE S hB hA hBA 𝔽).f m).hom
        (Submodule.Quotient.mk x : RelativeChain S B 𝔽 m) =
      (Submodule.Quotient.mk x : RelativeChain S A 𝔽 m) :=
  rfl

/-- Canonical excision chain map `C_•(cl U, ∂ U; 𝔽) ⟶ C_•(S, S \ U; 𝔽)` induced by the
subcomplex inclusion `(cl U, ∂ U) ↪ (S, S \ U)`. -/
@[expose]
noncomputable def openExcisionChainMap (S : AbstractSimplicialComplex V)
    {U : Set (Finset V)} (hU : IsAlexandrovOpen S U) (𝔽 : Type v) [Field 𝔽] :
    pairRelativeChainComplex S (isAlexandrovClosed_simplexClosure S U)
      (isAlexandrovClosed_simplexFrontier_of_open hU) 𝔽 ⟶
      relativeChainComplex S ((isAlexandrovOpen_iff_compl_closed hU.1).mp hU) 𝔽 :=
  ChainComplex.ofHom
    (fun k =>
      eqToHom (pairRelativeChainComplex_X S (isAlexandrovClosed_simplexClosure S U)
        (isAlexandrovClosed_simplexFrontier_of_open hU) 𝔽 k) ≫
      ModuleCat.ofHom (Submodule.mapQ _ _
        (faceSupportedChains S (simplexClosure S U) 𝔽 k).subtype
        (fun x hx => by
          rw [Submodule.mem_comap, Submodule.coe_subtype] at hx
          exact faceSupportedChains_mono
            (Set.sdiff_subset_sdiff_left (isAlexandrovClosed_simplexClosure S U).1) 𝔽 k hx)) ≫
      eqToHom (relativeChainComplex_X S
        ((isAlexandrovOpen_iff_compl_closed hU.1).mp hU) 𝔽 k).symm)
    fun k => by
      simp only [pairRelativeChainComplex_d, relativeChainComplex_d, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      congr 1
      rw [← Category.assoc, ← Category.assoc, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
      refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      rfl

/-- Open-set Excision Principle (Section 2, `method.tex:57`): for any Alexandrov-open subset
`U ⊆ S`, `C_•(S, S \ U; 𝔽) ≅ C_•(cl U, ∂ U; 𝔽)`. -/
@[expose]
noncomputable def openExcisionChainIso (S : AbstractSimplicialComplex V)
    {U : Set (Finset V)} (hU : IsAlexandrovOpen S U) (𝔽 : Type v) [Field 𝔽] :
    relativeChainComplex S ((isAlexandrovOpen_iff_compl_closed hU.1).mp hU) 𝔽 ≅
      pairRelativeChainComplex S (isAlexandrovClosed_simplexClosure S U)
        (isAlexandrovClosed_simplexFrontier_of_open hU) 𝔽 := by
  have hdiff : S.faces \ (S.faces \ U) = simplexClosure S U \ simplexFrontier S U := by
    rw [Set.sdiff_sdiff_cancel_left hU.1, simplexFrontier_def,
      Set.sdiff_sdiff_cancel_left (subset_simplexClosure hU.1)]
  have hbij : ∀ k, Function.Bijective (Submodule.mapQ
      ((faceSupportedChains S (simplexFrontier S U) 𝔽 k).comap
        (faceSupportedChains S (simplexClosure S U) 𝔽 k).subtype)
      (faceSupportedChains S (S.faces \ U) 𝔽 k)
      (faceSupportedChains S (simplexClosure S U) 𝔽 k).subtype
      (fun x hx => by
        rw [Submodule.mem_comap, Submodule.coe_subtype] at hx
        exact faceSupportedChains_mono
          (Set.sdiff_subset_sdiff_left (isAlexandrovClosed_simplexClosure S U).1) 𝔽 k hx)) := by
    intro k
    let f := Submodule.mapQ
      ((faceSupportedChains S (simplexFrontier S U) 𝔽 k).comap
        (faceSupportedChains S (simplexClosure S U) 𝔽 k).subtype)
      (faceSupportedChains S (S.faces \ U) 𝔽 k)
      (faceSupportedChains S (simplexClosure S U) 𝔽 k).subtype
      (fun x hx => by
        rw [Submodule.mem_comap, Submodule.coe_subtype] at hx
        exact faceSupportedChains_mono
          (Set.sdiff_subset_sdiff_left (isAlexandrovClosed_simplexClosure S U).1) 𝔽 k hx)
    let e := (pairRelativeChainEquivDiff S
      (simplexFrontier_subset_simplexClosure S U) 𝔽 k).trans
      ((LinearEquiv.ofEq _ _ (by rw [hdiff])).symm.trans
        (relativeChainEquivDiff S (S.faces \ U) 𝔽 k).symm)
    have hright : ∀ y : RelativeChain S (S.faces \ U) 𝔽 k, f (e.symm y) = y := fun y =>
      (relativeChainEquivDiff S (S.faces \ U) 𝔽 k).symm_apply_apply y
    have heq : f = e.toLinearMap := by
      ext x
      simpa using hright (e (Submodule.Quotient.mk x))
    change Function.Bijective f
    rw [heq]
    exact e.bijective
  refine (HomologicalComplex.Hom.isoOfComponents
    (f := fun k =>
      (eqToIso (pairRelativeChainComplex_X S (isAlexandrovClosed_simplexClosure S U)
        (isAlexandrovClosed_simplexFrontier_of_open hU) 𝔽 k)) ≪≫
      (LinearEquiv.ofBijective _ (hbij k)).toModuleIso ≪≫
      (eqToIso (relativeChainComplex_X S
        ((isAlexandrovOpen_iff_compl_closed hU.1).mp hU) 𝔽 k)).symm)
    fun i j hij => ?_).symm
  rcases hij with rfl
  simp only [pairRelativeChainComplex_d, relativeChainComplex_d, Iso.trans_hom, eqToIso.hom,
    Iso.symm_hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, LinearEquiv.toModuleIso_hom]
  congr 1
  rw [← Category.assoc, ← Category.assoc, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
  refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  rfl

/-- Open-set Local Homology Excision isomorphism `H_k(S, S \ U; 𝔽) ≅ H_k(cl U, ∂ U; 𝔽)`
(Section 2). -/
@[expose]
noncomputable def openExcisionHomologyIso (S : AbstractSimplicialComplex V)
    {U : Set (Finset V)} (hU : IsAlexandrovOpen S U) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    RelativeSimplicialHomology S ((isAlexandrovOpen_iff_compl_closed hU.1).mp hU) 𝔽 k ≅
      PairRelativeHomology S (isAlexandrovClosed_simplexClosure S U)
        (isAlexandrovClosed_simplexFrontier_of_open hU) 𝔽 k :=
  HomologicalComplex.homologyMapIso (openExcisionChainIso S hU 𝔽) k

/-- General Alexandrov-open excision (Section 2, `method.tex:56`): if `A ⊆ B` where `A` is
Alexandrov-open and `B` is a closed subcomplex of `S`, then `S \ A` and `B \ A` are closed
subcomplexes and `H_k(S, B; 𝔽) ≅ H_k(S \ A, B \ A; 𝔽)`. -/
@[expose]
noncomputable def generalOpenExcisionHomologyIso (S : AbstractSimplicialComplex V)
    {A B : Set (Finset V)} (hA : IsAlexandrovOpen S A) (hB : IsAlexandrovClosed S B)
    (hAB : A ⊆ B) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    RelativeSimplicialHomology S hB 𝔽 k ≅
      PairRelativeHomology S ((isAlexandrovOpen_iff_compl_closed hA.1).mp hA)
        (hB.inter ((isAlexandrovOpen_iff_compl_closed hA.1).mp hA)) 𝔽 k := by
  have hSdiff : S.faces \ B = (S.faces \ A) \ (B ∩ (S.faces \ A)) := by
    ext σ
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    constructor
    · rintro ⟨hσS, hσnB⟩
      refine ⟨⟨hσS, fun hσA => hσnB (hAB hσA)⟩, ?_⟩
      rintro ⟨hσB, _⟩
      exact hσnB hσB
    · rintro ⟨⟨hσS, hσnA⟩, hnot⟩
      refine ⟨hσS, fun hσB => hnot ⟨hσB, hσS, hσnA⟩⟩
  have hBA : B ∩ (S.faces \ A) ⊆ S.faces \ A := Set.inter_subset_right
  have hbij : ∀ m, Function.Bijective (Submodule.mapQ
      ((faceSupportedChains S (B ∩ (S.faces \ A)) 𝔽 m).comap
        (faceSupportedChains S (S.faces \ A) 𝔽 m).subtype)
      (faceSupportedChains S B 𝔽 m)
      (faceSupportedChains S (S.faces \ A) 𝔽 m).subtype
      (fun x hx => by
        rw [Submodule.mem_comap, Submodule.coe_subtype] at hx
        exact faceSupportedChains_mono Set.inter_subset_left 𝔽 m hx)) := by
    intro m
    let f := Submodule.mapQ
      ((faceSupportedChains S (B ∩ (S.faces \ A)) 𝔽 m).comap
        (faceSupportedChains S (S.faces \ A) 𝔽 m).subtype)
      (faceSupportedChains S B 𝔽 m)
      (faceSupportedChains S (S.faces \ A) 𝔽 m).subtype
      (fun x hx => by
        rw [Submodule.mem_comap, Submodule.coe_subtype] at hx
        exact faceSupportedChains_mono Set.inter_subset_left 𝔽 m hx)
    let e := (pairRelativeChainEquivDiff S hBA 𝔽 m).trans
      ((LinearEquiv.ofEq _ _ (by rw [hSdiff])).symm.trans (relativeChainEquivDiff S B 𝔽 m).symm)
    have hright : ∀ y : RelativeChain S B 𝔽 m, f (e.symm y) = y := fun y =>
      (relativeChainEquivDiff S B 𝔽 m).symm_apply_apply y
    have heq : f = e.toLinearMap := by
      ext x
      simpa using hright (e (Submodule.Quotient.mk x))
    change Function.Bijective f
    rw [heq]
    exact e.bijective
  refine HomologicalComplex.homologyMapIso (HomologicalComplex.Hom.isoOfComponents
    (f := fun m =>
      (eqToIso (pairRelativeChainComplex_X S ((isAlexandrovOpen_iff_compl_closed hA.1).mp hA)
        (hB.inter ((isAlexandrovOpen_iff_compl_closed hA.1).mp hA)) 𝔽 m)) ≪≫
      (LinearEquiv.ofBijective _ (hbij m)).toModuleIso ≪≫
      (eqToIso (relativeChainComplex_X S hB 𝔽 m)).symm)
    fun i j hij => ?_).symm k
  rcases hij with rfl
  simp only [pairRelativeChainComplex_d, relativeChainComplex_d, Iso.trans_hom, eqToIso.hom,
    Iso.symm_hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, LinearEquiv.toModuleIso_hom]
  congr 1
  rw [← Category.assoc, ← Category.assoc, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
  refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  rfl

end RelativeChainsAndHomology

end Papers.arxiv_2311_10156
