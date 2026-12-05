module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Chen, Jian Liu, Jie Wu, Guo-Wei Wei,
   "Persistent hyperdigraph homology and persistent hyperdigraph Laplacians", arXiv:2304.00345,
   https://arxiv.org/abs/2304.00345v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentLaplacian.PersistentHodge
public import PaperLib.AlgebraicTopology.SimplicialComplex.Hodge
public import Papers.arxiv_2304_00345.Hypergraph

/-!
# Topological Hypergraph Laplacians, Hodge Decomposition, and Simplicial Reduction

This module formalizes topological hypergraph Laplacians on finite ordered hypergraphs, the
orthogonal Hodge decomposition, harmonic-homology isomorphism, zero-eigenvalue Betti count,
orthonormal-basis matrix formulas, and reduction to Eckmann's unit-weight simplicial Hodge
Laplacian under standard Lean axioms.

## Main declarations

- `ambientHypergraphHilbertComplex`, `hypergraphRealInfSubmodule`, `hypergraphHilbertComplex`,
  `hypergraphRealToInfChainEquiv`, `hypergraphHilbertHomologyEquiv`,
  `bettiNumber_hypergraphHilbertComplex_eq`, `hypergraphInclusionChainHom`: finite-dimensional
  real Hilbert chain complexes of topological hypergraphs.
- `hypergraphLaplacian`, `isSelfAdjoint_hypergraphLaplacian`, `isPositive_hypergraphLaplacian`,
  `isSymmetric_hypergraphLaplacian`, `hypergraphLaplacian_zero`, `hypergraphLaplacian_succ`,
  `ker_hypergraphLaplacian_eq_inf_ker`: topological hypergraph Laplacian operators and kernels.
- `finiteHilbertComplex_hodgeLaplacian_zero`, `finiteHilbertComplex_hodgeLaplacian_succ`,
  `ker_finiteHilbertComplex_hodgeLaplacian`, `finiteHilbertComplex_toMatrix_hodgeLaplacian_zero`,
  `finiteHilbertComplex_toMatrix_hodgeLaplacian_succ`: Hodge Laplacian identities for general
  `FiniteHilbertComplex` instances.
- `isOrtho_range_d_ker_hypergraphLaplacian`, `isOrtho_ker_hypergraphLaplacian_range_adjoint`,
  `isOrtho_range_d_range_adjoint`, `sup_hypergraph_hodge_subspaces_eq_top`,
  `existsUnique_hypergraph_hodge_decomposition`, `kerHypergraphLaplacianHomologyEquiv`,
  `finrank_ker_hypergraphLaplacian_eq_betti`, `zeroEigenvalueCount_hypergraphLaplacian_eq_betti`,
  `toMatrix_hypergraphLaplacian_zero`, `toMatrix_hypergraphLaplacian_succ`: Hodge decomposition,
  spectral Betti count, and Laplacian matrix formulas.
- `simplicialToHypergraphLinearEquiv`, `simplicialToHypergraphHilbertEquiv`,
  `simplicialToHypergraphHilbertEquiv_d`, `simplicialToHypergraphHilbertEquiv_hodgeLaplacian`:
  isometric identification of unit-weight simplicial Laplacians with topological hypergraph
  Laplacians.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_00345

open scoped Hypergraph InnerProductSpace Matrix

/-! ### 1. Hilbert complexes and topological hypergraph Laplacians -/

section HypergraphLaplacian

/-- Canonical `Fintype` instance on `AmbientHyperedge V p` when `V` is finite, scoped to
`Papers.arxiv_2304_00345`. -/
scoped instance instFintypeAmbientHyperedge (V : Type*) [Fintype V]
    (p : ℕ) : Fintype (AmbientHyperedge V p) :=
  Fintype.ofFinite (AmbientHyperedge V p)

/-- The finite-dimensional real Hilbert chain complex of the complete hypergraph on `V`, with
standard orthonormal basis indexed by `AmbientHyperedge V n`. -/
@[reducible]
def ambientHypergraphHilbertComplex (V : Type*) [Fintype V] [LinearOrder V] :
    AlgebraicTopology.FiniteHilbertComplex where
  chain n := EuclideanSpace ℝ (AmbientHyperedge V n)
  normedAddCommGroup _ := inferInstance
  innerProductSpace _ := inferInstance
  completeSpace _ := inferInstance
  finiteDimensional _ := inferInstance
  d n := LinearMap.toContinuousLinearMap
    ((AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V n)).toLinearMap.comp
      ((TauCeti.OrderedSimplicialChain.boundary ℝ n).comp
        (AlgebraicTopology.finsuppEquivEuclideanSpace
          (AmbientHyperedge V (n + 1))).symm.toLinearMap))
  d_comp n := ContinuousLinearMap.ext fun x ↦ by
    have h0 := congrArg (fun f ↦ f ((AlgebraicTopology.finsuppEquivEuclideanSpace
        (AmbientHyperedge V (n + 2))).symm x))
      (TauCeti.OrderedSimplicialChain.boundary_boundary
        (K := (⊤ : AbstractSimplicialComplex V)) ℝ n)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply] at h0
    change (AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V n))
      ((TauCeti.OrderedSimplicialChain.boundary ℝ n)
        ((AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V (n + 1))).symm
          ((AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V (n + 1)))
            ((TauCeti.OrderedSimplicialChain.boundary ℝ (n + 1))
              ((AlgebraicTopology.finsuppEquivEuclideanSpace
                (AmbientHyperedge V (n + 2))).symm x))))) = 0
    rw [LinearEquiv.symm_apply_apply, h0, map_zero]

section FiniteHypergraph

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Applying `(ambientHypergraphHilbertComplex V).d n` in `Finsupp` coordinates yields the
simplicial boundary. -/
theorem ambientHypergraphHilbertComplex_d_symm (n : ℕ)
    (x : (ambientHypergraphHilbertComplex V).chain (n + 1)) :
    (AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V n)).symm
        ((ambientHypergraphHilbertComplex V).d n x) =
      TauCeti.OrderedSimplicialChain.boundary ℝ n
        ((AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V (n + 1))).symm x) := by
  change (AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V n)).symm
    (AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V n) _) = _
  exact LinearEquiv.symm_apply_apply _ _

/-- Action of `(ambientHypergraphHilbertComplex V).d n` on embedded `Finsupp` chains. -/
theorem ambientHypergraphHilbertComplex_d_finsupp (n : ℕ)
    (x : TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex V) ℝ (n + 1)) :
    (ambientHypergraphHilbertComplex V).d n
        (AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V (n + 1)) x) =
      AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V n)
        (TauCeti.OrderedSimplicialChain.boundary ℝ n x) := by
  apply (AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V n)).symm.injective
  rw [ambientHypergraphHilbertComplex_d_symm, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- The real infimum submodule `Inf_n(H; ℝ)` inside `(ambientHypergraphHilbertComplex V).chain n`.
-/
def hypergraphRealInfSubmodule (H : Hypergraph V) (n : ℕ) :
    Submodule ℝ ((ambientHypergraphHilbertComplex V).chain n) :=
  (hypergraphInfSubmodule H ℝ n).map
    (AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V n)).toLinearMap

/-- Definitional unfolding of `hypergraphRealInfSubmodule`. -/
theorem hypergraphRealInfSubmodule_def (H : Hypergraph V) (n : ℕ) :
    hypergraphRealInfSubmodule H n =
      (hypergraphInfSubmodule H ℝ n).map
        (AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V n)).toLinearMap :=
  rfl

/-- Membership characterization for `hypergraphRealInfSubmodule H n`. -/
@[simp]
theorem mem_hypergraphRealInfSubmodule_iff (H : Hypergraph V) (n : ℕ)
    {x : (ambientHypergraphHilbertComplex V).chain n} :
    x ∈ hypergraphRealInfSubmodule H n ↔
      (AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V n)).symm x ∈
        hypergraphInfSubmodule H ℝ n := by
  rw [hypergraphRealInfSubmodule_def, Submodule.mem_map]
  exact ⟨fun ⟨_, hy, hx⟩ ↦ hx ▸ (by simpa using hy),
    fun hx ↦ ⟨_, hx, LinearEquiv.apply_symm_apply _ x⟩⟩

/-- `hypergraphRealInfSubmodule H` is closed under the ambient differential. -/
theorem hypergraphRealInfSubmodule_d_mem (H : Hypergraph V) (n : ℕ) :
    ∀ x ∈ hypergraphRealInfSubmodule H (n + 1),
      (ambientHypergraphHilbertComplex V).d n x ∈ hypergraphRealInfSubmodule H n := by
  intro x hx
  rw [mem_hypergraphRealInfSubmodule_iff, ambientHypergraphHilbertComplex_d_symm]
  rw [mem_hypergraphRealInfSubmodule_iff] at hx
  exact AlgebraicTopology.d_mem_infSubmodule (hypergraphChainSubmodule H ℝ)
    (fun m ↦ TauCeti.OrderedSimplicialChain.boundary ℝ m)
    (fun m ↦ TauCeti.OrderedSimplicialChain.boundary_boundary ℝ m) hx

/-- Subhypergraph inclusion induces inclusion of real infimum submodules. -/
theorem hypergraphRealInfSubmodule_mono {H₁ H₂ : Hypergraph V} (h : H₁.IsSubhypergraph H₂)
    (n : ℕ) : hypergraphRealInfSubmodule H₁ n ≤ hypergraphRealInfSubmodule H₂ n := by
  rw [hypergraphRealInfSubmodule_def, hypergraphRealInfSubmodule_def]
  exact Submodule.map_mono (hypergraphInfSubmodule_mono h ℝ n)

/-- The finite-dimensional real Hilbert chain complex `(Inf_*(H; ℝ), d_*)` of a finite ordered
hypergraph `H`. -/
def hypergraphHilbertComplex (H : Hypergraph V) : AlgebraicTopology.FiniteHilbertComplex :=
  (ambientHypergraphHilbertComplex V).ofSubmoduleFamily (hypergraphRealInfSubmodule H)
    (hypergraphRealInfSubmodule_d_mem H)

/-- Canonical `ℝ`-linear equivalence between `(hypergraphHilbertComplex H).chain n` and the
degree-`n` `Finsupp` infimum submodule. -/
def hypergraphRealToInfChainEquiv (H : Hypergraph V) (n : ℕ) :
    (hypergraphHilbertComplex H).chain n ≃ₗ[ℝ]
      AlgebraicTopology.infSubmodule (hypergraphChainSubmodule H ℝ)
        (fun m ↦ TauCeti.OrderedSimplicialChain.boundary ℝ m) n where
  toFun x := ⟨(AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V n)).symm x.1,
    (mem_hypergraphRealInfSubmodule_iff H n).mp x.2⟩
  invFun y := ⟨AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V n) y.1,
    (mem_hypergraphRealInfSubmodule_iff H n).mpr
      (by
        simpa only [LinearEquiv.symm_apply_apply] using
          (show y.1 ∈ hypergraphInfSubmodule H ℝ n from y.2))⟩
  left_inv x := Subtype.ext (LinearEquiv.apply_symm_apply _ x.1)
  right_inv y := Subtype.ext (LinearEquiv.symm_apply_apply _ y.1)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Coordinate evaluation of `(hypergraphRealToInfChainEquiv H n).symm y`. -/
@[simp]
theorem coe_hypergraphRealToInfChainEquiv_symm (H : Hypergraph V) (n : ℕ)
    (y : AlgebraicTopology.infSubmodule (hypergraphChainSubmodule H ℝ)
      (fun m ↦ TauCeti.OrderedSimplicialChain.boundary ℝ m) n) :
    ((hypergraphRealToInfChainEquiv H n).symm y).1 =
      AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V n) y.1 :=
  rfl

/-- `hypergraphRealToInfChainEquiv` intertwines the Hilbert differential with `infBoundary`. -/
theorem hypergraphRealToInfChainEquiv_d (H : Hypergraph V) (n : ℕ)
    (x : (hypergraphHilbertComplex H).chain (n + 1)) :
    hypergraphRealToInfChainEquiv H n ((hypergraphHilbertComplex H).d n x) =
      AlgebraicTopology.infBoundary (hypergraphChainSubmodule H ℝ)
        (fun m ↦ TauCeti.OrderedSimplicialChain.boundary ℝ m)
        (fun m ↦ TauCeti.OrderedSimplicialChain.boundary_boundary ℝ m) n
        (hypergraphRealToInfChainEquiv H (n + 1) x) := by
  apply Subtype.ext
  rw [AlgebraicTopology.coe_infBoundary]
  have hd : ((hypergraphHilbertComplex H).d n x).1 =
      (ambientHypergraphHilbertComplex V).d n x.1 := rfl
  change (AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V n)).symm
      ((hypergraphHilbertComplex H).d n x).1 =
    TauCeti.OrderedSimplicialChain.boundary ℝ n
      ((AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V (n + 1))).symm x.1)
  rw [hd, ambientHypergraphHilbertComplex_d_symm]

/-- Canonical `ℝ`-linear isomorphism between `(hypergraphHilbertComplex H).Homology p` and
`HypergraphEmbeddedHomology H ℝ p`. -/
def hypergraphHilbertHomologyEquiv (H : Hypergraph V) (p : ℕ) :
    (hypergraphHilbertComplex H).Homology p ≃ₗ[ℝ] HypergraphEmbeddedHomology H ℝ p := by
  let e := hypergraphRealToInfChainEquiv H
  let out₁ : ∀ n, (hypergraphHilbertComplex H).chain n →ₗ[ℝ]
      (hypergraphHilbertComplex H).PrevChain n :=
    fun n ↦ ((hypergraphHilbertComplex H).outBoundary n).toLinearMap
  let out₂ := AlgebraicTopology.infOutBoundary (hypergraphChainSubmodule H ℝ)
    (fun m ↦ TauCeti.OrderedSimplicialChain.boundary ℝ m)
    (fun m ↦ TauCeti.OrderedSimplicialChain.boundary_boundary ℝ m)
  have hout : ∀ n x, x ∈ LinearMap.ker (out₁ n) ↔ e n x ∈ LinearMap.ker (out₂ n) := by
    intro n x
    cases n with
    | zero => simp [out₁, out₂]
    | succ m =>
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        AlgebraicTopology.FiniteHilbertComplex.outBoundary_succ,
        AlgebraicTopology.mem_ker_infOutBoundary_succ, ← hypergraphRealToInfChainEquiv_d,
        LinearEquiv.map_eq_zero_iff]
  let fK : LinearMap.ker (out₁ p) ≃ₗ[ℝ] LinearMap.ker (out₂ p) :=
    { toFun := fun x ↦ ⟨e p x.1, (hout p x.1).mp x.2⟩
      invFun := fun y ↦ ⟨(e p).symm y.1,
        (hout p ((e p).symm y.1)).mpr (by simpa only [LinearEquiv.apply_symm_apply] using y.2)⟩
      left_inv := fun x ↦ Subtype.ext ((e p).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((e p).apply_symm_apply y.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add (e p) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul (e p) _ _) }
  refine Submodule.Quotient.equiv _ _ fK ?_
  ext ⟨y, hy⟩
  simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
    Submodule.coe_subtype, LinearMap.coe_mk, AddHom.coe_mk, fK]
  constructor
  · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
    refine ⟨e (p + 1) w, ?_⟩
    have hdw : e p (((hypergraphHilbertComplex H).d p).toLinearMap w) =
        AlgebraicTopology.infBoundary (hypergraphChainSubmodule H ℝ)
          (fun m ↦ TauCeti.OrderedSimplicialChain.boundary ℝ m)
          (fun m ↦ TauCeti.OrderedSimplicialChain.boundary_boundary ℝ m) p (e (p + 1) w) :=
      hypergraphRealToInfChainEquiv_d H p w
    exact hdw.symm.trans ((congrArg (e p) hw).trans (congrArg Subtype.val hxy))
  · rintro ⟨u, hu⟩
    refine ⟨⟨(e p).symm y, (hout p _).mpr (by simpa using hy)⟩,
      ⟨(e (p + 1)).symm u, ?_⟩, Subtype.ext ((e p).apply_symm_apply y)⟩
    apply (e p).injective
    have hdw : e p (((hypergraphHilbertComplex H).d p).toLinearMap ((e (p + 1)).symm u)) =
        AlgebraicTopology.infBoundary (hypergraphChainSubmodule H ℝ)
          (fun m ↦ TauCeti.OrderedSimplicialChain.boundary ℝ m)
          (fun m ↦ TauCeti.OrderedSimplicialChain.boundary_boundary ℝ m) p
          (e (p + 1) ((e (p + 1)).symm u)) :=
      hypergraphRealToInfChainEquiv_d H p ((e (p + 1)).symm u)
    exact hdw.trans (by rw [LinearEquiv.apply_symm_apply, hu, LinearEquiv.apply_symm_apply])

/-- The Betti number `(hypergraphHilbertComplex H).bettiNumber p` equals `hypergraphBetti H ℝ p`.
-/
theorem bettiNumber_hypergraphHilbertComplex_eq (H : Hypergraph V) (p : ℕ) :
    (hypergraphHilbertComplex H).bettiNumber p = hypergraphBetti H ℝ p := by
  rw [AlgebraicTopology.FiniteHilbertComplex.bettiNumber_def, hypergraphBetti_def]
  exact (hypergraphHilbertHomologyEquiv H p).finrank_eq

/-- Isometric chain inclusion induced by a subhypergraph relation `H₁.IsSubhypergraph H₂`. -/
def hypergraphInclusionChainHom {H₁ H₂ : Hypergraph V} (h : H₁.IsSubhypergraph H₂) :
    AlgebraicTopology.IsometricChainHom
      (hypergraphHilbertComplex H₁) (hypergraphHilbertComplex H₂) :=
  AlgebraicTopology.IsometricChainHom.ofSubmoduleLE
    (hypergraphRealInfSubmodule_d_mem H₁)
    (hypergraphRealInfSubmodule_d_mem H₂)
    (hypergraphRealInfSubmodule_mono h)

/-- The `p`-th topological hypergraph Laplacian `Δ_p^H : Inf_p(H; ℝ) →L[ℝ] Inf_p(H; ℝ)`. -/
def hypergraphLaplacian (H : Hypergraph V) (p : ℕ) :
    (hypergraphHilbertComplex H).chain p →L[ℝ] (hypergraphHilbertComplex H).chain p :=
  (hypergraphHilbertComplex H).hodgeLaplacian p

/-- Definitional unfolding of `hypergraphLaplacian`. -/
theorem hypergraphLaplacian_def (H : Hypergraph V) (p : ℕ) :
    hypergraphLaplacian H p = (hypergraphHilbertComplex H).hodgeLaplacian p :=
  rfl

/-- `hypergraphLaplacian H p` is self-adjoint. -/
theorem isSelfAdjoint_hypergraphLaplacian (H : Hypergraph V) (p : ℕ) :
    IsSelfAdjoint (hypergraphLaplacian H p) :=
  AlgebraicTopology.isSelfAdjoint_persistentLaplacian
    (AlgebraicTopology.IsometricChainHom.id (hypergraphHilbertComplex H)) p

/-- `hypergraphLaplacian H p` is positive (non-negative definite). -/
theorem isPositive_hypergraphLaplacian (H : Hypergraph V) (p : ℕ) :
    (hypergraphLaplacian H p).IsPositive :=
  AlgebraicTopology.isPositive_persistentLaplacian
    (AlgebraicTopology.IsometricChainHom.id (hypergraphHilbertComplex H)) p

/-- As a linear endomorphism, `hypergraphLaplacian H p` is symmetric. -/
theorem isSymmetric_hypergraphLaplacian (H : Hypergraph V) (p : ℕ) :
    (hypergraphLaplacian H p).toLinearMap.IsSymmetric :=
  (isSelfAdjoint_hypergraphLaplacian H p).isSymmetric

end FiniteHypergraph

/-! ### 2. General `FiniteHilbertComplex` Hodge Laplacian identities -/

/-- `persistentDomain` of the identity isometric chain map is `⊤`. -/
theorem persistentDomain_id_eq_top (A : AlgebraicTopology.FiniteHilbertComplex) (n : ℕ) :
    AlgebraicTopology.persistentDomain (AlgebraicTopology.IsometricChainHom.id A) n = ⊤ := by
  rw [AlgebraicTopology.persistentDomain_def, eq_top_iff]
  intro x _
  rw [Submodule.mem_comap, LinearMap.mem_range]
  exact ⟨A.d n x, rfl⟩

private theorem persistentBoundary_id_eq (A : AlgebraicTopology.FiniteHilbertComplex) (n : ℕ) :
    AlgebraicTopology.persistentBoundary (AlgebraicTopology.IsometricChainHom.id A) n =
      (A.d n).comp (LinearIsometryEquiv.ofTop (A.chain (n + 1)) _
        (persistentDomain_id_eq_top A n)).toContinuousLinearMap := by
  ext x
  have hadj_id :
      ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ (A.chain n)) =
        ContinuousLinearMap.id ℝ (A.chain n) := by
    ext y
    apply ext_inner_right ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  simp only [AlgebraicTopology.persistentBoundary_def, AlgebraicTopology.IsometricChainHom.id_map,
    LinearIsometry.id_toContinuousLinearMap, hadj_id, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]
  rfl

private theorem persistentBoundary_id_comp_adjoint (A : AlgebraicTopology.FiniteHilbertComplex)
    (n : ℕ) :
    (AlgebraicTopology.persistentBoundary (AlgebraicTopology.IsometricChainHom.id A) n) ∘L
        ContinuousLinearMap.adjoint
          (AlgebraicTopology.persistentBoundary (AlgebraicTopology.IsometricChainHom.id A) n) =
      A.d n ∘L ContinuousLinearMap.adjoint (A.d n) := by
  let e : AlgebraicTopology.persistentDomain (AlgebraicTopology.IsometricChainHom.id A) n ≃ₗᵢ[ℝ]
      A.chain (n + 1) :=
    LinearIsometryEquiv.ofTop (A.chain (n + 1)) _ (persistentDomain_id_eq_top A n)
  have hpb :
      AlgebraicTopology.persistentBoundary (AlgebraicTopology.IsometricChainHom.id A) n =
        (A.d n).comp e.toContinuousLinearMap :=
    persistentBoundary_id_eq A n
  have hadj :
      ContinuousLinearMap.adjoint
          (AlgebraicTopology.persistentBoundary (AlgebraicTopology.IsometricChainHom.id A) n) =
        e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.adjoint (A.d n)) := by
    refine ContinuousLinearMap.ext fun y ↦ ?_
    apply ext_inner_right ℝ
    intro u
    have he_coe : ∀ z, e.toContinuousLinearMap z = e z := fun _ ↦ rfl
    have he_symm_coe : ∀ z, e.symm.toContinuousLinearMap z = e.symm z := fun _ ↦ rfl
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply,
      he_symm_coe, ← e.inner_map_map, e.apply_symm_apply, hpb,
      ContinuousLinearMap.comp_apply, he_coe, ContinuousLinearMap.adjoint_inner_left]
  rw [hadj, hpb, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc e.toContinuousLinearMap]
  have hid : e.toContinuousLinearMap.comp e.symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (A.chain (n + 1)) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change e (e.symm x) = x
    simp
  rw [hid, ContinuousLinearMap.id_comp]

/-- Degree-`0` formula for `(A.hodgeLaplacian 0)` in a `FiniteHilbertComplex`. -/
theorem finiteHilbertComplex_hodgeLaplacian_zero (A : AlgebraicTopology.FiniteHilbertComplex) :
    A.hodgeLaplacian 0 = A.d 0 ∘L ContinuousLinearMap.adjoint (A.d 0) := by
  rw [AlgebraicTopology.FiniteHilbertComplex.hodgeLaplacian_def,
    AlgebraicTopology.persistentLaplacian_zero, persistentBoundary_id_comp_adjoint]

/-- Positive-degree formula for `(A.hodgeLaplacian (n + 1))` in a `FiniteHilbertComplex`. -/
theorem finiteHilbertComplex_hodgeLaplacian_succ (A : AlgebraicTopology.FiniteHilbertComplex)
    (n : ℕ) :
    A.hodgeLaplacian (n + 1) =
      A.d (n + 1) ∘L ContinuousLinearMap.adjoint (A.d (n + 1)) +
        ContinuousLinearMap.adjoint (A.d n) ∘L A.d n := by
  rw [AlgebraicTopology.FiniteHilbertComplex.hodgeLaplacian_def,
    AlgebraicTopology.persistentLaplacian_succ, persistentBoundary_id_comp_adjoint]

/-- Kernel characterization `ker (A.hodgeLaplacian p) = ker (outBoundary p) ⊓ ker (d_p)^*`. -/
theorem ker_finiteHilbertComplex_hodgeLaplacian (A : AlgebraicTopology.FiniteHilbertComplex)
    (p : ℕ) :
    LinearMap.ker (A.hodgeLaplacian p).toLinearMap =
      LinearMap.ker (A.outBoundary p).toLinearMap ⊓
        LinearMap.ker (ContinuousLinearMap.adjoint (A.d p)).toLinearMap := by
  rw [AlgebraicTopology.FiniteHilbertComplex.hodgeLaplacian_def,
    AlgebraicTopology.ker_persistentLaplacian, inf_comm]
  congr 1
  ext x
  let e : AlgebraicTopology.persistentDomain (AlgebraicTopology.IsometricChainHom.id A) p ≃ₗᵢ[ℝ]
      A.chain (p + 1) :=
    LinearIsometryEquiv.ofTop (A.chain (p + 1)) _ (persistentDomain_id_eq_top A p)
  have hpb := DFunLike.congr_fun (persistentBoundary_id_eq A p)
  have hadj :
      ContinuousLinearMap.adjoint
          (AlgebraicTopology.persistentBoundary (AlgebraicTopology.IsometricChainHom.id A) p) x =
        e.symm (ContinuousLinearMap.adjoint (A.d p) x) := by
    apply ext_inner_right ℝ
    intro u
    have he_coe : ∀ z, (LinearIsometryEquiv.ofTop (A.chain (p + 1)) _
        (persistentDomain_id_eq_top A p)).toContinuousLinearMap z = e z := fun _ ↦ rfl
    rw [ContinuousLinearMap.adjoint_inner_left, ← e.inner_map_map, e.apply_symm_apply,
      ContinuousLinearMap.adjoint_inner_left, hpb u, ContinuousLinearMap.comp_apply, he_coe]
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hadj, EmbeddingLike.map_eq_zero_iff]

/-- Range equality for `persistentBoundary (IsometricChainHom.id A) n`. -/
theorem range_persistentBoundary_id (A : AlgebraicTopology.FiniteHilbertComplex) (n : ℕ) :
    LinearMap.range (AlgebraicTopology.persistentBoundary
        (AlgebraicTopology.IsometricChainHom.id A) n).toLinearMap =
      LinearMap.range (A.d n).toLinearMap := by
  ext y
  rw [AlgebraicTopology.mem_range_persistentBoundary_iff]
  rfl

/-! ### 3. Hodge decomposition, spectral Betti count, and matrix formulas -/

section HodgeAndSpectral

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Degree-`0` formula `Δ_0^H = d_1 ∘ (d_1)^*`. -/
theorem hypergraphLaplacian_zero (H : Hypergraph V) :
    hypergraphLaplacian H 0 =
      (hypergraphHilbertComplex H).d 0 ∘L
        ContinuousLinearMap.adjoint ((hypergraphHilbertComplex H).d 0) :=
  finiteHilbertComplex_hodgeLaplacian_zero (hypergraphHilbertComplex H)

/-- Positive-degree formula `Δ_{p+1}^H = d_{p+2} ∘ (d_{p+2})^* + (d_{p+1})^* ∘ d_{p+1}`. -/
theorem hypergraphLaplacian_succ (H : Hypergraph V) (p : ℕ) :
    hypergraphLaplacian H (p + 1) =
      (hypergraphHilbertComplex H).d (p + 1) ∘L
          ContinuousLinearMap.adjoint ((hypergraphHilbertComplex H).d (p + 1)) +
        ContinuousLinearMap.adjoint ((hypergraphHilbertComplex H).d p) ∘L
          (hypergraphHilbertComplex H).d p :=
  finiteHilbertComplex_hodgeLaplacian_succ (hypergraphHilbertComplex H) p

/-- Kernel of `hypergraphLaplacian H p` equals `ker d_p^out ⊓ ker (d_{p+1})^*`. -/
theorem ker_hypergraphLaplacian_eq_inf_ker (H : Hypergraph V) (p : ℕ) :
    LinearMap.ker (hypergraphLaplacian H p).toLinearMap =
      LinearMap.ker ((hypergraphHilbertComplex H).outBoundary p).toLinearMap ⊓
        LinearMap.ker (ContinuousLinearMap.adjoint
          ((hypergraphHilbertComplex H).d p)).toLinearMap :=
  ker_finiteHilbertComplex_hodgeLaplacian (hypergraphHilbertComplex H) p

/-- `Im d_{p+1}` and `ker Δ_p^H` are orthogonal. -/
theorem isOrtho_range_d_ker_hypergraphLaplacian (H : Hypergraph V) (p : ℕ) :
    LinearMap.range ((hypergraphHilbertComplex H).d p).toLinearMap ⟂
      LinearMap.ker (hypergraphLaplacian H p).toLinearMap := by
  rw [← range_persistentBoundary_id (hypergraphHilbertComplex H) p, hypergraphLaplacian_def,
    AlgebraicTopology.FiniteHilbertComplex.hodgeLaplacian_def]
  exact AlgebraicTopology.isOrtho_range_persistentBoundary_ker_persistentLaplacian
    (AlgebraicTopology.IsometricChainHom.id (hypergraphHilbertComplex H)) p

/-- `ker Δ_p^H` and `Im (d_p)^*` are orthogonal. -/
theorem isOrtho_ker_hypergraphLaplacian_range_adjoint (H : Hypergraph V) (p : ℕ) :
    LinearMap.ker (hypergraphLaplacian H p).toLinearMap ⟂
      LinearMap.range (ContinuousLinearMap.adjoint
        ((hypergraphHilbertComplex H).outBoundary p)).toLinearMap := by
  rw [hypergraphLaplacian_def, AlgebraicTopology.FiniteHilbertComplex.hodgeLaplacian_def]
  exact AlgebraicTopology.isOrtho_ker_persistentLaplacian_range_adjoint_outBoundary
    (AlgebraicTopology.IsometricChainHom.id (hypergraphHilbertComplex H)) p

/-- `Im d_{p+1}` and `Im (d_p)^*` are orthogonal. -/
theorem isOrtho_range_d_range_adjoint (H : Hypergraph V) (p : ℕ) :
    LinearMap.range ((hypergraphHilbertComplex H).d p).toLinearMap ⟂
      LinearMap.range (ContinuousLinearMap.adjoint
        ((hypergraphHilbertComplex H).outBoundary p)).toLinearMap := by
  rw [← range_persistentBoundary_id (hypergraphHilbertComplex H) p]
  exact AlgebraicTopology.isOrtho_range_persistentBoundary_range_adjoint_outBoundary
    (AlgebraicTopology.IsometricChainHom.id (hypergraphHilbertComplex H)) p

/-- Orthogonal Hodge splitting of `Inf_p(H; ℝ)` into `Im d_{p+1} ⊔ ker Δ_p^H ⊔ Im (d_p)^*`. -/
theorem sup_hypergraph_hodge_subspaces_eq_top (H : Hypergraph V) (p : ℕ) :
    LinearMap.range ((hypergraphHilbertComplex H).d p).toLinearMap ⊔
        LinearMap.ker (hypergraphLaplacian H p).toLinearMap ⊔
      LinearMap.range (ContinuousLinearMap.adjoint
        ((hypergraphHilbertComplex H).outBoundary p)).toLinearMap = ⊤ := by
  rw [← range_persistentBoundary_id (hypergraphHilbertComplex H) p, hypergraphLaplacian_def,
    AlgebraicTopology.FiniteHilbertComplex.hodgeLaplacian_def]
  exact AlgebraicTopology.sup_persistentHodge_subspaces_eq_top
    (AlgebraicTopology.IsometricChainHom.id (hypergraphHilbertComplex H)) p

/-- Unique three-way orthogonal Hodge decomposition of every chain in `Inf_p(H; ℝ)`. -/
theorem existsUnique_hypergraph_hodge_decomposition (H : Hypergraph V) (p : ℕ)
    (x : (hypergraphHilbertComplex H).chain p) :
    ∃! bjc : LinearMap.range ((hypergraphHilbertComplex H).d p).toLinearMap ×
        LinearMap.ker (hypergraphLaplacian H p).toLinearMap ×
        LinearMap.range (ContinuousLinearMap.adjoint
          ((hypergraphHilbertComplex H).outBoundary p)).toLinearMap,
      x = (bjc.1 : (hypergraphHilbertComplex H).chain p) +
        (bjc.2.1 : (hypergraphHilbertComplex H).chain p) +
        (bjc.2.2 : (hypergraphHilbertComplex H).chain p) := by
  let A := hypergraphHilbertComplex H
  let eRng := LinearEquiv.ofEq _ _ (range_persistentBoundary_id A p)
  obtain ⟨⟨b0, h0, c0⟩, hsum0, huniq0⟩ :=
    AlgebraicTopology.existsUnique_persistentHodge_decomposition
      (AlgebraicTopology.IsometricChainHom.id A) p x
  refine ⟨(eRng b0, h0, c0), hsum0, ?_⟩
  rintro ⟨b, h, c⟩ hsum
  have heq := huniq0 (eRng.symm b, h, c) hsum
  simp only [Prod.ext_iff] at heq ⊢
  exact ⟨by rw [← heq.1, eRng.apply_symm_apply], heq.2.1, heq.2.2⟩

/-- Kernel-homology linear isomorphism `ker Δ_p^H ≃ₗ[ℝ] H_p(H; ℝ)`. -/
def kerHypergraphLaplacianHomologyEquiv (H : Hypergraph V) (p : ℕ) :
    LinearMap.ker (hypergraphLaplacian H p).toLinearMap ≃ₗ[ℝ]
      HypergraphEmbeddedHomology H ℝ p :=
  ((hypergraphHilbertComplex H).harmonicHomologyEquiv p).trans
    (hypergraphHilbertHomologyEquiv H p)

/-- The dimension of `ker Δ_p^H` equals the `p`-th embedded Betti number `hypergraphBetti H ℝ p`.
-/
theorem finrank_ker_hypergraphLaplacian_eq_betti (H : Hypergraph V) (p : ℕ) :
    Module.finrank ℝ (LinearMap.ker (hypergraphLaplacian H p).toLinearMap) =
      hypergraphBetti H ℝ p := by
  rw [hypergraphBetti_def]
  exact (kerHypergraphLaplacianHomologyEquiv H p).finrank_eq

/-- The number of zero eigenvalues (with multiplicity) of `hypergraphLaplacian H p` equals the
`p`-th embedded Betti number `hypergraphBetti H ℝ p`. -/
theorem zeroEigenvalueCount_hypergraphLaplacian_eq_betti (H : Hypergraph V) (p : ℕ) :
    AlgebraicTopology.zeroEigenvalueCount (hypergraphLaplacian H p)
        (isSymmetric_hypergraphLaplacian H p) =
      hypergraphBetti H ℝ p := by
  rw [AlgebraicTopology.zeroEigenvalueCount_eq_finrank_ker,
    finrank_ker_hypergraphLaplacian_eq_betti]

end HodgeAndSpectral

private theorem leftBoundaryMatrix_persistentBoundary_id {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    (A : AlgebraicTopology.FiniteHilbertComplex) (n : ℕ)
    (b₀ : OrthonormalBasis ι₀ ℝ (A.chain n))
    (b₁ : OrthonormalBasis ι₁ ℝ (A.chain (n + 1))) :
    AlgebraicTopology.leftBoundaryMatrix
        (AlgebraicTopology.persistentBoundary (AlgebraicTopology.IsometricChainHom.id A) n)
        (b₁.map (LinearIsometryEquiv.ofTop (A.chain (n + 1)) _
          (persistentDomain_id_eq_top A n)).symm) b₀ =
      AlgebraicTopology.leftBoundaryMatrix (A.d n) b₁ b₀ := by
  ext i k
  rw [AlgebraicTopology.leftBoundaryMatrix_apply, AlgebraicTopology.leftBoundaryMatrix_apply,
    OrthonormalBasis.map_apply]
  have hmap := AlgebraicTopology.map_persistentBoundary
    (AlgebraicTopology.IsometricChainHom.id A) n
    ((LinearIsometryEquiv.ofTop (A.chain (n + 1)) _ (persistentDomain_id_eq_top A n)).symm (b₁ i))
  change AlgebraicTopology.persistentBoundary
      (AlgebraicTopology.IsometricChainHom.id A) n _ = A.d n (b₁ i) at hmap
  rw [hmap]

/-- Orthonormal-basis matrix formula for `(A.hodgeLaplacian 0)` in a `FiniteHilbertComplex`:
`L_0 = B_1^T * B_1`. -/
theorem finiteHilbertComplex_toMatrix_hodgeLaplacian_zero {ι₀ ι₁ : Type*} [Fintype ι₀]
    [Fintype ι₁] [DecidableEq ι₀] (A : AlgebraicTopology.FiniteHilbertComplex)
    (b₀ : OrthonormalBasis ι₀ ℝ (A.chain 0)) (b₁ : OrthonormalBasis ι₁ ℝ (A.chain 1)) :
    (A.hodgeLaplacian 0).toLinearMap.toMatrix b₀.toBasis b₀.toBasis =
      (AlgebraicTopology.leftBoundaryMatrix (A.d 0) b₁ b₀)ᵀ *
        AlgebraicTopology.leftBoundaryMatrix (A.d 0) b₁ b₀ := by
  rw [AlgebraicTopology.FiniteHilbertComplex.hodgeLaplacian_def]
  have h := AlgebraicTopology.toMatrix_persistentLaplacian
    (AlgebraicTopology.IsometricChainHom.id A) 0
    (b₁.map (LinearIsometryEquiv.ofTop (A.chain 1) _ (persistentDomain_id_eq_top A 0)).symm)
    b₀ (stdOrthonormalBasis ℝ (A.PrevChain 0))
  rw [leftBoundaryMatrix_persistentBoundary_id] at h
  have hz : AlgebraicTopology.leftBoundaryMatrix (A.outBoundary 0) b₀
      (stdOrthonormalBasis ℝ (A.PrevChain 0)) = 0 := by
    ext i k
    rw [AlgebraicTopology.leftBoundaryMatrix_apply,
      AlgebraicTopology.FiniteHilbertComplex.outBoundary_zero, zero_apply,
      inner_zero_left, Matrix.zero_apply]
  rw [hz, Matrix.zero_mul, add_zero] at h
  exact h

/-- Orthonormal-basis matrix formula for `(A.hodgeLaplacian (n + 1))` in a `FiniteHilbertComplex`:
`L_{n+1} = B_{n+2}^T * B_{n+2} + B_{n+1} * B_{n+1}^T`. -/
theorem finiteHilbertComplex_toMatrix_hodgeLaplacian_succ {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] (A : AlgebraicTopology.FiniteHilbertComplex)
    (n : ℕ) (b₀ : OrthonormalBasis ι₀ ℝ (A.chain n))
    (b₁ : OrthonormalBasis ι₁ ℝ (A.chain (n + 1)))
    (b₂ : OrthonormalBasis ι₂ ℝ (A.chain (n + 2))) :
    (A.hodgeLaplacian (n + 1)).toLinearMap.toMatrix b₁.toBasis b₁.toBasis =
      (AlgebraicTopology.leftBoundaryMatrix (A.d (n + 1)) b₂ b₁)ᵀ *
          AlgebraicTopology.leftBoundaryMatrix (A.d (n + 1)) b₂ b₁ +
        AlgebraicTopology.leftBoundaryMatrix (A.d n) b₁ b₀ *
          (AlgebraicTopology.leftBoundaryMatrix (A.d n) b₁ b₀)ᵀ := by
  rw [AlgebraicTopology.FiniteHilbertComplex.hodgeLaplacian_def]
  have h := AlgebraicTopology.toMatrix_persistentLaplacian
    (AlgebraicTopology.IsometricChainHom.id A) (n + 1)
    (b₂.map (LinearIsometryEquiv.ofTop (A.chain (n + 2)) _
      (persistentDomain_id_eq_top A (n + 1))).symm) b₁ b₀
  rw [leftBoundaryMatrix_persistentBoundary_id,
    AlgebraicTopology.FiniteHilbertComplex.outBoundary_succ] at h
  exact h

/-- Orthonormal-basis matrix formula for the `0`-th topological hypergraph Laplacian. -/
theorem toMatrix_hypergraphLaplacian_zero {V ι₀ ι₁ : Type*} [Fintype V] [LinearOrder V]
    [Fintype ι₀] [Fintype ι₁] [DecidableEq ι₀] (H : Hypergraph V)
    (b₀ : OrthonormalBasis ι₀ ℝ ((hypergraphHilbertComplex H).chain 0))
    (b₁ : OrthonormalBasis ι₁ ℝ ((hypergraphHilbertComplex H).chain 1)) :
    (hypergraphLaplacian H 0).toLinearMap.toMatrix b₀.toBasis b₀.toBasis =
      (AlgebraicTopology.leftBoundaryMatrix
          ((hypergraphHilbertComplex H).d 0) b₁ b₀)ᵀ *
        AlgebraicTopology.leftBoundaryMatrix ((hypergraphHilbertComplex H).d 0) b₁ b₀ :=
  finiteHilbertComplex_toMatrix_hodgeLaplacian_zero (hypergraphHilbertComplex H) b₀ b₁

/-- Orthonormal-basis matrix formula for the `(p + 1)`-th topological hypergraph Laplacian. -/
theorem toMatrix_hypergraphLaplacian_succ {V ι₀ ι₁ ι₂ : Type*} [Fintype V] [LinearOrder V]
    [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] (H : Hypergraph V) (p : ℕ)
    (b₀ : OrthonormalBasis ι₀ ℝ ((hypergraphHilbertComplex H).chain p))
    (b₁ : OrthonormalBasis ι₁ ℝ ((hypergraphHilbertComplex H).chain (p + 1)))
    (b₂ : OrthonormalBasis ι₂ ℝ ((hypergraphHilbertComplex H).chain (p + 2))) :
    (hypergraphLaplacian H (p + 1)).toLinearMap.toMatrix b₁.toBasis b₁.toBasis =
      (AlgebraicTopology.leftBoundaryMatrix
          ((hypergraphHilbertComplex H).d (p + 1)) b₂ b₁)ᵀ *
          AlgebraicTopology.leftBoundaryMatrix ((hypergraphHilbertComplex H).d (p + 1)) b₂ b₁ +
        AlgebraicTopology.leftBoundaryMatrix ((hypergraphHilbertComplex H).d p) b₁ b₀ *
          (AlgebraicTopology.leftBoundaryMatrix ((hypergraphHilbertComplex H).d p) b₁ b₀)ᵀ :=
  finiteHilbertComplex_toMatrix_hodgeLaplacian_succ (hypergraphHilbertComplex H) p b₀ b₁ b₂

/-! ### 4. Simplicial Laplacian reduction -/

private theorem hilbertChain_norm_sq {V : Type*} (K : AbstractSimplicialComplex V) (n : ℕ)
    [Fintype (K.RealizationCell n)] (x : K.HilbertChain n) :
    ‖x‖ ^ 2 = ∑ c : K.RealizationCell n, (x c) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

section SimplicialLaplacianReduction

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Underlying `ℝ`-linear equivalence between unit-weight simplicial `n`-chains of `K` and
real infimum `n`-chains of `simplicialComplexToHypergraph K`. -/
def simplicialToHypergraphLinearEquiv (K : AbstractSimplicialComplex V) (n : ℕ) :
    K.HilbertChain n ≃ₗ[ℝ]
      (hypergraphHilbertComplex (simplicialComplexToHypergraph K)).chain n :=
  (K.weightScaleEquiv K.isPositiveSimplicialWeight_unitSimplicialWeight n).trans
    ((simplicialToInfChainEquiv K ℝ n).trans
      (hypergraphRealToInfChainEquiv (simplicialComplexToHypergraph K) n).symm)

private theorem simplicialToHypergraphLinearEquiv_norm_sq (K : AbstractSimplicialComplex V) (n : ℕ)
    (x : K.HilbertChain n) :
    ‖simplicialToHypergraphLinearEquiv K n x‖ ^ 2 = ‖x‖ ^ 2 := by
  classical
  let instF : Fintype (K.RealizationCell n) := Fintype.ofFinite (K.RealizationCell n)
  have hlhs : ‖(simplicialToHypergraphLinearEquiv K n x).1‖ ^ 2 =
      ∑ d : AmbientHyperedge V n, ((simplicialToHypergraphLinearEquiv K n x).1 d) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  change ‖(simplicialToHypergraphLinearEquiv K n x).1‖ ^ 2 = ‖x‖ ^ 2
  rw [hlhs, hilbertChain_norm_sq K n x]
  let z := K.weightScaleEquiv K.isPositiveSimplicialWeight_unitSimplicialWeight n x
  have hcoord : ∀ d : AmbientHyperedge V n,
      (simplicialToHypergraphLinearEquiv K n x).1 d =
        (Finsupp.mapDomain (realizationCellToAmbient K n) z) d := by
    intro d
    change (AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V n)
      ((simplicialToInfChainEquiv K ℝ n) z).1) d = _
    rw [simplicialToInfChainEquiv_apply, AlgebraicTopology.finsuppEquivEuclideanSpace_apply,
      orderedSimplicialChain_inclusion_eq_lmapDomain, Finsupp.lmapDomain_apply]
  simp_rw [hcoord]
  let S : Finset (AmbientHyperedge V n) := Finset.univ.image (realizationCellToAmbient K n)
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun d _ hd ↦ by
    have hnr : d ∉ Set.range (realizationCellToAmbient K n) := by
      rintro ⟨c, rfl⟩
      exact hd (Finset.mem_image_of_mem _ (Finset.mem_univ c))
    rw [Finsupp.mapDomain_of_notMem_range z d hnr, sq, mul_zero])]
  rw [Finset.sum_image (fun a _ b _ h ↦ realizationCellToAmbient_injective K n h)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hval : (Finsupp.mapDomain (realizationCellToAmbient K n) z)
      (realizationCellToAmbient K n c) = z c :=
    Finsupp.mapDomain_apply_of_injective (realizationCellToAmbient_injective K n) z c
  have hzx : z c = x c := by
    simp [z, AbstractSimplicialComplex.weightScaleEquiv_apply,
      AbstractSimplicialComplex.unitSimplicialWeight_apply]
  exact congrArg (· ^ 2) (hval.trans hzx)

/-- Linear isometric equivalence identifying the unit-weight simplicial Hilbert `n`-chain space
`K.HilbertChain n` with the real infimum chain space
`(hypergraphHilbertComplex (simplicialComplexToHypergraph K)).chain n` of the hypergraph
associated to `K`. -/
def simplicialToHypergraphHilbertEquiv (K : AbstractSimplicialComplex V) (n : ℕ) :
    K.HilbertChain n ≃ₗᵢ[ℝ]
      (hypergraphHilbertComplex (simplicialComplexToHypergraph K)).chain n where
  toLinearEquiv := simplicialToHypergraphLinearEquiv K n
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact simplicialToHypergraphLinearEquiv_norm_sq K n x

/-- Evaluation of `simplicialToHypergraphHilbertEquiv`. -/
@[simp]
theorem simplicialToHypergraphHilbertEquiv_apply (K : AbstractSimplicialComplex V) (n : ℕ)
    (x : K.HilbertChain n) :
    simplicialToHypergraphHilbertEquiv K n x =
      (hypergraphRealToInfChainEquiv (simplicialComplexToHypergraph K) n).symm
        (simplicialToInfChainEquiv K ℝ n
          (K.weightScaleEquiv K.isPositiveSimplicialWeight_unitSimplicialWeight n x)) :=
  rfl

/-- `simplicialToHypergraphHilbertEquiv` intertwines the unit-weight simplicial boundary with the
hypergraph infimum differential. -/
theorem simplicialToHypergraphHilbertEquiv_d (K : AbstractSimplicialComplex V) (n : ℕ)
    (x : K.HilbertChain (n + 1)) :
    simplicialToHypergraphHilbertEquiv K n
        (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight n x) =
      (hypergraphHilbertComplex (simplicialComplexToHypergraph K)).d n
        (simplicialToHypergraphHilbertEquiv K (n + 1) x) := by
  apply (hypergraphRealToInfChainEquiv (simplicialComplexToHypergraph K) n).injective
  have hl : hypergraphRealToInfChainEquiv (simplicialComplexToHypergraph K) n
      (simplicialToHypergraphHilbertEquiv K n
        (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight n x)) =
      simplicialToInfChainEquiv K ℝ n (TauCeti.OrderedSimplicialChain.boundary ℝ n
        (K.weightScaleEquiv K.isPositiveSimplicialWeight_unitSimplicialWeight (n + 1) x)) := by
    rw [simplicialToHypergraphHilbertEquiv_apply, LinearEquiv.apply_symm_apply,
      K.weightScaleEquiv_weightedBoundary]
  have hr : hypergraphRealToInfChainEquiv (simplicialComplexToHypergraph K) n
      ((hypergraphHilbertComplex (simplicialComplexToHypergraph K)).d n
        (simplicialToHypergraphHilbertEquiv K (n + 1) x)) =
      AlgebraicTopology.infBoundary
        (hypergraphChainSubmodule (simplicialComplexToHypergraph K) ℝ)
        (fun m ↦ TauCeti.OrderedSimplicialChain.boundary ℝ m)
        (fun m ↦ TauCeti.OrderedSimplicialChain.boundary_boundary ℝ m) n
        (simplicialToInfChainEquiv K ℝ (n + 1)
          (K.weightScaleEquiv K.isPositiveSimplicialWeight_unitSimplicialWeight (n + 1) x)) := by
    rw [hypergraphRealToInfChainEquiv_d, simplicialToHypergraphHilbertEquiv_apply,
      LinearEquiv.apply_symm_apply]
  rw [hl, hr, simplicialToInfChainEquiv_boundary]

private theorem linearIsometryEquiv_adjoint_comm {U V U' V' : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] [CompleteSpace U']
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
    (eU : U ≃ₗᵢ[ℝ] U') (eV : V ≃ₗᵢ[ℝ] V') (T : U →L[ℝ] V) (T' : U' →L[ℝ] V')
    (hcomm : ∀ u, eV (T u) = T' (eU u)) (v : V) :
    eU (ContinuousLinearMap.adjoint T v) = ContinuousLinearMap.adjoint T' (eV v) := by
  apply ext_inner_right ℝ
  intro u'
  rw [← eU.apply_symm_apply u', eU.inner_map_map, ContinuousLinearMap.adjoint_inner_left,
    ← eV.inner_map_map, hcomm, eU.apply_symm_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Reduction of topological hypergraph Laplacians to simplicial Laplacians: for any finite
abstract simplicial complex `K`, `simplicialToHypergraphHilbertEquiv K p` conjugates the unit-weight
simplicial Hodge Laplacian of `K` into `hypergraphLaplacian (simplicialComplexToHypergraph K) p`.
-/
theorem simplicialToHypergraphHilbertEquiv_hodgeLaplacian (K : AbstractSimplicialComplex V)
    (p : ℕ) (x : K.HilbertChain p) :
    simplicialToHypergraphHilbertEquiv K p
        (K.hodgeLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight p x) =
      hypergraphLaplacian (simplicialComplexToHypergraph K) p
        (simplicialToHypergraphHilbertEquiv K p x) := by
  cases p with
  | zero =>
    rw [K.hodgeLaplacian_zero, hypergraphLaplacian_zero]
    simp only [ContinuousLinearMap.comp_apply]
    rw [simplicialToHypergraphHilbertEquiv_d]
    congr 1
    exact linearIsometryEquiv_adjoint_comm (simplicialToHypergraphHilbertEquiv K 1)
      (simplicialToHypergraphHilbertEquiv K 0)
      (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight 0)
      ((hypergraphHilbertComplex (simplicialComplexToHypergraph K)).d 0)
      (simplicialToHypergraphHilbertEquiv_d K 0) x
  | succ m =>
    rw [K.hodgeLaplacian_succ, hypergraphLaplacian_succ]
    simp only [add_apply, ContinuousLinearMap.comp_apply, map_add]
    congr 1
    · rw [simplicialToHypergraphHilbertEquiv_d]
      congr 1
      exact linearIsometryEquiv_adjoint_comm (simplicialToHypergraphHilbertEquiv K (m + 2))
        (simplicialToHypergraphHilbertEquiv K (m + 1))
        (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight (m + 1))
        ((hypergraphHilbertComplex (simplicialComplexToHypergraph K)).d (m + 1))
        (simplicialToHypergraphHilbertEquiv_d K (m + 1)) x
    · rw [linearIsometryEquiv_adjoint_comm (simplicialToHypergraphHilbertEquiv K (m + 1))
        (simplicialToHypergraphHilbertEquiv K m)
        (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight m)
        ((hypergraphHilbertComplex (simplicialComplexToHypergraph K)).d m)
        (simplicialToHypergraphHilbertEquiv_d K m)
        (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight m x),
        simplicialToHypergraphHilbertEquiv_d]

end SimplicialLaplacianReduction

end HypergraphLaplacian

end Papers.arxiv_2304_00345
