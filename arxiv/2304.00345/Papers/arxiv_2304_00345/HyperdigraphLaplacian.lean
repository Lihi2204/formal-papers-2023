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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2304_00345.Hyperdigraph
public import Papers.arxiv_2304_00345.HypergraphLaplacian

/-!
# Topological Hyperdigraph Laplacians, Hodge Decomposition, and Connectivity

Formalization of Section 3.3 of arXiv:2304.00345 under standard Lean axioms: the real Hilbert
chain complex `(Ω_*(H; ℝ), d_*)`, topological hyperdigraph Laplacian `Δ_p^H`, self-adjointness
and positivity, repaired Hodge splitting `Im d_{p+1} ⊔ ker Δ_p^H ⊔ Im (d_p)^*`,
harmonic-homology isomorphism, Betti eigenvalue count, matrix formulas, `λ_0(1) = 0`, and
`λ_0(2) > 0` iff `0`-hyperedges are connected in `hyperdigraphOneEdgeGraph`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_00345

open AlgebraicTopology AbstractSimplicialComplex
open scoped Papers.arxiv_2304_00345 InnerProductSpace Matrix

/-! ### 1. Hilbert chain complex and topological hyperdigraph Laplacian -/

/-- Finite-dimensional real Hilbert chain complex of all directed hyperedges on `V`. -/
@[reducible]
def ambientHyperdigraphHilbertComplex (V : Type*) [Fintype V] [LinearOrder V] :
    FiniteHilbertComplex where
  chain n := EuclideanSpace ℝ (DirectedHyperedge V n)
  d n := LinearMap.toContinuousLinearMap
    ((finsuppEquivEuclideanSpace (DirectedHyperedge V n)).toLinearMap.comp
      ((seqBoundary V ℝ n).comp
        (finsuppEquivEuclideanSpace (DirectedHyperedge V (n + 1))).symm.toLinearMap))
  d_comp n := ContinuousLinearMap.ext fun x ↦ by
    let e (k : ℕ) := finsuppEquivEuclideanSpace (DirectedHyperedge V k)
    have h0 := congrArg (· <| (e (n + 2)).symm x) (seqBoundary_comp_seqBoundary V ℝ n)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply] at h0
    change e n (seqBoundary V ℝ n ((e (n + 1)).symm (e (n + 1)
      (seqBoundary V ℝ (n + 1) ((e (n + 2)).symm x))))) = 0
    rw [LinearEquiv.symm_apply_apply, h0, map_zero]

section FiniteHyperdigraph

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Applying `(ambientHyperdigraphHilbertComplex V).d n` in `Finsupp` gives `seqBoundary`. -/
theorem ambientHyperdigraphHilbertComplex_d_symm (n : ℕ)
    (x : (ambientHyperdigraphHilbertComplex V).chain (n + 1)) :
    (finsuppEquivEuclideanSpace (DirectedHyperedge V n)).symm
        ((ambientHyperdigraphHilbertComplex V).d n x) =
      seqBoundary V ℝ n ((finsuppEquivEuclideanSpace (DirectedHyperedge V (n + 1))).symm x) :=
  LinearEquiv.symm_apply_apply (finsuppEquivEuclideanSpace (DirectedHyperedge V n)) _

/-- Action of `(ambientHyperdigraphHilbertComplex V).d n` on embedded `Finsupp` chains. -/
theorem ambientHyperdigraphHilbertComplex_d_finsupp (n : ℕ) (x : SeqChain V ℝ (n + 1)) :
    (ambientHyperdigraphHilbertComplex V).d n
        (finsuppEquivEuclideanSpace (DirectedHyperedge V (n + 1)) x) =
      finsuppEquivEuclideanSpace (DirectedHyperedge V n) (seqBoundary V ℝ n x) :=
  (finsuppEquivEuclideanSpace (DirectedHyperedge V n)).symm.injective <| by
    rw [ambientHyperdigraphHilbertComplex_d_symm, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]

/-- Real infimum submodule `Ω_n(H; ℝ)` in `(ambientHyperdigraphHilbertComplex V).chain n`. -/
def hyperdigraphRealInfSubmodule (H : Hyperdigraph V) (n : ℕ) :
    Submodule ℝ ((ambientHyperdigraphHilbertComplex V).chain n) :=
  (hyperdigraphInfSubmodule H ℝ n).map
    (finsuppEquivEuclideanSpace (DirectedHyperedge V n)).toLinearMap
/-- Definitional unfolding of `hyperdigraphRealInfSubmodule`. -/
theorem hyperdigraphRealInfSubmodule_def (H : Hyperdigraph V) (n : ℕ) :
    hyperdigraphRealInfSubmodule H n = (hyperdigraphInfSubmodule H ℝ n).map
      (finsuppEquivEuclideanSpace (DirectedHyperedge V n)).toLinearMap := rfl
/-- Membership characterization for `hyperdigraphRealInfSubmodule H n`. -/
@[simp]
theorem mem_hyperdigraphRealInfSubmodule_iff (H : Hyperdigraph V) (n : ℕ)
    {x : (ambientHyperdigraphHilbertComplex V).chain n} :
    x ∈ hyperdigraphRealInfSubmodule H n ↔ (finsuppEquivEuclideanSpace
      (DirectedHyperedge V n)).symm x ∈ hyperdigraphInfSubmodule H ℝ n := by
  rw [hyperdigraphRealInfSubmodule_def, Submodule.mem_map]
  exact ⟨fun ⟨_, hy, hx⟩ ↦ hx ▸ (by simpa using hy),
    fun hx ↦ ⟨_, hx, LinearEquiv.apply_symm_apply _ x⟩⟩

/-- `hyperdigraphRealInfSubmodule H` is closed under the ambient differential. -/
theorem hyperdigraphRealInfSubmodule_d_mem (H : Hyperdigraph V) (n : ℕ) :
    ∀ x ∈ hyperdigraphRealInfSubmodule H (n + 1),
      (ambientHyperdigraphHilbertComplex V).d n x ∈ hyperdigraphRealInfSubmodule H n := by
  intro x hx; rw [mem_hyperdigraphRealInfSubmodule_iff, ambientHyperdigraphHilbertComplex_d_symm]
  exact d_mem_infSubmodule (hyperdigraphChainSubmodule H ℝ) (seqBoundary V ℝ)
    (seqBoundary_comp_seqBoundary V ℝ) ((mem_hyperdigraphRealInfSubmodule_iff H (n + 1)).mp hx)

/-- Sub-hyperdigraph inclusion induces inclusion of real infimum submodules. -/
theorem hyperdigraphRealInfSubmodule_mono {H₁ H₂ : Hyperdigraph V} (h : H₁ ≤ H₂) (n : ℕ) :
    hyperdigraphRealInfSubmodule H₁ n ≤ hyperdigraphRealInfSubmodule H₂ n :=
  Submodule.map_mono (hyperdigraphInfSubmodule_mono h ℝ n)

/-- Finite-dimensional real Hilbert chain complex `(Ω_*(H; ℝ), d_*)` of `H`. -/
def hyperdigraphHilbertComplex (H : Hyperdigraph V) : FiniteHilbertComplex :=
  (ambientHyperdigraphHilbertComplex V).ofSubmoduleFamily (hyperdigraphRealInfSubmodule H)
    (hyperdigraphRealInfSubmodule_d_mem H)
/-- Definitional unfolding of `hyperdigraphHilbertComplex`. -/
theorem hyperdigraphHilbertComplex_def (H : Hyperdigraph V) :
    hyperdigraphHilbertComplex H = (ambientHyperdigraphHilbertComplex V).ofSubmoduleFamily
      (hyperdigraphRealInfSubmodule H) (hyperdigraphRealInfSubmodule_d_mem H) := rfl

/-- `ℝ`-linear equivalence from `(hyperdigraphHilbertComplex H).chain n` to `infSubmodule`. -/
def hyperdigraphRealToInfChainEquiv (H : Hyperdigraph V) (n : ℕ) :
    (hyperdigraphHilbertComplex H).chain n ≃ₗ[ℝ]
      infSubmodule (hyperdigraphChainSubmodule H ℝ) (seqBoundary V ℝ) n where
  toFun x := ⟨(finsuppEquivEuclideanSpace (DirectedHyperedge V n)).symm x.1,
    (mem_hyperdigraphRealInfSubmodule_iff H n).mp x.2⟩
  invFun y := ⟨finsuppEquivEuclideanSpace (DirectedHyperedge V n) y.1,
    (mem_hyperdigraphRealInfSubmodule_iff H n).mpr (by simpa only [LinearEquiv.symm_apply_apply]
      using (show y.1 ∈ hyperdigraphInfSubmodule H ℝ n from y.2))⟩
  left_inv x := Subtype.ext (LinearEquiv.apply_symm_apply _ x.1)
  right_inv y := Subtype.ext (LinearEquiv.symm_apply_apply _ y.1)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
/-- Underlying `Finsupp` chain of `hyperdigraphRealToInfChainEquiv H n x`. -/
@[simp] theorem coe_hyperdigraphRealToInfChainEquiv_apply (H : Hyperdigraph V) (n : ℕ)
    (x : (hyperdigraphHilbertComplex H).chain n) : (hyperdigraphRealToInfChainEquiv H n x).1 =
      (finsuppEquivEuclideanSpace (DirectedHyperedge V n)).symm x.1 := rfl
/-- Coordinate evaluation of `(hyperdigraphRealToInfChainEquiv H n).symm y`. -/
@[simp] theorem coe_hyperdigraphRealToInfChainEquiv_symm (H : Hyperdigraph V) (n : ℕ)
    (y : infSubmodule (hyperdigraphChainSubmodule H ℝ) (seqBoundary V ℝ) n) :
    ((hyperdigraphRealToInfChainEquiv H n).symm y).1 =
      finsuppEquivEuclideanSpace (DirectedHyperedge V n) y.1 := rfl

/-- `hyperdigraphRealToInfChainEquiv` intertwines the Hilbert differential with `infBoundary`. -/
theorem hyperdigraphRealToInfChainEquiv_d (H : Hyperdigraph V) (n : ℕ)
    (x : (hyperdigraphHilbertComplex H).chain (n + 1)) :
    hyperdigraphRealToInfChainEquiv H n ((hyperdigraphHilbertComplex H).d n x) =
      infBoundary (hyperdigraphChainSubmodule H ℝ) (seqBoundary V ℝ)
        (seqBoundary_comp_seqBoundary V ℝ) n (hyperdigraphRealToInfChainEquiv H (n + 1) x) := by
  apply Subtype.ext; rw [coe_infBoundary]; exact ambientHyperdigraphHilbertComplex_d_symm n x.1

/-- Canonical `ℝ`-linear isomorphism `(hyperdigraphHilbertComplex H).Homology p ≃ₗ[ℝ]
HyperdigraphEmbeddedHomology H ℝ p`. -/
def hyperdigraphHilbertHomologyEquiv (H : Hyperdigraph V) (p : ℕ) :
    (hyperdigraphHilbertComplex H).Homology p ≃ₗ[ℝ] HyperdigraphEmbeddedHomology H ℝ p := by
  let e := hyperdigraphRealToInfChainEquiv H
  let out₁ (n : ℕ) := ((hyperdigraphHilbertComplex H).outBoundary n).toLinearMap
  let out₂ := infOutBoundary (hyperdigraphChainSubmodule H ℝ) (seqBoundary V ℝ)
    (seqBoundary_comp_seqBoundary V ℝ)
  have hout : ∀ n x, x ∈ LinearMap.ker (out₁ n) ↔ e n x ∈ LinearMap.ker (out₂ n) := by
    intro n x; cases n with
    | zero => simp [out₁, out₂]
    | succ m => rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        FiniteHilbertComplex.outBoundary_succ, mem_ker_infOutBoundary_succ,
        ← hyperdigraphRealToInfChainEquiv_d, LinearEquiv.map_eq_zero_iff]
  let fK : LinearMap.ker (out₁ p) ≃ₗ[ℝ] LinearMap.ker (out₂ p) :=
    { toFun := fun x ↦ ⟨e p x.1, (hout p x.1).mp x.2⟩
      invFun := fun y ↦ ⟨(e p).symm y.1,
        (hout p ((e p).symm y.1)).mpr (by simpa only [LinearEquiv.apply_symm_apply] using y.2)⟩
      left_inv := fun x ↦ Subtype.ext ((e p).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((e p).apply_symm_apply y.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add (e p) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul (e p) _ _) }
  refine Submodule.Quotient.equiv _ _ fK ?_; ext ⟨y, hy⟩
  simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype,
    LinearMap.coe_mk, AddHom.coe_mk, fK]
  refine ⟨fun ⟨⟨_, _⟩, ⟨w, hw⟩, hxy⟩ ↦ ⟨e (p + 1) w,
      (hyperdigraphRealToInfChainEquiv_d H p w).symm.trans
        ((congrArg (e p) hw).trans (congrArg Subtype.val hxy))⟩,
    fun ⟨u, hu⟩ ↦ ⟨⟨(e p).symm y, (hout p _).mpr (by simpa using hy)⟩,
      ⟨(e (p + 1)).symm u, (e p).injective <| (hyperdigraphRealToInfChainEquiv_d H p
        ((e (p + 1)).symm u)).trans (by rw [LinearEquiv.apply_symm_apply, hu,
          LinearEquiv.apply_symm_apply])⟩, Subtype.ext ((e p).apply_symm_apply y)⟩⟩

/-- `(hyperdigraphHilbertComplex H).bettiNumber p` equals `hyperdigraphBetti H ℝ p`. -/
theorem bettiNumber_hyperdigraphHilbertComplex_eq (H : Hyperdigraph V) (p : ℕ) :
    (hyperdigraphHilbertComplex H).bettiNumber p = hyperdigraphBetti H ℝ p := by
  rw [FiniteHilbertComplex.bettiNumber_def, hyperdigraphBetti_def]
  exact (hyperdigraphHilbertHomologyEquiv H p).finrank_eq

/-- Isometric chain inclusion induced by a sub-hyperdigraph relation `H₁ ≤ H₂`. -/
def hyperdigraphInclusionChainHom {H₁ H₂ : Hyperdigraph V} (h : H₁ ≤ H₂) :
    IsometricChainHom (hyperdigraphHilbertComplex H₁) (hyperdigraphHilbertComplex H₂) :=
  IsometricChainHom.ofSubmoduleLE (hyperdigraphRealInfSubmodule_d_mem H₁)
    (hyperdigraphRealInfSubmodule_d_mem H₂) (hyperdigraphRealInfSubmodule_mono h)

/-- The `p`-th topological hyperdigraph Laplacian `Δ_p^H : Ω_p(H; ℝ) →L[ℝ] Ω_p(H; ℝ)`. -/
def hyperdigraphLaplacian (H : Hyperdigraph V) (p : ℕ) :
    (hyperdigraphHilbertComplex H).chain p →L[ℝ] (hyperdigraphHilbertComplex H).chain p :=
  (hyperdigraphHilbertComplex H).hodgeLaplacian p
/-- Definitional unfolding of `hyperdigraphLaplacian`. -/
theorem hyperdigraphLaplacian_def (H : Hyperdigraph V) (p : ℕ) :
    hyperdigraphLaplacian H p = (hyperdigraphHilbertComplex H).hodgeLaplacian p := rfl

/-- `hyperdigraphLaplacian H p` is self-adjoint. -/
theorem isSelfAdjoint_hyperdigraphLaplacian (H : Hyperdigraph V) (p : ℕ) :
    IsSelfAdjoint (hyperdigraphLaplacian H p) :=
  isSelfAdjoint_persistentLaplacian (IsometricChainHom.id (hyperdigraphHilbertComplex H)) p

/-- `hyperdigraphLaplacian H p` is positive (non-negative definite). -/
theorem isPositive_hyperdigraphLaplacian (H : Hyperdigraph V) (p : ℕ) :
    (hyperdigraphLaplacian H p).IsPositive :=
  isPositive_persistentLaplacian (IsometricChainHom.id (hyperdigraphHilbertComplex H)) p

/-- As a linear endomorphism, `hyperdigraphLaplacian H p` is symmetric. -/
theorem isSymmetric_hyperdigraphLaplacian (H : Hyperdigraph V) (p : ℕ) :
    (hyperdigraphLaplacian H p).toLinearMap.IsSymmetric :=
  (isSelfAdjoint_hyperdigraphLaplacian H p).isSymmetric

end FiniteHyperdigraph

/-! ### 2. Hodge decomposition, spectral Betti count, and matrix formulas -/

section HodgeAndSpectral

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Degree-`0` formula `Δ_0^H = d_1 ∘ (d_1)^*`. -/
theorem hyperdigraphLaplacian_zero (H : Hyperdigraph V) : hyperdigraphLaplacian H 0 =
    (hyperdigraphHilbertComplex H).d 0 ∘L
      ContinuousLinearMap.adjoint ((hyperdigraphHilbertComplex H).d 0) :=
  finiteHilbertComplex_hodgeLaplacian_zero (hyperdigraphHilbertComplex H)

/-- Positive-degree formula `Δ_{p+1}^H = d_{p+2} ∘ (d_{p+2})^* + (d_{p+1})^* ∘ d_{p+1}`. -/
theorem hyperdigraphLaplacian_succ (H : Hyperdigraph V) (p : ℕ) :
    hyperdigraphLaplacian H (p + 1) = (hyperdigraphHilbertComplex H).d (p + 1) ∘L
        ContinuousLinearMap.adjoint ((hyperdigraphHilbertComplex H).d (p + 1)) +
      ContinuousLinearMap.adjoint ((hyperdigraphHilbertComplex H).d p) ∘L
        (hyperdigraphHilbertComplex H).d p :=
  finiteHilbertComplex_hodgeLaplacian_succ (hyperdigraphHilbertComplex H) p

/-- Kernel of `hyperdigraphLaplacian H p` equals `ker d_p^out ⊓ ker (d_{p+1})^*`. -/
theorem ker_hyperdigraphLaplacian_eq_inf_ker (H : Hyperdigraph V) (p : ℕ) :
    LinearMap.ker (hyperdigraphLaplacian H p).toLinearMap =
      LinearMap.ker ((hyperdigraphHilbertComplex H).outBoundary p).toLinearMap ⊓
        LinearMap.ker (ContinuousLinearMap.adjoint
          ((hyperdigraphHilbertComplex H).d p)).toLinearMap :=
  ker_finiteHilbertComplex_hodgeLaplacian (hyperdigraphHilbertComplex H) p

/-- `Im d_{p+1}` and `ker Δ_p^H` are orthogonal. -/
theorem isOrtho_range_d_ker_hyperdigraphLaplacian (H : Hyperdigraph V) (p : ℕ) :
    LinearMap.range ((hyperdigraphHilbertComplex H).d p).toLinearMap ⟂
      LinearMap.ker (hyperdigraphLaplacian H p).toLinearMap := by
  rw [← range_persistentBoundary_id (hyperdigraphHilbertComplex H) p, hyperdigraphLaplacian_def,
    FiniteHilbertComplex.hodgeLaplacian_def]
  exact isOrtho_range_persistentBoundary_ker_persistentLaplacian
    (IsometricChainHom.id (hyperdigraphHilbertComplex H)) p

/-- `ker Δ_p^H` and `Im (d_p)^*` are orthogonal. -/
theorem isOrtho_ker_hyperdigraphLaplacian_range_adjoint (H : Hyperdigraph V) (p : ℕ) :
    LinearMap.ker (hyperdigraphLaplacian H p).toLinearMap ⟂
      LinearMap.range (ContinuousLinearMap.adjoint
        ((hyperdigraphHilbertComplex H).outBoundary p)).toLinearMap := by
  rw [hyperdigraphLaplacian_def, FiniteHilbertComplex.hodgeLaplacian_def]
  exact isOrtho_ker_persistentLaplacian_range_adjoint_outBoundary
    (IsometricChainHom.id (hyperdigraphHilbertComplex H)) p

/-- `Im d_{p+1}` and `Im (d_p)^*` are orthogonal. -/
theorem isOrtho_hyperdigraph_range_d_range_adjoint (H : Hyperdigraph V) (p : ℕ) :
    LinearMap.range ((hyperdigraphHilbertComplex H).d p).toLinearMap ⟂
      LinearMap.range (ContinuousLinearMap.adjoint
        ((hyperdigraphHilbertComplex H).outBoundary p)).toLinearMap := by
  rw [← range_persistentBoundary_id (hyperdigraphHilbertComplex H) p]
  exact isOrtho_range_persistentBoundary_range_adjoint_outBoundary
    (IsometricChainHom.id (hyperdigraphHilbertComplex H)) p

/-- Orthogonal Hodge splitting `Im d_{p+1} ⊔ ker Δ_p^H ⊔ Im (d_p)^* = Ω_p(H; ℝ)` (repairing the
swapped differential indices in the source statement). -/
theorem sup_hyperdigraph_hodge_subspaces_eq_top (H : Hyperdigraph V) (p : ℕ) :
    LinearMap.range ((hyperdigraphHilbertComplex H).d p).toLinearMap ⊔
        LinearMap.ker (hyperdigraphLaplacian H p).toLinearMap ⊔
      LinearMap.range (ContinuousLinearMap.adjoint
        ((hyperdigraphHilbertComplex H).outBoundary p)).toLinearMap = ⊤ := by
  rw [← range_persistentBoundary_id (hyperdigraphHilbertComplex H) p, hyperdigraphLaplacian_def,
    FiniteHilbertComplex.hodgeLaplacian_def]
  exact sup_persistentHodge_subspaces_eq_top
    (IsometricChainHom.id (hyperdigraphHilbertComplex H)) p

/-- Unique three-way orthogonal Hodge decomposition of every chain in `Ω_p(H; ℝ)`. -/
theorem existsUnique_hyperdigraph_hodge_decomposition (H : Hyperdigraph V) (p : ℕ)
    (x : (hyperdigraphHilbertComplex H).chain p) :
    ∃! bjc : LinearMap.range ((hyperdigraphHilbertComplex H).d p).toLinearMap ×
        LinearMap.ker (hyperdigraphLaplacian H p).toLinearMap ×
        LinearMap.range (ContinuousLinearMap.adjoint
          ((hyperdigraphHilbertComplex H).outBoundary p)).toLinearMap,
      x = (bjc.1 : (hyperdigraphHilbertComplex H).chain p) +
        (bjc.2.1 : (hyperdigraphHilbertComplex H).chain p) +
        (bjc.2.2 : (hyperdigraphHilbertComplex H).chain p) := by
  let A := hyperdigraphHilbertComplex H
  let eRng := LinearEquiv.ofEq _ _ (range_persistentBoundary_id A p)
  obtain ⟨⟨b0, h0, c0⟩, hsum0, huniq0⟩ :=
    existsUnique_persistentHodge_decomposition (IsometricChainHom.id A) p x
  refine ⟨(eRng b0, h0, c0), hsum0, fun ⟨b, h, c⟩ hsum ↦ ?_⟩
  have heq := huniq0 (eRng.symm b, h, c) hsum; simp only [Prod.ext_iff] at heq ⊢
  exact ⟨by rw [← heq.1, eRng.apply_symm_apply], heq.2.1, heq.2.2⟩

/-- Kernel-homology linear isomorphism `ker Δ_p^H ≃ₗ[ℝ] H_p(H; ℝ)`. -/
def kerHyperdigraphLaplacianHomologyEquiv (H : Hyperdigraph V) (p : ℕ) :
    LinearMap.ker (hyperdigraphLaplacian H p).toLinearMap ≃ₗ[ℝ]
      HyperdigraphEmbeddedHomology H ℝ p :=
  ((hyperdigraphHilbertComplex H).harmonicHomologyEquiv p).trans
    (hyperdigraphHilbertHomologyEquiv H p)

/-- Dimension of `ker Δ_p^H` equals the `p`-th embedded Betti number. -/
theorem finrank_ker_hyperdigraphLaplacian_eq_betti (H : Hyperdigraph V) (p : ℕ) :
    Module.finrank ℝ (LinearMap.ker (hyperdigraphLaplacian H p).toLinearMap) =
      hyperdigraphBetti H ℝ p := by
  rw [hyperdigraphBetti_def]; exact (kerHyperdigraphLaplacianHomologyEquiv H p).finrank_eq

/-- Number of zero eigenvalues of `hyperdigraphLaplacian H p` equals `hyperdigraphBetti H ℝ p`.
-/
theorem zeroEigenvalueCount_hyperdigraphLaplacian_eq_betti (H : Hyperdigraph V) (p : ℕ) :
    zeroEigenvalueCount (hyperdigraphLaplacian H p) (isSymmetric_hyperdigraphLaplacian H p) =
      hyperdigraphBetti H ℝ p := by
  rw [zeroEigenvalueCount_eq_finrank_ker, finrank_ker_hyperdigraphLaplacian_eq_betti]

/-- Orthonormal-basis matrix formula for the `0`-th topological hyperdigraph Laplacian. -/
theorem toMatrix_hyperdigraphLaplacian_zero {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    [DecidableEq ι₀] (H : Hyperdigraph V)
    (b₀ : OrthonormalBasis ι₀ ℝ ((hyperdigraphHilbertComplex H).chain 0))
    (b₁ : OrthonormalBasis ι₁ ℝ ((hyperdigraphHilbertComplex H).chain 1)) :
    (hyperdigraphLaplacian H 0).toLinearMap.toMatrix b₀.toBasis b₀.toBasis =
      (leftBoundaryMatrix ((hyperdigraphHilbertComplex H).d 0) b₁ b₀)ᵀ *
        leftBoundaryMatrix ((hyperdigraphHilbertComplex H).d 0) b₁ b₀ :=
  finiteHilbertComplex_toMatrix_hodgeLaplacian_zero (hyperdigraphHilbertComplex H) b₀ b₁

/-- Orthonormal-basis matrix formula for the `(p + 1)`-th topological hyperdigraph Laplacian. -/
theorem toMatrix_hyperdigraphLaplacian_succ {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀] [Fintype ι₁]
    [Fintype ι₂] [DecidableEq ι₁] (H : Hyperdigraph V) (p : ℕ)
    (b₀ : OrthonormalBasis ι₀ ℝ ((hyperdigraphHilbertComplex H).chain p))
    (b₁ : OrthonormalBasis ι₁ ℝ ((hyperdigraphHilbertComplex H).chain (p + 1)))
    (b₂ : OrthonormalBasis ι₂ ℝ ((hyperdigraphHilbertComplex H).chain (p + 2))) :
    (hyperdigraphLaplacian H (p + 1)).toLinearMap.toMatrix b₁.toBasis b₁.toBasis =
      (leftBoundaryMatrix ((hyperdigraphHilbertComplex H).d (p + 1)) b₂ b₁)ᵀ *
          leftBoundaryMatrix ((hyperdigraphHilbertComplex H).d (p + 1)) b₂ b₁ +
        leftBoundaryMatrix ((hyperdigraphHilbertComplex H).d p) b₁ b₀ *
          (leftBoundaryMatrix ((hyperdigraphHilbertComplex H).d p) b₁ b₀)ᵀ :=
  finiteHilbertComplex_toMatrix_hodgeLaplacian_succ (hyperdigraphHilbertComplex H) p b₀ b₁ b₂

end HodgeAndSpectral

/-! ### 3. Smallest eigenvalues and algebraic connectivity -/

private theorem single_mem_hyperdigraphChainSubmodule {V : Type*} (H : Hyperdigraph V) (n : ℕ)
    {e : DirectedHyperedge V n} (he : e ∈ H.edgesInDegree n) :
    Finsupp.single e (1 : ℝ) ∈ hyperdigraphChainSubmodule H ℝ n := by
  rw [mem_hyperdigraphChainSubmodule_iff]
  exact fun _ hd ↦ (Finset.mem_singleton.mp (Finsupp.support_single_subset hd)).symm ▸ he

/-- Canonical directed `0`-hyperedge `(1, {v})` associated to a vertex `v : V`. -/
def vertexCell {V : Type*} (v : V) : DirectedHyperedge V 0 :=
  (1, RealizationCell.vertex (⊤ : AbstractSimplicialComplex V) v)
/-- Definitional unfolding of `vertexCell`. -/
theorem vertexCell_def {V : Type*} (v : V) :
    vertexCell v = (1, RealizationCell.vertex (⊤ : AbstractSimplicialComplex V) v) := rfl
/-- First component of `vertexCell v` is the identity permutation. -/
@[simp] theorem vertexCell_fst {V : Type*} (v : V) : (vertexCell v).1 = 1 := rfl
/-- Second component of `vertexCell v` is the vertex `0`-cell of `⊤`. -/
@[simp] theorem vertexCell_snd {V : Type*} (v : V) :
    (vertexCell v).2 = RealizationCell.vertex (⊤ : AbstractSimplicialComplex V) v := rfl

/-- `vertexCell` is injective on vertices. -/
theorem vertexCell_injective {V : Type*} : Function.Injective (vertexCell (V := V)) := by
  intro u v huv
  have hs := congrArg (fun d : DirectedHyperedge V 0 ↦ d.2.1.1) huv
  rw [vertexCell_snd, vertexCell_snd, RealizationCell.vertex_val,
    RealizationCell.vertex_val] at hs
  exact Finset.singleton_injective hs

/-- Under `permCellEquivEmbedding`, `vertexCell v` evaluates to `v`. -/
theorem permCellEquivEmbedding_vertexCell {V : Type*} [LinearOrder V] (v : V) (i : Fin 1) :
    permCellEquivEmbedding V 0 (vertexCell v) i = v := by simp [vertexCell]

/-- Every directed `0`-hyperedge equals `vertexCell` of its sole vertex. -/
theorem eq_vertexCell {V : Type*} [LinearOrder V] (d : DirectedHyperedge V 0) :
    d = vertexCell (permCellEquivEmbedding V 0 d 0) :=
  directedHyperedge_zero_ext (by rw [permCellEquivEmbedding_vertexCell])

/-- Explicit formula for `seqBoundary V R 0` on a single directed `1`-hyperedge. -/
theorem seqBoundary_zero_single {V : Type*} [LinearOrder V] (R : Type*) [Ring R]
    (e : DirectedHyperedge V 1) (a : R) :
    seqBoundary V R 0 (Finsupp.single e a) =
      Finsupp.single (vertexCell (permCellEquivEmbedding V 1 e 1)) a -
        Finsupp.single (vertexCell (permCellEquivEmbedding V 1 e 0)) a := by
  rw [seqBoundary_single, Fin.sum_univ_two,
    (directedHyperedge_zero_ext (by
      rw [permCellEquivEmbedding_seqFace, permCellEquivEmbedding_vertexCell]; rfl) :
      seqFace 0 0 e = vertexCell (permCellEquivEmbedding V 1 e 1)),
    (directedHyperedge_zero_ext (by
      rw [permCellEquivEmbedding_seqFace, permCellEquivEmbedding_vertexCell]; rfl) :
      seqFace 0 1 e = vertexCell (permCellEquivEmbedding V 1 e 0))]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, sub_eq_add_neg]

/-- Undirected `1`-hyperedge graph on `V`: `u ≠ v` are adjacent iff `{u, v}` is the vertex
support of some `e ∈ H.edgesInDegree 1`. -/
def hyperdigraphOneEdgeGraph {V : Type*} (H : Hyperdigraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ H.edgesInDegree 1, ({u, v} : Set V) = (e.2.1.1 : Set V)
  symm := ⟨fun _ _ ⟨hne, e, he, hset⟩ ↦ ⟨hne.symm, e, he, by rwa [Set.pair_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
/-- Definitional unfolding of `hyperdigraphOneEdgeGraph`. -/
theorem hyperdigraphOneEdgeGraph_def {V : Type*} (H : Hyperdigraph V) :
    hyperdigraphOneEdgeGraph H =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ e ∈ H.edgesInDegree 1, ({u, v} : Set V) = (e.2.1.1 : Set V)
        symm := ⟨fun _ _ ⟨hne, e, he, hset⟩ ↦ ⟨hne.symm, e, he, by rwa [Set.pair_comm]⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl
/-- Adjacency characterization for `hyperdigraphOneEdgeGraph H`. -/
@[simp] theorem hyperdigraphOneEdgeGraph_adj {V : Type*} (H : Hyperdigraph V) (u v : V) :
    (hyperdigraphOneEdgeGraph H).Adj u v ↔
      u ≠ v ∧ ∃ e ∈ H.edgesInDegree 1, ({u, v} : Set V) = (e.2.1.1 : Set V) := Iff.rfl

section OrderedConnectivity

variable {V : Type*} [LinearOrder V]

private theorem augSeq_seqBoundary_eq_zero (y : SeqChain V ℝ 1) :
    (Finsupp.linearCombination ℝ (fun _ : DirectedHyperedge V 0 ↦ (1 : ℝ)))
      (seqBoundary V ℝ 0 y) = 0 := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
  | single e a =>
    rw [seqBoundary_zero_single, map_sub]
    simp only [Finsupp.linearCombination_single, smul_eq_mul, mul_one, sub_self]

/-- When `V` is finite and `H.edgesInDegree 0` is nonempty, `0 < hyperdigraphBetti H ℝ 0`. -/
theorem hyperdigraphBetti_zero_pos_of_edgesInDegree_zero_nonempty [Finite V] (H : Hyperdigraph V)
    (hne : (H.edgesInDegree 0).Nonempty) : 0 < hyperdigraphBetti H ℝ 0 := by
  obtain ⟨e, he⟩ := hne
  let c : LinearMap.ker (infOutBoundary (hyperdigraphChainSubmodule H ℝ)
      (seqBoundary V ℝ) (seqBoundary_comp_seqBoundary V ℝ) 0) :=
    ⟨⟨Finsupp.single e (1 : ℝ), single_mem_hyperdigraphChainSubmodule H 0 he⟩,
      LinearMap.mem_ker.mpr rfl⟩
  have hcls : (Submodule.Quotient.mk c : HyperdigraphEmbeddedHomology H ℝ 0) ≠ 0 := by
    intro h0; rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.mem_range] at h0
    obtain ⟨w, hw⟩ := h0
    have hbd : seqBoundary V ℝ 0 w.1 = Finsupp.single e (1 : ℝ) := by
      simpa [coe_infBoundary, c] using congrArg Subtype.val hw
    have happ := congrArg
      (Finsupp.linearCombination ℝ (fun _ : DirectedHyperedge V 0 ↦ (1 : ℝ))) hbd
    rw [augSeq_seqBoundary_eq_zero, Finsupp.linearCombination_single, smul_eq_mul,
      mul_one] at happ
    exact zero_ne_one happ
  have : Nontrivial (HyperdigraphEmbeddedHomology H ℝ 0) := ⟨⟨_, 0, hcls⟩⟩
  have : Fintype V := Fintype.ofFinite V
  have : Module.Finite ℝ (HyperdigraphEmbeddedHomology H ℝ 0) :=
    Module.Finite.equiv (hyperdigraphHilbertHomologyEquiv H 0)
  rw [hyperdigraphBetti_def]; exact Module.finrank_pos

private theorem one_edge_endpoints (e : DirectedHyperedge V 1) :
    permCellEquivEmbedding V 1 e 0 ≠ permCellEquivEmbedding V 1 e 1 ∧
      ({permCellEquivEmbedding V 1 e 0, permCellEquivEmbedding V 1 e 1} : Set V) =
        (e.2.1.1 : Set V) := by
  refine ⟨fun h ↦ absurd ((permCellEquivEmbedding V 1 e).injective h) (by decide), ?_⟩
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
    permCellEquivEmbedding_apply]
  rw [← RealizationCell.image_vertexEmbedding e.2, Finset.mem_image]; constructor
  · rintro (rfl | rfl) <;> [exact ⟨e.1 0, Finset.mem_univ _, rfl⟩;
      exact ⟨e.1 1, Finset.mem_univ _, rfl⟩]
  · rintro ⟨j, _, rfl⟩
    have hfin : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
    rcases hfin (e.1.symm j) with h0 | h1
    · left; rw [(Equiv.symm_apply_eq e.1).mp h0]
    · right; rw [(Equiv.symm_apply_eq e.1).mp h1]

private theorem exists_seqChain_seqBoundary_eq_sub_of_walk (H : Hyperdigraph V) :
    ∀ {u v : V}, (hyperdigraphOneEdgeGraph H).Walk u v →
      ∃ w ∈ hyperdigraphChainSubmodule H ℝ 1, seqBoundary V ℝ 0 w =
        Finsupp.single (vertexCell v) (1 : ℝ) - Finsupp.single (vertexCell u) 1
  | _, _, .nil => ⟨0, Submodule.zero_mem _, by simp⟩
  | u, v, .cons hadj p => by
    rename_i x'
    obtain ⟨w_tail, hw_tail, hbd_tail⟩ := exists_seqChain_seqBoundary_eq_sub_of_walk H p
    rcases (hyperdigraphOneEdgeGraph_adj H u x').mp hadj with ⟨_, e, he, hset⟩
    obtain ⟨hne_ab, hset_e⟩ := one_edge_endpoints e
    have ha_mem : permCellEquivEmbedding V 1 e 0 ∈ ({u, x'} : Set V) :=
      hset ▸ hset_e ▸ Set.mem_insert _ _
    have hb_mem : permCellEquivEmbedding V 1 e 1 ∈ ({u, x'} : Set V) :=
      hset ▸ hset_e ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have he_mem := single_mem_hyperdigraphChainSubmodule H 1 he
    rcases ha_mem with ha | ha <;> rcases hb_mem with hb | hb
    · exact absurd (ha.trans hb.symm) hne_ab
    · exact ⟨Finsupp.single e 1 + w_tail, Submodule.add_mem _ he_mem hw_tail, by
        rw [map_add, seqBoundary_zero_single, ha, hb, hbd_tail]; abel⟩
    · exact ⟨-Finsupp.single e 1 + w_tail, Submodule.add_mem _ (Submodule.neg_mem _ he_mem)
        hw_tail, by rw [map_add, map_neg, seqBoundary_zero_single, ha, hb, hbd_tail]; abel⟩
    · exact absurd (ha.trans hb.symm) hne_ab

end OrderedConnectivity

section SpectralConnectivity

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Augmentation linear functional `ε : Ω_0(H; ℝ) →ₗ[ℝ] ℝ` summing `0`-hyperedge
coefficients. -/
def hyperdigraphAugmentation (H : Hyperdigraph V) :
    (hyperdigraphHilbertComplex H).chain 0 →ₗ[ℝ] ℝ where
  toFun x := ∑ e : DirectedHyperedge V 0, x.1 e
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := (Finset.mul_sum _ _ _).symm
/-- Definitional unfolding of `hyperdigraphAugmentation`. -/
theorem hyperdigraphAugmentation_def (H : Hyperdigraph V) : hyperdigraphAugmentation H =
    { toFun := fun x ↦ ∑ e : DirectedHyperedge V 0, x.1 e
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ (Finset.mul_sum _ _ _).symm } := rfl
/-- Coordinate-sum evaluation of `hyperdigraphAugmentation`. -/
@[simp] theorem hyperdigraphAugmentation_apply (H : Hyperdigraph V)
    (x : (hyperdigraphHilbertComplex H).chain 0) :
    hyperdigraphAugmentation H x = ∑ e : DirectedHyperedge V 0, x.1 e := rfl

private theorem sum_seqBoundary_zero (z : SeqChain V ℝ 1) :
    ∑ d : DirectedHyperedge V 0, seqBoundary V ℝ 0 z d = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ =>
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, h₁, h₂, add_zero]
  | single e a => rw [seqBoundary_zero_single]; simp [Finsupp.single_apply, Finset.sum_ite_eq]

/-- Every boundary in degree `0` lies in the kernel of `hyperdigraphAugmentation H`. -/
theorem range_d_zero_le_ker_hyperdigraphAugmentation (H : Hyperdigraph V) :
    LinearMap.range ((hyperdigraphHilbertComplex H).d 0).toLinearMap ≤
      LinearMap.ker (hyperdigraphAugmentation H) := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hyperdigraphAugmentation_apply]
  have hd : ∀ d : DirectedHyperedge V 0,
      (((hyperdigraphHilbertComplex H).d 0 x).1 : EuclideanSpace ℝ (DirectedHyperedge V 0)) d =
        seqBoundary V ℝ 0
          ((finsuppEquivEuclideanSpace (DirectedHyperedge V 1)).symm x.1) d := fun d ↦ by
    change (((ambientHyperdigraphHilbertComplex V).d 0 x.1) d) = _
    rw [← finsuppEquivEuclideanSpace_symm_apply (DirectedHyperedge V 0),
      ambientHyperdigraphHilbertComplex_d_symm]
  simp_rw [hd]; exact sum_seqBoundary_zero _

/-- Dimension of `Ω_0(H; ℝ)` equals the number of directed `0`-hyperedges of `H`. -/
theorem finrank_hyperdigraphHilbertComplex_chain_zero (H : Hyperdigraph V) :
    Module.finrank ℝ ((hyperdigraphHilbertComplex H).chain 0) = (H.edgesInDegree 0).ncard := by
  classical
  have heq : hyperdigraphInfSubmodule H ℝ 0 = Finsupp.supported ℝ ℝ (H.edgesInDegree 0) := by
    change hyperdigraphChainSubmodule H ℝ 0 = _
    rw [hyperdigraphChainSubmodule_def, subsetSpan_def, Finsupp.supported_eq_span_single]
  let e := (hyperdigraphRealToInfChainEquiv H 0).trans <| (LinearEquiv.ofEq _ _ heq).trans <|
    (Finsupp.supportedEquivFinsupp (M := ℝ) (R := ℝ) (H.edgesInDegree 0)).trans
      (Finsupp.linearEquivFunOnFinite ℝ ℝ (H.edgesInDegree 0))
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Set.ncard_eq_toFinset_card',
    Set.toFinset_card]

/-- When `H.edgesInDegree 0` is nonempty, `Ω_0(H; ℝ)` has positive dimension. -/
theorem finrank_hyperdigraphHilbertComplex_chain_zero_pos (H : Hyperdigraph V)
    (hne : (H.edgesInDegree 0).Nonempty) :
    0 < Module.finrank ℝ ((hyperdigraphHilbertComplex H).chain 0) := by
  rw [finrank_hyperdigraphHilbertComplex_chain_zero]
  exact (Set.ncard_pos (Set.toFinite _)).mpr hne

/-- When `2 ≤ (H.edgesInDegree 0).ncard`, `Ω_0(H; ℝ)` has dimension greater than `1`. -/
theorem one_lt_finrank_hyperdigraphHilbertComplex_chain_zero (H : Hyperdigraph V)
    (hcard : 2 ≤ (H.edgesInDegree 0).ncard) :
    1 < Module.finrank ℝ ((hyperdigraphHilbertComplex H).chain 0) := by
  rw [finrank_hyperdigraphHilbertComplex_chain_zero]; omega

/-- Smallest eigenvalue of `hyperdigraphLaplacian H 0`: when `H.edgesInDegree 0` is nonempty,
`λ_0(1) = 0`. -/
theorem ascEigenvalue_hyperdigraphLaplacian_zero_eq_zero (H : Hyperdigraph V)
    (hne : (H.edgesInDegree 0).Nonempty)
    (hdim : 0 < Module.finrank ℝ ((hyperdigraphHilbertComplex H).chain 0) :=
      finrank_hyperdigraphHilbertComplex_chain_zero_pos H hne) :
    ascEigenvalue (hyperdigraphLaplacian H 0) (isSymmetric_hyperdigraphLaplacian H 0) ⟨0, hdim⟩ =
      0 := by
  have hbetti : 0 < (IsometricChainHom.id (hyperdigraphHilbertComplex H)).persistentBetti 0 := by
    rw [IsometricChainHom.persistentBetti_id, bettiNumber_hyperdigraphHilbertComplex_eq]
    exact hyperdigraphBetti_zero_pos_of_edgesInDegree_zero_nonempty H hne
  exact ascEigenvalue_persistentLaplacian_zero_eq_zero
    (IsometricChainHom.id (hyperdigraphHilbertComplex H)) 0 hbetti hdim

private theorem hyperdigraphBetti_zero_eq_one_iff_ker_le_range (H : Hyperdigraph V)
    (hne : (H.edgesInDegree 0).Nonempty) :
    hyperdigraphBetti H ℝ 0 = 1 ↔ LinearMap.ker (hyperdigraphAugmentation H) ≤
      LinearMap.range ((hyperdigraphHilbertComplex H).d 0).toLinearMap := by
  let R0 := LinearMap.range ((hyperdigraphHilbertComplex H).d 0).toLinearMap
  let K0 := LinearMap.ker (hyperdigraphAugmentation H)
  have hRK : R0 ≤ K0 := range_d_zero_le_ker_hyperdigraphAugmentation H
  have hker0 : LinearMap.ker ((hyperdigraphHilbertComplex H).outBoundary 0).toLinearMap = ⊤ := by
    simp
  let eTop := (LinearEquiv.ofEq _ _ hker0).trans Submodule.topEquiv
  have hbetti : hyperdigraphBetti H ℝ 0 =
      Module.finrank ℝ ((hyperdigraphHilbertComplex H).chain 0 ⧸ R0) := by
    rw [← bettiNumber_hyperdigraphHilbertComplex_eq, FiniteHilbertComplex.bettiNumber_def]
    refine (Submodule.Quotient.equiv _ _ eTop ?_).finrank_eq
    ext y; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      LinearEquiv.coe_coe]
    exact ⟨fun ⟨⟨_, _⟩, hx, h⟩ ↦ h ▸ hx, fun hy ↦ ⟨⟨y, hker0 ▸ trivial⟩, hy, rfl⟩⟩
  obtain ⟨e₀, he₀⟩ := hne
  let c₀ : (hyperdigraphHilbertComplex H).chain 0 := (hyperdigraphRealToInfChainEquiv H 0).symm
    ⟨Finsupp.single e₀ (1 : ℝ), single_mem_hyperdigraphChainSubmodule H 0 he₀⟩
  have hsurj : Function.Surjective (hyperdigraphAugmentation H) := fun r ↦ ⟨r • c₀, by
    have haug : hyperdigraphAugmentation H c₀ = 1 := by
      rw [hyperdigraphAugmentation_apply]; change ∑ d : DirectedHyperedge V 0,
        (finsuppEquivEuclideanSpace (DirectedHyperedge V 0) (Finsupp.single e₀ (1 : ℝ))) d = 1
      simp [finsuppEquivEuclideanSpace_apply, Finsupp.single_apply]
    rw [map_smul, haug, smul_eq_mul, mul_one]⟩
  have hfinK : Module.finrank ℝ ((hyperdigraphHilbertComplex H).chain 0 ⧸ K0) = 1 := by
    rw [(LinearMap.quotKerEquivOfSurjective _ hsurj).finrank_eq, Module.finrank_self]
  have hdimK := Submodule.finrank_quotient_add_finrank K0
  have hdimR := Submodule.finrank_quotient_add_finrank R0; rw [hbetti]
  refine ⟨fun h1 ↦ ?_, fun hKR ↦ by rw [le_antisymm hRK hKR, hfinK]⟩
  change Module.finrank ℝ ((hyperdigraphHilbertComplex H).chain 0 ⧸ R0) = 1 at h1
  rw [h1] at hdimR; rw [hfinK] at hdimK
  exact (Submodule.eq_of_le_of_finrank_eq hRK (by omega)).ge

private theorem reach_of_ker_aug_le_range (H : Hyperdigraph V)
    (hKR : LinearMap.ker (hyperdigraphAugmentation H) ≤
      LinearMap.range ((hyperdigraphHilbertComplex H).d 0).toLinearMap)
    {v w : V} (hv : vertexCell v ∈ H.edgesInDegree 0)
    (hw : vertexCell w ∈ H.edgesInDegree 0) : (hyperdigraphOneEdgeGraph H).Reachable v w := by
  classical
  by_contra hnreach
  let z : SeqChain V ℝ 0 :=
    Finsupp.single (vertexCell v) (1 : ℝ) - Finsupp.single (vertexCell w) 1
  let x : (hyperdigraphHilbertComplex H).chain 0 :=
    (hyperdigraphRealToInfChainEquiv H 0).symm ⟨z, Submodule.sub_mem _
      (single_mem_hyperdigraphChainSubmodule H 0 hv)
      (single_mem_hyperdigraphChainSubmodule H 0 hw)⟩
  have hx_ker : x ∈ LinearMap.ker (hyperdigraphAugmentation H) := by
    rw [LinearMap.mem_ker, hyperdigraphAugmentation_apply]
    simp_rw [show ∀ d : DirectedHyperedge V 0, x.1 d = z d from fun _ ↦ rfl, z,
      Finsupp.coe_sub, Pi.sub_apply, Finset.sum_sub_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ]; simp
  obtain ⟨y, hy⟩ := hKR hx_ker
  let y' : SeqChain V ℝ 1 := (finsuppEquivEuclideanSpace (DirectedHyperedge V 1)).symm y.1
  have hy'_mem :=
    hyperdigraphInfSubmodule_le H ℝ 1 ((mem_hyperdigraphRealInfSubmodule_iff H 1).mp y.2)
  have hbd_eq : seqBoundary V ℝ 0 y' = z := by
    have hs : (finsuppEquivEuclideanSpace (DirectedHyperedge V 0)).symm
        ((ambientHyperdigraphHilbertComplex V).d 0 y.1) =
        (finsuppEquivEuclideanSpace (DirectedHyperedge V 0)).symm
          (finsuppEquivEuclideanSpace (DirectedHyperedge V 0) z) :=
      congrArg _ (congrArg Subtype.val hy)
    rwa [ambientHyperdigraphHilbertComplex_d_symm, LinearEquiv.symm_apply_apply] at hs
  let f : V → ℝ := fun u ↦ if (hyperdigraphOneEdgeGraph H).Reachable v u then 0 else 1
  let φ : SeqChain V ℝ 0 →ₗ[ℝ] ℝ :=
    Finsupp.linearCombination ℝ fun d : DirectedHyperedge V 0 ↦ f (permCellEquivEmbedding V 0 d 0)
  have hfv : f v = 0 := ite_eq_left_iff.mpr fun h ↦ absurd (SimpleGraph.Reachable.refl v) h
  have hfw : f w = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hnreach
  have hφ_lhs : φ z = -1 := by
    simp only [φ, z, map_sub, Finsupp.linearCombination_single, smul_eq_mul, one_mul,
      permCellEquivEmbedding_vertexCell, hfv, hfw]; norm_num
  have hφ_rhs : φ (seqBoundary V ℝ 0 y') = 0 := by
    have hy'_sum : y' = ∑ e ∈ y'.support, Finsupp.single e (y' e) := (Finsupp.sum_single y').symm
    rw [hy'_sum, map_sum, map_sum]; refine Finset.sum_eq_zero fun e he ↦ ?_
    obtain ⟨hne_ab, hset_e⟩ := one_edge_endpoints e
    have hadj : (hyperdigraphOneEdgeGraph H).Adj
        (permCellEquivEmbedding V 1 e 0) (permCellEquivEmbedding V 1 e 1) :=
      ⟨hne_ab, e, (mem_hyperdigraphChainSubmodule_iff H ℝ 1).mp hy'_mem e he, hset_e⟩
    have hf_eq : f (permCellEquivEmbedding V 1 e 1) = f (permCellEquivEmbedding V 1 e 0) := by
      dsimp only [f]
      simp only [show (hyperdigraphOneEdgeGraph H).Reachable v (permCellEquivEmbedding V 1 e 1) ↔
        (hyperdigraphOneEdgeGraph H).Reachable v (permCellEquivEmbedding V 1 e 0) from
        ⟨fun h ↦ h.trans hadj.symm.reachable, fun h ↦ h.trans hadj.reachable⟩]
    rw [seqBoundary_zero_single, map_sub, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, smul_eq_mul, smul_eq_mul,
      permCellEquivEmbedding_vertexCell, permCellEquivEmbedding_vertexCell, hf_eq, sub_self]
  exact absurd (hφ_lhs.symm.trans ((congrArg φ hbd_eq).symm.trans hφ_rhs)) (by norm_num)

private theorem ker_aug_le_range_of_reach (H : Hyperdigraph V)
    (hne : (H.edgesInDegree 0).Nonempty)
    (hreach : ∀ v w : V, vertexCell v ∈ H.edgesInDegree 0 → vertexCell w ∈ H.edgesInDegree 0 →
      (hyperdigraphOneEdgeGraph H).Reachable v w) : LinearMap.ker (hyperdigraphAugmentation H) ≤
      LinearMap.range ((hyperdigraphHilbertComplex H).d 0).toLinearMap := by
  classical
  intro x hx_ker; obtain ⟨e₀, he₀⟩ := hne
  let z : SeqChain V ℝ 0 := (finsuppEquivEuclideanSpace (DirectedHyperedge V 0)).symm x.1
  have hz_mem : z ∈ hyperdigraphChainSubmodule H ℝ 0 :=
    (mem_hyperdigraphRealInfSubmodule_iff H 0).mp x.2
  have hz_sum : ∑ d : DirectedHyperedge V 0, z d = 0 := by
    rw [LinearMap.mem_ker, hyperdigraphAugmentation_apply] at hx_ker; simpa [z] using hx_ker
  have hw_each : ∀ d ∈ z.support, ∃ w ∈ hyperdigraphChainSubmodule H ℝ 1,
      seqBoundary V ℝ 0 w = Finsupp.single d (1 : ℝ) - Finsupp.single e₀ 1 := fun d hd ↦ by
    obtain ⟨p⟩ := hreach _ (permCellEquivEmbedding V 0 d 0) (eq_vertexCell e₀ ▸ he₀)
      (eq_vertexCell d ▸ (mem_hyperdigraphChainSubmodule_iff H ℝ 0).mp hz_mem d hd)
    obtain ⟨w, hw, hbd⟩ := exists_seqChain_seqBoundary_eq_sub_of_walk H p
    exact ⟨w, hw, by rwa [← eq_vertexCell d, ← eq_vertexCell e₀] at hbd⟩
  let W : SeqChain V ℝ 1 := ∑ d ∈ z.support.attach, z d.1 • (hw_each d.1 d.2).choose
  have hW_mem : W ∈ hyperdigraphChainSubmodule H ℝ 1 :=
    Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ (hw_each d.1 d.2).choose_spec.1
  have hW_bd : seqBoundary V ℝ 0 W = z := by
    simp only [W, map_sum, map_smul]
    rw [Finset.sum_congr rfl fun d _ ↦ congrArg (z d.1 • ·) (hw_each d.1 d.2).choose_spec.2,
      Finset.sum_attach z.support (fun d ↦ z d • (Finsupp.single d 1 - Finsupp.single e₀ 1))]
    have hsub : ∑ d ∈ z.support, z d • (Finsupp.single d (1 : ℝ) - Finsupp.single e₀ 1) =
        (∑ d ∈ z.support, Finsupp.single d (z d)) -
          (∑ d ∈ z.support, z d) • Finsupp.single e₀ 1 := by
      simp only [smul_sub, Finset.sum_sub_distrib, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finset.sum_smul]
    have hsum_supp : ∑ d ∈ z.support, z d = 0 := hz_sum ▸
      Finset.sum_subset (Finset.subset_univ _) fun _ _ hd ↦ Finsupp.notMem_support_iff.mp hd
    have hz_sum_single : ∑ d ∈ z.support, Finsupp.single d (z d) = z := Finsupp.sum_single z
    rw [hsub, hz_sum_single, hsum_supp, zero_smul, sub_zero]
  refine ⟨(hyperdigraphRealToInfChainEquiv H 1).symm
    ⟨W, (mem_hyperdigraphInfSubmodule_succ H ℝ).mpr ⟨hW_mem, by rwa [hW_bd]⟩⟩, Subtype.ext ?_⟩
  change (ambientHyperdigraphHilbertComplex V).d 0
    (finsuppEquivEuclideanSpace (DirectedHyperedge V 1) W) = x.1
  rw [ambientHyperdigraphHilbertComplex_d_finsupp, hW_bd]
  exact LinearEquiv.apply_symm_apply _ x.1

/-- Algebraic connectivity `0 < λ_0(2)` of `hyperdigraphLaplacian H 0`: when `2 ≤ |E⃗_0|`,
`λ_0(2) > 0` iff every two directed `0`-hyperedges of `H` are connected in
`hyperdigraphOneEdgeGraph H` (even through vertices outside `E⃗_0`). -/
theorem zero_lt_ascEigenvalue_hyperdigraphLaplacian_one_iff (H : Hyperdigraph V)
    (hcard : 2 ≤ (H.edgesInDegree 0).ncard)
    (hdim : 1 < Module.finrank ℝ ((hyperdigraphHilbertComplex H).chain 0) :=
      one_lt_finrank_hyperdigraphHilbertComplex_chain_zero H hcard) :
    0 < ascEigenvalue (hyperdigraphLaplacian H 0) (isSymmetric_hyperdigraphLaplacian H 0)
        ⟨1, hdim⟩ ↔
      ∀ v w : V, vertexCell v ∈ H.edgesInDegree 0 → vertexCell w ∈ H.edgesInDegree 0 →
        (hyperdigraphOneEdgeGraph H).Reachable v w := by
  let j := IsometricChainHom.id (hyperdigraphHilbertComplex H)
  have hne : (H.edgesInDegree 0).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hbetti_pos : 0 < j.persistentBetti 0 := by
    rw [IsometricChainHom.persistentBetti_id, bettiNumber_hyperdigraphHilbertComplex_eq]
    exact hyperdigraphBetti_zero_pos_of_edgesInDegree_zero_nonempty H hne
  have heig : 0 < ascEigenvalue (hyperdigraphLaplacian H 0)
      (isSymmetric_hyperdigraphLaplacian H 0) ⟨1, hdim⟩ ↔ j.persistentBetti 0 = 1 :=
    zero_lt_ascEigenvalue_persistentLaplacian_one_iff_persistentBetti_eq_one j 0 hbetti_pos hdim
  rw [heig, IsometricChainHom.persistentBetti_id, bettiNumber_hyperdigraphHilbertComplex_eq,
    hyperdigraphBetti_zero_eq_one_iff_ker_le_range H hne]
  exact ⟨fun hKR _ _ hv hw ↦ reach_of_ker_aug_le_range H hKR hv hw,
    fun hreach ↦ ker_aug_le_range_of_reach H hne hreach⟩

end SpectralConnectivity
end Papers.arxiv_2304_00345
