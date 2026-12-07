module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gallup, "The Grothendieck Ring of
   Certain Non-Noetherian Group-Graded Algebras via $K$-Series", arXiv:2304.06932 (v2),
   https://arxiv.org/abs/2304.06932. Original paper copyright (c) 2023 Nathaniel Gallup, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.Basic
public import Papers.arxiv_2304_06932.GammaFiniteSeq
public import Papers.arxiv_2304_06932.HilbertTensor
public import Papers.arxiv_2304_06932.ProjectiveFree
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.Homology.Bifunctor.Support
import TauCeti.Algebra.Homology.Monoidal.KoszulBraiding
import TauCeti.Algebra.Homology.TotalComplex.Basic
import TauCeti.CategoryTheory.Abelian.LeftDerived
import TauCeti.CategoryTheory.Monoidal.Tor

/-!
# The $\Gamma$-Graded $\mathrm{Tor}$ Functor and Graded Symmetry

This file formalizes Section 8.1 of Nathaniel Gallup, *The Grothendieck Ring of Certain
Non-Noetherian Group-Graded Algebras via $K$-Series* (`arXiv:2304.06932v2`), proved under standard
Lean axioms.

## Main declarations

* `BDFFreeResolution.toProjectiveResolution` and
  `instHasProjectiveResolutionsCanonicalBDFModuleCat`: conversion of any BDF free resolution into a
  categorical `CategoryTheory.ProjectiveResolution`, together with existence of projective
  resolutions in `CanonicalBDFModuleCat 𝒜` over a PDCF `Γ`-graded `k`-algebra.
* `IsFreeBDF.moduleFlat`, `moduleFlat_of_projective`,
  `instPreservesHomologyTensoringLeftOfFlat`, and `instPreservesHomologyTensoringRightOfFlat`:
  flatness of BDF-free and projective BDF modules over `R`, right exactness of left and right
  tensoring on `CanonicalBDFModuleCat 𝒜`, and exactness (homology, finite-limit, and
  finite-colimit preservation) when tensoring with a flat or projective BDF module.
* `bdfTor`, `bdfTorObj`, `bdfTorObjIsoHomology`, `bdfTorObjZeroIso`,
  `isZero_bdfTorObj_succ_left_of_isFreeBDF`, `bdfTorObjResidueIsoOfMinimal`, and
  `BDFModuleCat.tensorResidueObjIsoULift`: the `Γ`-graded functor `Tor_i^R(M, N)` in
  `CanonicalBDFModuleCat 𝒜`, resolution-independent homology computation via `H_i(F_• ⊗_R N)`,
  degree-`0` tensor identification, higher vanishing on BDF-free modules, and evaluation against
  `BDFModuleCat.residueObj 𝒜` on minimal BDF free resolutions.
* `instHasTensorChainComplexCanonicalBDFModuleCat`, `bdfTorIsoCategoryTor`, `bdfTorSymmIso`,
  `bdfTorPieceEquiv`, `bdfTorObj_piece_eq_bot_iff_comm`,
  `isZero_bdfTorObj_succ_right_of_isFreeBDF`, and `exists_homogeneous_doubleComplex_zigzag`:
  existence of tensor total complexes in `ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ`, natural
  equivalence between left-deriving in the first and second variables, graded symmetry
  `Tor_i^R(M, N) ≅ Tor_i^R(N, M)`, degreewise `k`-linear piece equivalences, right-free higher
  vanishing, and the homogeneous double-complex zigzag existence lemma.

## Source correspondence

* Section 8.1 (source L1096–1099): `BDFFreeResolution.toProjectiveResolution`,
    `instHasProjectiveResolutionsCanonicalBDFModuleCat`, `bdfTor`, `bdfTorObj`,
    `bdfTorObjIsoHomology`, `bdfTorObjZeroIso`, `bdfTorObjResidueIsoOfMinimal`.
  - Proposition 21 (`\label{prop: symmetry of graded tor}`, L1100–1128) and Figure 1
    (`\label{fig: tenor product of complexes}`, L1107–1123):
    `bdfTorIsoCategoryTor`, `bdfTorSymmIso`, `bdfTorPieceEquiv`,
    `bdfTorObj_piece_eq_bot_iff_comm`, `exists_homogeneous_doubleComplex_zigzag`.
-/

public section

namespace Papers.arxiv_2304_06932

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex
open scoped DirectSum Pointwise TensorProduct

/-! ### Homogeneous Piece Equivalences and Categorical Projective Resolutions -/

section ProjectiveResolutionsAndFlatness
universe v v' uk uΓ uR

section PieceEquiv
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]

/-- Underlying `R`-linear equivalence of an isomorphism in `BDFModuleCat 𝒜`. -/
noncomputable def BDFModuleCat.isoLinearEquiv {M N : BDFModuleCat.{v} 𝒜} (e : M ≅ N) :
    M ≃ₗ[R] N :=
  LinearEquiv.ofLinearMap e.hom.hom e.inv.hom
    (by rw [← BDFModuleCat.hom_comp, e.inv_hom_id, BDFModuleCat.hom_id])
    (by rw [← BDFModuleCat.hom_comp, e.hom_inv_id, BDFModuleCat.hom_id])

@[simp] theorem BDFModuleCat.isoLinearEquiv_apply {M N : BDFModuleCat.{v} 𝒜} (e : M ≅ N)
    (x : M) : BDFModuleCat.isoLinearEquiv e x = e.hom.hom x := by rfl

@[simp] theorem BDFModuleCat.isoLinearEquiv_symm_apply {M N : BDFModuleCat.{v} 𝒜} (e : M ≅ N)
    (y : N) : (BDFModuleCat.isoLinearEquiv e).symm y = e.inv.hom y := by rfl

/-- Degreewise `k`-linear equivalence `M.piece u ≃ₗ[k] N.piece u` induced by an isomorphism
`M ≅ N` in `BDFModuleCat 𝒜`. -/
noncomputable def BDFModuleCat.pieceLinearEquiv {M N : BDFModuleCat.{v} 𝒜} (e : M ≅ N)
    (u : Γ) : M.piece u ≃ₗ[k] N.piece u :=
  homogeneousPieceLinearEquiv (BDFModuleCat.isoLinearEquiv e)
    e.hom.isHomogeneous e.inv.isHomogeneous u

@[simp] theorem BDFModuleCat.coe_pieceLinearEquiv_apply {M N : BDFModuleCat.{v} 𝒜} (e : M ≅ N)
    (u : Γ) (x : M.piece u) : (BDFModuleCat.pieceLinearEquiv e u x : N) = e.hom.hom (x : M) := by
  exact coe_homogeneousPieceLinearEquiv_apply (BDFModuleCat.isoLinearEquiv e)
    e.hom.isHomogeneous e.inv.isHomogeneous u x

/-- Isomorphic objects in `BDFModuleCat 𝒜` have simultaneously vanishing `u`-pieces. -/
theorem BDFModuleCat.piece_eq_bot_iff_of_iso {M N : BDFModuleCat.{v} 𝒜} (e : M ≅ N) (u : Γ) :
    M.piece u = ⊥ ↔ N.piece u = ⊥ := by
  let ep := BDFModuleCat.pieceLinearEquiv e u
  simp only [Submodule.eq_bot_iff]
  refine ⟨fun hM y hy ↦ ?_, fun hN x hx ↦ ?_⟩
  · have h0 : ep.symm ⟨y, hy⟩ = 0 := Subtype.ext (hM _ (ep.symm ⟨y, hy⟩).2)
    simpa using congrArg Subtype.val (congrArg ep h0)
  · have h0 : ep ⟨x, hx⟩ = 0 := Subtype.ext (hN _ (ep ⟨x, hx⟩).2)
    simpa using congrArg Subtype.val (congrArg ep.symm h0)

/-- If `(C.X i).piece u = ⊥` for a chain complex `C` in `BDFModuleCat 𝒜`, then its `i`-th homology
also satisfies `(C.homology i).piece u = ⊥`. -/
theorem BDFModuleCat.homology_piece_eq_bot_of_X_piece_eq_bot
    (C : ChainComplex (BDFModuleCat.{v} 𝒜) ℕ) (i : ℕ) (u : Γ) (hX : (C.X i).piece u = ⊥) :
    (C.homology i).piece u = ⊥ := by
  have hinj : Function.Injective (C.iCycles i).hom :=
    (BDFModuleCat.mono_iff_injective (C.iCycles i)).mp inferInstance
  have hsurj : Function.Surjective (C.homologyπ i).hom :=
    (BDFModuleCat.epi_iff_surjective (C.homologyπ i)).mp inferInstance
  have hsurj_u : Function.Surjective
      (homogeneousPieceMap (C.homologyπ i).hom (C.homologyπ i).isHomogeneous u) :=
    (surjective_iff_surjective_homogeneousPieceMap (C.homologyπ i).isHomogeneous).mp hsurj u
  rw [Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨⟨z, hz⟩, hzy⟩ := hsurj_u ⟨y, hy⟩
  have hiz : (C.iCycles i).hom z ∈ (C.X i).piece u := BDFModuleCat.map_mem (C.iCycles i) hz
  rw [hX, Submodule.mem_bot] at hiz
  have hz0 : z = 0 := hinj (by simpa using hiz)
  have hy0 := congrArg Subtype.val hzy
  simpa [hz0] using hy0.symm

end PieceEquiv

section CategoricalProjectiveResolutions
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]

/-- Every BDF-free module in `BDFModuleCat 𝒜` is flat over `R`. -/
theorem IsFreeBDF.moduleFlat {P : BDFModuleCat.{v} 𝒜} (hP : IsFreeBDF P) : Module.Flat R P := by
  rcases isFreeBDF_iff.mp hP with ⟨_, b, _, _, _⟩
  have : Module.Projective R P := Module.Projective.of_basis b
  exact Module.Flat.of_projective

variable [IsPDCFAlgebra 𝒜]

/-- Chain-map augmentation `res.complex ⟶ (ChainComplex.single₀ _).obj M` of a BDF free
resolution. -/
noncomputable def BDFFreeResolution.augmentationChainMap {M : BDFModuleCat.{v} 𝒜}
    (res : BDFFreeResolution M) :
    res.complex ⟶ (ChainComplex.single₀ (BDFModuleCat.{v} 𝒜)).obj M :=
  (ChainComplex.toSingle₀Equiv res.complex M).symm ⟨res.aug, res.d_one_zero_comp_aug⟩

omit [IsPDCFAlgebra 𝒜] in
@[simp] theorem BDFFreeResolution.augmentationChainMap_f_zero {M : BDFModuleCat.{v} 𝒜}
    (res : BDFFreeResolution M) :
    res.augmentationChainMap.f 0 =
      res.aug ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 M).inv := by
  simp [BDFFreeResolution.augmentationChainMap]

omit [IsPDCFAlgebra 𝒜] in
/-- The augmentation chain map of any BDF free resolution is a quasi-isomorphism. -/
theorem BDFFreeResolution.quasiIso_augmentationChainMap {M : BDFModuleCat.{v} 𝒜}
    (res : BDFFreeResolution M) : QuasiIso res.augmentationChainMap := by
  refine ⟨fun n ↦ ?_⟩
  obtain _ | n := n
  · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _
      (res.complex.shape 0 0 (by simp))
      ((HomologicalComplex.isZero_single_obj_X (.down ℕ) 0 M 1 (by simp)).eq_of_src _ _)
      (((ChainComplex.single₀ (BDFModuleCat.{v} 𝒜)).obj M).shape 0 0 (by simp))]
    refine ⟨(ShortComplex.exact_iff_of_iso ?_).mpr
      ((BDFModuleCat.exact_iff (ShortComplex.mk (res.complex.d 1 0) res.aug
        res.d_one_zero_comp_aug)).mpr res.exact_zero), ?_⟩
    · refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 M).symm ?_ ?_
      · exact (Category.id_comp _).trans (Category.comp_id _).symm
      · simp
    · simp only [HomologicalComplex.shortComplexFunctor'_map_τ₂,
        BDFFreeResolution.augmentationChainMap_f_zero]
      have : Epi res.aug := res.epi_aug
      infer_instance
  · rw [quasiIsoAt_iff_exactAt' _ (n + 1) (ChainComplex.exactAt_succ_single_obj _ n)]
    exact res.exactAt_succ n

/-- Convert any `res : BDFFreeResolution M` over a PDCF `Γ`-graded `k`-algebra into a categorical
`CategoryTheory.ProjectiveResolution M`. -/
@[expose] noncomputable def BDFFreeResolution.toProjectiveResolution {M : BDFModuleCat.{v} 𝒜}
    (res : BDFFreeResolution M) : CategoryTheory.ProjectiveResolution M where
  complex := res.complex
  projective n := by
    have : Module.Projective R (res.complex.X n) :=
      (isFreeBDF_iff_moduleProjective (res.complex.X n)).mp (res.isFree n)
    exact BDFModuleCat.projective_of_moduleProjective (res.complex.X n)
  π := res.augmentationChainMap
  quasiIso := res.quasiIso_augmentationChainMap

@[simp] theorem BDFFreeResolution.toProjectiveResolution_complex {M : BDFModuleCat.{v} 𝒜}
    (res : BDFFreeResolution M) : res.toProjectiveResolution.complex = res.complex := rfl

@[simp] theorem BDFFreeResolution.toProjectiveResolution_π {M : BDFModuleCat.{v} 𝒜}
    (res : BDFFreeResolution M) : res.toProjectiveResolution.π = res.augmentationChainMap := rfl

/-- Over a PDCF `Γ`-graded `k`-algebra, `CanonicalBDFModuleCat 𝒜` has projective resolutions. -/
noncomputable instance instHasProjectiveResolutionsCanonicalBDFModuleCat :
    HasProjectiveResolutions (CanonicalBDFModuleCat 𝒜) where
  out M :=
    let ⟨res, _⟩ := exists_isMinimal_bdfFreeResolution_canonical (𝒜 := 𝒜) M
    ⟨⟨res.toProjectiveResolution⟩⟩

/-- Every categorically projective object in `CanonicalBDFModuleCat 𝒜` is flat over `R`. -/
theorem moduleFlat_of_projective (P : CanonicalBDFModuleCat 𝒜) [CategoryTheory.Projective P] :
    Module.Flat R P := by
  have : Module.Projective R P :=
    (BDFModuleCat.projective_iff_moduleProjective P).mp inferInstance
  exact Module.Flat.of_projective

instance instModuleFlatOfProjectiveCanonicalBDFModuleCat (P : CanonicalBDFModuleCat 𝒜)
    [CategoryTheory.Projective P] : Module.Flat R P :=
  moduleFlat_of_projective P

/-- Left tensoring `M ⊗ -` in `CanonicalBDFModuleCat 𝒜` is right exact (preserves finite
colimits). -/
noncomputable instance instPreservesFiniteColimitsTensoringLeftObj
    (M : CanonicalBDFModuleCat 𝒜) :
    PreservesFiniteColimits ((tensoringLeft (CanonicalBDFModuleCat 𝒜)).obj M) := by
  rw [Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi]
  intro S hS
  obtain ⟨_, hsurj, hexact⟩ := (BDFModuleCat.shortExact_iff S).mp hS
  refine ⟨(BDFModuleCat.exact_iff _).mpr ?_, (BDFModuleCat.epi_iff_surjective _).mpr ?_⟩
  · dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃,
      ShortComplex.map_f, ShortComplex.map_g, tensoringLeft, curriedTensor_obj_obj,
      curriedTensor_obj_map]
    rw [CanonicalBDFModuleCat.hom_whiskerLeft, CanonicalBDFModuleCat.hom_whiskerLeft]
    exact lTensor_exact M hexact hsurj
  · dsimp only [tensoringLeft, curriedTensor_obj_obj, curriedTensor_obj_map]
    rw [CanonicalBDFModuleCat.hom_whiskerLeft]
    exact LinearMap.lTensor_surjective M hsurj

/-- Right tensoring `- ⊗ N` in `CanonicalBDFModuleCat 𝒜` is right exact (preserves finite
colimits). -/
noncomputable instance instPreservesFiniteColimitsTensoringRightObj
    (N : CanonicalBDFModuleCat 𝒜) :
    PreservesFiniteColimits ((tensoringRight (CanonicalBDFModuleCat 𝒜)).obj N) := by
  rw [Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi]
  intro S hS
  obtain ⟨_, hsurj, hexact⟩ := (BDFModuleCat.shortExact_iff S).mp hS
  refine ⟨(BDFModuleCat.exact_iff _).mpr ?_, (BDFModuleCat.epi_iff_surjective _).mpr ?_⟩
  · dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃,
      ShortComplex.map_f, ShortComplex.map_g, tensoringRight, Functor.flip_obj_obj,
      Functor.flip_obj_map, curriedTensor_obj_obj, curriedTensor_map_app]
    rw [CanonicalBDFModuleCat.hom_whiskerRight, CanonicalBDFModuleCat.hom_whiskerRight]
    exact rTensor_exact N hexact hsurj
  · dsimp only [tensoringRight, Functor.flip_obj_obj, Functor.flip_obj_map,
      curriedTensor_obj_obj, curriedTensor_map_app]
    rw [CanonicalBDFModuleCat.hom_whiskerRight]
    exact LinearMap.rTensor_surjective N hsurj

/-- Left tensoring `P ⊗ -` by an `R`-flat object `P : CanonicalBDFModuleCat 𝒜` preserves
homology. -/
instance instPreservesHomologyTensoringLeftOfFlat (P : CanonicalBDFModuleCat 𝒜)
    [Module.Flat R P] :
    ((tensoringLeft (CanonicalBDFModuleCat 𝒜)).obj P).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun S hS ↦ by
    rw [BDFModuleCat.exact_iff]
    dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃,
      ShortComplex.map_f, ShortComplex.map_g, tensoringLeft, curriedTensor_obj_obj,
      curriedTensor_obj_map]
    rw [CanonicalBDFModuleCat.hom_whiskerLeft, CanonicalBDFModuleCat.hom_whiskerLeft]
    exact Module.Flat.lTensor_exact P ((BDFModuleCat.exact_iff S).mp hS)

/-- Right tensoring `- ⊗ P` by an `R`-flat object `P : CanonicalBDFModuleCat 𝒜` preserves
homology. -/
instance instPreservesHomologyTensoringRightOfFlat (P : CanonicalBDFModuleCat 𝒜)
    [Module.Flat R P] :
    ((tensoringRight (CanonicalBDFModuleCat 𝒜)).obj P).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun S hS ↦ by
    rw [BDFModuleCat.exact_iff]
    dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃,
      ShortComplex.map_f, ShortComplex.map_g, tensoringRight, Functor.flip_obj_obj,
      Functor.flip_obj_map, curriedTensor_obj_obj, curriedTensor_map_app]
    rw [CanonicalBDFModuleCat.hom_whiskerRight, CanonicalBDFModuleCat.hom_whiskerRight]
    exact Module.Flat.rTensor_exact P ((BDFModuleCat.exact_iff S).mp hS)

/-- Left tensoring `P ⊗ -` by an `R`-flat object `P : CanonicalBDFModuleCat 𝒜` preserves finite
limits. -/
noncomputable instance instPreservesFiniteLimitsTensoringLeftOfFlat
    (P : CanonicalBDFModuleCat 𝒜) [Module.Flat R P] :
    PreservesFiniteLimits ((tensoringLeft (CanonicalBDFModuleCat 𝒜)).obj P) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

/-- Right tensoring `- ⊗ P` by an `R`-flat object `P : CanonicalBDFModuleCat 𝒜` preserves finite
limits. -/
noncomputable instance instPreservesFiniteLimitsTensoringRightOfFlat
    (P : CanonicalBDFModuleCat 𝒜) [Module.Flat R P] :
    PreservesFiniteLimits ((tensoringRight (CanonicalBDFModuleCat 𝒜)).obj P) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

end CategoricalProjectiveResolutions
end ProjectiveResolutionsAndFlatness

/-! ### The $\Gamma$-Graded $\mathrm{Tor}$ Functor and Minimal Resolution Evaluation -/

section GradedTorFunctor
universe uk uΓ uR
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R]

section FunctorAndResolution
variable (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]

/-- The `i`-th `Γ`-graded `Tor` bifunctor on `CanonicalBDFModuleCat 𝒜`, defined by left-deriving
the tensor product in the first variable so `(bdfTor 𝒜 i).obj M` computes `H_i(F_• ⊗_R -)`. -/
noncomputable def bdfTor (i : ℕ) :
    CanonicalBDFModuleCat 𝒜 ⥤ CanonicalBDFModuleCat 𝒜 ⥤ CanonicalBDFModuleCat 𝒜 :=
  CategoryTheory.Tor' (CanonicalBDFModuleCat 𝒜) i

theorem bdfTor_def (i : ℕ) :
    bdfTor 𝒜 i = CategoryTheory.Tor' (CanonicalBDFModuleCat 𝒜) i := by rfl

/-- The `i`-th `Γ`-graded `Tor` object `Tor_i^R(M, N)` in `CanonicalBDFModuleCat 𝒜`. -/
noncomputable def bdfTorObj (i : ℕ) (M N : CanonicalBDFModuleCat 𝒜) : CanonicalBDFModuleCat 𝒜 :=
  ((bdfTor 𝒜 i).obj M).obj N

theorem bdfTorObj_def (i : ℕ) (M N : CanonicalBDFModuleCat 𝒜) :
    bdfTorObj 𝒜 i M N = ((bdfTor 𝒜 i).obj M).obj N := by rfl

theorem bdfTorObj_eq_leftDerived (i : ℕ) (M N : CanonicalBDFModuleCat 𝒜) :
    bdfTorObj 𝒜 i M N =
      (((tensoringRight (CanonicalBDFModuleCat 𝒜)).obj N).leftDerived i).obj M := by rfl

end FunctorAndResolution

section Properties
variable {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]

omit [IsPDCFAlgebra 𝒜] in
private theorem tensorRightChainComplex_d.{v, v'} (C : ChainComplex (BDFModuleCat.{v} 𝒜) ℕ)
    (N : BDFModuleCat.{v'} 𝒜) (n : ℕ) :
    (tensorRightChainComplex C N).d (n + 1) n =
      BDFModuleCat.ofHom (TensorProduct.map (C.d (n + 1) n).hom LinearMap.id)
        (isHomogeneous_tensorProduct_map 𝒜 (C.d (n + 1) n).isHomogeneous
          (TauCeti.LinearMap.isHomogeneous_id N.piece)) :=
  ChainComplex.of_d (fun i ↦ BDFModuleCat.tensorObj (C.X i) N)
    (fun i ↦ BDFModuleCat.ofHom (TensorProduct.map (C.d (i + 1) i).hom LinearMap.id)
      (isHomogeneous_tensorProduct_map 𝒜 (C.d (i + 1) i).isHomogeneous
        (TauCeti.LinearMap.isHomogeneous_id N.piece))) n

private noncomputable def mapTensoringRightIso (C : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ)
    (N : CanonicalBDFModuleCat 𝒜) :
    (((tensoringRight (CanonicalBDFModuleCat 𝒜)).obj N).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj C ≅ tensorRightChainComplex C N :=
  Hom.isoOfComponents
    (fun i ↦ BDFModuleCat.isoMk
      (M := ((((tensoringRight (CanonicalBDFModuleCat 𝒜)).obj N).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj C).X i)
      (N := (tensorRightChainComplex C N).X i)
      (LinearEquiv.refl R ((C.X i) ⊗[R] N)) fun u z hz ↦ by
        rw [tensorRightChainComplex_X_piece]
        exact hz)
    fun i j hij ↦ by
      obtain rfl : j + 1 = i := hij
      apply BDFModuleCat.hom_ext
      rw [BDFModuleCat.hom_comp, BDFModuleCat.hom_comp, BDFModuleCat.isoMk_hom_hom,
        BDFModuleCat.isoMk_hom_hom, tensorRightChainComplex_d, BDFModuleCat.hom_ofHom]
      dsimp only [Functor.mapHomologicalComplex_obj_d, tensoringRight, Functor.flip_obj_obj,
        Functor.flip_obj_map, curriedTensor_obj_obj, curriedTensor_map_app]
      rw [CanonicalBDFModuleCat.hom_whiskerRight]
      simp

/-- Resolution independence of `bdfTorObj`: for any BDF free resolution `res` of `M` and any
`N : CanonicalBDFModuleCat 𝒜`, `bdfTorObj 𝒜 i M N` is canonically isomorphic in
`CanonicalBDFModuleCat 𝒜` to `H_i(res.complex ⊗_R N)`. -/
noncomputable def bdfTorObjIsoHomology {M : CanonicalBDFModuleCat 𝒜} (res : BDFFreeResolution M)
    (N : CanonicalBDFModuleCat 𝒜) (i : ℕ) :
    bdfTorObj 𝒜 i M N ≅ (tensorRightChainComplex res.complex N).homology i :=
  res.toProjectiveResolution.isoLeftDerivedObj
      ((tensoringRight (CanonicalBDFModuleCat 𝒜)).obj N) i ≪≫
    (HomologicalComplex.homologyFunctor (CanonicalBDFModuleCat 𝒜)
      (ComplexShape.down ℕ) i).mapIso (mapTensoringRightIso res.complex N)

/-- Any two BDF free resolutions `res₁` and `res₂` of `M` compute graded-isomorphic homology
objects `H_i(res₁.complex ⊗_R N) ≅ H_i(res₂.complex ⊗_R N)` in `CanonicalBDFModuleCat 𝒜`. -/
noncomputable def homologyTensorRightIsoOfResolutions {M : CanonicalBDFModuleCat 𝒜}
    (res₁ res₂ : BDFFreeResolution M) (N : CanonicalBDFModuleCat 𝒜) (i : ℕ) :
    (tensorRightChainComplex res₁.complex N).homology i ≅
      (tensorRightChainComplex res₂.complex N).homology i :=
  (bdfTorObjIsoHomology res₁ N i).symm ≪≫ bdfTorObjIsoHomology res₂ N i

/-- Canonical graded isomorphism `Tor_0^R(M, N) ≅ M ⊗_R N` in `CanonicalBDFModuleCat 𝒜`. -/
noncomputable def bdfTorObjZeroIso (M N : CanonicalBDFModuleCat 𝒜) :
    bdfTorObj 𝒜 0 M N ≅ BDFModuleCat.tensorObj M N :=
  (((tensoringRight (CanonicalBDFModuleCat 𝒜)).obj N).leftDerivedZeroIsoSelf).app M

/-- Higher `bdfTorObj` vanishes in degrees `i + 1` whenever the left argument is projective in
`CanonicalBDFModuleCat 𝒜`. -/
theorem isZero_bdfTorObj_succ_left_of_projective (M N : CanonicalBDFModuleCat 𝒜)
    [CategoryTheory.Projective M] (i : ℕ) : Limits.IsZero (bdfTorObj 𝒜 (i + 1) M N) :=
  CategoryTheory.isZero_Tor'_succ_of_projective (CanonicalBDFModuleCat 𝒜) M N i

/-- Higher `bdfTorObj` vanishes in degrees `i + 1` whenever the left argument is BDF-free. -/
theorem isZero_bdfTorObj_succ_left_of_isFreeBDF {M : CanonicalBDFModuleCat 𝒜} (hM : IsFreeBDF M)
    (N : CanonicalBDFModuleCat 𝒜) (i : ℕ) : Limits.IsZero (bdfTorObj 𝒜 (i + 1) M N) := by
  have : Module.Projective R M := (isFreeBDF_iff_moduleProjective M).mp hM
  have : CategoryTheory.Projective M := BDFModuleCat.projective_of_moduleProjective M
  exact isZero_bdfTorObj_succ_left_of_projective M N i

private noncomputable def chainHomologyIsoXOfZero (C : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ)
    (hd : ∀ n : ℕ, C.d (n + 1) n = 0) (i : ℕ) : C.homology i ≅ C.X i :=
  (C.isoHomologyπ (i + 1) i (by simp) (hd i)).symm ≪≫
    match i with
    | 0 => C.iCyclesIso 0 0 (by simp) (C.shape 0 0 (by simp))
    | j + 1 => C.iCyclesIso (j + 1) j (by simp) (hd j)

private theorem tensorRightChainComplex_residueObj_d_eq_zero {M : CanonicalBDFModuleCat 𝒜}
    {res : BDFFreeResolution M} (hmin : res.IsMinimal) (n : ℕ) :
    (tensorRightChainComplex res.complex (BDFModuleCat.residueObj 𝒜)).d (n + 1) n = 0 := by
  have hzero := (res.isMinimal_tfae_equiv).1.mp hmin n
  rw [tensorRightChainComplex_d]
  apply BDFModuleCat.hom_ext
  refine TensorProduct.ext' fun x y ↦ ?_
  rw [BDFModuleCat.hom_ofHom, BDFModuleCat.hom_zero, LinearMap.zero_apply, TensorProduct.map_tmul,
    LinearMap.id_apply]
  let e : ResidueField 𝒜 ≃ₗ[R] ULift.{max uΓ uR} (ResidueField 𝒜) :=
    (ULift.moduleEquiv (R := R)).symm
  have hmap0 : TensorProduct.map (res.complex.d (n + 1) n).hom
      (LinearMap.id : ResidueField 𝒜 →ₗ[R] ResidueField 𝒜) (x ⊗ₜ[R] y.down) = 0 := by
    rw [hzero, LinearMap.zero_apply]
  have hlift := congrArg (TensorProduct.map LinearMap.id e.toLinearMap) hmap0
  simpa [e, TensorProduct.map_tmul, ULift.up_down] using hlift

/-- Minimal resolution evaluation against `BDFModuleCat.residueObj 𝒜`: if `res` is a minimal BDF
free resolution of `M`, then every differential of `res.complex ⊗_R k` vanishes and
`bdfTorObj 𝒜 i M (BDFModuleCat.residueObj 𝒜) ≅`
`(res.complex.X i) ⊗_R (BDFModuleCat.residueObj 𝒜)`. -/
noncomputable def bdfTorObjResidueIsoOfMinimal {M : CanonicalBDFModuleCat 𝒜}
    {res : BDFFreeResolution M} (hmin : res.IsMinimal) (i : ℕ) :
    bdfTorObj 𝒜 i M (BDFModuleCat.residueObj 𝒜) ≅
      BDFModuleCat.tensorObj (res.complex.X i) (BDFModuleCat.residueObj 𝒜) :=
  bdfTorObjIsoHomology res (BDFModuleCat.residueObj 𝒜) i ≪≫
    chainHomologyIsoXOfZero
      (tensorRightChainComplex res.complex (BDFModuleCat.residueObj 𝒜))
      (tensorRightChainComplex_residueObj_d_eq_zero hmin) i ≪≫
    BDFModuleCat.isoMk
      (M := (tensorRightChainComplex res.complex (BDFModuleCat.residueObj 𝒜)).X i)
      (N := BDFModuleCat.tensorObj (res.complex.X i) (BDFModuleCat.residueObj 𝒜))
      (LinearEquiv.refl R ((res.complex.X i) ⊗[R] BDFModuleCat.residueObj 𝒜))
      fun _ _ hx ↦ hx

/-- Homogeneous isomorphism in `CanonicalBDFModuleCat 𝒜` between
`BDFModuleCat.tensorObj M (BDFModuleCat.residueObj 𝒜)` and the universe-lifted tensor product
`ULift (M ⊗[R] ResidueField 𝒜)`. -/
noncomputable def BDFModuleCat.tensorResidueObjIsoULift (M : CanonicalBDFModuleCat 𝒜) :
    BDFModuleCat.tensorObj M (BDFModuleCat.residueObj 𝒜) ≅
      BDFModuleCat.uliftObj.{0} (BDFModuleCat.tensorObj M (BDFModuleCat.residue 𝒜)) :=
  let eRes : ULift.{max uΓ uR} (ResidueField 𝒜) ≃ₗ[R] ResidueField 𝒜 :=
    ULift.moduleEquiv (R := R) (M := ResidueField 𝒜)
  let eLift : (M ⊗[R] ResidueField 𝒜) ≃ₗ[R] ULift.{0} (M ⊗[R] ResidueField 𝒜) :=
    (ULift.moduleEquiv (R := R) (M := M ⊗[R] ResidueField 𝒜)).symm
  BDFModuleCat.isoMk ((TensorProduct.congr (LinearEquiv.refl R M) eRes).trans eLift)
    fun u z hz ↦ by
      have hid : TauCeti.LinearMap.IsHomogeneous (LinearEquiv.refl R M).toLinearMap
          M.piece M.piece 0 := isHomogeneous_zero_iff.mpr fun _ _ hx ↦ hx
      have hulift : TauCeti.LinearMap.IsHomogeneous eRes.toLinearMap
          (BDFModuleCat.residueObj 𝒜).piece (residuePieces 𝒜) 0 :=
        isHomogeneous_zero_iff.mpr fun _ _ hx ↦ (mem_uliftPieces_iff (residuePieces 𝒜)).mp hx
      have h1 := (isHomogeneous_zero_iff.mp
        (isHomogeneous_tensorProduct_map 𝒜 hid hulift)) u z hz
      exact (mem_uliftPieces_iff (tensorPieces 𝒜 M.piece (residuePieces 𝒜))).mpr h1

/-- Degreewise `k`-linear equivalence between `(M.tensorObj (BDFModuleCat.residueObj 𝒜)).piece u`
and `tensorPieces 𝒜 M.piece (residuePieces 𝒜) u`. -/
noncomputable def BDFModuleCat.tensorResidueObjPieceEquiv (M : CanonicalBDFModuleCat 𝒜) (u : Γ) :
    (BDFModuleCat.tensorObj M (BDFModuleCat.residueObj 𝒜)).piece u ≃ₗ[k]
      tensorPieces 𝒜 M.piece (residuePieces 𝒜) u :=
  (BDFModuleCat.pieceLinearEquiv (BDFModuleCat.tensorResidueObjIsoULift M) u).trans
    { toFun := fun x ↦ ⟨x.1.down, (mem_uliftPieces_iff _).mp x.2⟩
      invFun := fun y ↦ ⟨ULift.up y.1, (mem_uliftPieces_iff _).mpr y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Vanishing equivalence `(M ⊗_R residueObj 𝒜)_u = ⊥ ↔ (M ⊗_R ResidueField 𝒜)_u = ⊥`. -/
theorem BDFModuleCat.tensorResidueObj_piece_eq_bot_iff (M : CanonicalBDFModuleCat 𝒜) (u : Γ) :
    (BDFModuleCat.tensorObj M (BDFModuleCat.residueObj 𝒜)).piece u = ⊥ ↔
      tensorPieces 𝒜 M.piece (residuePieces 𝒜) u = ⊥ := by
  let ep := BDFModuleCat.tensorResidueObjPieceEquiv M u
  simp only [Submodule.eq_bot_iff]
  refine ⟨fun hA b hb ↦ ?_, fun hB a ha ↦ ?_⟩
  · have h0 : ep.symm ⟨b, hb⟩ = 0 := Subtype.ext (hA _ (ep.symm ⟨b, hb⟩).2)
    simpa using congrArg Subtype.val (congrArg ep h0)
  · have h0 : ep ⟨a, ha⟩ = 0 := Subtype.ext (hB _ (ep ⟨a, ha⟩).2)
    simpa using congrArg Subtype.val (congrArg ep.symm h0)

/-- For a minimal BDF free resolution `res` of `M`, `(Tor_i^R(M, k))_u = ⊥` if and only if
`((res.complex.X i) ⊗_R ResidueField 𝒜)_u = ⊥`. -/
theorem bdfTorObjResidue_piece_eq_bot_iff_of_isMinimal {M : CanonicalBDFModuleCat 𝒜}
    {res : BDFFreeResolution M} (hmin : res.IsMinimal) (i : ℕ) (u : Γ) :
    (bdfTorObj 𝒜 i M (BDFModuleCat.residueObj 𝒜)).piece u = ⊥ ↔
      tensorPieces 𝒜 (res.complex.X i).piece (residuePieces 𝒜) u = ⊥ :=
  (BDFModuleCat.piece_eq_bot_iff_of_iso (bdfTorObjResidueIsoOfMinimal hmin i) u).trans
    (BDFModuleCat.tensorResidueObj_piece_eq_bot_iff (res.complex.X i) u)

end Properties
end GradedTorFunctor

/-! ### Graded Symmetry of $\mathrm{Tor}$ and Homogeneous Double-Complex Zigzag -/

section GradedTorSymmetry
universe v v' uk uΓ uR

section BalancedTorIso
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
  [IsPDCFAlgebra 𝒜]

/-- Every pair of chain complexes in `CanonicalBDFModuleCat 𝒜` admits a tensor total complex
`HomologicalComplex.tensorObj K₁ K₂`. -/
instance instHasTensorChainComplexCanonicalBDFModuleCat
    (K₁ K₂ : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ) :
    HomologicalComplex.HasTensor K₁ K₂ :=
  inferInstance

private noncomputable def singleZeroTensorLeftXIso (M : CanonicalBDFModuleCat 𝒜)
    (K : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ) (j : ℕ) :
    (HomologicalComplex.tensorObj
      ((single (CanonicalBDFModuleCat 𝒜) (.down ℕ) 0).obj M) K).X j ≅
      ((((tensoringLeft (CanonicalBDFModuleCat 𝒜)).obj M).mapHomologicalComplex
        (.down ℕ)).obj K).X j :=
  mapBifunctorSingleSummandIso _ K (curriedTensor (CanonicalBDFModuleCat 𝒜)) (.down ℕ) 0 j j
    (zero_add j) (fun p q hpq hne ↦ by
      have hp : p ≠ 0 := by rintro rfl; exact hne ⟨rfl, by simpa using hpq⟩
      exact (((tensoringRight (CanonicalBDFModuleCat 𝒜)).obj (K.X q)).map_isZero
        (isZero_single_obj_X (.down ℕ) 0 M p hp))) ≪≫
    ((singleObjXSelf (.down ℕ) 0 M) ⊗ᵢ Iso.refl (K.X j))

private noncomputable def singleZeroTensorLeftIso (M : CanonicalBDFModuleCat 𝒜)
    (K : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ) :
    HomologicalComplex.tensorObj
      ((single (CanonicalBDFModuleCat 𝒜) (.down ℕ) 0).obj M) K ≅
      (((tensoringLeft (CanonicalBDFModuleCat 𝒜)).obj M).mapHomologicalComplex
        (.down ℕ)).obj K :=
  (Hom.isoOfComponents (fun j ↦ (singleZeroTensorLeftXIso M K j).symm) fun i j hij ↦ by
    obtain rfl : j + 1 = i := hij
    simp only [singleZeroTensorLeftXIso, Iso.symm_hom, Iso.trans_inv, tensorIso_inv, Iso.refl_inv,
      Functor.mapHomologicalComplex_obj_d, Category.assoc, mapBifunctorSingleSummandIso_inv,
      curriedTensor_obj_map]
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id, whisker_exchange_assoc]
    congr 1
    rw [mapBifunctor.d_eq, Preadditive.comp_add, ChainComplex.ιTensorObj_D₁_zero,
      ChainComplex.ιTensorObj_D₂_succ _ _ 0 j j (zero_add (j + 1)), zero_add, pow_zero,
      one_smul]).symm

private theorem singleZeroTensorLeftIso_inv_naturality_left {M M' : CanonicalBDFModuleCat 𝒜}
    (f : M ⟶ M') (K : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ) :
    (NatTrans.mapHomologicalComplex
      ((tensoringLeft (CanonicalBDFModuleCat 𝒜)).map f) (.down ℕ)).app K ≫
        (singleZeroTensorLeftIso M' K).inv =
      (singleZeroTensorLeftIso M K).inv ≫
        HomologicalComplex.tensorHom ((ChainComplex.single₀ _).map f) (𝟙 K) := by
  refine HomologicalComplex.Hom.ext (funext fun j ↦ ?_)
  simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
    singleZeroTensorLeftIso, Iso.symm_inv, Hom.isoOfComponents_hom_f,
    singleZeroTensorLeftXIso, Iso.symm_hom, Iso.trans_inv, tensorIso_inv, Iso.refl_inv,
    mapBifunctorSingleSummandIso_inv, curriedTensor_map_app, Category.assoc]
  simp only [HomologicalComplex.ι_tensorHom, HomologicalComplex.id_f, ← Category.assoc,
    ← MonoidalCategory.tensorHom_id, single_map_f_self,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  rfl

private theorem singleZeroTensorLeftIso_inv_naturality_right (M : CanonicalBDFModuleCat 𝒜)
    {K K' : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ} (ψ : K ⟶ K') :
    (((tensoringLeft (CanonicalBDFModuleCat 𝒜)).obj M).mapHomologicalComplex
      (.down ℕ)).map ψ ≫ (singleZeroTensorLeftIso M K').inv =
      (singleZeroTensorLeftIso M K).inv ≫
        HomologicalComplex.tensorHom (𝟙 ((ChainComplex.single₀ _).obj M)) ψ := by
  refine HomologicalComplex.Hom.ext (funext fun j ↦ ?_)
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    singleZeroTensorLeftIso, Iso.symm_inv, Hom.isoOfComponents_hom_f,
    singleZeroTensorLeftXIso, Iso.symm_hom, Iso.trans_inv, tensorIso_inv, Iso.refl_inv,
    mapBifunctorSingleSummandIso_inv, curriedTensor_obj_map, Category.assoc]
  simp only [HomologicalComplex.ι_tensorHom, HomologicalComplex.id_f, ← Category.assoc,
    ← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
    Category.comp_id]

private theorem singleZeroTensorLeftIso_hom_naturality_left {M M' : CanonicalBDFModuleCat 𝒜}
    (f : M ⟶ M') (K : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ) :
    HomologicalComplex.tensorHom ((ChainComplex.single₀ _).map f) (𝟙 K) ≫
        (singleZeroTensorLeftIso M' K).hom =
      (singleZeroTensorLeftIso M K).hom ≫
        (NatTrans.mapHomologicalComplex
          ((tensoringLeft (CanonicalBDFModuleCat 𝒜)).map f) (.down ℕ)).app K := by
  rw [← cancel_mono (singleZeroTensorLeftIso M' K).inv, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, singleZeroTensorLeftIso_inv_naturality_left,
    Iso.hom_inv_id_assoc]

private theorem singleZeroTensorLeftIso_hom_naturality_right (M : CanonicalBDFModuleCat 𝒜)
    {K K' : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ} (ψ : K ⟶ K') :
    HomologicalComplex.tensorHom (𝟙 ((ChainComplex.single₀ _).obj M)) ψ ≫
        (singleZeroTensorLeftIso M K').hom =
      (singleZeroTensorLeftIso M K).hom ≫
        (((tensoringLeft (CanonicalBDFModuleCat 𝒜)).obj M).mapHomologicalComplex
          (.down ℕ)).map ψ := by
  rw [← cancel_mono (singleZeroTensorLeftIso M K').inv, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, singleZeroTensorLeftIso_inv_naturality_right,
    Iso.hom_inv_id_assoc]

private noncomputable def leftRightBraidingComplexIso (N : CanonicalBDFModuleCat 𝒜)
    (K : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ) :
    (((tensoringLeft (CanonicalBDFModuleCat 𝒜)).obj N).mapHomologicalComplex (.down ℕ)).obj K ≅
      (((tensoringRight (CanonicalBDFModuleCat 𝒜)).obj N).mapHomologicalComplex (.down ℕ)).obj K :=
  Hom.isoOfComponents (fun n ↦ β_ N (K.X n)) fun i j _ ↦
    (BraidedCategory.braiding_naturality_right N (K.d i j)).symm

private theorem leftRightBraidingComplexIso_hom_naturality_left {N N' : CanonicalBDFModuleCat 𝒜}
    (g : N ⟶ N') (K : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ) :
    (NatTrans.mapHomologicalComplex
      ((tensoringLeft (CanonicalBDFModuleCat 𝒜)).map g) (.down ℕ)).app K ≫
        (leftRightBraidingComplexIso N' K).hom =
      (leftRightBraidingComplexIso N K).hom ≫
        (NatTrans.mapHomologicalComplex
          ((tensoringRight (CanonicalBDFModuleCat 𝒜)).map g) (.down ℕ)).app K := by
  refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
  exact BraidedCategory.braiding_naturality_left g (K.X n)

private theorem leftRightBraidingComplexIso_hom_naturality_right (N : CanonicalBDFModuleCat 𝒜)
    {K K' : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ} (φ : K ⟶ K') :
    (((tensoringLeft (CanonicalBDFModuleCat 𝒜)).obj N).mapHomologicalComplex (.down ℕ)).map φ ≫
        (leftRightBraidingComplexIso N K').hom =
      (leftRightBraidingComplexIso N K).hom ≫
        (((tensoringRight (CanonicalBDFModuleCat 𝒜)).obj N).mapHomologicalComplex
          (.down ℕ)).map φ := by
  refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
  exact BraidedCategory.braiding_naturality_right N (φ.f n)

private theorem quasiIso_tensorHom_π_id (M N : CanonicalBDFModuleCat 𝒜)
    (P : ProjectiveResolution M) (Q : ProjectiveResolution N) :
    QuasiIso (HomologicalComplex.tensorHom P.π (𝟙 Q.complex)) := by
  dsimp only [HomologicalComplex.tensorHom, HomologicalComplex.mapBifunctorMap]
  apply HomologicalComplex₂.quasiIso_total_map_of_rows
  intro q
  have hrow : (((HomologicalComplex.eval (CanonicalBDFModuleCat 𝒜) (.down ℕ)
          q).mapHomologicalComplex (.down ℕ)).map
        ((((curriedTensor (CanonicalBDFModuleCat 𝒜)).mapBifunctorHomologicalComplex
          (.down ℕ) (.down ℕ)).map P.π).app Q.complex ≫
        (((curriedTensor (CanonicalBDFModuleCat 𝒜)).mapBifunctorHomologicalComplex
          (.down ℕ) (.down ℕ)).obj
          ((ChainComplex.single₀ (CanonicalBDFModuleCat 𝒜)).obj M)).map (𝟙 Q.complex))) =
      (((tensoringRight (CanonicalBDFModuleCat 𝒜)).obj (Q.complex.X q)).mapHomologicalComplex
        (.down ℕ)).map P.π := by
    ext p : 1; simp; rfl
  rw [hrow]
  exact HomologicalComplex.quasiIso_map_of_preservesHomology P.π
    ((tensoringRight (CanonicalBDFModuleCat 𝒜)).obj (Q.complex.X q))

private noncomputable def homologyFunctorIsoOfQuasiIso
    {A B : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ}
    (q : A ⟶ B) [QuasiIso q] (i : ℕ) :
    (homologyFunctor (CanonicalBDFModuleCat 𝒜) (.down ℕ) i).obj A ≅
      (homologyFunctor (CanonicalBDFModuleCat 𝒜) (.down ℕ) i).obj B :=
  isoOfQuasiIsoAt q i

omit [IsPDCFAlgebra 𝒜] in
private theorem homologyFunctorIsoOfQuasiIso_hom
    {A B : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ}
    (q : A ⟶ B) [QuasiIso q] (i : ℕ) :
    (homologyFunctorIsoOfQuasiIso q i).hom =
      (homologyFunctor (CanonicalBDFModuleCat 𝒜) (.down ℕ) i).map q := by
  change (isoOfQuasiIsoAt q i).hom = homologyMap q i
  dsimp only [isoOfQuasiIsoAt, asIso_hom]

omit [IsPDCFAlgebra 𝒜] in
private theorem isoOfQuasiIsoAt_hom_naturality
    {A A' B B' : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ}
    (a : A ⟶ A') (b : B ⟶ B') (q : A ⟶ B) (q' : A' ⟶ B') [QuasiIso q] [QuasiIso q']
    (hcomm : a ≫ q' = q ≫ b) (i : ℕ) :
    (homologyFunctor (CanonicalBDFModuleCat 𝒜) (.down ℕ) i).map a ≫
        (isoOfQuasiIsoAt q' i).hom =
      (isoOfQuasiIsoAt q i).hom ≫
        (homologyFunctor (CanonicalBDFModuleCat 𝒜) (.down ℕ) i).map b := by
  change homologyMap a i ≫ (isoOfQuasiIsoAt q' i).hom =
    (isoOfQuasiIsoAt q i).hom ≫ homologyMap b i
  dsimp only [isoOfQuasiIsoAt, asIso_hom]
  rw [← homologyMap_comp, hcomm, homologyMap_comp]

omit [IsPDCFAlgebra 𝒜] in
private theorem isoOfQuasiIsoAt_inv_naturality
    {A A' B B' : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ}
    (a : A ⟶ A') (b : B ⟶ B') (q : A ⟶ B) (q' : A' ⟶ B') [QuasiIso q] [QuasiIso q']
    (hcomm : a ≫ q' = q ≫ b) (i : ℕ) :
    (homologyFunctor (CanonicalBDFModuleCat 𝒜) (.down ℕ) i).map b ≫
        (isoOfQuasiIsoAt q' i).inv =
      (isoOfQuasiIsoAt q i).inv ≫
        (homologyFunctor (CanonicalBDFModuleCat 𝒜) (.down ℕ) i).map a := by
  change homologyMap b i ≫ (isoOfQuasiIsoAt q' i).inv =
    (isoOfQuasiIsoAt q i).inv ≫ homologyMap a i
  have hhom : homologyMap a i ≫ (isoOfQuasiIsoAt q' i).hom =
      (isoOfQuasiIsoAt q i).hom ≫ homologyMap b i := by
    dsimp only [isoOfQuasiIsoAt, asIso_hom]
    rw [← homologyMap_comp, hcomm, homologyMap_comp]
  rw [← cancel_mono (isoOfQuasiIsoAt q' i).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, hhom, Iso.inv_hom_id_assoc]

omit [IsPDCFAlgebra 𝒜] in
private theorem homologyFunctorIsoOfQuasiIso_hom_naturality
    {A A' B B' : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ}
    (a : A ⟶ A') (b : B ⟶ B') (q : A ⟶ B) (q' : A' ⟶ B') [QuasiIso q] [QuasiIso q']
    (hcomm : a ≫ q' = q ≫ b) (i : ℕ) :
    (homologyFunctor (CanonicalBDFModuleCat 𝒜) (.down ℕ) i).map a ≫
        (homologyFunctorIsoOfQuasiIso q' i).hom =
      (homologyFunctorIsoOfQuasiIso q i).hom ≫
        (homologyFunctor (CanonicalBDFModuleCat 𝒜) (.down ℕ) i).map b := by
  rw [homologyFunctorIsoOfQuasiIso_hom, homologyFunctorIsoOfQuasiIso_hom,
    ← Functor.map_comp, hcomm, Functor.map_comp]

omit [IsPDCFAlgebra 𝒜] in
private theorem homologyFunctorIsoOfQuasiIso_inv_naturality
    {A A' B B' : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ}
    (a : A ⟶ A') (b : B ⟶ B') (q : A ⟶ B) (q' : A' ⟶ B') [QuasiIso q] [QuasiIso q']
    (hcomm : a ≫ q' = q ≫ b) (i : ℕ) :
    (homologyFunctor (CanonicalBDFModuleCat 𝒜) (.down ℕ) i).map b ≫
        (homologyFunctorIsoOfQuasiIso q' i).inv =
      (homologyFunctorIsoOfQuasiIso q i).inv ≫
        (homologyFunctor (CanonicalBDFModuleCat 𝒜) (.down ℕ) i).map a := by
  rw [← cancel_mono (homologyFunctorIsoOfQuasiIso q' i).hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id,
    homologyFunctorIsoOfQuasiIso_hom_naturality a b q q' hcomm i, Iso.inv_hom_id_assoc]

private theorem complex_tensorHom_comp_tensorHom
    {K₁ K₂ K₃ L₁ L₂ L₃ : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ}
    (f₁ : K₁ ⟶ K₂) (f₂ : K₂ ⟶ K₃) (g₁ : L₁ ⟶ L₂) (g₂ : L₂ ⟶ L₃) :
    HomologicalComplex.tensorHom f₁ g₁ ≫ HomologicalComplex.tensorHom f₂ g₂ =
      HomologicalComplex.tensorHom (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  refine HomologicalComplex.Hom.ext (funext fun j ↦ ?_)
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i₁ i₂ hij
  rw [HomologicalComplex.comp_f, HomologicalComplex.ι_tensorHom_assoc,
    HomologicalComplex.ι_tensorHom, HomologicalComplex.ι_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f]

private noncomputable def torObjIsoBdfTorObj (i : ℕ) (M N : CanonicalBDFModuleCat 𝒜) :
    ((CategoryTheory.Tor (CanonicalBDFModuleCat 𝒜) i).obj M).obj N ≅ bdfTorObj 𝒜 i M N := by
  let P := projectiveResolution M
  let Q := projectiveResolution N
  have := quasiIso_tensorHom_π_id M N P Q
  have := quasiIso_tensorHom_π_id N M Q P
  exact Q.isoLeftDerivedObj ((tensoringLeft (CanonicalBDFModuleCat 𝒜)).obj M) i ≪≫
    (homologyFunctor (CanonicalBDFModuleCat 𝒜) (.down ℕ) i).mapIso
      (singleZeroTensorLeftIso M Q.complex).symm ≪≫
    (homologyFunctorIsoOfQuasiIso (HomologicalComplex.tensorHom P.π (𝟙 Q.complex)) i).symm ≪≫
    (homologyFunctor (CanonicalBDFModuleCat 𝒜) (.down ℕ) i).mapIso
      (TauCeti.NatChainComplex.koszulBraiding P.complex Q.complex) ≪≫
    homologyFunctorIsoOfQuasiIso (HomologicalComplex.tensorHom Q.π (𝟙 P.complex)) i ≪≫
    (homologyFunctor (CanonicalBDFModuleCat 𝒜) (.down ℕ) i).mapIso
      (singleZeroTensorLeftIso N P.complex) ≪≫
    (homologyFunctor (CanonicalBDFModuleCat 𝒜) (.down ℕ) i).mapIso
      (leftRightBraidingComplexIso N P.complex) ≪≫
    (P.isoLeftDerivedObj ((tensoringRight (CanonicalBDFModuleCat 𝒜)).obj N) i).symm

private theorem torObjIsoBdfTorObj_naturality_right (i : ℕ) (M : CanonicalBDFModuleCat 𝒜)
    {N N' : CanonicalBDFModuleCat 𝒜} (g : N ⟶ N') :
    ((CategoryTheory.Tor (CanonicalBDFModuleCat 𝒜) i).obj M).map g ≫
        (torObjIsoBdfTorObj i M N').hom =
      (torObjIsoBdfTorObj i M N).hom ≫ ((bdfTor 𝒜 i).obj M).map g := by
  let ψ : (projectiveResolution N).complex ⟶ (projectiveResolution N').complex :=
    ProjectiveResolution.lift g (projectiveResolution N) (projectiveResolution N')
  have hψ : ψ ≫ (projectiveResolution N').π =
      (projectiveResolution N).π ≫ (ChainComplex.single₀ _).map g :=
    ProjectiveResolution.lift_commutes g (projectiveResolution N) (projectiveResolution N')
  have hqMN := quasiIso_tensorHom_π_id M N (projectiveResolution M) (projectiveResolution N)
  have hqMN' := quasiIso_tensorHom_π_id M N' (projectiveResolution M) (projectiveResolution N')
  have hqNM := quasiIso_tensorHom_π_id N M (projectiveResolution N) (projectiveResolution M)
  have hqN'M := quasiIso_tensorHom_π_id N' M (projectiveResolution N') (projectiveResolution M)
  have hL : ((CategoryTheory.Tor (CanonicalBDFModuleCat 𝒜) i).obj M).map g =
      ((projectiveResolution N).isoLeftDerivedObj ((tensoringLeft _).obj M) i).hom ≫
        (homologyFunctor _ (.down ℕ) i).map
          ((((tensoringLeft _).obj M).mapHomologicalComplex (.down ℕ)).map ψ) ≫
        ((projectiveResolution N').isoLeftDerivedObj ((tensoringLeft _).obj M) i).inv :=
    Functor.leftDerived_map_eq ((tensoringLeft _).obj M) i g ψ hψ
  have hR : ((bdfTor 𝒜 i).obj M).map g =
      ((projectiveResolution M).isoLeftDerivedObj ((tensoringRight _).obj N) i).hom ≫
        (homologyFunctor _ (.down ℕ) i).map
          ((NatTrans.mapHomologicalComplex ((tensoringRight _).map g) (.down ℕ)).app
            (projectiveResolution M).complex) ≫
        ((projectiveResolution M).isoLeftDerivedObj ((tensoringRight _).obj N') i).inv :=
    (projectiveResolution M).leftDerived_app_eq ((tensoringRight _).map g) i
  have hsq₁ : HomologicalComplex.tensorHom (𝟙 (projectiveResolution M).complex) ψ ≫
        HomologicalComplex.tensorHom (projectiveResolution M).π
          (𝟙 (projectiveResolution N').complex) =
      HomologicalComplex.tensorHom (projectiveResolution M).π
          (𝟙 (projectiveResolution N).complex) ≫
        HomologicalComplex.tensorHom (𝟙 ((ChainComplex.single₀ _).obj M)) ψ := by
    rw [complex_tensorHom_comp_tensorHom, complex_tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp]
  have hsq₂ : HomologicalComplex.tensorHom ψ (𝟙 (projectiveResolution M).complex) ≫
        HomologicalComplex.tensorHom (projectiveResolution N').π
          (𝟙 (projectiveResolution M).complex) =
      HomologicalComplex.tensorHom (projectiveResolution N).π
          (𝟙 (projectiveResolution M).complex) ≫
        HomologicalComplex.tensorHom ((ChainComplex.single₀ _).map g)
          (𝟙 (projectiveResolution M).complex) := by
    rw [complex_tensorHom_comp_tensorHom, complex_tensorHom_comp_tensorHom, hψ,
      Category.comp_id]
  dsimp only [torObjIsoBdfTorObj, Iso.trans, Iso.symm, Functor.mapIso,
    CategoryTheory.Tor, CategoryTheory.Tor', bdfTorObj, bdfTor, Functor.flip_obj_map] at hL hR ⊢
  rw [hL, hR]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  refine congrArg
    (((projectiveResolution N).isoLeftDerivedObj ((tensoringLeft _).obj M) i).hom ≫ ·) ?_
  rw [← Functor.map_comp_assoc, singleZeroTensorLeftIso_inv_naturality_right M ψ,
    Functor.map_comp_assoc,
    reassoc_of% (homologyFunctorIsoOfQuasiIso_inv_naturality _ _ _ _ hsq₁ i),
    ← Functor.map_comp_assoc, TauCeti.NatChainComplex.koszulBraiding_hom,
    TauCeti.NatChainComplex.koszulBraiding_hom,
    TauCeti.NatChainComplex.koszulBraidingHom_naturality _ _
      (𝟙 (projectiveResolution M).complex) ψ,
    Functor.map_comp_assoc,
    reassoc_of% (homologyFunctorIsoOfQuasiIso_hom_naturality _ _ _ _ hsq₂ i),
    ← Functor.map_comp_assoc,
    singleZeroTensorLeftIso_hom_naturality_left g (projectiveResolution M).complex,
    Functor.map_comp_assoc,
    ← Functor.map_comp_assoc _ _
      (leftRightBraidingComplexIso N' (projectiveResolution M).complex).hom,
    leftRightBraidingComplexIso_hom_naturality_left g (projectiveResolution M).complex,
    Functor.map_comp_assoc]

private theorem torObjIsoBdfTorObj_naturality_left (i : ℕ) {M M' : CanonicalBDFModuleCat 𝒜}
    (f : M ⟶ M') (N : CanonicalBDFModuleCat 𝒜) :
    (((CategoryTheory.Tor (CanonicalBDFModuleCat 𝒜) i).map f).app N) ≫
        (torObjIsoBdfTorObj i M' N).hom =
      (torObjIsoBdfTorObj i M N).hom ≫ (((bdfTor 𝒜 i).map f).app N) := by
  let φ : (projectiveResolution M).complex ⟶ (projectiveResolution M').complex :=
    ProjectiveResolution.lift f (projectiveResolution M) (projectiveResolution M')
  have hφ : φ ≫ (projectiveResolution M').π =
      (projectiveResolution M).π ≫ (ChainComplex.single₀ _).map f :=
    ProjectiveResolution.lift_commutes f (projectiveResolution M) (projectiveResolution M')
  have hqMN := quasiIso_tensorHom_π_id M N (projectiveResolution M) (projectiveResolution N)
  have hqM'N := quasiIso_tensorHom_π_id M' N (projectiveResolution M') (projectiveResolution N)
  have hqNM := quasiIso_tensorHom_π_id N M (projectiveResolution N) (projectiveResolution M)
  have hqNM' := quasiIso_tensorHom_π_id N M' (projectiveResolution N) (projectiveResolution M')
  have hL : (((CategoryTheory.Tor (CanonicalBDFModuleCat 𝒜) i).map f).app N) =
      ((projectiveResolution N).isoLeftDerivedObj ((tensoringLeft _).obj M) i).hom ≫
        (homologyFunctor _ (.down ℕ) i).map
          ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map f) (.down ℕ)).app
            (projectiveResolution N).complex) ≫
        ((projectiveResolution N).isoLeftDerivedObj ((tensoringLeft _).obj M') i).inv :=
    (projectiveResolution N).leftDerived_app_eq ((tensoringLeft _).map f) i
  have hR : (((bdfTor 𝒜 i).map f).app N) =
      ((projectiveResolution M).isoLeftDerivedObj ((tensoringRight _).obj N) i).hom ≫
        (homologyFunctor _ (.down ℕ) i).map
          ((((tensoringRight _).obj N).mapHomologicalComplex (.down ℕ)).map φ) ≫
        ((projectiveResolution M').isoLeftDerivedObj ((tensoringRight _).obj N) i).inv :=
    Functor.leftDerived_map_eq ((tensoringRight _).obj N) i f φ hφ
  have hsq₁ : HomologicalComplex.tensorHom φ (𝟙 (projectiveResolution N).complex) ≫
        HomologicalComplex.tensorHom (projectiveResolution M').π
          (𝟙 (projectiveResolution N).complex) =
      HomologicalComplex.tensorHom (projectiveResolution M).π
          (𝟙 (projectiveResolution N).complex) ≫
        HomologicalComplex.tensorHom ((ChainComplex.single₀ _).map f)
          (𝟙 (projectiveResolution N).complex) := by
    rw [complex_tensorHom_comp_tensorHom, complex_tensorHom_comp_tensorHom, hφ,
      Category.comp_id]
  have hsq₂ : HomologicalComplex.tensorHom (𝟙 (projectiveResolution N).complex) φ ≫
        HomologicalComplex.tensorHom (projectiveResolution N).π
          (𝟙 (projectiveResolution M').complex) =
      HomologicalComplex.tensorHom (projectiveResolution N).π
          (𝟙 (projectiveResolution M).complex) ≫
        HomologicalComplex.tensorHom (𝟙 ((ChainComplex.single₀ _).obj N)) φ := by
    rw [complex_tensorHom_comp_tensorHom, complex_tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp]
  dsimp only [torObjIsoBdfTorObj, Iso.trans, Iso.symm, Functor.mapIso,
    CategoryTheory.Tor, CategoryTheory.Tor', bdfTorObj, bdfTor, Functor.flip_obj_map] at hL hR ⊢
  rw [hL, hR]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  refine congrArg
    (((projectiveResolution N).isoLeftDerivedObj ((tensoringLeft _).obj M) i).hom ≫ ·) ?_
  rw [← Functor.map_comp_assoc,
    singleZeroTensorLeftIso_inv_naturality_left f (projectiveResolution N).complex,
    Functor.map_comp_assoc,
    reassoc_of% (homologyFunctorIsoOfQuasiIso_inv_naturality _ _ _ _ hsq₁ i),
    ← Functor.map_comp_assoc, TauCeti.NatChainComplex.koszulBraiding_hom,
    TauCeti.NatChainComplex.koszulBraiding_hom,
    TauCeti.NatChainComplex.koszulBraidingHom_naturality _ _
      φ (𝟙 (projectiveResolution N).complex),
    Functor.map_comp_assoc,
    reassoc_of% (homologyFunctorIsoOfQuasiIso_hom_naturality _ _ _ _ hsq₂ i),
    ← Functor.map_comp_assoc,
    singleZeroTensorLeftIso_hom_naturality_right N φ,
    Functor.map_comp_assoc,
    ← Functor.map_comp_assoc _ _
      (leftRightBraidingComplexIso N (projectiveResolution M').complex).hom,
    leftRightBraidingComplexIso_hom_naturality_right N φ, Functor.map_comp_assoc]

end BalancedTorIso

section
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R]

/-- Natural isomorphism `bdfTor 𝒜 i ≅ CategoryTheory.Tor (CanonicalBDFModuleCat 𝒜) i` identifying
left-deriving the tensor product in the first variable with left-deriving in the second variable. -/
noncomputable def bdfTorIsoCategoryTor (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] (i : ℕ) :
    bdfTor 𝒜 i ≅ CategoryTheory.Tor (CanonicalBDFModuleCat 𝒜) i :=
  (NatIso.ofComponents
    (fun M ↦ NatIso.ofComponents (fun N ↦ torObjIsoBdfTorObj (𝒜 := 𝒜) i M N)
      (fun g ↦ torObjIsoBdfTorObj_naturality_right i M g))
    (fun f ↦ NatTrans.ext (funext fun N ↦ torObjIsoBdfTorObj_naturality_left i f N))).symm

end

section BalancedTorIso
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
  [IsPDCFAlgebra 𝒜]

private noncomputable def braidingRightLeftNatIso (M : CanonicalBDFModuleCat 𝒜) :
    (tensoringRight (CanonicalBDFModuleCat 𝒜)).obj M ≅
      (tensoringLeft (CanonicalBDFModuleCat 𝒜)).obj M :=
  NatIso.ofComponents (fun X ↦ β_ X M) (fun f ↦ BraidedCategory.braiding_naturality_left f M)

/-- Graded `R`-module symmetry isomorphism `Tor_i^R(M, N) ≅ Tor_i^R(N, M)` in
`CanonicalBDFModuleCat 𝒜`. -/
noncomputable def bdfTorSymmIso (i : ℕ) (M N : CanonicalBDFModuleCat 𝒜) :
    bdfTorObj 𝒜 i M N ≅ bdfTorObj 𝒜 i N M :=
  (((bdfTorIsoCategoryTor 𝒜 i).app M).app N) ≪≫
    { hom := (NatTrans.leftDerived (braidingRightLeftNatIso M).inv i).app N
      inv := (NatTrans.leftDerived (braidingRightLeftNatIso M).hom i).app N
      hom_inv_id := by
        simpa [CategoryTheory.Tor, CategoryTheory.Tor', bdfTorObj, bdfTor] using
          NatTrans.congr_app
            (by rw [← NatTrans.leftDerived_comp, Iso.inv_hom_id, NatTrans.leftDerived_id] :
              NatTrans.leftDerived (braidingRightLeftNatIso M).inv i ≫
                NatTrans.leftDerived (braidingRightLeftNatIso M).hom i = 𝟙 _) N
      inv_hom_id := by
        simpa [CategoryTheory.Tor, CategoryTheory.Tor', bdfTorObj, bdfTor] using
          NatTrans.congr_app
            (by rw [← NatTrans.leftDerived_comp, Iso.hom_inv_id, NatTrans.leftDerived_id] :
              NatTrans.leftDerived (braidingRightLeftNatIso M).hom i ≫
                NatTrans.leftDerived (braidingRightLeftNatIso M).inv i = 𝟙 _) N }

/-- Degreewise `k`-linear symmetry equivalence `(Tor_i^R(M, N))_u ≃ₗ[k] (Tor_i^R(N, M))_u`. -/
noncomputable def bdfTorPieceEquiv (i : ℕ) (M N : CanonicalBDFModuleCat 𝒜) (u : Γ) :
    (bdfTorObj 𝒜 i M N).piece u ≃ₗ[k] (bdfTorObj 𝒜 i N M).piece u :=
  BDFModuleCat.pieceLinearEquiv (bdfTorSymmIso i M N) u

/-- Piece-vanishing symmetry `(Tor_i^R(M, N))_u = ⊥ ↔ (Tor_i^R(N, M))_u = ⊥`. -/
theorem bdfTorObj_piece_eq_bot_iff_comm (i : ℕ) (M N : CanonicalBDFModuleCat 𝒜) (u : Γ) :
    (bdfTorObj 𝒜 i M N).piece u = ⊥ ↔ (bdfTorObj 𝒜 i N M).piece u = ⊥ :=
  BDFModuleCat.piece_eq_bot_iff_of_iso (bdfTorSymmIso i M N) u

/-- Higher `bdfTorObj` vanishes in degrees `i + 1` whenever the left argument is `R`-flat. -/
theorem isZero_bdfTorObj_succ_left_of_flat (M N : CanonicalBDFModuleCat 𝒜) [Module.Flat R M]
    (i : ℕ) : Limits.IsZero (bdfTorObj 𝒜 (i + 1) M N) :=
  (Functor.isZero_leftDerived_succ ((tensoringLeft (CanonicalBDFModuleCat 𝒜)).obj M) N i).of_iso
    (((bdfTorIsoCategoryTor 𝒜 (i + 1)).app M).app N)

/-- Higher `bdfTorObj` vanishes in degrees `i + 1` whenever the right argument is `R`-flat. -/
theorem isZero_bdfTorObj_succ_right_of_flat (M N : CanonicalBDFModuleCat 𝒜) [Module.Flat R N]
    (i : ℕ) : Limits.IsZero (bdfTorObj 𝒜 (i + 1) M N) :=
  Functor.isZero_leftDerived_succ ((tensoringRight (CanonicalBDFModuleCat 𝒜)).obj N) M i

/-- Higher `bdfTorObj` vanishes in degrees `i + 1` whenever the right argument is projective in
`CanonicalBDFModuleCat 𝒜`. -/
theorem isZero_bdfTorObj_succ_right_of_projective (M N : CanonicalBDFModuleCat 𝒜)
    [CategoryTheory.Projective N] (i : ℕ) : Limits.IsZero (bdfTorObj 𝒜 (i + 1) M N) :=
  isZero_bdfTorObj_succ_right_of_flat M N i

/-- Higher `bdfTorObj` vanishes in degrees `i + 1` whenever the right argument is BDF-free. -/
theorem isZero_bdfTorObj_succ_right_of_isFreeBDF (M : CanonicalBDFModuleCat 𝒜)
    {N : CanonicalBDFModuleCat 𝒜} (hN : IsFreeBDF N) (i : ℕ) :
    Limits.IsZero (bdfTorObj 𝒜 (i + 1) M N) := by
  have : Module.Flat R N := hN.moduleFlat
  exact isZero_bdfTorObj_succ_right_of_flat M N i

end BalancedTorIso

/-! ### Explicit Homogeneous Double-Complex Zigzag Lemma -/

section HomogeneousZigzag
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]

private noncomputable def castLeftTensor {X : ℕ → BDFModuleCat.{v} 𝒜} {Y : BDFModuleCat.{v'} 𝒜}
    {a b : ℕ} (h : a = b) (t : (X a) ⊗[R] Y) : (X b) ⊗[R] Y :=
  h ▸ t

private theorem castLeftTensor_rfl {X : ℕ → BDFModuleCat.{v} 𝒜} {Y : BDFModuleCat.{v'} 𝒜}
    (a : ℕ) (t : (X a) ⊗[R] Y) : castLeftTensor (X := X) (Y := Y) rfl t = t :=
  rfl

private theorem castLeftTensor_mem_tensorPieces {X : ℕ → BDFModuleCat.{v} 𝒜}
    {Y : BDFModuleCat.{v'} 𝒜} {a b : ℕ} (h : a = b) (t : (X a) ⊗[R] Y) (u : Γ)
    (ht : t ∈ tensorPieces 𝒜 (X a).piece Y.piece u) :
    castLeftTensor h t ∈ tensorPieces 𝒜 (X b).piece Y.piece u := by
  subst h; exact ht

private theorem tensorMap_right_castLeftTensor {X : ℕ → BDFModuleCat.{v} 𝒜}
    {Y Z : BDFModuleCat.{v'} 𝒜} (f : Y →ₗ[R] Z) {a b : ℕ} (h : a = b) (t : (X a) ⊗[R] Y) :
    TensorProduct.map (LinearMap.id : X b →ₗ[R] X b) f (castLeftTensor h t) =
      castLeftTensor h (TensorProduct.map (LinearMap.id : X a →ₗ[R] X a) f t) := by
  subst h; rfl

private theorem tensorMap_left_castLeftTensor {C : ChainComplex (BDFModuleCat.{v} 𝒜) ℕ}
    {Y Z : BDFModuleCat.{v'} 𝒜} (f : Y →ₗ[R] Z) {a₁ a₂ b₁ b₂ : ℕ}
    (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (t : (C.X a₁) ⊗[R] Y) :
    TensorProduct.map (C.d b₁ b₂).hom f (castLeftTensor h₁ t) =
      castLeftTensor h₂ (TensorProduct.map (C.d a₁ a₂).hom f t) := by
  subst h₁; subst h₂; rfl

private theorem exists_homogeneous_zigzag_fin {M : BDFModuleCat.{v} 𝒜} {N : BDFModuleCat.{v'} 𝒜}
    (resM : BDFFreeResolution M) (resN : BDFFreeResolution N) (i : ℕ) (u : Γ)
    (x : (resM.complex.X i) ⊗[R] N)
    (hx_mem : x ∈ tensorPieces 𝒜 (resM.complex.X i).piece N.piece u)
    (hx_ker : ∀ i' : ℕ, i' + 1 = i →
      TensorProduct.map (resM.complex.d i i').hom LinearMap.id x = 0) :
    ∃ z : ∀ ℓ : ℕ, ℓ ≤ i → (resM.complex.X (i - ℓ)) ⊗[R] (resN.complex.X ℓ),
      (∀ (ℓ : ℕ) (hℓ : ℓ ≤ i),
        z ℓ hℓ ∈ tensorPieces 𝒜 (resM.complex.X (i - ℓ)).piece (resN.complex.X ℓ).piece u) ∧
      TensorProduct.map LinearMap.id resN.aug.hom (z 0 (Nat.zero_le i)) = x ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ + 1 ≤ i),
        TensorProduct.map LinearMap.id (resN.complex.d (ℓ + 1) ℓ).hom (z (ℓ + 1) hℓ) =
          TensorProduct.map (resM.complex.d (i - ℓ) (i - (ℓ + 1))).hom LinearMap.id
            (z ℓ (Nat.le_of_succ_le hℓ)) := by
  have hstep : ∀ (m : ℕ), m ≤ i →
      ∃ z : ∀ ℓ : ℕ, ℓ ≤ m → (resM.complex.X (i - ℓ)) ⊗[R] (resN.complex.X ℓ),
        (∀ (ℓ : ℕ) (hℓ : ℓ ≤ m),
          z ℓ hℓ ∈ tensorPieces 𝒜 (resM.complex.X (i - ℓ)).piece (resN.complex.X ℓ).piece u) ∧
        TensorProduct.map LinearMap.id resN.aug.hom (z 0 (Nat.zero_le m)) = x ∧
        ∀ (ℓ : ℕ) (hℓ : ℓ + 1 ≤ m),
          TensorProduct.map LinearMap.id (resN.complex.d (ℓ + 1) ℓ).hom (z (ℓ + 1) hℓ) =
            TensorProduct.map (resM.complex.d (i - ℓ) (i - (ℓ + 1))).hom LinearMap.id
              (z ℓ (Nat.le_of_succ_le hℓ)) := by
    intro m hm
    induction m with
    | zero =>
      have hsurj : Function.Surjective
          (TensorProduct.map (LinearMap.id : resM.complex.X i →ₗ[R] resM.complex.X i)
            resN.aug.hom) :=
        LinearMap.lTensor_surjective (resM.complex.X i) resN.surjective_aug
      have hhom := isHomogeneous_tensorProduct_map 𝒜
        (TauCeti.LinearMap.isHomogeneous_id (resM.complex.X i).piece) resN.aug.isHomogeneous
      obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := exists_mem_piece_of_mem_range hhom (hsurj x)
        (by simpa using hx_mem)
      refine ⟨fun ℓ hℓ ↦ (Nat.eq_zero_of_le_zero hℓ).symm ▸ z₀,
        fun ℓ hℓ ↦ ?_, by simpa using hz₀_eq, fun _ hℓ ↦ absurd hℓ (by omega)⟩
      have hℓ0 : ℓ = 0 := Nat.eq_zero_of_le_zero hℓ
      subst hℓ0
      exact hz₀_mem
    | succ m ih =>
      obtain ⟨z, hz_mem, hz_zero, hz_step⟩ := ih (Nat.le_of_succ_le hm)
      let j : ℕ := i - (m + 1)
      have hj_succ : i - m = j + 1 := by omega
      let zPrev : (resM.complex.X (j + 1)) ⊗[R] (resN.complex.X m) :=
        castLeftTensor hj_succ (z m (le_refl m))
      have hzPrev_mem : zPrev ∈
          tensorPieces 𝒜 (resM.complex.X (j + 1)).piece (resN.complex.X m).piece u :=
        castLeftTensor_mem_tensorPieces hj_succ _ u (hz_mem m (le_refl m))
      let w : (resM.complex.X j) ⊗[R] (resN.complex.X m) :=
        TensorProduct.map (resM.complex.d (j + 1) j).hom LinearMap.id zPrev
      have hw_mem : w ∈ tensorPieces 𝒜 (resM.complex.X j).piece (resN.complex.X m).piece u :=
        (isHomogeneous_zero_iff.mp (isHomogeneous_tensorProduct_map 𝒜
          (resM.complex.d (j + 1) j).isHomogeneous
          (TauCeti.LinearMap.isHomogeneous_id (resN.complex.X m).piece))) u zPrev hzPrev_mem
      have _ : Module.Flat R (resM.complex.X j) := (resM.isFree j).moduleFlat
      have hw_range : w ∈ LinearMap.range
          (TensorProduct.map (LinearMap.id : resM.complex.X j →ₗ[R] resM.complex.X j)
            (resN.complex.d (m + 1) m).hom) := by
        rcases m with _ | m'
        · have hzPrev_aug : TensorProduct.map LinearMap.id resN.aug.hom zPrev =
              castLeftTensor (hj_succ : i = j + 1) x := by
            dsimp only [zPrev]
            rw [tensorMap_right_castLeftTensor, hz_zero]
          have hw_ker : TensorProduct.map LinearMap.id resN.aug.hom w = 0 := by
            dsimp only [w]
            calc TensorProduct.map LinearMap.id resN.aug.hom
                    (TensorProduct.map (resM.complex.d (j + 1) j).hom LinearMap.id zPrev)
                = TensorProduct.map (resM.complex.d (j + 1) j).hom LinearMap.id
                    (TensorProduct.map LinearMap.id resN.aug.hom zPrev) := by
                  simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp,
                    LinearMap.id_comp, LinearMap.comp_id]
              _ = castLeftTensor rfl
                    (TensorProduct.map (resM.complex.d i j).hom LinearMap.id x) := by
                  rw [hzPrev_aug, tensorMap_left_castLeftTensor LinearMap.id hj_succ rfl]
                  rfl
              _ = 0 := by
                  rw [castLeftTensor_rfl, hx_ker j (by omega)]
          exact (Module.Flat.lTensor_exact (resM.complex.X j) resN.exact_zero w).mp hw_ker
        · have hj_prev : i - m' = j + 2 := by omega
          let zPrev2 : (resM.complex.X (j + 2)) ⊗[R] (resN.complex.X m') :=
            castLeftTensor hj_prev (z m' (Nat.le_succ m'))
          have hstep_prev : TensorProduct.map LinearMap.id (resN.complex.d (m' + 1) m').hom zPrev =
              TensorProduct.map (resM.complex.d (j + 2) (j + 1)).hom LinearMap.id zPrev2 := by
            dsimp only [zPrev, zPrev2]
            rw [tensorMap_right_castLeftTensor, hz_step m' (le_refl (m' + 1)),
              tensorMap_left_castLeftTensor LinearMap.id hj_prev hj_succ]
          have hw_ker : TensorProduct.map LinearMap.id (resN.complex.d (m' + 1) m').hom w = 0 := by
            calc TensorProduct.map LinearMap.id (resN.complex.d (m' + 1) m').hom w
                = TensorProduct.map (resM.complex.d (j + 1) j).hom LinearMap.id
                    (TensorProduct.map LinearMap.id
                      (resN.complex.d (m' + 1) m').hom zPrev) := by
                  dsimp only [w]
                  simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp,
                    LinearMap.id_comp, LinearMap.comp_id]
              _ = TensorProduct.map
                    ((resM.complex.d (j + 1) j).hom ∘ₗ (resM.complex.d (j + 2) (j + 1)).hom)
                    LinearMap.id zPrev2 := by
                  rw [hstep_prev, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
                    LinearMap.id_comp]
              _ = 0 := by
                  have hd0 : (resM.complex.d (j + 1) j).hom ∘ₗ
                      (resM.complex.d (j + 2) (j + 1)).hom = 0 := by
                    rw [← BDFModuleCat.hom_comp, resM.complex.d_comp_d, BDFModuleCat.hom_zero]
                  rw [hd0, TensorProduct.map_zero_left, LinearMap.zero_apply]
          exact (Module.Flat.lTensor_exact (resM.complex.X j) (resN.exact_succ m') w).mp hw_ker
      have hhom_next := isHomogeneous_tensorProduct_map 𝒜
        (TauCeti.LinearMap.isHomogeneous_id (resM.complex.X j).piece)
        (resN.complex.d (m + 1) m).isHomogeneous
      obtain ⟨zNext, hzNext_mem, hzNext_eq⟩ :=
        exists_mem_piece_of_mem_range hhom_next hw_range hw_mem
      let z' : ∀ ℓ : ℕ, ℓ ≤ m + 1 → (resM.complex.X (i - ℓ)) ⊗[R] (resN.complex.X ℓ) :=
        fun ℓ hℓ ↦
          if hlt : ℓ ≤ m then z ℓ hlt
          else
            let hℓeq : ℓ = m + 1 := by omega
            hℓeq ▸ zNext
      refine ⟨z', ?_, ?_, ?_⟩
      · intro ℓ hℓ
        dsimp only [z']
        split_ifs with hlt
        · exact hz_mem ℓ hlt
        · have hℓeq : ℓ = m + 1 := by omega
          subst hℓeq; exact hzNext_mem
      · have hm0 : (0 : ℕ) ≤ m := Nat.zero_le m
        simp only [z', hm0, ↓reduceDIte]
        exact hz_zero
      · intro ℓ hℓ
        by_cases hlt : ℓ + 1 ≤ m
        · have hlt' : ℓ ≤ m := Nat.le_of_succ_le hlt
          simp only [z', hlt, hlt', ↓reduceDIte]
          exact hz_step ℓ hlt
        · have hℓeq : ℓ = m := by omega
          subst ℓ
          have hnle : ¬ (m + 1 ≤ m) := by omega
          have hmle : m ≤ m := le_refl m
          simp only [z', hnle, hmle, ↓reduceDIte]
          calc TensorProduct.map LinearMap.id (resN.complex.d (m + 1) m).hom zNext
              = w := hzNext_eq
            _ = TensorProduct.map (resM.complex.d (i - m) (i - (m + 1))).hom LinearMap.id
                  (z m (le_refl m)) := by
                dsimp only [w, zPrev]
                exact tensorMap_left_castLeftTensor
                  (LinearMap.id : resN.complex.X m →ₗ[R] resN.complex.X m) hj_succ rfl
                  (z m (le_refl m))
  exact hstep i (le_refl i)

/-- Explicit homogeneous double-complex zigzag lemma: given BDF free resolutions `resM` of `M` and
`resN` of `N` and any degree-`u` homogeneous cycle `x ∈ (F_i ⊗_R N)_u` of `F_• ⊗_R N`, there exist
degree-`u` homogeneous diagonal elements `xDiag j ℓ h ∈ (F_j ⊗_R G_ℓ)_u` (for `j + ℓ = i`) and a
degree-`u` homogeneous cycle `y ∈ (M ⊗_R G_i)_u` of `M ⊗_R G_•` connected by the horizontal and
vertical differentials of the tensor double complex. -/
theorem exists_homogeneous_doubleComplex_zigzag {M : BDFModuleCat.{v} 𝒜}
    {N : BDFModuleCat.{v'} 𝒜} (resM : BDFFreeResolution M) (resN : BDFFreeResolution N)
    (i : ℕ) (u : Γ) (x : (resM.complex.X i) ⊗[R] N)
    (hx_mem : x ∈ tensorPieces 𝒜 (resM.complex.X i).piece N.piece u)
    (hx_ker : ∀ i' : ℕ, i' + 1 = i →
      TensorProduct.map (resM.complex.d i i').hom LinearMap.id x = 0) :
    ∃ (xDiag : ∀ (j ℓ : ℕ), j + ℓ = i → (resM.complex.X j) ⊗[R] (resN.complex.X ℓ))
      (y : M ⊗[R] (resN.complex.X i)),
      (∀ (j ℓ : ℕ) (h : j + ℓ = i),
        xDiag j ℓ h ∈ tensorPieces 𝒜 (resM.complex.X j).piece (resN.complex.X ℓ).piece u) ∧
      y ∈ tensorPieces 𝒜 M.piece (resN.complex.X i).piece u ∧
      TensorProduct.map LinearMap.id resN.aug.hom (xDiag i 0 (add_zero i)) = x ∧
      (∀ (j ℓ : ℕ) (h₁ : (j + 1) + ℓ = i) (h₂ : j + (ℓ + 1) = i),
        TensorProduct.map LinearMap.id (resN.complex.d (ℓ + 1) ℓ).hom (xDiag j (ℓ + 1) h₂) =
          TensorProduct.map (resM.complex.d (j + 1) j).hom LinearMap.id (xDiag (j + 1) ℓ h₁)) ∧
      TensorProduct.map resM.aug.hom LinearMap.id (xDiag 0 i (zero_add i)) = y ∧
      (∀ i' : ℕ, i' + 1 = i →
        TensorProduct.map LinearMap.id (resN.complex.d i i').hom y = 0) := by
  obtain ⟨z, hz_mem, hz_zero, hz_step⟩ :=
    exists_homogeneous_zigzag_fin resM resN i u x hx_mem hx_ker
  let xDiag : ∀ (j ℓ : ℕ), j + ℓ = i → (resM.complex.X j) ⊗[R] (resN.complex.X ℓ) :=
    fun j ℓ h ↦ castLeftTensor (by omega : i - ℓ = j) (z ℓ (by omega))
  let y : M ⊗[R] (resN.complex.X i) :=
    TensorProduct.map resM.aug.hom LinearMap.id (xDiag 0 i (zero_add i))
  have hxDiag_mem : ∀ (j ℓ : ℕ) (h : j + ℓ = i),
      xDiag j ℓ h ∈ tensorPieces 𝒜 (resM.complex.X j).piece (resN.complex.X ℓ).piece u :=
    fun j ℓ h ↦ castLeftTensor_mem_tensorPieces (by omega : i - ℓ = j) _ u (hz_mem ℓ (by omega))
  have hy_mem : y ∈ tensorPieces 𝒜 M.piece (resN.complex.X i).piece u :=
    (isHomogeneous_zero_iff.mp (isHomogeneous_tensorProduct_map 𝒜 resM.aug.isHomogeneous
      (TauCeti.LinearMap.isHomogeneous_id (resN.complex.X i).piece))) u
      (xDiag 0 i (zero_add i)) (hxDiag_mem 0 i (zero_add i))
  refine ⟨xDiag, y, hxDiag_mem, hy_mem, ?_, ?_, rfl, ?_⟩
  · simpa [xDiag, castLeftTensor_rfl] using hz_zero
  · intro j ℓ h₁ h₂
    dsimp only [xDiag]
    rw [tensorMap_right_castLeftTensor, hz_step ℓ (by omega),
      tensorMap_left_castLeftTensor LinearMap.id (by omega : i - ℓ = j + 1)
        (by omega : i - (ℓ + 1) = j)]
  · intro i' hi'
    subst hi'
    have hstep0 : TensorProduct.map LinearMap.id (resN.complex.d (i' + 1) i').hom
        (xDiag 0 (i' + 1) (zero_add (i' + 1))) =
        TensorProduct.map (resM.complex.d 1 0).hom LinearMap.id
          (xDiag 1 i' (by omega)) := by
      dsimp only [xDiag]
      rw [tensorMap_right_castLeftTensor, hz_step i' (le_refl (i' + 1)),
        tensorMap_left_castLeftTensor LinearMap.id (by omega : i' + 1 - i' = 1)
          (by omega : i' + 1 - (i' + 1) = 0)]
    calc TensorProduct.map LinearMap.id (resN.complex.d (i' + 1) i').hom y
        = TensorProduct.map resM.aug.hom LinearMap.id
            (TensorProduct.map LinearMap.id (resN.complex.d (i' + 1) i').hom
              (xDiag 0 (i' + 1) (zero_add (i' + 1)))) := by
          dsimp only [y]
          simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp,
            LinearMap.id_comp, LinearMap.comp_id]
      _ = TensorProduct.map (resM.aug.hom ∘ₗ (resM.complex.d 1 0).hom) LinearMap.id
            (xDiag 1 i' (by omega)) := by
          rw [hstep0, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]
      _ = 0 := by
          have hd0 : resM.aug.hom ∘ₗ (resM.complex.d 1 0).hom = 0 := by
            rw [← BDFModuleCat.hom_comp, resM.d_one_zero_comp_aug, BDFModuleCat.hom_zero]
          rw [hd0, TensorProduct.map_zero_left, LinearMap.zero_apply]

end HomogeneousZigzag
end GradedTorSymmetry

end Papers.arxiv_2304_06932
