module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gallup, "The Grothendieck Ring of
   Certain Non-Noetherian Group-Graded Algebras via $K$-Series", arXiv:2304.06932 (v1),
   https://arxiv.org/abs/2304.06932. Original paper copyright (c) 2023 Nathaniel Gallup, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2304_06932.HilbertTensor
public import Papers.arxiv_2304_06932.ProjectiveFree
public import Papers.arxiv_2304_06932.ZAdicTopology
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Basic
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.Tactic.Abel

/-!
# $K$-Series of Free BDF Modules and the Projective Grothendieck Ring

This module computes the Hilbert series of `F ⊗_R k` and the $K$-series of shifted free BDF
group-graded modules, proves that free BDF modules are classified up to graded isomorphism by their
Hilbert or $K$-series, constructs the symmetric monoidal split-exact category `PModBDFCat 𝒜` of
projective BDF `Γ`-graded `R`-modules and its Grothendieck group `K0BDF 𝒜`, and establishes the
additive and ring isomorphisms `K0BDF 𝒜 ≃+* BDFSeries (imageMonoid 𝒜)` from `arXiv:2304.06932v1`
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2304.06932».hilbertSeries_tensorPieces_freePieces_residuePieces`: Hilbert series
  of `(⨁_{i ∈ I} R(-g_i)) ⊗_R k` equals `BDFSeries.ofBDFFamily (imageMonoid 𝒜) g hg`.
* `Papers.«arxiv-2304.06932».hasSum_hilbertSeries_freePieces` and
  `Papers.«arxiv-2304.06932».hasSum_kSeries_freePieces`: unconditional convergence in
  `zAdicTopology (imageMonoid 𝒜)` of `∑ i, ℋ_Γ(R(-g_i))` and `∑ i, 𝒦_Γ(R(-g_i))` to the Hilbert
  and $K$-series of `⨁_{i ∈ I} R(-g_i)`.
* `Papers.«arxiv-2304.06932».kSeries_freePieces`,
  `Papers.«arxiv-2304.06932».BDFModuleCat.kSeries_of_isFreeBDF`, and
  `Papers.«arxiv-2304.06932».isFreeBDF_hilbertSeries_kSeries_iso_tfae`: explicit $K$-series formula
  for free BDF modules and three-way equivalence between equal Hilbert series, equal $K$-series,
  and graded isomorphism.
* `Papers.«arxiv-2304.06932».pmodBDFProp`, `Papers.«arxiv-2304.06932».PModBDFCat`,
  `Papers.«arxiv-2304.06932».K0BDF`, and
  `Papers.«arxiv-2304.06932».k0BDFGrothendieckAddGroupEquiv`: full subcategory of projective BDF
  `Γ`-graded `R`-modules, its Grothendieck group `K^BDF_{Γ, 0}(R)`, non-triviality, split
  exactness, and difference presentation `[F] - [F']`.
* `Papers.«arxiv-2304.06932».k0BDFAddEquivBDFSeries`,
  `Papers.«arxiv-2304.06932».kSeries_tensorObj_of_isFreeBDF`, and
  `Papers.«arxiv-2304.06932».k0BDFRingEquivBDFSeries`: additive isomorphism
  `K0BDF 𝒜 ≃+ BDFSeries (imageMonoid 𝒜)`, multiplicativity of $K$-series on tensor products of free
  BDF modules, and ring isomorphism `K0BDF 𝒜 ≃+* BDFSeries (imageMonoid 𝒜)`.

## Source correspondence

* Section 8, Lemma 15 (`\label{lem: hilbert series of free tensor k}`):
  `hilbertSeries_tensorPieces_freePieces_residuePieces`,
  `BDFModuleCat.hilbertSeries_tensorObj_freeObj_residue`.
* Section 10.3, Lemma 21 (`\label{lem: k series distribute over free direct sums}`):
  `hasSum_hilbertSeries_freePieces`, `hasSum_kSeries_freePieces`, `tsum_kSeries_freePieces`.
* Section 10.3, Proposition 30 (`\label{prop: k series of a free module}`):
  `kSeries_freePieces`, `BDFModuleCat.kSeries_freeObj`, `BDFModuleCat.kSeries_canonicalFreeObj`,
  `BDFModuleCat.kSeries_of_isFreeBDF`.
* Section 10.3, Corollary 5 (`\label{cor: same hilbert series implies isomorphic}`):
  `BDFModuleCat.nonempty_iso_iff_kSeries_eq_of_isFreeBDF`,
  `isFreeBDF_hilbertSeries_kSeries_iso_tfae`.
* Section 11.1, Proposition 31 (`\label{prop: triviality of the grothendieck group}`),
  `R-PMod_Γ^BDF`, non-triviality of `K^BDF_{Γ, 0}(R)`, and Note 5 (split exactness):
  `pmodBDFProp`, `PModBDFCat`, `K0BDF`, `k0BDFGrothendieckAddGroupEquiv`,
  `pmodObjectCode_not_forall_exists_add_eq`, `instNontrivialK0BDF`,
  `K0BDF.of_regular_ne_zero`, `K0BDF.of_regular_ne_biprod_self`,
  `pmodBDF_splitting_of_shortExact`, `pmodBDF_isoBinaryBiproduct_of_shortExact`,
  `K0BDF.sub_add_eq_zero_of_shortExact`, `k0BDFPresentedShortExactEquiv`.
* Section 11.1, Proposition 32 (`\label{prop: how to express every element of K}`) and Theorem 5
  (`\label{thm: isomorphism of projective grothendieck group and group ring}`):
  `K0BDF.exists_eq_sub_free`, `k0BDFAddEquivBDFSeries`.
* Section 12, Lemma 27 (`\label{lem: sum of bdf families is bdf}`, `IsBDFFamily.add_prod` in
  `ConeSeries.lean`), Proposition 33, and Corollary 6 (`\label{cor: grothendieck ring}`):
  `freeTensorFreeEquiv`, `kSeries_tensorObj_of_isFreeBDF`, `k0BDFRingEquivBDFSeries`.
-/

public section

namespace Papers.arxiv_2304_06932

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped DirectSum Pointwise TensorProduct

/-! ### Hilbert Series of `F ⊗_R k` and $K$-Series of Free BDF Modules -/

section FreeKSeries
universe uI uJ v v' uk uΓ uR

section PiecesLevel
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R]

/-- For a BDF family `g : I → Γ` over a PDCF `Γ`-graded `k`-algebra `R`, the Hilbert series of
`(⨁_{i ∈ I} R(-g_i)) ⊗_R k` equals the generating series `BDFSeries.ofBDFFamily` of `g`. -/
theorem hilbertSeries_tensorPieces_freePieces_residuePieces (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] {I : Type uI} {g : I → Γ}
    (hg : IsBDFFamily (imageMonoid 𝒜) g) :
    @hilbertSeries k _ Γ _ R _ _ 𝒜 _ _ _
        (tensorPieces 𝒜 (freePieces 𝒜 g) (residuePieces 𝒜))
        (@instIsBDFGradedTensorPieces k _ Γ _ _ R _ _ 𝒜 _ _ _ _ _ _ _ _ _ _ _
          (freePieces 𝒜 g) _ (isBDFGraded_freePieces hg) (residuePieces 𝒜) inferInstance) =
      BDFSeries.ofBDFFamily (imageMonoid 𝒜) g hg := by
  let _ : IsBDFGraded 𝒜 (freePieces 𝒜 g) := isBDFGraded_freePieces hg
  ext u
  rw [hilbertSeries_apply, BDFSeries.ofBDFFamily_apply,
    finrank_tensorPieces_freePieces_residuePieces]

/-- Bundled form of `hilbertSeries_tensorPieces_freePieces_residuePieces` on `BDFModuleCat`. -/
theorem BDFModuleCat.hilbertSeries_tensorObj_freeObj_residue {𝒜 : Γ → Submodule k R}
    [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] {I : Type uI} {g : I → Γ}
    (hg : IsBDFFamily (imageMonoid 𝒜) g) :
    (BDFModuleCat.tensorObj (BDFModuleCat.freeObj (𝒜 := 𝒜) g hg)
      (BDFModuleCat.residue 𝒜)).hilbertSeries =
      BDFSeries.ofBDFFamily (imageMonoid 𝒜) g hg := by
  rw [BDFModuleCat.hilbertSeries_def]
  exact hilbertSeries_tensorPieces_freePieces_residuePieces 𝒜 hg

private theorem finrank_freePieces_eq_sum (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] {I : Type uI} {g : I → Γ} (hg : IsBDFFamily (imageMonoid 𝒜) g) (u : Γ) :
    Module.finrank k (freePieces 𝒜 g u) =
      ∑ i ∈ (hg.finite_coneLE u).toFinset, Module.finrank k (shiftPieces 𝒜 (-g i) u) := by
  classical
  let J := {i : I // coneLE (imageMonoid 𝒜) (g i) u}
  let _ : Fintype J := (hg.finite_coneLE u).fintype
  have _ : ∀ j : J, Module.Finite k (𝒜 (u - g j.1)) :=
    fun j ↦ isFiniteDimGraded_iff.mp (IsPDCFAlgebra.finiteDimGraded (𝒜 := 𝒜)) (u - g j.1)
  have heq : Module.finrank k (freePieces 𝒜 g u) = ∑ j : J, Module.finrank k (𝒜 (u - g j.1)) := by
    rw [(freePiecesEquivSupported 𝒜 g u).finrank_eq, Module.finrank_directSum]
  have hsub : (∑ j : J, Module.finrank k (𝒜 (u - g j.1))) =
      ∑ i ∈ (hg.finite_coneLE u).toFinset, Module.finrank k (𝒜 (u - g i)) := by
    symm
    convert Finset.sum_subtype (hg.finite_coneLE u).toFinset
      (fun i ↦ (hg.finite_coneLE u).mem_toFinset) (fun i ↦ Module.finrank k (𝒜 (u - g i)))
  rw [heq, hsub]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsh := hilbertFun_shiftPieces 𝒜 (-g j) u
  rw [hilbertFun_apply, hilbertFun_apply, neg_add_eq_sub] at hsh
  exact hsh.symm

private theorem hilbertSeries_shift_neg_eq_zero_of_not_coneLE (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] {d u : Γ}
    (hnot : ¬ coneLE (imageMonoid 𝒜) d u) :
    hilbertSeries 𝒜 (shiftPieces 𝒜 (-d)) u = 0 := by
  rw [hilbertSeries_apply, Int.natCast_eq_zero, ← hilbertFun_apply,
    hilbertFun_eq_zero_iff (IsBDFGraded.finiteDimGraded (𝒜 := 𝒜) (ℳ := shiftPieces 𝒜 (-d)))]
  by_contra hne
  have hmem : u ∈ gradedSupport (shiftPieces 𝒜 (-d)) := (mem_gradedSupport_iff).mpr hne
  rcases (gradedSupport_shiftPieces_neg 𝒜 d).subset hmem with ⟨q, hq, rfl⟩
  exact hnot (coneLE_iff.mpr ⟨q, gradedSupport_subset_imageMonoid 𝒜 hq, add_comm d q⟩)

/-- For a BDF family `g : I → Γ` over a PDCF `Γ`-graded `k`-algebra `R`, the unconditional series
`∑ i, ℋ_Γ(R(-g_i))` converges in `zAdicTopology (imageMonoid 𝒜)` to `ℋ_Γ(⨁_{i ∈ I} R(-g_i))`. -/
theorem hasSum_hilbertSeries_freePieces (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] {I : Type uI} {g : I → Γ} (hg : IsBDFFamily (imageMonoid 𝒜) g) :
    @HasSum (BDFSeries (imageMonoid 𝒜)) I _ (zAdicTopology (imageMonoid 𝒜))
      (fun i ↦ hilbertSeries 𝒜 (shiftPieces 𝒜 (-g i)))
      (@hilbertSeries k _ Γ _ R _ _ 𝒜 _ _ _ (freePieces 𝒜 g) (isBDFGraded_freePieces hg))
      (SummationFilter.unconditional I) := by
  classical
  let _ : IsBDFGraded 𝒜 (freePieces 𝒜 g) := isBDFGraded_freePieces hg
  refine hasSum_zAdicTopology_of_locallyFinite _ (hilbertSeries 𝒜 (freePieces 𝒜 g))
    (fun U ↦ (hg.finite_exists_mem_coneLE U).subset ?_) (fun u B hB ↦ ?_)
  · rintro i ⟨v, ⟨u, huU, hvu⟩, hne⟩
    have hgle : coneLE (imageMonoid 𝒜) (g i) v := by
      by_contra hnot
      exact hne (hilbertSeries_shift_neg_eq_zero_of_not_coneLE 𝒜 hnot)
    exact ⟨u, huU, coneLE_trans (imageMonoid 𝒜) hgle hvu⟩
  · let S := (hg.finite_coneLE u).toFinset
    rw [hilbertSeries_apply, finrank_freePieces_eq_sum 𝒜 hg u, Nat.cast_sum]
    have hsum_cast : (∑ i ∈ S, (Module.finrank k (shiftPieces 𝒜 (-g i) u) : ℤ)) =
        ∑ i ∈ S, hilbertSeries 𝒜 (shiftPieces 𝒜 (-g i)) u :=
      Finset.sum_congr rfl fun i _ ↦ (hilbertSeries_apply 𝒜 (shiftPieces 𝒜 (-g i)) u).symm
    rw [hsum_cast]
    have hsubB : ∑ i ∈ B, hilbertSeries 𝒜 (shiftPieces 𝒜 (-g i)) u =
        ∑ i ∈ B ∪ S, hilbertSeries 𝒜 (shiftPieces 𝒜 (-g i)) u :=
      Finset.sum_subset Finset.subset_union_left fun i _ hiB ↦ by
        by_contra hne; exact hiB (hB i hne)
    have hsubS : ∑ i ∈ S, hilbertSeries 𝒜 (shiftPieces 𝒜 (-g i)) u =
        ∑ i ∈ B ∪ S, hilbertSeries 𝒜 (shiftPieces 𝒜 (-g i)) u :=
      Finset.sum_subset Finset.subset_union_right fun i _ hiS ↦
        hilbertSeries_shift_neg_eq_zero_of_not_coneLE 𝒜 fun hle ↦
          hiS ((hg.finite_coneLE u).mem_toFinset.mpr hle)
    exact hsubB.trans hsubS.symm

/-- For a BDF family `g : I → Γ` over a PDCF `Γ`-graded `k`-algebra `R`, the unconditional series
`∑ i, 𝒦_Γ(R(-g_i))` converges in `zAdicTopology (imageMonoid 𝒜)` to `𝒦_Γ(⨁_{i ∈ I} R(-g_i))`. -/
theorem hasSum_kSeries_freePieces (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]
    {I : Type uI} {g : I → Γ} (hg : IsBDFFamily (imageMonoid 𝒜) g) :
    @HasSum (BDFSeries (imageMonoid 𝒜)) I _ (zAdicTopology (imageMonoid 𝒜))
      (fun i ↦ kSeries 𝒜 (shiftPieces 𝒜 (-g i)))
      (@kSeries k _ Γ _ _ R _ _ 𝒜 _ _ _ _ _ (freePieces 𝒜 g) (isBDFGraded_freePieces hg))
      (SummationFilter.unconditional I) := by
  simp_rw [kSeries_def]
  exact hasSum_mul_right_of_mem_coneSeries (hilbertSeriesRegularInv 𝒜).2
    (hasSum_hilbertSeries_freePieces 𝒜 hg)

/-- Topological `tsum` form of `hasSum_kSeries_freePieces` in `(BDFSeries (imageMonoid 𝒜),
zAdicTopology (imageMonoid 𝒜))`. -/
theorem tsum_kSeries_freePieces (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]
    {I : Type uI} {g : I → Γ} (hg : IsBDFFamily (imageMonoid 𝒜) g) :
    @tsum (BDFSeries (imageMonoid 𝒜)) I _ (zAdicTopology (imageMonoid 𝒜))
      (fun i ↦ kSeries 𝒜 (shiftPieces 𝒜 (-g i))) (SummationFilter.unconditional I) =
      @kSeries k _ Γ _ _ R _ _ 𝒜 _ _ _ _ _ (freePieces 𝒜 g) (isBDFGraded_freePieces hg) := by
  let _ : TopologicalSpace (BDFSeries (imageMonoid 𝒜)) := zAdicTopology (imageMonoid 𝒜)
  have _ : T2Space (BDFSeries (imageMonoid 𝒜)) := t2Space_zAdicTopology (imageMonoid 𝒜)
  exact (hasSum_kSeries_freePieces 𝒜 hg).tsum_eq

/-- For any BDF family `g : I → Γ` over a PDCF `Γ`-graded `k`-algebra `R`, the $K$-series of
`⨁_{i ∈ I} R(-g_i)` equals `BDFSeries.ofBDFFamily (imageMonoid 𝒜) g hg`. -/
theorem kSeries_freePieces (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]
    {I : Type uI} {g : I → Γ} (hg : IsBDFFamily (imageMonoid 𝒜) g) :
    @kSeries k _ Γ _ _ R _ _ 𝒜 _ _ _ _ _ (freePieces 𝒜 g) (isBDFGraded_freePieces hg) =
      BDFSeries.ofBDFFamily (imageMonoid 𝒜) g hg := by
  have h1 := hasSum_kSeries_freePieces 𝒜 hg
  simp_rw [kSeries_regular_shift_neg] at h1
  exact zAdicTopology_hasSum_unique h1 (hasSum_tPow_of_isBDFFamily hg)

end PiecesLevel

section BundledFreeKSeries
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R}
  [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]

/-- The $K$-series of `BDFModuleCat.freeObj g hg` equals `BDFSeries.ofBDFFamily`. -/
@[simp] theorem BDFModuleCat.kSeries_freeObj {I : Type uI} (g : I → Γ)
    (hg : IsBDFFamily (imageMonoid 𝒜) g) :
    (BDFModuleCat.freeObj (𝒜 := 𝒜) g hg).kSeries =
      BDFSeries.ofBDFFamily (imageMonoid 𝒜) g hg := by
  rw [BDFModuleCat.kSeries_def]
  exact kSeries_freePieces 𝒜 hg

/-- The $K$-series of `BDFModuleCat.canonicalFreeObj g hg` equals `BDFSeries.ofBDFFamily`. -/
theorem BDFModuleCat.kSeries_canonicalFreeObj {I : Type (max uk uΓ uR)} (g : I → Γ)
    (hg : IsBDFFamily (imageMonoid 𝒜) g) :
    (BDFModuleCat.canonicalFreeObj (𝒜 := 𝒜) g hg).kSeries =
      BDFSeries.ofBDFFamily (imageMonoid 𝒜) g hg := by
  change (BDFModuleCat.uliftObj (BDFModuleCat.freeObj (𝒜 := 𝒜) g hg)).kSeries = _
  rw [BDFModuleCat.kSeries_uliftObj, BDFModuleCat.kSeries_freeObj]

private theorem kSeries_eq_of_homogLinearEquiv {M N : Type*}
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
    {ℳ : Γ → Submodule k M} [DirectSum.Decomposition ℳ] [IsBDFGraded 𝒜 ℳ]
    {𝒩 : Γ → Submodule k N} [DirectSum.Decomposition 𝒩] [IsBDFGraded 𝒜 𝒩]
    (e : M ≃ₗ[R] N) (he : TauCeti.LinearMap.IsHomogeneous e.toLinearMap ℳ 𝒩 0) :
    kSeries 𝒜 ℳ = kSeries 𝒜 𝒩 := by
  have he_symm := isHomogeneous_linearEquiv_symm he
  rw [kSeries_eq_iff_hilbertSeries_eq]
  refine hilbertSeries_of_piece_equiv 𝒜 (e.restrictScalars k) fun u ↦ le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (isHomogeneous_zero_iff.mp he) u x hx
  · intro y hy
    exact ⟨e.symm y, (isHomogeneous_zero_iff.mp he_symm) u y hy, e.apply_symm_apply y⟩

omit [IsPDCFAlgebra 𝒜] in
private theorem isHomogeneous_of_homogBasis {M N : Type*}
    [AddCommGroup M] [Module R M] [Module k M]
    [AddCommGroup N] [Module R N] [Module k N]
    {ℳ : Γ → Submodule k M} [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {𝒩 : Γ → Submodule k N} [SetLike.GradedSMul 𝒜 𝒩]
    {I : Type*} (b : Module.Basis I R M) {g : I → Γ} (hb : ∀ i : I, b i ∈ ℳ (g i))
    (φ : M →ₗ[R] N) (hφ : ∀ i : I, φ (b i) ∈ 𝒩 (g i)) :
    TauCeti.LinearMap.IsHomogeneous φ ℳ 𝒩 0 := by
  let eF : FreeBDFCarrier R g ≃ₗ[R] M := (freeBasis R g).equiv b (Equiv.refl I)
  have heF_eq : eF.toLinearMap = freeLift R g b := (freeBasis R g).ext fun i ↦ by simp [eF]
  have heF_hom : TauCeti.LinearMap.IsHomogeneous eF.toLinearMap (freePieces 𝒜 g) ℳ 0 :=
    heF_eq ▸ isHomogeneous_freeLift 𝒜 hb
  have heF_symm := isHomogeneous_linearEquiv_symm heF_hom
  have hcomp_eq : φ ∘ₗ eF.toLinearMap = freeLift R g (fun i ↦ φ (b i)) :=
    (freeBasis R g).ext fun i ↦ by simp [eF]
  have hcomp_hom : TauCeti.LinearMap.IsHomogeneous (φ ∘ₗ eF.toLinearMap) (freePieces 𝒜 g) 𝒩 0 :=
    hcomp_eq ▸ isHomogeneous_freeLift 𝒜 hφ
  refine isHomogeneous_zero_iff.mpr fun u x hx ↦ ?_
  have hz : eF.symm x ∈ freePieces 𝒜 g u := (isHomogeneous_zero_iff.mp heF_symm) u x hx
  simpa using (isHomogeneous_zero_iff.mp hcomp_hom) u (eF.symm x) hz

/-- For any object `F : BDFModuleCat.{v} 𝒜` admitting a homogeneous `R`-basis
`b : Module.Basis I R F` with BDF degree assignment `g : I → Γ`,
`F.kSeries = BDFSeries.ofBDFFamily (imageMonoid 𝒜) g hg`. -/
theorem BDFModuleCat.kSeries_of_homogBasis {F : BDFModuleCat.{v} 𝒜} {I : Type uI}
    (b : Module.Basis I R F) {g : I → Γ} (hg : IsBDFFamily (imageMonoid 𝒜) g)
    (hb : ∀ i : I, b i ∈ F.piece (g i)) :
    F.kSeries = BDFSeries.ofBDFFamily (imageMonoid 𝒜) g hg := by
  let _ : IsBDFGraded 𝒜 (freePieces 𝒜 g) := isBDFGraded_freePieces hg
  let e : FreeBDFCarrier R g ≃ₗ[R] F := (freeBasis R g).equiv b (Equiv.refl I)
  have he_eq : e.toLinearMap = freeLift R g b := (freeBasis R g).ext fun i ↦ by simp [e]
  have he_hom : TauCeti.LinearMap.IsHomogeneous e.toLinearMap (freePieces 𝒜 g) F.piece 0 :=
    he_eq ▸ isHomogeneous_freeLift 𝒜 hb
  rw [BDFModuleCat.kSeries_def]
  exact (kSeries_eq_of_homogLinearEquiv e he_hom).symm.trans (kSeries_freePieces 𝒜 hg)

/-- Every free BDF module `F : BDFModuleCat.{v} 𝒜` has $K$-series equal to the generating series
`BDFSeries.ofBDFFamily` of some `Type v`-indexed BDF degree family. -/
theorem BDFModuleCat.kSeries_of_isFreeBDF {F : BDFModuleCat.{v} 𝒜} (hF : IsFreeBDF F) :
    ∃ (I : Type v) (b : Module.Basis I R F) (g : I → Γ) (hg : IsBDFFamily (imageMonoid 𝒜) g),
      (∀ i : I, b i ∈ F.piece (g i)) ∧
        F.kSeries = BDFSeries.ofBDFFamily (imageMonoid 𝒜) g hg := by
  rcases isFreeBDF_iff.mp hF with ⟨I, b, g, hg, hb⟩
  exact ⟨I, b, g, hg, hb, BDFModuleCat.kSeries_of_homogBasis b hg hb⟩

omit [DecidableEq Γ] [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] in
private theorem exists_equiv_deg_of_ofBDFFamily_eq {I : Type uI} {J : Type uJ}
    {g : I → Γ} {h : J → Γ} (hg : IsBDFFamily (imageMonoid 𝒜) g)
    (hh : IsBDFFamily (imageMonoid 𝒜) h)
    (heq : BDFSeries.ofBDFFamily (imageMonoid 𝒜) g hg =
      BDFSeries.ofBDFFamily (imageMonoid 𝒜) h hh) :
    Nonempty {e : I ≃ J // ∀ i : I, h (e i) = g i} := by
  have hfib : ∀ u : Γ, Nonempty ({i : I // g i = u} ≃ {j : J // h j = u}) := fun u ↦ by
    have hcard : {i : I | g i = u}.ncard = {j : J | h j = u}.ncard := by
      simpa only [BDFSeries.ofBDFFamily_apply, Int.natCast_inj] using congrArg (· u) heq
    let _ : Fintype {i : I // g i = u} := (hg.finite_fiber u).fintype
    let _ : Fintype {j : J // h j = u} := (hh.finite_fiber u).fintype
    rw [Set.ncard_eq_toFinset_card _ (hg.finite_fiber u),
      Set.ncard_eq_toFinset_card _ (hh.finite_fiber u), Set.Finite.card_toFinset,
      Set.Finite.card_toFinset] at hcard
    exact ⟨Fintype.equivOfCardEq hcard⟩
  let e : I ≃ J := (Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight fun u ↦ (hfib u).some).trans (Equiv.sigmaFiberEquiv h))
  exact ⟨⟨e, fun i ↦ ((hfib (g i)).some ⟨i, rfl⟩).2⟩⟩

/-- Two free BDF modules in `BDFModuleCat.{v} 𝒜` are isomorphic if and only if they have equal
$K$-series. -/
theorem BDFModuleCat.nonempty_iso_iff_kSeries_eq_of_isFreeBDF {F F' : BDFModuleCat.{v} 𝒜}
    (hF : IsFreeBDF F) (hF' : IsFreeBDF F') :
    Nonempty (F ≅ F') ↔ F.kSeries = F'.kSeries := by
  refine ⟨fun ⟨e⟩ ↦ BDFModuleCat.kSeries_congr e, fun hk ↦ ?_⟩
  rcases isFreeBDF_iff.mp hF with ⟨I, b, g, hg, hb⟩
  rcases isFreeBDF_iff.mp hF' with ⟨J, b', h, hh, hb'⟩
  rw [BDFModuleCat.kSeries_of_homogBasis b hg hb,
    BDFModuleCat.kSeries_of_homogBasis b' hh hb'] at hk
  obtain ⟨⟨e, he⟩⟩ := exists_equiv_deg_of_ofBDFFamily_eq (𝒜 := 𝒜) hg hh hk
  have hhom : TauCeti.LinearMap.IsHomogeneous (b.equiv b' e).toLinearMap F.piece F'.piece 0 :=
    isHomogeneous_of_homogBasis (𝒜 := 𝒜) b hb (b.equiv b' e).toLinearMap fun i ↦ by
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, ← he i]
      exact hb' (e i)
  exact ⟨BDFModuleCat.isoMk (b.equiv b' e) (isHomogeneous_zero_iff.mp hhom)⟩

/-- Two free BDF modules in `BDFModuleCat.{v} 𝒜` are isomorphic if and only if they have equal
Hilbert series. -/
theorem BDFModuleCat.nonempty_iso_iff_hilbertSeries_eq_of_isFreeBDF {F F' : BDFModuleCat.{v} 𝒜}
    (hF : IsFreeBDF F) (hF' : IsFreeBDF F') :
    Nonempty (F ≅ F') ↔ F.hilbertSeries = F'.hilbertSeries :=
  (BDFModuleCat.nonempty_iso_iff_kSeries_eq_of_isFreeBDF hF hF').trans
    (BDFModuleCat.kSeries_eq_iff_hilbertSeries_eq F F')

/-- For free BDF modules `F, F' : BDFModuleCat.{v} 𝒜`, the following are equivalent:
(1) `F.hilbertSeries = F'.hilbertSeries`,
(2) `F.kSeries = F'.kSeries`, and
(3) `Nonempty (F ≅ F')`. -/
theorem isFreeBDF_hilbertSeries_kSeries_iso_tfae {F F' : BDFModuleCat.{v} 𝒜}
    (hF : IsFreeBDF F) (hF' : IsFreeBDF F') :
    List.TFAE [F.hilbertSeries = F'.hilbertSeries, F.kSeries = F'.kSeries, Nonempty (F ≅ F')] := by
  tfae_have 1 ↔ 2 := (BDFModuleCat.kSeries_eq_iff_hilbertSeries_eq F F').symm
  tfae_have 3 ↔ 2 := BDFModuleCat.nonempty_iso_iff_kSeries_eq_of_isFreeBDF hF hF'
  tfae_finish

end BundledFreeKSeries
end FreeKSeries

/-! ### The Projective BDF Category `PModBDFCat` and Grothendieck Group `K0BDF` -/

section PModBDFAndK0
universe uk uΓ uR
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R]

/-- Object property on `CanonicalBDFModuleCat 𝒜` cutting out categorically projective BDF
`Γ`-graded `R`-modules. -/
def pmodBDFProp (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] :
    ObjectProperty (CanonicalBDFModuleCat 𝒜) :=
  fun P ↦ CategoryTheory.Projective P

theorem pmodBDFProp_def (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] :
    pmodBDFProp 𝒜 = fun P ↦ CategoryTheory.Projective P := by rfl

@[simp] theorem pmodBDFProp_iff (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    (P : CanonicalBDFModuleCat 𝒜) :
    pmodBDFProp 𝒜 P ↔ CategoryTheory.Projective P := Iff.rfl

/-- Over a PDCF `Γ`-graded `k`-algebra `R`, `pmodBDFProp 𝒜 P` coincides with
`Module.Projective R P`. -/
theorem pmodBDFProp_iff_moduleProjective (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] (P : CanonicalBDFModuleCat 𝒜) :
    pmodBDFProp 𝒜 P ↔ Module.Projective R P :=
  BDFModuleCat.projective_iff_moduleProjective P

/-- Over a PDCF `Γ`-graded `k`-algebra `R`, `pmodBDFProp 𝒜 P` coincides with `IsFreeBDF P`. -/
theorem pmodBDFProp_iff_isFreeBDF (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]
    (P : CanonicalBDFModuleCat 𝒜) :
    pmodBDFProp 𝒜 P ↔ IsFreeBDF P :=
  (BDFModuleCat.projective_iff_moduleProjective P).trans (isFreeBDF_iff_moduleProjective P).symm

/-- The full subcategory `R-PMod_Γ^BDF` of projective BDF `Γ`-graded `R`-modules inside
`CanonicalBDFModuleCat 𝒜`. -/
abbrev PModBDFCat (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] :=
  (pmodBDFProp 𝒜).FullSubcategory

/-- Fully faithful inclusion functor `PModBDFCat 𝒜 ⥤ CanonicalBDFModuleCat 𝒜`. -/
abbrev pmodBDFIota (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] :
    PModBDFCat 𝒜 ⥤ CanonicalBDFModuleCat 𝒜 :=
  (pmodBDFProp 𝒜).ι

instance instIsClosedUnderIsomorphismsPModBDFProp (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] :
    (pmodBDFProp 𝒜).IsClosedUnderIsomorphisms where
  of_iso e hX := CategoryTheory.Projective.of_iso e hX

instance instContainsZeroPModBDFProp (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] :
    (pmodBDFProp 𝒜).ContainsZero where
  exists_zero :=
    ⟨BDFModuleCat.zeroObj, BDFModuleCat.isZero_zeroObj,
      ⟨fun _ _ _ ↦ ⟨0, BDFModuleCat.isZero_zeroObj.eq_of_src _ _⟩⟩⟩

private theorem pmodBDFProp_biprod (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    {X Y : CanonicalBDFModuleCat 𝒜} (hX : pmodBDFProp 𝒜 X) (hY : pmodBDFProp 𝒜 Y) :
    pmodBDFProp 𝒜 (X ⊞ Y) := by
  have : CategoryTheory.Projective X := hX
  have : CategoryTheory.Projective Y := hY
  change CategoryTheory.Projective (X ⊞ Y)
  exact inferInstance

/-- Binary biproducts in `PModBDFCat 𝒜`, inherited from `CanonicalBDFModuleCat 𝒜`. -/
noncomputable instance instHasBinaryBiproductsPModBDFCat (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] : HasBinaryBiproducts (PModBDFCat 𝒜) where
  has_binary_biproduct X Y := by
    let b : BinaryBicone X Y :=
      { pt := ⟨X.obj ⊞ Y.obj, pmodBDFProp_biprod 𝒜 X.property Y.property⟩
        fst := ObjectProperty.homMk biprod.fst
        snd := ObjectProperty.homMk biprod.snd
        inl := ObjectProperty.homMk biprod.inl
        inr := ObjectProperty.homMk biprod.inr
        inl_fst := ObjectProperty.hom_ext _ (biprod.inl_fst (X := X.obj) (Y := Y.obj))
        inl_snd := ObjectProperty.hom_ext _ (biprod.inl_snd (X := X.obj) (Y := Y.obj))
        inr_fst := ObjectProperty.hom_ext _ (biprod.inr_fst (X := X.obj) (Y := Y.obj))
        inr_snd := ObjectProperty.hom_ext _ (biprod.inr_snd (X := X.obj) (Y := Y.obj)) }
    have hb : b.IsBilimit :=
      { isLimit := BinaryFan.IsLimit.mk _
          (fun f g ↦ ObjectProperty.homMk (biprod.lift f.hom g.hom))
          (fun f g ↦ ObjectProperty.hom_ext _ (biprod.lift_fst f.hom g.hom))
          (fun f g ↦ ObjectProperty.hom_ext _ (biprod.lift_snd f.hom g.hom))
          (fun f g m h₁ h₂ ↦ ObjectProperty.hom_ext _ <| biprod.hom_ext _ _
            ((congrArg CategoryTheory.InducedCategory.Hom.hom h₁).trans
              (biprod.lift_fst f.hom g.hom).symm)
            ((congrArg CategoryTheory.InducedCategory.Hom.hom h₂).trans
              (biprod.lift_snd f.hom g.hom).symm))
        isColimit := BinaryCofan.IsColimit.mk _
          (fun f g ↦ ObjectProperty.homMk (biprod.desc f.hom g.hom))
          (fun f g ↦ ObjectProperty.hom_ext _ (biprod.inl_desc f.hom g.hom))
          (fun f g ↦ ObjectProperty.hom_ext _ (biprod.inr_desc f.hom g.hom))
          (fun f g m h₁ h₂ ↦ ObjectProperty.hom_ext _ <| biprod.hom_ext' _ _
            ((congrArg CategoryTheory.InducedCategory.Hom.hom h₁).trans
              (biprod.inl_desc f.hom g.hom).symm)
            ((congrArg CategoryTheory.InducedCategory.Hom.hom h₂).trans
              (biprod.inr_desc f.hom g.hom).symm)) }
    exact ⟨⟨b, hb⟩⟩

/-- Essential smallness of `PModBDFCat 𝒜` at universe `max uk uΓ uR`. -/
instance instEssentiallySmallPModBDFCat (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] :
    EssentiallySmall.{max uk uΓ uR} (PModBDFCat 𝒜) :=
  essentiallySmall_of_fully_faithful (pmodBDFIota 𝒜)

/-- Every short exact sequence in `CanonicalBDFModuleCat 𝒜` whose terms lie in `PModBDFCat 𝒜`
splits inside `PModBDFCat 𝒜`. -/
noncomputable def pmodBDF_splitting_of_shortExact {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
    {S : ShortComplex (PModBDFCat 𝒜)} (hS : (S.map (pmodBDFIota 𝒜)).ShortExact) :
    S.Splitting := by
  have _ : Projective (S.map (pmodBDFIota 𝒜)).X₃ := S.X₃.property
  let sp := hS.splittingOfProjective
  exact
    { r := ObjectProperty.homMk sp.r
      s := ObjectProperty.homMk sp.s
      f_r := ObjectProperty.hom_ext _ sp.f_r
      s_g := ObjectProperty.hom_ext _ sp.s_g
      id := ObjectProperty.hom_ext _ sp.id }

/-- Every short exact sequence in `PModBDFCat 𝒜` (exact in `CanonicalBDFModuleCat 𝒜`) exhibits its
middle term as isomorphic to the binary biproduct of its outer terms. -/
noncomputable def pmodBDF_isoBinaryBiproduct_of_shortExact {𝒜 : Γ → Submodule k R}
    [GradedAlgebra 𝒜] {S : ShortComplex (PModBDFCat 𝒜)}
    (hS : (S.map (pmodBDFIota 𝒜)).ShortExact) :
    S.X₂ ≅ S.X₁ ⊞ S.X₃ :=
  (pmodBDF_splitting_of_shortExact hS).isoBinaryBiproduct

section PDCFGrothendieck
variable (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]

instance instContainsUnitPModBDFProp : (pmodBDFProp 𝒜).ContainsUnit where
  prop_unit := by
    have : Module.Free R (BDFModuleCat.regularObj 𝒜) :=
      Module.Free.of_basis ((Module.Basis.singleton Unit R).map
        (ULift.moduleEquiv.{uR, uR, max uk uΓ} (R := R) (M := R)).symm)
    exact (pmodBDFProp_iff_moduleProjective 𝒜 (BDFModuleCat.regularObj 𝒜)).mpr inferInstance

instance instTensorLEPModBDFProp :
    ObjectProperty.TensorLE (pmodBDFProp 𝒜) (pmodBDFProp 𝒜) (pmodBDFProp 𝒜) where
  prop_tensor X₁ X₂ h₁ h₂ := by
    rcases isFreeBDF_iff.mp ((pmodBDFProp_iff_isFreeBDF 𝒜 X₁).mp h₁) with ⟨_, b₁, -, -, -⟩
    rcases isFreeBDF_iff.mp ((pmodBDFProp_iff_isFreeBDF 𝒜 X₂).mp h₂) with ⟨_, b₂, -, -, -⟩
    exact (pmodBDFProp_iff_moduleProjective 𝒜 (X₁ ⊗ X₂)).mpr
      (Module.Projective.of_basis (b₁.tensorProduct b₂))

/-- `pmodBDFProp 𝒜` is a monoidal object property on `CanonicalBDFModuleCat 𝒜`, equipping
`PModBDFCat 𝒜` with `MonoidalCategory`, `MonoidalPreadditive`, and `SymmetricCategory` instances. -/
instance instIsMonoidalPModBDFProp : (pmodBDFProp 𝒜).IsMonoidal where

/-- The bundled regular rank-one free object `R` inside `PModBDFCat 𝒜`. -/
noncomputable def pmodRegularObj : PModBDFCat 𝒜 :=
  ⟨BDFModuleCat.regularObj 𝒜, ObjectProperty.prop_unit (pmodBDFProp 𝒜)⟩

@[simp] theorem pmodRegularObj_obj : (pmodRegularObj 𝒜).obj = BDFModuleCat.regularObj 𝒜 := by rfl

/-- The projective BDF `Γ`-graded Grothendieck group `K^BDF_{Γ, 0}(R)` of a PDCF `Γ`-graded
`k`-algebra `R`, defined as `TauCeti.SplitK0 (PModBDFCat 𝒜)`. -/
abbrev K0BDF : Type (max uk uΓ uR) := TauCeti.SplitK0 (PModBDFCat 𝒜)

/-- Canonical additive isomorphism between the monoid Grothendieck group of isomorphism classes in
`PModBDFCat 𝒜` and `K0BDF 𝒜`. -/
noncomputable def k0BDFGrothendieckAddGroupEquiv :
    Algebra.GrothendieckAddGroup (TauCeti.ObjectCode (PModBDFCat 𝒜)) ≃+ K0BDF 𝒜 :=
  TauCeti.SplitK0.grothendieckAddGroupEquiv (PModBDFCat 𝒜)

theorem k0BDFGrothendieckAddGroupEquiv_of_objectCode (P : PModBDFCat 𝒜) :
    k0BDFGrothendieckAddGroupEquiv 𝒜 (Algebra.GrothendieckAddGroup.of (TauCeti.objectCode P)) =
      TauCeti.SplitK0.of P :=
  TauCeti.SplitK0.grothendieckAddGroupEquiv_of_objectCode P

@[simp] theorem k0BDFGrothendieckAddGroupEquiv_symm_of (P : PModBDFCat 𝒜) :
    (k0BDFGrothendieckAddGroupEquiv 𝒜).symm (TauCeti.SplitK0.of P) =
      Algebra.GrothendieckAddGroup.of (TauCeti.objectCode P) :=
  TauCeti.SplitK0.grothendieckAddGroupEquiv_symm_of P

/-! #### Split Exactness of `PModBDFCat 𝒜` -/

/-- Alternating-sum vanishing `[X₁] - [X₂] + [X₃] = 0` in `K0BDF 𝒜` along any short exact sequence
in `PModBDFCat 𝒜`. -/
theorem K0BDF.sub_add_eq_zero_of_shortExact {S : ShortComplex (PModBDFCat 𝒜)}
    (hS : (S.map (pmodBDFIota 𝒜)).ShortExact) :
    (TauCeti.SplitK0.of S.X₁ : K0BDF 𝒜) - TauCeti.SplitK0.of S.X₂ + TauCeti.SplitK0.of S.X₃ =
      0 := by
  rw [TauCeti.SplitK0.of_congr (pmodBDF_isoBinaryBiproduct_of_shortExact hS),
    TauCeti.SplitK0.of_biprod]
  abel

/-- Relations in `FreeAbelianGroup (TauCeti.ObjectCode (PModBDFCat 𝒜))` generated by all short
exact sequences `0 → X₁ → X₂ → X₃ → 0` in `CanonicalBDFModuleCat 𝒜` with terms in `PModBDFCat 𝒜`. -/
def pmodShortExactRelations : Set (FreeAbelianGroup (TauCeti.ObjectCode (PModBDFCat 𝒜))) :=
  {r | ∃ (S : ShortComplex (PModBDFCat 𝒜)), (S.map (pmodBDFIota 𝒜)).ShortExact ∧
    r = TauCeti.freeOf S.X₁ - TauCeti.freeOf S.X₂ + TauCeti.freeOf S.X₃}

/-- Equivalence between `K0BDF 𝒜` and the free abelian group on isomorphism classes of
`PModBDFCat 𝒜` modulo all short-exact-sequence relations `[X₁] - [X₂] + [X₃]`. -/
noncomputable def k0BDFPresentedShortExactEquiv :
    K0BDF 𝒜 ≃+ TauCeti.PresentedK0 (pmodShortExactRelations 𝒜) := by
  have hsplit_le : TauCeti.splitRelations (PModBDFCat 𝒜) ⊆
      AddSubgroup.closure (pmodShortExactRelations 𝒜) := by
    intro r hr
    rw [TauCeti.mem_splitRelations_iff] at hr
    rcases hr with ⟨X, Y, rfl⟩
    let S : ShortComplex (PModBDFCat 𝒜) :=
      ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) (biprod.snd : X ⊞ Y ⟶ Y) biprod.inl_snd
    have hSp : (S.map (pmodBDFIota 𝒜)).Splitting :=
      { r := (pmodBDFIota 𝒜).map biprod.fst
        s := (pmodBDFIota 𝒜).map biprod.inr
        f_r := by
          simp only [ShortComplex.map_X₁, ObjectProperty.ι_obj, ShortComplex.map_X₂,
            ShortComplex.map_f, ObjectProperty.ι_map]
          exact congrArg CategoryTheory.InducedCategory.Hom.hom (biprod.inl_fst (X := X) (Y := Y))
        s_g := by
          simp only [ShortComplex.map_X₃, ObjectProperty.ι_obj, ShortComplex.map_X₂,
            ObjectProperty.ι_map, ShortComplex.map_g]
          exact congrArg CategoryTheory.InducedCategory.Hom.hom (biprod.inr_snd (X := X) (Y := Y))
        id := by
          change (pmodBDFIota 𝒜).map biprod.fst ≫ (pmodBDFIota 𝒜).map biprod.inl +
            (pmodBDFIota 𝒜).map biprod.snd ≫ (pmodBDFIota 𝒜).map biprod.inr =
            (pmodBDFIota 𝒜).map (𝟙 (X ⊞ Y))
          rw [← (pmodBDFIota 𝒜).map_comp, ← (pmodBDFIota 𝒜).map_comp, ← (pmodBDFIota 𝒜).map_add,
            biprod.total] }
    have hmem : TauCeti.freeOf X - TauCeti.freeOf (X ⊞ Y) + TauCeti.freeOf Y ∈
        pmodShortExactRelations 𝒜 := ⟨S, hSp.shortExact, rfl⟩
    have heq : TauCeti.splitRelation X Y =
        -(TauCeti.freeOf X - TauCeti.freeOf (X ⊞ Y) + TauCeti.freeOf Y) := by
      rw [TauCeti.splitRelation_def]; abel
    rw [heq]
    exact neg_mem (AddSubgroup.subset_closure hmem)
  let fwd := TauCeti.SplitK0.ofLE hsplit_le
  let invInv : TauCeti.PresentedK0.AdditiveInvariant (pmodShortExactRelations 𝒜) (K0BDF 𝒜) :=
    { obj := TauCeti.SplitK0.of
      map_iso := fun _ _ e ↦ TauCeti.SplitK0.of_congr e
      map_rel := by
        rintro _ ⟨S, hS, rfl⟩
        simp only [map_add, map_sub,
          TauCeti.freeLift_freeOf (fun _ _ e ↦ TauCeti.SplitK0.of_congr e)]
        exact K0BDF.sub_add_eq_zero_of_shortExact 𝒜 hS }
  let bwd := TauCeti.PresentedK0.lift invInv
  refine AddEquiv.mk ⟨fwd, bwd, ?_, ?_⟩ (map_add fwd)
  · intro x
    exact DFunLike.congr_fun (TauCeti.SplitK0.hom_ext (f := bwd.comp fwd)
      (g := AddMonoidHom.id _) fun X ↦ by
        simp [fwd, bwd, invInv, TauCeti.PresentedK0.lift_of, TauCeti.SplitK0.ofLE_of]) x
  · intro x
    exact DFunLike.congr_fun (TauCeti.PresentedK0.hom_ext (f := fwd.comp bwd)
      (g := AddMonoidHom.id _) fun X ↦ by
        simp [fwd, bwd, invInv, TauCeti.PresentedK0.lift_of, TauCeti.SplitK0.ofLE_of]) x

/-! #### Non-Triviality of `K0BDF 𝒜` and Difference Presentation -/

private noncomputable def pmodBDFIotaMapBiprod (P Q : PModBDFCat 𝒜) :
    (P ⊞ Q).obj ≅ P.obj ⊞ Q.obj where
  hom := biprod.lift ((pmodBDFIota 𝒜).map biprod.fst) ((pmodBDFIota 𝒜).map biprod.snd)
  inv := biprod.desc ((pmodBDFIota 𝒜).map biprod.inl) ((pmodBDFIota 𝒜).map biprod.inr)
  hom_inv_id := by
    change biprod.lift ((pmodBDFIota 𝒜).map biprod.fst) ((pmodBDFIota 𝒜).map biprod.snd) ≫
      biprod.desc ((pmodBDFIota 𝒜).map biprod.inl) ((pmodBDFIota 𝒜).map biprod.inr) = _
    rw [biprod.lift_desc, ← (pmodBDFIota 𝒜).map_comp, ← (pmodBDFIota 𝒜).map_comp,
      ← (pmodBDFIota 𝒜).map_add, biprod.total, (pmodBDFIota 𝒜).map_id]
    rfl
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp only [ObjectProperty.ι_map, biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst,
          Category.comp_id, BinaryBicone.inl_fst]
        exact congrArg CategoryTheory.InducedCategory.Hom.hom (biprod.inl_fst (X := P) (Y := Q))
      · simp only [ObjectProperty.ι_map, biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd,
          Category.comp_id, BinaryBicone.inl_snd]
        exact congrArg CategoryTheory.InducedCategory.Hom.hom (biprod.inl_snd (X := P) (Y := Q))
    · apply biprod.hom_ext
      · simp only [ObjectProperty.ι_map, biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst,
          Category.comp_id, BinaryBicone.inr_fst]
        exact congrArg CategoryTheory.InducedCategory.Hom.hom (biprod.inr_fst (X := P) (Y := Q))
      · simp only [ObjectProperty.ι_map, biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd,
          Category.comp_id, BinaryBicone.inr_snd]
        exact congrArg CategoryTheory.InducedCategory.Hom.hom (biprod.inr_snd (X := P) (Y := Q))

/-- Isomorphism classes `[R]` and `[R ⊞ R]` in `TauCeti.ObjectCode (PModBDFCat 𝒜)` cannot be
equalized by adding any `g` (ruling out the Eilenberg swindle via finite-dimensional degree-`0`
pieces). -/
theorem pmodObjectCode_not_forall_exists_add_eq :
    ¬ ∀ p q : TauCeti.ObjectCode (PModBDFCat 𝒜), ∃ g, p + g = q + g := by
  intro hall
  obtain ⟨g, hg⟩ := hall (TauCeti.objectCode (pmodRegularObj 𝒜))
    (TauCeti.objectCode (pmodRegularObj 𝒜 ⊞ pmodRegularObj 𝒜))
  obtain ⟨G, rfl⟩ := TauCeti.objectCode_surjective g
  rw [← TauCeti.objectCode_biprod, ← TauCeti.objectCode_biprod,
    TauCeti.objectCode_eq_objectCode_iff] at hg
  obtain ⟨e⟩ := hg
  let eC : BDFModuleCat.regularObj 𝒜 ⊞ G.obj ≅
      (BDFModuleCat.regularObj 𝒜 ⊞ BDFModuleCat.regularObj 𝒜) ⊞ G.obj :=
    (pmodBDFIotaMapBiprod 𝒜 (pmodRegularObj 𝒜) G).symm ≪≫ (pmodBDFIota 𝒜).mapIso e ≪≫
      pmodBDFIotaMapBiprod 𝒜 (pmodRegularObj 𝒜 ⊞ pmodRegularObj 𝒜) G ≪≫
      biprod.mapIso (pmodBDFIotaMapBiprod 𝒜 (pmodRegularObj 𝒜) (pmodRegularObj 𝒜)) (Iso.refl _)
  have h0 := congrArg (· 0) (BDFModuleCat.hilbertSeries_congr eC)
  have hreg0 : (BDFModuleCat.regularObj 𝒜).hilbertSeries 0 = 1 := by
    change (BDFModuleCat.uliftObj (BDFModuleCat.regular 𝒜)).hilbertSeries 0 = 1
    rw [BDFModuleCat.hilbertSeries_uliftObj, BDFModuleCat.hilbertSeries_def]
    exact hilbertSeries_regular_zero 𝒜
  simp only [BDFModuleCat.hilbertSeries_biprod, BDFSeries.add_apply, hreg0] at h0
  omega

/-- Over a PDCF `Γ`-graded `k`-algebra `R`, `K0BDF 𝒜` is nontrivial. -/
instance instNontrivialK0BDF : Nontrivial (K0BDF 𝒜) := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hsub
  have hsubG : Subsingleton (Algebra.GrothendieckAddGroup (TauCeti.ObjectCode (PModBDFCat 𝒜))) :=
    (k0BDFGrothendieckAddGroupEquiv 𝒜).toEquiv.subsingleton
  exact pmodObjectCode_not_forall_exists_add_eq 𝒜
    ((grothendieckAddGroup_subsingleton_iff _).mp hsubG)

/-- Every element of `K0BDF 𝒜` can be expressed as `[F] - [F']` for free BDF modules `F, F'` in
`PModBDFCat 𝒜`. -/
theorem K0BDF.exists_eq_sub_free (x : K0BDF 𝒜) :
    ∃ F F' : PModBDFCat 𝒜, IsFreeBDF F.obj ∧ IsFreeBDF F'.obj ∧
      x = TauCeti.SplitK0.of F - TauCeti.SplitK0.of F' := by
  obtain ⟨F, F', rfl⟩ := TauCeti.SplitK0.exists_eq_sub x
  exact ⟨F, F', (pmodBDFProp_iff_isFreeBDF 𝒜 F.obj).mp F.property,
    (pmodBDFProp_iff_isFreeBDF 𝒜 F'.obj).mp F'.property, rfl⟩

/-! #### Additive Isomorphism `K0BDF 𝒜 ≃+ BDFSeries (imageMonoid 𝒜)` -/

/-- Additive invariant on `PModBDFCat 𝒜` sending `P` to its $K$-series `P.obj.kSeries`. -/
noncomputable def pmodKSeriesInvariant :
    TauCeti.SplitK0.AdditiveInvariant (PModBDFCat 𝒜) (BDFSeries (imageMonoid 𝒜)) where
  obj P := P.obj.kSeries
  map_iso _ _ e := BDFModuleCat.kSeries_congr ((pmodBDFIota 𝒜).mapIso e)
  map_biprod P Q :=
    (BDFModuleCat.kSeries_congr (pmodBDFIotaMapBiprod 𝒜 P Q)).trans
      (BDFModuleCat.kSeries_biprod P.obj Q.obj)

@[simp] theorem pmodKSeriesInvariant_obj (P : PModBDFCat 𝒜) :
    (pmodKSeriesInvariant 𝒜).obj P = P.obj.kSeries := by rfl

private theorem exists_pmod_kSeries_eq_of_nonneg {a : BDFSeries (imageMonoid 𝒜)}
    (ha : ∀ g : Γ, 0 ≤ a g) :
    ∃ F : PModBDFCat 𝒜, F.obj.kSeries = a := by
  let I₀ : Type uΓ := {p : Γ × ℕ // p.1 ∈ a.support ∧ p.2 < (a p.1).toNat}
  let I : Type (max uk uΓ uR) := ULift.{max uk uR, uΓ} I₀
  let h : I → Γ := fun p ↦ p.down.1.1
  have hrange_sub : Set.range h ⊆ a.support := by rintro _ ⟨p, rfl⟩; exact p.down.2.1
  have hfib_equiv : ∀ u : Γ, {p : I // h p = u} ≃ Fin (a u).toNat := fun u ↦
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p.down.1.2, by dsimp [h] at hp; rw [← hp]; exact p.down.2.2⟩
      invFun := fun m ↦
        ⟨ULift.up ⟨(u, m.1), BDFSeries.mem_support_iff.mpr fun hau ↦ by
            have := m.2; simp [hau] at this, m.2⟩, rfl⟩
      left_inv := fun ⟨⟨⟨⟨v, n⟩, hv, hn⟩⟩, hp⟩ ↦ by
        dsimp [h] at hp; subst hp; rfl
      right_inv := fun ⟨m, hm⟩ ↦ rfl }
  have hh : IsBDFFamily (imageMonoid 𝒜) h :=
    { downwardFinite := a.isConeDownwardFinite.mono hrange_sub
      finitelyBoundedBelow := a.isConeFinitelyBoundedBelow.mono hrange_sub
      finite_fiber := fun u ↦ Finite.of_equiv (Fin (a u).toNat) (hfib_equiv u).symm }
  let F₀ : CanonicalBDFModuleCat 𝒜 := BDFModuleCat.canonicalFreeObj h hh
  have hF₀ : pmodBDFProp 𝒜 F₀ :=
    (pmodBDFProp_iff_isFreeBDF 𝒜 F₀).mpr (isFreeBDF_canonicalFreeObj h hh)
  refine ⟨⟨F₀, hF₀⟩, ?_⟩
  rw [BDFModuleCat.kSeries_canonicalFreeObj]
  ext u
  have hcard : Nat.card {i : I // h i = u} = (a u).toNat :=
    (Nat.card_congr (hfib_equiv u)).trans (Nat.card_fin _)
  rw [BDFSeries.ofBDFFamily_apply, ← Nat.card_coe_set_eq]
  change (Nat.card {i : I // h i = u} : ℤ) = a u
  rw [hcard, Int.toNat_of_nonneg (ha u)]

/-- The $K$-series map induces an additive group isomorphism
`K0BDF 𝒜 ≃+ BDFSeries (imageMonoid 𝒜)`. -/
noncomputable def k0BDFAddEquivBDFSeries : K0BDF 𝒜 ≃+ BDFSeries (imageMonoid 𝒜) := by
  let φ : K0BDF 𝒜 →+ BDFSeries (imageMonoid 𝒜) := TauCeti.SplitK0.lift (pmodKSeriesInvariant 𝒜)
  refine AddEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).mpr fun x hx ↦ ?_, ?_⟩
  · obtain ⟨F, F', hF, hF', rfl⟩ := K0BDF.exists_eq_sub_free 𝒜 x
    rw [map_sub, TauCeti.SplitK0.lift_of, TauCeti.SplitK0.lift_of, pmodKSeriesInvariant_obj,
      pmodKSeriesInvariant_obj, sub_eq_zero] at hx
    obtain ⟨e⟩ := (BDFModuleCat.nonempty_iso_iff_kSeries_eq_of_isFreeBDF hF hF').mpr hx
    exact sub_eq_zero.mpr (TauCeti.SplitK0.of_congr ((pmodBDFIota 𝒜).preimageIso e))
  · intro a
    have hsupp_pos : Function.support (fun g : Γ ↦ max (a g) 0) ⊆ a.support := fun g hg ↦ by
      rw [BDFSeries.mem_support_iff]; intro ha0; exact hg (by simp [ha0])
    have hsupp_neg : Function.support (fun g : Γ ↦ max (-a g) 0) ⊆ a.support := fun g hg ↦ by
      rw [BDFSeries.mem_support_iff]; intro ha0; exact hg (by simp [ha0])
    let aPos : BDFSeries (imageMonoid 𝒜) :=
      ⟨fun g ↦ max (a g) 0, a.isConeDownwardFinite.mono hsupp_pos,
        a.isConeFinitelyBoundedBelow.mono hsupp_pos⟩
    let aNeg : BDFSeries (imageMonoid 𝒜) :=
      ⟨fun g ↦ max (-a g) 0, a.isConeDownwardFinite.mono hsupp_neg,
        a.isConeFinitelyBoundedBelow.mono hsupp_neg⟩
    obtain ⟨FPos, hPos⟩ := exists_pmod_kSeries_eq_of_nonneg 𝒜 (a := aPos) (fun _ ↦ le_max_right _ _)
    obtain ⟨FNeg, hNeg⟩ := exists_pmod_kSeries_eq_of_nonneg 𝒜 (a := aNeg) (fun _ ↦ le_max_right _ _)
    refine ⟨TauCeti.SplitK0.of FPos - TauCeti.SplitK0.of FNeg, ?_⟩
    rw [map_sub, TauCeti.SplitK0.lift_of, TauCeti.SplitK0.lift_of, pmodKSeriesInvariant_obj,
      pmodKSeriesInvariant_obj, hPos, hNeg]
    ext g
    change max (a g) 0 - max (-a g) 0 = a g
    omega

@[simp] theorem k0BDFAddEquivBDFSeries_of (P : PModBDFCat 𝒜) :
    k0BDFAddEquivBDFSeries 𝒜 (TauCeti.SplitK0.of P) = P.obj.kSeries :=
  TauCeti.SplitK0.lift_of (pmodKSeriesInvariant 𝒜) P

/-- The class `[R]` of the regular rank-one free module is nonzero in `K0BDF 𝒜`. -/
theorem K0BDF.of_regular_ne_zero : (TauCeti.SplitK0.of (pmodRegularObj 𝒜) : K0BDF 𝒜) ≠ 0 := by
  intro h0
  have h1 : k0BDFAddEquivBDFSeries 𝒜 (TauCeti.SplitK0.of (pmodRegularObj 𝒜)) 0 = 0 := by
    have h0' : k0BDFAddEquivBDFSeries 𝒜 (TauCeti.SplitK0.of (pmodRegularObj 𝒜)) = 0 := by
      rw [h0, map_zero]
    rw [h0', BDFSeries.zero_apply]
  rw [k0BDFAddEquivBDFSeries_of, pmodRegularObj_obj, BDFModuleCat.kSeries_regularObj,
    BDFSeries.one_apply_zero] at h1
  exact one_ne_zero h1

/-- The classes `[R]` and `[R ⊞ R]` are distinct in `K0BDF 𝒜`. -/
theorem K0BDF.of_regular_ne_biprod_self :
    (TauCeti.SplitK0.of (pmodRegularObj 𝒜) : K0BDF 𝒜) ≠
      TauCeti.SplitK0.of (pmodRegularObj 𝒜 ⊞ pmodRegularObj 𝒜) := by
  intro heq
  apply K0BDF.of_regular_ne_zero 𝒜
  rw [TauCeti.SplitK0.of_biprod] at heq
  exact left_eq_add.mp heq

end PDCFGrothendieck
end PModBDFAndK0

/-! ### Multiplicativity of $K$-Series on Free Tensor Products and the Grothendieck Ring -/

section GrothendieckRing
universe uI uJ v v' uk uΓ uR

section FreeTensorEquiv
section
variable {Γ : Type uΓ} [AddCommGroup Γ]

private def shiftShiftTensorEquiv {R : Type uR} [CommRing R] (d₁ d₂ : Γ) :
    (GradedShift (-d₁) R ⊗[R] GradedShift (-d₂) R) ≃ₗ[R] GradedShift (-(d₁ + d₂)) R :=
  (shiftRegularTensorEquiv (-d₁)).trans
    ((GradedShift.equiv (-d₁) (GradedShift (-d₂) R) (R := R)).symm.trans
      ((GradedShift.equiv (-d₂) R (R := R)).symm.trans
        (GradedShift.equiv (-(d₁ + d₂)) R (R := R))))

@[simp] private theorem shiftShiftTensorEquiv_tmul {R : Type uR} [CommRing R] (d₁ d₂ : Γ)
    (x : GradedShift (-d₁) R) (y : GradedShift (-d₂) R) :
    shiftShiftTensorEquiv d₁ d₂ (x ⊗ₜ[R] y) = GradedShift.of (x.val * y.val) :=
  GradedShift.ext (by simp [shiftShiftTensorEquiv, shiftRegularTensorEquiv_tmul])

/-- Canonical degree-zero graded `R`-linear isomorphism
`(⨁_{i ∈ I} R(-g_i)) ⊗[R] (⨁_{j ∈ J} R(-h_j)) ≃ₗ[R] ⨁_{(i, j) ∈ I × J} R(-(g_i + h_j))`. -/
noncomputable def freeTensorFreeEquiv (R : Type uR) [CommRing R] {I : Type uI} {J : Type uJ}
    (g : I → Γ) (h : J → Γ) :
    (FreeBDFCarrier R g ⊗[R] FreeBDFCarrier R h) ≃ₗ[R]
      FreeBDFCarrier R (fun p : I × J ↦ g p.1 + h p.2) := by
  classical
  exact (TensorProduct.directSum R R
      (fun i : I ↦ GradedShift (-g i) R) (fun j : J ↦ GradedShift (-h j) R)).trans
    (DirectSum.congrLinearEquiv fun p : I × J ↦ shiftShiftTensorEquiv (g p.1) (h p.2))

@[simp] theorem freeTensorFreeEquiv_tmul {R : Type uR} [CommRing R] {I : Type uI} {J : Type uJ}
    (g : I → Γ) (h : J → Γ) (x : FreeBDFCarrier R g) (y : FreeBDFCarrier R h) (p : I × J) :
    freeTensorFreeEquiv R g h (x ⊗ₜ[R] y) p = GradedShift.of ((x p.1).val * (y p.2).val) := by
  classical
  have hds : TensorProduct.directSum R R
      (fun i : I ↦ GradedShift (-g i) R) (fun j : J ↦ GradedShift (-h j) R) (x ⊗ₜ[R] y) p =
      x p.1 ⊗ₜ[R] y p.2 := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp [TensorProduct.add_tmul, ha, hb]
    | of i m =>
      induction y using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => simp [TensorProduct.tmul_add, ha, hb]
      | of j n =>
        rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R,
          TensorProduct.directSum_lof_tmul_lof]
        by_cases hp : p = (i, j)
        · subst hp; simp [DirectSum.lof_eq_of, DirectSum.of_eq_same]
        · have hne_or : p.1 ≠ i ∨ p.2 ≠ j := by
            by_contra hall; push Not at hall; exact hp (Prod.ext hall.1 hall.2)
          rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne (i, j) p _ hp]
          rcases hne_or with h1 | h2
          · rw [DirectSum.lof_eq_of R, DirectSum.of_eq_of_ne i p.1 _ h1, TensorProduct.zero_tmul]
          · rw [DirectSum.lof_eq_of R J, DirectSum.of_eq_of_ne j p.2 _ h2, TensorProduct.tmul_zero]
  simp [freeTensorFreeEquiv, DirectSum.coe_congrLinearEquiv, hds]

end

section
variable {k : Type uk} [CommRing k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R]

private theorem isHomogeneous_shiftShiftTensorEquiv (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    (d₁ d₂ : Γ) :
    TauCeti.LinearMap.IsHomogeneous (shiftShiftTensorEquiv (R := R) d₁ d₂).toLinearMap
      (tensorPieces 𝒜 (shiftPieces 𝒜 (-d₁)) (shiftPieces 𝒜 (-d₂)))
      (shiftPieces 𝒜 (-(d₁ + d₂))) 0 := by
  rw [isHomogeneous_zero_iff]
  intro u z hz
  have h1 := (isHomogeneous_zero_iff.mp
    (isHomogeneous_shiftRegularTensorEquiv 𝒜 (shiftPieces 𝒜 (-d₂)) (-d₁))) u z hz
  rw [mem_shiftPieces_neg_iff, mem_shiftPieces_neg_iff] at h1
  have hval : ∀ w : GradedShift (-d₁) R ⊗[R] GradedShift (-d₂) R,
      (shiftShiftTensorEquiv (R := R) d₁ d₂ w).val =
        ((shiftRegularTensorEquiv (-d₁) w).val).val := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul x y => simp [shiftShiftTensorEquiv_tmul, shiftRegularTensorEquiv_tmul]
    | add a b ha hb => simp [map_add, ha, hb]
  rw [mem_shiftPieces_neg_iff, LinearEquiv.coe_coe, hval z]
  have heq : u - (d₁ + d₂) = u - d₁ - d₂ := by abel
  rwa [heq]

/-- `freeTensorFreeEquiv R g h` is homogeneous of degree `0`. -/
theorem isHomogeneous_freeTensorFreeEquiv (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    {I : Type uI} {J : Type uJ} (g : I → Γ) (h : J → Γ) :
    TauCeti.LinearMap.IsHomogeneous (freeTensorFreeEquiv R g h).toLinearMap
      (tensorPieces 𝒜 (freePieces 𝒜 g) (freePieces 𝒜 h))
      (freePieces 𝒜 (fun p : I × J ↦ g p.1 + h p.2)) 0 := by
  rw [isHomogeneous_zero_iff]
  intro u z hz
  rw [tensorPieces_eq_span] at hz
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by simpa only [map_add] using add_mem ha hb)
    (fun c a _ ha ↦ by
      rw [LinearEquiv.coe_coe, ← algebraMap_smul R c, map_smul, algebraMap_smul]
      exact Submodule.smul_mem _ c ha) hz
  rintro _ ⟨v, w, rfl, x, hx, y, hy, rfl⟩
  rw [mem_freePieces_iff_mem_shiftPieces]
  intro p
  have htmul := tmul_mem_tensorPieces 𝒜 (shiftPieces 𝒜 (-g p.1)) (shiftPieces 𝒜 (-h p.2))
    ((mem_freePieces_iff_mem_shiftPieces 𝒜 g).mp hx p.1)
    ((mem_freePieces_iff_mem_shiftPieces 𝒜 h).mp hy p.2)
  have himg := (isHomogeneous_zero_iff.mp
    (isHomogeneous_shiftShiftTensorEquiv 𝒜 (g p.1) (h p.2))) (v + w) (x p.1 ⊗ₜ[R] y p.2) htmul
  simpa [freeTensorFreeEquiv_tmul] using himg

end

end FreeTensorEquiv

section KSeriesMulAndRingEquiv
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R}
  [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]

/-- For free BDF modules `F : BDFModuleCat.{v} 𝒜` and `F' : BDFModuleCat.{v'} 𝒜`, the $K$-series of
their tensor product `F ⊗_R F'` equals the product `F.kSeries * F'.kSeries`. -/
theorem kSeries_tensorObj_of_isFreeBDF {F : BDFModuleCat.{v} 𝒜} {F' : BDFModuleCat.{v'} 𝒜}
    (hF : IsFreeBDF F) (hF' : IsFreeBDF F') :
    (BDFModuleCat.tensorObj F F').kSeries = F.kSeries * F'.kSeries := by
  rcases isFreeBDF_iff.mp hF with ⟨I, b, g, hg, hb⟩
  rcases isFreeBDF_iff.mp hF' with ⟨J, b', h, hh, hb'⟩
  let _ : IsBDFGraded 𝒜 (freePieces 𝒜 g) := isBDFGraded_freePieces hg
  let _ : IsBDFGraded 𝒜 (freePieces 𝒜 h) := isBDFGraded_freePieces hh
  let _ : IsBDFGraded 𝒜 (freePieces 𝒜 (fun p : I × J ↦ g p.1 + h p.2)) :=
    isBDFGraded_freePieces (hg.add_prod hh)
  let eF : FreeBDFCarrier R g ≃ₗ[R] F := (freeBasis R g).equiv b (Equiv.refl I)
  have heF_eq : eF.toLinearMap = freeLift R g b := (freeBasis R g).ext fun i ↦ by simp [eF]
  have heF_hom : TauCeti.LinearMap.IsHomogeneous eF.toLinearMap (freePieces 𝒜 g) F.piece 0 :=
    heF_eq ▸ isHomogeneous_freeLift 𝒜 hb
  let eF' : FreeBDFCarrier R h ≃ₗ[R] F' := (freeBasis R h).equiv b' (Equiv.refl J)
  have heF'_eq : eF'.toLinearMap = freeLift R h b' := (freeBasis R h).ext fun j ↦ by simp [eF']
  have heF'_hom : TauCeti.LinearMap.IsHomogeneous eF'.toLinearMap (freePieces 𝒜 h) F'.piece 0 :=
    heF'_eq ▸ isHomogeneous_freeLift 𝒜 hb'
  let eTensor := (TensorProduct.congr eF eF').symm.trans (freeTensorFreeEquiv R g h)
  have heT_hom : TauCeti.LinearMap.IsHomogeneous eTensor.toLinearMap
      (tensorPieces 𝒜 F.piece F'.piece) (freePieces 𝒜 (fun p : I × J ↦ g p.1 + h p.2)) 0 := by
    have hcongr_hom : TauCeti.LinearMap.IsHomogeneous (TensorProduct.congr eF eF').toLinearMap
        (tensorPieces 𝒜 (freePieces 𝒜 g) (freePieces 𝒜 h)) (tensorPieces 𝒜 F.piece F'.piece) 0 :=
      isHomogeneous_tensorProduct_map 𝒜 heF_hom heF'_hom
    have hcongr_symm := isHomogeneous_linearEquiv_symm hcongr_hom
    exact isHomogeneous_zero_iff.mpr fun u z hz ↦
      (isHomogeneous_zero_iff.mp (isHomogeneous_freeTensorFreeEquiv 𝒜 g h)) u _
        ((isHomogeneous_zero_iff.mp hcongr_symm) u z hz)
  rw [← BDFModuleCat.tensorObj_piece F F'] at heT_hom
  rw [BDFModuleCat.kSeries_def, kSeries_eq_of_homogLinearEquiv eTensor heT_hom,
    kSeries_freePieces 𝒜 (hg.add_prod hh), BDFSeries.ofBDFFamily_add_prod hg hh,
    ← BDFModuleCat.kSeries_of_homogBasis b hg hb, ← BDFModuleCat.kSeries_of_homogBasis b' hh hb']

section ExplicitRingAPI
variable (𝒜)

/-- In the commutative Grothendieck ring `K0BDF 𝒜`, the multiplicative identity `1` is the class
`[R]` of `pmodRegularObj 𝒜`. -/
theorem K0BDF.one_eq_of_regular :
    (1 : K0BDF 𝒜) = TauCeti.SplitK0.of (pmodRegularObj 𝒜) :=
  TauCeti.SplitK0.one_def (C := PModBDFCat 𝒜)

/-- Multiplication of generator classes in `K0BDF 𝒜` is induced by the graded tensor product
`[P] * [Q] = [P ⊗_R Q]`. -/
theorem K0BDF.of_mul_of (P Q : PModBDFCat 𝒜) :
    (TauCeti.SplitK0.of P : K0BDF 𝒜) * TauCeti.SplitK0.of Q = TauCeti.SplitK0.of (P ⊗ Q) :=
  TauCeti.SplitK0.of_mul_of P Q

/-- The $K$-series map induces a ring isomorphism between the projective BDF Grothendieck ring
`K0BDF 𝒜` and `BDFSeries (imageMonoid 𝒜)`. -/
noncomputable def k0BDFRingEquivBDFSeries : K0BDF 𝒜 ≃+* BDFSeries (imageMonoid 𝒜) := by
  have hone : (pmodKSeriesInvariant 𝒜).obj (𝟙_ (PModBDFCat 𝒜)) = 1 := by
    rw [pmodKSeriesInvariant_obj]
    change BDFModuleCat.kSeries (𝟙_ (CanonicalBDFModuleCat 𝒜)) = 1
    rw [CanonicalBDFModuleCat.tensorUnit_eq]
    exact BDFModuleCat.kSeries_regularObj (𝒜 := 𝒜)
  have hmul : ∀ P Q : PModBDFCat 𝒜,
      (pmodKSeriesInvariant 𝒜).obj (P ⊗ Q) =
        (pmodKSeriesInvariant 𝒜).obj P * (pmodKSeriesInvariant 𝒜).obj Q := by
    intro P Q
    rw [pmodKSeriesInvariant_obj, pmodKSeriesInvariant_obj, pmodKSeriesInvariant_obj]
    change (BDFModuleCat.tensorObj P.obj Q.obj).kSeries = P.obj.kSeries * Q.obj.kSeries
    exact kSeries_tensorObj_of_isFreeBDF
      ((pmodBDFProp_iff_isFreeBDF 𝒜 P.obj).mp P.property)
      ((pmodBDFProp_iff_isFreeBDF 𝒜 Q.obj).mp Q.property)
  let φRing : K0BDF 𝒜 →+* BDFSeries (imageMonoid 𝒜) :=
    TauCeti.SplitK0.liftRingHom (pmodKSeriesInvariant 𝒜) hone hmul
  have hcoe : (k0BDFAddEquivBDFSeries 𝒜 : K0BDF 𝒜 → BDFSeries (imageMonoid 𝒜)) = φRing := by
    have hadd : (k0BDFAddEquivBDFSeries 𝒜).toAddMonoidHom = φRing.toAddMonoidHom := by
      refine TauCeti.SplitK0.hom_ext fun P ↦ ?_
      change k0BDFAddEquivBDFSeries 𝒜 (TauCeti.SplitK0.of P) = φRing (TauCeti.SplitK0.of P)
      rw [k0BDFAddEquivBDFSeries_of, TauCeti.SplitK0.liftRingHom_of, pmodKSeriesInvariant_obj]
    exact DFunLike.coe_fn_eq.mpr hadd
  exact
    { k0BDFAddEquivBDFSeries 𝒜 with
      map_mul' := fun x y ↦ by simp only [AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe,
        AddEquiv.coe_toEquiv, hcoe, map_mul] }

theorem k0BDFRingEquivBDFSeries_toAddEquiv :
    (k0BDFRingEquivBDFSeries 𝒜).toAddEquiv = k0BDFAddEquivBDFSeries 𝒜 := by rfl

@[simp] theorem k0BDFRingEquivBDFSeries_of (P : PModBDFCat 𝒜) :
    k0BDFRingEquivBDFSeries 𝒜 (TauCeti.SplitK0.of P) = P.obj.kSeries :=
  k0BDFAddEquivBDFSeries_of 𝒜 P

end ExplicitRingAPI
end KSeriesMulAndRingEquiv
end GrothendieckRing

end Papers.arxiv_2304_06932
