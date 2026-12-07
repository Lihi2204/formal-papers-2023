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

public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.KoszulComplex.Basic
public import Papers.arxiv_2304_06932.GammaFiniteSeq
public import Papers.arxiv_2304_06932.HilbertTensor
public import Papers.arxiv_2304_06932.ProjectiveFree
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Nat.Pairing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.Data.Finset.Sort
import TauCeti.Order.Hom.PowersetCard
import TauCeti.RingTheory.KoszulComplex.Basis
import TauCeti.RingTheory.KoszulComplex.Regular
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# The BDF Koszul Complex, `Γ`-Finiteness, and Homogeneous Regular Sequences

This file formalizes Section 7.1 (Proposition 17) and Section 7.2 (Definition 12, Propositions
18–20, Lemma 12, and Example 9) of Nathaniel Gallup, *The Grothendieck Ring of Certain
Non-Noetherian Group-Graded Algebras via $K$-Series* (`arXiv:2304.06932v2`), proved under standard
Lean axioms.

## Main declarations

* `IsBDFFamily.powersetCard_sum`, `homogBasis_exteriorPower`, and `IsFreeBDF.exteriorPowerObj`:
  for any BDF degree family `g : I → Γ`, fixed-cardinality subset sums `s ↦ ∑ i ∈ s.1, g i` on
  `Set.powersetCard I n` form a BDF family, so `⋀[R]^n F` of a free BDF `Γ`-graded `R`-module `F`
  is again free BDF with homogeneous exterior-power basis.
* `isHomogeneous_koszulDifferential`, `koszulFreeObj`, `koszulDual`, `bdfKoszulComplex`,
  `canonicalKoszulComplex`, and `koszulDifferential_koszulDual_exteriorPower_basis`: degree-`0`
  homogeneity of `TauCeti.koszulDifferential`, bundled Koszul chain complexes in
  `BDFModuleCat.{max uR v} 𝒜` and `CanonicalBDFModuleCat 𝒜` whose `0`-th term `⋀[R]^0 F` is
  graded-isomorphic to `R` (`BDFModuleCat.exteriorPowerZeroIso`), BDF-freeness of every term, and
  the explicit ordered-basis differential formula.
* `finite_coneLE_of_isBDFElementFamily`, `gradedSupport_bdfKoszulComplex_X_subset_imageMonoid`,
  `bdfKoszulComplex_X_piece_eq_bot_of_ncard_lt`, and `isGammaFiniteComplex_bdfKoszulComplex`:
  cone-interval finiteness, support containment in `imageMonoid 𝒜`, pigeonhole vanishing above
  `|{i | g_i ≤_Q u}|`, and `Γ`-finiteness of the BDF Koszul complex.
* `IsRegularNatSeq`, `IsHomogeneousRegularFamily`,
  `isBDFElementFamily_of_isHomogeneousRegularFamily`, `koszulFreeResolutionOfRegular`,
  `natKoszulFreeResolutionOfRegular`, `koszulResidueFreeResolution`, and
  `HasHomogeneousRegularMaximalIdeal`: automatic BDF property of homogeneous regular families over
  PDCF algebras, exactness of the BDF Koszul complex via finite downward-closed truncations, the
  resulting `Γ`-finite BDF free resolutions of `R ⧸ (r_i)` and `ResidueField 𝒜`, and regular
  variable sequences on `CoxPolyRing k n` in arbitrary order.

## Source correspondence

* Section 7.1, Proposition 17 (`\label{prop: homog basis for exterior power}`):
  `IsBDFFamily.powersetCard_sum`, `homogBasis_exteriorPower`, `IsFreeBDF.exteriorPowerObj`.
* Section 7.2, Definition 12 and Proposition 18: `koszulDual`, `bdfKoszulComplex`,
  `canonicalKoszulComplex`, `natKoszulComplex`, `isFreeBDF_bdfKoszulComplex_X`,
  `koszulDifferential_koszulDual_exteriorPower_basis`. Note that `TauCeti.koszulDifferential` uses
  the standard `0`-based alternating sign `(-1)^k` (`k : Fin (n + 1)`), differing by `-1` from the
  `1`-based `(-1)^ℓ` in `arXiv:2304.06932v2` (L1017) and having identical kernels and images.
* Section 7.2, Lemma 12 (`\label{lem: T is finite}`) and Proposition 19:
  `finite_coneLE_of_isBDFElementFamily`, `finite_nat_coneLE_of_isBDFElementFamily`,
  `gradedSupport_bdfKoszulComplex_X_subset_imageMonoid`,
  `bdfKoszulComplex_X_piece_eq_bot_of_ncard_lt`, `isGammaFiniteComplex_bdfKoszulComplex`,
  `isGammaFiniteComplex_canonicalKoszulComplex`.
* Section 7.2, Example 9 and Proposition 20
  (`\label{prop: Koszul complex of a regular sequence is a gamma finite free resolution}`):
  `mvPolynomialQuotientSpanXAlgEquiv`, `isSMulRegular_mvPolynomial_X_quotient_span`,
  `isRegularNatSeq_coxPolyRing_of_equiv`, `hasHomogeneousRegularMaximalIdeal_coxColGrading`,
  `koszulFreeResolutionOfRegular`, `canonicalKoszulFreeResolutionOfRegular`,
  `natKoszulFreeResolutionOfRegular`, `koszulResidueFreeResolution`.
-/

public section

namespace Papers.arxiv_2304_06932

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum Pointwise TensorProduct

/-! ### Homogeneous Basis and BDF-Freeness of Exterior Powers -/

section ExteriorPowerFreeBDF

private def nfoldSetSum {Γ : Type*} [AddCommGroup Γ] : ℕ → Set Γ → Set Γ
  | 0, _ => {0}
  | n + 1, U => U + nfoldSetSum n U

private theorem isConeFinitelyBoundedBelow_nfoldSetSum {Γ : Type*} [AddCommGroup Γ]
    {Q : AddSubmonoid Γ} {U : Set Γ} (hU : IsConeFinitelyBoundedBelow Q U) :
    ∀ n : ℕ, IsConeFinitelyBoundedBelow Q (nfoldSetSum n U)
  | 0 => IsConeFinitelyBoundedBelow.singleton Q 0
  | n + 1 => hU.add (isConeFinitelyBoundedBelow_nfoldSetSum hU n)

private theorem isConeDownwardFinite_nfoldSetSum {Γ : Type*} [AddCommGroup Γ]
    {Q : AddSubmonoid Γ} {U : Set Γ} (hUb : IsConeFinitelyBoundedBelow Q U)
    (hUd : IsConeDownwardFinite Q U) : ∀ n : ℕ, IsConeDownwardFinite Q (nfoldSetSum n U)
  | 0 => IsConeDownwardFinite.singleton Q 0
  | n + 1 => IsConeDownwardFinite.add hUb hUd
      (isConeFinitelyBoundedBelow_nfoldSetSum hUb n) (isConeDownwardFinite_nfoldSetSum hUb hUd n)

private theorem finset_sum_mem_nfoldSetSum {Γ I : Type*} [AddCommGroup Γ] (g : I → Γ) :
    ∀ {n : ℕ} {A : Finset I}, A.card = n → ∑ i ∈ A, g i ∈ nfoldSetSum n (Set.range g)
  | 0, A, hA => by
    rw [Finset.card_eq_zero.mp hA, Finset.sum_empty]
    exact Set.mem_singleton 0
  | n + 1, A, hA => by
    classical
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    rw [← Finset.add_sum_erase A g hi₀]
    refine ⟨g i₀, ⟨i₀, rfl⟩, ∑ i ∈ A.erase i₀, g i,
      finset_sum_mem_nfoldSetSum g ?_, rfl⟩
    rw [Finset.card_erase_of_mem hi₀, hA]
    rfl

/-- Fixed-cardinality subset sums `s ↦ ∑ i ∈ s.1, g i` on `Set.powersetCard I n` preserve the BDF
property of a degree family `g : I → Γ`. -/
theorem IsBDFFamily.powersetCard_sum {Γ : Type*} [AddCommGroup Γ] {Q : AddSubmonoid Γ}
    {I : Type*} {g : I → Γ} (hg : IsBDFFamily Q g) (n : ℕ) :
    IsBDFFamily Q (fun s : Set.powersetCard I n ↦ ∑ i ∈ s.1, g i) where
  downwardFinite :=
    (isConeDownwardFinite_nfoldSetSum hg.finitelyBoundedBelow hg.downwardFinite n).mono <| by
      rintro _ ⟨s, rfl⟩; exact finset_sum_mem_nfoldSetSum g s.2
  finitelyBoundedBelow :=
    (isConeFinitelyBoundedBelow_nfoldSetSum hg.finitelyBoundedBelow n).mono <| by
      rintro _ ⟨s, rfl⟩; exact finset_sum_mem_nfoldSetSum g s.2
  finite_fiber := by
    classical
    induction n with
    | zero =>
      intro u
      have : Subsingleton (Set.powersetCard I 0) :=
        ⟨fun a b ↦ Subtype.ext
          ((Finset.card_eq_zero.mp a.2).trans (Finset.card_eq_zero.mp b.2).symm)⟩
      exact Set.toFinite _
    | succ m ih =>
      intro u
      have hP := finite_prod_of_add_eq hg.finitelyBoundedBelow hg.downwardFinite
        (isConeFinitelyBoundedBelow_nfoldSetSum hg.finitelyBoundedBelow m)
        (isConeDownwardFinite_nfoldSetSum hg.finitelyBoundedBelow hg.downwardFinite m) u
      refine (hP.biUnion fun p _ ↦ (hg.finite_fiber p.1).biUnion fun i _ ↦
        (ih p.2).biUnion fun t _ ↦
          (Set.Subsingleton.finite (s := {s : Set.powersetCard I (m + 1) |
            s.1 = insert i t.1}) fun a ha b hb ↦ Subtype.ext (ha.trans hb.symm))).subset ?_
      intro s hs
      change ∑ j ∈ s.1, g j = u at hs
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by rw [s.2]; exact Nat.succ_pos m)
      have hcard_er : (s.1.erase i₀).card = m := by
        rw [Finset.card_erase_of_mem hi₀, s.2]; rfl
      let t : Set.powersetCard I m := Set.powersetCard.ofCard hcard_er
      have ht_val : t.1 = s.1.erase i₀ := Set.powersetCard.val_ofCard hcard_er
      have hp_mem : (g i₀, ∑ j ∈ t.1, g j) ∈
          {p : Γ × Γ | p.1 ∈ Set.range g ∧ p.2 ∈ nfoldSetSum m (Set.range g) ∧ p.1 + p.2 = u} :=
        ⟨⟨i₀, rfl⟩, finset_sum_mem_nfoldSetSum g t.2, by
          rw [ht_val, Finset.add_sum_erase s.1 g hi₀, hs]⟩
      exact Set.mem_biUnion hp_mem <| Set.mem_biUnion rfl <| Set.mem_biUnion rfl <| by
        change s.1 = insert i₀ t.1
        rw [ht_val, Finset.insert_erase hi₀]

section PDCFExteriorBasis

universe v w uk uΓ uR
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
  [IsPDCFAlgebra 𝒜]

/-- If `F : BDFModuleCat 𝒜` has a homogeneous `R`-basis `b : Module.Basis I R F` with BDF degree
family `deg : I → Γ` over a linearly ordered type `I`, then `b.exteriorPower n` is a homogeneous
`R`-basis of `BDFModuleCat.exteriorPowerObj F n` whose degree family `s ↦ ∑ i ∈ s.1, deg i` is
BDF. -/
theorem homogBasis_exteriorPower {F : BDFModuleCat.{v} 𝒜} {I : Type w} [LinearOrder I]
    (b : Module.Basis I R F) {deg : I → Γ} (hdeg : IsBDFFamily (imageMonoid 𝒜) deg)
    (hb : ∀ i : I, b i ∈ F.piece (deg i)) (n : ℕ) :
    IsBDFFamily (imageMonoid 𝒜) (fun s : Set.powersetCard I n ↦ ∑ i ∈ s.1, deg i) ∧
      ∀ s : Set.powersetCard I n,
        b.exteriorPower n s ∈ (BDFModuleCat.exteriorPowerObj F n).piece (∑ i ∈ s.1, deg i) :=
  ⟨hdeg.powersetCard_sum n, basis_exteriorPower_mem_exteriorPowerPieces 𝒜 F.piece b hb n⟩

/-- Every exterior power `BDFModuleCat.exteriorPowerObj F n` of a free BDF `Γ`-graded `R`-module
`F` over a PDCF `Γ`-graded `k`-algebra `R` is again a free BDF `Γ`-graded `R`-module. -/
theorem IsFreeBDF.exteriorPowerObj {F : BDFModuleCat.{v} 𝒜} (hF : IsFreeBDF F) (n : ℕ) :
    IsFreeBDF (BDFModuleCat.exteriorPowerObj F n) := by
  rcases isFreeBDF_iff.mp hF with ⟨I, b, deg, hdeg, hb⟩
  let _ : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let eIdx : Set.powersetCard I n ≃ ULift.{uR} (Set.powersetCard I n) := Equiv.ulift.symm
  refine isFreeBDF_iff.mpr ⟨ULift.{uR} (Set.powersetCard I n), (b.exteriorPower n).reindex eIdx,
    fun s ↦ ∑ i ∈ s.down.1, deg i,
    (hdeg.powersetCard_sum n).comp_injective ULift.down_injective, fun s ↦ ?_⟩
  simpa [eIdx] using basis_exteriorPower_mem_exteriorPowerPieces 𝒜 F.piece b hb n s.down

end PDCFExteriorBasis

end ExteriorPowerFreeBDF

/-! ### Graded Homogeneity of the Koszul Differential and BDF Koszul Complex -/

section BDFKoszulComplex

private theorem neg_one_pow_mem_degreeZero {k Γ R : Type*} [CommRing k] [DecidableEq Γ]
    [AddCommGroup Γ] [CommRing R] [Algebra k R] (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] :
    ∀ m : ℕ, (-1 : R) ^ m ∈ 𝒜 0
  | 0 => by simpa using one_mem_degreeZero 𝒜
  | m + 1 => by
    rw [pow_succ]
    simpa using SetLike.GradedMul.mul_mem (neg_one_pow_mem_degreeZero 𝒜 m)
      (Submodule.neg_mem _ (one_mem_degreeZero 𝒜))

/-- For any `Γ`-graded `R`-module `(M, ℳ)` and degree-`0` `R`-linear functional `φ : M →ₗ[R] R`,
every Koszul differential `TauCeti.koszulDifferential φ n : ⋀[R]^(n + 1) M →ₗ[R] ⋀[R]^n M` is
homogeneous of degree `0`. -/
theorem isHomogeneous_koszulDifferential {k Γ R M : Type*} [CommRing k] [DecidableEq Γ]
    [AddCommGroup Γ] [CommRing R] [Algebra k R] (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] {ℳ : Γ → Submodule k M}
    {φ : M →ₗ[R] R} (hφ : TauCeti.LinearMap.IsHomogeneous φ ℳ 𝒜 0) (n : ℕ) :
    TauCeti.LinearMap.IsHomogeneous (TauCeti.koszulDifferential φ n)
      (exteriorPowerPieces 𝒜 ℳ (n + 1)) (exteriorPowerPieces 𝒜 ℳ n) 0 := by
  rw [isHomogeneous_zero_iff]; intro g z hz; rw [exteriorPowerPieces_def] at hz
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by simpa only [map_add] using add_mem ha hb)
    (fun c a _ ha ↦ by
      rw [← algebraMap_smul R c, map_smul, algebraMap_smul]
      exact Submodule.smul_mem _ c ha) hz
  rintro _ ⟨p, r, h, x, hr, hx, rfl, rfl⟩
  rw [map_smul, TauCeti.koszulDifferential_ιMulti]
  refine SetLike.GradedSMul.smul_mem hr
    (Submodule.sum_mem (exteriorPowerPieces 𝒜 ℳ n (∑ j : Fin (n + 1), h j)) fun i _ ↦ ?_)
  have hcoeff : (-1 : R) ^ (i : ℕ) * φ (x i) ∈ 𝒜 (h i) := by
    simpa using SetLike.GradedMul.mul_mem (neg_one_pow_mem_degreeZero 𝒜 (i : ℕ))
      ((isHomogeneous_zero_iff.mp hφ) (h i) (x i) (hx i))
  have hwedge : exteriorPower.ιMulti R n (i.removeNth x) ∈
      exteriorPowerPieces 𝒜 ℳ n (∑ j : Fin n, h (i.succAbove j)) :=
    ιMulti_mem_exteriorPowerPieces 𝒜 ℳ n (h := fun j ↦ h (i.succAbove j)) fun j ↦ by
      simpa [Fin.removeNth_apply] using hx (i.succAbove j)
  have hsum : h i + ∑ j : Fin n, h (i.succAbove j) = ∑ j : Fin (n + 1), h j :=
    (Fin.sum_univ_succAbove h i).symm
  exact hsum ▸ SetLike.GradedSMul.smul_mem hcoeff hwedge

/-- Explicit ordered-basis formula for `TauCeti.koszulDifferential` on `b.exteriorPower (n + 1) s`
over an arbitrary linearly ordered basis index type `I`. -/
theorem koszulDifferential_exteriorPower_basis {R M I : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [LinearOrder I] (b : Module.Basis I R M) (φ : Module.Dual R M) (n : ℕ)
    (s : Set.powersetCard I (n + 1)) :
    TauCeti.koszulDifferential φ n (b.exteriorPower (n + 1) s) =
      ∑ k : Fin (n + 1), ((-1 : R) ^ (k : ℕ) * φ (b (Set.powersetCard.ofFinEmbEquiv.symm s k))) •
        b.exteriorPower n (Set.powersetCard.ofCard
          (s := s.1.erase (Set.powersetCard.ofFinEmbEquiv.symm s k))
          (by
            rw [Finset.card_erase_of_mem ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
              s _).mp ⟨k, rfl⟩), s.2]
            rfl)) := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, TauCeti.koszulDifferential_ιMulti]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  congr 1
  ext j
  let e : Fin (n + 1) ↪o I := s.1.orderEmbOfFin s.2
  have he : Set.powersetCard.ofFinEmbEquiv.symm s = e :=
    Set.powersetCard.ofFinEmbEquiv_symm_apply s
  have hmem_ek : e k ∈ s.1 := Finset.orderEmbOfFin_mem s.1 s.2 k
  have hcard : (s.1.erase (e k)).card = n := by
    rw [Finset.card_erase_of_mem hmem_ek, s.2]; rfl
  have hrem : k.removeNth (fun a ↦ e a) = fun a ↦ (s.1.erase (e k)).orderEmbOfFin hcard a := by
    apply Finset.orderEmbOfFin_unique hcard
    · intro a
      exact Finset.mem_erase.mpr ⟨fun h ↦ k.succAbove_ne a (e.injective h),
        Finset.orderEmbOfFin_mem s.1 s.2 _⟩
    · exact e.strictMono.comp (Fin.strictMono_succAbove k)
  simp only [Function.comp_apply, Fin.removeNth_apply, he]
  have hval : (Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofCard (s := s.1.erase (e k)) hcard)) j =
      (s.1.erase (e k)).orderEmbOfFin hcard j := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    congr 1
  rw [hval, ← congrFun hrem j, Fin.removeNth_apply]

universe v w uk uΓ uR

section BundledKoszul

variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
  [IsPDCFAlgebra 𝒜]

/-- Canonical graded isomorphism `⋀[R]^0 M ≅ regular 𝒜` in `BDFModuleCat.{uR} 𝒜`. -/
noncomputable def BDFModuleCat.exteriorPowerZeroRegularIso (M : BDFModuleCat.{uR} 𝒜) :
    BDFModuleCat.exteriorPowerObj M 0 ≅ BDFModuleCat.regular 𝒜 :=
  BDFModuleCat.isoMk (exteriorPower.zeroEquiv R M)
    (isHomogeneous_zero_iff.mp (isHomogeneous_exteriorPower_zeroEquiv 𝒜 M.piece))

@[simp] theorem BDFModuleCat.hom_exteriorPowerZeroRegularIso_hom (M : BDFModuleCat.{uR} 𝒜) :
    (BDFModuleCat.exteriorPowerZeroRegularIso M).hom.hom =
      (exteriorPower.zeroEquiv R M).toLinearMap := by
  exact BDFModuleCat.isoMk_hom_hom _ _

/-- Canonical graded isomorphism `⋀[R]^0 F ≅ regularObj 𝒜` in `CanonicalBDFModuleCat 𝒜`. -/
noncomputable def BDFModuleCat.exteriorPowerZeroIso (F : CanonicalBDFModuleCat 𝒜) :
    BDFModuleCat.exteriorPowerObj F 0 ≅ BDFModuleCat.regularObj 𝒜 :=
  BDFModuleCat.isoMk
    ((exteriorPower.zeroEquiv R F).trans
      (ULift.moduleEquiv.{uR, uR, max uk uΓ} (R := R) (M := R)).symm)
    fun g z hz ↦ (mem_uliftPieces_iff 𝒜).mpr
      ((isHomogeneous_zero_iff.mp (isHomogeneous_exteriorPower_zeroEquiv 𝒜 F.piece)) g z hz)

@[simp] theorem BDFModuleCat.hom_exteriorPowerZeroIso_hom (F : CanonicalBDFModuleCat 𝒜) :
    (BDFModuleCat.exteriorPowerZeroIso F).hom.hom =
      ((exteriorPower.zeroEquiv R F).trans
        (ULift.moduleEquiv.{uR, uR, max uk uΓ} (R := R) (M := R)).symm).toLinearMap := by
  exact BDFModuleCat.isoMk_hom_hom _ _

/-- Canonical graded isomorphism `⋀[R]^1 M ≅ M` in `BDFModuleCat.{max uR v} 𝒜`. -/
noncomputable def BDFModuleCat.exteriorPowerOneIso (M : BDFModuleCat.{max uR v} 𝒜) :
    BDFModuleCat.exteriorPowerObj M 1 ≅ M :=
  BDFModuleCat.isoMk (exteriorPower.oneEquiv R M)
    (isHomogeneous_zero_iff.mp (isHomogeneous_exteriorPower_oneEquiv 𝒜 M.piece))

/-- Bundled degree-`0` Koszul differential `⋀[R]^(n + 1) M ⟶ ⋀[R]^n M` in `BDFModuleCat 𝒜`. -/
noncomputable def bdfKoszulDifferential (M : BDFModuleCat.{w} 𝒜) (φ : M →ₗ[R] R)
    (hφ : TauCeti.LinearMap.IsHomogeneous φ M.piece 𝒜 0) (n : ℕ) :
    BDFModuleCat.exteriorPowerObj M (n + 1) ⟶ BDFModuleCat.exteriorPowerObj M n :=
  BDFModuleCat.ofHom (TauCeti.koszulDifferential φ n)
    (isHomogeneous_koszulDifferential 𝒜 hφ n)

@[simp] theorem hom_bdfKoszulDifferential (M : BDFModuleCat.{w} 𝒜) (φ : M →ₗ[R] R)
    (hφ : TauCeti.LinearMap.IsHomogeneous φ M.piece 𝒜 0) (n : ℕ) :
    (bdfKoszulDifferential M φ hφ n).hom = TauCeti.koszulDifferential φ n := by
  exact BDFModuleCat.hom_ofHom _ _

/-- General graded Koszul chain complex `⋯ → ⋀[R]^2 M → ⋀[R]^1 M → ⋀[R]^0 M → 0` associated to any
`M : BDFModuleCat 𝒜` and degree-`0` linear functional `φ : M →ₗ[R] R`. -/
@[expose] noncomputable def gradedKoszulComplex (M : BDFModuleCat.{w} 𝒜) (φ : M →ₗ[R] R)
    (hφ : TauCeti.LinearMap.IsHomogeneous φ M.piece 𝒜 0) :
    ChainComplex (BDFModuleCat.{max uR w} 𝒜) ℕ :=
  ChainComplex.of (fun n ↦ BDFModuleCat.exteriorPowerObj M n)
    (bdfKoszulDifferential M φ hφ)
    (fun n ↦ BDFModuleCat.hom_ext <| by
      rw [BDFModuleCat.hom_comp, hom_bdfKoszulDifferential, hom_bdfKoszulDifferential,
        BDFModuleCat.hom_zero]
      exact TauCeti.koszulDifferential_comp_koszulDifferential φ n)

@[simp] theorem gradedKoszulComplex_X (M : BDFModuleCat.{w} 𝒜) (φ : M →ₗ[R] R)
    (hφ : TauCeti.LinearMap.IsHomogeneous φ M.piece 𝒜 0) (n : ℕ) :
    (gradedKoszulComplex M φ hφ).X n = BDFModuleCat.exteriorPowerObj M n := by rfl

@[simp] theorem hom_gradedKoszulComplex_d (M : BDFModuleCat.{w} 𝒜) (φ : M →ₗ[R] R)
    (hφ : TauCeti.LinearMap.IsHomogeneous φ M.piece 𝒜 0) (n : ℕ) :
    ((gradedKoszulComplex M φ hφ).d (n + 1) n).hom = TauCeti.koszulDifferential φ n := by
  dsimp only [gradedKoszulComplex]
  rw [ChainComplex.of_d, hom_bdfKoszulDifferential]

/-- Shifted free BDF module `F = ⨁_{i ∈ I} R(-g_i)` underlying the BDF Koszul complex of `hr`. -/
noncomputable abbrev koszulFreeObj {I : Type v} {r : I → R} {g : I → Γ}
    (hr : IsBDFElementFamily 𝒜 𝒜 r g) : BDFModuleCat.{max uR v} 𝒜 :=
  BDFModuleCat.freeObj g hr.bdf_deg

end BundledKoszul

/-- The `R`-linear form `d_1 : ⨁_{i ∈ I} R(-g_i) →ₗ[R] R` sending `e_i ↦ r_i`. -/
noncomputable def koszulDual (R : Type uR) [CommRing R] {Γ : Type uΓ} [AddCommGroup Γ]
    {I : Type v} (g : I → Γ) (r : I → R) : Module.Dual R (FreeBDFCarrier R g) :=
  freeLift R g r

theorem koszulDual_def (R : Type uR) [CommRing R] {Γ : Type uΓ} [AddCommGroup Γ] {I : Type v}
    (g : I → Γ) (r : I → R) : koszulDual R g r = freeLift R g r := by rfl

@[simp] theorem koszulDual_freeBasis (R : Type uR) [CommRing R] {Γ : Type uΓ} [AddCommGroup Γ]
    {I : Type v} (g : I → Γ) (r : I → R) (i : I) :
    koszulDual R g r (freeBasis R g i) = r i :=
  freeLift_freeBasis R g r i

theorem range_koszulDual (R : Type uR) [CommRing R] {Γ : Type uΓ} [AddCommGroup Γ] {I : Type v}
    (g : I → Γ) (r : I → R) : LinearMap.range (koszulDual R g r) = Ideal.span (Set.range r) :=
  range_freeLift R g r

section BundledKoszulComplex

variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
  [IsPDCFAlgebra 𝒜]

omit [IsPDCFAlgebra 𝒜] in
/-- Degree-`0` homogeneity of `koszulDual R g r` for any homogeneous element family. -/
theorem isHomogeneous_koszulDual {I : Type v} {r : I → R} {g : I → Γ}
    (hr : ∀ i : I, r i ∈ 𝒜 (g i)) :
    TauCeti.LinearMap.IsHomogeneous (koszulDual R g r) (freePieces 𝒜 g) 𝒜 0 :=
  isHomogeneous_freeLift 𝒜 hr

/-- The BDF Koszul chain complex `K(r_i)_{i ∈ I}` in `BDFModuleCat.{max uR v} 𝒜` associated to a
BDF element family `hr : IsBDFElementFamily 𝒜 𝒜 r g`. -/
@[expose] noncomputable def bdfKoszulComplex {I : Type v} {r : I → R} {g : I → Γ}
    (hr : IsBDFElementFamily 𝒜 𝒜 r g) : ChainComplex (BDFModuleCat.{max uR v} 𝒜) ℕ :=
  gradedKoszulComplex (koszulFreeObj hr) (koszulDual R g r) (isHomogeneous_koszulDual hr.mem_piece)

@[simp] theorem bdfKoszulComplex_X {I : Type v} {r : I → R} {g : I → Γ}
    (hr : IsBDFElementFamily 𝒜 𝒜 r g) (n : ℕ) :
    (bdfKoszulComplex hr).X n = BDFModuleCat.exteriorPowerObj (koszulFreeObj hr) n := by rfl

@[simp] theorem hom_bdfKoszulComplex_d {I : Type v} {r : I → R} {g : I → Γ}
    (hr : IsBDFElementFamily 𝒜 𝒜 r g) (n : ℕ) :
    ((bdfKoszulComplex hr).d (n + 1) n).hom =
      TauCeti.koszulDifferential (koszulDual R g r) n :=
  hom_gradedKoszulComplex_d (koszulFreeObj hr) (koszulDual R g r)
    (isHomogeneous_koszulDual hr.mem_piece) n

/-- Every term `(bdfKoszulComplex hr).X n = ⋀[R]^n F` is a free BDF `Γ`-graded `R`-module. -/
theorem isFreeBDF_bdfKoszulComplex_X {I : Type v} {r : I → R} {g : I → Γ}
    (hr : IsBDFElementFamily 𝒜 𝒜 r g) (n : ℕ) : IsFreeBDF ((bdfKoszulComplex hr).X n) :=
  (isFreeBDF_freeObj g hr.bdf_deg).exteriorPowerObj n

omit [DecidableEq Γ] in
/-- Explicit ordered-basis differential formula on `(freeBasis R g).exteriorPower (n + 1) s` in the
BDF Koszul complex. -/
theorem koszulDifferential_koszulDual_exteriorPower_basis {I : Type v} [LinearOrder I]
    (g : I → Γ) (r : I → R) (n : ℕ) (s : Set.powersetCard I (n + 1)) :
    TauCeti.koszulDifferential (koszulDual R g r) n ((freeBasis R g).exteriorPower (n + 1) s) =
      ∑ k : Fin (n + 1), ((-1 : R) ^ (k : ℕ) * r (Set.powersetCard.ofFinEmbEquiv.symm s k)) •
        (freeBasis R g).exteriorPower n (Set.powersetCard.ofCard
          (s := s.1.erase (Set.powersetCard.ofFinEmbEquiv.symm s k))
          (by
            rw [Finset.card_erase_of_mem ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
              s _).mp ⟨k, rfl⟩), s.2]
            rfl)) := by
  simpa only [koszulDual_freeBasis] using
    koszulDifferential_exteriorPower_basis (freeBasis R g) (koszulDual R g r) n s

/-- Universe-lifted shifted free BDF module in `CanonicalBDFModuleCat 𝒜` for `I : Type`. -/
noncomputable abbrev canonicalKoszulFreeObj {I : Type} {r : I → R} {g : I → Γ}
    (hr : IsBDFElementFamily 𝒜 𝒜 r g) : CanonicalBDFModuleCat 𝒜 :=
  BDFModuleCat.uliftObj.{max uk uΓ, uR} (koszulFreeObj hr)

end BundledKoszulComplex

/-- Linear functional on `canonicalKoszulFreeObj hr` lifting `koszulDual R g r`. -/
noncomputable def canonicalKoszulDual (R : Type uR) [CommRing R] {Γ : Type uΓ} [AddCommGroup Γ]
    {I : Type} (g : I → Γ) (r : I → R) :
    Module.Dual R (ULift.{max uk uΓ} (FreeBDFCarrier R g)) :=
  (koszulDual R g r).comp
    (ULift.moduleEquiv.{uR, uR, max uk uΓ} (R := R) (M := FreeBDFCarrier R g)).toLinearMap

theorem canonicalKoszulDual_def (R : Type uR) [CommRing R] {Γ : Type uΓ} [AddCommGroup Γ]
    {I : Type} (g : I → Γ) (r : I → R) :
    canonicalKoszulDual.{uk} R g r = (koszulDual R g r).comp
      (ULift.moduleEquiv.{uR, uR, max uk uΓ} (R := R) (M := FreeBDFCarrier R g)).toLinearMap := by
  rfl

section CanonicalBundledKoszulComplex

variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
  [IsPDCFAlgebra 𝒜]

omit [IsPDCFAlgebra 𝒜] in
theorem isHomogeneous_canonicalKoszulDual {I : Type} {r : I → R} {g : I → Γ}
    (hr : ∀ i : I, r i ∈ 𝒜 (g i)) :
    TauCeti.LinearMap.IsHomogeneous (canonicalKoszulDual.{uk} R g r)
      (uliftPieces.{max uk uΓ} (freePieces 𝒜 g)) 𝒜 0 :=
  isHomogeneous_zero_iff.mpr fun u z hz ↦
    (isHomogeneous_zero_iff.mp (isHomogeneous_koszulDual hr)) u z.down
      ((mem_uliftPieces_iff _).mp hz)

/-- Canonical-universe BDF Koszul complex in `ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ` whose `n`-th
term is `BDFModuleCat.exteriorPowerObj (canonicalKoszulFreeObj hr) n` (so `X 0` is `⋀[R]^0 F`,
isomorphic to `BDFModuleCat.regularObj 𝒜` via `BDFModuleCat.exteriorPowerZeroIso`). -/
@[expose] noncomputable def canonicalKoszulComplex {I : Type} {r : I → R} {g : I → Γ}
    (hr : IsBDFElementFamily 𝒜 𝒜 r g) : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ :=
  gradedKoszulComplex (canonicalKoszulFreeObj hr) (canonicalKoszulDual.{uk} R g r)
    (isHomogeneous_canonicalKoszulDual hr.mem_piece)

@[simp] theorem canonicalKoszulComplex_X {I : Type} {r : I → R} {g : I → Γ}
    (hr : IsBDFElementFamily 𝒜 𝒜 r g) (n : ℕ) :
    (canonicalKoszulComplex hr).X n =
      BDFModuleCat.exteriorPowerObj (canonicalKoszulFreeObj hr) n := by rfl

@[simp] theorem hom_canonicalKoszulComplex_d {I : Type} {r : I → R} {g : I → Γ}
    (hr : IsBDFElementFamily 𝒜 𝒜 r g) (n : ℕ) :
    ((canonicalKoszulComplex hr).d (n + 1) n).hom =
      TauCeti.koszulDifferential (canonicalKoszulDual.{uk} R g r) n :=
  hom_gradedKoszulComplex_d (canonicalKoszulFreeObj hr) (canonicalKoszulDual.{uk} R g r)
    (isHomogeneous_canonicalKoszulDual hr.mem_piece) n

/-- Every term `(canonicalKoszulComplex hr).X n` is a free BDF `Γ`-graded `R`-module. -/
theorem isFreeBDF_canonicalKoszulComplex_X {I : Type} {r : I → R} {g : I → Γ}
    (hr : IsBDFElementFamily 𝒜 𝒜 r g) (n : ℕ) : IsFreeBDF ((canonicalKoszulComplex hr).X n) := by
  have hF : IsFreeBDF (canonicalKoszulFreeObj hr) :=
    (isFreeBDF_iff_moduleFree _).mpr
      (Module.Free.of_basis ((freeBasis R g).map (ULift.moduleEquiv (R := R)).symm))
  exact hF.exteriorPowerObj n

/-- Termwise graded isomorphism between `canonicalKoszulComplex hr` and the universe lift of
`bdfKoszulComplex hr`. -/
noncomputable def canonicalKoszulComplexXIso {I : Type} {r : I → R} {g : I → Γ}
    (hr : IsBDFElementFamily 𝒜 𝒜 r g) (n : ℕ) :
    (canonicalKoszulComplex hr).X n ≅
      BDFModuleCat.uliftObj.{max uk uΓ, uR} ((bdfKoszulComplex hr).X n) := by
  let eF : (canonicalKoszulFreeObj hr : Type (max uk uΓ uR)) ≃ₗ[R] FreeBDFCarrier R g :=
    ULift.moduleEquiv
  let eN : ⋀[R]^n (canonicalKoszulFreeObj hr) ≃ₗ[R]
      ULift.{max uk uΓ} (⋀[R]^n (FreeBDFCarrier R g)) :=
    (eF.exteriorPower n).trans (ULift.moduleEquiv (R := R)).symm
  refine BDFModuleCat.isoMk eN fun u z hz ↦ (mem_uliftPieces_iff _).mpr ?_
  have heF_hom : TauCeti.LinearMap.IsHomogeneous eF.toLinearMap
      (canonicalKoszulFreeObj hr).piece (freePieces 𝒜 g) 0 :=
    isHomogeneous_zero_iff.mpr fun _ x hx ↦ (mem_uliftPieces_iff _).mp hx
  have hmap := (isHomogeneous_zero_iff.mp (isHomogeneous_exteriorPower_map 𝒜 heF_hom n)) u z hz
  rwa [← LinearEquiv.exteriorPower_toLinearMap eF n] at hmap

/-- Specialization of `bdfKoszulComplex` to `ℕ`-indexed BDF sequences `r : ℕ → R`, `g : ℕ → Γ`. -/
noncomputable abbrev natKoszulComplex {r : ℕ → R} {g : ℕ → Γ}
    (hr : IsBDFElementFamily 𝒜 𝒜 r g) : ChainComplex (BDFModuleCat.{uR} 𝒜) ℕ :=
  bdfKoszulComplex hr

/-- Specialization of `canonicalKoszulComplex` to `ℕ`-indexed BDF sequences `r : ℕ → R`. -/
noncomputable abbrev natCanonicalKoszulComplex {r : ℕ → R} {g : ℕ → Γ}
    (hr : IsBDFElementFamily 𝒜 𝒜 r g) : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ :=
  canonicalKoszulComplex hr

end CanonicalBundledKoszulComplex

end BDFKoszulComplex

/-! ### Cone-Interval Finiteness, Support Containment, and `Γ`-Finiteness -/

section GammaFiniteness

universe v uk uΓ uR

/-- For any BDF element family `(x_i)_{i ∈ I}` with degrees `g : I → Γ` and any `u : Γ`, the index
set `{i : I | g_i ≤_Q u}` is finite. -/
theorem finite_coneLE_of_isBDFElementFamily {k Γ R M I : Type*} [CommRing k] [AddCommGroup Γ]
    [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [AddCommGroup M] [Module k M]
    {ℳ : Γ → Submodule k M} {x : I → M} {g : I → Γ} (hx : IsBDFElementFamily 𝒜 ℳ x g)
    (u : Γ) : {i : I | coneLE (imageMonoid 𝒜) (g i) u}.Finite :=
  hx.bdf_deg.finite_coneLE u

/-- Specialization of `finite_coneLE_of_isBDFElementFamily` to `ℕ`-indexed BDF sequences. -/
theorem finite_nat_coneLE_of_isBDFElementFamily {k Γ R : Type*} [CommRing k] [AddCommGroup Γ]
    [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} {r : ℕ → R} {g : ℕ → Γ}
    (hr : IsBDFElementFamily 𝒜 𝒜 r g) (u : Γ) :
    {i : ℕ | coneLE (imageMonoid 𝒜) (g i) u}.Finite :=
  finite_coneLE_of_isBDFElementFamily hr u

section PDCFGammaFinite

variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
  [IsPDCFAlgebra 𝒜]

omit [DecidableEq Γ] [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] in
/-- Every nonzero homogeneous element `r ∈ 𝒜 p` together with `g i ∈ imageMonoid 𝒜` forces every
element of `s.1` to satisfy `g i ≤_Q u` whenever `p + ∑ i ∈ s.1, g i ≤_Q u`. -/
private theorem subset_coneLE_of_add_sum_coneLE {I : Type*} {r : I → R} {g : I → Γ}
    (hr : IsBDFElementFamily 𝒜 𝒜 r g) {p u : Γ} (hp : p ∈ imageMonoid 𝒜) (s : Finset I)
    (hle : coneLE (imageMonoid 𝒜) (p + ∑ i ∈ s, g i) u) :
    (s : Set I) ⊆ {i : I | coneLE (imageMonoid 𝒜) (g i) u} := by
  classical
  intro i₀ hi₀
  have hgQ : ∀ i : I, g i ∈ imageMonoid 𝒜 := fun i ↦
    mem_imageMonoid_of_mem_piece_ne_zero 𝒜 (hr.mem_piece i) (hr.ne_zero i)
  refine coneLE_trans (imageMonoid 𝒜) (coneLE_iff_sub_mem.mpr ?_) hle
  have hsum : (p + ∑ i ∈ s, g i) - g i₀ = p + ∑ i ∈ s.erase i₀, g i := by
    rw [← Finset.add_sum_erase s g hi₀]; abel
  rw [hsum]
  exact (imageMonoid 𝒜).add_mem hp ((imageMonoid 𝒜).sum_mem fun i _ ↦ hgQ i)

omit [IsPDCFAlgebra 𝒜] in
/-- Every homogeneous element `z ∈ exteriorPowerPieces 𝒜 (freePieces 𝒜 g) m h` of a BDF element
family `hr` over `[LinearOrder I]` lies in the `R`-span of `{b.exteriorPower m s | s.1 ⊆ T_h}`
where `T_h = {i : I | g_i ≤_Q h}`. -/
private theorem mem_span_exteriorPower_basis_coneLE {I : Type v} [LinearOrder I] {r : I → R}
    {g : I → Γ} (hr : IsBDFElementFamily 𝒜 𝒜 r g) (m : ℕ) {h : Γ}
    {z : ⋀[R]^m (FreeBDFCarrier R g)}
    (hz : z ∈ exteriorPowerPieces 𝒜 (freePieces 𝒜 g) m h) :
    z ∈ Submodule.span R ((freeBasis R g).exteriorPower m ''
      {s : Set.powersetCard I m |
        (s.1 : Set I) ⊆ {i : I | coneLE (imageMonoid 𝒜) (g i) h}}) := by
  classical
  let b := freeBasis R g
  let ℰ := exteriorPowerPieces 𝒜 (freePieces 𝒜 g) m
  let πh : ⋀[R]^m (FreeBDFCarrier R g) →ₗ[k] ⋀[R]^m (FreeBDFCarrier R g) :=
    (ℰ h).subtype ∘ₗ DirectSum.component k Γ (fun v ↦ ℰ v) h ∘ₗ
      (DirectSum.decomposeLinearEquiv ℰ).toLinearMap
  have hπh_apply : ∀ w, πh w = (DirectSum.decompose ℰ w h : ⋀[R]^m (FreeBDFCarrier R g)) :=
    fun _ ↦ rfl
  have hz_eq : z = ∑ s ∈ ((b.exteriorPower m).repr z).support,
      ∑ p ∈ (DirectSum.decompose 𝒜 ((b.exteriorPower m).repr z s)).support,
        πh ((DirectSum.decompose 𝒜 ((b.exteriorPower m).repr z s) p : R) •
          b.exteriorPower m s) := by
    have hrepr : z = ∑ s ∈ ((b.exteriorPower m).repr z).support,
        ((b.exteriorPower m).repr z s) • b.exteriorPower m s := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
        ((b.exteriorPower m).linearCombination_repr z).symm
    have hexpand : z = ∑ s ∈ ((b.exteriorPower m).repr z).support,
        ∑ p ∈ (DirectSum.decompose 𝒜 ((b.exteriorPower m).repr z s)).support,
          (DirectSum.decompose 𝒜 ((b.exteriorPower m).repr z s) p : R) •
            b.exteriorPower m s := by
      conv_lhs => rw [hrepr]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 ((b.exteriorPower m).repr z s)]
      rw [Finset.sum_smul]
    have hproj := congrArg πh hexpand
    rw [hπh_apply, DirectSum.decompose_of_mem_same ℰ hz, map_sum] at hproj
    exact hproj.trans (Finset.sum_congr rfl fun s _ ↦ map_sum πh _ _)
  rw [hz_eq]
  refine Submodule.sum_mem _ fun s _ ↦ Submodule.sum_mem _ fun p hp ↦ ?_
  let cp : R := (DirectSum.decompose 𝒜 ((b.exteriorPower m).repr z s) p : R)
  have hcp_mem : cp ∈ 𝒜 p := (DirectSum.decompose 𝒜 ((b.exteriorPower m).repr z s) p).2
  have hdeg : cp • b.exteriorPower m s ∈ ℰ (p + ∑ i ∈ s.1, g i) :=
    SetLike.GradedSMul.smul_mem hcp_mem
      (basis_exteriorPower_mem_exteriorPowerPieces 𝒜 (freePieces 𝒜 g) b
        (freeBasis_mem_freePieces 𝒜 g) m s)
  by_cases heq : p + ∑ i ∈ s.1, g i = h
  · have hcp_ne : cp ≠ 0 :=
      fun h0 ↦ (DFinsupp.mem_support_iff.mp hp) (Subtype.ext h0)
    have hpQ : p ∈ imageMonoid 𝒜 := mem_imageMonoid_of_mem_piece_ne_zero 𝒜 hcp_mem hcp_ne
    have hsub : (s.1 : Set I) ⊆ {i : I | coneLE (imageMonoid 𝒜) (g i) h} :=
      subset_coneLE_of_add_sum_coneLE hr hpQ s.1 (heq ▸ coneLE_refl (imageMonoid 𝒜) h)
    rw [hπh_apply, DirectSum.decompose_of_mem_same ℰ (heq ▸ hdeg)]
    exact Submodule.smul_mem _ cp (Submodule.subset_span ⟨s, hsub, rfl⟩)
  · rw [hπh_apply, DirectSum.decompose_of_mem_ne ℰ hdeg heq]
    exact Submodule.zero_mem _

/-- The `Γ`-support of every term `(bdfKoszulComplex hr).X n` is contained in `imageMonoid 𝒜`. -/
theorem gradedSupport_bdfKoszulComplex_X_subset_imageMonoid {I : Type v} {r : I → R} {g : I → Γ}
    (hr : IsBDFElementFamily 𝒜 𝒜 r g) (n : ℕ) :
    gradedSupport ((bdfKoszulComplex hr).X n).piece ⊆ (imageMonoid 𝒜 : Set Γ) := by
  intro u hu
  by_contra huQ
  refine mem_gradedSupport_iff.mp hu ?_
  rw [bdfKoszulComplex_X, BDFModuleCat.exteriorPowerObj_piece, BDFModuleCat.freeObj_piece,
    exteriorPowerPieces_def, Submodule.span_eq_bot]
  rintro _ ⟨p, s, h, x, hs, hx, rfl, rfl⟩
  by_contra hne
  have hs0 : s ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hpQ : p ∈ imageMonoid 𝒜 := mem_imageMonoid_of_mem_piece_ne_zero 𝒜 hs hs0
  have hhQ : ∀ j : Fin n, h j ∈ imageMonoid 𝒜 := fun j ↦ by
    have hxj0 : x j ≠ 0 :=
      fun h0 ↦ hne (by rw [(exteriorPower.ιMulti R n).map_coord_zero j h0, smul_zero])
    have ⟨i, hxi⟩ : ∃ i : I, (x j i).val ≠ 0 := by
      by_contra hall; push Not at hall
      exact hxj0 (DFinsupp.ext fun i ↦ GradedShift.ext (hall i))
    have hsubQ : h j - g i ∈ imageMonoid 𝒜 :=
      mem_imageMonoid_of_mem_piece_ne_zero 𝒜 ((mem_freePieces_iff 𝒜 g).mp (hx j) i) hxi
    have hgQ : g i ∈ imageMonoid 𝒜 :=
      mem_imageMonoid_of_mem_piece_ne_zero 𝒜 (hr.mem_piece i) (hr.ne_zero i)
    simpa [sub_add_cancel] using (imageMonoid 𝒜).add_mem hsubQ hgQ
  exact huQ ((imageMonoid 𝒜).add_mem hpQ ((imageMonoid 𝒜).sum_mem fun j _ ↦ hhQ j))

/-- Pigeonhole vanishing: if `{i : I | g_i ≤_Q u}.ncard < m`, then for every `h ≤_Q u`, the
degree-`h` piece `((bdfKoszulComplex hr).X m).piece h` vanishes. -/
theorem bdfKoszulComplex_X_piece_eq_bot_of_ncard_lt {I : Type v} {r : I → R} {g : I → Γ}
    (hr : IsBDFElementFamily 𝒜 𝒜 r g) {u : Γ} {m : ℕ}
    (hm : {i : I | coneLE (imageMonoid 𝒜) (g i) u}.ncard < m) {h : Γ}
    (hhu : coneLE (imageMonoid 𝒜) h u) : ((bdfKoszulComplex hr).X m).piece h = ⊥ := by
  let _ : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  rw [Submodule.eq_bot_iff]
  intro z hz
  let z' : ⋀[R]^m (FreeBDFCarrier R g) := z
  have hz_span := mem_span_exteriorPower_basis_coneLE hr m (z := z') hz
  have hempty : {s : Set.powersetCard I m |
      (s.1 : Set I) ⊆ {i : I | coneLE (imageMonoid 𝒜) (g i) h}} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ ?_
    have hsub_u : (s.1 : Set I) ⊆ {i : I | coneLE (imageMonoid 𝒜) (g i) u} :=
      fun i hi ↦ coneLE_trans (imageMonoid 𝒜) (hs hi) hhu
    have hle := Set.ncard_le_ncard hsub_u (finite_coneLE_of_isBDFElementFamily hr u)
    rw [Set.ncard_coe_finset, s.2] at hle
    exact Nat.not_lt.mpr hle hm
  rw [hempty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hz_span
  exact hz_span

/-- The BDF Koszul complex `bdfKoszulComplex hr` of any BDF element family `hr` is `Γ`-finite. -/
theorem isGammaFiniteComplex_bdfKoszulComplex {I : Type v} {r : I → R} {g : I → Γ}
    (hr : IsBDFElementFamily 𝒜 𝒜 r g) : IsGammaFiniteComplex (bdfKoszulComplex hr) := by
  have hsub : (⋃ n : ℕ, gradedSupport ((bdfKoszulComplex hr).X n).piece) ⊆
      (imageMonoid 𝒜 : Set Γ) :=
    Set.iUnion_subset (gradedSupport_bdfKoszulComplex_X_subset_imageMonoid hr)
  refine ⟨(isConeFinitelyBoundedBelow_coe (imageMonoid 𝒜)).mono hsub,
    (IsPDCFAlgebra.downwardFinite_imageMonoid (𝒜 := 𝒜)).mono hsub, fun u ↦ ?_⟩
  refine ⟨{i : I | coneLE (imageMonoid 𝒜) (g i) u}.ncard + 1, fun m hm ↦ ?_⟩
  exact bdfKoszulComplex_X_piece_eq_bot_of_ncard_lt hr (by omega)
    (coneLE_refl (imageMonoid 𝒜) u)

/-- The canonical-universe BDF Koszul complex `canonicalKoszulComplex hr` is `Γ`-finite. -/
theorem isGammaFiniteComplex_canonicalKoszulComplex {I : Type} {r : I → R} {g : I → Γ}
    (hr : IsBDFElementFamily 𝒜 𝒜 r g) : IsGammaFiniteComplex (canonicalKoszulComplex hr) :=
  (isGammaFiniteComplex_bdfKoszulComplex hr).uliftObj.of_iso
    fun n ↦ (canonicalKoszulComplexXIso hr n).symm

end PDCFGammaFinite

end GammaFiniteness

/-! ### Homogeneous Regular Families, Exactness of the Koszul Complex, and Cox Polynomial Rings -/

section RegularSequencesAndResolutions

/-- An `ℕ`-indexed sequence `r : ℕ → R` is regular on `R` if `(r_0, r_1, …) ≠ ⊤` and each `r n` is
regular (`IsSMulRegular`) on `R ⧸ (r_0, …, r_{n - 1})`. -/
def IsRegularNatSeq (R : Type*) [CommRing R] (r : ℕ → R) : Prop :=
  Ideal.span (Set.range r) ≠ ⊤ ∧
    ∀ n : ℕ, IsSMulRegular (R ⧸ Ideal.span (r '' {i : ℕ | i < n})) (r n)

theorem isRegularNatSeq_def (R : Type*) [CommRing R] (r : ℕ → R) :
    IsRegularNatSeq R r = (Ideal.span (Set.range r) ≠ ⊤ ∧
      ∀ n : ℕ, IsSMulRegular (R ⧸ Ideal.span (r '' {i : ℕ | i < n})) (r n)) := by rfl

@[simp] theorem isRegularNatSeq_iff {R : Type*} [CommRing R] {r : ℕ → R} :
    IsRegularNatSeq R r ↔ Ideal.span (Set.range r) ≠ ⊤ ∧
      ∀ n : ℕ, IsSMulRegular (R ⧸ Ideal.span (r '' {i : ℕ | i < n})) (r n) := by exact Iff.rfl

/-- A family `r : I → R` with degree assignment `g : I → Γ` indexed by a linearly ordered type `I`
is a homogeneous regular family over `𝒜` if `{j : I | j < i}` is finite for all `i`, each `r i`
lies in `𝒜 (g i)`, `Ideal.span (Set.range r) ≠ ⊤`, and each `r i` is regular on
`R ⧸ Ideal.span {r j | j < i}`. -/
def IsHomogeneousRegularFamily {k Γ R : Type*} [CommRing k] [CommRing R]
    [Algebra k R] (𝒜 : Γ → Submodule k R) {I : Type*} [LinearOrder I] (r : I → R)
    (g : I → Γ) : Prop :=
  (∀ i : I, {j : I | j < i}.Finite) ∧ (∀ i : I, r i ∈ 𝒜 (g i)) ∧
    Ideal.span (Set.range r) ≠ ⊤ ∧
    ∀ i : I, IsSMulRegular (R ⧸ Ideal.span (r '' {j : I | j < i})) (r i)

theorem isHomogeneousRegularFamily_def {k Γ R : Type*} [CommRing k] [CommRing R]
    [Algebra k R] (𝒜 : Γ → Submodule k R) {I : Type*} [LinearOrder I] (r : I → R) (g : I → Γ) :
    IsHomogeneousRegularFamily 𝒜 r g =
      ((∀ i : I, {j : I | j < i}.Finite) ∧ (∀ i : I, r i ∈ 𝒜 (g i)) ∧
        Ideal.span (Set.range r) ≠ ⊤ ∧
        ∀ i : I, IsSMulRegular (R ⧸ Ideal.span (r '' {j : I | j < i})) (r i)) := by rfl

@[simp] theorem isHomogeneousRegularFamily_iff {k Γ R : Type*} [CommRing k]
    [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} {I : Type*} [LinearOrder I]
    {r : I → R} {g : I → Γ} :
    IsHomogeneousRegularFamily 𝒜 r g ↔
      (∀ i : I, {j : I | j < i}.Finite) ∧ (∀ i : I, r i ∈ 𝒜 (g i)) ∧
        Ideal.span (Set.range r) ≠ ⊤ ∧
        ∀ i : I, IsSMulRegular (R ⧸ Ideal.span (r '' {j : I | j < i})) (r i) := by exact Iff.rfl

/-- For `I = ℕ`, `IsHomogeneousRegularFamily 𝒜 r g` is equivalent to `(∀ n, r n ∈ 𝒜 (g n))` and
`IsRegularNatSeq R r`. -/
theorem isHomogeneousRegularFamily_nat_iff {k Γ R : Type*} [CommRing k]
    [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} {r : ℕ → R} {g : ℕ → Γ} :
    IsHomogeneousRegularFamily 𝒜 r g ↔ (∀ n : ℕ, r n ∈ 𝒜 (g n)) ∧ IsRegularNatSeq R r := by
  rw [isHomogeneousRegularFamily_iff, isRegularNatSeq_iff]
  refine ⟨fun ⟨_, hmem, hne, hreg⟩ ↦ ⟨hmem, hne, hreg⟩, fun ⟨hmem, hne, hreg⟩ ↦ ⟨?_, hmem, hne,
    hreg⟩⟩
  intro n
  exact (Finset.finite_toSet (Finset.range n)).subset fun j hj ↦ Finset.mem_range.mpr hj

private theorem notMem_span_lt_of_isSMulRegular {R I : Type*} [CommRing R] [Preorder I]
    {r : I → R} (hne_top : Ideal.span (Set.range r) ≠ ⊤) {i : I}
    (hreg : IsSMulRegular (R ⧸ Ideal.span (r '' {j : I | j < i})) (r i)) :
    r i ∉ Ideal.span (r '' {j : I | j < i}) := by
  intro hmem
  let J := Ideal.span (r '' {j : I | j < i})
  have hJ_ne_top : J ≠ ⊤ :=
    ne_top_of_le_ne_top hne_top (Ideal.span_mono (Set.image_subset_range r _))
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ_ne_top
  have hsmul : r i • (1 : R ⧸ J) = r i • (0 : R ⧸ J) := by
    rw [smul_zero, Algebra.smul_def, mul_one]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  exact one_ne_zero (hreg hsmul)

section PDCFRegular

universe v uk uΓ uR
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
  [IsPDCFAlgebra 𝒜]

/-- Over a PDCF `Γ`-graded `k`-algebra `R`, every homogeneous regular family
`IsHomogeneousRegularFamily 𝒜 r g` automatically forms a BDF element family
`IsBDFElementFamily 𝒜 𝒜 r g`. -/
theorem isBDFElementFamily_of_isHomogeneousRegularFamily {I : Type v} [LinearOrder I]
    {r : I → R} {g : I → Γ} (hreg : IsHomogeneousRegularFamily 𝒜 r g) :
    IsBDFElementFamily 𝒜 𝒜 r g := by
  rcases isHomogeneousRegularFamily_iff.mp hreg with ⟨_, hmem, hne_top, hsmul⟩
  have hne_zero : ∀ i : I, r i ≠ 0 := fun i hr0 ↦
    notMem_span_lt_of_isSMulRegular hne_top (hsmul i) (hr0 ▸ Submodule.zero_mem _)
  have hrange_Q : Set.range g ⊆ (imageMonoid 𝒜 : Set Γ) := by
    rintro _ ⟨i, rfl⟩
    exact mem_imageMonoid_of_mem_piece_ne_zero 𝒜 (hmem i) (hne_zero i)
  refine ⟨hne_zero, hmem,
    (IsPDCFAlgebra.downwardFinite_imageMonoid (𝒜 := 𝒜)).mono hrange_Q,
    (isConeFinitelyBoundedBelow_coe (imageMonoid 𝒜)).mono hrange_Q, fun u ↦ ?_⟩
  classical
  let v : {i : I // g i = u} → 𝒜 u := fun s ↦ ⟨r s.1, by obtain ⟨i, rfl⟩ := s; exact hmem i⟩
  have hli : LinearIndependent k v := by
    rw [linearIndependent_iff]
    intro c hc
    by_contra hc_ne
    obtain ⟨s₀, hs₀⟩ := Finsupp.support_nonempty_iff.mpr hc_ne
    let smax : {i : I // g i = u} := c.support.max' ⟨s₀, hs₀⟩
    have hsmax_mem : smax ∈ c.support := Finset.max'_mem c.support ⟨s₀, hs₀⟩
    have hcsmax : c smax ≠ 0 := Finsupp.mem_support_iff.mp hsmax_mem
    have hsum_R : ∑ s ∈ c.support, c s • r s.1 = 0 := by
      have hval := congrArg Subtype.val hc
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hval
      simpa using hval
    rw [← Finset.add_sum_erase _ _ hsmax_mem] at hsum_R
    have hrmax : r smax.1 = -(c smax)⁻¹ • ∑ s ∈ c.support.erase smax, c s • r s.1 := by
      rw [← inv_smul_smul₀ hcsmax (r smax.1), eq_neg_of_add_eq_zero_left hsum_R, smul_neg,
        neg_smul]
    have hmem_span : r smax.1 ∈ Ideal.span (r '' {j : I | j < smax.1}) := by
      rw [hrmax, neg_smul, Finset.smul_sum]
      refine neg_mem (Submodule.sum_mem _ fun s hs ↦ ?_)
      have hslt : s.1 < smax.1 := by
        have hle : s ≤ smax := Finset.le_max' c.support s (Finset.mem_of_mem_erase hs)
        exact lt_of_le_of_ne hle (fun h ↦ Finset.ne_of_mem_erase hs (Subtype.ext h))
      rw [smul_smul, Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨s.1, hslt, rfl⟩)
    exact notMem_span_lt_of_isSMulRegular hne_top (hsmul smax.1) hmem_span
  have : Module.Finite k (𝒜 u) := isFiniteDimGraded_iff.mp IsPDCFAlgebra.finiteDimGraded u
  have : Finite {i : I // g i = u} := hli.finite
  exact Set.finite_coe_iff.mp inferInstance

private theorem isWeaklyRegular_ofFn_orderIsoOfFin {I : Type v} [LinearOrder I] {r : I → R}
    (hsmul : ∀ i : I, IsSMulRegular (R ⧸ Ideal.span (r '' {j : I | j < i})) (r i))
    (S : Finset I) (hdown : ∀ i ∈ S, ∀ j : I, j < i → j ∈ S) :
    RingTheory.Sequence.IsWeaklyRegular R
      (List.ofFn fun a : Fin S.card ↦ r (S.orderIsoOfFin rfl a).1) := by
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let x : Fin S.card → R := fun a ↦ r (e a).1
  rw [RingTheory.Sequence.isWeaklyRegular_iff_Fin]
  intro b
  let b' : Fin S.card := b.cast (List.length_ofFn (f := x))
  have hget : (List.ofFn x)[b] = r (e b').1 := List.getElem_ofFn _
  have htake : Ideal.ofList ((List.ofFn x).take b) =
      Ideal.span (r '' {j : I | j < (e b').1}) := by
    rw [Ideal.ofList]
    congr 1; ext y
    simp only [Set.mem_ofPred_eq, List.mem_take_iff_getElem, List.length_ofFn, List.getElem_ofFn,
      Set.mem_image]
    constructor
    · rintro ⟨n, hn, rfl⟩
      have hnS : n < S.card := Nat.lt_of_lt_of_le hn (Nat.min_le_right _ _)
      let a : Fin S.card := ⟨n, hnS⟩
      have hab : a < b' := Nat.lt_of_lt_of_le hn (Nat.min_le_left _ _)
      exact ⟨(e a).1, e.lt_iff_lt.mpr hab, rfl⟩
    · rintro ⟨j, hjlt, rfl⟩
      have hjS : j ∈ S := hdown (e b').1 (e b').2 j hjlt
      let a : Fin S.card := e.symm ⟨j, hjS⟩
      have hea : (e a).1 = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hjS⟩)
      have hab : (a : ℕ) < (b : ℕ) := by
        have hlt : a < b' := e.lt_iff_lt.mp (by rw [e.apply_symm_apply]; exact hjlt)
        exact hlt
      exact ⟨a, Nat.lt_min.mpr ⟨hab, a.2⟩, by simp [x, hea]⟩
  rw [hget, htake, Ideal.smul_eq_mul, Ideal.mul_top]
  exact hsmul (e b').1

/-- For any `IsHomogeneousRegularFamily 𝒜 r g`, the Koszul differentials of `koszulDual R g r` are
exact in every positive degree. -/
theorem exact_koszulDifferential_of_isHomogeneousRegularFamily {I : Type v} [LinearOrder I]
    {r : I → R} {g : I → Γ} (hreg : IsHomogeneousRegularFamily 𝒜 r g) (n : ℕ) :
    Function.Exact (TauCeti.koszulDifferential (koszulDual R g r) (n + 1))
      (TauCeti.koszulDifferential (koszulDual R g r) n) := by
  classical
  let hr := isBDFElementFamily_of_isHomogeneousRegularFamily hreg
  rcases isHomogeneousRegularFamily_iff.mp hreg with ⟨hfin_lt, _, _, hsmul⟩
  let φ := koszulDual R g r
  let d := TauCeti.koszulDifferential φ
  let ℰ := fun m ↦ exteriorPowerPieces 𝒜 (freePieces 𝒜 g) m
  refine LinearMap.exact_of_comp_of_mem_range
    (TauCeti.koszulDifferential_comp_koszulDifferential φ n) fun z hz ↦ ?_
  have hd_hom : TauCeti.LinearMap.IsHomogeneous (d n) (ℰ (n + 1)) (ℰ n) 0 :=
    isHomogeneous_koszulDifferential 𝒜 (isHomogeneous_koszulDual hr.mem_piece) n
  have hz_sum : z = ∑ u ∈ (DirectSum.decompose (ℰ (n + 1)) z).support,
      (DirectSum.decompose (ℰ (n + 1)) z u : ⋀[R]^(n + 1) (FreeBDFCarrier R g)) :=
    (DirectSum.sum_support_decompose (ℰ (n + 1)) z).symm
  rw [hz_sum]
  refine Submodule.sum_mem _ fun u _ ↦ ?_
  let xu : ⋀[R]^(n + 1) (FreeBDFCarrier R g) := (DirectSum.decompose (ℰ (n + 1)) z u : _)
  have hxu_mem : xu ∈ ℰ (n + 1) u := (DirectSum.decompose (ℰ (n + 1)) z u).2
  have hdxu : d n xu = 0 := by
    change d n (DirectSum.decompose (ℰ (n + 1)) z u : _) = 0
    rw [← decompose_apply_of_isHomogeneous_zero hd_hom z u, hz, DirectSum.decompose_zero,
      DirectSum.zero_apply, ZeroMemClass.coe_zero]
  let Tset : Set I := {i : I | coneLE (imageMonoid 𝒜) (g i) u}
  have hT_fin : Tset.Finite := finite_coneLE_of_isBDFElementFamily hr u
  have hS_fin : {j : I | ∃ i ∈ Tset, j ≤ i}.Finite :=
    (hT_fin.biUnion fun i _ ↦ (hfin_lt i).insert i).subset fun j ⟨i, hiT, hji⟩ ↦
      Set.mem_biUnion hiT (lt_or_eq_of_le hji |>.elim Or.inr Or.inl)
  let S : Finset I := hS_fin.toFinset
  have hS_down : ∀ i ∈ S, ∀ j : I, j < i → j ∈ S := fun i hi j hji ↦ by
    obtain ⟨i₀, hi₀, hle⟩ := hS_fin.mem_toFinset.mp hi
    exact hS_fin.mem_toFinset.mpr ⟨i₀, hi₀, hji.le.trans hle⟩
  let m : ℕ := S.card
  let e : Fin m ≃o S := S.orderIsoOfFin rfl
  let r' : Fin m → R := fun a ↦ r (e a).1
  have hweak := isWeaklyRegular_ofFn_orderIsoOfFin hsmul S hS_down
  have hex_fin :
      Function.Exact (TauCeti.koszulDifferential (Fintype.linearCombination R r') (n + 1))
        (TauCeti.koszulDifferential (Fintype.linearCombination R r') n) :=
    (TauCeti.koszulComplex.exactAt_succ_iff _ n).mp
      (TauCeti.koszulComplex.exactAt_of_isWeaklyRegular r' hweak n)
  let b := freeBasis R g
  let ιS : (Fin m → R) →ₗ[R] FreeBDFCarrier R g :=
    (Pi.basisFun R (Fin m)).constr R fun a : Fin m ↦ b (e a).1
  let πS : FreeBDFCarrier R g →ₗ[R] (Fin m → R) :=
    LinearMap.pi fun a : Fin m ↦ b.coord (e a).1
  have hπ_ι : πS ∘ₗ ιS = LinearMap.id := (Pi.basisFun R (Fin m)).ext fun a ↦ funext fun a' ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, πS, ιS, LinearMap.pi_apply,
      Module.Basis.coord_apply, Pi.basisFun_apply]
    by_cases ha : a = a'
    · subst ha; simp
    · have hval_ne : (e a).1 ≠ (e a').1 := fun h ↦ ha (e.injective (Subtype.ext h))
      simp [Finsupp.single_eq_of_ne hval_ne.symm, Pi.single_eq_of_ne' ha]
  have hφ_ι : φ ∘ₗ ιS = Fintype.linearCombination R r' :=
    (Pi.basisFun R (Fin m)).ext fun a ↦ by
      simp [φ, ιS, r', b, Fintype.linearCombination_apply, Pi.basisFun_apply, Pi.single_apply]
  have hxu_range : xu ∈ LinearMap.range (exteriorPower.map (n + 1) ιS) := by
    refine Submodule.span_le.mpr ?_ (mem_span_exteriorPower_basis_coneLE hr (n + 1) hxu_mem)
    rintro _ ⟨s, hsT, rfl⟩
    let emb := Set.powersetCard.ofFinEmbEquiv.symm s
    have hemb_S : ∀ k : Fin (n + 1), emb k ∈ S := fun k ↦
      hS_fin.mem_toFinset.mpr ⟨emb k,
        hsT ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨k, rfl⟩), le_rfl⟩
    let v : Fin (n + 1) → (Fin m → R) :=
      fun k ↦ Pi.basisFun R (Fin m) (e.symm ⟨emb k, hemb_S k⟩)
    refine ⟨exteriorPower.ιMulti R (n + 1) v, ?_⟩
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    congr 1; ext k
    simp [v, ιS, b, emb]
  obtain ⟨y, hy⟩ := hxu_range
  have hdy : TauCeti.koszulDifferential (Fintype.linearCombination R r') n y = 0 := by
    apply exteriorPower.map_injective πS hπ_ι
    rw [map_zero, ← LinearMap.comp_apply,
      ← TauCeti.koszulDifferential_comp_map (Fintype.linearCombination R r') hφ_ι n,
      LinearMap.comp_apply, hy]
    exact hdxu
  obtain ⟨w, hw⟩ := (hex_fin y).mp hdy
  refine ⟨exteriorPower.map (n + 2) ιS w, ?_⟩
  have hcomm := LinearMap.congr_fun
    (TauCeti.koszulDifferential_comp_map (Fintype.linearCombination R r') hφ_ι (n + 1)) w
  simpa only [LinearMap.comp_apply, hw, hy] using hcomm

/-- Every positive homology object of `bdfKoszulComplex` vanishes for a homogeneous regular
family. -/
theorem exactAt_bdfKoszulComplex_of_isHomogeneousRegularFamily {I : Type v} [LinearOrder I]
    {r : I → R} {g : I → Γ} (hreg : IsHomogeneousRegularFamily 𝒜 r g) (n : ℕ) :
    (bdfKoszulComplex (isBDFElementFamily_of_isHomogeneousRegularFamily hreg)).ExactAt (n + 1) := by
  let C := bdfKoszulComplex (isBDFElementFamily_of_isHomogeneousRegularFamily hreg)
  rw [C.exactAt_iff' (n + 2) (n + 1) n (ChainComplex.prev ℕ (n + 1)) (ChainComplex.next_nat_succ n)]
  refine (BDFModuleCat.exact_iff _).mpr ?_
  dsimp only [C, HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', ShortComplex.mk]
  rw [hom_bdfKoszulComplex_d, hom_bdfKoszulComplex_d]
  exact exact_koszulDifferential_of_isHomogeneousRegularFamily hreg n

omit [IsPDCFAlgebra 𝒜] in
/-- Every family `r : I → R` with `r i ∈ 𝒜 (g i)` spans a graded submodule of `R`. -/
theorem isGradedSubmodule_ideal_span_range {I : Type*} {r : I → R} {g : I → Γ}
    (hmem : ∀ i : I, r i ∈ 𝒜 (g i)) : IsGradedSubmodule 𝒜 (Ideal.span (Set.range r)) :=
  (isGradedSubmodule_ideal_iff 𝒜 _).mpr <|
    Ideal.homogeneous_span 𝒜 (Set.range r) <| by rintro _ ⟨i, rfl⟩; exact ⟨g i, hmem i⟩

omit [IsPDCFAlgebra 𝒜] in
/-- Graded submodule property of `Ideal.span (Set.range r) • ⊤` inside any `M : BDFModuleCat 𝒜`. -/
theorem isGradedSubmodule_span_smul_top (M : BDFModuleCat.{v} 𝒜) {I : Type*} {r : I → R}
    {g : I → Γ} (hmem : ∀ i : I, r i ∈ 𝒜 (g i)) :
    IsGradedSubmodule M.piece (Ideal.span (Set.range r) • (⊤ : Submodule R M)) :=
  isGradedSubmodule_ideal_smul_top 𝒜 M.piece
    ((isGradedSubmodule_ideal_iff 𝒜 _).mp (isGradedSubmodule_ideal_span_range hmem))

private theorem mem_ideal_smul_top_ulift_iff.{w} (J : Ideal R) (u : ULift.{w} R) :
    u ∈ J • (⊤ : Submodule R (ULift.{w} R)) ↔ u.down ∈ J := by
  constructor
  · intro hu
    refine Submodule.smul_induction_on hu (fun s hs x _ ↦ ?_) (fun _ _ ha hb ↦ add_mem ha hb)
    have hmul : (s • x).down = s * x.down := rfl
    rw [hmul]
    exact J.mul_mem_right x.down hs
  · intro hu
    have heq : u = u.down • ULift.up (1 : R) := ULift.ext (mul_one u.down).symm
    rw [heq]
    exact Submodule.smul_mem_smul hu Submodule.mem_top

/-- BDF free resolution in `BDFModuleCat.{max uR v} 𝒜` of the universe-lifted quotient
`R ⧸ Ideal.span (Set.range r)` associated to any `IsHomogeneousRegularFamily 𝒜 r g`. -/
noncomputable def koszulFreeResolutionOfRegular {I : Type v} [LinearOrder I] {r : I → R}
    {g : I → Γ} (hreg : IsHomogeneousRegularFamily 𝒜 r g) :
    BDFFreeResolution
      (BDFModuleCat.quotientObj (BDFModuleCat.uliftObj.{v, uR} (BDFModuleCat.regular 𝒜))
        (Ideal.span (Set.range r) • ⊤)
        (isGradedSubmodule_span_smul_top _ (isHomogeneousRegularFamily_iff.mp hreg).2.1)) := by
  let hr := isBDFElementFamily_of_isHomogeneousRegularFamily hreg
  let J : Ideal R := Ideal.span (Set.range r)
  let Ureg := BDFModuleCat.uliftObj.{v, uR} (BDFModuleCat.regular 𝒜)
  let N : Submodule R Ureg := J • ⊤
  let hN := isGradedSubmodule_span_smul_top Ureg hr.mem_piece
  let uSymm : R ≃ₗ[R] Ureg := (ULift.moduleEquiv.{uR, uR, v} (R := R) (M := R)).symm
  let augLin : ⋀[R]^0 (FreeBDFCarrier R g) →ₗ[R] Ureg ⧸ N :=
    N.mkQ ∘ₗ uSymm.toLinearMap ∘ₗ (exteriorPower.zeroEquiv R (FreeBDFCarrier R g)).toLinearMap
  have haug_hom : TauCeti.LinearMap.IsHomogeneous augLin
      (BDFModuleCat.exteriorPowerObj (koszulFreeObj hr) 0).piece
      (BDFModuleCat.quotientObj Ureg N hN).piece 0 :=
    isHomogeneous_zero_iff.mpr fun w z hz ↦ mk_mem_quotientPieces Ureg.piece N hN
      ((mem_uliftPieces_iff 𝒜).mpr
        ((isHomogeneous_zero_iff.mp (isHomogeneous_exteriorPower_zeroEquiv 𝒜 (freePieces 𝒜 g)))
          w z hz))
  let aug : BDFModuleCat.exteriorPowerObj (koszulFreeObj hr) 0 ⟶
      BDFModuleCat.quotientObj Ureg N hN := BDFModuleCat.ofHom augLin haug_hom
  refine
    { complex := bdfKoszulComplex hr
      aug := aug
      isFree := isFreeBDF_bdfKoszulComplex_X hr
      surjective_aug := by
        dsimp only [aug]
        exact (Submodule.mkQ_surjective N).comp
          (uSymm.surjective.comp (exteriorPower.zeroEquiv R _).surjective)
      exact_zero := LinearMap.exact_iff.mpr ?_
      exact_succ := fun n ↦ by
        rw [hom_bdfKoszulComplex_d, hom_bdfKoszulComplex_d]
        exact exact_koszulDifferential_of_isHomogeneousRegularFamily hreg n }
  ext z
  dsimp only [aug]
  let z' : ⋀[R]^0 (FreeBDFCarrier R g) := z
  change z' ∈ augLin.ker ↔ z' ∈ ((bdfKoszulComplex hr).d 1 0).hom.range
  rw [LinearMap.mem_ker, hom_bdfKoszulComplex_d]
  change N.mkQ (uSymm (exteriorPower.zeroEquiv R (FreeBDFCarrier R g) z')) = 0 ↔
    z' ∈ LinearMap.range (TauCeti.koszulDifferential (koszulDual R g r) 0)
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_ideal_smul_top_ulift_iff]
  change exteriorPower.zeroEquiv R (FreeBDFCarrier R g) z' ∈ Ideal.span (Set.range r) ↔ _
  rw [← range_koszulDual R g r,
    ← TauCeti.map_zeroEquiv_range_koszulDifferential_zero (koszulDual R g r)]
  exact ⟨fun ⟨y, hy, hyz⟩ ↦ (exteriorPower.zeroEquiv R _).injective hyz ▸ hy,
    fun hz ↦ ⟨z', hz, rfl⟩⟩

/-- Canonical-universe BDF free resolution in `CanonicalBDFModuleCat 𝒜` of
`BDFModuleCat.quotientObj (BDFModuleCat.regularObj 𝒜) (Ideal.span (Set.range r) • ⊤) ...`
constructed from `canonicalKoszulComplex` for any `IsHomogeneousRegularFamily` indexed in `Type`. -/
noncomputable def canonicalKoszulFreeResolutionOfRegular {I : Type} [LinearOrder I] {r : I → R}
    {g : I → Γ} (hreg : IsHomogeneousRegularFamily 𝒜 r g) :
    BDFFreeResolution
      (BDFModuleCat.quotientObj (BDFModuleCat.regularObj 𝒜)
        (Ideal.span (Set.range r) • ⊤)
        (isGradedSubmodule_span_smul_top _ (isHomogeneousRegularFamily_iff.mp hreg).2.1)) := by
  let hr := isBDFElementFamily_of_isHomogeneousRegularFamily hreg
  let J : Ideal R := Ideal.span (Set.range r)
  let N : Submodule R (BDFModuleCat.regularObj 𝒜) := J • ⊤
  let hN := isGradedSubmodule_span_smul_top (BDFModuleCat.regularObj 𝒜) hr.mem_piece
  let F := canonicalKoszulFreeObj hr
  let aug : BDFModuleCat.exteriorPowerObj F 0 ⟶
      BDFModuleCat.quotientObj (BDFModuleCat.regularObj 𝒜) N hN :=
    (BDFModuleCat.exteriorPowerZeroIso F).hom ≫
      BDFModuleCat.mkQHom (BDFModuleCat.regularObj 𝒜) N hN
  let eF : (F : Type (max uk uΓ uR)) ≃ₗ[R] FreeBDFCarrier R g := ULift.moduleEquiv
  have hcomp_dual : canonicalKoszulDual.{uk} R g r ∘ₗ eF.symm.toLinearMap = koszulDual R g r :=
    LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      change (koszulDual R g r) (eF (eF.symm x)) = koszulDual R g r x
      rw [eF.apply_symm_apply]
  refine
    { complex := canonicalKoszulComplex hr
      aug := aug
      isFree := isFreeBDF_canonicalKoszulComplex_X hr
      surjective_aug := by
        dsimp only [aug]
        rw [BDFModuleCat.hom_comp, BDFModuleCat.hom_exteriorPowerZeroIso_hom,
          BDFModuleCat.hom_mkQHom]
        exact (Submodule.mkQ_surjective N).comp
          ((ULift.moduleEquiv (R := R)).symm.surjective.comp
            (exteriorPower.zeroEquiv R F).surjective)
      exact_zero := LinearMap.exact_iff.mpr ?_
      exact_succ := fun n ↦ ?_ }
  · ext z
    dsimp only [aug]
    rw [LinearMap.mem_ker, BDFModuleCat.hom_comp, BDFModuleCat.hom_exteriorPowerZeroIso_hom,
      BDFModuleCat.hom_mkQHom, hom_canonicalKoszulComplex_d]
    let z' : ⋀[R]^0 F := z
    change N.mkQ ((ULift.moduleEquiv (R := R)).symm (exteriorPower.zeroEquiv R F z')) = 0 ↔
      z' ∈ LinearMap.range (TauCeti.koszulDifferential (canonicalKoszulDual.{uk} R g r) 0)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_ideal_smul_top_ulift_iff]
    change exteriorPower.zeroEquiv R F z' ∈ J ↔ _
    have hrange_can : LinearMap.range (canonicalKoszulDual.{uk} R g r) = J := by
      rw [canonicalKoszulDual_def, LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.mpr ULift.moduleEquiv.surjective), range_koszulDual]
    rw [← hrange_can,
      ← TauCeti.map_zeroEquiv_range_koszulDifferential_zero (canonicalKoszulDual.{uk} R g r)]
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ (exteriorPower.zeroEquiv R F).injective hyz ▸ hy,
      fun hz ↦ ⟨z', hz, rfl⟩⟩
  · rw [hom_canonicalKoszulComplex_d, hom_canonicalKoszulComplex_d]
    have hex := exact_koszulDifferential_of_isHomogeneousRegularFamily hreg n
    exact TauCeti.exact_koszulDifferential_of_retract eF.toLinearMap eF.symm.toLinearMap
      (LinearMap.ext eF.symm_apply_apply) hcomp_dual n hex

@[simp] theorem canonicalKoszulFreeResolutionOfRegular_complex {I : Type} [LinearOrder I]
    {r : I → R} {g : I → Γ} (hreg : IsHomogeneousRegularFamily 𝒜 r g) :
    (canonicalKoszulFreeResolutionOfRegular hreg).complex =
      canonicalKoszulComplex (isBDFElementFamily_of_isHomogeneousRegularFamily hreg) := by rfl

/-- Direct `R`-universe BDF free resolution in `BDFModuleCat.{uR} 𝒜` of
`BDFModuleCat.quotientObj (BDFModuleCat.regular 𝒜) (Ideal.span (Set.range r)) ...` for an
`ℕ`-indexed homogeneous regular sequence `r : ℕ → R`. -/
noncomputable def natKoszulFreeResolutionOfRegular {r : ℕ → R} {g : ℕ → Γ}
    (hmem : ∀ n : ℕ, r n ∈ 𝒜 (g n)) (hreg : IsRegularNatSeq R r) :
    BDFFreeResolution
      (BDFModuleCat.quotientObj (BDFModuleCat.regular 𝒜) (Ideal.span (Set.range r))
        (isGradedSubmodule_ideal_span_range hmem)) := by
  have hfam : IsHomogeneousRegularFamily 𝒜 r g :=
    isHomogeneousRegularFamily_nat_iff.mpr ⟨hmem, hreg⟩
  let hr := isBDFElementFamily_of_isHomogeneousRegularFamily hfam
  let J : Ideal R := Ideal.span (Set.range r)
  let hJ := isGradedSubmodule_ideal_span_range hmem
  let aug : BDFModuleCat.exteriorPowerObj (koszulFreeObj hr) 0 ⟶
      BDFModuleCat.quotientObj (BDFModuleCat.regular 𝒜) J hJ :=
    (BDFModuleCat.exteriorPowerZeroRegularIso (koszulFreeObj hr)).hom ≫
      BDFModuleCat.mkQHom (BDFModuleCat.regular 𝒜) J hJ
  refine
    { complex := natKoszulComplex hr
      aug := aug
      isFree := isFreeBDF_bdfKoszulComplex_X hr
      surjective_aug := by
        dsimp only [aug]
        rw [BDFModuleCat.hom_comp, BDFModuleCat.hom_exteriorPowerZeroRegularIso_hom,
          BDFModuleCat.hom_mkQHom]
        exact (Submodule.mkQ_surjective J).comp (exteriorPower.zeroEquiv R _).surjective
      exact_zero := LinearMap.exact_iff.mpr ?_
      exact_succ := fun n ↦ by
        rw [hom_bdfKoszulComplex_d, hom_bdfKoszulComplex_d]
        exact exact_koszulDifferential_of_isHomogeneousRegularFamily hfam n }
  ext z
  dsimp only [aug]
  rw [LinearMap.mem_ker, BDFModuleCat.hom_comp, BDFModuleCat.hom_exteriorPowerZeroRegularIso_hom,
    BDFModuleCat.hom_mkQHom, hom_bdfKoszulComplex_d]
  let z' : ⋀[R]^0 (FreeBDFCarrier R g) := z
  change J.mkQ (exteriorPower.zeroEquiv R (FreeBDFCarrier R g) z') = 0 ↔
    z' ∈ LinearMap.range (TauCeti.koszulDifferential (koszulDual R g r) 0)
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    show J = Ideal.span (Set.range r) from rfl, ← range_koszulDual R g r,
    ← TauCeti.map_zeroEquiv_range_koszulDifferential_zero (koszulDual R g r)]
  exact ⟨fun ⟨y, hy, hyz⟩ ↦ (exteriorPower.zeroEquiv R _).injective hyz ▸ hy,
    fun hz ↦ ⟨z', hz, rfl⟩⟩

@[simp] theorem natKoszulFreeResolutionOfRegular_complex {r : ℕ → R} {g : ℕ → Γ}
    (hmem : ∀ n : ℕ, r n ∈ 𝒜 (g n)) (hreg : IsRegularNatSeq R r) :
    (natKoszulFreeResolutionOfRegular hmem hreg).complex =
      natKoszulComplex
        (isBDFElementFamily_of_isHomogeneousRegularFamily
          (isHomogeneousRegularFamily_nat_iff.mpr ⟨hmem, hreg⟩)) := by rfl

/-- The underlying Koszul complex of `natKoszulFreeResolutionOfRegular` is `Γ`-finite. -/
theorem isGammaFiniteComplex_natKoszulFreeResolutionOfRegular {r : ℕ → R} {g : ℕ → Γ}
    (hmem : ∀ n : ℕ, r n ∈ 𝒜 (g n)) (hreg : IsRegularNatSeq R r) :
    IsGammaFiniteComplex (natKoszulFreeResolutionOfRegular hmem hreg).complex :=
  isGammaFiniteComplex_bdfKoszulComplex _

/-- When a homogeneous regular family `r : I → R` (`I : Type`) generates `maximalGradedIdeal 𝒜`,
composing the Koszul augmentation with `quotientMaximalGradedIdealLinearEquiv 𝒜` yields a
`Γ`-finite BDF free resolution of `BDFModuleCat.residueObj 𝒜` in `CanonicalBDFModuleCat 𝒜`. -/
noncomputable def koszulResidueFreeResolution {I : Type} [LinearOrder I] {r : I → R} {g : I → Γ}
    (hreg : IsHomogeneousRegularFamily 𝒜 r g)
    (hmax : Ideal.span (Set.range r) = maximalGradedIdeal 𝒜) :
    BDFFreeResolution (BDFModuleCat.residueObj 𝒜) := by
  let resQ := canonicalKoszulFreeResolutionOfRegular hreg
  let J : Ideal R := Ideal.span (Set.range r)
  let N : Submodule R (BDFModuleCat.regularObj 𝒜) := J • ⊤
  let hN := isGradedSubmodule_span_smul_top (BDFModuleCat.regularObj 𝒜)
    (isHomogeneousRegularFamily_iff.mp hreg).2.1
  let QObj := BDFModuleCat.quotientObj (BDFModuleCat.regularObj 𝒜) N hN
  let uEquiv : (BDFModuleCat.regularObj 𝒜 : Type (max uk uΓ uR)) ≃ₗ[R] R := ULift.moduleEquiv
  let qToRQuot : (BDFModuleCat.regularObj 𝒜 ⧸ N) →ₗ[R] R ⧸ maximalGradedIdeal 𝒜 :=
    Submodule.liftQ N ((maximalGradedIdeal 𝒜).mkQ ∘ₗ uEquiv.toLinearMap) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, ← hmax]
      exact (mem_ideal_smul_top_ulift_iff J x).mp hx
  let rQuotToQ : (R ⧸ maximalGradedIdeal 𝒜) →ₗ[R] BDFModuleCat.regularObj 𝒜 ⧸ N :=
    Submodule.liftQ (maximalGradedIdeal 𝒜) (N.mkQ ∘ₗ uEquiv.symm.toLinearMap) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, mem_ideal_smul_top_ulift_iff]
      rwa [← hmax] at hx
  let eQuot : (BDFModuleCat.regularObj 𝒜 ⧸ N) ≃ₗ[R] R ⧸ maximalGradedIdeal 𝒜 :=
    LinearEquiv.ofLinearMap qToRQuot rQuotToQ
      (Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ rfl)
      (Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ rfl)
  let eRes : QObj ≃ₗ[R] BDFModuleCat.residueObj 𝒜 :=
    (eQuot.trans (quotientMaximalGradedIdealLinearEquiv 𝒜)).trans
      (ULift.moduleEquiv (R := R)).symm
  have heRes : ∀ (w : Γ) (y : QObj), y ∈ QObj.piece w →
      eRes y ∈ (BDFModuleCat.residueObj 𝒜).piece w := by
    intro w y hy
    obtain ⟨x, hx, rfl⟩ := (mem_quotientPieces_iff _ N hN).mp hy
    have hxR : x.down ∈ 𝒜 w := (mem_uliftPieces_iff 𝒜).mp hx
    have hmk := mk_mem_quotientPieces 𝒜 (maximalGradedIdeal 𝒜)
      (isGradedSubmodule_maximalGradedIdeal 𝒜) hxR
    have hres := (isHomogeneous_zero_iff.mp
      (isHomogeneous_quotientMaximalGradedIdealLinearEquiv 𝒜)) w _ hmk
    exact (mem_uliftPieces_iff (residuePieces 𝒜)).mpr hres
  let isoRes : QObj ≅ BDFModuleCat.residueObj 𝒜 := BDFModuleCat.isoMk eRes heRes
  exact
    { complex := resQ.complex
      aug := resQ.aug ≫ isoRes.hom
      isFree := resQ.isFree
      surjective_aug := by
        rw [BDFModuleCat.hom_comp, BDFModuleCat.isoMk_hom_hom]
        exact eRes.surjective.comp resQ.surjective_aug
      exact_zero := LinearMap.exact_iff.mpr <| by
        rw [BDFModuleCat.hom_comp, BDFModuleCat.isoMk_hom_hom, LinearMap.ker_comp_of_ker_eq_bot _
          (LinearMap.ker_eq_bot.mpr eRes.injective)]
        exact resQ.exact_zero.linearMap_ker_eq
      exact_succ := resQ.exact_succ }

@[simp] theorem koszulResidueFreeResolution_complex {I : Type} [LinearOrder I] {r : I → R}
    {g : I → Γ} (hreg : IsHomogeneousRegularFamily 𝒜 r g)
    (hmax : Ideal.span (Set.range r) = maximalGradedIdeal 𝒜) :
    (koszulResidueFreeResolution hreg hmax).complex =
      canonicalKoszulComplex (isBDFElementFamily_of_isHomogeneousRegularFamily hreg) := by rfl

/-- The Koszul free resolution `koszulResidueFreeResolution hreg hmax` of `residueObj 𝒜` is
`Γ`-finite. -/
theorem isGammaFiniteComplex_koszulResidueFreeResolution {I : Type} [LinearOrder I] {r : I → R}
    {g : I → Γ} (hreg : IsHomogeneousRegularFamily 𝒜 r g)
    (hmax : Ideal.span (Set.range r) = maximalGradedIdeal 𝒜) :
    IsGammaFiniteComplex (koszulResidueFreeResolution hreg hmax).complex :=
  isGammaFiniteComplex_canonicalKoszulComplex _

end PDCFRegular

section RegularMaximalIdeal

universe uk uΓ uR
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R]

/-- Predicate asserting that the graded maximal ideal `maximalGradedIdeal 𝒜` of a PDCF `Γ`-graded
`k`-algebra `R` is generated by a homogeneous regular family. -/
def HasHomogeneousRegularMaximalIdeal (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] : Prop :=
  ∃ (I : Type) (inst : LinearOrder I) (r : I → R) (g : I → Γ),
    @IsHomogeneousRegularFamily _ _ _ _ _ _ 𝒜 I inst r g ∧
      Ideal.span (Set.range r) = maximalGradedIdeal 𝒜

theorem hasHomogeneousRegularMaximalIdeal_def (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] :
    HasHomogeneousRegularMaximalIdeal 𝒜 =
      ∃ (I : Type) (inst : LinearOrder I) (r : I → R) (g : I → Γ),
        @IsHomogeneousRegularFamily _ _ _ _ _ _ 𝒜 I inst r g ∧
          Ideal.span (Set.range r) = maximalGradedIdeal 𝒜 := by rfl

@[simp] theorem hasHomogeneousRegularMaximalIdeal_iff {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] :
    HasHomogeneousRegularMaximalIdeal 𝒜 ↔
      ∃ (I : Type) (inst : LinearOrder I) (r : I → R) (g : I → Γ),
        @IsHomogeneousRegularFamily _ _ _ _ _ _ 𝒜 I inst r g ∧
          Ideal.span (Set.range r) = maximalGradedIdeal 𝒜 := by exact Iff.rfl

/-- Construct `HasHomogeneousRegularMaximalIdeal 𝒜` from an `ℕ`-indexed homogeneous regular
sequence generating `maximalGradedIdeal 𝒜`. -/
theorem HasHomogeneousRegularMaximalIdeal.of_nat {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] {r : ℕ → R} {g : ℕ → Γ} (hmem : ∀ n : ℕ, r n ∈ 𝒜 (g n))
    (hreg : IsRegularNatSeq R r) (hmax : Ideal.span (Set.range r) = maximalGradedIdeal 𝒜) :
    HasHomogeneousRegularMaximalIdeal 𝒜 :=
  ⟨ℕ, inferInstance, r, g, isHomogeneousRegularFamily_nat_iff.mpr ⟨hmem, hreg⟩, hmax⟩

/-- Construct `HasHomogeneousRegularMaximalIdeal 𝒜` from a finite homogeneous regular sequence
`r : Fin m → R` generating `maximalGradedIdeal 𝒜`. -/
theorem HasHomogeneousRegularMaximalIdeal.of_fin {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] {m : ℕ} {r : Fin m → R} {g : Fin m → Γ}
    (hmem : ∀ a : Fin m, r a ∈ 𝒜 (g a))
    (hsmul : ∀ a : Fin m, IsSMulRegular (R ⧸ Ideal.span (r '' {b : Fin m | b < a})) (r a))
    (hmax : Ideal.span (Set.range r) = maximalGradedIdeal 𝒜) :
    HasHomogeneousRegularMaximalIdeal 𝒜 :=
  ⟨Fin m, inferInstance, r, g,
    ⟨fun _ ↦ Set.toFinite _, hmem, hmax ▸ (isMaximal_maximalGradedIdeal 𝒜).ne_top, hsmul⟩, hmax⟩

/-- Construct `HasHomogeneousRegularMaximalIdeal 𝒜` from a homogeneous regular family indexed by
`I : Type uI` in an arbitrary universe `uI`, via the strictly monotone embedding
`i ↦ {j : I | j < i}.ncard` into `ℕ`. -/
theorem HasHomogeneousRegularMaximalIdeal.of_general.{uI} {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] {I : Type uI} [LinearOrder I] {r : I → R} {g : I → Γ}
    (hreg : IsHomogeneousRegularFamily 𝒜 r g)
    (hmax : Ideal.span (Set.range r) = maximalGradedIdeal 𝒜) :
    HasHomogeneousRegularMaximalIdeal 𝒜 := by
  rcases isHomogeneousRegularFamily_iff.mp hreg with ⟨hfin_lt, hmem, hne_top, hsmul⟩
  let idx : I → ℕ := fun i ↦ {j : I | j < i}.ncard
  have hmono : StrictMono idx := fun a b hab ↦ by
    refine Set.ncard_lt_ncard ⟨fun j hj ↦ hj.trans hab, ?_⟩ (hfin_lt b)
    exact fun hall ↦ lt_irrefl a (hall hab)
  let I₀ : Type := Set.range idx
  let e : I ≃ I₀ := Equiv.ofInjective idx hmono.injective
  have he_val : ∀ i : I, (e i : ℕ) = idx i := fun _ ↦ rfl
  have he_lt : ∀ a b : I₀, a < b ↔ e.symm a < e.symm b := fun a b ↦ by
    rw [← hmono.lt_iff_lt, ← he_val, ← he_val, e.apply_symm_apply, e.apply_symm_apply]
    rfl
  refine ⟨I₀, inferInstance, r ∘ e.symm, g ∘ e.symm, ⟨?_, fun a ↦ hmem (e.symm a), ?_, ?_⟩, ?_⟩
  · intro a
    exact (Finset.finite_toSet (Finset.range a.1)).preimage Subtype.val_injective.injOn |>.subset
      fun b hb ↦ Finset.mem_range.mpr hb
  · rwa [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  · intro a
    have himg : (r ∘ e.symm) '' {b : I₀ | b < a} = r '' {j : I | j < e.symm a} := by
      ext y; simp only [Set.mem_image, Function.comp_apply, Set.mem_ofPred_eq, he_lt]
      exact ⟨fun ⟨b, hb, hy⟩ ↦ ⟨e.symm b, hb, hy⟩,
        fun ⟨j, hj, hy⟩ ↦ ⟨e j, by simpa using hj, by simpa using hy⟩⟩
    rw [himg]; exact hsmul (e.symm a)
  · simpa [Set.range_comp, Equiv.range_eq_univ, Set.image_univ] using hmax

/-- Whenever `HasHomogeneousRegularMaximalIdeal 𝒜` holds, `BDFModuleCat.residueObj 𝒜` admits a
`Γ`-finite BDF free resolution in `CanonicalBDFModuleCat 𝒜`. -/
theorem HasHomogeneousRegularMaximalIdeal.exists_gammaFinite_bdfFreeResolution_residueObj
    {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]
    (h : HasHomogeneousRegularMaximalIdeal 𝒜) :
    ∃ res : BDFFreeResolution (BDFModuleCat.residueObj 𝒜), IsGammaFiniteComplex res.complex := by
  obtain ⟨I, inst, r, g, hreg, hmax⟩ := h
  let _ : LinearOrder I := inst
  exact ⟨koszulResidueFreeResolution hreg hmax,
    isGammaFiniteComplex_koszulResidueFreeResolution hreg hmax⟩

end RegularMaximalIdeal

/-! #### Polynomial Variable Quotients, Cox Polynomial Rings, and the Trivial Field Grading -/

section PolynomialAndCoxExamples

/-- Quotienting `MvPolynomial σ k` by the ideal spanned by `{X v | v ∈ S}` yields the polynomial
ring `MvPolynomial {v : σ // v ∉ S} k` in the complementary variables. -/
noncomputable def mvPolynomialQuotientSpanXAlgEquiv (k : Type*) [CommRing k] {σ : Type*}
    (S : Set σ) :
    (MvPolynomial σ k ⧸ Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ k) '' S)) ≃ₐ[k]
      MvPolynomial {v : σ // v ∉ S} k := by
  classical
  let J := Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ k) '' S)
  let evalCompl : MvPolynomial σ k →ₐ[k] MvPolynomial {v : σ // v ∉ S} k :=
    MvPolynomial.aeval fun v : σ ↦ if hv : v ∉ S then MvPolynomial.X ⟨v, hv⟩ else 0
  have hle : J ≤ RingHom.ker evalCompl.toRingHom := Ideal.span_le.mpr <| by
    rintro _ ⟨v, hvS, rfl⟩
    change evalCompl (MvPolynomial.X v) = 0
    simp [evalCompl, hvS]
  let fwd := Ideal.Quotient.liftₐ J evalCompl fun _ hx ↦ hle hx
  let inv : MvPolynomial {v : σ // v ∉ S} k →ₐ[k] (MvPolynomial σ k ⧸ J) :=
    (Ideal.Quotient.mkₐ k J).comp (MvPolynomial.rename Subtype.val)
  refine AlgEquiv.ofAlgHom fwd inv (MvPolynomial.algHom_ext fun u ↦ ?_)
    (Ideal.Quotient.algHom_ext k <| MvPolynomial.algHom_ext fun v ↦ ?_)
  · change fwd (Ideal.Quotient.mk J (MvPolynomial.rename Subtype.val (MvPolynomial.X u))) =
      MvPolynomial.X u
    rw [MvPolynomial.rename_X]
    change evalCompl (MvPolynomial.X u.1) = MvPolynomial.X u
    simp [evalCompl, u.2]
  · change inv (evalCompl (MvPolynomial.X v)) = Ideal.Quotient.mk J (MvPolynomial.X v)
    by_cases hv : v ∉ S
    · have hev : evalCompl (MvPolynomial.X v) = MvPolynomial.X ⟨v, hv⟩ := by simp [evalCompl, hv]
      rw [hev]; simp [inv]
    · rw [not_not] at hv
      have hev : evalCompl (MvPolynomial.X v) = 0 := by simp [evalCompl, hv]
      have hmem : (MvPolynomial.X v : MvPolynomial σ k) ∈ J := Ideal.subset_span ⟨v, hv, rfl⟩
      rw [hev, map_zero, Ideal.Quotient.eq_zero_iff_mem.mpr hmem]

@[simp] theorem mvPolynomialQuotientSpanXAlgEquiv_mk_X_of_notMem (k : Type*) [CommRing k]
    {σ : Type*} (S : Set σ) {v : σ} (hv : v ∉ S) :
    mvPolynomialQuotientSpanXAlgEquiv k S
      (Ideal.Quotient.mk _ (MvPolynomial.X v)) = MvPolynomial.X ⟨v, hv⟩ := by
  apply (mvPolynomialQuotientSpanXAlgEquiv k S).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  simp [mvPolynomialQuotientSpanXAlgEquiv]

/-- Over a field `k`, the quotient `MvPolynomial σ k ⧸ Ideal.span (X '' S)` by any subset of
variables is an integral domain. -/
theorem isDomain_mvPolynomial_quotient_span_X (k : Type*) [Field k] {σ : Type*} (S : Set σ) :
    IsDomain (MvPolynomial σ k ⧸ Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ k) '' S)) :=
  (mvPolynomialQuotientSpanXAlgEquiv k S).toMulEquiv.isDomain (MvPolynomial {v : σ // v ∉ S} k)

/-- Any variable `X v₀` outside `S : Set σ` is `IsSMulRegular` on
`MvPolynomial σ k ⧸ Ideal.span (X '' S)`. -/
theorem isSMulRegular_mvPolynomial_X_quotient_span (k : Type*) [CommRing k] {σ : Type*}
    (S : Set σ) {v₀ : σ} (hv₀ : v₀ ∉ S) :
    IsSMulRegular (MvPolynomial σ k ⧸ Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ k) '' S))
      (MvPolynomial.X v₀ : MvPolynomial σ k) :=
  MvPolynomial.isSMulRegular_quotient_span_X_image (R := k) S hv₀

/-- In `CoxPolyRing k n`, the variables `{X v | v : CoxVar n}` span the graded maximal ideal
`maximalGradedIdeal (coxColGrading k n)`. -/
theorem span_range_X_eq_maximalGradedIdeal_coxColGrading (k : Type*) [Field k] (n : ℕ → ℕ) :
    Ideal.span (Set.range (MvPolynomial.X : CoxVar n → CoxPolyRing k n)) =
      maximalGradedIdeal (coxColGrading k n) := by
  have hle : Ideal.span (Set.range (MvPolynomial.X : CoxVar n → CoxPolyRing k n)) ≤
      maximalGradedIdeal (coxColGrading k n) := Ideal.span_le.mpr <| by
    rintro _ ⟨v, rfl⟩
    exact mem_maximalGradedIdeal_of_mem_ne_zero (coxColGrading k n)
      (Finsupp.single_ne_zero.mpr one_ne_zero) (X_mem_coxColGrading k n v)
  refine le_antisymm hle fun f hf ↦ ?_
  have himg : Set.range (MvPolynomial.X : CoxVar n → CoxPolyRing k n) =
      (MvPolynomial.X : CoxVar n → CoxPolyRing k n) '' Set.univ := (Set.image_univ).symm
  rw [himg, MvPolynomial.mem_ideal_span_X_image]
  intro α hα
  by_contra hall
  push Not at hall
  have hα0 : α = 0 := Finsupp.ext fun v ↦ hall v (Set.mem_univ v)
  subst hα0
  have hdiff : f - algebraMap k (CoxPolyRing k n) (f.coeff 0) ∈
      Ideal.span ((MvPolynomial.X : CoxVar n → CoxPolyRing k n) '' Set.univ) := by
    rw [MvPolynomial.mem_ideal_span_X_image]
    intro β hβ
    have hβ_ne : β ≠ 0 := by
      intro h0; subst h0
      exact (MvPolynomial.mem_support_iff.mp hβ) (by simp [MvPolynomial.algebraMap_eq])
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hβ_ne
    exact ⟨v, Set.mem_univ v, Finsupp.mem_support_iff.mp hv⟩
  have hmem_alg : algebraMap k (CoxPolyRing k n) (f.coeff 0) ∈
      maximalGradedIdeal (coxColGrading k n) := by
    have hsub := sub_mem hf (hle (himg ▸ hdiff))
    rwa [sub_sub_cancel] at hsub
  have hc0 : f.coeff 0 = 0 := by
    simpa [degreeZeroAlgHom_algebraMap] using
      (mem_maximalGradedIdeal_iff_degreeZeroAlgHom (coxColGrading k n)).mp hmem_alg
  exact (MvPolynomial.mem_support_iff.mp hα) hc0

/-- Listed in any bijective `ℕ`-order `e : ℕ ≃ CoxVar n`, the variables `m ↦ X (e m)` form a
regular sequence `IsRegularNatSeq (CoxPolyRing k n)` generating
`maximalGradedIdeal (coxColGrading k n)`. -/
theorem isRegularNatSeq_coxPolyRing_of_equiv (k : Type*) [Field k] {n : ℕ → ℕ}
    (e : ℕ ≃ CoxVar n) :
    IsRegularNatSeq (CoxPolyRing k n) (fun m : ℕ ↦ MvPolynomial.X (e m)) ∧
      Ideal.span (Set.range fun m : ℕ ↦ (MvPolynomial.X (e m) : CoxPolyRing k n)) =
        maximalGradedIdeal (coxColGrading k n) := by
  have hspan : Ideal.span (Set.range fun m : ℕ ↦ (MvPolynomial.X (e m) : CoxPolyRing k n)) =
      maximalGradedIdeal (coxColGrading k n) := by
    rw [show (Set.range fun m : ℕ ↦ (MvPolynomial.X (e m) : CoxPolyRing k n)) =
        Set.range (MvPolynomial.X : CoxVar n → CoxPolyRing k n) by
      ext; simp [e.exists_congr_left]]
    exact span_range_X_eq_maximalGradedIdeal_coxColGrading k n
  refine ⟨⟨hspan ▸ (isMaximal_maximalGradedIdeal (coxColGrading k n)).ne_top, fun m ↦ ?_⟩, hspan⟩
  have himg : (fun i : ℕ ↦ (MvPolynomial.X (e i) : CoxPolyRing k n)) '' {i : ℕ | i < m} =
      (MvPolynomial.X : CoxVar n → CoxPolyRing k n) '' (e '' {i : ℕ | i < m}) := by
    rw [Set.image_image]
  rw [himg]
  refine isSMulRegular_mvPolynomial_X_quotient_span k (e '' {i : ℕ | i < m}) ?_
  rintro ⟨i, him, hei⟩
  exact Nat.ne_of_lt him (e.injective hei)

private def coxVarNatCode {n : ℕ → ℕ} (v : CoxVar n) : ℕ := Nat.pair v.1.1 v.1.2

private theorem coxVarNatCode_injective {n : ℕ → ℕ} :
    Function.Injective (coxVarNatCode (n := n)) := fun u v h ↦ by
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp h
  exact Subtype.ext (Prod.ext h1 h2)

/-- For every field `k` and every column-bound sequence `n : ℕ → ℕ`, the PDCF Cox polynomial ring
`CoxPolyRing k n` satisfies `HasHomogeneousRegularMaximalIdeal (coxColGrading k n)`. -/
theorem hasHomogeneousRegularMaximalIdeal_coxColGrading (k : Type*) [Field k] (n : ℕ → ℕ) :
    HasHomogeneousRegularMaximalIdeal (coxColGrading k n) := by
  let instLO : LinearOrder (CoxVar n) := LinearOrder.lift' coxVarNatCode coxVarNatCode_injective
  let _ : LinearOrder (CoxVar n) := instLO
  have hspan := span_range_X_eq_maximalGradedIdeal_coxColGrading k n
  refine ⟨CoxVar n, instLO, MvPolynomial.X, coxColWeight n,
    ⟨?_, fun v ↦ by rw [coxColWeight_apply]; exact X_mem_coxColGrading k n v,
      hspan ▸ (isMaximal_maximalGradedIdeal (coxColGrading k n)).ne_top, ?_⟩, hspan⟩
  · intro v
    exact ((Finset.finite_toSet (Finset.range (coxVarNatCode v))).preimage
      coxVarNatCode_injective.injOn).subset fun w (hw : coxVarNatCode w < coxVarNatCode v) ↦
        Finset.mem_range.mpr hw
  · intro v
    exact isSMulRegular_mvPolynomial_X_quotient_span k {w : CoxVar n | w < v} (lt_irrefl v)

/-- A field `k` equipped with `fieldTrivialGrading k Γ` satisfies
`HasHomogeneousRegularMaximalIdeal (fieldTrivialGrading k Γ)` via the empty family. -/
theorem hasHomogeneousRegularMaximalIdeal_fieldTrivialGrading (k : Type*) [Field k] (Γ : Type*)
    [DecidableEq Γ] [AddCommGroup Γ] :
    HasHomogeneousRegularMaximalIdeal (fieldTrivialGrading k Γ) := by
  have hmax_bot : maximalGradedIdeal (fieldTrivialGrading k Γ) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun c hc ↦ ?_
    by_contra hc0
    exact (isMaximal_maximalGradedIdeal (fieldTrivialGrading k Γ)).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hc (IsUnit.mk0 c hc0))
  exact HasHomogeneousRegularMaximalIdeal.of_fin (m := 0) (r := Fin.elim0) (g := Fin.elim0)
    (fun a ↦ Fin.elim0 a) (fun a ↦ Fin.elim0 a)
    (by simp [hmax_bot])

end PolynomialAndCoxExamples

end RegularSequencesAndResolutions

end Papers.arxiv_2304_06932
