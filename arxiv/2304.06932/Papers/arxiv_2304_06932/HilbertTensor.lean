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

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2304_06932.BDFModuleCat
public import Papers.arxiv_2304_06932.GradedTensorExterior
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Finiteness.Bilinear
import TauCeti.Algebra.DirectSum.FiniteSupport

/-!
# Hilbert Series, Tensor Closure of BDF Modules, and $K$-Series

This file formalizes the Hilbert series, tensor-product and exterior-power closure of BDF
group-graded modules, and $K$-series with their unit, shift, and exact-sequence additivity
properties from Sections 5, 7.1, 8, and 10 of Nathaniel Gallup, *The Grothendieck Ring of Certain
Non-Noetherian Group-Graded Algebras via $K$-Series* (`arXiv:2304.06932v2`), proved under standard
Lean axioms.

## Main definitions and results

* `hilbertFun`, `hilbertSeries`, `BDFModuleCat.hilbertFun`, and `BDFModuleCat.hilbertSeries`:
  piecewise `k`-dimension function `g ↦ dim_k(M_g)` and formal cone series `ℋ_Γ(M)` in
  `BDFSeries (imageMonoid 𝒜)` (Section 5.1, Definition 8), together with support, vanishing,
  isomorphism invariance, universe-lift invariance, residue/regular evaluations, and degree-shift
  identities `ℋ_Γ(M(-g)) = t^g ℋ_Γ(M)` (`hilbertSeries_shift_neg`, Section 8, Lemma 14).
* `instIsBDFGradedKTensorPieces`, `hilbertSeries_kTensorPieces`, `instIsBDFGradedTensorPieces`,
  `instIsBDFGradedPiTensorPieces`, and `instIsBDFGradedExteriorPowerPieces`: BDF closure of
  `M ⊗[k] N` with `ℋ_Γ(M ⊗[k] N) = ℋ_Γ(M) ℋ_Γ(N)`, `M ⊗[R] N` (Section 5.2, Proposition 11),
  iterated tensor powers `⨂[R]^n M` (Section 5.2, Note 4), and exterior powers `⋀[R]^n M`
  (Section 7.1, Corollary 3), together with `BDFModuleCat.tensorObj`, `BDFModuleCat.tensorHom`
  (Proposition 12), `BDFModuleCat.exteriorPowerObj`, and `BDFModuleCat.exteriorPowerMap`.
* `instMonoidalCategoryCanonicalBDFModuleCat`, `instMonoidalPreadditiveCanonicalBDFModuleCat`, and
  `instSymmetricCategoryCanonicalBDFModuleCat`: symmetric monoidal preadditive category structure
  on `CanonicalBDFModuleCat 𝒜` over a PDCF `Γ`-graded `k`-algebra `R`.
* `isUnit_hilbertSeries_regular`, `hilbertSeriesRegularInv`, `kSeries`, and
  `BDFModuleCat.kSeries`: invertibility of `ℋ_Γ(R)` with inverse in `ConeSeries (imageMonoid 𝒜)`
  (Section 10.1, Lemma 18), the $K$-series `𝒦_Γ(M) = ℋ_Γ(M) ℋ_Γ(R)⁻¹` (Definition 13), shift
  formulas `𝒦_Γ(M(-g)) = t^g 𝒦_Γ(M)` and `𝒦_Γ(R(-g)) = t^g` (`kSeries_shift_neg` and
  `kSeries_regular_shift_neg`, Section 10.3, Lemma 22), and additivity of `ℋ_Γ` and `𝒦_Γ` on short
  exact sequences and biproducts (`BDFModuleCat.hilbertSeries_shortExact` and
  `BDFModuleCat.kSeries_shortExact`, Section 10.1, Proposition 23).
-/

public section

namespace Papers.arxiv_2304_06932

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped DirectSum Pointwise TensorProduct

/-! ### Hilbert Function and Hilbert Series of BDF Modules -/

section HilbertSeries
universe v w uk uΓ uR

section GeneralHilbert
variable {k : Type uk} [Field k] {Γ : Type uΓ}

/-- The Hilbert function `g ↦ dim_k(M_g)` of a `Γ`-graded `k`-module `ℳ`. -/
noncomputable def hilbertFun {M : Type*} [AddCommGroup M] [Module k M]
    (ℳ : Γ → Submodule k M) (g : Γ) : ℕ := Module.finrank k (ℳ g)

theorem hilbertFun_def {M : Type*} [AddCommGroup M] [Module k M] (ℳ : Γ → Submodule k M) :
    hilbertFun ℳ = fun g ↦ Module.finrank k (ℳ g) := by rfl
@[simp] theorem hilbertFun_apply {M : Type*} [AddCommGroup M] [Module k M]
    (ℳ : Γ → Submodule k M) (g : Γ) : hilbertFun ℳ g = Module.finrank k (ℳ g) := by rfl

/-- For a finite-dimensionally `Γ`-graded `k`-module `ℳ`, `hilbertFun ℳ g = 0` if and only if the
piece `ℳ g` is trivial. -/
theorem hilbertFun_eq_zero_iff {M : Type*} [AddCommGroup M] [Module k M]
    {ℳ : Γ → Submodule k M} (hfd : IsFiniteDimGraded ℳ) {g : Γ} :
    hilbertFun ℳ g = 0 ↔ ℳ g = ⊥ := by
  have : Module.Finite k (ℳ g) := isFiniteDimGraded_iff.mp hfd g
  rw [hilbertFun_apply, Module.finrank_zero_iff, Submodule.eq_bot_iff]
  exact ⟨fun hsub x hx ↦ congrArg Subtype.val (hsub.elim ⟨x, hx⟩ 0),
    fun hbot ↦ ⟨fun a b ↦ Subtype.ext ((hbot a.1 a.2).trans (hbot b.1 b.2).symm)⟩⟩

/-- Transport invariance of `hilbertFun` along a `k`-linear equivalence preserving pieces. -/
theorem hilbertFun_of_piece_equiv {M N : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] {ℳ : Γ → Submodule k M} {𝒩 : Γ → Submodule k N}
    (e : M ≃ₗ[k] N) (he : ∀ g : Γ, (ℳ g).map e.toLinearMap = 𝒩 g) (g : Γ) :
    hilbertFun ℳ g = hilbertFun 𝒩 g := by
  rw [hilbertFun_apply, hilbertFun_apply, ← he g]
  exact ((ℳ g).equivMapOfInjective e.toLinearMap e.injective).finrank_eq

theorem hilbertFun_uliftPieces {M : Type*} [AddCommGroup M] [Module k M]
    (ℳ : Γ → Submodule k M) (g : Γ) : hilbertFun (uliftPieces.{w} ℳ) g = hilbertFun ℳ g :=
  (hilbertFun_of_piece_equiv (ULift.moduleEquiv.{_, _, w} (R := k) (M := M)).symm
    (fun h ↦ (uliftPieces_eq_map.{w} ℳ h).symm) g).symm

end GeneralHilbert

section BDFHilbertSeries
variable {k : Type uk} [Field k] {Γ : Type uΓ} [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R]

omit [AddCommGroup Γ] in
private theorem support_intCast_hilbertFun_eq_gradedSupport {M : Type*} [AddCommGroup M]
    [Module k M] (ℳ : Γ → Submodule k M) (hfd : IsFiniteDimGraded ℳ) :
    Function.support (fun g : Γ ↦ (hilbertFun ℳ g : ℤ)) = gradedSupport ℳ := by
  ext g
  simp only [Function.mem_support, Int.natCast_ne_zero, ne_eq, hilbertFun_eq_zero_iff hfd,
    mem_gradedSupport_iff]

/-- The Hilbert series `ℋ_Γ(M) = ∑ g, dim_k(M_g) t^g` of a BDF `Γ`-graded module `ℳ`, valued in
`BDFSeries (imageMonoid 𝒜)`. -/
noncomputable def hilbertSeries (𝒜 : Γ → Submodule k R) {M : Type*} [AddCommGroup M]
    [Module k M] (ℳ : Γ → Submodule k M) [IsBDFGraded 𝒜 ℳ] : BDFSeries (imageMonoid 𝒜) where
  coeff g := (hilbertFun ℳ g : ℤ)
  isConeDownwardFinite_support := by
    rw [support_intCast_hilbertFun_eq_gradedSupport ℳ
      (IsBDFGraded.finiteDimGraded (𝒜 := 𝒜) (ℳ := ℳ))]
    exact IsBDFGraded.downwardFinite (𝒜 := 𝒜) (ℳ := ℳ)
  isConeFinitelyBoundedBelow_support := by
    rw [support_intCast_hilbertFun_eq_gradedSupport ℳ
      (IsBDFGraded.finiteDimGraded (𝒜 := 𝒜) (ℳ := ℳ))]
    exact IsBDFGraded.finitelyBoundedBelow (𝒜 := 𝒜) (ℳ := ℳ)

theorem hilbertSeries_def (𝒜 : Γ → Submodule k R) {M : Type*} [AddCommGroup M] [Module k M]
    (ℳ : Γ → Submodule k M) [IsBDFGraded 𝒜 ℳ] :
    ⇑(hilbertSeries 𝒜 ℳ) = fun g ↦ (hilbertFun ℳ g : ℤ) := by rfl
@[simp] theorem hilbertSeries_apply (𝒜 : Γ → Submodule k R) {M : Type*} [AddCommGroup M]
    [Module k M] (ℳ : Γ → Submodule k M) [IsBDFGraded 𝒜 ℳ] (g : Γ) :
    hilbertSeries 𝒜 ℳ g = (Module.finrank k (ℳ g) : ℤ) := by rfl

/-- The support of `hilbertSeries 𝒜 ℳ` coincides with `gradedSupport ℳ`. -/
@[simp] theorem support_hilbertSeries (𝒜 : Γ → Submodule k R) {M : Type*} [AddCommGroup M]
    [Module k M] (ℳ : Γ → Submodule k M) [IsBDFGraded 𝒜 ℳ] :
    BDFSeries.support (hilbertSeries 𝒜 ℳ) = gradedSupport ℳ := by
  rw [BDFSeries.support_def, hilbertSeries_def]
  exact support_intCast_hilbertFun_eq_gradedSupport ℳ
    (IsBDFGraded.finiteDimGraded (𝒜 := 𝒜) (ℳ := ℳ))

/-- Every coefficient of `hilbertSeries 𝒜 ℳ` is nonnegative. -/
theorem hilbertSeries_nonneg (𝒜 : Γ → Submodule k R) {M : Type*} [AddCommGroup M] [Module k M]
    (ℳ : Γ → Submodule k M) [IsBDFGraded 𝒜 ℳ] (g : Γ) : 0 ≤ hilbertSeries 𝒜 ℳ g := by
  rw [hilbertSeries_apply]; exact Nat.cast_nonneg _

/-- For an internally decomposed BDF `Γ`-graded module `M`, `hilbertSeries 𝒜 ℳ = 0` if and only if
`M` is subsingleton. -/
theorem hilbertSeries_eq_zero_iff [DecidableEq Γ] (𝒜 : Γ → Submodule k R) {M : Type*}
    [AddCommGroup M] [Module k M] (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    [IsBDFGraded 𝒜 ℳ] : hilbertSeries 𝒜 ℳ = 0 ↔ Subsingleton M := by
  rw [← gradedSupport_eq_empty_iff ℳ, ← support_hilbertSeries (𝒜 := 𝒜) ℳ,
    Set.eq_empty_iff_forall_notMem]
  simp only [BDFSeries.mem_support_iff, not_not]
  exact ⟨fun h g ↦ by rw [h, BDFSeries.zero_apply], fun h ↦ BDFSeries.ext fun g ↦ h g⟩

/-- Equality of Hilbert series across a `k`-linear equivalence preserving homogeneous pieces. -/
theorem hilbertSeries_of_piece_equiv (𝒜 : Γ → Submodule k R) {M N : Type*}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    {ℳ : Γ → Submodule k M} [IsBDFGraded 𝒜 ℳ] {𝒩 : Γ → Submodule k N} [IsBDFGraded 𝒜 𝒩]
    (e : M ≃ₗ[k] N) (he : ∀ g : Γ, (ℳ g).map e.toLinearMap = 𝒩 g) :
    hilbertSeries 𝒜 ℳ = hilbertSeries 𝒜 𝒩 := by
  ext g
  simpa only [hilbertSeries_apply, ← hilbertFun_apply, Int.natCast_inj] using
    hilbertFun_of_piece_equiv e he g

@[simp] theorem hilbertSeries_uliftPieces (𝒜 : Γ → Submodule k R) {M : Type*}
    [AddCommGroup M] [Module k M] (ℳ : Γ → Submodule k M) [IsBDFGraded 𝒜 ℳ] :
    hilbertSeries 𝒜 (uliftPieces.{w} ℳ) = hilbertSeries 𝒜 ℳ := by
  ext g; simp [← hilbertFun_apply, hilbertFun_uliftPieces]

/-- Componentwise Hilbert function of a shifted grading `shiftPieces ℳ g`. -/
theorem hilbertFun_shiftPieces {M : Type*} [AddCommGroup M] [Module k M]
    (ℳ : Γ → Submodule k M) (g h : Γ) :
    hilbertFun (shiftPieces ℳ g) h = hilbertFun ℳ (g + h) := by
  let e : shiftPieces ℳ g h ≃ₗ[k] ℳ (g + h) :=
    { toFun := fun x ↦ ⟨x.1.val, (mem_shiftPieces_iff ℳ g h).mp x.2⟩
      invFun := fun y ↦ ⟨GradedShift.of y.1, (mem_shiftPieces_iff ℳ g h).mpr y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact e.finrank_eq

/-- Hilbert series of a shifted BDF module `M(g)`: `ℋ_Γ(M(g)) = t^{-g} ℋ_Γ(M)`. -/
theorem hilbertSeries_shift (𝒜 : Γ → Submodule k R) {M : Type*} [AddCommGroup M] [Module k M]
    (ℳ : Γ → Submodule k M) [IsBDFGraded 𝒜 ℳ] (g : Γ) :
    hilbertSeries 𝒜 (shiftPieces ℳ g) =
      BDFSeries.tPow (imageMonoid 𝒜) (-g) * hilbertSeries 𝒜 ℳ := by
  ext h; rw [BDFSeries.tPow_mul_apply, sub_neg_eq_add, add_comm h g]
  simpa only [hilbertSeries_apply, ← hilbertFun_apply, Int.natCast_inj] using
    hilbertFun_shiftPieces ℳ g h

/-- Hilbert series of a negatively shifted BDF module `M(-g)`: `ℋ_Γ(M(-g)) = t^g ℋ_Γ(M)`. -/
theorem hilbertSeries_shift_neg (𝒜 : Γ → Submodule k R) {M : Type*} [AddCommGroup M]
    [Module k M] (ℳ : Γ → Submodule k M) [IsBDFGraded 𝒜 ℳ] (g : Γ) :
    hilbertSeries 𝒜 (shiftPieces ℳ (-g)) =
      BDFSeries.tPow (imageMonoid 𝒜) g * hilbertSeries 𝒜 ℳ := by
  simpa only [neg_neg] using hilbertSeries_shift 𝒜 ℳ (-g)

/-- Hilbert series of a binary product of BDF modules is the sum of their Hilbert series. -/
@[simp] theorem hilbertSeries_prodPieces (𝒜 : Γ → Submodule k R) {M N : Type*}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (ℳ : Γ → Submodule k M) [IsBDFGraded 𝒜 ℳ] (𝒩 : Γ → Submodule k N) [IsBDFGraded 𝒜 𝒩] :
    hilbertSeries 𝒜 (prodPieces ℳ 𝒩) = hilbertSeries 𝒜 ℳ + hilbertSeries 𝒜 𝒩 := by
  ext g
  have : Module.Finite k (ℳ g) :=
    isFiniteDimGraded_iff.mp (IsBDFGraded.finiteDimGraded (𝒜 := 𝒜) (ℳ := ℳ)) g
  have : Module.Finite k (𝒩 g) :=
    isFiniteDimGraded_iff.mp (IsBDFGraded.finiteDimGraded (𝒜 := 𝒜) (ℳ := 𝒩)) g
  rw [BDFSeries.add_apply, hilbertSeries_apply, hilbertSeries_apply, hilbertSeries_apply,
    prodPieces_apply, (Submodule.prodEquiv (ℳ g) (𝒩 g)).finrank_eq, Module.finrank_prod,
    Nat.cast_add]

/-- For a PDCF `Γ`-graded `k`-algebra `R`, the constant coefficient `ℋ_Γ(R)_0` equals `1`. -/
theorem hilbertSeries_regular_zero [DecidableEq Γ] (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] : hilbertSeries 𝒜 𝒜 0 = 1 := by
  rw [hilbertSeries_apply,
    ← (degreeZeroLinearEquiv (IsPDCFAlgebra.connected (𝒜 := 𝒜))).finrank_eq, Module.finrank_self]
  rfl

/-- The Hilbert series of the degree-zero graded residue field `ResidueField 𝒜` is `1`. -/
@[simp] theorem hilbertSeries_residue [DecidableEq Γ] (𝒜 : Γ → Submodule k R) :
    hilbertSeries 𝒜 (residuePieces 𝒜) = 1 := by
  let e : k ≃ₗ[k] ResidueField 𝒜 :=
    { toFun := ResidueField.of (𝒜 := 𝒜), invFun := ResidueField.val
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  ext g; by_cases hg : g = 0
  · subst hg
    rw [hilbertSeries_apply, residuePieces_zero, finrank_top, ← e.finrank_eq,
      Module.finrank_self, BDFSeries.one_apply_zero]; rfl
  · rw [hilbertSeries_apply, residuePieces_of_ne 𝒜 hg, finrank_bot, Nat.cast_zero,
      BDFSeries.one_apply_of_ne hg]

end BDFHilbertSeries

section CatHilbert
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]

/-- Hilbert function of a bundled object `M : BDFModuleCat 𝒜`. -/
noncomputable def BDFModuleCat.hilbertFun (M : BDFModuleCat.{v} 𝒜) : Γ → ℕ :=
  Papers.arxiv_2304_06932.hilbertFun M.piece
theorem BDFModuleCat.hilbertFun_def (M : BDFModuleCat.{v} 𝒜) :
    BDFModuleCat.hilbertFun M = Papers.arxiv_2304_06932.hilbertFun M.piece := by rfl
@[simp] theorem BDFModuleCat.hilbertFun_apply (M : BDFModuleCat.{v} 𝒜) (g : Γ) :
    BDFModuleCat.hilbertFun M g = Module.finrank k (M.piece g) := by rfl

/-- Hilbert series of a bundled object `M : BDFModuleCat 𝒜`. -/
noncomputable def BDFModuleCat.hilbertSeries (M : BDFModuleCat.{v} 𝒜) :
    BDFSeries (imageMonoid 𝒜) := Papers.arxiv_2304_06932.hilbertSeries 𝒜 M.piece
theorem BDFModuleCat.hilbertSeries_def (M : BDFModuleCat.{v} 𝒜) :
    BDFModuleCat.hilbertSeries M = Papers.arxiv_2304_06932.hilbertSeries 𝒜 M.piece := by rfl
@[simp] theorem BDFModuleCat.hilbertSeries_apply (M : BDFModuleCat.{v} 𝒜) (g : Γ) :
    BDFModuleCat.hilbertSeries M g = (Module.finrank k (M.piece g) : ℤ) := by rfl

/-- Isomorphic objects in `BDFModuleCat 𝒜` have equal Hilbert functions. -/
theorem BDFModuleCat.hilbertFun_congr {M N : BDFModuleCat.{v} 𝒜} (e : M ≅ N) :
    BDFModuleCat.hilbertFun M = BDFModuleCat.hilbertFun N := by
  ext g
  let f := homogeneousPieceMap e.hom.hom e.hom.isHomogeneous g
  let fInv := homogeneousPieceMap e.inv.hom e.inv.isHomogeneous g
  let ePiece : M.piece g ≃ₗ[k] N.piece g := LinearEquiv.ofLinearMap f fInv
    (LinearMap.ext fun y ↦ Subtype.ext <| by
      rw [LinearMap.comp_apply, coe_homogeneousPieceMap_apply, coe_homogeneousPieceMap_apply,
        ← LinearMap.comp_apply, ← BDFModuleCat.hom_comp, e.inv_hom_id, BDFModuleCat.hom_id]; rfl)
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      rw [LinearMap.comp_apply, coe_homogeneousPieceMap_apply, coe_homogeneousPieceMap_apply,
        ← LinearMap.comp_apply, ← BDFModuleCat.hom_comp, e.hom_inv_id, BDFModuleCat.hom_id]; rfl)
  exact ePiece.finrank_eq

/-- Isomorphic objects in `BDFModuleCat 𝒜` have equal Hilbert series. -/
theorem BDFModuleCat.hilbertSeries_congr {M N : BDFModuleCat.{v} 𝒜} (e : M ≅ N) :
    BDFModuleCat.hilbertSeries M = BDFModuleCat.hilbertSeries N := by
  ext g
  simpa only [BDFModuleCat.hilbertSeries_apply, ← BDFModuleCat.hilbertFun_apply,
    Int.natCast_inj] using congrFun (BDFModuleCat.hilbertFun_congr e) g

@[simp] theorem BDFModuleCat.hilbertSeries_uliftObj (M : BDFModuleCat.{v} 𝒜) :
    BDFModuleCat.hilbertSeries (BDFModuleCat.uliftObj.{w, v} M) =
      BDFModuleCat.hilbertSeries M := by
  ext g
  rw [BDFModuleCat.hilbertSeries_apply, BDFModuleCat.hilbertSeries_apply,
    BDFModuleCat.uliftObj_piece]
  exact congrArg Nat.cast (hilbertFun_uliftPieces M.piece g)

@[simp] theorem BDFModuleCat.hilbertSeries_zeroObj :
    BDFModuleCat.hilbertSeries (BDFModuleCat.zeroObj.{v} (𝒜 := 𝒜)) = 0 := by
  ext g
  have hsub : Subsingleton ↥((BDFModuleCat.zeroObj.{v} (𝒜 := 𝒜)).piece g) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  have : Module.Finite k ↥((BDFModuleCat.zeroObj.{v} (𝒜 := 𝒜)).piece g) := inferInstance
  rw [BDFModuleCat.hilbertSeries_apply, BDFSeries.zero_apply, Int.natCast_eq_zero,
    Module.finrank_zero_iff]
  exact hsub

theorem BDFModuleCat.hilbertSeries_shiftObj (M : BDFModuleCat.{v} 𝒜) (g : Γ) :
    BDFModuleCat.hilbertSeries (M.shiftObj g) =
      BDFSeries.tPow (imageMonoid 𝒜) (-g) * BDFModuleCat.hilbertSeries M :=
  hilbertSeries_shift 𝒜 M.piece g

theorem BDFModuleCat.hilbertSeries_shiftObj_neg (M : BDFModuleCat.{v} 𝒜) (g : Γ) :
    BDFModuleCat.hilbertSeries (M.shiftObj (-g)) =
      BDFSeries.tPow (imageMonoid 𝒜) g * BDFModuleCat.hilbertSeries M :=
  hilbertSeries_shift_neg 𝒜 M.piece g

@[simp] theorem BDFModuleCat.hilbertSeries_prodObj (M N : BDFModuleCat.{v} 𝒜) :
    BDFModuleCat.hilbertSeries (BDFModuleCat.prodObj M N) =
      BDFModuleCat.hilbertSeries M + BDFModuleCat.hilbertSeries N :=
  hilbertSeries_prodPieces 𝒜 M.piece N.piece

@[simp] theorem BDFModuleCat.hilbertSeries_residue [IsPDCFAlgebra 𝒜] :
    BDFModuleCat.hilbertSeries (BDFModuleCat.residue 𝒜) = 1 :=
  Papers.arxiv_2304_06932.hilbertSeries_residue 𝒜

theorem BDFModuleCat.hilbertSeries_residueObj [IsPDCFAlgebra 𝒜] :
    BDFModuleCat.hilbertSeries (BDFModuleCat.residueObj 𝒜) = 1 := by
  change BDFModuleCat.hilbertSeries (BDFModuleCat.uliftObj (BDFModuleCat.residue 𝒜)) = 1
  rw [BDFModuleCat.hilbertSeries_uliftObj, BDFModuleCat.hilbertSeries_residue]

end CatHilbert
end HilbertSeries

/-! ### BDF Closure of Tensor Products, Tensor Powers, and Exterior Powers -/

section TensorAndExteriorBDF
universe v v' uk uΓ uR

section KTensorBDF
variable {k : Type uk} [Field k] {Γ : Type uΓ} [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R}

/-- The `k`-tensor product `M ⊗[k] N` of two BDF `Γ`-graded modules is BDF `Γ`-graded. -/
instance instIsBDFGradedKTensorPieces {M N : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (ℳ : Γ → Submodule k M) [IsBDFGraded 𝒜 ℳ]
    (𝒩 : Γ → Submodule k N) [IsBDFGraded 𝒜 𝒩] : IsBDFGraded 𝒜 (kTensorPieces ℳ 𝒩) where
  finitelyBoundedBelow := by
    rw [gradedSupport_def]
    exact ((IsBDFGraded.finitelyBoundedBelow (𝒜 := 𝒜) (ℳ := ℳ)).add
      (IsBDFGraded.finitelyBoundedBelow (𝒜 := 𝒜) (ℳ := 𝒩))).mono
        (by rw [gradedSupport_def, gradedSupport_def]; exact support_kTensorPieces_subset_add ℳ 𝒩)
  downwardFinite := by
    rw [gradedSupport_def]
    exact (IsConeDownwardFinite.add
      (IsBDFGraded.finitelyBoundedBelow (𝒜 := 𝒜) (ℳ := ℳ))
      (IsBDFGraded.downwardFinite (𝒜 := 𝒜) (ℳ := ℳ))
      (IsBDFGraded.finitelyBoundedBelow (𝒜 := 𝒜) (ℳ := 𝒩))
      (IsBDFGraded.downwardFinite (𝒜 := 𝒜) (ℳ := 𝒩))).mono
        (by rw [gradedSupport_def, gradedSupport_def]; exact support_kTensorPieces_subset_add ℳ 𝒩)
  finiteDimGraded := isFiniteDimGraded_iff.mpr fun u ↦ by
    have : ∀ g : Γ, Module.Finite k (ℳ g) :=
      isFiniteDimGraded_iff.mp (IsBDFGraded.finiteDimGraded (𝒜 := 𝒜) (ℳ := ℳ))
    have : ∀ h : Γ, Module.Finite k (𝒩 h) :=
      isFiniteDimGraded_iff.mp (IsBDFGraded.finiteDimGraded (𝒜 := 𝒜) (ℳ := 𝒩))
    refine finite_kTensorPieces_of_finite_addFiber ℳ 𝒩 u
      ((finite_prod_of_add_eq
        (IsBDFGraded.finitelyBoundedBelow (𝒜 := 𝒜) (ℳ := ℳ))
        (IsBDFGraded.downwardFinite (𝒜 := 𝒜) (ℳ := ℳ))
        (IsBDFGraded.finitelyBoundedBelow (𝒜 := 𝒜) (ℳ := 𝒩))
        (IsBDFGraded.downwardFinite (𝒜 := 𝒜) (ℳ := 𝒩)) u).subset ?_)
    exact fun _ ⟨h1, h2, h3⟩ ↦ ⟨mem_gradedSupport_iff.mpr h1, mem_gradedSupport_iff.mpr h2, h3⟩

/-- Multiplicativity of Hilbert series under `k`-tensor product:
`ℋ_Γ(M ⊗[k] N) = ℋ_Γ(M) ℋ_Γ(N)`. -/
@[simp] theorem hilbertSeries_kTensorPieces [DecidableEq Γ] (𝒜 : Γ → Submodule k R)
    {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] [IsBDFGraded 𝒜 ℳ]
    (𝒩 : Γ → Submodule k N) [DirectSum.Decomposition 𝒩] [IsBDFGraded 𝒜 𝒩] :
    hilbertSeries 𝒜 (kTensorPieces ℳ 𝒩) = hilbertSeries 𝒜 ℳ * hilbertSeries 𝒜 𝒩 := by
  have hM : ∀ g : Γ, Module.Finite k (ℳ g) :=
    isFiniteDimGraded_iff.mp (IsBDFGraded.finiteDimGraded (𝒜 := 𝒜) (ℳ := ℳ))
  have hN : ∀ h : Γ, Module.Finite k (𝒩 h) :=
    isFiniteDimGraded_iff.mp (IsBDFGraded.finiteDimGraded (𝒜 := 𝒜) (ℳ := 𝒩))
  ext u
  let S := BDFSeries.mulSupportFinset (hilbertSeries 𝒜 ℳ) (hilbertSeries 𝒜 𝒩) u
  let s : Finset {p : Γ × Γ // p.1 + p.2 = u} := S.subtype fun p ↦ p.1 + p.2 = u
  have hfin : ∀ p : {p : Γ × Γ // p.1 + p.2 = u},
      Module.Finite k (↥(ℳ p.1.1) ⊗[k] ↥(𝒩 p.1.2)) := fun p ↦ by
    have : Module.Finite k ↥(ℳ p.1.1) := hM p.1.1
    have : Module.Finite k ↥(𝒩 p.1.2) := hN p.1.2
    refine ⟨?_⟩; rw [← TensorProduct.map₂_mk_top_top_eq_top]
    exact (Module.Finite.fg_top (R := k) (M := ↥(ℳ p.1.1))).map₂
      (TensorProduct.mk k ↥(ℳ p.1.1) ↥(𝒩 p.1.2))
      (Module.Finite.fg_top (R := k) (M := ↥(𝒩 p.1.2)))
  have : ∀ p : s, Module.Finite k (↥(ℳ p.1.1.1) ⊗[k] ↥(𝒩 p.1.1.2)) := fun p ↦ hfin p.1
  have hs : ∀ p : {p : Γ × Γ // p.1 + p.2 = u}, p ∉ s →
      Subsingleton (↥(ℳ p.1.1) ⊗[k] ↥(𝒩 p.1.2)) := by
    intro p hp; have := hfin p
    have hpS : p.1 ∉ S := fun hm ↦ hp (Finset.mem_subtype.mpr hm)
    rw [BDFSeries.mem_mulSupportFinset_iff] at hpS
    have hzero : Module.finrank k (↥(ℳ p.1.1) ⊗[k] ↥(𝒩 p.1.2)) = 0 := by
      rw [Module.finrank_tensorProduct]
      by_cases ha : hilbertSeries 𝒜 ℳ p.1.1 = 0
      · rw [hilbertSeries_apply, Int.natCast_eq_zero] at ha; rw [ha, zero_mul]
      · have hb : hilbertSeries 𝒜 𝒩 p.1.2 = 0 := by by_contra hb; exact hpS ⟨ha, hb, p.2⟩
        rw [hilbertSeries_apply, Int.natCast_eq_zero] at hb; rw [hb, mul_zero]
    exact (Module.finrank_zero_iff (R := k)).mp hzero
  rw [hilbertSeries_apply, ← (kTensorPiecesEquiv ℳ 𝒩 u).finrank_eq,
    TauCeti.finrank_directSum_eq_sum
      (fun p : {p : Γ × Γ // p.1 + p.2 = u} ↦ ↥(ℳ p.1.1) ⊗[k] ↥(𝒩 p.1.2)) s hs]
  simp_rw [Module.finrank_tensorProduct]
  rw [Nat.cast_sum, BDFSeries.mul_apply]
  simpa only [Nat.cast_mul, hilbertSeries_apply] using Finset.sum_subtype_of_mem
    (fun q : Γ × Γ ↦ (Module.finrank k (ℳ q.1) : ℤ) * (Module.finrank k (𝒩 q.2) : ℤ))
    (fun _ hq ↦ (BDFSeries.mem_mulSupportFinset_iff.mp hq).2.2)

end KTensorBDF

section RTensorAndExteriorBDF
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]

/-- The `R`-tensor product `M ⊗[R] N` of two BDF `Γ`-graded `R`-modules is BDF `Γ`-graded. -/
instance instIsBDFGradedTensorPieces {M N : Type*}
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
    (ℳ : Γ → Submodule k M) [SetLike.GradedSMul 𝒜 ℳ] [IsBDFGraded 𝒜 ℳ]
    (𝒩 : Γ → Submodule k N) [IsBDFGraded 𝒜 𝒩] : IsBDFGraded 𝒜 (tensorPieces 𝒜 ℳ 𝒩) where
  finitelyBoundedBelow :=
    (IsBDFGraded.finitelyBoundedBelow (𝒜 := 𝒜) (ℳ := kTensorPieces ℳ 𝒩)).mono
      (by rw [gradedSupport_def, gradedSupport_def]
          exact support_tensorPieces_subset_kTensorPieces 𝒜 ℳ 𝒩)
  downwardFinite :=
    (IsBDFGraded.downwardFinite (𝒜 := 𝒜) (ℳ := kTensorPieces ℳ 𝒩)).mono
      (by rw [gradedSupport_def, gradedSupport_def]
          exact support_tensorPieces_subset_kTensorPieces 𝒜 ℳ 𝒩)
  finiteDimGraded := isFiniteDimGraded_iff.mpr fun u ↦ by
    have : Module.Finite k (kTensorPieces ℳ 𝒩 u) := isFiniteDimGraded_iff.mp
      (IsBDFGraded.finiteDimGraded (𝒜 := 𝒜) (ℳ := kTensorPieces ℳ 𝒩)) u
    exact finite_tensorPieces_of_finite_kTensorPieces 𝒜 ℳ 𝒩 u

/-- Over a PDCF `Γ`-graded `k`-algebra `R`, every iterated tensor power `⨂[R]^n M` of a BDF
`Γ`-graded `R`-module `M` is BDF `Γ`-graded. -/
instance instIsBDFGradedPiTensorPieces [IsPDCFAlgebra 𝒜] {M : Type*}
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    (ℳ : Γ → Submodule k M) [SetLike.GradedSMul 𝒜 ℳ] [IsBDFGraded 𝒜 ℳ] (n : ℕ) :
    IsBDFGraded 𝒜 (piTensorPieces 𝒜 ℳ n) := by
  induction n with
  | zero =>
    exact (inferInstance : IsBDFGraded 𝒜 𝒜).of_piece_equiv
      ((PiTensorProduct.isEmptyEquiv (Fin 0) (R := R) (s := fun _ : Fin 0 ↦ M)).symm.restrictScalars
        k)
      (map_isEmptyEquiv_symm_eq_piTensorPieces_zero 𝒜 ℳ)
  | succ n ih =>
    let _ : IsBDFGraded 𝒜 (piTensorPieces 𝒜 ℳ n) := ih
    exact (inferInstance : IsBDFGraded 𝒜 (tensorPieces 𝒜 (piTensorPieces 𝒜 ℳ n) ℳ)).of_piece_equiv
      ((piTensorSuccEquiv R M n).restrictScalars k) (map_piTensorSuccEquiv_tensorPieces 𝒜 ℳ n)

/-- Over a PDCF `Γ`-graded `k`-algebra `R`, every exterior power `⋀[R]^n M` of a BDF `Γ`-graded
`R`-module `M` is BDF `Γ`-graded. -/
instance instIsBDFGradedExteriorPowerPieces [IsPDCFAlgebra 𝒜] {M : Type*}
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    [IsBDFGraded 𝒜 ℳ] (n : ℕ) : IsBDFGraded 𝒜 (exteriorPowerPieces 𝒜 ℳ n) where
  finitelyBoundedBelow :=
    (IsBDFGraded.finitelyBoundedBelow (𝒜 := 𝒜) (ℳ := piTensorPieces 𝒜 ℳ n)).mono
      (by rw [gradedSupport_def, gradedSupport_def]
          exact support_exteriorPowerPieces_subset_piTensorPieces 𝒜 ℳ n)
  downwardFinite :=
    (IsBDFGraded.downwardFinite (𝒜 := 𝒜) (ℳ := piTensorPieces 𝒜 ℳ n)).mono
      (by rw [gradedSupport_def, gradedSupport_def]
          exact support_exteriorPowerPieces_subset_piTensorPieces 𝒜 ℳ n)
  finiteDimGraded := isFiniteDimGraded_iff.mpr fun g ↦ by
    have : Module.Finite k (piTensorPieces 𝒜 ℳ n g) := isFiniteDimGraded_iff.mp
      (IsBDFGraded.finiteDimGraded (𝒜 := 𝒜) (ℳ := piTensorPieces 𝒜 ℳ n)) g
    exact finite_exteriorPowerPieces_of_finite_piTensorPieces 𝒜 ℳ n g

/-! #### Bundled Tensor Product and Exterior Power on `BDFModuleCat` -/

/-- Tensor product of two bundled BDF `Γ`-graded `R`-modules in `BDFModuleCat 𝒜`. -/
noncomputable abbrev BDFModuleCat.tensorObj (M : BDFModuleCat.{v} 𝒜)
    (N : BDFModuleCat.{v'} 𝒜) : BDFModuleCat.{max v v'} 𝒜 where
  carrier := M ⊗[R] N
  piece := tensorPieces 𝒜 M.piece N.piece

@[simp] theorem BDFModuleCat.tensorObj_carrier (M : BDFModuleCat.{v} 𝒜)
    (N : BDFModuleCat.{v'} 𝒜) : (BDFModuleCat.tensorObj M N : Type (max v v')) = (M ⊗[R] N) := by
  rfl
@[simp] theorem BDFModuleCat.tensorObj_piece (M : BDFModuleCat.{v} 𝒜) (N : BDFModuleCat.{v'} 𝒜) :
    (BDFModuleCat.tensorObj M N).piece = tensorPieces 𝒜 M.piece N.piece := by rfl

/-- Tensor product of morphisms in `BDFModuleCat 𝒜`, preserving degree-zero homogeneity. -/
noncomputable def BDFModuleCat.tensorHom {M M' : BDFModuleCat.{v} 𝒜}
    {N N' : BDFModuleCat.{v'} 𝒜} (f : M ⟶ M') (g : N ⟶ N') :
    BDFModuleCat.tensorObj M N ⟶ BDFModuleCat.tensorObj M' N' :=
  BDFModuleCat.ofHom (TensorProduct.map f.hom g.hom)
    (isHomogeneous_tensorProduct_map 𝒜 f.isHomogeneous g.isHomogeneous)

@[simp] theorem BDFModuleCat.hom_tensorHom {M M' : BDFModuleCat.{v} 𝒜}
    {N N' : BDFModuleCat.{v'} 𝒜} (f : M ⟶ M') (g : N ⟶ N') :
    (BDFModuleCat.tensorHom f g).hom = TensorProduct.map f.hom g.hom :=
  BDFModuleCat.hom_ofHom _ _

@[simp] theorem BDFModuleCat.tensorHom_id (M : BDFModuleCat.{v} 𝒜) (N : BDFModuleCat.{v'} 𝒜) :
    BDFModuleCat.tensorHom (𝟙 M) (𝟙 N) = 𝟙 (BDFModuleCat.tensorObj M N) := by
  apply BDFModuleCat.hom_ext
  rw [BDFModuleCat.hom_tensorHom, BDFModuleCat.hom_id, BDFModuleCat.hom_id,
    BDFModuleCat.hom_id, TensorProduct.map_id]

@[simp] theorem BDFModuleCat.tensorHom_comp {M₁ M₂ M₃ : BDFModuleCat.{v} 𝒜}
    {N₁ N₂ N₃ : BDFModuleCat.{v'} 𝒜} (f₁ : M₁ ⟶ M₂) (f₂ : M₂ ⟶ M₃)
    (g₁ : N₁ ⟶ N₂) (g₂ : N₂ ⟶ N₃) :
    BDFModuleCat.tensorHom (f₁ ≫ f₂) (g₁ ≫ g₂) =
      BDFModuleCat.tensorHom f₁ g₁ ≫ BDFModuleCat.tensorHom f₂ g₂ := by
  apply BDFModuleCat.hom_ext
  rw [BDFModuleCat.hom_tensorHom, BDFModuleCat.hom_comp, BDFModuleCat.hom_comp,
    BDFModuleCat.hom_comp, BDFModuleCat.hom_tensorHom, BDFModuleCat.hom_tensorHom,
    TensorProduct.map_comp]

/-- Bundled `n`-th exterior power `⋀[R]^n M` in `BDFModuleCat.{max uR v} 𝒜`. -/
noncomputable abbrev BDFModuleCat.exteriorPowerObj [IsPDCFAlgebra 𝒜]
    (M : BDFModuleCat.{v} 𝒜) (n : ℕ) : BDFModuleCat.{max uR v} 𝒜 where
  carrier := ⋀[R]^n M
  piece := exteriorPowerPieces 𝒜 M.piece n

@[simp] theorem BDFModuleCat.exteriorPowerObj_carrier [IsPDCFAlgebra 𝒜]
    (M : BDFModuleCat.{v} 𝒜) (n : ℕ) :
    (BDFModuleCat.exteriorPowerObj M n : Type (max uR v)) = ↥(⋀[R]^n M) := by rfl
@[simp] theorem BDFModuleCat.exteriorPowerObj_piece [IsPDCFAlgebra 𝒜]
    (M : BDFModuleCat.{v} 𝒜) (n : ℕ) :
    (BDFModuleCat.exteriorPowerObj M n).piece = exteriorPowerPieces 𝒜 M.piece n := by rfl

/-- Induced morphism `⋀[R]^n f` on bundled BDF exterior powers. -/
noncomputable def BDFModuleCat.exteriorPowerMap [IsPDCFAlgebra 𝒜]
    {M N : BDFModuleCat.{v} 𝒜} (f : M ⟶ N) (n : ℕ) :
    BDFModuleCat.exteriorPowerObj M n ⟶ BDFModuleCat.exteriorPowerObj N n :=
  BDFModuleCat.ofHom (exteriorPower.map n f.hom)
    (isHomogeneous_exteriorPower_map 𝒜 f.isHomogeneous n)

@[simp] theorem BDFModuleCat.hom_exteriorPowerMap [IsPDCFAlgebra 𝒜]
    {M N : BDFModuleCat.{v} 𝒜} (f : M ⟶ N) (n : ℕ) :
    (BDFModuleCat.exteriorPowerMap f n).hom = exteriorPower.map n f.hom :=
  BDFModuleCat.hom_ofHom _ _

@[simp] theorem BDFModuleCat.exteriorPowerMap_id [IsPDCFAlgebra 𝒜]
    (M : BDFModuleCat.{v} 𝒜) (n : ℕ) :
    BDFModuleCat.exteriorPowerMap (𝟙 M) n = 𝟙 (BDFModuleCat.exteriorPowerObj M n) := by
  apply BDFModuleCat.hom_ext
  rw [BDFModuleCat.hom_exteriorPowerMap, BDFModuleCat.hom_id, BDFModuleCat.hom_id,
    exteriorPower.map_id]

@[simp] theorem BDFModuleCat.exteriorPowerMap_comp [IsPDCFAlgebra 𝒜]
    {L M N : BDFModuleCat.{v} 𝒜} (f : L ⟶ M) (g : M ⟶ N) (n : ℕ) :
    BDFModuleCat.exteriorPowerMap (f ≫ g) n =
      BDFModuleCat.exteriorPowerMap f n ≫ BDFModuleCat.exteriorPowerMap g n := by
  apply BDFModuleCat.hom_ext
  rw [BDFModuleCat.hom_exteriorPowerMap, BDFModuleCat.hom_comp, BDFModuleCat.hom_comp,
    BDFModuleCat.hom_exteriorPowerMap, BDFModuleCat.hom_exteriorPowerMap, exteriorPower.map_comp]

/-- Functorial `n`-th exterior power `BDFModuleCat.{v} 𝒜 ⥤ BDFModuleCat.{max uR v} 𝒜`. -/
@[expose, implicit_reducible]
noncomputable def BDFModuleCat.exteriorPowerFunctor [IsPDCFAlgebra 𝒜] (n : ℕ) :
    BDFModuleCat.{v} 𝒜 ⥤ BDFModuleCat.{max uR v} 𝒜 where
  obj M := BDFModuleCat.exteriorPowerObj M n
  map f := BDFModuleCat.exteriorPowerMap f n

@[simp] theorem BDFModuleCat.exteriorPowerFunctor_obj [IsPDCFAlgebra 𝒜] (n : ℕ)
    (M : BDFModuleCat.{v} 𝒜) :
    (BDFModuleCat.exteriorPowerFunctor.{v} (𝒜 := 𝒜) n).obj M =
      BDFModuleCat.exteriorPowerObj M n := by rfl
@[simp] theorem BDFModuleCat.exteriorPowerFunctor_map [IsPDCFAlgebra 𝒜] (n : ℕ)
    {M N : BDFModuleCat.{v} 𝒜} (f : M ⟶ N) :
    (BDFModuleCat.exteriorPowerFunctor.{v} (𝒜 := 𝒜) n).map f =
      BDFModuleCat.exteriorPowerMap f n := by rfl

end RTensorAndExteriorBDF
end TensorAndExteriorBDF

/-! ### Symmetric Monoidal Preadditive Structure on `CanonicalBDFModuleCat` -/

section MonoidalStructure
universe uk uΓ uR
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]

omit [DecidableEq Γ] [GradedAlgebra 𝒜] in
private theorem isHomogeneous_uliftModuleEquiv_regular :
    TauCeti.LinearMap.IsHomogeneous
      (ULift.moduleEquiv.{uR, uR, max uk uΓ} (R := R) (M := R)).toLinearMap
      (uliftPieces.{max uk uΓ} 𝒜) 𝒜 0 := by
  rw [isHomogeneous_zero_iff]; exact fun _ _ hx ↦ (mem_uliftPieces_iff 𝒜).mp hx

/-- Left unitor `ULift R ⊗[R] M ≅ M` in `CanonicalBDFModuleCat 𝒜`. -/
noncomputable def BDFModuleCat.canonicalLeftUnitor [IsPDCFAlgebra 𝒜]
    (M : CanonicalBDFModuleCat 𝒜) :
    BDFModuleCat.tensorObj (BDFModuleCat.regularObj 𝒜) M ≅ M :=
  BDFModuleCat.isoMk
    ((TensorProduct.congr (ULift.moduleEquiv.{uR, uR, max uk uΓ} (R := R) (M := R))
      (LinearEquiv.refl R M)).trans (TensorProduct.lid R M))
    fun g z hz ↦ by
      have hid : TauCeti.LinearMap.IsHomogeneous (LinearEquiv.refl R M).toLinearMap
          M.piece M.piece 0 := isHomogeneous_zero_iff.mpr fun _ _ hy ↦ hy
      have h1 := (isHomogeneous_zero_iff.mp (isHomogeneous_tensorProduct_map 𝒜
        isHomogeneous_uliftModuleEquiv_regular hid)) g z hz
      exact (isHomogeneous_zero_iff.mp (isHomogeneous_tensorProduct_lid 𝒜 M.piece)) g _ h1

/-- Right unitor `M ⊗[R] ULift R ≅ M` in `CanonicalBDFModuleCat 𝒜`. -/
noncomputable def BDFModuleCat.canonicalRightUnitor [IsPDCFAlgebra 𝒜]
    (M : CanonicalBDFModuleCat 𝒜) :
    BDFModuleCat.tensorObj M (BDFModuleCat.regularObj 𝒜) ≅ M :=
  BDFModuleCat.isoMk
    ((TensorProduct.congr (LinearEquiv.refl R M)
      (ULift.moduleEquiv.{uR, uR, max uk uΓ} (R := R) (M := R))).trans (TensorProduct.rid R M))
    fun g z hz ↦ by
      have hid : TauCeti.LinearMap.IsHomogeneous (LinearEquiv.refl R M).toLinearMap
          M.piece M.piece 0 := isHomogeneous_zero_iff.mpr fun _ _ hx ↦ hx
      have h1 := (isHomogeneous_zero_iff.mp (isHomogeneous_tensorProduct_map 𝒜
        hid isHomogeneous_uliftModuleEquiv_regular)) g z hz
      exact (isHomogeneous_zero_iff.mp (isHomogeneous_tensorProduct_rid 𝒜 M.piece)) g _ h1

/-- Associator `(L ⊗ M) ⊗ N ≅ L ⊗ (M ⊗ N)` in `CanonicalBDFModuleCat 𝒜`. -/
noncomputable def BDFModuleCat.canonicalAssociator (L M N : CanonicalBDFModuleCat 𝒜) :
    BDFModuleCat.tensorObj (BDFModuleCat.tensorObj L M) N ≅
      BDFModuleCat.tensorObj L (BDFModuleCat.tensorObj M N) :=
  BDFModuleCat.isoMk (TensorProduct.assoc R L M N)
    (isHomogeneous_zero_iff.mp (isHomogeneous_tensorProduct_assoc 𝒜 L.piece M.piece N.piece))

/-- Symmetry braiding `M ⊗ N ≅ N ⊗ M` in `CanonicalBDFModuleCat 𝒜`. -/
noncomputable def BDFModuleCat.canonicalBraiding (M N : CanonicalBDFModuleCat 𝒜) :
    BDFModuleCat.tensorObj M N ≅ BDFModuleCat.tensorObj N M :=
  BDFModuleCat.isoMk (TensorProduct.comm R M N)
    (isHomogeneous_zero_iff.mp (isHomogeneous_tensorProduct_comm 𝒜 M.piece N.piece))

@[simp] theorem BDFModuleCat.hom_canonicalLeftUnitor_hom [IsPDCFAlgebra 𝒜]
    (M : CanonicalBDFModuleCat 𝒜) :
    (BDFModuleCat.canonicalLeftUnitor M).hom.hom =
      ((TensorProduct.congr (ULift.moduleEquiv.{uR, uR, max uk uΓ} (R := R) (M := R))
        (LinearEquiv.refl R M)).trans (TensorProduct.lid R M)).toLinearMap :=
  BDFModuleCat.isoMk_hom_hom _ _
@[simp] theorem BDFModuleCat.hom_canonicalRightUnitor_hom [IsPDCFAlgebra 𝒜]
    (M : CanonicalBDFModuleCat 𝒜) :
    (BDFModuleCat.canonicalRightUnitor M).hom.hom =
      ((TensorProduct.congr (LinearEquiv.refl R M)
        (ULift.moduleEquiv.{uR, uR, max uk uΓ} (R := R) (M := R))).trans
          (TensorProduct.rid R M)).toLinearMap :=
  BDFModuleCat.isoMk_hom_hom _ _
@[simp] theorem BDFModuleCat.hom_canonicalAssociator_hom (L M N : CanonicalBDFModuleCat 𝒜) :
    (BDFModuleCat.canonicalAssociator L M N).hom.hom =
      (TensorProduct.assoc R L M N).toLinearMap := BDFModuleCat.isoMk_hom_hom _ _
@[simp] theorem BDFModuleCat.hom_canonicalAssociator_inv (L M N : CanonicalBDFModuleCat 𝒜) :
    (BDFModuleCat.canonicalAssociator L M N).inv.hom =
      (TensorProduct.assoc R L M N).symm.toLinearMap := BDFModuleCat.isoMk_inv_hom _ _
@[simp] theorem BDFModuleCat.hom_canonicalBraiding_hom (M N : CanonicalBDFModuleCat 𝒜) :
    (BDFModuleCat.canonicalBraiding M N).hom.hom = (TensorProduct.comm R M N).toLinearMap :=
  BDFModuleCat.isoMk_hom_hom _ _
@[simp] theorem BDFModuleCat.hom_canonicalBraiding_inv (M N : CanonicalBDFModuleCat 𝒜) :
    (BDFModuleCat.canonicalBraiding M N).inv.hom = (TensorProduct.comm R M N).symm.toLinearMap :=
  BDFModuleCat.isoMk_inv_hom _ _

noncomputable instance instMonoidalCategoryStructCanonicalBDFModuleCat
    [IsPDCFAlgebra 𝒜] : MonoidalCategoryStruct (CanonicalBDFModuleCat 𝒜) where
  tensorObj M N := BDFModuleCat.tensorObj M N
  whiskerLeft X {_ _} f := BDFModuleCat.tensorHom (𝟙 X) f
  whiskerRight {_ _} f Y := BDFModuleCat.tensorHom f (𝟙 Y)
  tensorHom f g := BDFModuleCat.tensorHom f g
  tensorUnit := BDFModuleCat.regularObj 𝒜
  associator := BDFModuleCat.canonicalAssociator
  leftUnitor := BDFModuleCat.canonicalLeftUnitor
  rightUnitor := BDFModuleCat.canonicalRightUnitor

@[simp] theorem CanonicalBDFModuleCat.tensorObj_carrier [IsPDCFAlgebra 𝒜]
    (M N : CanonicalBDFModuleCat 𝒜) :
    ((M ⊗ N : CanonicalBDFModuleCat 𝒜) : Type (max uk uΓ uR)) = (M ⊗[R] N) := by rfl
@[simp] theorem CanonicalBDFModuleCat.tensorObj_piece [IsPDCFAlgebra 𝒜]
    (M N : CanonicalBDFModuleCat 𝒜) :
    (M ⊗ N : CanonicalBDFModuleCat 𝒜).piece = tensorPieces 𝒜 M.piece N.piece := by rfl
@[simp] theorem CanonicalBDFModuleCat.tensorUnit_eq [IsPDCFAlgebra 𝒜] :
    (𝟙_ (CanonicalBDFModuleCat 𝒜)) = BDFModuleCat.regularObj 𝒜 := by rfl
@[simp] theorem CanonicalBDFModuleCat.hom_tensorHom [IsPDCFAlgebra 𝒜]
    {M M' N N' : CanonicalBDFModuleCat 𝒜} (f : M ⟶ M') (g : N ⟶ N') :
    (f ⊗ₘ g).hom = TensorProduct.map f.hom g.hom := BDFModuleCat.hom_tensorHom f g

@[simp] theorem CanonicalBDFModuleCat.hom_whiskerLeft [IsPDCFAlgebra 𝒜]
    (X : CanonicalBDFModuleCat 𝒜) {Y₁ Y₂ : CanonicalBDFModuleCat 𝒜} (f : Y₁ ⟶ Y₂) :
    (X ◁ f).hom = TensorProduct.map LinearMap.id f.hom := by
  change (BDFModuleCat.tensorHom (𝟙 X) f).hom = _
  rw [BDFModuleCat.hom_tensorHom, BDFModuleCat.hom_id]

@[simp] theorem CanonicalBDFModuleCat.hom_whiskerRight [IsPDCFAlgebra 𝒜]
    {X₁ X₂ : CanonicalBDFModuleCat 𝒜} (f : X₁ ⟶ X₂) (Y : CanonicalBDFModuleCat 𝒜) :
    (f ▷ Y).hom = TensorProduct.map f.hom LinearMap.id := by
  change (BDFModuleCat.tensorHom f (𝟙 Y)).hom = _
  rw [BDFModuleCat.hom_tensorHom, BDFModuleCat.hom_id]

@[simp] theorem CanonicalBDFModuleCat.hom_associator_hom [IsPDCFAlgebra 𝒜]
    (L M N : CanonicalBDFModuleCat 𝒜) :
    (α_ L M N).hom.hom = (TensorProduct.assoc R L M N).toLinearMap :=
  BDFModuleCat.hom_canonicalAssociator_hom L M N
@[simp] theorem CanonicalBDFModuleCat.hom_associator_inv [IsPDCFAlgebra 𝒜]
    (L M N : CanonicalBDFModuleCat 𝒜) :
    (α_ L M N).inv.hom = (TensorProduct.assoc R L M N).symm.toLinearMap :=
  BDFModuleCat.hom_canonicalAssociator_inv L M N
@[simp] theorem CanonicalBDFModuleCat.hom_leftUnitor_hom [IsPDCFAlgebra 𝒜]
    (M : CanonicalBDFModuleCat 𝒜) :
    (λ_ M).hom.hom =
      ((TensorProduct.congr (ULift.moduleEquiv.{uR, uR, max uk uΓ} (R := R) (M := R))
        (LinearEquiv.refl R M)).trans (TensorProduct.lid R M)).toLinearMap :=
  BDFModuleCat.hom_canonicalLeftUnitor_hom M
@[simp] theorem CanonicalBDFModuleCat.hom_rightUnitor_hom [IsPDCFAlgebra 𝒜]
    (M : CanonicalBDFModuleCat 𝒜) :
    (ρ_ M).hom.hom =
      ((TensorProduct.congr (LinearEquiv.refl R M)
        (ULift.moduleEquiv.{uR, uR, max uk uΓ} (R := R) (M := R))).trans
          (TensorProduct.rid R M)).toLinearMap :=
  BDFModuleCat.hom_canonicalRightUnitor_hom M

noncomputable instance instMonoidalCategoryCanonicalBDFModuleCat [IsPDCFAlgebra 𝒜] :
    MonoidalCategory (CanonicalBDFModuleCat 𝒜) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X₁ X₂ ↦ BDFModuleCat.tensorHom_id X₁ X₂)
    (id_tensorHom := fun _ {_ _} _ ↦ rfl)
    (tensorHom_id := fun {_ _} _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦
      (BDFModuleCat.tensorHom_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := fun _ _ _ ↦ BDFModuleCat.hom_ext <|
      TensorProduct.ext_threefold fun _ _ _ ↦ by
        simp only [BDFModuleCat.hom_comp, CanonicalBDFModuleCat.hom_tensorHom,
          CanonicalBDFModuleCat.hom_associator_hom, LinearMap.comp_apply]
        exact rfl)
    (leftUnitor_naturality := fun f ↦ BDFModuleCat.hom_ext <|
      TensorProduct.ext' fun r x ↦ by
        simp only [BDFModuleCat.hom_comp, CanonicalBDFModuleCat.hom_tensorHom,
          BDFModuleCat.hom_id, CanonicalBDFModuleCat.hom_leftUnitor_hom, LinearMap.comp_apply]
        exact (f.hom.map_smul r.down x).symm)
    (rightUnitor_naturality := fun f ↦ BDFModuleCat.hom_ext <|
      TensorProduct.ext' fun x r ↦ by
        simp only [BDFModuleCat.hom_comp, CanonicalBDFModuleCat.hom_tensorHom,
          BDFModuleCat.hom_id, CanonicalBDFModuleCat.hom_rightUnitor_hom, LinearMap.comp_apply]
        exact (f.hom.map_smul r.down x).symm)
    (pentagon := fun _ _ _ _ ↦ BDFModuleCat.hom_ext <|
      TensorProduct.ext_threefold fun wx _ _ ↦ by
        induction wx using TensorProduct.inductionOn with
        | tmul _ _ =>
          simp only [BDFModuleCat.hom_comp, CanonicalBDFModuleCat.hom_tensorHom,
            BDFModuleCat.hom_id, CanonicalBDFModuleCat.hom_associator_hom, LinearMap.comp_apply]
          exact rfl
        | add _ _ iha ihb => simp_all only [map_add, TensorProduct.add_tmul])
    (triangle := fun _ _ ↦ BDFModuleCat.hom_ext <|
      TensorProduct.ext_threefold fun x r y ↦ by
        simp only [BDFModuleCat.hom_comp, CanonicalBDFModuleCat.hom_tensorHom,
          BDFModuleCat.hom_id, CanonicalBDFModuleCat.hom_associator_hom,
          CanonicalBDFModuleCat.hom_leftUnitor_hom, CanonicalBDFModuleCat.hom_rightUnitor_hom,
          LinearMap.comp_apply]
        exact (TensorProduct.smul_tmul r.down x y).symm)

instance instMonoidalPreadditiveCanonicalBDFModuleCat [IsPDCFAlgebra 𝒜] :
    MonoidalPreadditive (CanonicalBDFModuleCat 𝒜) where
  whiskerLeft_zero := BDFModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ by simp)
  zero_whiskerRight := BDFModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ by simp)
  whiskerLeft_add f g := BDFModuleCat.hom_ext <| TensorProduct.ext' fun x y ↦ by
    simp only [CanonicalBDFModuleCat.hom_whiskerLeft, BDFModuleCat.hom_add, LinearMap.add_apply]
    exact TensorProduct.tmul_add x (f.hom y) (g.hom y)
  add_whiskerRight f g := BDFModuleCat.hom_ext <| TensorProduct.ext' fun x y ↦ by
    simp only [CanonicalBDFModuleCat.hom_whiskerRight, BDFModuleCat.hom_add, LinearMap.add_apply]
    exact TensorProduct.add_tmul (f.hom x) (g.hom x) y

noncomputable instance instBraidedCategoryCanonicalBDFModuleCat [IsPDCFAlgebra 𝒜] :
    BraidedCategory (CanonicalBDFModuleCat 𝒜) where
  braiding := BDFModuleCat.canonicalBraiding
  braiding_naturality_right _ {_ _} _ :=
    BDFModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ by
      simp only [BDFModuleCat.hom_comp, CanonicalBDFModuleCat.hom_whiskerLeft,
        CanonicalBDFModuleCat.hom_whiskerRight, BDFModuleCat.hom_canonicalBraiding_hom,
        LinearMap.comp_apply]
      exact rfl
  braiding_naturality_left {_ _} _ _ :=
    BDFModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ by
      simp only [BDFModuleCat.hom_comp, CanonicalBDFModuleCat.hom_whiskerLeft,
        CanonicalBDFModuleCat.hom_whiskerRight, BDFModuleCat.hom_canonicalBraiding_hom,
        LinearMap.comp_apply]
      exact rfl
  hexagon_forward _ _ _ :=
    BDFModuleCat.hom_ext <| TensorProduct.ext_threefold fun _ _ _ ↦ by
      simp only [BDFModuleCat.hom_comp, CanonicalBDFModuleCat.hom_whiskerLeft,
        CanonicalBDFModuleCat.hom_whiskerRight, CanonicalBDFModuleCat.hom_associator_hom,
        BDFModuleCat.hom_canonicalBraiding_hom, LinearMap.comp_apply]
      exact rfl
  hexagon_reverse _ _ _ := BDFModuleCat.hom_ext <| TensorProduct.ext' fun _ yz ↦ by
    induction yz using TensorProduct.inductionOn with
    | tmul _ _ =>
      simp only [BDFModuleCat.hom_comp, CanonicalBDFModuleCat.hom_whiskerLeft,
        CanonicalBDFModuleCat.hom_whiskerRight, CanonicalBDFModuleCat.hom_associator_inv,
        BDFModuleCat.hom_canonicalBraiding_hom, LinearMap.comp_apply]
      exact rfl
    | add _ _ iha ihb => simp_all only [map_add, TensorProduct.tmul_add]

@[simp] theorem CanonicalBDFModuleCat.hom_braiding_hom [IsPDCFAlgebra 𝒜]
    (M N : CanonicalBDFModuleCat 𝒜) :
    (β_ M N).hom.hom = (TensorProduct.comm R M N).toLinearMap :=
  BDFModuleCat.hom_canonicalBraiding_hom M N
@[simp] theorem CanonicalBDFModuleCat.hom_braiding_inv [IsPDCFAlgebra 𝒜]
    (M N : CanonicalBDFModuleCat 𝒜) :
    (β_ M N).inv.hom = (TensorProduct.comm R M N).symm.toLinearMap :=
  BDFModuleCat.hom_canonicalBraiding_inv M N

noncomputable instance instSymmetricCategoryCanonicalBDFModuleCat [IsPDCFAlgebra 𝒜] :
    SymmetricCategory (CanonicalBDFModuleCat 𝒜) where
  symmetry _ _ := BDFModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ by
    simp only [BDFModuleCat.hom_comp, BDFModuleCat.hom_id,
      CanonicalBDFModuleCat.hom_braiding_hom, LinearMap.comp_apply, LinearMap.id_apply]
    exact rfl

end MonoidalStructure

/-! ### $K$-Series, Unit Property of $\mathcal{H}_\Gamma(R)$, Shifts, and Exact Additivity -/

section KSeriesAndAdditivity
universe v w uk uΓ uR

section RegularUnitAndKSeries
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R]

/-- For a PDCF `Γ`-graded `k`-algebra `R`, `ℋ_Γ(R)` is supported inside `imageMonoid 𝒜`. -/
theorem hilbertSeries_regular_support_subset (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] :
    BDFSeries.support (hilbertSeries 𝒜 𝒜) ⊆ (imageMonoid 𝒜 : Set Γ) := by
  rw [support_hilbertSeries]; exact gradedSupport_subset_imageMonoid 𝒜

/-- Over a PDCF `Γ`-graded `k`-algebra `R`, `ℋ_Γ(R)` admits a multiplicative inverse lying in
`ConeSeries (imageMonoid 𝒜)`. -/
theorem exists_hilbertSeries_regular_inv_mem_coneSeries (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] :
    ∃ b : ConeSeries (imageMonoid 𝒜),
      hilbertSeries 𝒜 𝒜 * (b : BDFSeries (imageMonoid 𝒜)) = 1 :=
  BDFSeries.isUnit_and_inv_mem_coneSeries
    (IsPDCFAlgebra.pointed_imageMonoid (𝒜 := 𝒜))
    (IsPDCFAlgebra.downwardFinite_imageMonoid (𝒜 := 𝒜))
    (hilbertSeries 𝒜 𝒜)
    (by rw [← BDFSeries.support_def]; exact hilbertSeries_regular_support_subset 𝒜)
    (hilbertSeries_regular_zero 𝒜)

/-- Over a PDCF `Γ`-graded `k`-algebra `R`, `hilbertSeries 𝒜 𝒜` is a unit in
`BDFSeries (imageMonoid 𝒜)`. -/
theorem isUnit_hilbertSeries_regular (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] : IsUnit (hilbertSeries 𝒜 𝒜) := by
  obtain ⟨b, hb⟩ := exists_hilbertSeries_regular_inv_mem_coneSeries 𝒜
  exact IsUnit.of_mul_eq_one (b : BDFSeries (imageMonoid 𝒜)) hb

/-- The multiplicative inverse `ℋ_Γ(R)⁻¹` in `ConeSeries (imageMonoid 𝒜)` for a PDCF `Γ`-graded
`k`-algebra `R`. -/
noncomputable def hilbertSeriesRegularInv (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] : ConeSeries (imageMonoid 𝒜) :=
  (exists_hilbertSeries_regular_inv_mem_coneSeries 𝒜).choose

@[simp] theorem hilbertSeries_regular_mul_inv (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] :
    hilbertSeries 𝒜 𝒜 * (hilbertSeriesRegularInv 𝒜 : BDFSeries (imageMonoid 𝒜)) = 1 :=
  (exists_hilbertSeries_regular_inv_mem_coneSeries 𝒜).choose_spec
@[simp] theorem inv_mul_hilbertSeries_regular (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] :
    (hilbertSeriesRegularInv 𝒜 : BDFSeries (imageMonoid 𝒜)) * hilbertSeries 𝒜 𝒜 = 1 := by
  rw [mul_comm, hilbertSeries_regular_mul_inv]

/-- The $K$-series `𝒦_Γ(M) = ℋ_Γ(M) · ℋ_Γ(R)⁻¹` of a BDF `Γ`-graded module `ℳ` over a PDCF
`Γ`-graded `k`-algebra `R`. -/
noncomputable def kSeries (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]
    {M : Type*} [AddCommGroup M] [Module k M] (ℳ : Γ → Submodule k M) [IsBDFGraded 𝒜 ℳ] :
    BDFSeries (imageMonoid 𝒜) :=
  hilbertSeries 𝒜 ℳ * (hilbertSeriesRegularInv 𝒜 : BDFSeries (imageMonoid 𝒜))

theorem kSeries_def (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]
    {M : Type*} [AddCommGroup M] [Module k M] (ℳ : Γ → Submodule k M) [IsBDFGraded 𝒜 ℳ] :
    kSeries 𝒜 ℳ =
      hilbertSeries 𝒜 ℳ * (hilbertSeriesRegularInv 𝒜 : BDFSeries (imageMonoid 𝒜)) := by rfl
@[simp] theorem kSeries_mul_hilbertSeries_regular (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] {M : Type*} [AddCommGroup M] [Module k M] (ℳ : Γ → Submodule k M)
    [IsBDFGraded 𝒜 ℳ] : kSeries 𝒜 ℳ * hilbertSeries 𝒜 𝒜 = hilbertSeries 𝒜 ℳ := by
  rw [kSeries_def, mul_assoc, inv_mul_hilbertSeries_regular, mul_one]
@[simp] theorem kSeries_regular (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] :
    kSeries 𝒜 𝒜 = 1 := hilbertSeries_regular_mul_inv 𝒜

/-- Two BDF `Γ`-graded modules have the same $K$-series if and only if they have the same Hilbert
series. -/
theorem kSeries_eq_iff_hilbertSeries_eq (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (ℳ : Γ → Submodule k M) [IsBDFGraded 𝒜 ℳ] (𝒩 : Γ → Submodule k N) [IsBDFGraded 𝒜 𝒩] :
    kSeries 𝒜 ℳ = kSeries 𝒜 𝒩 ↔ hilbertSeries 𝒜 ℳ = hilbertSeries 𝒜 𝒩 :=
  ⟨fun h ↦ by
      simpa only [kSeries_mul_hilbertSeries_regular] using congrArg (· * hilbertSeries 𝒜 𝒜) h,
    fun h ↦ by rw [kSeries_def, kSeries_def, h]⟩

@[simp] theorem kSeries_uliftPieces (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]
    {M : Type*} [AddCommGroup M] [Module k M] (ℳ : Γ → Submodule k M) [IsBDFGraded 𝒜 ℳ] :
    kSeries 𝒜 (uliftPieces.{w} ℳ) = kSeries 𝒜 ℳ := by
  rw [kSeries_def, kSeries_def, hilbertSeries_uliftPieces]

@[simp] theorem kSeries_prodPieces (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]
    {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (ℳ : Γ → Submodule k M) [IsBDFGraded 𝒜 ℳ] (𝒩 : Γ → Submodule k N) [IsBDFGraded 𝒜 𝒩] :
    kSeries 𝒜 (prodPieces ℳ 𝒩) = kSeries 𝒜 ℳ + kSeries 𝒜 𝒩 := by
  rw [kSeries_def, kSeries_def, kSeries_def, hilbertSeries_prodPieces, add_mul]

/-- $K$-series of a shifted BDF module `M(g)`: `𝒦_Γ(M(g)) = t^{-g} 𝒦_Γ(M)`. -/
theorem kSeries_shift (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]
    {M : Type*} [AddCommGroup M] [Module k M] (ℳ : Γ → Submodule k M) [IsBDFGraded 𝒜 ℳ]
    (g : Γ) :
    kSeries 𝒜 (shiftPieces ℳ g) = BDFSeries.tPow (imageMonoid 𝒜) (-g) * kSeries 𝒜 ℳ := by
  rw [kSeries_def, kSeries_def, hilbertSeries_shift, mul_assoc]

/-- $K$-series of a negatively shifted BDF module `M(-g)`: `𝒦_Γ(M(-g)) = t^g 𝒦_Γ(M)`. -/
theorem kSeries_shift_neg (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]
    {M : Type*} [AddCommGroup M] [Module k M] (ℳ : Γ → Submodule k M) [IsBDFGraded 𝒜 ℳ]
    (g : Γ) :
    kSeries 𝒜 (shiftPieces ℳ (-g)) = BDFSeries.tPow (imageMonoid 𝒜) g * kSeries 𝒜 ℳ := by
  rw [kSeries_def, kSeries_def, hilbertSeries_shift_neg, mul_assoc]

/-- The $K$-series of a negatively shifted free rank-one module `R(-g)` is `t^g`. -/
@[simp] theorem kSeries_regular_shift_neg (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] (g : Γ) :
    kSeries 𝒜 (shiftPieces 𝒜 (-g)) = BDFSeries.tPow (imageMonoid 𝒜) g := by
  rw [kSeries_shift_neg, kSeries_regular, mul_one]

end RegularUnitAndKSeries

section CatKSeriesAndExact
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]

/-- The $K$-series of a bundled object `M : BDFModuleCat 𝒜`. -/
noncomputable def BDFModuleCat.kSeries [IsPDCFAlgebra 𝒜] (M : BDFModuleCat.{v} 𝒜) :
    BDFSeries (imageMonoid 𝒜) := Papers.arxiv_2304_06932.kSeries 𝒜 M.piece

theorem BDFModuleCat.kSeries_def [IsPDCFAlgebra 𝒜] (M : BDFModuleCat.{v} 𝒜) :
    BDFModuleCat.kSeries M = Papers.arxiv_2304_06932.kSeries 𝒜 M.piece := by rfl
theorem BDFModuleCat.kSeries_eq_hilbertSeries_mul_inv [IsPDCFAlgebra 𝒜]
    (M : BDFModuleCat.{v} 𝒜) :
    BDFModuleCat.kSeries M = BDFModuleCat.hilbertSeries M *
      (hilbertSeriesRegularInv 𝒜 : BDFSeries (imageMonoid 𝒜)) := by
  rw [BDFModuleCat.kSeries_def, Papers.arxiv_2304_06932.kSeries_def,
    BDFModuleCat.hilbertSeries_def]

/-- Isomorphic objects in `BDFModuleCat 𝒜` have equal $K$-series. -/
theorem BDFModuleCat.kSeries_congr [IsPDCFAlgebra 𝒜] {M N : BDFModuleCat.{v} 𝒜} (e : M ≅ N) :
    BDFModuleCat.kSeries M = BDFModuleCat.kSeries N := by
  rw [BDFModuleCat.kSeries_eq_hilbertSeries_mul_inv,
    BDFModuleCat.kSeries_eq_hilbertSeries_mul_inv, BDFModuleCat.hilbertSeries_congr e]

@[simp] theorem BDFModuleCat.kSeries_uliftObj [IsPDCFAlgebra 𝒜] (M : BDFModuleCat.{v} 𝒜) :
    BDFModuleCat.kSeries (BDFModuleCat.uliftObj.{w, v} M) = BDFModuleCat.kSeries M := by
  rw [BDFModuleCat.kSeries_eq_hilbertSeries_mul_inv,
    BDFModuleCat.kSeries_eq_hilbertSeries_mul_inv, BDFModuleCat.hilbertSeries_uliftObj]
@[simp] theorem BDFModuleCat.kSeries_zeroObj [IsPDCFAlgebra 𝒜] :
    BDFModuleCat.kSeries (BDFModuleCat.zeroObj.{v} (𝒜 := 𝒜)) = 0 := by
  rw [BDFModuleCat.kSeries_eq_hilbertSeries_mul_inv, BDFModuleCat.hilbertSeries_zeroObj, zero_mul]
@[simp] theorem BDFModuleCat.kSeries_regular [IsPDCFAlgebra 𝒜] :
    BDFModuleCat.kSeries (BDFModuleCat.regular 𝒜) = 1 :=
  Papers.arxiv_2304_06932.kSeries_regular 𝒜
theorem BDFModuleCat.kSeries_regularObj [IsPDCFAlgebra 𝒜] :
    BDFModuleCat.kSeries (BDFModuleCat.regularObj 𝒜) = 1 := by
  change BDFModuleCat.kSeries (BDFModuleCat.uliftObj (BDFModuleCat.regular 𝒜)) = 1
  rw [BDFModuleCat.kSeries_uliftObj, BDFModuleCat.kSeries_regular]

theorem BDFModuleCat.kSeries_eq_iff_hilbertSeries_eq [IsPDCFAlgebra 𝒜]
    (M N : BDFModuleCat.{v} 𝒜) :
    BDFModuleCat.kSeries M = BDFModuleCat.kSeries N ↔
      BDFModuleCat.hilbertSeries M = BDFModuleCat.hilbertSeries N :=
  Papers.arxiv_2304_06932.kSeries_eq_iff_hilbertSeries_eq 𝒜 M.piece N.piece

theorem BDFModuleCat.kSeries_shiftObj [IsPDCFAlgebra 𝒜] (M : BDFModuleCat.{v} 𝒜) (g : Γ) :
    BDFModuleCat.kSeries (M.shiftObj g) =
      BDFSeries.tPow (imageMonoid 𝒜) (-g) * BDFModuleCat.kSeries M :=
  kSeries_shift 𝒜 M.piece g
theorem BDFModuleCat.kSeries_shiftObj_neg [IsPDCFAlgebra 𝒜] (M : BDFModuleCat.{v} 𝒜) (g : Γ) :
    BDFModuleCat.kSeries (M.shiftObj (-g)) =
      BDFSeries.tPow (imageMonoid 𝒜) g * BDFModuleCat.kSeries M :=
  kSeries_shift_neg 𝒜 M.piece g
theorem BDFModuleCat.kSeries_regularObj_shiftObj_neg [IsPDCFAlgebra 𝒜] (g : Γ) :
    BDFModuleCat.kSeries ((BDFModuleCat.regularObj 𝒜).shiftObj (-g)) =
      BDFSeries.tPow (imageMonoid 𝒜) g := by
  rw [BDFModuleCat.kSeries_shiftObj_neg, BDFModuleCat.kSeries_regularObj, mul_one]
@[simp] theorem BDFModuleCat.kSeries_prodObj [IsPDCFAlgebra 𝒜] (M N : BDFModuleCat.{v} 𝒜) :
    BDFModuleCat.kSeries (BDFModuleCat.prodObj M N) =
      BDFModuleCat.kSeries M + BDFModuleCat.kSeries N :=
  kSeries_prodPieces 𝒜 M.piece N.piece

/-- Additivity of the Hilbert function on any short exact sequence in `BDFModuleCat 𝒜`. -/
theorem BDFModuleCat.hilbertFun_shortExact
    {S : CategoryTheory.ShortComplex (BDFModuleCat.{v} 𝒜)} (hS : S.ShortExact) (g : Γ) :
    BDFModuleCat.hilbertFun S.X₂ g =
      BDFModuleCat.hilbertFun S.X₁ g + BDFModuleCat.hilbertFun S.X₃ g := by
  obtain ⟨hinj, hsurj, hexact⟩ := (BDFModuleCat.shortExact_iff S).mp hS
  have : Module.Finite k (S.X₁.piece g) := isFiniteDimGraded_iff.mp S.X₁.isBDF.finiteDimGraded g
  have : Module.Finite k (S.X₂.piece g) := isFiniteDimGraded_iff.mp S.X₂.isBDF.finiteDimGraded g
  have : Module.Finite k (S.X₃.piece g) := isFiniteDimGraded_iff.mp S.X₃.isBDF.finiteDimGraded g
  let φg := homogeneousPieceMap S.f.hom S.f.isHomogeneous g
  let ψg := homogeneousPieceMap S.g.hom S.g.isHomogeneous g
  have hinj_g : Function.Injective φg :=
    (injective_iff_injective_homogeneousPieceMap S.f.isHomogeneous).mp hinj g
  have hsurj_g : Function.Surjective ψg :=
    (surjective_iff_surjective_homogeneousPieceMap S.g.isHomogeneous).mp hsurj g
  have hexact_g : Function.Exact φg ψg :=
    (exact_iff_exact_homogeneousPieceMap S.f.isHomogeneous S.g.isHomogeneous).mp hexact g
  have hrn := LinearMap.finrank_range_add_finrank_ker ψg
  rw [LinearMap.range_eq_top.mpr hsurj_g, finrank_top, hexact_g.linearMap_ker_eq,
    ← (LinearEquiv.ofInjective φg hinj_g).finrank_eq, add_comm] at hrn
  exact hrn.symm

/-- Additivity of Hilbert series on short exact sequences in `BDFModuleCat 𝒜`:
`ℋ_Γ(X₂) = ℋ_Γ(X₁) + ℋ_Γ(X₃)`. -/
theorem BDFModuleCat.hilbertSeries_shortExact
    {S : CategoryTheory.ShortComplex (BDFModuleCat.{v} 𝒜)} (hS : S.ShortExact) :
    BDFModuleCat.hilbertSeries S.X₂ =
      BDFModuleCat.hilbertSeries S.X₁ + BDFModuleCat.hilbertSeries S.X₃ := by
  ext g
  simpa only [BDFSeries.add_apply, BDFModuleCat.hilbertSeries_apply,
    ← BDFModuleCat.hilbertFun_apply, ← Nat.cast_add, Int.natCast_inj] using
      BDFModuleCat.hilbertFun_shortExact hS g

/-- Alternating-sum vanishing of Hilbert series on short exact sequences in `BDFModuleCat 𝒜`:
`ℋ_Γ(X₁) - ℋ_Γ(X₂) + ℋ_Γ(X₃) = 0`. -/
theorem BDFModuleCat.hilbertSeries_sub_add_eq_zero_of_shortExact
    {S : CategoryTheory.ShortComplex (BDFModuleCat.{v} 𝒜)} (hS : S.ShortExact) :
    BDFModuleCat.hilbertSeries S.X₁ - BDFModuleCat.hilbertSeries S.X₂ +
      BDFModuleCat.hilbertSeries S.X₃ = 0 := by
  rw [BDFModuleCat.hilbertSeries_shortExact hS]; abel

/-- Additivity of $K$-series on short exact sequences in `BDFModuleCat 𝒜`:
`𝒦_Γ(X₂) = 𝒦_Γ(X₁) + 𝒦_Γ(X₃)`. -/
theorem BDFModuleCat.kSeries_shortExact [IsPDCFAlgebra 𝒜]
    {S : CategoryTheory.ShortComplex (BDFModuleCat.{v} 𝒜)} (hS : S.ShortExact) :
    BDFModuleCat.kSeries S.X₂ = BDFModuleCat.kSeries S.X₁ + BDFModuleCat.kSeries S.X₃ := by
  rw [BDFModuleCat.kSeries_eq_hilbertSeries_mul_inv,
    BDFModuleCat.kSeries_eq_hilbertSeries_mul_inv,
    BDFModuleCat.kSeries_eq_hilbertSeries_mul_inv,
    BDFModuleCat.hilbertSeries_shortExact hS, add_mul]

/-- Alternating-sum vanishing of $K$-series on short exact sequences in `BDFModuleCat 𝒜`:
`𝒦_Γ(X₁) - 𝒦_Γ(X₂) + 𝒦_Γ(X₃) = 0`. -/
theorem BDFModuleCat.kSeries_sub_add_eq_zero_of_shortExact [IsPDCFAlgebra 𝒜]
    {S : CategoryTheory.ShortComplex (BDFModuleCat.{v} 𝒜)} (hS : S.ShortExact) :
    BDFModuleCat.kSeries S.X₁ - BDFModuleCat.kSeries S.X₂ +
      BDFModuleCat.kSeries S.X₃ = 0 := by
  rw [BDFModuleCat.kSeries_shortExact hS]; abel

/-- Additivity of Hilbert series on binary biproducts `M ⊞ N` in `BDFModuleCat 𝒜`. -/
@[simp] theorem BDFModuleCat.hilbertSeries_biprod (M N : BDFModuleCat.{v} 𝒜) :
    BDFModuleCat.hilbertSeries (M ⊞ N) =
      BDFModuleCat.hilbertSeries M + BDFModuleCat.hilbertSeries N :=
  (BDFModuleCat.hilbertSeries_congr
    (Limits.IsLimit.conePointUniqueUpToIso (BinaryBiproduct.isLimit M N)
      (BDFModuleCat.prodBinaryFanIsLimit M N))).trans (BDFModuleCat.hilbertSeries_prodObj M N)

/-- Additivity of $K$-series on binary biproducts `M ⊞ N` in `BDFModuleCat 𝒜`. -/
@[simp] theorem BDFModuleCat.kSeries_biprod [IsPDCFAlgebra 𝒜] (M N : BDFModuleCat.{v} 𝒜) :
    BDFModuleCat.kSeries (M ⊞ N) = BDFModuleCat.kSeries M + BDFModuleCat.kSeries N := by
  rw [BDFModuleCat.kSeries_eq_hilbertSeries_mul_inv,
    BDFModuleCat.kSeries_eq_hilbertSeries_mul_inv,
    BDFModuleCat.kSeries_eq_hilbertSeries_mul_inv,
    BDFModuleCat.hilbertSeries_biprod, add_mul]

end CatKSeriesAndExact
end KSeriesAndAdditivity

end Papers.arxiv_2304_06932
