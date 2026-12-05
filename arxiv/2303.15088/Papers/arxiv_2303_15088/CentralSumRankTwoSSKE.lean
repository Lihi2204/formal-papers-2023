module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahem Yakzan Hasan, Rudra Narayan Padhan,
   "Finite-dimensional nilpotent Lie superalgebras of class two and skew-supersymmetric bilinear
   maps", arXiv:2303.15088, https://arxiv.org/abs/2303.15088. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.15088/README.md.
-/

public import Papers.arxiv_2303_15088.CategoryEquivalence
public import Papers.arxiv_2303_15088.CentralSumSSKE
public import Papers.arxiv_2303_15088.SSKEMultiplierEpicenter
public import Papers.arxiv_2303_15088.HeisenbergClassification
public import Papers.arxiv_2303_15088.HeisenbergDecomposition

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Central Sums of Rank-Two Generalized Heisenberg Lie Superalgebras: SSKE and `\label{the3.20}`

Formalization of Section 3 (`\label{lem3.15}` and `\label{the3.20}`) of Ibrahem Yakzan Hasan and
Rudra Narayan Padhan, "Finite-dimensional nilpotent Lie superalgebras of class two and
skew-supersymmetric bilinear maps" (`arXiv:2303.15088`), together with formal counterexamples to
the unguarded statement of Lemma `\label{lem3.15}`:

- `IsCentralSum` projection lemmas and `derivedSubmodule_eq_sup_of_isCentralSum`,
  `derivedSubmodule_directProdGrading`, `centerSubmodule_directProdGrading`.
- `centralSum_toSSKEObj_decomposable`,
  `isNonDegenerateBilinear_toSSKEObj_of_isGeneralizedHeisenberg`,
  `centralSum_toSSKEObj_decomposable_W₁`, `centralSum_toSSKEObj_decomposable_W₂`: decomposability
  and nondegeneracy of `toSSKEObj L` for a central sum `L = H ⋄ K` with non-central summands.
- `lem3_15_part2` and `lem3_15_part1`: sharp repaired forms of Lemma `\label{lem3.15}` (requiring
  non-central summands for decomposability of `f_L`, and `H ⊓ K ≤ [H, H] ⊓ [K, K]` for `H` and
  `K` to inherit the generalized Heisenberg property).
- `counterexample_lem3_15_part1` and `counterexample_lem3_15_part2`: concrete rank-`2`
  counterexamples over `ℚ` showing that both parts of Lemma `\label{lem3.15}` fail without those
  hypotheses.
- `Iso.prod` and `the3_20`: Theorem `\label{the3.20}` decomposing the epicenter and classifying
  `L_f` into the three even/odd Heisenberg direct-product types when `dim W = 2` and
  `dim W₁ = dim W₂ = 1`.
-/

public section

namespace Papers.arxiv_2303_15088

open Superalgebra
open LieSuperalgebra hiding Module Subalgebra Equiv

universe u

/-! ### Central-Sum and Direct-Product Structural Lemmas -/

section CentralSumProjections

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
variable {H K : Submodule R L}

/-- The left summand of a central sum is a graded submodule. -/
theorem IsCentralSum.isGradedSubmodule_left (hHK : IsCentralSum ℒ H K) :
    Superalgebra.IsGradedSubmodule ℒ H :=
  ((isCentralSum_iff ℒ).mp hHK).1

/-- The right summand of a central sum is a graded submodule. -/
theorem IsCentralSum.isGradedSubmodule_right (hHK : IsCentralSum ℒ H K) :
    Superalgebra.IsGradedSubmodule ℒ K :=
  ((isCentralSum_iff ℒ).mp hHK).2.1

/-- The left summand of a central sum is closed under the superbracket. -/
theorem IsCentralSum.bracket_mem_left (hHK : IsCentralSum ℒ H K) :
    ∀ x ∈ H, ∀ y ∈ H, bracket ℒ x y ∈ H :=
  ((isCentralSum_iff ℒ).mp hHK).2.2.1

/-- The right summand of a central sum is closed under the superbracket. -/
theorem IsCentralSum.bracket_mem_right (hHK : IsCentralSum ℒ H K) :
    ∀ x ∈ K, ∀ y ∈ K, bracket ℒ x y ∈ K :=
  ((isCentralSum_iff ℒ).mp hHK).2.2.2.1

/-- The two summands of a central sum span the ambient Lie superalgebra. -/
theorem IsCentralSum.sup_eq_top (hHK : IsCentralSum ℒ H K) : H ⊔ K = ⊤ :=
  ((isCentralSum_iff ℒ).mp hHK).2.2.2.2.1

/-- Elements of the two summands of a central sum supercommute. -/
theorem IsCentralSum.bracket_eq_zero (hHK : IsCentralSum ℒ H K) :
    ∀ h ∈ H, ∀ k ∈ K, bracket ℒ h k = 0 :=
  ((isCentralSum_iff ℒ).mp hHK).2.2.2.2.2.1

/-- The intersection of the two summands of a central sum is contained in the center. -/
theorem IsCentralSum.inf_le_center (hHK : IsCentralSum ℒ H K) :
    H ⊓ K ≤ centerSubmodule ℒ :=
  ((isCentralSum_iff ℒ).mp hHK).2.2.2.2.2.2

end CentralSumProjections

/-- The image of the derived submodule of a graded subsuperalgebra lies in the ambient derived
submodule. -/
theorem map_subtype_derivedSubmodule_le {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {S : Submodule R L} (hS : IsGradedSubmodule ℒ S)
    (hbr : ∀ x ∈ S, ∀ y ∈ S, bracket ℒ x y ∈ S) :
    let _ := decompositionSubGrading ℒ hS
    let _ := LieSuperalgebra.subalgebra ℒ hS hbr
    (derivedSubmodule (subGrading ℒ S)).map S.subtype ≤ derivedSubmodule ℒ := by
  let _ := decompositionSubGrading ℒ hS
  let _ := LieSuperalgebra.subalgebra ℒ hS hbr
  refine Submodule.map_le_iff_le_comap.mpr ((derivedSubmodule_le_iff _).mpr fun x y ↦ ?_)
  change ((LieSuperalgebra.subalgebra ℒ hS hbr).bracket x y : L) ∈ derivedSubmodule ℒ
  rw [coe_subalgebra_bracket]
  exact bracket_mem_derivedSubmodule ℒ x.1 y.1

/-- For a central sum `L = H ⋄ K`, `[L, L] = [H, H] ⊔ [K, K]`. -/
theorem derivedSubmodule_eq_sup_of_isCentralSum {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {H K : Submodule R L} (hHK : IsCentralSum ℒ H K) :
    let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_left
    let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_left hHK.bracket_mem_left
    let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_right
    let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_right hHK.bracket_mem_right
    derivedSubmodule ℒ =
      (derivedSubmodule (subGrading ℒ H)).map H.subtype ⊔
        (derivedSubmodule (subGrading ℒ K)).map K.subtype := by
  let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_left
  let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_left hHK.bracket_mem_left
  let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_right
  let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_right hHK.bracket_mem_right
  refine le_antisymm ?_
    (sup_le (map_subtype_derivedSubmodule_le ℒ hHK.isGradedSubmodule_left hHK.bracket_mem_left)
      (map_subtype_derivedSubmodule_le ℒ hHK.isGradedSubmodule_right hHK.bracket_mem_right))
  rw [derivedSubmodule_le_iff]
  intro x y
  have hx : x ∈ H ⊔ K := by rw [hHK.sup_eq_top]; trivial
  have hy : y ∈ H ⊔ K := by rw [hHK.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hx with ⟨h₁, hh₁, k₁, hk₁, rfl⟩
  rcases Submodule.mem_sup.mp hy with ⟨h₂, hh₂, k₂, hk₂, rfl⟩
  have h12 : bracket ℒ h₁ k₂ = 0 := hHK.bracket_eq_zero h₁ hh₁ k₂ hk₂
  have h21 : bracket ℒ k₁ h₂ = 0 := hHK.symm.bracket_eq_zero k₁ hk₁ h₂ hh₂
  have hbr : bracket ℒ (h₁ + k₁) (h₂ + k₂) = bracket ℒ h₁ h₂ + bracket ℒ k₁ k₂ := by
    simp only [map_add, LinearMap.add_apply, h12, h21, add_zero, zero_add]
  rw [hbr]
  exact Submodule.add_mem_sup
    ⟨bracket (subGrading ℒ H) ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩, bracket_mem_derivedSubmodule _ _ _,
      coe_subalgebra_bracket ℒ hHK.isGradedSubmodule_left hHK.bracket_mem_left ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩⟩
    ⟨bracket (subGrading ℒ K) ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩, bracket_mem_derivedSubmodule _ _ _,
      coe_subalgebra_bracket ℒ hHK.isGradedSubmodule_right hHK.bracket_mem_right
        ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩⟩

/-- The derived submodule of a direct product of Lie superalgebras is the product of their derived
submodules. -/
theorem derivedSubmodule_directProdGrading {R L₁ L₂ : Type*} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    (ℒ₁ : ZMod 2 → Submodule R L₁) (ℒ₂ : ZMod 2 → Submodule R L₂)
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] :
    let _ := decompositionDirectProdGrading ℒ₁ ℒ₂
    let _ := LieSuperalgebra.prod ℒ₁ ℒ₂
    derivedSubmodule (directProdGrading ℒ₁ ℒ₂) =
      (derivedSubmodule ℒ₁).prod (derivedSubmodule ℒ₂) := by
  let _ := decompositionDirectProdGrading ℒ₁ ℒ₂
  let _ := LieSuperalgebra.prod ℒ₁ ℒ₂
  refine le_antisymm ((derivedSubmodule_le_iff _).mpr fun x y ↦ ?_) ?_
  · change (LieSuperalgebra.prod ℒ₁ ℒ₂).bracket x y ∈ _
    rw [prod_bracket_apply]
    exact ⟨bracket_mem_derivedSubmodule ℒ₁ x.1 y.1, bracket_mem_derivedSubmodule ℒ₂ x.2 y.2⟩
  · rintro ⟨d₁, d₂⟩ ⟨hd₁, hd₂⟩
    have h1_le : (derivedSubmodule ℒ₁).map (LinearMap.inl R L₁ L₂) ≤
        derivedSubmodule (directProdGrading ℒ₁ ℒ₂) := by
      rw [Submodule.map_le_iff_le_comap, derivedSubmodule_le_iff]
      intro a b
      change (bracket ℒ₁ a b, (0 : L₂)) ∈ derivedSubmodule (directProdGrading ℒ₁ ℒ₂)
      have hbr : ((bracket ℒ₁ a b, (0 : L₂)) : L₁ × L₂) =
          (LieSuperalgebra.prod ℒ₁ ℒ₂).bracket (a, 0) (b, 0) := by
        rw [prod_bracket_apply]; simp
      rw [hbr]
      exact bracket_mem_derivedSubmodule (directProdGrading ℒ₁ ℒ₂) (a, 0) (b, 0)
    have h2_le : (derivedSubmodule ℒ₂).map (LinearMap.inr R L₁ L₂) ≤
        derivedSubmodule (directProdGrading ℒ₁ ℒ₂) := by
      rw [Submodule.map_le_iff_le_comap, derivedSubmodule_le_iff]
      intro a b
      change ((0 : L₁), bracket ℒ₂ a b) ∈ derivedSubmodule (directProdGrading ℒ₁ ℒ₂)
      have hbr : (((0 : L₁), bracket ℒ₂ a b) : L₁ × L₂) =
          (LieSuperalgebra.prod ℒ₁ ℒ₂).bracket (0, a) (0, b) := by
        rw [prod_bracket_apply]; simp
      rw [hbr]
      exact bracket_mem_derivedSubmodule (directProdGrading ℒ₁ ℒ₂) (0, a) (0, b)
    have h1 : (d₁, (0 : L₂)) ∈ derivedSubmodule (directProdGrading ℒ₁ ℒ₂) :=
      h1_le ⟨d₁, hd₁, rfl⟩
    have h2 : ((0 : L₁), d₂) ∈ derivedSubmodule (directProdGrading ℒ₁ ℒ₂) :=
      h2_le ⟨d₂, hd₂, rfl⟩
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using add_mem h1 h2

/-- The center of a direct product of Lie superalgebras is the product of their centers. -/
theorem centerSubmodule_directProdGrading {R L₁ L₂ : Type*} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    (ℒ₁ : ZMod 2 → Submodule R L₁) (ℒ₂ : ZMod 2 → Submodule R L₂)
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] :
    let _ := decompositionDirectProdGrading ℒ₁ ℒ₂
    let _ := LieSuperalgebra.prod ℒ₁ ℒ₂
    centerSubmodule (directProdGrading ℒ₁ ℒ₂) =
      (centerSubmodule ℒ₁).prod (centerSubmodule ℒ₂) := by
  let _ := decompositionDirectProdGrading ℒ₁ ℒ₂
  let _ := LieSuperalgebra.prod ℒ₁ ℒ₂
  ext ⟨z₁, z₂⟩
  simp only [mem_centerSubmodule_iff, Submodule.mem_prod]
  refine ⟨fun h ↦ ⟨fun a ↦ ?_, fun b ↦ ?_⟩, fun ⟨h1, h2⟩ ⟨a, b⟩ ↦ ?_⟩
  · have h' := h (a, 0)
    change (LieSuperalgebra.prod ℒ₁ ℒ₂).bracket (z₁, z₂) (a, 0) = 0 at h'
    rw [prod_bracket_apply] at h'
    exact congrArg Prod.fst h'
  · have h' := h (0, b)
    change (LieSuperalgebra.prod ℒ₁ ℒ₂).bracket (z₁, z₂) (0, b) = 0 at h'
    rw [prod_bracket_apply] at h'
    exact congrArg Prod.snd h'
  · change (LieSuperalgebra.prod ℒ₁ ℒ₂).bracket (z₁, z₂) (a, b) = 0
    rw [prod_bracket_apply]
    exact Prod.ext (h1 a) (h2 b)

/-! ### Lemma `\label{lem3.15}` and Counterexamples -/

section Lemma3_15

/-- For a generalized Heisenberg Lie superalgebra `L : SN2Obj F`, the associated bilinear map
`(toSSKEObj L).f` is nondegenerate. -/
theorem isNonDegenerateBilinear_toSSKEObj_of_isGeneralizedHeisenberg
    {F : Type u} [Field F] (L : SN2Obj.{u} F) (hGH : IsGeneralizedHeisenberg L.grading) :
    IsNonDegenerateBilinear (toSSKEObj L).f := by
  rw [(toSSKEObj L).skewSuperSymmetric.isNonDegenerateBilinear_iff_left
    (toSSKEObj L).gradingPreserving]
  intro u hu
  rcases Submodule.Quotient.mk_surjective (derivedSubmodule L.grading) u with ⟨x, rfl⟩
  change Submodule.Quotient.mk x = (0 : L.carrier ⧸ derivedSubmodule L.grading)
  rw [Submodule.Quotient.mk_eq_zero, ← ((isGeneralizedHeisenberg_iff L.grading).mp hGH).2,
    mem_centerSubmodule_iff]
  intro y
  have hy := congrArg Subtype.val (hu ((derivedSubmodule L.grading).mkQ y))
  change (((toSSKEBilinearMap L) (Submodule.Quotient.mk x)
    (Submodule.Quotient.mk y) : ↥(derivedSubmodule L.grading)) : L.carrier) = 0 at hy
  simpa only [toSSKEBilinearMap_mkQ] using hy

private lemma span_toSSKEObj_map_mkQ_eq {F : Type u} [Field F] (L : SN2Obj.{u} F)
    {S : Submodule F L.carrier} (hS : IsGradedSubmodule L.grading S)
    (hbr : ∀ x ∈ S, ∀ y ∈ S, bracket L.grading x y ∈ S) :
    let _ := decompositionSubGrading L.grading hS
    let _ := LieSuperalgebra.subalgebra L.grading hS hbr
    Submodule.span F {w : (toSSKEObj L).W |
      ∃ u ∈ S.map (derivedSubmodule L.grading).mkQ,
      ∃ v ∈ S.map (derivedSubmodule L.grading).mkQ,
      (toSSKEObj L).f u v = w} =
      ((derivedSubmodule (subGrading L.grading S)).map S.subtype).comap
        (derivedSubmodule L.grading).subtype := by
  let _ := decompositionSubGrading L.grading hS
  let _ := LieSuperalgebra.subalgebra L.grading hS hbr
  let D := derivedSubmodule L.grading
  let W_S : Submodule F ↥D := Submodule.span F {w : ↥D |
    ∃ u ∈ S.map D.mkQ, ∃ v ∈ S.map D.mkQ, (toSSKEObj L).f u v = w}
  change W_S = _
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨u, ⟨x, hx, rfl⟩, v, ⟨y, hy, rfl⟩, rfl⟩
    change (((toSSKEBilinearMap L) (Submodule.Quotient.mk x)
      (Submodule.Quotient.mk y) : ↥D) : L.carrier) ∈
      (derivedSubmodule (subGrading L.grading S)).map S.subtype
    rw [toSSKEBilinearMap_mkQ]
    exact ⟨bracket (subGrading L.grading S) ⟨x, hx⟩ ⟨y, hy⟩,
      bracket_mem_derivedSubmodule _ _ _, coe_subalgebra_bracket L.grading hS hbr ⟨x, hx⟩ ⟨y, hy⟩⟩
  · have hle : (derivedSubmodule (subGrading L.grading S)).map S.subtype ≤
        W_S.map D.subtype := by
      rw [Submodule.map_le_iff_le_comap, derivedSubmodule_le_iff]
      intro x y
      have hmem : ((toSSKEObj L).f (D.mkQ x.1) (D.mkQ y.1) : ↥D) ∈ W_S :=
        Submodule.subset_span ⟨D.mkQ x.1, Submodule.mem_map_of_mem x.2,
          D.mkQ y.1, Submodule.mem_map_of_mem y.2, rfl⟩
      refine ⟨((toSSKEObj L).f (D.mkQ x.1) (D.mkQ y.1) : ↥D), hmem, ?_⟩
      change (((toSSKEBilinearMap L) (Submodule.Quotient.mk x.1)
        (Submodule.Quotient.mk y.1) : ↥D) : L.carrier) =
        ((LieSuperalgebra.subalgebra L.grading hS hbr).bracket x y : L.carrier)
      rw [toSSKEBilinearMap_mkQ, coe_subalgebra_bracket]
    intro w hw
    have hw' : w ∈ (W_S.map D.subtype).comap D.subtype := hle hw
    rwa [Submodule.comap_map_eq_of_injective (Submodule.subtype_injective D)] at hw'

/-- Construct `IsDecomposableSSKE (toSSKEObj L)` for a central sum `L = H ⋄ K` with non-central
summands `H` and `K`. -/
def centralSum_toSSKEObj_decomposable {F : Type u} [Field F]
    (L : SN2Obj.{u} F) (hGH : IsGeneralizedHeisenberg L.grading)
    {H K : Submodule F L.carrier} (hHK : IsCentralSum L.grading H K)
    (hH : ¬ H ≤ centerSubmodule L.grading) (hK : ¬ K ≤ centerSubmodule L.grading) :
    IsDecomposableSSKE (toSSKEObj L) :=
  let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_left
  let _ := LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_left hHK.bracket_mem_left
  let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_right
  let _ := LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_right hHK.bracket_mem_right
  let D := derivedSubmodule L.grading
  let V₁ : Submodule F (L.carrier ⧸ D) := H.map D.mkQ
  let V₂ : Submodule F (L.carrier ⧸ D) := K.map D.mkQ
  { V₁ := V₁
    V₂ := V₂
    isCompl := by
      have hZD := ((isGeneralizedHeisenberg_iff L.grading).mp hGH).2
      change IsCompl V₁ V₂
      refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr ?_), codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
      · rintro x ⟨⟨h, hh, rfl⟩, ⟨k, hk, hhk⟩⟩
        rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        have hsub : h - k ∈ derivedSubmodule L.grading := (Submodule.Quotient.eq D).mp hhk.symm
        rw [derivedSubmodule_eq_sup_of_isCentralSum L.grading hHK] at hsub
        rcases Submodule.mem_sup.mp hsub with
          ⟨h', ⟨dh, hdh, rfl⟩, k', ⟨dk, _, rfl⟩, hdiff⟩
        have heq : h - (dh : L.carrier) = k + (dk : L.carrier) := by
          rw [← sub_eq_zero]
          have h1 : (h - (dh : L.carrier)) - (k + (dk : L.carrier)) =
              (h - k) - ((dh : L.carrier) + (dk : L.carrier)) := by abel
          rw [h1, ← hdiff]
          exact sub_self _
        have hmem_inf : h - (dh : L.carrier) ∈ H ⊓ K :=
          ⟨Submodule.sub_mem H hh dh.2, heq ▸ Submodule.add_mem K hk dk.2⟩
        have hmem_D : h - (dh : L.carrier) ∈ D := by
          change _ ∈ derivedSubmodule L.grading
          rw [← hZD]
          exact hHK.inf_le_center hmem_inf
        have hdh_D : (dh : L.carrier) ∈ D :=
          map_subtype_derivedSubmodule_le L.grading hHK.isGradedSubmodule_left
            hHK.bracket_mem_left ⟨dh, hdh, rfl⟩
        simpa only [sub_add_cancel] using add_mem hmem_D hdh_D
      · have hsup : V₁ ⊔ V₂ = ⊤ := by
          rw [← Submodule.map_sup, hHK.sup_eq_top, Submodule.map_top,
            LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective D)]
        intro x _
        rw [hsup]
        trivial
    isGradedV₁ := by
      rintro i _ ⟨h, hh, rfl⟩
      let _ := decompositionQuotientGrading L.grading
        (isGradedIdeal_derivedSubmodule L.grading).isGradedSubmodule
      change proj (quotientGrading L.grading D) i (D.mkQ h) ∈ V₁
      rw [Submodule.mkQ_apply, proj_quotientGrading_mkQ]
      exact ⟨proj L.grading i h, hHK.isGradedSubmodule_left i h hh, rfl⟩
    isGradedV₂ := by
      rintro i _ ⟨k, hk, rfl⟩
      let _ := decompositionQuotientGrading L.grading
        (isGradedIdeal_derivedSubmodule L.grading).isGradedSubmodule
      change proj (quotientGrading L.grading D) i (D.mkQ k) ∈ V₂
      rw [Submodule.mkQ_apply, proj_quotientGrading_mkQ]
      exact ⟨proj L.grading i k, hHK.isGradedSubmodule_right i k hk, rfl⟩
    nontrivialV₁ := by
      have hZD := ((isGeneralizedHeisenberg_iff L.grading).mp hGH).2
      change Nontrivial ↥V₁
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton, Submodule.subsingleton_iff_eq_bot] at hnot
      apply hH
      intro h hh
      have h0 : D.mkQ h = 0 := (Submodule.mem_bot F).mp (hnot ▸ Submodule.mem_map_of_mem hh)
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      exact hZD.symm ▸ h0
    nontrivialV₂ := by
      have hZD := ((isGeneralizedHeisenberg_iff L.grading).mp hGH).2
      change Nontrivial ↥V₂
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton, Submodule.subsingleton_iff_eq_bot] at hnot
      apply hK
      intro k hk
      have h0 : D.mkQ k = 0 := (Submodule.mem_bot F).mp (hnot ▸ Submodule.mem_map_of_mem hk)
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      exact hZD.symm ▸ h0
    orthogonal := by
      rintro _ ⟨h, hh, rfl⟩ _ ⟨k, hk, rfl⟩
      refine Subtype.ext ?_
      change (((toSSKEBilinearMap L) (Submodule.Quotient.mk h)
        (Submodule.Quotient.mk k) : ↥D) : L.carrier) = 0
      rw [toSSKEBilinearMap_mkQ]
      exact hHK.bracket_eq_zero h hh k hk }

/-- Identification of `V₁` for `centralSum_toSSKEObj_decomposable`. -/
theorem centralSum_toSSKEObj_decomposable_V₁ {F : Type u} [Field F]
    (L : SN2Obj.{u} F) (hGH : IsGeneralizedHeisenberg L.grading)
    {H K : Submodule F L.carrier} (hHK : IsCentralSum L.grading H K)
    (hH : ¬ H ≤ centerSubmodule L.grading) (hK : ¬ K ≤ centerSubmodule L.grading) :
    (centralSum_toSSKEObj_decomposable L hGH hHK hH hK).V₁ =
      H.map (derivedSubmodule L.grading).mkQ := by rfl

/-- Identification of `V₂` for `centralSum_toSSKEObj_decomposable`. -/
theorem centralSum_toSSKEObj_decomposable_V₂ {F : Type u} [Field F]
    (L : SN2Obj.{u} F) (hGH : IsGeneralizedHeisenberg L.grading)
    {H K : Submodule F L.carrier} (hHK : IsCentralSum L.grading H K)
    (hH : ¬ H ≤ centerSubmodule L.grading) (hK : ¬ K ≤ centerSubmodule L.grading) :
    (centralSum_toSSKEObj_decomposable L hGH hHK hH hK).V₂ =
      K.map (derivedSubmodule L.grading).mkQ := by rfl

/-- Identification of `W₁` for `centralSum_toSSKEObj_decomposable` as the pullback of `[H, H]`
along `(derivedSubmodule L.grading).subtype`. -/
theorem centralSum_toSSKEObj_decomposable_W₁ {F : Type u} [Field F]
    (L : SN2Obj.{u} F) (hGH : IsGeneralizedHeisenberg L.grading)
    {H K : Submodule F L.carrier} (hHK : IsCentralSum L.grading H K)
    (hH : ¬ H ≤ centerSubmodule L.grading) (hK : ¬ K ≤ centerSubmodule L.grading) :
    let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_left
    let _ := LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_left hHK.bracket_mem_left
    (centralSum_toSSKEObj_decomposable L hGH hHK hH hK).W₁ =
      ((derivedSubmodule (subGrading L.grading H)).map H.subtype).comap
        (derivedSubmodule L.grading).subtype := by
  rw [(centralSum_toSSKEObj_decomposable L hGH hHK hH hK).W₁_def]
  exact span_toSSKEObj_map_mkQ_eq L hHK.isGradedSubmodule_left hHK.bracket_mem_left

/-- Identification of `W₂` for `centralSum_toSSKEObj_decomposable` as the pullback of `[K, K]`
along `(derivedSubmodule L.grading).subtype`. -/
theorem centralSum_toSSKEObj_decomposable_W₂ {F : Type u} [Field F]
    (L : SN2Obj.{u} F) (hGH : IsGeneralizedHeisenberg L.grading)
    {H K : Submodule F L.carrier} (hHK : IsCentralSum L.grading H K)
    (hH : ¬ H ≤ centerSubmodule L.grading) (hK : ¬ K ≤ centerSubmodule L.grading) :
    let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_right
    let _ := LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_right hHK.bracket_mem_right
    (centralSum_toSSKEObj_decomposable L hGH hHK hH hK).W₂ =
      ((derivedSubmodule (subGrading L.grading K)).map K.subtype).comap
        (derivedSubmodule L.grading).subtype := by
  rw [(centralSum_toSSKEObj_decomposable L hGH hHK hH hK).W₂_def]
  exact span_toSSKEObj_map_mkQ_eq L hHK.isGradedSubmodule_right hHK.bracket_mem_right

/-- **Lemma `\label{lem3.15}`(2) (sharp repaired form)**: if `L = H ⋄ K` is a central sum of a
generalized Heisenberg Lie superalgebra with non-central summands `H, K`, then `toSSKEObj L` is
nondegenerate and decomposable. -/
theorem lem3_15_part2 {F : Type u} [Field F] (L : SN2Obj.{u} F)
    (hGH : IsGeneralizedHeisenberg L.grading)
    {H K : Submodule F L.carrier} (hHK : IsCentralSum L.grading H K)
    (hH : ¬ H ≤ centerSubmodule L.grading) (hK : ¬ K ≤ centerSubmodule L.grading) :
    IsNonDegenerateBilinear (toSSKEObj L).f ∧
      Nonempty (IsDecomposableSSKE (toSSKEObj L)) :=
  ⟨isNonDegenerateBilinear_toSSKEObj_of_isGeneralizedHeisenberg L hGH,
    ⟨centralSum_toSSKEObj_decomposable L hGH hHK hH hK⟩⟩

private lemma isGeneralizedHeisenberg_left_of_isCentralSum {F : Type u} [Field F]
    (L : SN2Obj.{u} F) (hGH : IsGeneralizedHeisenberg L.grading)
    {H K : Submodule F L.carrier} (hHK : IsCentralSum L.grading H K)
    (hHK_inf :
      let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_left
      let _ := LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_left hHK.bracket_mem_left
      let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_right
      let _ :=
        LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_right hHK.bracket_mem_right
      H ⊓ K ≤
        (derivedSubmodule (subGrading L.grading H)).map H.subtype ⊓
        (derivedSubmodule (subGrading L.grading K)).map K.subtype) :
    let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_left
    let _ := LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_left hHK.bracket_mem_left
    IsGeneralizedHeisenberg (subGrading L.grading H) := by
  let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_left
  let _ := LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_left hHK.bracket_mem_left
  let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_right
  let _ := LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_right hHK.bracket_mem_right
  let ℋ := subGrading L.grading H
  have hZD := ((isGeneralizedHeisenberg_iff L.grading).mp hGH).2
  rw [isGeneralizedHeisenberg_iff]
  refine ⟨inferInstance, le_antisymm ?_ ((derivedSubmodule_le_iff ℋ).mpr fun x y ↦
    (mem_centerSubmodule_iff ℋ).mpr fun z ↦ Subtype.ext <| by
      change ((LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_left
        hHK.bracket_mem_left).bracket
        ((LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_left
          hHK.bracket_mem_left).bracket x y) z : L.carrier) = 0
      rw [coe_subalgebra_bracket, coe_subalgebra_bracket]
      exact (mem_centerSubmodule_iff L.grading).mp
        (hZD ▸ bracket_mem_derivedSubmodule L.grading x.1 y.1) z.1)⟩
  intro z hz
  have hzZ : (z : L.carrier) ∈ centerSubmodule L.grading := by
    rw [mem_centerSubmodule_iff]
    intro l
    have hl : l ∈ H ⊔ K := by rw [hHK.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hl with ⟨h, hh, k, hk, rfl⟩
    rw [map_add, hHK.bracket_eq_zero z.1 z.2 k hk, add_zero]
    have hzh := congrArg Subtype.val ((mem_centerSubmodule_iff ℋ).mp hz ⟨h, hh⟩)
    change ((LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_left
      hHK.bracket_mem_left).bracket z ⟨h, hh⟩ : L.carrier) = 0 at hzh
    rw [coe_subalgebra_bracket] at hzh
    exact hzh
  have hzD : (z : L.carrier) ∈ derivedSubmodule L.grading := hZD ▸ hzZ
  rw [derivedSubmodule_eq_sup_of_isCentralSum L.grading hHK] at hzD
  rcases Submodule.mem_sup.mp hzD with ⟨dH, hdH, dK, hdK, hd_eq⟩
  have hdH_H : dH ∈ H := by rcases hdH with ⟨d, _, rfl⟩; exact d.2
  have hdK_K : dK ∈ K := by rcases hdK with ⟨d, _, rfl⟩; exact d.2
  have hdK_H : dK ∈ H := by
    rw [eq_sub_of_add_eq' hd_eq]
    exact Submodule.sub_mem H z.2 hdH_H
  have hdK_inf : dK ∈ (derivedSubmodule ℋ).map H.subtype := (hHK_inf ⟨hdK_H, hdK_K⟩).1
  have hz_map : (z : L.carrier) ∈ (derivedSubmodule ℋ).map H.subtype := by
    rw [← hd_eq]
    exact add_mem hdH hdK_inf
  rcases hz_map with ⟨d, hd, hdz⟩
  rwa [← Subtype.ext hdz]

/-- **Lemma `\label{lem3.15}`(1) (sharp repaired form)**: if `L = H ⋄ K` is a central sum of a
generalized Heisenberg Lie superalgebra satisfying `H ⊓ K ≤ [H, H] ⊓ [K, K]`, then both `H` and
`K` are generalized Heisenberg Lie superalgebras. -/
theorem lem3_15_part1 {F : Type u} [Field F] (L : SN2Obj.{u} F)
    (hGH : IsGeneralizedHeisenberg L.grading)
    {H K : Submodule F L.carrier} (hHK : IsCentralSum L.grading H K)
    (hHK_inf :
      let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_left
      let _ := LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_left hHK.bracket_mem_left
      let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_right
      let _ :=
        LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_right hHK.bracket_mem_right
      H ⊓ K ≤
        (derivedSubmodule (subGrading L.grading H)).map H.subtype ⊓
        (derivedSubmodule (subGrading L.grading K)).map K.subtype) :
    let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_left
    let _ := LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_left hHK.bracket_mem_left
    let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_right
    let _ := LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_right hHK.bracket_mem_right
    IsGeneralizedHeisenberg (subGrading L.grading H) ∧
      IsGeneralizedHeisenberg (subGrading L.grading K) := by
  let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_left
  let _ := LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_left hHK.bracket_mem_left
  let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_right
  let _ := LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_right hHK.bracket_mem_right
  refine ⟨isGeneralizedHeisenberg_left_of_isCentralSum L hGH hHK hHK_inf, ?_⟩
  exact isGeneralizedHeisenberg_left_of_isCentralSum L hGH hHK.symm
    (fun x hx ↦ (hHK_inf hx.symm).symm)

/-- **Counterexample to unguarded Lemma `\label{lem3.15}`(1)**: on `L = H(1, 0) × H(1, 0)` over `ℚ`
with `H = H(1, 0) × Z(H(1, 0))` and `K = 0 × H(1, 0)`, `L` is generalized Heisenberg of rank `2`,
`IsCentralSum L.grading H K` holds with `¬ H ≤ Z(L)` and `¬ K ≤ Z(L)`, yet `H` is not generalized
Heisenberg because `(0, c) ∈ Z(H) \ [H, H]`. -/
theorem counterexample_lem3_15_part1 :
    ∃ (L : SN2Obj ℚ) (H K : Submodule ℚ L.carrier),
      IsGeneralizedHeisenberg L.grading ∧
      Module.finrank ℚ (derivedSubmodule L.grading) = 2 ∧
      ∃ hHK : IsCentralSum L.grading H K,
        ¬ H ≤ centerSubmodule L.grading ∧
        ¬ K ≤ centerSubmodule L.grading ∧
        ¬ (let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_left
           let _ :=
             LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_left hHK.bracket_mem_left
           IsGeneralizedHeisenberg (subGrading L.grading H)) := by
  let E := ((Fin 1 → ℚ) × (Fin 1 → ℚ) × ℚ) × (Fin 0 → ℚ)
  let ℒ₁ := evenHeisenbergGrading ℚ 1 0
  let _ := evenHeisenbergModel ℚ 1 0
  have hH1 : IsHeisenberg ℒ₁ :=
    ((isEvenCenterHeisenberg_iff ℒ₁).mp
      (isEvenCenterHeisenberg_evenHeisenbergModel ℚ (by decide : 1 ≤ 1 + 0))).1
  let ℒ := directProdGrading ℒ₁ ℒ₁
  let _ := decompositionDirectProdGrading ℒ₁ ℒ₁
  let _ := LieSuperalgebra.prod ℒ₁ ℒ₁
  have hD_prod : derivedSubmodule ℒ = (derivedSubmodule ℒ₁).prod (derivedSubmodule ℒ₁) :=
    derivedSubmodule_directProdGrading ℒ₁ ℒ₁
  have hZ_prod : centerSubmodule ℒ = (centerSubmodule ℒ₁).prod (centerSubmodule ℒ₁) :=
    centerSubmodule_directProdGrading ℒ₁ ℒ₁
  have hZD_prod : centerSubmodule ℒ = derivedSubmodule ℒ :=
    hZ_prod.trans (by rw [hH1.centerSubmodule_eq_derivedSubmodule, hD_prod])
  have hdim_D : Module.finrank ℚ (derivedSubmodule ℒ) = 2 := by
    rw [hD_prod, (Submodule.prodEquiv (derivedSubmodule ℒ₁) (derivedSubmodule ℒ₁)).finrank_eq,
      Module.finrank_prod, hH1.finrank_derivedSubmodule]
  have hcl2 : IsNilpotentOfClassTwo ℒ := by
    rw [isNilpotentOfClassTwo_iff]
    refine ⟨fun hbot ↦ by
      have h0 : Module.finrank ℚ (derivedSubmodule ℒ) = 0 := by rw [hbot, finrank_bot]
      omega, le_of_eq hZD_prod.symm⟩
  let L : SN2Obj ℚ := ⟨E × E, inferInstance, inferInstance, inferInstance, ℒ, inferInstance,
    inferInstance, hcl2⟩
  let Z₁ := centerSubmodule ℒ₁
  let H : Submodule ℚ (E × E) := (⊤ : Submodule ℚ E).prod Z₁
  let K : Submodule ℚ (E × E) := (⊥ : Submodule ℚ E).prod (⊤ : Submodule ℚ E)
  have hproj_fst : ∀ (i : ZMod 2) (x : E × E),
      (proj ℒ i x).1 = proj ℒ₁ i x.1 := fun i x ↦ by
    simpa only [fst_apply] using ((LieSuperalgebra.fst ℒ₁ ℒ₁).proj_map i x).symm
  have hproj_snd : ∀ (i : ZMod 2) (x : E × E),
      (proj ℒ i x).2 = proj ℒ₁ i x.2 := fun i x ↦ by
    simpa only [snd_apply] using ((LieSuperalgebra.snd ℒ₁ ℒ₁).proj_map i x).symm
  have hHK : IsCentralSum L.grading H K := by
    rw [isCentralSum_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x hx
      refine ⟨trivial, ?_⟩
      change (proj ℒ i x).2 ∈ Z₁
      rw [hproj_snd]
      exact isGradedSubmodule_centerSubmodule ℒ₁ i x.2 hx.2
    · intro i x hx
      refine ⟨?_, trivial⟩
      change (proj ℒ i x).1 = 0
      rw [hproj_fst, show x.1 = 0 from hx.1, map_zero]
    · rintro x _ y _
      change (LieSuperalgebra.prod ℒ₁ ℒ₁).bracket x y ∈ H
      rw [prod_bracket_apply]
      refine ⟨trivial, ?_⟩
      change bracket ℒ₁ x.2 y.2 ∈ centerSubmodule ℒ₁
      rw [hH1.centerSubmodule_eq_derivedSubmodule]
      exact bracket_mem_derivedSubmodule ℒ₁ x.2 y.2
    · rintro x hx y _
      change (LieSuperalgebra.prod ℒ₁ ℒ₁).bracket x y ∈ K
      rw [prod_bracket_apply]
      refine ⟨?_, trivial⟩
      change bracket ℒ₁ x.1 y.1 = 0
      rw [show x.1 = 0 from hx.1, map_zero, LinearMap.zero_apply]
    · refine eq_top_iff.mpr fun p _ ↦ ?_
      have hxy : p = (p.1, (0 : E)) + ((0 : E), p.2) :=
        Prod.ext (add_zero p.1).symm (zero_add p.2).symm
      rw [hxy]
      exact Submodule.add_mem_sup ⟨trivial, zero_mem Z₁⟩ ⟨rfl, trivial⟩
    · rintro x hx y hy
      change (LieSuperalgebra.prod ℒ₁ ℒ₁).bracket x y = 0
      rw [prod_bracket_apply]
      exact Prod.ext
        (by change bracket ℒ₁ x.1 y.1 = 0; rw [show y.1 = 0 from hy.1, map_zero])
        ((mem_centerSubmodule_iff ℒ₁).mp hx.2 y.2)
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      change (x, y) ∈ centerSubmodule ℒ
      rw [hZ_prod]
      exact ⟨by rw [show x = 0 from hy.1]; exact zero_mem _, hx.2⟩
  let x₀ : E := (((fun _ ↦ 1, 0, 0)), 0)
  let y₀ : E := (((0, fun _ ↦ 1, 0)), 0)
  have hbr_xy : bracket ℒ₁ x₀ y₀ = (((0, 0, 1)), 0) := by
    change (evenHeisenbergModel ℚ 1 0).bracket x₀ y₀ = _
    rw [evenHeisenbergModel_bracket_apply]
    refine Prod.ext (Prod.ext (by simp) (Prod.ext (by simp) (by simp [x₀, y₀]))) (by simp)
  have hbr_ne : bracket ℒ₁ x₀ y₀ ≠ 0 := fun h ↦
    one_ne_zero (congrArg (fun p : E ↦ p.1.2.2) (hbr_xy ▸ h))
  refine ⟨L, H, K, (isGeneralizedHeisenberg_iff L.grading).mpr ⟨inferInstance, hZD_prod⟩, hdim_D,
    hHK, ?_, ?_, ?_⟩
  · intro hle
    have hz := (mem_centerSubmodule_iff L.grading).mp
      (hle (⟨trivial, zero_mem Z₁⟩ : (x₀, (0 : E)) ∈ H)) (y₀, 0)
    change (LieSuperalgebra.prod ℒ₁ ℒ₁).bracket (x₀, 0) (y₀, 0) = 0 at hz
    rw [prod_bracket_apply] at hz
    exact hbr_ne (congrArg Prod.fst hz)
  · intro hle
    have hz := (mem_centerSubmodule_iff L.grading).mp
      (hle (⟨rfl, trivial⟩ : ((0 : E), x₀) ∈ K)) (0, y₀)
    change (LieSuperalgebra.prod ℒ₁ ℒ₁).bracket (0, x₀) (0, y₀) = 0 at hz
    rw [prod_bracket_apply] at hz
    exact hbr_ne (congrArg Prod.snd hz)
  · intro hGH_H
    let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_left
    let _ := LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_left hHK.bracket_mem_left
    let c : E := (((0, 0, 1)), 0)
    have hcZ : c ∈ Z₁ := by
      change c ∈ centerSubmodule ℒ₁
      rw [hH1.centerSubmodule_eq_derivedSubmodule, show c = bracket ℒ₁ x₀ y₀ from hbr_xy.symm]
      exact bracket_mem_derivedSubmodule ℒ₁ x₀ y₀
    let w : ↥H := ⟨(0, c), ⟨trivial, hcZ⟩⟩
    have hwZ : w ∈ centerSubmodule (subGrading L.grading H) := by
      rw [mem_centerSubmodule_iff]
      intro u
      refine Subtype.ext ?_
      rw [coe_subalgebra_bracket]
      change (LieSuperalgebra.prod ℒ₁ ℒ₁).bracket (0, c) u.1 = 0
      rw [prod_bracket_apply]
      exact Prod.ext (by simp) ((mem_centerSubmodule_iff ℒ₁).mp hcZ u.1.2)
    have hwD : w ∈ derivedSubmodule (subGrading L.grading H) :=
      ((isGeneralizedHeisenberg_iff _).mp hGH_H).2 ▸ hwZ
    have hle_ker : derivedSubmodule (subGrading L.grading H) ≤
        LinearMap.ker ((LinearMap.snd ℚ E E).comp H.subtype) := by
      rw [derivedSubmodule_le_iff]
      intro u v
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.snd_apply,
        coe_subalgebra_bracket]
      change ((LieSuperalgebra.prod ℒ₁ ℒ₁).bracket u.1 v.1).2 = 0
      rw [prod_bracket_apply]
      exact (mem_centerSubmodule_iff ℒ₁).mp u.2.2 v.1.2
    exact one_ne_zero (congrArg (fun p : E ↦ p.1.2.2) (hle_ker hwD))

/-- **Counterexample to unguarded Lemma `\label{lem3.15}`(2)**: the rank-`2` generalized Heisenberg
Lie superalgebra `L = L_f` over `ℚ` associated to the purely even skew-symmetric map
`f : ℚ³ × ℚ³ → ℚ²` with `f(e₀, e₁) = w₀`, `f(e₀, e₂) = w₁`, `f(e₁, e₂) = 0` admits the nontrivial
central sum decomposition `IsCentralSum L.grading ⊤ (centerSubmodule L.grading)` with both summands
nontrivial, yet `toSSKEObj L` is indecomposable (`IsEmpty (IsDecomposableSSKE (toSSKEObj L))`). -/
theorem counterexample_lem3_15_part2 :
    ∃ (L : SN2Obj ℚ) (H K : Submodule ℚ L.carrier),
      IsGeneralizedHeisenberg L.grading ∧
      Module.finrank ℚ (derivedSubmodule L.grading) = 2 ∧
      IsCentralSum L.grading H K ∧
      Nontrivial H ∧
      Nontrivial K ∧
      IsEmpty (IsDecomposableSSKE (toSSKEObj L)) := by
  let V := Fin 3 → ℚ
  let W := Fin 2 → ℚ
  let f₀ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    LinearMap.mk₂ ℚ (fun x y ↦ ![x 0 * y 1 - x 1 * y 0, x 0 * y 2 - x 2 * y 0])
      (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
      (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)
      (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
      (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)
  let A : SSKEObj ℚ :=
    { V := Fin 3 → ℚ
      addCommGroupV := inferInstance
      moduleV := inferInstance
      finiteDimensionalV := inferInstance
      nontrivialV := inferInstance
      𝒱 := purelyEvenGrading ℚ (Fin 3 → ℚ)
      decompositionV := inferInstance
      W := Fin 2 → ℚ
      addCommGroupW := inferInstance
      moduleW := inferInstance
      finiteDimensionalW := inferInstance
      nontrivialW := inferInstance
      𝒲 := purelyEvenGrading ℚ (Fin 2 → ℚ)
      decompositionW := inferInstance
      f := f₀
      gradingPreserving := isGradingPreservingBilinear_iff.mpr fun i j x y hx hy ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
        · exact mem_purelyEvenGrading_zero ℚ (Fin 2 → ℚ) _
        · rw [(mem_purelyEvenGrading_one_iff ℚ (Fin 3 → ℚ)).mp hy, map_zero]; exact zero_mem _
        · rw [(mem_purelyEvenGrading_one_iff ℚ (Fin 3 → ℚ)).mp hx, map_zero, LinearMap.zero_apply]
          exact zero_mem _
        · rw [(mem_purelyEvenGrading_one_iff ℚ (Fin 3 → ℚ)).mp hx, map_zero, LinearMap.zero_apply]
          exact zero_mem _
      skewSuperSymmetric := isSkewSuperSymmetricBilinear_iff.mpr fun i j x y hx hy ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
        · rw [koszulSign_zero_left, one_smul]
          ext k; fin_cases k <;> simp [f₀] <;> ring
        · rw [(mem_purelyEvenGrading_one_iff ℚ (Fin 3 → ℚ)).mp hy, map_zero, map_zero,
            LinearMap.zero_apply, smul_zero, neg_zero]
        · rw [(mem_purelyEvenGrading_one_iff ℚ (Fin 3 → ℚ)).mp hx, map_zero, map_zero,
            LinearMap.zero_apply, smul_zero, neg_zero]
        · rw [(mem_purelyEvenGrading_one_iff ℚ (Fin 3 → ℚ)).mp hx, map_zero, map_zero,
            LinearMap.zero_apply, smul_zero, neg_zero]
      span_range := eq_top_iff.mpr fun w _ ↦ by
        have hw : f₀ ![1, 0, 0] ![0, w 0, w 1] = w := by
          ext i; fin_cases i <;> simp [f₀]
        rw [← hw]
        exact Submodule.subset_span ⟨![1, 0, 0], ![0, w 0, w 1], rfl⟩ }
  have hnd : IsNonDegenerateBilinear A.f := by
    rw [isNonDegenerateBilinear_iff]
    intro u hu
    have h01 : f₀ ![1, 0, 0] u = (0 : Fin 2 → ℚ) := hu ![1, 0, 0]
    have h02 : f₀ ![0, 1, 0] u = (0 : Fin 2 → ℚ) := hu ![0, 1, 0]
    have hu0 : u 0 = 0 := by simpa [f₀] using congrFun h02 0
    have hu1 : u 1 = 0 := by simpa [f₀] using congrFun h01 0
    have hu2 : u 2 = 0 := by simpa [f₀] using congrFun h01 1
    ext i; fin_cases i <;> assumption
  let L := ofSSKEObj A
  have hGH : IsGeneralizedHeisenberg L.grading :=
    isGeneralizedHeisenberg_ofSSKEObj_of_nonDegenerate A hnd
  have hD_eq : derivedSubmodule L.grading =
      ((⊥ : Submodule ℚ V).prod (⊤ : Submodule ℚ W)).comap (ofSSKECarrierEquiv A).toLinearMap := by
    ext p
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe, Submodule.mem_prod, Submodule.mem_bot,
      Submodule.mem_top, and_true]
    have hp : p = (ofSSKECarrierEquiv A).symm (ofSSKECarrierEquiv A p) :=
      ((ofSSKECarrierEquiv A).symm_apply_apply p).symm
    conv_lhs => rw [hp]
    exact mem_ofSSKEDerivedSubmodule_iff A (ofSSKECarrierEquiv A p)
  have hdimD : Module.finrank ℚ (derivedSubmodule L.grading) = 2 := by
    have eD : ↥(derivedSubmodule L.grading) ≃ₗ[ℚ] W :=
      { toFun := fun p ↦ (ofSSKECarrierEquiv A p.1).2
        invFun := fun w ↦ ⟨(ofSSKECarrierEquiv A).symm (0, w),
          (mem_ofSSKEDerivedSubmodule_iff A (0, w)).mpr rfl⟩
        left_inv := fun p ↦ Subtype.ext <| (ofSSKECarrierEquiv A).injective <| by
          rw [LinearEquiv.apply_symm_apply]
          have hp0 : (ofSSKECarrierEquiv A p.1).1 = 0 := ((SetLike.ext_iff.mp hD_eq p.1).mp p.2).1
          exact Prod.ext hp0.symm rfl
        right_inv := fun _ ↦ by simp
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    rw [eD.finrank_eq, Module.finrank_fin_fun]
  let H : Submodule ℚ L.carrier := ⊤
  let K : Submodule ℚ L.carrier := centerSubmodule L.grading
  have hHK : IsCentralSum L.grading H K := by
    have hcomm_center : ∀ h : L.carrier, ∀ k ∈ K, bracket L.grading h k = 0 := fun h k hk ↦ by
      have hhom : ∀ {i j : ZMod 2} {a b : L.carrier},
          a ∈ L.grading i → b ∈ L.grading j → b ∈ K → bracket L.grading a b = 0 :=
        fun {i j a b} ha hb hbZ ↦ by
          rw [bracket_skew ha hb, (mem_centerSubmodule_iff L.grading).mp hbZ a, smul_zero, neg_zero]
      rw [← proj_zero_add_proj_one L.grading h, ← proj_zero_add_proj_one L.grading k]
      simp only [map_add, LinearMap.add_apply,
        hhom (proj_mem L.grading _ _) (proj_mem L.grading _ _)
          (isGradedSubmodule_centerSubmodule L.grading _ k hk),
        add_zero]
    exact (isCentralSum_iff L.grading).mpr
      ⟨fun _ _ _ ↦ trivial, isGradedSubmodule_centerSubmodule L.grading, fun _ _ _ _ ↦ trivial,
        fun _ hx y _ ↦ by rw [(mem_centerSubmodule_iff L.grading).mp hx y]; exact zero_mem _,
        top_sup_eq K, fun h _ k hk ↦ hcomm_center h k hk, inf_le_right⟩
  have hntK : Nontrivial K := Module.finrank_pos_iff.mp (by
    change 0 < Module.finrank ℚ ↥(centerSubmodule L.grading)
    rw [((isGeneralizedHeisenberg_iff L.grading).mp hGH).2, hdimD]; decide)
  have hntH : Nontrivial H :=
    let ⟨z, hz⟩ := exists_ne (0 : ↥K)
    nontrivial_of_ne (⟨z.1, trivial⟩ : ↥H) (0 : ↥H) fun h0 ↦
      hz (Subtype.ext (congrArg (Subtype.val : ↥H → L.carrier) h0))
  refine ⟨L, H, K, hGH, hdimD, hHK, hntH, hntK, ⟨fun h ↦ ?_⟩⟩
  have hndB : IsNonDegenerateBilinear (toSSKEObj L).f :=
    isNonDegenerateBilinear_toSSKEObj_of_isGeneralizedHeisenberg L hGH
  have hdimV : Module.finrank ℚ (toSSKEObj L).V = 3 := by
    have hq := Submodule.finrank_quotient_add_finrank (derivedSubmodule L.grading)
    have hL : Module.finrank ℚ L.carrier = 5 := by
      rw [(ofSSKECarrierEquiv A).finrank_eq, Module.finrank_prod, Module.finrank_fin_fun,
        Module.finrank_fin_fun]
    change Module.finrank ℚ (L.carrier ⧸ derivedSubmodule L.grading) +
      Module.finrank ℚ (derivedSubmodule L.grading) = Module.finrank ℚ L.carrier at hq
    rw [hdimD, hL] at hq
    change Module.finrank ℚ (L.carrier ⧸ derivedSubmodule L.grading) = 3
    omega
  have hV1_bot : (toSSKEObj L).𝒱 1 = ⊥ := by
    rw [eq_bot_iff]
    rintro _ h1
    obtain ⟨x, hx, rfl⟩ := mem_quotientGrading_iff.mp h1
    change Submodule.Quotient.mk x ∈ (⊥ : Submodule ℚ (L.carrier ⧸ derivedSubmodule L.grading))
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    have hx1 : (ofSSKECarrierEquiv A x).1 ∈ A.𝒱 1 := (mem_directProdGrading_iff.mp hx).1
    have hx0 : (ofSSKECarrierEquiv A x).1 = 0 := (mem_purelyEvenGrading_one_iff ℚ V).mp hx1
    rw [hD_eq]
    exact ⟨hx0, trivial⟩
  have hrad_of_one : ∀ (S T : Submodule ℚ (toSSKEObj L).V), S ⊔ T = ⊤ →
      Module.finrank ℚ S = 1 → (∀ u ∈ S, ∀ v ∈ T, (toSSKEObj L).f u v = 0) → False := by
    intro S T hST hS1 horth
    obtain ⟨u, hu_ne, hu_span⟩ := finrank_eq_one_iff'.mp hS1
    have hu0 : u.1 ∈ (toSSKEObj L).𝒱 0 := by
      have h0 : proj (toSSKEObj L).𝒱 1 u.1 = 0 := by
        have hm := proj_mem (toSSKEObj L).𝒱 1 u.1
        rw [hV1_bot, Submodule.mem_bot] at hm
        exact hm
      have hs := proj_zero_add_proj_one (toSSKEObj L).𝒱 u.1
      rw [h0, add_zero] at hs
      rw [← hs]
      exact proj_mem (toSSKEObj L).𝒱 0 u.1
    have huu : (toSSKEObj L).f u.1 u.1 = 0 := by
      have hsk := isSkewSuperSymmetricBilinear_iff.mp (toSSKEObj L).skewSuperSymmetric
        0 0 u.1 u.1 hu0 hu0
      rw [koszulSign_zero_left, one_smul] at hsk
      have h2 : (2 : ℚ) • (toSSKEObj L).f u.1 u.1 = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr hsk
      exact (smul_eq_zero.mp h2).resolve_left (by decide)
    have hall : ∀ v : (toSSKEObj L).V, (toSSKEObj L).f u.1 v = 0 := by
      intro v
      have hv : v ∈ S ⊔ T := by rw [hST]; trivial
      rcases Submodule.mem_sup.mp hv with ⟨s, hs, t, ht, rfl⟩
      rcases hu_span ⟨s, hs⟩ with ⟨c, hcs⟩
      have hs_eq : s = c • u.1 := congrArg Subtype.val hcs.symm
      rw [map_add, hs_eq, map_smul, huu, smul_zero, horth u.1 u.2 t ht, add_zero]
    have hu_eq0 : u.1 = 0 :=
      ((toSSKEObj L).skewSuperSymmetric.isNonDegenerateBilinear_iff_left
        (toSSKEObj L).gradingPreserving).mp hndB u.1 hall
    exact hu_ne (Subtype.ext hu_eq0)
  have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq h.V₁ h.V₂
  rw [h.isCompl.sup_eq_top, h.isCompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdimV]
    at hdim_sum
  have h1_pos : 0 < Module.finrank ℚ h.V₁ := by
    have := h.nontrivialV₁; exact Module.finrank_pos (R := ℚ) (M := ↥h.V₁)
  have h2_pos : 0 < Module.finrank ℚ h.V₂ := by
    have := h.nontrivialV₂; exact Module.finrank_pos (R := ℚ) (M := ↥h.V₂)
  have h1_or_2 : Module.finrank ℚ h.V₁ = 1 ∨ Module.finrank ℚ h.V₂ = 1 := by omega
  rcases h1_or_2 with h1 | h2
  · exact hrad_of_one h.V₁ h.V₂ h.isCompl.sup_eq_top h1 h.orthogonal
  · exact hrad_of_one h.V₂ h.V₁ h.isCompl.symm.sup_eq_top h2
      (fun u hu v hv ↦ h.orthogonal_symm hv hu)

end Lemma3_15

/-! ### Theorem `\label{the3.20}` -/

section Theorem3_20

/-- Product of two Lie superalgebra isomorphisms on `directProdGrading`. -/
def Iso.prod {R L₁ L₂ L₁' L₂' : Type*} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    [AddCommGroup L₁'] [Module R L₁'] [AddCommGroup L₂'] [Module R L₂']
    {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
    {ℒ₁' : ZMod 2 → Submodule R L₁'} {ℒ₂' : ZMod 2 → Submodule R L₂'}
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [DirectSum.Decomposition ℒ₁'] [DirectSum.Decomposition ℒ₂']
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂]
    [LieSuperalgebra R ℒ₁'] [LieSuperalgebra R ℒ₂']
    (e₁ : LieSuperalgebra.Equiv R ℒ₁ ℒ₁') (e₂ : LieSuperalgebra.Equiv R ℒ₂ ℒ₂') :
    let _ := decompositionDirectProdGrading ℒ₁ ℒ₂
    let _ := LieSuperalgebra.prod ℒ₁ ℒ₂
    let _ := decompositionDirectProdGrading ℒ₁' ℒ₂'
    let _ := LieSuperalgebra.prod ℒ₁' ℒ₂'
    LieSuperalgebra.Equiv R (directProdGrading ℒ₁ ℒ₂) (directProdGrading ℒ₁' ℒ₂') :=
  let _ := decompositionDirectProdGrading ℒ₁ ℒ₂
  let _ := LieSuperalgebra.prod ℒ₁ ℒ₂
  let _ := decompositionDirectProdGrading ℒ₁' ℒ₂'
  let _ := LieSuperalgebra.prod ℒ₁' ℒ₂'
  { toLinearEquiv := e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv
    map_mem' := fun _ _ hx ↦ by
      rw [mem_directProdGrading_iff] at hx ⊢
      exact ⟨e₁.map_mem hx.1, e₂.map_mem hx.2⟩
    map_bracket' := fun x y ↦ by
      change (e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv)
        ((LieSuperalgebra.prod ℒ₁ ℒ₂).bracket x y) =
        (LieSuperalgebra.prod ℒ₁' ℒ₂').bracket _ _
      rw [prod_bracket_apply, prod_bracket_apply]
      exact Prod.ext (e₁.map_bracket x.1 y.1) (e₂.map_bracket x.2 y.2) }

private noncomputable def ofSSKEDerivedEquivW {F : Type u} [Field F] (A : SSKEObj F) :
    ↥(derivedSubmodule (ofSSKEObj A).grading) ≃ₗ[F] A.W where
  toFun p := (ofSSKECarrierEquiv A p.1).2
  invFun w := ⟨(ofSSKECarrierEquiv A).symm (0, w),
    (mem_ofSSKEDerivedSubmodule_iff A (0, w)).mpr rfl⟩
  left_inv p := Subtype.ext <| (ofSSKECarrierEquiv A).injective <| by
    rw [LinearEquiv.apply_symm_apply]
    have hp := p.2
    have hp' : (ofSSKECarrierEquiv A).symm (ofSSKECarrierEquiv A p.1) ∈
        derivedSubmodule (ofSSKEObj A).grading := by
      rw [LinearEquiv.symm_apply_apply]; exact hp
    exact Prod.ext ((mem_ofSSKEDerivedSubmodule_iff A _).mp hp').symm rfl
  right_inv _ := by simp
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private noncomputable def restrictedCenterGradingEquiv₁ {F : Type u} [Field F] {A : SSKEObj F}
    (h : IsDecomposableSSKE A) (hnd : IsNonDegenerateBilinear A.f) (hw₁ : Nontrivial h.W₁)
    (i : ZMod 2) :
    ↥((ofSSKEObj (h.restrictedSSKEObj₁ hw₁)).grading i ⊓
      centerSubmodule (ofSSKEObj (h.restrictedSSKEObj₁ hw₁)).grading) ≃ₗ[F]
      ↥(A.𝒲 i ⊓ h.W₁) :=
  let A₁ := h.restrictedSSKEObj₁ hw₁
  let hZ : centerSubmodule (ofSSKEObj A₁).grading = derivedSubmodule (ofSSKEObj A₁).grading :=
    ((isGeneralizedHeisenberg_iff _).mp (h.isGeneralizedHeisenberg_ofSSKEObj₁ hnd hw₁)).2
  { toFun := fun p ↦
      ⟨((ofSSKECarrierEquiv A₁ p.1).2 : A.W), (mem_directProdGrading_iff.mp p.2.1).2,
        (ofSSKECarrierEquiv A₁ p.1).2.2⟩
    invFun := fun w ↦
      ⟨(ofSSKECarrierEquiv A₁).symm (0, ⟨w.1, w.2.2⟩),
        mem_directProdGrading_iff.mpr ⟨zero_mem _, w.2.1⟩,
        hZ ▸ (mem_ofSSKEDerivedSubmodule_iff A₁ (0, ⟨w.1, w.2.2⟩)).mpr rfl⟩
    left_inv := fun p ↦ Subtype.ext <| (ofSSKECarrierEquiv A₁).injective <| by
      simp only [LinearEquiv.apply_symm_apply]
      refine Prod.ext ?_ (Subtype.ext rfl)
      have hp : (ofSSKECarrierEquiv A₁).symm (ofSSKECarrierEquiv A₁ p.1) ∈
          derivedSubmodule (ofSSKEObj A₁).grading := by
        rw [LinearEquiv.symm_apply_apply]; exact hZ ▸ p.2.2
      exact ((mem_ofSSKEDerivedSubmodule_iff A₁ _).mp hp).symm
    right_inv := fun _ ↦ Subtype.ext <| by simp
    map_add' := fun _ _ ↦ Subtype.ext <| by dsimp; rw [map_add]; rfl
    map_smul' := fun _ _ ↦ Subtype.ext <| by dsimp; rw [map_smul]; rfl }

private noncomputable def restrictedCenterGradingEquiv₂ {F : Type u} [Field F] {A : SSKEObj F}
    (h : IsDecomposableSSKE A) (hnd : IsNonDegenerateBilinear A.f) (hw₂ : Nontrivial h.W₂)
    (i : ZMod 2) :
    ↥((ofSSKEObj (h.restrictedSSKEObj₂ hw₂)).grading i ⊓
      centerSubmodule (ofSSKEObj (h.restrictedSSKEObj₂ hw₂)).grading) ≃ₗ[F]
      ↥(A.𝒲 i ⊓ h.W₂) :=
  let A₂ := h.restrictedSSKEObj₂ hw₂
  let hZ : centerSubmodule (ofSSKEObj A₂).grading = derivedSubmodule (ofSSKEObj A₂).grading :=
    ((isGeneralizedHeisenberg_iff _).mp (h.isGeneralizedHeisenberg_ofSSKEObj₂ hnd hw₂)).2
  { toFun := fun p ↦
      ⟨((ofSSKECarrierEquiv A₂ p.1).2 : A.W), (mem_directProdGrading_iff.mp p.2.1).2,
        (ofSSKECarrierEquiv A₂ p.1).2.2⟩
    invFun := fun w ↦
      ⟨(ofSSKECarrierEquiv A₂).symm (0, ⟨w.1, w.2.2⟩),
        mem_directProdGrading_iff.mpr ⟨zero_mem _, w.2.1⟩,
        hZ ▸ (mem_ofSSKEDerivedSubmodule_iff A₂ (0, ⟨w.1, w.2.2⟩)).mpr rfl⟩
    left_inv := fun p ↦ Subtype.ext <| (ofSSKECarrierEquiv A₂).injective <| by
      simp only [LinearEquiv.apply_symm_apply]
      refine Prod.ext ?_ (Subtype.ext rfl)
      have hp : (ofSSKECarrierEquiv A₂).symm (ofSSKECarrierEquiv A₂ p.1) ∈
          derivedSubmodule (ofSSKEObj A₂).grading := by
        rw [LinearEquiv.symm_apply_apply]; exact hZ ▸ p.2.2
      exact ((mem_ofSSKEDerivedSubmodule_iff A₂ _).mp hp).symm
    right_inv := fun _ ↦ Subtype.ext <| by simp
    map_add' := fun _ _ ↦ Subtype.ext <| by dsimp; rw [map_add]; rfl
    map_smul' := fun _ _ ↦ Subtype.ext <| by dsimp; rw [map_smul]; rfl }

private lemma isHeisenberg_restricted₁ {F : Type u} [Field F] {A : SSKEObj F}
    (h : IsDecomposableSSKE A) (hnd : IsNonDegenerateBilinear A.f) (hw₁ : Nontrivial h.W₁)
    (hW₁ : Module.finrank F h.W₁ = 1) :
    IsHeisenberg (ofSSKEObj (h.restrictedSSKEObj₁ hw₁)).grading := by
  let A₁ := h.restrictedSSKEObj₁ hw₁
  have hZ : centerSubmodule (ofSSKEObj A₁).grading = derivedSubmodule (ofSSKEObj A₁).grading :=
    ((isGeneralizedHeisenberg_iff _).mp (h.isGeneralizedHeisenberg_ofSSKEObj₁ hnd hw₁)).2
  rw [isHeisenberg_iff]
  refine ⟨hZ, ?_⟩
  rw [hZ, (ofSSKEDerivedEquivW A₁).finrank_eq]
  exact hW₁

private lemma isHeisenberg_restricted₂ {F : Type u} [Field F] {A : SSKEObj F}
    (h : IsDecomposableSSKE A) (hnd : IsNonDegenerateBilinear A.f) (hw₂ : Nontrivial h.W₂)
    (hW₂ : Module.finrank F h.W₂ = 1) :
    IsHeisenberg (ofSSKEObj (h.restrictedSSKEObj₂ hw₂)).grading := by
  let A₂ := h.restrictedSSKEObj₂ hw₂
  have hZ : centerSubmodule (ofSSKEObj A₂).grading = derivedSubmodule (ofSSKEObj A₂).grading :=
    ((isGeneralizedHeisenberg_iff _).mp (h.isGeneralizedHeisenberg_ofSSKEObj₂ hnd hw₂)).2
  rw [isHeisenberg_iff]
  refine ⟨hZ, ?_⟩
  rw [hZ, (ofSSKEDerivedEquivW A₂).finrank_eq]
  exact hW₂

/-- **Theorem `\label{the3.20}`** (`main.tex:1107–1120`): for a rank-`2` decomposable
nondegenerate object `A : SSKEObj F` with `dim W₁ = dim W₂ = 1`, `W₁` and `W₂` are disjoint,
`sskeEpicenter A = Z^*(f̄₁) ⊕ Z^*(f̄₂)`, and `ofSSKEObj A` is isomorphic to a direct product of
two canonical Heisenberg Lie superalgebras according to the parities of `W₁` and `W₂`. -/
theorem the3_20 {F : Type u} [Field F] [NeZero (2 : F)]
    (hsq : ∀ a : F, ∃ b : F, b * b = a) (A : SSKEObj.{u} F)
    (hnd : IsNonDegenerateBilinear A.f) (h : IsDecomposableSSKE A)
    (hW : Module.finrank F A.W = 2) (hW₁ : Module.finrank F h.W₁ = 1)
    (hW₂ : Module.finrank F h.W₂ = 1) :
    let hw₁ := h.nontrivial_W₁_of_nonDegenerate hnd
    let hw₂ := h.nontrivial_W₂_of_nonDegenerate hnd
    Disjoint h.W₁ h.W₂ ∧
    sskeEpicenter A =
      (sskeEpicenter (h.restrictedSSKEObj₁ hw₁)).map h.W₁.subtype ⊔
        (sskeEpicenter (h.restrictedSSKEObj₂ hw₂)).map h.W₂.subtype ∧
    Disjoint ((sskeEpicenter (h.restrictedSSKEObj₁ hw₁)).map h.W₁.subtype)
      ((sskeEpicenter (h.restrictedSSKEObj₂ hw₂)).map h.W₂.subtype) ∧
    ((Module.finrank F ↥(A.𝒲 0 ⊓ h.W₁) = 1 ∧ Module.finrank F ↥(A.𝒲 0 ⊓ h.W₂) = 1) →
      ∃ m n m' n' : ℕ, 1 ≤ m + n ∧ 1 ≤ m' + n' ∧
        Nonempty (
          let _ := evenHeisenbergModel F m n
          let _ := evenHeisenbergModel F m' n'
          let _ := decompositionDirectProdGrading
            (evenHeisenbergGrading F m n) (evenHeisenbergGrading F m' n')
          let _ := LieSuperalgebra.prod
            (evenHeisenbergGrading F m n) (evenHeisenbergGrading F m' n')
          LieSuperalgebra.Equiv F (ofSSKEObj A).grading
            (directProdGrading (evenHeisenbergGrading F m n) (evenHeisenbergGrading F m' n')))) ∧
    ((Module.finrank F ↥(A.𝒲 1 ⊓ h.W₁) = 1 ∧ Module.finrank F ↥(A.𝒲 1 ⊓ h.W₂) = 1) →
      ∃ l l' : ℕ, 1 ≤ l ∧ 1 ≤ l' ∧
        Nonempty (
          let _ := oddHeisenbergModel F l
          let _ := oddHeisenbergModel F l'
          let _ := decompositionDirectProdGrading
            (oddHeisenbergGrading F l) (oddHeisenbergGrading F l')
          let _ := LieSuperalgebra.prod (oddHeisenbergGrading F l) (oddHeisenbergGrading F l')
          LieSuperalgebra.Equiv F (ofSSKEObj A).grading
            (directProdGrading (oddHeisenbergGrading F l) (oddHeisenbergGrading F l')))) ∧
    ((Module.finrank F ↥(A.𝒲 0 ⊓ h.W₁) = 1 ∧ Module.finrank F ↥(A.𝒲 1 ⊓ h.W₂) = 1) →
      ∃ m n l : ℕ, 1 ≤ m + n ∧ 1 ≤ l ∧
        Nonempty (
          let _ := evenHeisenbergModel F m n
          let _ := oddHeisenbergModel F l
          let _ := decompositionDirectProdGrading
            (evenHeisenbergGrading F m n) (oddHeisenbergGrading F l)
          let _ := LieSuperalgebra.prod (evenHeisenbergGrading F m n) (oddHeisenbergGrading F l)
          LieSuperalgebra.Equiv F (ofSSKEObj A).grading
            (directProdGrading (evenHeisenbergGrading F m n) (oddHeisenbergGrading F l)))) := by
  intro hw₁ hw₂
  let _ := decompositionDirectProdGrading
    (ofSSKEObj (h.restrictedSSKEObj₁ hw₁)).grading
    (ofSSKEObj (h.restrictedSSKEObj₂ hw₂)).grading
  let _ := LieSuperalgebra.prod
    (ofSSKEObj (h.restrictedSSKEObj₁ hw₁)).grading
    (ofSSKEObj (h.restrictedSSKEObj₂ hw₂)).grading
  have hW_disj : Disjoint h.W₁ h.W₂ := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq h.W₁ h.W₂
    rw [h.W₁_sup_W₂_eq_top, finrank_top, hW, hW₁, hW₂] at hsum
    have hinf0 : Module.finrank F ↥(h.W₁ ⊓ h.W₂) = 0 := by omega
    exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hinf0)
  obtain ⟨hepi_eq, hepi_disj, ⟨eProd⟩⟩ := (lem3_161_part2 h hnd).2 hW_disj
  have hH1 := isHeisenberg_restricted₁ h hnd hw₁ hW₁
  have hH2 := isHeisenberg_restricted₂ h hnd hw₂ hW₂
  refine ⟨hW_disj, hepi_eq, hepi_disj, ?_, ?_, ?_⟩
  · rintro ⟨h01, h02⟩
    have hev1 : IsEvenCenterHeisenberg (ofSSKEObj (h.restrictedSSKEObj₁ hw₁)).grading :=
      (isEvenCenterHeisenberg_iff _).mpr
        ⟨hH1, (restrictedCenterGradingEquiv₁ h hnd hw₁ 0).finrank_eq.trans h01⟩
    have hev2 : IsEvenCenterHeisenberg (ofSSKEObj (h.restrictedSSKEObj₂ hw₂)).grading :=
      (isEvenCenterHeisenberg_iff _).mpr
        ⟨hH2, (restrictedCenterGradingEquiv₂ h hnd hw₂ 0).finrank_eq.trans h02⟩
    obtain ⟨m, n, hmn, _, _, ⟨e₁⟩⟩ := evenHeisenberg_classification hsq _ hev1
    obtain ⟨m', n', hm'n', _, _, ⟨e₂⟩⟩ := evenHeisenberg_classification hsq _ hev2
    refine ⟨m, n, m', n', hmn, hm'n', ?_⟩
    let _ := evenHeisenbergModel F m n
    let _ := evenHeisenbergModel F m' n'
    let _ := decompositionDirectProdGrading
      (evenHeisenbergGrading F m n) (evenHeisenbergGrading F m' n')
    let _ := LieSuperalgebra.prod
      (evenHeisenbergGrading F m n) (evenHeisenbergGrading F m' n')
    exact ⟨eProd.trans (Iso.prod e₁ e₂)⟩
  · rintro ⟨h11, h12⟩
    have hodd1 : IsOddCenterHeisenberg (ofSSKEObj (h.restrictedSSKEObj₁ hw₁)).grading :=
      (isOddCenterHeisenberg_iff _).mpr
        ⟨hH1, (restrictedCenterGradingEquiv₁ h hnd hw₁ 1).finrank_eq.trans h11⟩
    have hodd2 : IsOddCenterHeisenberg (ofSSKEObj (h.restrictedSSKEObj₂ hw₂)).grading :=
      (isOddCenterHeisenberg_iff _).mpr
        ⟨hH2, (restrictedCenterGradingEquiv₂ h hnd hw₂ 1).finrank_eq.trans h12⟩
    obtain ⟨l, hl, _, _, ⟨e₁⟩⟩ := oddHeisenberg_classification _ hodd1
    obtain ⟨l', hl', _, _, ⟨e₂⟩⟩ := oddHeisenberg_classification _ hodd2
    refine ⟨l, l', hl, hl', ?_⟩
    let _ := oddHeisenbergModel F l
    let _ := oddHeisenbergModel F l'
    let _ := decompositionDirectProdGrading
      (oddHeisenbergGrading F l) (oddHeisenbergGrading F l')
    let _ := LieSuperalgebra.prod (oddHeisenbergGrading F l) (oddHeisenbergGrading F l')
    exact ⟨eProd.trans (Iso.prod e₁ e₂)⟩
  · rintro ⟨h01, h12⟩
    have hev1 : IsEvenCenterHeisenberg (ofSSKEObj (h.restrictedSSKEObj₁ hw₁)).grading :=
      (isEvenCenterHeisenberg_iff _).mpr
        ⟨hH1, (restrictedCenterGradingEquiv₁ h hnd hw₁ 0).finrank_eq.trans h01⟩
    have hodd2 : IsOddCenterHeisenberg (ofSSKEObj (h.restrictedSSKEObj₂ hw₂)).grading :=
      (isOddCenterHeisenberg_iff _).mpr
        ⟨hH2, (restrictedCenterGradingEquiv₂ h hnd hw₂ 1).finrank_eq.trans h12⟩
    obtain ⟨m, n, hmn, _, _, ⟨e₁⟩⟩ := evenHeisenberg_classification hsq _ hev1
    obtain ⟨l, hl, _, _, ⟨e₂⟩⟩ := oddHeisenberg_classification _ hodd2
    refine ⟨m, n, l, hmn, hl, ?_⟩
    let _ := evenHeisenbergModel F m n
    let _ := oddHeisenbergModel F l
    let _ := decompositionDirectProdGrading
      (evenHeisenbergGrading F m n) (oddHeisenbergGrading F l)
    let _ := LieSuperalgebra.prod (evenHeisenbergGrading F m n) (oddHeisenbergGrading F l)
    exact ⟨eProd.trans (Iso.prod e₁ e₂)⟩

end Theorem3_20

end Papers.arxiv_2303_15088
