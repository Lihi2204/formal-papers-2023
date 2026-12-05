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

public import Papers.arxiv_2303_15088.DecomposableJacobiator
public import Papers.arxiv_2303_15088.MaximalRankHeisenberg

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Central Sums of Generalized Heisenberg Lie Superalgebras in $\mathcal{SSKE}$

Formalization of the central sum definition and Lemmas `\label{lem3.161}`, `\label{lem3.16}`, and
`\label{lem3.17}` (lines 1024–1093) in Section 3 of Ibrahem Yakzan Hasan and Rudra Narayan Padhan,
"Finite-dimensional nilpotent Lie superalgebras of class two and skew-supersymmetric bilinear
maps" (`arXiv:2303.15088`):

- `IsCentralSum`: central sum `L = H ⋄ K` of two graded subsuperalgebras (lines 1024–1026).
- `IsDecomposableSSKE.restrictedSSKEObj₁`, `IsDecomposableSSKE.restrictedSSKEObj₂`,
  `IsDecomposableSSKE.nontrivial_W₁_of_nonDegenerate`,
  `IsDecomposableSSKE.nontrivial_W₂_of_nonDegenerate`, `IsDecomposableSSKE.nonDegenerate_f₁`,
  `IsDecomposableSSKE.nonDegenerate_f₂`, `IsDecomposableSSKE.isGeneralizedHeisenberg_ofSSKEObj`,
  `IsDecomposableSSKE.isGeneralizedHeisenberg_ofSSKEObj₁`,
  `IsDecomposableSSKE.isGeneralizedHeisenberg_ofSSKEObj₂`: restricted $\mathcal{SSKE}$ summands,
  nondegeneracy, and generalized Heisenberg properties of decomposable objects.
- `IsDecomposableSSKE.subalgebraCarrier₁`, `IsDecomposableSSKE.subalgebraCarrier₂`,
  `IsDecomposableSSKE.isoSubalgebra₁`, `IsDecomposableSSKE.isoSubalgebra₂`,
  `IsDecomposableSSKE.isCentralSum`, `lem3_161_part1`, `lem3_161_part2`: central sum and direct
  product decompositions (`\label{lem3.161}`, lines 1044–1054).
- `lem3_16`: epicenter `Z^*(f) = W` when `dim W = 2` and `W₁ = W₂ = W` (`\label{lem3.16}`,
  lines 1080–1082).
- `lem3_17`: epicenter `Z^*(f) = W` or `Z^*(f) = W₂` when `dim W = 2`, `W₁ = W`, and `dim W₂ = 1`
  (`\label{lem3.17}`, lines 1091–1093).

## Main declarations

- `Papers.«arxiv-2303.15088».IsCentralSum`
- `Papers.«arxiv-2303.15088».IsDecomposableSSKE.restrictedSSKEObj₁`
- `Papers.«arxiv-2303.15088».IsDecomposableSSKE.restrictedSSKEObj₂`
- `Papers.«arxiv-2303.15088».IsDecomposableSSKE.nontrivial_W₁_of_nonDegenerate`
- `Papers.«arxiv-2303.15088».IsDecomposableSSKE.nontrivial_W₂_of_nonDegenerate`
- `Papers.«arxiv-2303.15088».IsDecomposableSSKE.nonDegenerate_f₁`
- `Papers.«arxiv-2303.15088».IsDecomposableSSKE.nonDegenerate_f₂`
- `Papers.«arxiv-2303.15088».IsDecomposableSSKE.subalgebraCarrier₁`
- `Papers.«arxiv-2303.15088».IsDecomposableSSKE.subalgebraCarrier₂`
- `Papers.«arxiv-2303.15088».IsDecomposableSSKE.isoSubalgebra₁`
- `Papers.«arxiv-2303.15088».IsDecomposableSSKE.isoSubalgebra₂`
- `Papers.«arxiv-2303.15088».IsDecomposableSSKE.isCentralSum`
- `Papers.«arxiv-2303.15088».lem3_161_part1`
- `Papers.«arxiv-2303.15088».lem3_161_part2`
- `Papers.«arxiv-2303.15088».lem3_16`
- `Papers.«arxiv-2303.15088».lem3_17`
-/

public section

namespace Papers.arxiv_2303_15088

open Superalgebra TensorProduct
open LieSuperalgebra hiding Module Subalgebra Equiv

universe u

/-! ### Central sums of Lie superalgebras -/

section CentralSum

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- A Lie superalgebra `(L, ℒ)` is a **central sum** of two graded subsuperalgebras `H` and `K`
(`H ⋄ K`) if `H ⊔ K = ⊤`, `[H, K] = 0`, and `H ⊓ K ≤ Z(L)`. -/
def IsCentralSum (H K : Submodule R L) : Prop :=
  Superalgebra.IsGradedSubmodule ℒ H ∧
  Superalgebra.IsGradedSubmodule ℒ K ∧
  (∀ x ∈ H, ∀ y ∈ H, bracket ℒ x y ∈ H) ∧
  (∀ x ∈ K, ∀ y ∈ K, bracket ℒ x y ∈ K) ∧
  H ⊔ K = ⊤ ∧
  (∀ h ∈ H, ∀ k ∈ K, bracket ℒ h k = 0) ∧
  H ⊓ K ≤ centerSubmodule ℒ

/-- Defining formula for `IsCentralSum`. -/
theorem isCentralSum_def (H K : Submodule R L) :
    IsCentralSum ℒ H K =
      (Superalgebra.IsGradedSubmodule ℒ H ∧
      Superalgebra.IsGradedSubmodule ℒ K ∧
      (∀ x ∈ H, ∀ y ∈ H, bracket ℒ x y ∈ H) ∧
      (∀ x ∈ K, ∀ y ∈ K, bracket ℒ x y ∈ K) ∧
      H ⊔ K = ⊤ ∧
      (∀ h ∈ H, ∀ k ∈ K, bracket ℒ h k = 0) ∧
      H ⊓ K ≤ centerSubmodule ℒ) := by rfl

/-- Characterization of `IsCentralSum`. -/
@[simp, grind =] theorem isCentralSum_iff {H K : Submodule R L} :
    IsCentralSum ℒ H K ↔
      Superalgebra.IsGradedSubmodule ℒ H ∧
      Superalgebra.IsGradedSubmodule ℒ K ∧
      (∀ x ∈ H, ∀ y ∈ H, bracket ℒ x y ∈ H) ∧
      (∀ x ∈ K, ∀ y ∈ K, bracket ℒ x y ∈ K) ∧
      H ⊔ K = ⊤ ∧
      (∀ h ∈ H, ∀ k ∈ K, bracket ℒ h k = 0) ∧
      H ⊓ K ≤ centerSubmodule ℒ := Iff.rfl

/-- Symmetry of the central sum relation `IsCentralSum ℒ H K`. -/
theorem IsCentralSum.symm {H K : Submodule R L} (hHK : IsCentralSum ℒ H K) :
    IsCentralSum ℒ K H := by
  rcases hHK with ⟨hH, hK, hbrH, hbrK, hsup, hcomm, hinf⟩
  refine ⟨hK, hH, hbrK, hbrH, by rwa [sup_comm], fun k hk h hh ↦ ?_, by rwa [inf_comm]⟩
  have hhom : ∀ {i j : ZMod 2} {a b : L}, a ∈ ℒ i → a ∈ H → b ∈ ℒ j → b ∈ K →
      bracket ℒ b a = 0 := fun {i j a b} ha haH hb hbK ↦
    (bracket_eq_zero_comm_of_mem ℒ ha hb).mp (hcomm a haH b hbK)
  rw [← proj_zero_add_proj_one ℒ k, ← proj_zero_add_proj_one ℒ h]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem ℒ 0 h) (hH 0 h hh) (proj_mem ℒ 0 k) (hK 0 k hk),
    hhom (proj_mem ℒ 1 h) (hH 1 h hh) (proj_mem ℒ 0 k) (hK 0 k hk),
    hhom (proj_mem ℒ 0 h) (hH 0 h hh) (proj_mem ℒ 1 k) (hK 1 k hk),
    hhom (proj_mem ℒ 1 h) (hH 1 h hh) (proj_mem ℒ 1 k) (hK 1 k hk)]
  simp

end CentralSum

/-! ### Private helpers for graded complementary submodules -/

private lemma proj_directProdGrading_eq {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (𝒱 : ZMod 2 → Submodule F V) (𝒲 : ZMod 2 → Submodule F W)
    [DirectSum.Decomposition 𝒱] [DirectSum.Decomposition 𝒲] (i : ZMod 2) (p : V × W) :
    let _ := decompositionDirectProdGrading 𝒱 𝒲
    proj (directProdGrading 𝒱 𝒲) i p = (proj 𝒱 i p.1, proj 𝒲 i p.2) := by
  let _ := decompositionDirectProdGrading 𝒱 𝒲
  have hp : p = (proj 𝒱 0 p.1, proj 𝒲 0 p.2) + (proj 𝒱 1 p.1, proj 𝒲 1 p.2) :=
    Prod.ext (proj_zero_add_proj_one 𝒱 p.1).symm (proj_zero_add_proj_one 𝒲 p.2).symm
  have h0 : (proj 𝒱 0 p.1, proj 𝒲 0 p.2) ∈ directProdGrading 𝒱 𝒲 0 :=
    (mem_directProdGrading_iff).mpr ⟨proj_mem 𝒱 0 p.1, proj_mem 𝒲 0 p.2⟩
  have h1 : (proj 𝒱 1 p.1, proj 𝒲 1 p.2) ∈ directProdGrading 𝒱 𝒲 1 :=
    (mem_directProdGrading_iff).mpr ⟨proj_mem 𝒱 1 p.1, proj_mem 𝒲 1 p.2⟩
  calc proj (directProdGrading 𝒱 𝒲) i p
      = proj (directProdGrading 𝒱 𝒲) i
          ((proj 𝒱 0 p.1, proj 𝒲 0 p.2) + (proj 𝒱 1 p.1, proj 𝒲 1 p.2)) := by rw [← hp]
    _ = proj (directProdGrading 𝒱 𝒲) i (proj 𝒱 0 p.1, proj 𝒲 0 p.2) +
          proj (directProdGrading 𝒱 𝒲) i (proj 𝒱 1 p.1, proj 𝒲 1 p.2) := map_add _ _ _
    _ = (proj 𝒱 i p.1, proj 𝒲 i p.2) := by
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rw [proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
        · rw [proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]

private lemma projectionOnto_mem_grading {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {ℳ : ZMod 2 → Submodule F M} [DirectSum.Decomposition ℳ] {S₁ S₂ : Submodule F M}
    (hS₁ : Superalgebra.IsGradedSubmodule ℳ S₁) (hS₂ : Superalgebra.IsGradedSubmodule ℳ S₂)
    (hcomp : IsCompl S₁ S₂) {i : ZMod 2} {x : M} (hx : x ∈ ℳ i) :
    ((S₁.projectionOnto S₂ hcomp x : ↥S₁) : M) ∈ ℳ i := by
  let y₁ : M := ((S₁.projectionOnto S₂ hcomp x : ↥S₁) : M)
  let y₂ : M := ((S₂.projectionOnto S₁ hcomp.symm x : ↥S₂) : M)
  have hsum : y₁ + y₂ = x := Submodule.projection_add_projection_eq_self hcomp x
  have hproj_other : proj ℳ (i + 1) y₁ = 0 := by
    have h0 : proj ℳ (i + 1) y₁ + proj ℳ (i + 1) y₂ = 0 := by
      rw [← map_add, hsum, proj_of_mem_ne ℳ hx
        (by rcases eq_zero_or_eq_one i with rfl | rfl <;> decide)]
    have hmem1 : proj ℳ (i + 1) y₁ ∈ S₁ :=
      hS₁ (i + 1) y₁ ((S₁.projectionOnto S₂ hcomp x : ↥S₁)).2
    have hmem2 : proj ℳ (i + 1) y₁ ∈ S₂ := by
      rw [eq_neg_of_add_eq_zero_left h0]
      exact S₂.neg_mem (hS₂ (i + 1) y₂ ((S₂.projectionOnto S₁ hcomp.symm x : ↥S₂)).2)
    have hbot : proj ℳ (i + 1) y₁ ∈ (⊥ : Submodule F M) := by
      rw [← hcomp.inf_eq_bot]; exact ⟨hmem1, hmem2⟩
    exact (Submodule.mem_bot F).mp hbot
  have hdecomp : proj ℳ i y₁ + proj ℳ (i + 1) y₁ = y₁ := by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · simp [proj_zero_add_proj_one ℳ y₁]
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, add_comm]
      exact proj_zero_add_proj_one ℳ y₁
  change y₁ ∈ ℳ i
  rw [← hdecomp, hproj_other, add_zero]
  exact proj_mem ℳ i y₁

private lemma nontrivial_span_of_nonDegenerate {F : Type u} [Field F] (A : SSKEObj F)
    (hnd : IsNonDegenerateBilinear A.f) {S₁ S₂ : Submodule F A.V}
    (hcomp : IsCompl S₁ S₂) (hnS₁ : Nontrivial S₁)
    (hortho : ∀ u ∈ S₁, ∀ v ∈ S₂, A.f v u = 0) :
    Nontrivial (Submodule.span F {w : A.W | ∃ u ∈ S₁, ∃ v ∈ S₁, A.f u v = w}) := by
  obtain ⟨u₁, hu₁_ne⟩ := exists_ne (0 : ↥S₁)
  have hu₁_val : (u₁ : A.V) ≠ 0 := fun h ↦ hu₁_ne (Subtype.ext h)
  have hex : ∃ x : A.V, A.f x u₁.1 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu₁_val (isNonDegenerateBilinear_iff.mp hnd u₁.1 hall)
  obtain ⟨x, hx⟩ := hex
  have hx_sup : x ∈ S₁ ⊔ S₂ := by rw [hcomp.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hx_sup with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rw [map_add, LinearMap.add_apply, hortho u₁.1 u₁.2 x₂ hx₂, add_zero] at hx
  refine nontrivial_of_ne
    ⟨A.f x₁ u₁.1, Submodule.subset_span ⟨x₁, hx₁, u₁.1, u₁.2, rfl⟩⟩ 0 ?_
  intro h0
  exact hx (congrArg Subtype.val h0)

private lemma nonDegenerate_restrict_of_ortho {F : Type u} [Field F] (A : SSKEObj F)
    (hnd : IsNonDegenerateBilinear A.f) {S₁ S₂ : Submodule F A.V}
    (hcomp : IsCompl S₁ S₂) (hortho : ∀ u ∈ S₁, ∀ v ∈ S₂, A.f v u = 0)
    {W₁ : Submodule F A.W} (g : ↥S₁ →ₗ[F] ↥S₁ →ₗ[F] ↥W₁)
    (hg : ∀ u v : ↥S₁, (g u v : A.W) = A.f u.1 v.1) :
    IsNonDegenerateBilinear g := by
  rw [isNonDegenerateBilinear_iff]
  intro u hu
  refine Subtype.ext (isNonDegenerateBilinear_iff.mp hnd u.1 fun x ↦ ?_)
  have hx_sup : x ∈ S₁ ⊔ S₂ := by rw [hcomp.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hx_sup with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rw [map_add, LinearMap.add_apply, hortho u.1 u.2 x₂ hx₂, add_zero, ← hg ⟨x₁, hx₁⟩ u,
    hu ⟨x₁, hx₁⟩, ZeroMemClass.coe_zero]

/-! ### Restricted $\mathcal{SSKE}$ summands, nondegeneracy, and generalized Heisenberg property -/

section DecomposableHeisenberg

variable {F : Type u} [Field F] {A : SSKEObj F} (h : IsDecomposableSSKE A)

/-- Transparent restricted $\mathcal{SSKE}$ object `f₁ : V₁ × V₁ → W₁` of a decomposable
object `A` when `Nontrivial h.W₁`. -/
abbrev IsDecomposableSSKE.restrictedSSKEObj₁ (hw₁ : Nontrivial h.W₁) : SSKEObj F :=
  let g : ↥h.V₁ →ₗ[F] ↥h.V₁ →ₗ[F] ↥h.W₁ :=
    LinearMap.mk₂ F
      (fun u v ↦ ⟨A.f u.1 v.1, by
        rw [h.W₁_def]; exact Submodule.subset_span ⟨u.1, u.2, v.1, v.2, rfl⟩⟩)
      (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
      (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
  { V := ↥h.V₁
    addCommGroupV := inferInstance
    moduleV := inferInstance
    finiteDimensionalV := inferInstance
    nontrivialV := h.nontrivialV₁
    𝒱 := Superalgebra.subGrading A.𝒱 h.V₁
    decompositionV := Superalgebra.decompositionSubGrading A.𝒱 h.isGradedV₁
    W := ↥h.W₁
    addCommGroupW := inferInstance
    moduleW := inferInstance
    finiteDimensionalW := inferInstance
    nontrivialW := hw₁
    𝒲 := Superalgebra.subGrading A.𝒲 h.W₁
    decompositionW := Superalgebra.decompositionSubGrading A.𝒲 h.isGradedW₁
    f := g
    gradingPreserving := isGradingPreservingBilinear_iff.mpr fun i j u v hu hv ↦
      (isGradingPreservingBilinear_iff.mp A.gradingPreserving) i j u.1 v.1 hu hv
    skewSuperSymmetric := isSkewSuperSymmetricBilinear_iff.mpr fun i j u v hu hv ↦
      Subtype.ext <| by
        change A.f u.1 v.1 = -((Superalgebra.koszulSign i j • g v u : ↥h.W₁) : A.W)
        rw [Submodule.coe_smul_of_tower]
        exact (isSkewSuperSymmetricBilinear_iff.mp A.skewSuperSymmetric) i j u.1 v.1 hu hv
    span_range := by
      refine eq_top_iff.mpr fun w _ ↦ ?_
      have hle : h.W₁ ≤ (Submodule.span F {z : ↥h.W₁ | ∃ u v : ↥h.V₁, g u v = z}).map
          h.W₁.subtype := by
        conv_lhs => rw [h.W₁_def]
        rw [Submodule.span_le]
        rintro _ ⟨u, hu, v, hv, rfl⟩
        exact ⟨g ⟨u, hu⟩ ⟨v, hv⟩, Submodule.subset_span ⟨⟨u, hu⟩, ⟨v, hv⟩, rfl⟩, rfl⟩
      obtain ⟨z, hz, hzw⟩ := Submodule.mem_map.mp (hle w.2)
      rwa [← Subtype.ext hzw] }

/-- Transparent restricted $\mathcal{SSKE}$ object `f₂ : V₂ × V₂ → W₂` of a decomposable
object `A` when `Nontrivial h.W₂`. -/
abbrev IsDecomposableSSKE.restrictedSSKEObj₂ (hw₂ : Nontrivial h.W₂) : SSKEObj F :=
  let g : ↥h.V₂ →ₗ[F] ↥h.V₂ →ₗ[F] ↥h.W₂ :=
    LinearMap.mk₂ F
      (fun u v ↦ ⟨A.f u.1 v.1, by
        rw [h.W₂_def]; exact Submodule.subset_span ⟨u.1, u.2, v.1, v.2, rfl⟩⟩)
      (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
      (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
  { V := ↥h.V₂
    addCommGroupV := inferInstance
    moduleV := inferInstance
    finiteDimensionalV := inferInstance
    nontrivialV := h.nontrivialV₂
    𝒱 := Superalgebra.subGrading A.𝒱 h.V₂
    decompositionV := Superalgebra.decompositionSubGrading A.𝒱 h.isGradedV₂
    W := ↥h.W₂
    addCommGroupW := inferInstance
    moduleW := inferInstance
    finiteDimensionalW := inferInstance
    nontrivialW := hw₂
    𝒲 := Superalgebra.subGrading A.𝒲 h.W₂
    decompositionW := Superalgebra.decompositionSubGrading A.𝒲 h.isGradedW₂
    f := g
    gradingPreserving := isGradingPreservingBilinear_iff.mpr fun i j u v hu hv ↦
      (isGradingPreservingBilinear_iff.mp A.gradingPreserving) i j u.1 v.1 hu hv
    skewSuperSymmetric := isSkewSuperSymmetricBilinear_iff.mpr fun i j u v hu hv ↦
      Subtype.ext <| by
        change A.f u.1 v.1 = -((Superalgebra.koszulSign i j • g v u : ↥h.W₂) : A.W)
        rw [Submodule.coe_smul_of_tower]
        exact (isSkewSuperSymmetricBilinear_iff.mp A.skewSuperSymmetric) i j u.1 v.1 hu hv
    span_range := by
      refine eq_top_iff.mpr fun w _ ↦ ?_
      have hle : h.W₂ ≤ (Submodule.span F {z : ↥h.W₂ | ∃ u v : ↥h.V₂, g u v = z}).map
          h.W₂.subtype := by
        conv_lhs => rw [h.W₂_def]
        rw [Submodule.span_le]
        rintro _ ⟨u, hu, v, hv, rfl⟩
        exact ⟨g ⟨u, hu⟩ ⟨v, hv⟩, Submodule.subset_span ⟨⟨u, hu⟩, ⟨v, hv⟩, rfl⟩, rfl⟩
      obtain ⟨z, hz, hzw⟩ := Submodule.mem_map.mp (hle w.2)
      rwa [← Subtype.ext hzw] }

/-- For a decomposable nondegenerate `SSKEObj`, the first image subspace `h.W₁` is nontrivial. -/
theorem IsDecomposableSSKE.nontrivial_W₁_of_nonDegenerate
    (hnd : IsNonDegenerateBilinear A.f) : Nontrivial h.W₁ := by
  rw [h.W₁_def]
  exact nontrivial_span_of_nonDegenerate A hnd h.isCompl h.nontrivialV₁
    (fun _ hu _ hv ↦ h.orthogonal_symm hu hv)

/-- For a decomposable nondegenerate `SSKEObj`, the second image subspace `h.W₂` is nontrivial. -/
theorem IsDecomposableSSKE.nontrivial_W₂_of_nonDegenerate
    (hnd : IsNonDegenerateBilinear A.f) : Nontrivial h.W₂ := by
  rw [h.W₂_def]
  exact nontrivial_span_of_nonDegenerate A hnd h.isCompl.symm h.nontrivialV₂
    (fun u hu v hv ↦ h.orthogonal v hv u hu)

/-- The first restricted bilinear map `f₁` of a decomposable nondegenerate `SSKEObj` is
nondegenerate. -/
theorem IsDecomposableSSKE.nonDegenerate_f₁ (hnd : IsNonDegenerateBilinear A.f)
    (hw₁ : Nontrivial h.W₁) : IsNonDegenerateBilinear (h.restrictedSSKEObj₁ hw₁).f :=
  nonDegenerate_restrict_of_ortho A hnd h.isCompl
    (fun _ hu _ hv ↦ h.orthogonal_symm hu hv) _ (fun _ _ ↦ rfl)

/-- The second restricted bilinear map `f₂` of a decomposable nondegenerate `SSKEObj` is
nondegenerate. -/
theorem IsDecomposableSSKE.nonDegenerate_f₂ (hnd : IsNonDegenerateBilinear A.f)
    (hw₂ : Nontrivial h.W₂) : IsNonDegenerateBilinear (h.restrictedSSKEObj₂ hw₂).f :=
  nonDegenerate_restrict_of_ortho A hnd h.isCompl.symm
    (fun u hu v hv ↦ h.orthogonal v hv u hu) _ (fun _ _ ↦ rfl)

/-- The Lie superalgebra `ofSSKEObj A` associated to a nondegenerate `SSKEObj` is generalized
Heisenberg. -/
theorem IsDecomposableSSKE.isGeneralizedHeisenberg_ofSSKEObj
    (hnd : IsNonDegenerateBilinear A.f) :
    LieSuperalgebra.IsGeneralizedHeisenberg (ofSSKEObj A).grading :=
  isGeneralizedHeisenberg_ofSSKEObj_of_nonDegenerate A hnd

/-- The Lie superalgebra `ofSSKEObj (h.restrictedSSKEObj₁ hw₁)` is generalized Heisenberg when `A.f`
is nondegenerate. -/
theorem IsDecomposableSSKE.isGeneralizedHeisenberg_ofSSKEObj₁
    (hnd : IsNonDegenerateBilinear A.f) (hw₁ : Nontrivial h.W₁) :
    LieSuperalgebra.IsGeneralizedHeisenberg (ofSSKEObj (h.restrictedSSKEObj₁ hw₁)).grading :=
  isGeneralizedHeisenberg_ofSSKEObj_of_nonDegenerate _ (h.nonDegenerate_f₁ hnd hw₁)

/-- The Lie superalgebra `ofSSKEObj (h.restrictedSSKEObj₂ hw₂)` is generalized Heisenberg when `A.f`
is nondegenerate. -/
theorem IsDecomposableSSKE.isGeneralizedHeisenberg_ofSSKEObj₂
    (hnd : IsNonDegenerateBilinear A.f) (hw₂ : Nontrivial h.W₂) :
    LieSuperalgebra.IsGeneralizedHeisenberg (ofSSKEObj (h.restrictedSSKEObj₂ hw₂)).grading :=
  isGeneralizedHeisenberg_ofSSKEObj_of_nonDegenerate _ (h.nonDegenerate_f₂ hnd hw₂)

end DecomposableHeisenberg

/-! ### Central sum and direct product decompositions (`lem3.161`) -/

section Lemma3_161

variable {F : Type u} [Field F] {A : SSKEObj F} (h : IsDecomposableSSKE A)

/-- First graded subsuperalgebra carrier `V₁ × W₁` inside `(ofSSKEObj A).carrier`. -/
def IsDecomposableSSKE.subalgebraCarrier₁ : Submodule F (ofSSKEObj A).carrier :=
  (h.V₁.prod h.W₁).comap (ofSSKECarrierEquiv A).toLinearMap

/-- Second graded subsuperalgebra carrier `V₂ × W₂` inside `(ofSSKEObj A).carrier`. -/
def IsDecomposableSSKE.subalgebraCarrier₂ : Submodule F (ofSSKEObj A).carrier :=
  (h.V₂.prod h.W₂).comap (ofSSKECarrierEquiv A).toLinearMap

/-- `h.subalgebraCarrier₁` is a graded submodule of `(ofSSKEObj A).grading`. -/
theorem IsDecomposableSSKE.isGradedSubmodule_subalgebraCarrier₁ :
    Superalgebra.IsGradedSubmodule (ofSSKEObj A).grading h.subalgebraCarrier₁ := by
  let _ := decompositionDirectProdGrading A.𝒱 A.𝒲
  intro i p hp
  have hproj := proj_directProdGrading_eq A.𝒱 A.𝒲 i (ofSSKECarrierEquiv A p)
  change (ofSSKECarrierEquiv A (proj (ofSSKEObj A).grading i p)).1 ∈ h.V₁ ∧
    (ofSSKECarrierEquiv A (proj (ofSSKEObj A).grading i p)).2 ∈ h.W₁
  exact ⟨(congrArg Prod.fst hproj) ▸ h.isGradedV₁ i (ofSSKECarrierEquiv A p).1 hp.1,
    (congrArg Prod.snd hproj) ▸ h.isGradedW₁ i (ofSSKECarrierEquiv A p).2 hp.2⟩

/-- `h.subalgebraCarrier₂` is a graded submodule of `(ofSSKEObj A).grading`. -/
theorem IsDecomposableSSKE.isGradedSubmodule_subalgebraCarrier₂ :
    Superalgebra.IsGradedSubmodule (ofSSKEObj A).grading h.subalgebraCarrier₂ := by
  let _ := decompositionDirectProdGrading A.𝒱 A.𝒲
  intro i p hp
  have hproj := proj_directProdGrading_eq A.𝒱 A.𝒲 i (ofSSKECarrierEquiv A p)
  change (ofSSKECarrierEquiv A (proj (ofSSKEObj A).grading i p)).1 ∈ h.V₂ ∧
    (ofSSKECarrierEquiv A (proj (ofSSKEObj A).grading i p)).2 ∈ h.W₂
  exact ⟨(congrArg Prod.fst hproj) ▸ h.isGradedV₂ i (ofSSKECarrierEquiv A p).1 hp.1,
    (congrArg Prod.snd hproj) ▸ h.isGradedW₂ i (ofSSKECarrierEquiv A p).2 hp.2⟩

/-- `h.subalgebraCarrier₁` is closed under the Lie superbracket of `ofSSKEObj A`. -/
theorem IsDecomposableSSKE.bracket_mem_subalgebraCarrier₁ :
    ∀ x ∈ h.subalgebraCarrier₁, ∀ y ∈ h.subalgebraCarrier₁,
      bracket (ofSSKEObj A).grading x y ∈ h.subalgebraCarrier₁ := fun x hx y hy ↦ by
  rw [ofSSKEObj_bracket]
  change (ofSSKECarrierEquiv A
      ((ofSSKECarrierEquiv A).symm (0, A.f x.1 y.1))).1 ∈ h.V₁ ∧
    (ofSSKECarrierEquiv A
      ((ofSSKECarrierEquiv A).symm (0, A.f x.1 y.1))).2 ∈ h.W₁
  rw [(ofSSKECarrierEquiv A).apply_symm_apply]
  refine ⟨zero_mem h.V₁, ?_⟩
  rw [h.W₁_def]
  exact Submodule.subset_span ⟨x.1, hx.1, y.1, hy.1, rfl⟩

/-- `h.subalgebraCarrier₂` is closed under the Lie superbracket of `ofSSKEObj A`. -/
theorem IsDecomposableSSKE.bracket_mem_subalgebraCarrier₂ :
    ∀ x ∈ h.subalgebraCarrier₂, ∀ y ∈ h.subalgebraCarrier₂,
      bracket (ofSSKEObj A).grading x y ∈ h.subalgebraCarrier₂ := fun x hx y hy ↦ by
  rw [ofSSKEObj_bracket]
  change (ofSSKECarrierEquiv A
      ((ofSSKECarrierEquiv A).symm (0, A.f x.1 y.1))).1 ∈ h.V₂ ∧
    (ofSSKECarrierEquiv A
      ((ofSSKECarrierEquiv A).symm (0, A.f x.1 y.1))).2 ∈ h.W₂
  rw [(ofSSKECarrierEquiv A).apply_symm_apply]
  refine ⟨zero_mem h.V₂, ?_⟩
  rw [h.W₂_def]
  exact Submodule.subset_span ⟨x.1, hx.1, y.1, hy.1, rfl⟩

private lemma mem_ofSSKEObj_grading_iff (A : SSKEObj F) (i : ZMod 2)
    (p : (ofSSKEObj A).carrier) :
    p ∈ (ofSSKEObj A).grading i ↔
      (ofSSKECarrierEquiv A p).1 ∈ A.𝒱 i ∧ (ofSSKECarrierEquiv A p).2 ∈ A.𝒲 i :=
  mem_directProdGrading_iff

/-- Canonical Lie superalgebra isomorphism between the first graded subsuperalgebra
`h.subalgebraCarrier₁` and `(ofSSKEObj (h.restrictedSSKEObj₁ hw₁)).grading`. -/
def IsDecomposableSSKE.isoSubalgebra₁ (hw₁ : Nontrivial h.W₁) :
    let _ := decompositionSubGrading (ofSSKEObj A).grading h.isGradedSubmodule_subalgebraCarrier₁
    let _ := LieSuperalgebra.subalgebra (ofSSKEObj A).grading
      h.isGradedSubmodule_subalgebraCarrier₁ h.bracket_mem_subalgebraCarrier₁
    LieSuperalgebra.Equiv F (subGrading (ofSSKEObj A).grading h.subalgebraCarrier₁)
      (ofSSKEObj (h.restrictedSSKEObj₁ hw₁)).grading :=
  let _ := decompositionSubGrading (ofSSKEObj A).grading h.isGradedSubmodule_subalgebraCarrier₁
  let _ := LieSuperalgebra.subalgebra (ofSSKEObj A).grading
    h.isGradedSubmodule_subalgebraCarrier₁ h.bracket_mem_subalgebraCarrier₁
  let A₁ := h.restrictedSSKEObj₁ hw₁
  let toFun : ↥h.subalgebraCarrier₁ → (ofSSKEObj A₁).carrier :=
    fun p ↦ (ofSSKECarrierEquiv A₁).symm
      (⟨(ofSSKECarrierEquiv A p.1).1, p.2.1⟩, ⟨(ofSSKECarrierEquiv A p.1).2, p.2.2⟩)
  let invFun : (ofSSKEObj A₁).carrier → ↥h.subalgebraCarrier₁ :=
    fun q ↦ ⟨(ofSSKECarrierEquiv A).symm
      ((ofSSKECarrierEquiv A₁ q).1.1, (ofSSKECarrierEquiv A₁ q).2.1),
      (ofSSKECarrierEquiv A₁ q).1.2, (ofSSKECarrierEquiv A₁ q).2.2⟩
  LieSuperalgebra.Equiv.ofHom
    { toLinearMap :=
        { toFun := toFun
          map_add' := fun p₁ p₂ ↦ (ofSSKECarrierEquiv A₁).injective <| by
            simp only [toFun, LinearEquiv.apply_symm_apply, map_add]
            rfl
          map_smul' := fun c p ↦ (ofSSKECarrierEquiv A₁).injective <| by
            simp only [toFun, LinearEquiv.apply_symm_apply, map_smul, RingHom.id_apply]
            rfl }
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun i p hp ↦ by
        rw [add_zero, mem_ofSSKEObj_grading_iff]
        rw [mem_subGrading_iff, mem_ofSSKEObj_grading_iff] at hp
        simp only [toFun]
        exact ⟨hp.1, hp.2⟩
      map_bracket' := fun p q ↦ (ofSSKECarrierEquiv A₁).injective <| by
        simp only [toFun, ofSSKEObj_bracket,
          LinearEquiv.apply_symm_apply]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (ofSSKECarrierEquiv A (bracket (ofSSKEObj A).grading p.1 q.1)).1 = 0
          rw [ofSSKEObj_bracket, LinearEquiv.apply_symm_apply]
        · change (ofSSKECarrierEquiv A (bracket (ofSSKEObj A).grading p.1 q.1)).2 =
            A.f (ofSSKECarrierEquiv A p.1).1 (ofSSKECarrierEquiv A q.1).1
          rw [ofSSKEObj_bracket, LinearEquiv.apply_symm_apply] }
    { toLinearMap :=
        { toFun := invFun
          map_add' := fun q₁ q₂ ↦ Subtype.ext <| (ofSSKECarrierEquiv A).injective <| by
            simp only [invFun, LinearEquiv.apply_symm_apply, map_add]
            rfl
          map_smul' := fun c q ↦ Subtype.ext <| (ofSSKECarrierEquiv A).injective <| by
            simp only [invFun, LinearEquiv.apply_symm_apply, map_smul, RingHom.id_apply]
            rfl }
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun i q hq ↦ by
        rw [add_zero, mem_subGrading_iff, mem_ofSSKEObj_grading_iff]
        rw [mem_ofSSKEObj_grading_iff] at hq
        simp only [invFun, LinearEquiv.apply_symm_apply]
        exact ⟨hq.1, hq.2⟩
      map_bracket' := fun p q ↦ Subtype.ext <| (ofSSKECarrierEquiv A).injective <| by
        change ofSSKECarrierEquiv A (invFun (bracket (ofSSKEObj A₁).grading p q)).1 =
          ofSSKECarrierEquiv A (bracket (ofSSKEObj A).grading (invFun p).1 (invFun q).1)
        simp only [invFun, ofSSKEObj_bracket, LinearEquiv.apply_symm_apply]
        rfl }
    (fun p ↦ Subtype.ext <| (ofSSKECarrierEquiv A).injective <| by
      change ofSSKECarrierEquiv A (invFun (toFun p)).1 = ofSSKECarrierEquiv A p.1
      simp only [toFun, invFun, LinearEquiv.apply_symm_apply])
    (fun q ↦ (ofSSKECarrierEquiv A₁).injective <| by
      change ofSSKECarrierEquiv A₁ (toFun (invFun q)) = ofSSKECarrierEquiv A₁ q
      simp only [toFun, invFun, LinearEquiv.apply_symm_apply]
      rfl)

/-- Canonical Lie superalgebra isomorphism between the second graded subsuperalgebra
`h.subalgebraCarrier₂` and `(ofSSKEObj (h.restrictedSSKEObj₂ hw₂)).grading`. -/
def IsDecomposableSSKE.isoSubalgebra₂ (hw₂ : Nontrivial h.W₂) :
    let _ := decompositionSubGrading (ofSSKEObj A).grading h.isGradedSubmodule_subalgebraCarrier₂
    let _ := LieSuperalgebra.subalgebra (ofSSKEObj A).grading
      h.isGradedSubmodule_subalgebraCarrier₂ h.bracket_mem_subalgebraCarrier₂
    LieSuperalgebra.Equiv F (subGrading (ofSSKEObj A).grading h.subalgebraCarrier₂)
      (ofSSKEObj (h.restrictedSSKEObj₂ hw₂)).grading :=
  let _ := decompositionSubGrading (ofSSKEObj A).grading h.isGradedSubmodule_subalgebraCarrier₂
  let _ := LieSuperalgebra.subalgebra (ofSSKEObj A).grading
    h.isGradedSubmodule_subalgebraCarrier₂ h.bracket_mem_subalgebraCarrier₂
  let A₂ := h.restrictedSSKEObj₂ hw₂
  let toFun : ↥h.subalgebraCarrier₂ → (ofSSKEObj A₂).carrier :=
    fun p ↦ (ofSSKECarrierEquiv A₂).symm
      (⟨(ofSSKECarrierEquiv A p.1).1, p.2.1⟩, ⟨(ofSSKECarrierEquiv A p.1).2, p.2.2⟩)
  let invFun : (ofSSKEObj A₂).carrier → ↥h.subalgebraCarrier₂ :=
    fun q ↦ ⟨(ofSSKECarrierEquiv A).symm
      ((ofSSKECarrierEquiv A₂ q).1.1, (ofSSKECarrierEquiv A₂ q).2.1),
      (ofSSKECarrierEquiv A₂ q).1.2, (ofSSKECarrierEquiv A₂ q).2.2⟩
  LieSuperalgebra.Equiv.ofHom
    { toLinearMap :=
        { toFun := toFun
          map_add' := fun p₁ p₂ ↦ (ofSSKECarrierEquiv A₂).injective <| by
            simp only [toFun, LinearEquiv.apply_symm_apply, map_add]
            rfl
          map_smul' := fun c p ↦ (ofSSKECarrierEquiv A₂).injective <| by
            simp only [toFun, LinearEquiv.apply_symm_apply, map_smul, RingHom.id_apply]
            rfl }
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun i p hp ↦ by
        rw [add_zero, mem_ofSSKEObj_grading_iff]
        rw [mem_subGrading_iff, mem_ofSSKEObj_grading_iff] at hp
        simp only [toFun]
        exact ⟨hp.1, hp.2⟩
      map_bracket' := fun p q ↦ (ofSSKECarrierEquiv A₂).injective <| by
        simp only [toFun, ofSSKEObj_bracket,
          LinearEquiv.apply_symm_apply]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (ofSSKECarrierEquiv A (bracket (ofSSKEObj A).grading p.1 q.1)).1 = 0
          rw [ofSSKEObj_bracket, LinearEquiv.apply_symm_apply]
        · change (ofSSKECarrierEquiv A (bracket (ofSSKEObj A).grading p.1 q.1)).2 =
            A.f (ofSSKECarrierEquiv A p.1).1 (ofSSKECarrierEquiv A q.1).1
          rw [ofSSKEObj_bracket, LinearEquiv.apply_symm_apply] }
    { toLinearMap :=
        { toFun := invFun
          map_add' := fun q₁ q₂ ↦ Subtype.ext <| (ofSSKECarrierEquiv A).injective <| by
            simp only [invFun, LinearEquiv.apply_symm_apply, map_add]
            rfl
          map_smul' := fun c q ↦ Subtype.ext <| (ofSSKECarrierEquiv A).injective <| by
            simp only [invFun, LinearEquiv.apply_symm_apply, map_smul, RingHom.id_apply]
            rfl }
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun i q hq ↦ by
        rw [add_zero, mem_subGrading_iff, mem_ofSSKEObj_grading_iff]
        rw [mem_ofSSKEObj_grading_iff] at hq
        simp only [invFun, LinearEquiv.apply_symm_apply]
        exact ⟨hq.1, hq.2⟩
      map_bracket' := fun p q ↦ Subtype.ext <| (ofSSKECarrierEquiv A).injective <| by
        change ofSSKECarrierEquiv A (invFun (bracket (ofSSKEObj A₂).grading p q)).1 =
          ofSSKECarrierEquiv A (bracket (ofSSKEObj A).grading (invFun p).1 (invFun q).1)
        simp only [invFun, ofSSKEObj_bracket, LinearEquiv.apply_symm_apply]
        rfl }
    (fun p ↦ Subtype.ext <| (ofSSKECarrierEquiv A).injective <| by
      change ofSSKECarrierEquiv A (invFun (toFun p)).1 = ofSSKECarrierEquiv A p.1
      simp only [toFun, invFun, LinearEquiv.apply_symm_apply])
    (fun q ↦ (ofSSKECarrierEquiv A₂).injective <| by
      change ofSSKECarrierEquiv A₂ (toFun (invFun q)) = ofSSKECarrierEquiv A₂ q
      simp only [toFun, invFun, LinearEquiv.apply_symm_apply]
      rfl)

/-- The Lie superalgebra `ofSSKEObj A` is the central sum `K₁ ⋄ K₂`. -/
theorem IsDecomposableSSKE.isCentralSum :
    IsCentralSum (ofSSKEObj A).grading h.subalgebraCarrier₁ h.subalgebraCarrier₂ := by
  refine ⟨h.isGradedSubmodule_subalgebraCarrier₁, h.isGradedSubmodule_subalgebraCarrier₂,
    h.bracket_mem_subalgebraCarrier₁, h.bracket_mem_subalgebraCarrier₂, ?_, ?_, ?_⟩
  · refine eq_top_iff.mpr fun p _ ↦ ?_
    have hv : p.1 ∈ h.V₁ ⊔ h.V₂ := by rw [h.isCompl.sup_eq_top]; trivial
    have hw : p.2 ∈ h.W₁ ⊔ h.W₂ := by rw [h.W₁_sup_W₂_eq_top]; trivial
    rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, hveq⟩
    rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, hweq⟩
    have hp : (ofSSKECarrierEquiv A).symm (v₁, w₁) +
        (ofSSKECarrierEquiv A).symm (v₂, w₂) = p :=
      (ofSSKECarrierEquiv A).injective <| by
        rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        exact Prod.ext hveq hweq
    rw [← hp]
    refine Submodule.add_mem_sup ?_ ?_
    · change (ofSSKECarrierEquiv A ((ofSSKECarrierEquiv A).symm (v₁, w₁))).1 ∈ h.V₁ ∧
        (ofSSKECarrierEquiv A ((ofSSKECarrierEquiv A).symm (v₁, w₁))).2 ∈ h.W₁
      rw [(ofSSKECarrierEquiv A).apply_symm_apply]; exact ⟨hv₁, hw₁⟩
    · change (ofSSKECarrierEquiv A ((ofSSKECarrierEquiv A).symm (v₂, w₂))).1 ∈ h.V₂ ∧
        (ofSSKECarrierEquiv A ((ofSSKECarrierEquiv A).symm (v₂, w₂))).2 ∈ h.W₂
      rw [(ofSSKECarrierEquiv A).apply_symm_apply]; exact ⟨hv₂, hw₂⟩
  · intro x hx y hy
    rw [ofSSKEObj_bracket]
    refine (ofSSKECarrierEquiv A).injective <| by
      rw [LinearEquiv.apply_symm_apply, map_zero]
      exact Prod.ext rfl (h.orthogonal x.1 hx.1 y.1 hy.1)
  · intro p hp
    have hv0 : p.1 = 0 :=
      (Submodule.mem_bot F).mp (h.isCompl.inf_eq_bot ▸ (⟨hp.1.1, hp.2.1⟩ : p.1 ∈ h.V₁ ⊓ h.V₂))
    rw [mem_centerSubmodule_iff]
    intro q
    rw [ofSSKEObj_bracket]
    refine (ofSSKECarrierEquiv A).injective <| by
      rw [LinearEquiv.apply_symm_apply, map_zero]
      exact Prod.ext rfl (by change A.f p.1 q.1 = 0; simp [hv0])

/-- The intersection `K₁ ⊓ K₂` equals `[K₁, K₁] ⊓ [K₂, K₂]` mapped into `ofSSKEObj A`. -/
theorem IsDecomposableSSKE.inf_subalgebraCarrier_eq_inf_derivedSubmodule :
    let _ := decompositionSubGrading (ofSSKEObj A).grading h.isGradedSubmodule_subalgebraCarrier₁
    let _ := LieSuperalgebra.subalgebra (ofSSKEObj A).grading
      h.isGradedSubmodule_subalgebraCarrier₁ h.bracket_mem_subalgebraCarrier₁
    let _ := decompositionSubGrading (ofSSKEObj A).grading h.isGradedSubmodule_subalgebraCarrier₂
    let _ := LieSuperalgebra.subalgebra (ofSSKEObj A).grading
      h.isGradedSubmodule_subalgebraCarrier₂ h.bracket_mem_subalgebraCarrier₂
    h.subalgebraCarrier₁ ⊓ h.subalgebraCarrier₂ =
      (derivedSubmodule (subGrading (ofSSKEObj A).grading h.subalgebraCarrier₁)).map
        h.subalgebraCarrier₁.subtype ⊓
      (derivedSubmodule (subGrading (ofSSKEObj A).grading h.subalgebraCarrier₂)).map
        h.subalgebraCarrier₂.subtype := by
  let _ := decompositionSubGrading (ofSSKEObj A).grading h.isGradedSubmodule_subalgebraCarrier₁
  let _ := LieSuperalgebra.subalgebra (ofSSKEObj A).grading
    h.isGradedSubmodule_subalgebraCarrier₁ h.bracket_mem_subalgebraCarrier₁
  let _ := decompositionSubGrading (ofSSKEObj A).grading h.isGradedSubmodule_subalgebraCarrier₂
  let _ := LieSuperalgebra.subalgebra (ofSSKEObj A).grading
    h.isGradedSubmodule_subalgebraCarrier₂ h.bracket_mem_subalgebraCarrier₂
  apply le_antisymm
  · intro p hp
    have hv0 : p.1 = 0 :=
      (Submodule.mem_bot F).mp (h.isCompl.inf_eq_bot ▸ (⟨hp.1.1, hp.2.1⟩ : p.1 ∈ h.V₁ ⊓ h.V₂))
    have hmem₁ : ∀ w ∈ h.W₁, ((ofSSKECarrierEquiv A).symm (0, w)) ∈
        (derivedSubmodule (subGrading (ofSSKEObj A).grading h.subalgebraCarrier₁)).map
          h.subalgebraCarrier₁.subtype := by
      intro w hw
      rw [h.W₁_def] at hw
      refine Submodule.span_induction ?_
        (by
          have h0 : (ofSSKECarrierEquiv A).symm ((0 : A.V), (0 : A.W)) = 0 := map_zero _
          rw [h0]; exact zero_mem _)
        (fun w₁ w₂ _ _ ha hb ↦ by
          have heq : (ofSSKECarrierEquiv A).symm ((0 : A.V), w₁ + w₂) =
              (ofSSKECarrierEquiv A).symm (0, w₁) + (ofSSKECarrierEquiv A).symm (0, w₂) := by
            rw [← map_add]
            exact congrArg (ofSSKECarrierEquiv A).symm (Prod.ext (add_zero 0).symm rfl)
          rw [heq]; exact add_mem ha hb)
        (fun c w₁ _ ha ↦ by
          have heq : (ofSSKECarrierEquiv A).symm ((0 : A.V), c • w₁) =
              c • (ofSSKECarrierEquiv A).symm (0, w₁) := by
            rw [← map_smul]
            exact congrArg (ofSSKECarrierEquiv A).symm (Prod.ext (smul_zero c).symm rfl)
          rw [heq]; exact Submodule.smul_mem _ c ha) hw
      rintro _ ⟨u, hu, v, hv, rfl⟩
      have hu_mem : (ofSSKECarrierEquiv A).symm (u, 0) ∈ h.subalgebraCarrier₁ := by
        change (ofSSKECarrierEquiv A ((ofSSKECarrierEquiv A).symm (u, 0))).1 ∈ h.V₁ ∧
          (ofSSKECarrierEquiv A ((ofSSKECarrierEquiv A).symm (u, 0))).2 ∈ h.W₁
        rw [(ofSSKECarrierEquiv A).apply_symm_apply]; exact ⟨hu, zero_mem _⟩
      have hv_mem : (ofSSKECarrierEquiv A).symm (v, 0) ∈ h.subalgebraCarrier₁ := by
        change (ofSSKECarrierEquiv A ((ofSSKECarrierEquiv A).symm (v, 0))).1 ∈ h.V₁ ∧
          (ofSSKECarrierEquiv A ((ofSSKECarrierEquiv A).symm (v, 0))).2 ∈ h.W₁
        rw [(ofSSKECarrierEquiv A).apply_symm_apply]; exact ⟨hv, zero_mem _⟩
      refine ⟨bracket (subGrading (ofSSKEObj A).grading h.subalgebraCarrier₁)
          ⟨_, hu_mem⟩ ⟨_, hv_mem⟩,
        bracket_mem_derivedSubmodule _ _ _, ?_⟩
      change bracket (ofSSKEObj A).grading
        ((ofSSKECarrierEquiv A).symm (u, 0)) ((ofSSKECarrierEquiv A).symm (v, 0)) =
        (ofSSKECarrierEquiv A).symm (0, A.f u v)
      rw [ofSSKEObj_bracket, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    have hmem₂ : ∀ w ∈ h.W₂, ((ofSSKECarrierEquiv A).symm (0, w)) ∈
        (derivedSubmodule (subGrading (ofSSKEObj A).grading h.subalgebraCarrier₂)).map
          h.subalgebraCarrier₂.subtype := by
      intro w hw
      rw [h.W₂_def] at hw
      refine Submodule.span_induction ?_
        (by
          have h0 : (ofSSKECarrierEquiv A).symm ((0 : A.V), (0 : A.W)) = 0 := map_zero _
          rw [h0]; exact zero_mem _)
        (fun w₁ w₂ _ _ ha hb ↦ by
          have heq : (ofSSKECarrierEquiv A).symm ((0 : A.V), w₁ + w₂) =
              (ofSSKECarrierEquiv A).symm (0, w₁) + (ofSSKECarrierEquiv A).symm (0, w₂) := by
            rw [← map_add]
            exact congrArg (ofSSKECarrierEquiv A).symm (Prod.ext (add_zero 0).symm rfl)
          rw [heq]; exact add_mem ha hb)
        (fun c w₁ _ ha ↦ by
          have heq : (ofSSKECarrierEquiv A).symm ((0 : A.V), c • w₁) =
              c • (ofSSKECarrierEquiv A).symm (0, w₁) := by
            rw [← map_smul]
            exact congrArg (ofSSKECarrierEquiv A).symm (Prod.ext (smul_zero c).symm rfl)
          rw [heq]; exact Submodule.smul_mem _ c ha) hw
      rintro _ ⟨u, hu, v, hv, rfl⟩
      have hu_mem : (ofSSKECarrierEquiv A).symm (u, 0) ∈ h.subalgebraCarrier₂ := by
        change (ofSSKECarrierEquiv A ((ofSSKECarrierEquiv A).symm (u, 0))).1 ∈ h.V₂ ∧
          (ofSSKECarrierEquiv A ((ofSSKECarrierEquiv A).symm (u, 0))).2 ∈ h.W₂
        rw [(ofSSKECarrierEquiv A).apply_symm_apply]; exact ⟨hu, zero_mem _⟩
      have hv_mem : (ofSSKECarrierEquiv A).symm (v, 0) ∈ h.subalgebraCarrier₂ := by
        change (ofSSKECarrierEquiv A ((ofSSKECarrierEquiv A).symm (v, 0))).1 ∈ h.V₂ ∧
          (ofSSKECarrierEquiv A ((ofSSKECarrierEquiv A).symm (v, 0))).2 ∈ h.W₂
        rw [(ofSSKECarrierEquiv A).apply_symm_apply]; exact ⟨hv, zero_mem _⟩
      refine ⟨bracket (subGrading (ofSSKEObj A).grading h.subalgebraCarrier₂)
          ⟨_, hu_mem⟩ ⟨_, hv_mem⟩,
        bracket_mem_derivedSubmodule _ _ _, ?_⟩
      change bracket (ofSSKEObj A).grading
        ((ofSSKECarrierEquiv A).symm (u, 0)) ((ofSSKECarrierEquiv A).symm (v, 0)) =
        (ofSSKECarrierEquiv A).symm (0, A.f u v)
      rw [ofSSKEObj_bracket, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    have hp0 : p = (ofSSKECarrierEquiv A).symm (0, (ofSSKECarrierEquiv A p).2) :=
      (ofSSKECarrierEquiv A).injective <| by
        rw [LinearEquiv.apply_symm_apply]
        exact Prod.ext hv0 rfl
    rw [hp0]
    exact ⟨hmem₁ p.2 hp.1.2, hmem₂ p.2 hp.2.2⟩
  · exact inf_le_inf (Submodule.map_subtype_le _ _) (Submodule.map_subtype_le _ _)

/-- **Lemma `\label{lem3.161}`(1)**: `L_f = L_{f̄₁} ⋄ L_{f̄₂}` with `L_{f̄₁} ≅ K₁`, `L_{f̄₂} ≅ K₂`
generalized Heisenberg, and `K₁ ⊓ K₂ = [K₁, K₁] ⊓ [K₂, K₂] ≤ Z(L_f)`. -/
theorem lem3_161_part1 (hnd : IsNonDegenerateBilinear A.f) :
    let hw₁ := h.nontrivial_W₁_of_nonDegenerate hnd
    let hw₂ := h.nontrivial_W₂_of_nonDegenerate hnd
    let _ := decompositionSubGrading (ofSSKEObj A).grading h.isGradedSubmodule_subalgebraCarrier₁
    let _ := LieSuperalgebra.subalgebra (ofSSKEObj A).grading
      h.isGradedSubmodule_subalgebraCarrier₁ h.bracket_mem_subalgebraCarrier₁
    let _ := decompositionSubGrading (ofSSKEObj A).grading h.isGradedSubmodule_subalgebraCarrier₂
    let _ := LieSuperalgebra.subalgebra (ofSSKEObj A).grading
      h.isGradedSubmodule_subalgebraCarrier₂ h.bracket_mem_subalgebraCarrier₂
    IsCentralSum (ofSSKEObj A).grading h.subalgebraCarrier₁ h.subalgebraCarrier₂ ∧
    Nonempty (LieSuperalgebra.Equiv F (subGrading (ofSSKEObj A).grading h.subalgebraCarrier₁)
      (ofSSKEObj (h.restrictedSSKEObj₁ hw₁)).grading) ∧
    Nonempty (LieSuperalgebra.Equiv F (subGrading (ofSSKEObj A).grading h.subalgebraCarrier₂)
      (ofSSKEObj (h.restrictedSSKEObj₂ hw₂)).grading) ∧
    LieSuperalgebra.IsGeneralizedHeisenberg (ofSSKEObj A).grading ∧
    LieSuperalgebra.IsGeneralizedHeisenberg (ofSSKEObj (h.restrictedSSKEObj₁ hw₁)).grading ∧
    LieSuperalgebra.IsGeneralizedHeisenberg (ofSSKEObj (h.restrictedSSKEObj₂ hw₂)).grading ∧
    h.subalgebraCarrier₁ ⊓ h.subalgebraCarrier₂ =
      (derivedSubmodule (subGrading (ofSSKEObj A).grading h.subalgebraCarrier₁)).map
        h.subalgebraCarrier₁.subtype ⊓
      (derivedSubmodule (subGrading (ofSSKEObj A).grading h.subalgebraCarrier₂)).map
        h.subalgebraCarrier₂.subtype ∧
    h.subalgebraCarrier₁ ⊓ h.subalgebraCarrier₂ ≤ centerSubmodule (ofSSKEObj A).grading :=
  ⟨h.isCentralSum, ⟨h.isoSubalgebra₁ _⟩, ⟨h.isoSubalgebra₂ _⟩,
    isGeneralizedHeisenberg_ofSSKEObj_of_nonDegenerate A hnd,
    h.isGeneralizedHeisenberg_ofSSKEObj₁ hnd _,
    h.isGeneralizedHeisenberg_ofSSKEObj₂ hnd _,
    h.inf_subalgebraCarrier_eq_inf_derivedSubmodule,
    h.isCentralSum.2.2.2.2.2.2⟩

/-- The central sum `K₁ ⋄ K₂` is direct (`K₁ ⊓ K₂ = ⊥`) iff `Disjoint h.W₁ h.W₂`. -/
theorem IsDecomposableSSKE.inf_subalgebraCarrier_eq_bot_iff_disjoint :
    h.subalgebraCarrier₁ ⊓ h.subalgebraCarrier₂ = ⊥ ↔ Disjoint h.W₁ h.W₂ := by
  rw [disjoint_iff]
  refine ⟨fun hbot ↦ eq_bot_iff.mpr fun w hw ↦ ?_, fun hW ↦ eq_bot_iff.mpr fun p hp ↦ ?_⟩
  · have hmem : ((ofSSKECarrierEquiv A).symm (0, w)) ∈
        h.subalgebraCarrier₁ ⊓ h.subalgebraCarrier₂ :=
      ⟨⟨zero_mem _, hw.1⟩, ⟨zero_mem _, hw.2⟩⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact (Submodule.mem_bot F).mpr (congrArg Prod.snd hmem)
  · have hv0 : p.1 = 0 :=
      (Submodule.mem_bot F).mp (h.isCompl.inf_eq_bot ▸ (⟨hp.1.1, hp.2.1⟩ : p.1 ∈ h.V₁ ⊓ h.V₂))
    have hw0 : p.2 = 0 :=
      (Submodule.mem_bot F).mp (hW ▸ (⟨hp.1.2, hp.2.2⟩ : p.2 ∈ h.W₁ ⊓ h.W₂))
    exact (Submodule.mem_bot F).mpr (Prod.ext hv0 hw0)

private lemma map_jacobiatorSubmodule₁_le (hw₁ : Nontrivial h.W₁) :
    (jacobiatorSubmodule (h.restrictedSSKEObj₁ hw₁)).map
      (TensorProduct.map h.V₁.subtype h.W₁.subtype) ≤ jacobiatorSubmodule A := by
  refine Submodule.map_le_iff_le_comap.mpr ((jacobiatorSubmodule_le_iff _).mpr ?_)
  intro i j k a b c ha hb hc
  change TensorProduct.map h.V₁.subtype h.W₁.subtype _ ∈ jacobiatorSubmodule A
  simp only [map_add, Units.smul_def, map_zsmul, TensorProduct.map_tmul, Submodule.coe_subtype,
    LinearMap.mk₂_apply]
  simpa only [Units.smul_def] using
    jacobiatorGen_mem_jacobiatorSubmodule A (a := a.1) (b := b.1) (c := c.1) ha hb hc

private lemma map_jacobiatorSubmodule₂_le (hw₂ : Nontrivial h.W₂) :
    (jacobiatorSubmodule (h.restrictedSSKEObj₂ hw₂)).map
      (TensorProduct.map h.V₂.subtype h.W₂.subtype) ≤ jacobiatorSubmodule A := by
  refine Submodule.map_le_iff_le_comap.mpr ((jacobiatorSubmodule_le_iff _).mpr ?_)
  intro i j k a b c ha hb hc
  change TensorProduct.map h.V₂.subtype h.W₂.subtype _ ∈ jacobiatorSubmodule A
  simp only [map_add, Units.smul_def, map_zsmul, TensorProduct.map_tmul, Submodule.coe_subtype,
    LinearMap.mk₂_apply]
  simpa only [Units.smul_def] using
    jacobiatorGen_mem_jacobiatorSubmodule A (a := a.1) (b := b.1) (c := c.1) ha hb hc

private lemma sskeEpicenter₁_map_le (hw₁ : Nontrivial h.W₁) :
    (sskeEpicenter (h.restrictedSSKEObj₁ hw₁)).map h.W₁.subtype ≤ sskeEpicenter A := by
  rintro _ ⟨w, hw, rfl⟩
  rw [SetLike.mem_coe, mem_sskeEpicenter_iff] at hw
  rw [mem_sskeEpicenter_iff]
  intro k x hx
  have hx_sup : x ∈ h.V₁ ⊔ h.V₂ := by rw [h.isCompl.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hx_sup with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  have hsub21 : submoduleTensor h.V₂ h.W₁ ≤ jacobiatorSubmodule A := by
    rw [decomposable_jacobiatorSubmodule_eq h]; exact le_sup_right
  have h2 : x₂ ⊗ₜ[F] w.1 ∈ jacobiatorSubmodule A :=
    hsub21 (tmul_mem_submoduleTensor hx₂ w.2)
  have h1 : x₁ ⊗ₜ[F] w.1 ∈ jacobiatorSubmodule A := by
    have hproj1 : proj A.𝒱 k x₁ ∈ h.V₁ := h.isGradedV₁ k x₁ hx₁
    have hproj2 : proj A.𝒱 k x₂ ∈ h.V₂ := h.isGradedV₂ k x₂ hx₂
    have hsum_k : proj A.𝒱 k x₁ + proj A.𝒱 k x₂ = x₁ + x₂ := by
      rw [← map_add, proj_of_mem_same A.𝒱 hx]
    have hx₁_k : (⟨proj A.𝒱 k x₁, hproj1⟩ : ↥h.V₁) ∈ (h.restrictedSSKEObj₁ hw₁).𝒱 k :=
      proj_mem A.𝒱 k x₁
    have hmem₁ := map_jacobiatorSubmodule₁_le h hw₁
      ⟨_, hw k ⟨proj A.𝒱 k x₁, hproj1⟩ hx₁_k, rfl⟩
    simp only [TensorProduct.map_tmul, Submodule.coe_subtype] at hmem₁
    have hmem₂ : proj A.𝒱 k x₂ ⊗ₜ[F] w.1 ∈ jacobiatorSubmodule A :=
      hsub21 (tmul_mem_submoduleTensor hproj2 w.2)
    have heq : x₁ ⊗ₜ[F] w.1 + x₂ ⊗ₜ[F] w.1 =
        proj A.𝒱 k x₁ ⊗ₜ[F] w.1 + proj A.𝒱 k x₂ ⊗ₜ[F] w.1 := by
      rw [← TensorProduct.add_tmul, ← TensorProduct.add_tmul, hsum_k]
    have htot := add_mem hmem₁ hmem₂
    rw [← heq] at htot
    exact (Submodule.add_mem_iff_left _ h2).mp htot
  rw [TensorProduct.add_tmul]
  exact add_mem h1 h2

private lemma sskeEpicenter₂_map_le (hw₂ : Nontrivial h.W₂) :
    (sskeEpicenter (h.restrictedSSKEObj₂ hw₂)).map h.W₂.subtype ≤ sskeEpicenter A := by
  rintro _ ⟨w, hw, rfl⟩
  rw [SetLike.mem_coe, mem_sskeEpicenter_iff] at hw
  rw [mem_sskeEpicenter_iff]
  intro k x hx
  have hx_sup : x ∈ h.V₁ ⊔ h.V₂ := by rw [h.isCompl.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hx_sup with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  have hsub12 : submoduleTensor h.V₁ h.W₂ ≤ jacobiatorSubmodule A := by
    rw [decomposable_jacobiatorSubmodule_eq h]
    exact le_sup_of_le_left le_sup_right
  have h1 : x₁ ⊗ₜ[F] w.1 ∈ jacobiatorSubmodule A :=
    hsub12 (tmul_mem_submoduleTensor hx₁ w.2)
  have h2 : x₂ ⊗ₜ[F] w.1 ∈ jacobiatorSubmodule A := by
    have hproj1 : proj A.𝒱 k x₁ ∈ h.V₁ := h.isGradedV₁ k x₁ hx₁
    have hproj2 : proj A.𝒱 k x₂ ∈ h.V₂ := h.isGradedV₂ k x₂ hx₂
    have hsum_k : proj A.𝒱 k x₁ + proj A.𝒱 k x₂ = x₁ + x₂ := by
      rw [← map_add, proj_of_mem_same A.𝒱 hx]
    have hx₂_k : (⟨proj A.𝒱 k x₂, hproj2⟩ : ↥h.V₂) ∈ (h.restrictedSSKEObj₂ hw₂).𝒱 k :=
      proj_mem A.𝒱 k x₂
    have hmem₂ := map_jacobiatorSubmodule₂_le h hw₂
      ⟨_, hw k ⟨proj A.𝒱 k x₂, hproj2⟩ hx₂_k, rfl⟩
    simp only [TensorProduct.map_tmul, Submodule.coe_subtype] at hmem₂
    have hmem₁ : proj A.𝒱 k x₁ ⊗ₜ[F] w.1 ∈ jacobiatorSubmodule A :=
      hsub12 (tmul_mem_submoduleTensor hproj1 w.2)
    have heq : x₁ ⊗ₜ[F] w.1 + x₂ ⊗ₜ[F] w.1 =
        proj A.𝒱 k x₁ ⊗ₜ[F] w.1 + proj A.𝒱 k x₂ ⊗ₜ[F] w.1 := by
      rw [← TensorProduct.add_tmul, ← TensorProduct.add_tmul, hsum_k]
    have htot := add_mem hmem₁ hmem₂
    rw [← heq] at htot
    exact (Submodule.add_mem_iff_right _ h1).mp htot
  rw [TensorProduct.add_tmul]
  exact add_mem h1 h2

/-- Under `Disjoint h.W₁ h.W₂`, the epicenter decomposes as `Z^*(f) = Z^*(f̄₁) ⊕ Z^*(f̄₂)`. -/
theorem IsDecomposableSSKE.sskeEpicenter_eq_sup_of_disjoint
    (hw₁ : Nontrivial h.W₁) (hw₂ : Nontrivial h.W₂) (hW_disj : Disjoint h.W₁ h.W₂) :
    sskeEpicenter A =
      (sskeEpicenter (h.restrictedSSKEObj₁ hw₁)).map h.W₁.subtype ⊔
        (sskeEpicenter (h.restrictedSSKEObj₂ hw₂)).map h.W₂.subtype ∧
    Disjoint ((sskeEpicenter (h.restrictedSSKEObj₁ hw₁)).map h.W₁.subtype)
      ((sskeEpicenter (h.restrictedSSKEObj₂ hw₂)).map h.W₂.subtype) := by
  refine ⟨le_antisymm ?_ (sup_le (sskeEpicenter₁_map_le h hw₁) (sskeEpicenter₂_map_le h hw₂)),
    hW_disj.mono (Submodule.map_subtype_le _ _) (Submodule.map_subtype_le _ _)⟩
  have hW_compl : IsCompl h.W₁ h.W₂ := ⟨hW_disj, codisjoint_iff.mpr h.W₁_sup_W₂_eq_top⟩
  let pV₁ : A.V →ₗ[F] ↥h.V₁ := h.V₁.projectionOnto h.V₂ h.isCompl
  let pV₂ : A.V →ₗ[F] ↥h.V₂ := h.V₂.projectionOnto h.V₁ h.isCompl.symm
  let pW₁ : A.W →ₗ[F] ↥h.W₁ := h.W₁.projectionOnto h.W₂ hW_compl
  let pW₂ : A.W →ₗ[F] ↥h.W₂ := h.W₂.projectionOnto h.W₁ hW_compl.symm
  let π₁ : (A.V ⊗[F] A.W) →ₗ[F] (↥h.V₁ ⊗[F] ↥h.W₁) := TensorProduct.map pV₁ pW₁
  let π₂ : (A.V ⊗[F] A.W) →ₗ[F] (↥h.V₂ ⊗[F] ↥h.W₂) := TensorProduct.map pV₂ pW₂
  have hπ₁_le :
      (jacobiatorSubmodule A).map π₁ ≤ jacobiatorSubmodule (h.restrictedSSKEObj₁ hw₁) := by
    rw [decomposable_jacobiatorSubmodule_eq h]
    refine Submodule.map_le_iff_le_comap.mpr
      (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_)
    · rw [restrictedJacobiatorSubmodule_le_iff]
      intro i j k a b c ha ha₁ hb hb₁ hc hc₁
      change π₁ _ ∈ jacobiatorSubmodule (h.restrictedSSKEObj₁ hw₁)
      have hpW : ∀ {x y : A.V} (hx : x ∈ h.V₁) (hy : y ∈ h.V₁),
          pW₁ (A.f x y) = ⟨A.f x y,
            by rw [h.W₁_def]; exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩⟩ :=
        fun {x y} hx hy ↦ Submodule.projectionOnto_apply_of_mem_left hW_compl
          (by rw [h.W₁_def]; exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩)
      have ha₁' : pV₁ a = ⟨a, ha₁⟩ := Submodule.projectionOnto_apply_of_mem_left h.isCompl ha₁
      have hb₁' : pV₁ b = ⟨b, hb₁⟩ := Submodule.projectionOnto_apply_of_mem_left h.isCompl hb₁
      have hc₁' : pV₁ c = ⟨c, hc₁⟩ := Submodule.projectionOnto_apply_of_mem_left h.isCompl hc₁
      have hgen := jacobiatorGen_mem_jacobiatorSubmodule (h.restrictedSSKEObj₁ hw₁)
        (a := ⟨a, ha₁⟩) (b := ⟨b, hb₁⟩) (c := ⟨c, hc₁⟩) ha hb hc
      rw [map_add, map_add, Units.smul_def, Units.smul_def, Units.smul_def,
        map_zsmul, map_zsmul, map_zsmul]
      dsimp only [π₁]
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        ha₁', hb₁', hc₁', hpW hb₁ hc₁, hpW hc₁ ha₁, hpW ha₁ hb₁]
      simpa only [Units.smul_def, LinearMap.mk₂_apply] using hgen
    · rw [restrictedJacobiatorSubmodule_le_iff]
      intro i j k a b c _ ha₂ _ hb₂ _ hc₂
      change π₁ _ ∈ jacobiatorSubmodule (h.restrictedSSKEObj₁ hw₁)
      have ha₂' : pV₁ a = 0 := Submodule.projectionOnto_apply_of_mem_right h.isCompl ha₂
      have hb₂' : pV₁ b = 0 := Submodule.projectionOnto_apply_of_mem_right h.isCompl hb₂
      have hc₂' : pV₁ c = 0 := Submodule.projectionOnto_apply_of_mem_right h.isCompl hc₂
      rw [map_add, map_add, Units.smul_def, Units.smul_def, Units.smul_def,
        map_zsmul, map_zsmul, map_zsmul]
      dsimp only [π₁]
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        ha₂', hb₂', hc₂']
      simp only [TensorProduct.zero_tmul, smul_zero, add_zero]
      exact zero_mem _
    · rw [submoduleTensor_eq_span, Submodule.span_le]
      rintro _ ⟨v, _, w, hw₂_mem, rfl⟩
      change π₁ (v ⊗ₜ[F] w) ∈ jacobiatorSubmodule (h.restrictedSSKEObj₁ hw₁)
      have hw₂' : pW₁ w = 0 := Submodule.projectionOnto_apply_of_mem_right hW_compl hw₂_mem
      dsimp only [π₁]
      rw [TensorProduct.map_tmul, hw₂', TensorProduct.tmul_zero]
      exact zero_mem _
    · rw [submoduleTensor_eq_span, Submodule.span_le]
      rintro _ ⟨v, hv₂, w, _, rfl⟩
      change π₁ (v ⊗ₜ[F] w) ∈ jacobiatorSubmodule (h.restrictedSSKEObj₁ hw₁)
      have hv₂' : pV₁ v = 0 := Submodule.projectionOnto_apply_of_mem_right h.isCompl hv₂
      dsimp only [π₁]
      rw [TensorProduct.map_tmul, hv₂', TensorProduct.zero_tmul]
      exact zero_mem _
  have hπ₂_le :
      (jacobiatorSubmodule A).map π₂ ≤ jacobiatorSubmodule (h.restrictedSSKEObj₂ hw₂) := by
    rw [decomposable_jacobiatorSubmodule_eq h]
    refine Submodule.map_le_iff_le_comap.mpr
      (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_)
    · rw [restrictedJacobiatorSubmodule_le_iff]
      intro i j k a b c _ ha₁ _ hb₁ _ hc₁
      change π₂ _ ∈ jacobiatorSubmodule (h.restrictedSSKEObj₂ hw₂)
      have ha₁' : pV₂ a = 0 := Submodule.projectionOnto_apply_of_mem_right h.isCompl.symm ha₁
      have hb₁' : pV₂ b = 0 := Submodule.projectionOnto_apply_of_mem_right h.isCompl.symm hb₁
      have hc₁' : pV₂ c = 0 := Submodule.projectionOnto_apply_of_mem_right h.isCompl.symm hc₁
      rw [map_add, map_add, Units.smul_def, Units.smul_def, Units.smul_def,
        map_zsmul, map_zsmul, map_zsmul]
      dsimp only [π₂]
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        ha₁', hb₁', hc₁']
      simp only [TensorProduct.zero_tmul, smul_zero, add_zero]
      exact zero_mem _
    · rw [restrictedJacobiatorSubmodule_le_iff]
      intro i j k a b c ha ha₂ hb hb₂ hc hc₂
      change π₂ _ ∈ jacobiatorSubmodule (h.restrictedSSKEObj₂ hw₂)
      have hpW : ∀ {x y : A.V} (hx : x ∈ h.V₂) (hy : y ∈ h.V₂),
          pW₂ (A.f x y) = ⟨A.f x y,
            by rw [h.W₂_def]; exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩⟩ :=
        fun {x y} hx hy ↦ Submodule.projectionOnto_apply_of_mem_left hW_compl.symm
          (by rw [h.W₂_def]; exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩)
      have ha₂' : pV₂ a = ⟨a, ha₂⟩ := Submodule.projectionOnto_apply_of_mem_left h.isCompl.symm ha₂
      have hb₂' : pV₂ b = ⟨b, hb₂⟩ := Submodule.projectionOnto_apply_of_mem_left h.isCompl.symm hb₂
      have hc₂' : pV₂ c = ⟨c, hc₂⟩ := Submodule.projectionOnto_apply_of_mem_left h.isCompl.symm hc₂
      have hgen := jacobiatorGen_mem_jacobiatorSubmodule (h.restrictedSSKEObj₂ hw₂)
        (a := ⟨a, ha₂⟩) (b := ⟨b, hb₂⟩) (c := ⟨c, hc₂⟩) ha hb hc
      rw [map_add, map_add, Units.smul_def, Units.smul_def, Units.smul_def,
        map_zsmul, map_zsmul, map_zsmul]
      dsimp only [π₂]
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        ha₂', hb₂', hc₂', hpW hb₂ hc₂, hpW hc₂ ha₂, hpW ha₂ hb₂]
      simpa only [Units.smul_def, LinearMap.mk₂_apply] using hgen
    · rw [submoduleTensor_eq_span, Submodule.span_le]
      rintro _ ⟨v, hv₁, w, _, rfl⟩
      change π₂ (v ⊗ₜ[F] w) ∈ jacobiatorSubmodule (h.restrictedSSKEObj₂ hw₂)
      have hv₁' : pV₂ v = 0 := Submodule.projectionOnto_apply_of_mem_right h.isCompl.symm hv₁
      dsimp only [π₂]
      rw [TensorProduct.map_tmul, hv₁', TensorProduct.zero_tmul]
      exact zero_mem _
    · rw [submoduleTensor_eq_span, Submodule.span_le]
      rintro _ ⟨v, _, w, hw₁_mem, rfl⟩
      change π₂ (v ⊗ₜ[F] w) ∈ jacobiatorSubmodule (h.restrictedSSKEObj₂ hw₂)
      have hw₁' : pW₂ w = 0 := Submodule.projectionOnto_apply_of_mem_right hW_compl.symm hw₁_mem
      dsimp only [π₂]
      rw [TensorProduct.map_tmul, hw₁', TensorProduct.tmul_zero]
      exact zero_mem _
  intro w hw
  rw [mem_sskeEpicenter_iff] at hw
  have hw_split : w = (pW₁ w : A.W) + (pW₂ w : A.W) :=
    (Submodule.projection_add_projection_eq_self hW_compl w).symm
  have hepi₁ : pW₁ w ∈ sskeEpicenter (h.restrictedSSKEObj₁ hw₁) := by
    rw [mem_sskeEpicenter_iff]
    intro k x₁ hx₁
    have hmem := hπ₁_le ⟨x₁.1 ⊗ₜ[F] w, hw k x₁.1 hx₁, rfl⟩
    have hx₁' : pV₁ x₁.1 = x₁ := Submodule.projectionOnto_apply_of_mem_left h.isCompl x₁.2
    simp only [π₁, TensorProduct.map_tmul, hx₁'] at hmem
    exact hmem
  have hepi₂ : pW₂ w ∈ sskeEpicenter (h.restrictedSSKEObj₂ hw₂) := by
    rw [mem_sskeEpicenter_iff]
    intro k x₂ hx₂
    have hmem := hπ₂_le ⟨x₂.1 ⊗ₜ[F] w, hw k x₂.1 hx₂, rfl⟩
    have hx₂' : pV₂ x₂.1 = x₂ := Submodule.projectionOnto_apply_of_mem_left h.isCompl.symm x₂.2
    simp only [π₂, TensorProduct.map_tmul, hx₂'] at hmem
    exact hmem
  rw [hw_split]
  exact Submodule.add_mem_sup ⟨pW₁ w, hepi₁, rfl⟩ ⟨pW₂ w, hepi₂, rfl⟩

/-- Under `Disjoint h.W₁ h.W₂`, `(ofSSKEObj A).grading` is isomorphic to the direct product of
`(ofSSKEObj (h.restrictedSSKEObj₁ hw₁)).grading` and
`(ofSSKEObj (h.restrictedSSKEObj₂ hw₂)).grading`. -/
noncomputable def IsDecomposableSSKE.isoDirectProd_of_disjoint
    (hw₁ : Nontrivial h.W₁) (hw₂ : Nontrivial h.W₂) (hW_disj : Disjoint h.W₁ h.W₂) :
    let _ := LieSuperalgebra.decompositionDirectProdGrading
      (ofSSKEObj (h.restrictedSSKEObj₁ hw₁)).grading
      (ofSSKEObj (h.restrictedSSKEObj₂ hw₂)).grading
    let _ := LieSuperalgebra.prod
      (ofSSKEObj (h.restrictedSSKEObj₁ hw₁)).grading
      (ofSSKEObj (h.restrictedSSKEObj₂ hw₂)).grading
    LieSuperalgebra.Equiv F (ofSSKEObj A).grading
      (LieSuperalgebra.directProdGrading
        (ofSSKEObj (h.restrictedSSKEObj₁ hw₁)).grading
        (ofSSKEObj (h.restrictedSSKEObj₂ hw₂)).grading) :=
  let A₁ := h.restrictedSSKEObj₁ hw₁
  let A₂ := h.restrictedSSKEObj₂ hw₂
  let _ := LieSuperalgebra.decompositionDirectProdGrading
    (ofSSKEObj A₁).grading (ofSSKEObj A₂).grading
  let _ := LieSuperalgebra.prod (ofSSKEObj A₁).grading (ofSSKEObj A₂).grading
  have hW_compl : IsCompl h.W₁ h.W₂ := ⟨hW_disj, codisjoint_iff.mpr h.W₁_sup_W₂_eq_top⟩
  let pV₁ := h.V₁.projectionOnto h.V₂ h.isCompl
  let pV₂ := h.V₂.projectionOnto h.V₁ h.isCompl.symm
  let pW₁ := h.W₁.projectionOnto h.W₂ hW_compl
  let pW₂ := h.W₂.projectionOnto h.W₁ hW_compl.symm
  let fwdLin : (ofSSKEObj A).carrier →ₗ[F]
      ((ofSSKEObj A₁).carrier × (ofSSKEObj A₂).carrier) :=
    { toFun := fun p ↦
        ((ofSSKECarrierEquiv A₁).symm (pV₁ (ofSSKECarrierEquiv A p).1,
            pW₁ (ofSSKECarrierEquiv A p).2),
         (ofSSKECarrierEquiv A₂).symm (pV₂ (ofSSKECarrierEquiv A p).1,
            pW₂ (ofSSKECarrierEquiv A p).2))
      map_add' := fun a b ↦ Prod.ext
        ((ofSSKECarrierEquiv A₁).injective <| by
          simp only [map_add, LinearEquiv.apply_symm_apply, Prod.fst_add, Prod.snd_add]; rfl)
        ((ofSSKECarrierEquiv A₂).injective <| by
          simp only [map_add, LinearEquiv.apply_symm_apply, Prod.fst_add, Prod.snd_add]; rfl)
      map_smul' := fun c a ↦ Prod.ext
        ((ofSSKECarrierEquiv A₁).injective <| by
          simp only [map_smul, LinearEquiv.apply_symm_apply, Prod.smul_fst, Prod.smul_snd,
            RingHom.id_apply]; rfl)
        ((ofSSKECarrierEquiv A₂).injective <| by
          simp only [map_smul, LinearEquiv.apply_symm_apply, Prod.smul_fst, Prod.smul_snd,
            RingHom.id_apply]; rfl) }
  let invLin :
      ((ofSSKEObj A₁).carrier × (ofSSKEObj A₂).carrier) →ₗ[F] (ofSSKEObj A).carrier :=
    { toFun := fun q ↦
        (ofSSKECarrierEquiv A).symm
          ((ofSSKECarrierEquiv A₁ q.1).1.1 + (ofSSKECarrierEquiv A₂ q.2).1.1,
           (ofSSKECarrierEquiv A₁ q.1).2.1 + (ofSSKECarrierEquiv A₂ q.2).2.1)
      map_add' := fun a b ↦ (ofSSKECarrierEquiv A).injective <| by
        rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply]
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.snd_add, map_add]
          exact add_add_add_comm _ _ _ _
        · simp only [Prod.fst_add, Prod.snd_add, map_add]
          exact add_add_add_comm _ _ _ _
      map_smul' := fun c a ↦ (ofSSKECarrierEquiv A).injective <| by
        simp only [map_smul, LinearEquiv.apply_symm_apply, Prod.smul_fst, Prod.smul_snd,
          RingHom.id_apply]
        exact Prod.ext (smul_add c _ _).symm (smul_add c _ _).symm }
  have hinv_br : ∀ a b,
      invLin (bracket (LieSuperalgebra.directProdGrading
        (ofSSKEObj A₁).grading (ofSSKEObj A₂).grading) a b) =
      bracket (ofSSKEObj A).grading (invLin a) (invLin b) := by
    intro a b
    apply (ofSSKECarrierEquiv A).injective
    rw [prod_bracket_apply, ofSSKEObj_bracket]
    simp only [invLin, LinearEquiv.apply_symm_apply,
      ofSSKEObj_bracket]
    refine Prod.ext (add_zero 0) ?_
    change A.f (ofSSKECarrierEquiv A₁ a.1).1.1 (ofSSKECarrierEquiv A₁ b.1).1.1 +
        A.f (ofSSKECarrierEquiv A₂ a.2).1.1 (ofSSKECarrierEquiv A₂ b.2).1.1 =
      A.f ((ofSSKECarrierEquiv A₁ a.1).1.1 + (ofSSKECarrierEquiv A₂ a.2).1.1)
        ((ofSSKECarrierEquiv A₁ b.1).1.1 + (ofSSKECarrierEquiv A₂ b.2).1.1)
    simp only [map_add, LinearMap.add_apply,
      h.orthogonal _ (ofSSKECarrierEquiv A₁ a.1).1.2 _ (ofSSKECarrierEquiv A₂ b.2).1.2,
      h.orthogonal_symm (ofSSKECarrierEquiv A₁ b.1).1.2 (ofSSKECarrierEquiv A₂ a.2).1.2,
      add_zero, zero_add]
  have hleft : ∀ p : (ofSSKEObj A).carrier, invLin (fwdLin p) = p := fun p ↦
    (ofSSKECarrierEquiv A).injective <| by
      simp only [invLin, fwdLin, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
      exact Prod.ext (Submodule.projection_add_projection_eq_self h.isCompl _)
        (Submodule.projection_add_projection_eq_self hW_compl _)
  have hright : ∀ q, fwdLin (invLin q) = q := fun q ↦ by
    refine Prod.ext ((ofSSKECarrierEquiv A₁).injective ?_) ((ofSSKECarrierEquiv A₂).injective ?_)
    · simp only [fwdLin, invLin, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [map_add,
          Submodule.projectionOnto_apply_of_mem_left h.isCompl (ofSSKECarrierEquiv A₁ q.1).1.2,
          Submodule.projectionOnto_apply_of_mem_right h.isCompl (ofSSKECarrierEquiv A₂ q.2).1.2,
          add_zero]
      · dsimp only
        rw [map_add,
          Submodule.projectionOnto_apply_of_mem_left hW_compl (ofSSKECarrierEquiv A₁ q.1).2.2,
          Submodule.projectionOnto_apply_of_mem_right hW_compl (ofSSKECarrierEquiv A₂ q.2).2.2,
          add_zero]
    · simp only [fwdLin, invLin, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [map_add,
          Submodule.projectionOnto_apply_of_mem_right h.isCompl.symm
            (ofSSKECarrierEquiv A₁ q.1).1.2,
          Submodule.projectionOnto_apply_of_mem_left h.isCompl.symm
            (ofSSKECarrierEquiv A₂ q.2).1.2,
          zero_add]
      · dsimp only
        rw [map_add,
          Submodule.projectionOnto_apply_of_mem_right hW_compl.symm
            (ofSSKECarrierEquiv A₁ q.1).2.2,
          Submodule.projectionOnto_apply_of_mem_left hW_compl.symm
            (ofSSKECarrierEquiv A₂ q.2).2.2,
          zero_add]
  LieSuperalgebra.Equiv.ofHom
    { toLinearMap := fwdLin
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun i p hp ↦ by
        rw [add_zero, mem_directProdGrading_iff]
        rw [mem_ofSSKEObj_grading_iff] at hp
        constructor
        · rw [mem_ofSSKEObj_grading_iff]
          simp only [fwdLin]
          exact ⟨projectionOnto_mem_grading h.isGradedV₁ h.isGradedV₂ h.isCompl hp.1,
            projectionOnto_mem_grading h.isGradedW₁ h.isGradedW₂ hW_compl hp.2⟩
        · rw [mem_ofSSKEObj_grading_iff]
          simp only [fwdLin]
          exact ⟨projectionOnto_mem_grading h.isGradedV₂ h.isGradedV₁ h.isCompl.symm hp.1,
            projectionOnto_mem_grading h.isGradedW₂ h.isGradedW₁ hW_compl.symm hp.2⟩
      map_bracket' := fun x y ↦ by
        change fwdLin (bracket (ofSSKEObj A).grading x y) =
          bracket (LieSuperalgebra.directProdGrading
            (ofSSKEObj A₁).grading (ofSSKEObj A₂).grading) (fwdLin x) (fwdLin y)
        conv_lhs => rw [← hleft x, ← hleft y, ← hinv_br]
        exact hright _ }
    { toLinearMap := invLin
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun i q hq ↦ by
        rw [add_zero, mem_ofSSKEObj_grading_iff]
        rw [mem_directProdGrading_iff] at hq
        have hq1 := (mem_ofSSKEObj_grading_iff A₁ i q.1).mp hq.1
        have hq2 := (mem_ofSSKEObj_grading_iff A₂ i q.2).mp hq.2
        simp only [invLin, LinearEquiv.apply_symm_apply]
        exact ⟨add_mem hq1.1 hq2.1, add_mem hq1.2 hq2.2⟩
      map_bracket' := hinv_br }
    hleft
    hright

/-- **Lemma `\label{lem3.161}`(2)**: the central sum is direct iff `Disjoint h.W₁ h.W₂`, in which
case `Z^*(f) = Z^*(f̄₁) ⊕ Z^*(f̄₂)` and `L_f ≅ L_{f̄₁} × L_{f̄₂}`. -/
theorem lem3_161_part2 (hnd : IsNonDegenerateBilinear A.f) :
    let hw₁ := h.nontrivial_W₁_of_nonDegenerate hnd
    let hw₂ := h.nontrivial_W₂_of_nonDegenerate hnd
    let _ := LieSuperalgebra.decompositionDirectProdGrading
      (ofSSKEObj (h.restrictedSSKEObj₁ hw₁)).grading
      (ofSSKEObj (h.restrictedSSKEObj₂ hw₂)).grading
    let _ := LieSuperalgebra.prod
      (ofSSKEObj (h.restrictedSSKEObj₁ hw₁)).grading
      (ofSSKEObj (h.restrictedSSKEObj₂ hw₂)).grading
    (h.subalgebraCarrier₁ ⊓ h.subalgebraCarrier₂ = ⊥ ↔ Disjoint h.W₁ h.W₂) ∧
    (Disjoint h.W₁ h.W₂ →
      sskeEpicenter A =
        (sskeEpicenter (h.restrictedSSKEObj₁ hw₁)).map h.W₁.subtype ⊔
          (sskeEpicenter (h.restrictedSSKEObj₂ hw₂)).map h.W₂.subtype ∧
      Disjoint ((sskeEpicenter (h.restrictedSSKEObj₁ hw₁)).map h.W₁.subtype)
        ((sskeEpicenter (h.restrictedSSKEObj₂ hw₂)).map h.W₂.subtype) ∧
      Nonempty (LieSuperalgebra.Equiv F (ofSSKEObj A).grading
        (LieSuperalgebra.directProdGrading
          (ofSSKEObj (h.restrictedSSKEObj₁ hw₁)).grading
          (ofSSKEObj (h.restrictedSSKEObj₂ hw₂)).grading))) :=
  ⟨h.inf_subalgebraCarrier_eq_bot_iff_disjoint, fun hW_disj ↦
    ⟨(h.sskeEpicenter_eq_sup_of_disjoint _ _ hW_disj).1,
      (h.sskeEpicenter_eq_sup_of_disjoint _ _ hW_disj).2,
      ⟨h.isoDirectProd_of_disjoint _ _ hW_disj⟩⟩⟩

end Lemma3_161

/-! ### Rank-two epicenter lemmas (`lem3.16` and `lem3.17`) -/

section RankTwoEpicenter

private lemma sskeEpicenter_eq_top_of_jacobiatorSubmodule_eq_top {F : Type u} [Field F]
    (A : SSKEObj F) (hjac : jacobiatorSubmodule A = ⊤) : sskeEpicenter A = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← A.span_range, Submodule.span_le]
  rintro _ ⟨u, v, rfl⟩
  have hhom : ∀ (i j : ZMod 2), A.f (proj A.𝒱 i u) (proj A.𝒱 j v) ∈ sskeEpicenter A :=
    fun _ j ↦ f_mem_sskeEpicenter A j fun _ _ _ ↦ by
      rw [hjac]; trivial
  have hsplit : A.f u v =
      A.f (proj A.𝒱 0 u) (proj A.𝒱 0 v) + A.f (proj A.𝒱 0 u) (proj A.𝒱 1 v) +
      (A.f (proj A.𝒱 1 u) (proj A.𝒱 0 v) + A.f (proj A.𝒱 1 u) (proj A.𝒱 1 v)) := by
    conv_lhs => rw [← proj_zero_add_proj_one A.𝒱 u, ← proj_zero_add_proj_one A.𝒱 v]
    simp only [map_add, LinearMap.add_apply]; ac_rfl
  rw [hsplit]
  exact add_mem (add_mem (hhom 0 0) (hhom 0 1)) (add_mem (hhom 1 0) (hhom 1 1))

/-- **Lemma `\label{lem3.16}`**: for a decomposable `SSKEObj`, if `h.W₁ = ⊤` and `h.W₂ = ⊤`,
then `sskeEpicenter A = ⊤`. -/
theorem lem3_16 {F : Type u} [Field F] {A : SSKEObj F}
    (h : IsDecomposableSSKE A) (hW₁ : h.W₁ = ⊤) (hW₂ : h.W₂ = ⊤) :
    sskeEpicenter A = ⊤ := by
  have hjac : jacobiatorSubmodule A = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [decomposable_jacobiatorSubmodule_eq h, hW₁, hW₂]
    have h1 : submoduleTensor h.V₁ (⊤ : Submodule F A.W) ≤
        restrictedJacobiatorSubmodule A h.V₁ ⊔ restrictedJacobiatorSubmodule A h.V₂ ⊔
          submoduleTensor h.V₁ ⊤ ⊔ submoduleTensor h.V₂ ⊤ :=
      le_sup_of_le_left le_sup_right
    have h2 : submoduleTensor h.V₂ (⊤ : Submodule F A.W) ≤
        restrictedJacobiatorSubmodule A h.V₁ ⊔ restrictedJacobiatorSubmodule A h.V₂ ⊔
          submoduleTensor h.V₁ ⊤ ⊔ submoduleTensor h.V₂ ⊤ :=
      le_sup_right
    intro z _
    refine TensorProduct.inductionOn z (fun v w ↦ ?_) (fun x y hx hy ↦ add_mem hx hy)
    have hv : v ∈ h.V₁ ⊔ h.V₂ := by rw [h.isCompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rw [TensorProduct.add_tmul]
    exact add_mem
      (h1 (tmul_mem_submoduleTensor hv₁ (trivial : w ∈ ⊤)))
      (h2 (tmul_mem_submoduleTensor hv₂ (trivial : w ∈ ⊤)))
  exact sskeEpicenter_eq_top_of_jacobiatorSubmodule_eq_top A hjac

/-- **Lemma `\label{lem3.17}`**: for a decomposable `SSKEObj` of rank `2`, if `h.W₁ = ⊤` and
`Module.finrank F h.W₂ = 1`, then `sskeEpicenter A = ⊤ ∨ sskeEpicenter A = h.W₂`. -/
theorem lem3_17 {F : Type u} [Field F] {A : SSKEObj F}
    (h : IsDecomposableSSKE A)
    (hW : Module.finrank F A.W = 2) (hW₁ : h.W₁ = ⊤) (hW₂_dim : Module.finrank F h.W₂ = 1) :
    sskeEpicenter A = ⊤ ∨ sskeEpicenter A = h.W₂ := by
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl h.W₂
  have hsub_jac : submoduleTensor (⊤ : Submodule F A.V) h.W₂ ≤ jacobiatorSubmodule A := by
    rw [decomposable_jacobiatorSubmodule_eq_of_W₁_eq_top h hW₁ hU]
    exact le_sup_of_le_left le_sup_right
  have hW₂_le : h.W₂ ≤ sskeEpicenter A := by
    rw [h.W₂_def, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    have hhom : ∀ (i j : ZMod 2), A.f (proj A.𝒱 i u) (proj A.𝒱 j v) ∈ sskeEpicenter A :=
      fun i j ↦ f_mem_sskeEpicenter A j fun _ _ _ ↦ by
        have hw_mem : A.f (proj A.𝒱 i u) (proj A.𝒱 j v) ∈ h.W₂ := by
          rw [h.W₂_def]
          exact Submodule.subset_span
            ⟨proj A.𝒱 i u, h.isGradedV₂ i u hu, proj A.𝒱 j v, h.isGradedV₂ j v hv, rfl⟩
        exact hsub_jac (tmul_mem_submoduleTensor trivial hw_mem)
    have hsplit : A.f u v =
        A.f (proj A.𝒱 0 u) (proj A.𝒱 0 v) + A.f (proj A.𝒱 0 u) (proj A.𝒱 1 v) +
        (A.f (proj A.𝒱 1 u) (proj A.𝒱 0 v) + A.f (proj A.𝒱 1 u) (proj A.𝒱 1 v)) := by
      conv_lhs => rw [← proj_zero_add_proj_one A.𝒱 u, ← proj_zero_add_proj_one A.𝒱 v]
      simp only [map_add, LinearMap.add_apply]; ac_rfl
    rw [hsplit]
    exact add_mem (add_mem (hhom 0 0) (hhom 0 1)) (add_mem (hhom 1 0) (hhom 1 1))
  have hfin_ge : 1 ≤ Module.finrank F (sskeEpicenter A) := by
    rw [← hW₂_dim]; exact Submodule.finrank_mono hW₂_le
  have hfin_le : Module.finrank F (sskeEpicenter A) ≤ 2 := by
    rw [← hW]; exact Submodule.finrank_le (sskeEpicenter A)
  have hcases :
      Module.finrank F (sskeEpicenter A) = 1 ∨ Module.finrank F (sskeEpicenter A) = 2 := by
    omega
  rcases hcases with h1 | h2
  · exact Or.inr (Submodule.eq_of_le_of_finrank_eq hW₂_le (hW₂_dim.trans h1.symm)).symm
  · exact Or.inl (Submodule.eq_top_of_finrank_eq (h2.trans hW.symm))

end RankTwoEpicenter

end Papers.arxiv_2303_15088
