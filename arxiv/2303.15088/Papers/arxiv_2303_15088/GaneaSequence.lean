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

public import PaperLib.Algebra.LieSuperalgebra.FreePresentation
public import PaperLib.Algebra.LieSuperalgebra.HomQuotient
public import PaperLib.Algebra.LieSuperalgebra.SchurMultiplier
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2303_15088.GaneaTensorExtension

import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Logic.Small.Basic

/-!
# Central-Ideal and Ganea Exact Sequences for Lie Superalgebras

Formalization of the central-ideal 5-term exact sequence (`\label{lemm2.77}`, lines 244–250) and
the Ganea sequence with Jacobi relator kernel characterization (`\label{theo28}`, lines 282–287)
in Section 1 of Ibrahem Yakzan Hasan and Rudra Narayan Padhan, "Finite-dimensional nilpotent Lie
superalgebras of class two and skew-supersymmetric bilinear maps" (`arXiv:2303.15088`):

1. **Central-ideal 5-term exact sequence and epicenter criterion (`\label{lemm2.77}`)**:
   - `centralIdeal_transgressionMap_surjective`
   - `centralIdeal_range_quotientMultiplierMap_eq_ker_transgressionMap`
   - `centralIdeal_range_centralExtensionMap_eq_ker_quotientMultiplierMap`
   - `centralIdeal_le_epicenter_iff_range_centralExtensionMap_eq_bot`
   - `centralIdeal_exact_seq_and_epicenter` (noting the preprint typo $H \subseteq Z^*(H)$ for
     $H \subseteq Z^*(L)$ in Lemma `\label{lemm2.77}`(2))
2. **Ganea sequence for class-two nilpotent Lie superalgebras (`\label{theo28}`)**:
   - `ganea_transgressionMap_surjective`
   - `ganea_range_quotientMultiplierMap_eq_ker_transgressionMap`
   - `ganea_range_ganeaMap_eq_ker_quotientMultiplierMap`
   - `ker_ganeaMap_eq_ganeaJacobiSubmodule` and `ganea_exact_sequence`

## Main declarations

- `Papers.«arxiv-2303.15088».centralIdeal_exact_seq_and_epicenter`
- `Papers.«arxiv-2303.15088».ker_ganeaMap_eq_ganeaJacobiSubmodule`
- `Papers.«arxiv-2303.15088».ganea_exact_sequence`
-/

public section

namespace Papers.arxiv_2303_15088

open Superalgebra
open LieSuperalgebra hiding Module Subalgebra Equiv
open scoped TensorProduct

universe u

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma bracket_eq_zero_of_mem_center_left {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {x : L} (hx : x ∈ centerSubmodule ℒ) (y : L) : bracket ℒ x y = 0 :=
  (mem_centerSubmodule_iff ℒ).mp hx y

private lemma bracket_eq_zero_of_mem_center_right {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (x : L) {y : L} (hy : y ∈ centerSubmodule ℒ) : bracket ℒ x y = 0 := by
  have hhom : ∀ {i j : ZMod 2} {a b : L},
      a ∈ ℒ i → b ∈ ℒ j → b ∈ centerSubmodule ℒ → bracket ℒ a b = 0 :=
    fun {i j a b} ha hb hbZ ↦ by
      rw [bracket_skew ha hb, (mem_centerSubmodule_iff ℒ).mp hbZ a, smul_zero, neg_zero]
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem ℒ 0 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hy),
      hhom (proj_mem ℒ 0 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hy),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hy),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hy)]
  simp

/-! ### Central-Ideal 5-Term Exact Sequence and Epicenter Criterion -/

section CentralIdealExactSequence

variable {F : Type*} {L : Type u} {F' : Type*} [Field F] [AddCommGroup L] [Module F L]
  [AddCommGroup F'] [Module F F']
  {ℒ : ZMod 2 → Submodule F L} {ℱ : ZMod 2 → Submodule F F'}
  [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
  [DirectSum.Decomposition ℱ] [LieSuperalgebra F ℱ]

/-- Surjectivity of `M(L ⧸ H) →ₗ[F] H ⊓ [L, L]` in the central-ideal exact sequence
(Lemma `\label{lemm2.77}`(1)). -/
theorem centralIdeal_transgressionMap_surjective
    (P : FreePresentation.{_, u, _, u} ℒ ℱ)
    {H : Submodule F L} (hH : IsGradedIdeal ℒ H) (hHZ : H ≤ centerSubmodule ℒ) :
    let _ := decompositionQuotientGrading ℒ hH.isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ hH
    Function.Surjective (transgressionMap P hH hHZ) :=
  transgressionMap_surjective P hH hHZ

/-- Exactness at `M(L ⧸ H)` in the central-ideal exact sequence (Lemma `\label{lemm2.77}`(1)). -/
theorem centralIdeal_range_quotientMultiplierMap_eq_ker_transgressionMap
    (P : FreePresentation.{_, u, _, u} ℒ ℱ)
    {H : Submodule F L} (hH : IsGradedIdeal ℒ H) (hHZ : H ≤ centerSubmodule ℒ) :
    let _ := decompositionQuotientGrading ℒ hH.isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ hH
    LinearMap.range (quotientMultiplierMap P hH) = LinearMap.ker (transgressionMap P hH hHZ) :=
  range_quotientMultiplierMap_eq_ker_transgressionMap P hH hHZ

/-- Exactness at `M(L)` in the central-ideal exact sequence (Lemma `\label{lemm2.77}`(1)). -/
theorem centralIdeal_range_centralExtensionMap_eq_ker_quotientMultiplierMap
    (P : FreePresentation.{_, u, _, u} ℒ ℱ)
    {H : Submodule F L} (hH : IsGradedIdeal ℒ H) (hHZ : H ≤ centerSubmodule ℒ) :
    let _ := decompositionQuotientGrading ℒ hH.isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ hH
    LinearMap.range (centralExtensionMap P hH hHZ) =
      LinearMap.ker (quotientMultiplierMap P hH) :=
  range_centralExtensionMap_eq_ker_quotientMultiplierMap P hH hHZ

/-- Epicenter criterion for a graded central ideal `H ≤ Z(L)`: `H ≤ Z^*(L)` iff
`centralExtensionMap P hH hHZ` has trivial image (Lemma `\label{lemm2.77}`(2); note the source
typo $H \subseteq Z^*(H)$ for $H \subseteq Z^*(L)$). -/
theorem centralIdeal_le_epicenter_iff_range_centralExtensionMap_eq_bot
    (P : FreePresentation.{_, u, _, u} ℒ ℱ)
    {H : Submodule F L} (hH : IsGradedIdeal ℒ H) (hHZ : H ≤ centerSubmodule ℒ) :
    H ≤ epicenter.{u} ℒ ↔ LinearMap.range (centralExtensionMap P hH hHZ) = ⊥ :=
  le_epicenter_iff_range_centralExtensionMap_eq_bot P hH hHZ

/-- **Lemma 1.6 (`\label{lemm2.77}`)**: For a graded central ideal `H ≤ Z(L)` of a Lie
superalgebra `(L, ℒ)` over `F` (generalizing the finite-dimensionality assumption in
`main.tex:245`):
1. `(L ⧸ [L, L]) ⊗[F] H → M(L) → M(L ⧸ H) → H ⊓ [L, L] → 0` is exact.
2. `H ≤ epicenter.{u} ℒ` (`H ⊆ Z^*(L)`) iff `LinearMap.range (centralExtensionMap P hH hHZ) = ⊥`
   (the preprint has a typographical slip $H \subseteq Z^*(H)$ for $H \subseteq Z^*(L)$). -/
theorem centralIdeal_exact_seq_and_epicenter
    (P : FreePresentation.{_, u, _, u} ℒ ℱ)
    {H : Submodule F L} (hH : IsGradedIdeal ℒ H) (hHZ : H ≤ centerSubmodule ℒ) :
    let _ := decompositionQuotientGrading ℒ hH.isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ hH
    Function.Surjective (transgressionMap P hH hHZ) ∧
    LinearMap.range (quotientMultiplierMap P hH) = LinearMap.ker (transgressionMap P hH hHZ) ∧
    LinearMap.range (centralExtensionMap P hH hHZ) =
      LinearMap.ker (quotientMultiplierMap P hH) ∧
    (H ≤ epicenter.{u} ℒ ↔ LinearMap.range (centralExtensionMap P hH hHZ) = ⊥) :=
  ⟨transgressionMap_surjective P hH hHZ,
   range_quotientMultiplierMap_eq_ker_transgressionMap P hH hHZ,
   range_centralExtensionMap_eq_ker_quotientMultiplierMap P hH hHZ,
   le_epicenter_iff_range_centralExtensionMap_eq_bot P hH hHZ⟩

end CentralIdealExactSequence

/-! ### Ganea Sequence for Class-Two Nilpotent Lie Superalgebras -/

section GaneaSequence

private lemma ganeaJacobiSubmodule_le_ker_ganeaMap
    {F L F' : Type*} [Field F] [AddCommGroup L] [Module F L]
    [AddCommGroup F'] [Module F F']
    {ℒ : ZMod 2 → Submodule F L} {ℱ : ZMod 2 → Submodule F F'}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    [DirectSum.Decomposition ℱ] [LieSuperalgebra F ℱ]
    (P : FreePresentation ℒ ℱ) (hcl2 : IsNilpotentOfClassTwo ℒ) :
    ganeaJacobiSubmodule ℒ ≤ LinearMap.ker (ganeaMap P hcl2) := by
  rw [ganeaJacobiSubmodule_def, Submodule.span_le]
  rintro _ ⟨i, j, k, x, y, z, hx, hy, hz, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  have hlift : ∀ {d : ZMod 2} {u : L}, u ∈ ℒ d → ∃ a ∈ ℱ d, P.π a = u := by
    intro d u hu; rcases P.surjective u with ⟨a₀, ha₀⟩
    exact ⟨proj ℱ d a₀, proj_mem ℱ d a₀, by rw [← P.π.proj_map d a₀, ha₀, proj_of_mem_same ℒ hu]⟩
  rcases hlift hx with ⟨a, ha, rfl⟩
  rcases hlift hy with ⟨b, hb, rfl⟩
  rcases hlift hz with ⟨c, hc, rfl⟩
  have hmk : ∀ (u v : F'),
      (⟨bracket ℒ (P.π u) (P.π v), bracket_mem_derivedSubmodule ℒ _ _⟩ :
        ↥(derivedSubmodule ℒ)) =
      ⟨P.π (bracket ℱ u v),
        P.π.map_bracket u v ▸ bracket_mem_derivedSubmodule ℒ _ _⟩ :=
    fun u v ↦ Subtype.ext (P.π.map_bracket u v).symm
  rw [map_add, map_add, map_units_smul, map_units_smul, map_units_smul,
    Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
    hmk a b, hmk b c, hmk c a, ganeaMap_tmul, ganeaMap_tmul, ganeaMap_tmul]
  have hmem : ∀ (u v w : F'),
      bracket ℱ u (bracket ℱ v w) ∈ derivedSubmodule ℱ ⊓ P.π.kerSubmodule := fun u v w ↦
    ⟨bracket_mem_derivedSubmodule ℱ _ _, P.π.mem_kerSubmodule_iff.mpr (by
      rw [P.π.map_bracket, P.π.map_bracket]
      exact bracket_eq_zero_of_mem_center_right ℒ _
        (derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo hcl2
          (bracket_mem_derivedSubmodule ℒ _ _)))⟩
  have hsmul_mk : ∀ (u : ℤˣ) (t : ↥(derivedSubmodule ℱ ⊓ P.π.kerSubmodule)),
      u • schurMultiplier.mk P t = schurMultiplier.mk P (u • t) := fun u t ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · rw [Units.neg_smul, one_smul, Units.neg_smul, one_smul,
        ← neg_one_smul F t, ← neg_one_smul F (schurMultiplier.mk P t)]
      exact (schurMultiplier.mk_smul P (-1 : F) t).symm
  rw [hsmul_mk, hsmul_mk, hsmul_mk, ← schurMultiplier.mk_add, ← schurMultiplier.mk_add]
  have hsub0 : koszulSign k j •
      (⟨bracket ℱ c (bracket ℱ a b), hmem c a b⟩ : ↥(derivedSubmodule ℱ ⊓ P.π.kerSubmodule)) +
      koszulSign i k • ⟨bracket ℱ a (bracket ℱ b c), hmem a b c⟩ +
      koszulSign j i • ⟨bracket ℱ b (bracket ℱ c a), hmem b c a⟩ = 0 := Subtype.ext <| by
    simpa only [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_zero,
      add_comm, add_left_comm, add_assoc] using bracket_jacobi_cyclic ℱ ha hb hc
  rw [hsub0, schurMultiplier.mk_zero]

private lemma ker_ganeaMap_eq_of_presentations
    {F : Type*} {L : Type u} {F₁ F₂ : Type u} [Field F] [AddCommGroup L] [Module F L]
    [AddCommGroup F₁] [Module F F₁] [AddCommGroup F₂] [Module F F₂]
    {ℒ : ZMod 2 → Submodule F L} {ℱ₁ : ZMod 2 → Submodule F F₁} {ℱ₂ : ZMod 2 → Submodule F F₂}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    [DirectSum.Decomposition ℱ₁] [LieSuperalgebra F ℱ₁]
    [DirectSum.Decomposition ℱ₂] [LieSuperalgebra F ℱ₂]
    (P₁ : FreePresentation.{_, u, _, u} ℒ ℱ₁) (P₂ : FreePresentation.{_, u, _, u} ℒ ℱ₂)
    (hcl2 : IsNilpotentOfClassTwo ℒ) :
    LinearMap.ker (ganeaMap P₁ hcl2) = LinearMap.ker (ganeaMap P₂ hcl2) := by
  have hcomp : (schurMultiplierIso P₁ P₂).toLinearMap.comp (ganeaMap P₁ hcl2) =
      ganeaMap P₂ hcl2 := by
    apply TensorProduct.ext'
    intro q z
    rcases Submodule.Quotient.mk_surjective _ q with ⟨l, rfl⟩
    rcases P₁.surjective l with ⟨x, rfl⟩
    rcases P₁.surjective z.1 with ⟨s, hs⟩
    let φ := Classical.choose (P₁.lifting ℱ₂ P₂.π P₂.surjective)
    have hφ : P₂.π.comp φ = P₁.π :=
      Classical.choose_spec (P₁.lifting ℱ₂ P₂.π P₂.surjective)
    have hφx : P₂.π (φ x) = P₁.π x :=
      (Hom.comp_apply P₂.π φ x).symm.trans (congrArg (fun g : Hom _ ℱ₁ ℒ ↦ g x) hφ)
    have hφs : P₂.π (φ s) = P₁.π s :=
      (Hom.comp_apply P₂.π φ s).symm.trans (congrArg (fun g : Hom _ ℱ₁ ℒ ↦ g s) hφ)
    rw [show z = ⟨P₁.π s, hs ▸ z.2⟩ from Subtype.ext hs.symm, LinearMap.comp_apply,
      LinearEquiv.coe_coe, ganeaMap_tmul, schurMultiplierIso_mk, ← hφx,
      show (⟨P₁.π s, hs ▸ z.2⟩ : ↥(derivedSubmodule ℒ)) = ⟨P₂.π (φ s), hφs ▸ hs ▸ z.2⟩ from
        Subtype.ext hφs.symm, ganeaMap_tmul]
    exact congrArg (schurMultiplier.mk P₂) (Subtype.ext (φ.map_bracket x s))
  ext t
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← hcomp, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]

private def equivRestrictGrading {R S M : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module S M] (e : R ≃+* S) (ℳ : ZMod 2 → Submodule S M) (i : ZMod 2) :
    let _ := Module.compHom M e.toRingHom
    Submodule R M :=
  let _ := Module.compHom M e.toRingHom
  { carrier := ℳ i
    zero_mem' := (ℳ i).zero_mem
    add_mem' := (ℳ i).add_mem
    smul_mem' := fun r {_} hx ↦ (ℳ i).smul_mem (e r) hx }

@[instance_reducible] private def equivRestrictDecomp {R S M : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module S M] (e : R ≃+* S) (ℳ : ZMod 2 → Submodule S M)
    [DirectSum.Decomposition ℳ] :
    let _ := Module.compHom M e.toRingHom
    DirectSum.Decomposition (equivRestrictGrading e ℳ) :=
  let _ := Module.compHom M e.toRingHom
  let p (i : ZMod 2) : M →ₗ[R] ↥(equivRestrictGrading e ℳ i) :=
    { toFun := fun m ↦ ⟨proj ℳ i m, proj_mem ℳ i m⟩
      map_add' := fun a b ↦ Subtype.ext (map_add _ a b)
      map_smul' := fun r m ↦ Subtype.ext (map_smul _ (e r) m) }
  DirectSum.Decomposition.ofLinearMap (equivRestrictGrading e ℳ)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(equivRestrictGrading e ℳ i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(equivRestrictGrading e ℳ i)) 1).comp (p 1))
    (LinearMap.ext fun m ↦ by
      rw [LinearMap.comp_apply, LinearMap.add_apply, map_add, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.id_apply, DirectSum.coeLinearMap_lof,
        DirectSum.coeLinearMap_lof]
      exact proj_zero_add_proj_one ℳ m)
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
        DirectSum.coeLinearMap_lof]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have h0 : p 0 y.1 = y := Subtype.ext (proj_of_mem_same ℳ y.2)
        have h1 : p 1 y.1 = 0 :=
          Subtype.ext (proj_of_mem_ne ℳ y.2 (by decide : (0 : ZMod 2) ≠ 1))
        rw [h0, h1, map_zero, add_zero]
      · have h0 : p 0 y.1 = 0 :=
          Subtype.ext (proj_of_mem_ne ℳ y.2 (by decide : (1 : ZMod 2) ≠ 0))
        have h1 : p 1 y.1 = y := Subtype.ext (proj_of_mem_same ℳ y.2)
        rw [h0, h1, map_zero, zero_add])

@[instance_reducible] private def equivRestrictLieSuper {R S M : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module S M] (e : R ≃+* S) (ℳ : ZMod 2 → Submodule S M)
    [DirectSum.Decomposition ℳ] [LieSuperalgebra S ℳ] :
    let _ := Module.compHom M e.toRingHom
    let _ := equivRestrictDecomp e ℳ
    LieSuperalgebra R (equivRestrictGrading e ℳ) :=
  let _ := Module.compHom M e.toRingHom
  let _ := equivRestrictDecomp e ℳ
  { bracket := LinearMap.mk₂ R (fun x y ↦ bracket ℳ x y)
      (fun x₁ x₂ y ↦ by rw [map_add, LinearMap.add_apply])
      (fun r x y ↦ by
        change bracket ℳ (e r • x) y = e r • bracket ℳ x y
        rw [map_smul, LinearMap.smul_apply])
      (fun x y₁ y₂ ↦ map_add (bracket ℳ x) y₁ y₂)
      (fun r x y ↦ map_smul (bracket ℳ x) (e r) y)
    bracket_mem_grading := fun {_ _ _ _} hx hy ↦ (bracket_mem_grading (ℒ := ℳ) hx hy : _ ∈ ℳ _)
    bracket_skew := fun {_ _ _ _} hx hy ↦ bracket_skew (ℒ := ℳ) hx hy
    bracket_jacobi := fun {_ _ _ _} z hx hy ↦ bracket_jacobi (ℒ := ℳ) z hx hy }

private noncomputable def liftFromEquiv {R S X₀ X₁ E : Type*} [CommRing R] [CommRing S]
    [AddCommGroup E] [Module R E] (e : R ≃+* S)
    {ℰ : ZMod 2 → Submodule R E} [DirectSum.Decomposition ℰ] [LieSuperalgebra R ℰ]
    (g₀ : X₀ → ↥(ℰ 0)) (g₁ : X₁ → ↥(ℰ 1)) :
    let _ := Module.compHom (FreeLieSuperalgebra S X₀ X₁) e.toRingHom
    let _ := equivRestrictDecomp e (freeLieSuperGrading S X₀ X₁)
    let _ := equivRestrictLieSuper e (freeLieSuperGrading S X₀ X₁)
    Hom _ (equivRestrictGrading e (freeLieSuperGrading S X₀ X₁)) ℰ :=
  let _ := Module.compHom E e.symm.toRingHom
  let _ := equivRestrictDecomp e.symm ℰ
  let _ := equivRestrictLieSuper e.symm ℰ
  let φS := FreeLieSuperalgebra.lift
    (fun i : X₀ ↦ (⟨(g₀ i : E), (g₀ i).2⟩ : ↥(equivRestrictGrading e.symm ℰ 0)))
    (fun j : X₁ ↦ (⟨(g₁ j : E), (g₁ j).2⟩ : ↥(equivRestrictGrading e.symm ℰ 1)))
  let _ := Module.compHom (FreeLieSuperalgebra S X₀ X₁) e.toRingHom
  let _ := equivRestrictDecomp e (freeLieSuperGrading S X₀ X₁)
  let _ := equivRestrictLieSuper e (freeLieSuperGrading S X₀ X₁)
  { toLinearMap :=
      { toFun := φS
        map_add' := fun a b ↦ φS.map_add a b
        map_smul' := fun r a ↦ by
          change φS (e r • a) = r • φS a
          rw [map_smul φS]
          change e.symm (e r) • φS a = r • φS a
          rw [e.symm_apply_apply] }
    map_mem' := LieSuperalgebra.map_mem_of_add_zero fun _ _ hx ↦ by
      rw [add_zero]
      exact φS.map_mem_grading hx
    map_bracket' := fun a b ↦ φS.map_bracket a b }

private lemma liftFromEquiv_ofEven {R S X₀ X₁ E : Type*} [CommRing R] [CommRing S]
    [AddCommGroup E] [Module R E] (e : R ≃+* S)
    {ℰ : ZMod 2 → Submodule R E} [DirectSum.Decomposition ℰ] [LieSuperalgebra R ℰ]
    (g₀ : X₀ → ↥(ℰ 0)) (g₁ : X₁ → ↥(ℰ 1)) (i : X₀) :
    liftFromEquiv e g₀ g₁ (FreeLieSuperalgebra.ofEven S i) = (g₀ i : E) := by
  let _ := Module.compHom E e.symm.toRingHom
  let _ := equivRestrictDecomp e.symm ℰ
  let _ := equivRestrictLieSuper e.symm ℰ
  exact FreeLieSuperalgebra.lift_ofEven_apply
    (fun k : X₀ ↦ (⟨(g₀ k : E), (g₀ k).2⟩ : ↥(equivRestrictGrading e.symm ℰ 0)))
    (fun l : X₁ ↦ (⟨(g₁ l : E), (g₁ l).2⟩ : ↥(equivRestrictGrading e.symm ℰ 1))) i

private lemma liftFromEquiv_ofOdd {R S X₀ X₁ E : Type*} [CommRing R] [CommRing S]
    [AddCommGroup E] [Module R E] (e : R ≃+* S)
    {ℰ : ZMod 2 → Submodule R E} [DirectSum.Decomposition ℰ] [LieSuperalgebra R ℰ]
    (g₀ : X₀ → ↥(ℰ 0)) (g₁ : X₁ → ↥(ℰ 1)) (j : X₁) :
    liftFromEquiv e g₀ g₁ (FreeLieSuperalgebra.ofOdd S j) = (g₁ j : E) := by
  let _ := Module.compHom E e.symm.toRingHom
  let _ := equivRestrictDecomp e.symm ℰ
  let _ := equivRestrictLieSuper e.symm ℰ
  exact FreeLieSuperalgebra.lift_ofOdd_apply
    (fun k : X₀ ↦ (⟨(g₀ k : E), (g₀ k).2⟩ : ↥(equivRestrictGrading e.symm ℰ 0)))
    (fun l : X₁ ↦ (⟨(g₁ l : E), (g₁ l).2⟩ : ↥(equivRestrictGrading e.symm ℰ 1))) j

private lemma hom_ext_equiv {R S X₀ X₁ E : Type*} [CommRing R] [CommRing S]
    [AddCommGroup E] [Module R E] (e : R ≃+* S)
    {ℰ : ZMod 2 → Submodule R E} [DirectSum.Decomposition ℰ] [LieSuperalgebra R ℰ]
    {f g :
      let _ := Module.compHom (FreeLieSuperalgebra S X₀ X₁) e.toRingHom
      let _ := equivRestrictDecomp e (freeLieSuperGrading S X₀ X₁)
      let _ := equivRestrictLieSuper e (freeLieSuperGrading S X₀ X₁)
      Hom _ (equivRestrictGrading e (freeLieSuperGrading S X₀ X₁)) ℰ}
    (h₀ : ∀ i : X₀, f (FreeLieSuperalgebra.ofEven S i) = g (FreeLieSuperalgebra.ofEven S i))
    (h₁ : ∀ j : X₁, f (FreeLieSuperalgebra.ofOdd S j) = g (FreeLieSuperalgebra.ofOdd S j)) :
    f = g := by
  let _ := Module.compHom (FreeLieSuperalgebra S X₀ X₁) e.toRingHom
  let _ := equivRestrictDecomp e (freeLieSuperGrading S X₀ X₁)
  let _ := equivRestrictLieSuper e (freeLieSuperGrading S X₀ X₁)
  let _ := Module.compHom E e.symm.toRingHom
  let _ := equivRestrictDecomp e.symm ℰ
  let _ := equivRestrictLieSuper e.symm ℰ
  let fS : Hom _ (freeLieSuperGrading S X₀ X₁) (equivRestrictGrading e.symm ℰ) :=
    { toLinearMap :=
        { toFun := f
          map_add' := f.map_add
          map_smul' := fun s u ↦ by
            change f (s • u) = e.symm s • f u
            conv_lhs => rw [← e.apply_symm_apply s]
            exact map_smul f (e.symm s) u }
      map_mem' := fun _ _ hx ↦ f.map_mem_grading hx
      map_bracket' := f.map_bracket }
  let gS : Hom _ (freeLieSuperGrading S X₀ X₁) (equivRestrictGrading e.symm ℰ) :=
    { toLinearMap :=
        { toFun := g
          map_add' := g.map_add
          map_smul' := fun s u ↦ by
            change g (s • u) = e.symm s • g u
            conv_lhs => rw [← e.apply_symm_apply s]
            exact map_smul g (e.symm s) u }
      map_mem' := fun _ _ hx ↦ g.map_mem_grading hx
      map_bracket' := g.map_bracket }
  have hS : fS = gS := FreeLieSuperalgebra.hom_ext h₀ h₁
  exact Hom.ext fun u ↦
    congrArg (fun φ : Hom _ (freeLieSuperGrading S X₀ X₁) (equivRestrictGrading e.symm ℰ) ↦ φ u) hS

private lemma ker_ganeaMap_le_ganeaJacobiSubmodule_of_finBasis
    {F : Type*} {L : Type u} [Field F] [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hcl2 : IsNilpotentOfClassTwo ℒ) :
    ∃ (F₀ : Type u) (_ : AddCommGroup F₀) (_ : Module F F₀)
      (ℱ₀ : ZMod 2 → Submodule F F₀) (_ : DirectSum.Decomposition ℱ₀)
      (_ : LieSuperalgebra F ℱ₀) (P₀ : FreePresentation.{_, u, _, u} ℒ ℱ₀),
      LinearMap.ker (ganeaMap P₀ hcl2) ≤ ganeaJacobiSubmodule ℒ := by
  classical
  have hsmall : Small.{u} F := by
    have hnot : ¬ IsAbelian ℒ := (isNilpotentOfClassTwo_def ℒ ▸ hcl2).1
    rw [isAbelian_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨x₀, y₀, hxy₀⟩
    exact small_of_injective (f := fun r : F ↦ r • bracket ℒ x₀ y₀) fun r₁ r₂ h ↦ by
      dsimp only at h
      have hs : (r₁ - r₂) • bracket ℒ x₀ y₀ = 0 := by rw [sub_smul, h, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right hxy₀)
  let _ : Small.{u} F := hsmall
  let K : Type u := Shrink.{u} F
  let _ : CommRing K := (equivShrink F).symm.commRing
  let toK : F ≃+* K := (equivShrink F).symm.ringEquiv.symm
  let D := derivedSubmodule ℒ
  have hDZ : D ≤ centerSubmodule ℒ :=
    derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo hcl2
  let D₀ : Submodule F ↥(ℒ 0) := D.comap (ℒ 0).subtype
  let D₁ : Submodule F ↥(ℒ 1) := D.comap (ℒ 1).subtype
  obtain ⟨V₀, hV₀⟩ := Submodule.exists_isCompl D₀
  obtain ⟨V₁, hV₁⟩ := Submodule.exists_isCompl D₁
  let d₀ := Module.finrank F ↥V₀
  let d₁ := Module.finrank F ↥V₁
  let b₀ : Module.Basis (Fin d₀) F ↥V₀ := Module.finBasis F ↥V₀
  let b₁ : Module.Basis (Fin d₁) F ↥V₁ := Module.finBasis F ↥V₁
  let X₀ := ULift.{u} (Fin d₀)
  let X₁ := ULift.{u} (Fin d₁)
  let f₀ : X₀ → ↥(ℒ 0) := fun i ↦ (b₀ i.down).1
  let f₁ : X₁ → ↥(ℒ 1) := fun j ↦ (b₁ j.down).1
  let F₀ : Type u := FreeLieSuperalgebra K X₀ X₁
  let _ : Module F F₀ := Module.compHom F₀ toK.toRingHom
  let ℱ₀ : ZMod 2 → Submodule F F₀ := equivRestrictGrading toK (freeLieSuperGrading K X₀ X₁)
  let _ : DirectSum.Decomposition ℱ₀ := equivRestrictDecomp toK (freeLieSuperGrading K X₀ X₁)
  let _ : LieSuperalgebra F ℱ₀ := equivRestrictLieSuper toK (freeLieSuperGrading K X₀ X₁)
  let π₀ : Hom _ ℱ₀ ℒ := liftFromEquiv toK f₀ f₁
  let eV₀ := (Submodule.prodEquivOfIsCompl D₀ V₀ hV₀).symm
  let eV₁ := (Submodule.prodEquivOfIsCompl D₁ V₁ hV₁).symm
  let πV₀ : ↥(ℒ 0) →ₗ[F] ↥V₀ := (LinearMap.snd F ↥D₀ ↥V₀).comp eV₀.toLinearMap
  let πV₁ : ↥(ℒ 1) →ₗ[F] ↥V₁ := (LinearMap.snd F ↥D₁ ↥V₁).comp eV₁.toLinearMap
  let toV : L →ₗ[F] L :=
    (ℒ 0).subtype.comp (V₀.subtype.comp (πV₀.comp ((proj ℒ 0).codRestrict _ (proj_mem ℒ 0)))) +
    (ℒ 1).subtype.comp (V₁.subtype.comp (πV₁.comp ((proj ℒ 1).codRestrict _ (proj_mem ℒ 1))))
  have htoV_diff : ∀ l : L, l - toV l ∈ D := fun l ↦ by
    have h0 : proj ℒ 0 l - ((πV₀ ⟨proj ℒ 0 l, proj_mem ℒ 0 l⟩ : ↥V₀) : L) ∈ D := by
      let p := eV₀ ⟨proj ℒ 0 l, proj_mem ℒ 0 l⟩
      have hp : p.1.1 + p.2.1 = ⟨proj ℒ 0 l, proj_mem ℒ 0 l⟩ :=
        (Submodule.prodEquivOfIsCompl D₀ V₀ hV₀).apply_symm_apply _
      have heq : (p.1.1 : L) = proj ℒ 0 l - (p.2.1 : L) :=
        eq_sub_of_add_eq (congrArg Subtype.val hp)
      change proj ℒ 0 l - (p.2.1 : L) ∈ D
      rw [← heq]; exact p.1.2
    have h1 : proj ℒ 1 l - ((πV₁ ⟨proj ℒ 1 l, proj_mem ℒ 1 l⟩ : ↥V₁) : L) ∈ D := by
      let p := eV₁ ⟨proj ℒ 1 l, proj_mem ℒ 1 l⟩
      have hp : p.1.1 + p.2.1 = ⟨proj ℒ 1 l, proj_mem ℒ 1 l⟩ :=
        (Submodule.prodEquivOfIsCompl D₁ V₁ hV₁).apply_symm_apply _
      have heq : (p.1.1 : L) = proj ℒ 1 l - (p.2.1 : L) :=
        eq_sub_of_add_eq (congrArg Subtype.val hp)
      change proj ℒ 1 l - (p.2.1 : L) ∈ D
      rw [← heq]; exact p.1.2
    have htoV_eq : toV l = ((πV₀ ⟨proj ℒ 0 l, proj_mem ℒ 0 l⟩ : ↥V₀) : L) +
        ((πV₁ ⟨proj ℒ 1 l, proj_mem ℒ 1 l⟩ : ↥V₁) : L) := rfl
    have hsum : l - toV l =
        (proj ℒ 0 l - ((πV₀ ⟨proj ℒ 0 l, proj_mem ℒ 0 l⟩ : ↥V₀) : L)) +
        (proj ℒ 1 l - ((πV₁ ⟨proj ℒ 1 l, proj_mem ℒ 1 l⟩ : ↥V₁) : L)) := by
      conv_lhs => lhs; rw [← proj_zero_add_proj_one ℒ l]
      rw [htoV_eq]
      abel
    rw [hsum]; exact D.add_mem h0 h1
  have htoV_mem_D : D ≤ LinearMap.ker toV := fun x hx ↦ by
    rw [LinearMap.mem_ker]
    have hx0 : (⟨proj ℒ 0 x, proj_mem ℒ 0 x⟩ : ↥(ℒ 0)) ∈ D₀ :=
      isGradedSubmodule_derivedSubmodule ℒ 0 x hx
    have hx1 : (⟨proj ℒ 1 x, proj_mem ℒ 1 x⟩ : ↥(ℒ 1)) ∈ D₁ :=
      isGradedSubmodule_derivedSubmodule ℒ 1 x hx
    have hp0 : eV₀ ⟨proj ℒ 0 x, proj_mem ℒ 0 x⟩ = (⟨⟨proj ℒ 0 x, proj_mem ℒ 0 x⟩, hx0⟩, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left D₀ V₀ hV₀ ⟨⟨proj ℒ 0 x, proj_mem ℒ 0 x⟩, hx0⟩
    have hp1 : eV₁ ⟨proj ℒ 1 x, proj_mem ℒ 1 x⟩ = (⟨⟨proj ℒ 1 x, proj_mem ℒ 1 x⟩, hx1⟩, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left D₁ V₁ hV₁ ⟨⟨proj ℒ 1 x, proj_mem ℒ 1 x⟩, hx1⟩
    change ((((πV₀ ⟨proj ℒ 0 x, proj_mem ℒ 0 x⟩ : ↥V₀) : ↥(ℒ 0)) : L) +
      (((πV₁ ⟨proj ℒ 1 x, proj_mem ℒ 1 x⟩ : ↥V₁) : ↥(ℒ 1)) : L)) = 0
    have hπ0 : πV₀ ⟨proj ℒ 0 x, proj_mem ℒ 0 x⟩ = 0 := by simp [πV₀, hp0]
    have hπ1 : πV₁ ⟨proj ℒ 1 x, proj_mem ℒ 1 x⟩ = 0 := by simp [πV₁, hp1]
    rw [hπ0, hπ1, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero,
      ZeroMemClass.coe_zero, add_zero]
  let liftV : (L ⧸ D) →ₗ[F] L := D.liftQ toV htoV_mem_D
  have hmkQ_liftV : ∀ q : L ⧸ D, D.mkQ (liftV q) = q := fun q ↦ by
    rcases Submodule.Quotient.mk_surjective D q with ⟨l, rfl⟩
    change D.mkQ (toV l) = D.mkQ l
    rw [eq_comm, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact htoV_diff l
  have htoV_f₀ : ∀ i : X₀, toV (f₀ i : L) = (f₀ i : L) := fun i ↦ by
    have hp0 : eV₀ (f₀ i) = (0, b₀ i.down) :=
      Submodule.prodEquivOfIsCompl_symm_apply_right D₀ V₀ hV₀ (b₀ i.down)
    have h0 : (⟨proj ℒ 0 (f₀ i : L), proj_mem ℒ 0 _⟩ : ↥(ℒ 0)) = f₀ i :=
      Subtype.ext (proj_of_mem_same ℒ (f₀ i).2)
    have h1 : (⟨proj ℒ 1 (f₀ i : L), proj_mem ℒ 1 _⟩ : ↥(ℒ 1)) = 0 :=
      Subtype.ext (proj_of_mem_ne ℒ (f₀ i).2 (by decide))
    change ((((πV₀ ⟨proj ℒ 0 _, _⟩ : ↥V₀) : ↥(ℒ 0)) : L) +
      (((πV₁ ⟨proj ℒ 1 _, _⟩ : ↥V₁) : ↥(ℒ 1)) : L)) = (f₀ i : L)
    rw [h0, h1, map_zero, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, add_zero]
    have hπ0 : πV₀ (f₀ i) = b₀ i.down := by simp [πV₀, hp0]
    rw [hπ0]
  have htoV_f₁ : ∀ j : X₁, toV (f₁ j : L) = (f₁ j : L) := fun j ↦ by
    have hp1 : eV₁ (f₁ j) = (0, b₁ j.down) :=
      Submodule.prodEquivOfIsCompl_symm_apply_right D₁ V₁ hV₁ (b₁ j.down)
    have h0 : (⟨proj ℒ 0 (f₁ j : L), proj_mem ℒ 0 _⟩ : ↥(ℒ 0)) = 0 :=
      Subtype.ext (proj_of_mem_ne ℒ (f₁ j).2 (by decide))
    have h1 : (⟨proj ℒ 1 (f₁ j : L), proj_mem ℒ 1 _⟩ : ↥(ℒ 1)) = f₁ j :=
      Subtype.ext (proj_of_mem_same ℒ (f₁ j).2)
    change ((((πV₀ ⟨proj ℒ 0 _, _⟩ : ↥V₀) : ↥(ℒ 0)) : L) +
      (((πV₁ ⟨proj ℒ 1 _, _⟩ : ↥V₁) : ↥(ℒ 1)) : L)) = (f₁ j : L)
    rw [h0, h1, map_zero, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, zero_add]
    have hπ1 : πV₁ (f₁ j) = b₁ j.down := by simp [πV₁, hp1]
    rw [hπ1]
  have hliftV_mem : ∀ {i : ZMod 2} {q : L ⧸ D},
      q ∈ quotientGrading ℒ D i → liftV q ∈ ℒ i := by
    intro i q hq
    rcases (mem_quotientGrading_iff).mp hq with ⟨l, hl, rfl⟩
    change toV l ∈ ℒ i
    rcases eq_zero_or_eq_one i with rfl | rfl
    · have h1 : (⟨proj ℒ 1 l, proj_mem ℒ 1 l⟩ : ↥(ℒ 1)) = 0 :=
        Subtype.ext (proj_of_mem_ne ℒ hl (by decide))
      change ((((πV₀ ⟨proj ℒ 0 l, _⟩ : ↥V₀) : ↥(ℒ 0)) : L) +
        (((πV₁ ⟨proj ℒ 1 l, _⟩ : ↥V₁) : ↥(ℒ 1)) : L)) ∈ ℒ 0
      rw [h1, map_zero, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, add_zero]
      exact (πV₀ ⟨proj ℒ 0 l, _⟩).1.2
    · have h0 : (⟨proj ℒ 0 l, proj_mem ℒ 0 l⟩ : ↥(ℒ 0)) = 0 :=
        Subtype.ext (proj_of_mem_ne ℒ hl (by decide))
      change ((((πV₀ ⟨proj ℒ 0 l, _⟩ : ↥V₀) : ↥(ℒ 0)) : L) +
        (((πV₁ ⟨proj ℒ 1 l, _⟩ : ↥V₁) : ↥(ℒ 1)) : L)) ∈ ℒ 1
      rw [h0, map_zero, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, zero_add]
      exact (πV₁ ⟨proj ℒ 1 l, _⟩).1.2
  have hliftV_pre : ∀ l : L, ∃ a : F₀, π₀ a = toV l := by
    intro l
    let a : F₀ :=
      (∑ i : Fin d₀, (b₀.repr (πV₀ ⟨proj ℒ 0 l, proj_mem ℒ 0 l⟩) i) •
        FreeLieSuperalgebra.ofEven K (ULift.up i)) +
      (∑ j : Fin d₁, (b₁.repr (πV₁ ⟨proj ℒ 1 l, proj_mem ℒ 1 l⟩) j) •
        FreeLieSuperalgebra.ofOdd K (ULift.up j))
    refine ⟨a, ?_⟩
    have hle : ∀ i : Fin d₀, π₀ (FreeLieSuperalgebra.ofEven K (ULift.up i)) =
        (f₀ (ULift.up i) : L) := fun i ↦ liftFromEquiv_ofEven toK f₀ f₁ (ULift.up i)
    have hlo : ∀ j : Fin d₁, π₀ (FreeLieSuperalgebra.ofOdd K (ULift.up j)) =
        (f₁ (ULift.up j) : L) := fun j ↦ liftFromEquiv_ofOdd toK f₀ f₁ (ULift.up j)
    dsimp only [a]
    rw [map_add, map_sum, map_sum]
    simp_rw [map_smul, hle, hlo]
    have h0 := congrArg (fun z : ↥V₀ ↦ ((z : ↥(ℒ 0)) : L))
      (b₀.sum_repr (πV₀ ⟨proj ℒ 0 l, proj_mem ℒ 0 l⟩))
    have h1 := congrArg (fun z : ↥V₁ ↦ ((z : ↥(ℒ 1)) : L))
      (b₁.sum_repr (πV₁ ⟨proj ℒ 1 l, proj_mem ℒ 1 l⟩))
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h0 h1
    change (∑ i : Fin d₀, (b₀.repr (πV₀ ⟨proj ℒ 0 l, proj_mem ℒ 0 l⟩)) i •
        ((b₀ i : ↥(ℒ 0)) : L)) +
      (∑ j : Fin d₁, (b₁.repr (πV₁ ⟨proj ℒ 1 l, proj_mem ℒ 1 l⟩)) j •
        ((b₁ j : ↥(ℒ 1)) : L)) = toV l
    rw [h0, h1]
    rfl
  have hD_le_range : D ≤ π₀.rangeSubmodule := by
    rw [derivedSubmodule_le_iff]
    intro x y
    obtain ⟨ax, hax⟩ := hliftV_pre x
    obtain ⟨ay, hay⟩ := hliftV_pre y
    have hdxZ : x - toV x ∈ centerSubmodule ℒ := hDZ (htoV_diff x)
    have hdyZ : y - toV y ∈ centerSubmodule ℒ := hDZ (htoV_diff y)
    refine (Hom.mem_rangeSubmodule_iff π₀).mpr ⟨bracket ℱ₀ ax ay, ?_⟩
    rw [π₀.map_bracket, hax, hay,
      show toV x = x - (x - toV x) by abel, show toV y = y - (y - toV y) by abel,
      map_sub (bracket ℒ) x (x - toV x), LinearMap.sub_apply,
      bracket_eq_zero_of_mem_center_left ℒ hdxZ, sub_zero,
      map_sub, bracket_eq_zero_of_mem_center_right ℒ x hdyZ, sub_zero]
  have hπ₀_surj : Function.Surjective π₀ := by
    intro l; obtain ⟨a, ha⟩ := hliftV_pre l
    obtain ⟨ad, had⟩ := (Hom.mem_rangeSubmodule_iff π₀).mp (hD_le_range (htoV_diff l))
    exact ⟨a + ad, by rw [map_add, ha, had, add_sub_cancel]⟩
  let P₀ : FreePresentation.{_, u, _, u} ℒ ℱ₀ :=
    { π := π₀
      surjective := hπ₀_surj
      lifting := fun {E} _ _ ℰ _ _ p hp ↦ by
        choose u₀ hu₀ using fun i : X₀ ↦ hp (f₀ i : L)
        choose u₁ hu₁ using fun j : X₁ ↦ hp (f₁ j : L)
        refine ⟨liftFromEquiv toK
          (fun i ↦ ⟨proj ℰ 0 (u₀ i), proj_mem ℰ 0 (u₀ i)⟩)
          (fun j ↦ ⟨proj ℰ 1 (u₁ j), proj_mem ℰ 1 (u₁ j)⟩), ?_⟩
        apply hom_ext_equiv toK
        · intro i
          rw [Hom.comp_apply, liftFromEquiv_ofEven, liftFromEquiv_ofEven,
            ← p.proj_map 0 (u₀ i), hu₀ i, proj_of_mem_same ℒ (f₀ i).2]
        · intro j
          rw [Hom.comp_apply, liftFromEquiv_ofOdd, liftFromEquiv_ofOdd,
            ← p.proj_map 1 (u₁ j), hu₁ j, proj_of_mem_same ℒ (f₁ j).2] }
  let _ := ganeaExtDecomp ℒ
  let _ := ganeaExtLieSuper ℒ hcl2
  let g₀ : X₀ → ↥(ganeaExtGrading ℒ 0) := fun i ↦
    ⟨(D.mkQ (f₀ i : L), 0, 0), mkQ_fst_mem_ganeaExtGrading ℒ (f₀ i).2⟩
  let g₁ : X₁ → ↥(ganeaExtGrading ℒ 1) := fun j ↦
    ⟨(D.mkQ (f₁ j : L), 0, 0), mkQ_fst_mem_ganeaExtGrading ℒ (f₁ j).2⟩
  let ψ : Hom _ ℱ₀ (ganeaExtGrading ℒ) := liftFromEquiv toK g₀ g₁
  have hgψ : (ganeaProjHom ℒ hcl2 liftV hliftV_mem hmkQ_liftV).comp ψ = π₀ := by
    apply hom_ext_equiv toK
    · intro i
      rw [Hom.comp_apply, ganeaProjHom_apply, liftFromEquiv_ofEven, liftFromEquiv_ofEven]
      change liftV (D.mkQ (f₀ i : L)) + ((0 : ↥D) : L) = (f₀ i : L)
      rw [ZeroMemClass.coe_zero, add_zero]; exact htoV_f₀ i
    · intro j
      rw [Hom.comp_apply, ganeaProjHom_apply, liftFromEquiv_ofOdd, liftFromEquiv_ofOdd]
      change liftV (D.mkQ (f₁ j : L)) + ((0 : ↥D) : L) = (f₁ j : L)
      rw [ZeroMemClass.coe_zero, add_zero]; exact htoV_f₁ j
  exact ⟨F₀, inferInstance, inferInstance, ℱ₀, inferInstance, inferInstance, P₀,
    ker_ganeaMap_le_of_lift ℒ hcl2 P₀ liftV hliftV_mem hmkQ_liftV ψ hgψ⟩

/-- Surjectivity of `M(L ⧸ [L, L]) →ₗ[F] [L, L]` in the Ganea sequence
(Theorem `\label{theo28}`). -/
theorem ganea_transgressionMap_surjective
    {F : Type*} {L : Type u} {F' : Type*} [Field F] [AddCommGroup L] [Module F L]
    [AddCommGroup F'] [Module F F']
    {ℒ : ZMod 2 → Submodule F L} {ℱ : ZMod 2 → Submodule F F'}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    [DirectSum.Decomposition ℱ] [LieSuperalgebra F ℱ]
    (P : FreePresentation.{_, u, _, u} ℒ ℱ) (hcl2 : IsNilpotentOfClassTwo ℒ) :
    let _ := decompositionQuotientGrading ℒ (isGradedIdeal_derivedSubmodule ℒ).isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ (isGradedIdeal_derivedSubmodule ℒ)
    Function.Surjective
      (transgressionMap P (isGradedIdeal_derivedSubmodule ℒ)
        (derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo hcl2)) :=
  transgressionMap_surjective P (isGradedIdeal_derivedSubmodule ℒ)
    (derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo hcl2)

/-- Exactness at `M(L ⧸ [L, L])` in the Ganea sequence (Theorem `\label{theo28}`). -/
theorem ganea_range_quotientMultiplierMap_eq_ker_transgressionMap
    {F : Type*} {L : Type u} {F' : Type*} [Field F] [AddCommGroup L] [Module F L]
    [AddCommGroup F'] [Module F F']
    {ℒ : ZMod 2 → Submodule F L} {ℱ : ZMod 2 → Submodule F F'}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    [DirectSum.Decomposition ℱ] [LieSuperalgebra F ℱ]
    (P : FreePresentation.{_, u, _, u} ℒ ℱ) (hcl2 : IsNilpotentOfClassTwo ℒ) :
    let _ := decompositionQuotientGrading ℒ (isGradedIdeal_derivedSubmodule ℒ).isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ (isGradedIdeal_derivedSubmodule ℒ)
    LinearMap.range (quotientMultiplierMap P (isGradedIdeal_derivedSubmodule ℒ)) =
      LinearMap.ker (transgressionMap P (isGradedIdeal_derivedSubmodule ℒ)
        (derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo hcl2)) :=
  range_quotientMultiplierMap_eq_ker_transgressionMap P (isGradedIdeal_derivedSubmodule ℒ)
    (derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo hcl2)

/-- Exactness at `M(L)` in the Ganea sequence (Theorem `\label{theo28}`). -/
theorem ganea_range_ganeaMap_eq_ker_quotientMultiplierMap
    {F : Type*} {L : Type u} {F' : Type*} [Field F] [AddCommGroup L] [Module F L]
    [AddCommGroup F'] [Module F F']
    {ℒ : ZMod 2 → Submodule F L} {ℱ : ZMod 2 → Submodule F F'}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    [DirectSum.Decomposition ℱ] [LieSuperalgebra F ℱ]
    (P : FreePresentation.{_, u, _, u} ℒ ℱ) (hcl2 : IsNilpotentOfClassTwo ℒ) :
    let _ := decompositionQuotientGrading ℒ (isGradedIdeal_derivedSubmodule ℒ).isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ (isGradedIdeal_derivedSubmodule ℒ)
    LinearMap.range (ganeaMap P hcl2) =
      LinearMap.ker (quotientMultiplierMap P (isGradedIdeal_derivedSubmodule ℒ)) := by
  rw [ganeaMap_eq_centralExtensionMap]
  exact range_centralExtensionMap_eq_ker_quotientMultiplierMap P (isGradedIdeal_derivedSubmodule ℒ)
    (derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo hcl2)

/-- Characterization of `LinearMap.ker (ganeaMap P hcl2)` as `ganeaJacobiSubmodule ℒ`
(Theorem `\label{theo28}`). -/
theorem ker_ganeaMap_eq_ganeaJacobiSubmodule
    {F : Type*} {L : Type u} {F' : Type u} [Field F] [AddCommGroup L] [Module F L]
    [FiniteDimensional F L] [AddCommGroup F'] [Module F F']
    {ℒ : ZMod 2 → Submodule F L} {ℱ : ZMod 2 → Submodule F F'}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    [DirectSum.Decomposition ℱ] [LieSuperalgebra F ℱ]
    (P : FreePresentation.{_, u, _, u} ℒ ℱ) (hcl2 : IsNilpotentOfClassTwo ℒ) :
    LinearMap.ker (ganeaMap P hcl2) = ganeaJacobiSubmodule ℒ := by
  refine le_antisymm ?_ (ganeaJacobiSubmodule_le_ker_ganeaMap P hcl2)
  obtain ⟨_, _, _, _, _, _, P₀, hle₀⟩ := ker_ganeaMap_le_ganeaJacobiSubmodule_of_finBasis hcl2
  rw [ker_ganeaMap_eq_of_presentations P P₀ hcl2]
  exact hle₀

/-- **Theorem 1.7 (`\label{theo28}`)**: For a finite-dimensional class-two nilpotent Lie
superalgebra `(L, ℒ)`, the Ganea sequence
`0 → ker β → (L ⧸ [L, L]) ⊗[F] [L, L] → M(L) → M(L ⧸ [L, L]) → [L, L] → 0`
is exact, and `LinearMap.ker (ganeaMap P hcl2) = ganeaJacobiSubmodule ℒ`. -/
theorem ganea_exact_sequence
    {F : Type*} {L : Type u} {F' : Type u} [Field F] [AddCommGroup L] [Module F L]
    [FiniteDimensional F L] [AddCommGroup F'] [Module F F']
    {ℒ : ZMod 2 → Submodule F L} {ℱ : ZMod 2 → Submodule F F'}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    [DirectSum.Decomposition ℱ] [LieSuperalgebra F ℱ]
    (P : FreePresentation.{_, u, _, u} ℒ ℱ) (hcl2 : IsNilpotentOfClassTwo ℒ) :
    let _ := decompositionQuotientGrading ℒ (isGradedIdeal_derivedSubmodule ℒ).isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra ℒ (isGradedIdeal_derivedSubmodule ℒ)
    Function.Surjective
      (transgressionMap P (isGradedIdeal_derivedSubmodule ℒ)
        (derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo hcl2)) ∧
    LinearMap.range (quotientMultiplierMap P (isGradedIdeal_derivedSubmodule ℒ)) =
      LinearMap.ker (transgressionMap P (isGradedIdeal_derivedSubmodule ℒ)
        (derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo hcl2)) ∧
    LinearMap.range (ganeaMap P hcl2) =
      LinearMap.ker (quotientMultiplierMap P (isGradedIdeal_derivedSubmodule ℒ)) ∧
    LinearMap.ker (ganeaMap P hcl2) = ganeaJacobiSubmodule ℒ :=
  ⟨ganea_transgressionMap_surjective P hcl2,
   ganea_range_quotientMultiplierMap_eq_ker_transgressionMap P hcl2,
   ganea_range_ganeaMap_eq_ker_quotientMultiplierMap P hcl2,
   ker_ganeaMap_eq_ganeaJacobiSubmodule P hcl2⟩

end GaneaSequence

end Papers.arxiv_2303_15088
