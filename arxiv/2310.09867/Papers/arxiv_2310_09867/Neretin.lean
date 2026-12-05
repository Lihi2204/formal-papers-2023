module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andoni Zozaya, "A remark on Ado's Theorem
   for principal ideal domains", arXiv:2310.09867, https://arxiv.org/abs/2310.09867. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.JordanChevalley
public import TauCeti.Algebra.Lie.Derivation.BaseChange
public import TauCeti.Algebra.Lie.Nilradical
public import TauCeti.Algebra.Lie.Reductive.Basic
public import TauCeti.Algebra.Lie.SemiDirect.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.Algebra.Lie.Derivation.JordanChevalley
import TauCeti.Algebra.Lie.Derivation.Solvable
import TauCeti.Algebra.Lie.LeviDecomposition.Solvable
import TauCeti.Algebra.Lie.Reductive.CompleteReducibility
import TauCeti.LinearAlgebra.End.Prod

/-!
# Splittable Lie Algebras, Derivation Jordan Decomposition, and Neretin's Embedding

This module formalizes splittable Lie algebras, the Jordan--Chevalley decomposition of Lie
derivations over characteristic-zero fields, and Neretin's elementary-expansion embedding theorem
over characteristic-zero fields under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_09867.IsSplittable`, `Papers.arxiv_2310_09867.isSplittable_def`,
  `Papers.arxiv_2310_09867.exists_semiDirectSumEquiv_of_isSplittable`, and
  `Papers.arxiv_2310_09867.isSplittable_semiDirectSum_of_range_inl_eq_nilradical`: splittable Lie
  algebras $R_n(\mathfrak{L}) \rtimes \mathfrak{S}$ and external semidirect-sum recognition.
- `Papers.arxiv_2310_09867.exists_lieDerivation_jordanDecomposition`,
  `Papers.arxiv_2310_09867.ker_le_ker_lieDerivation_semisimplePart`,
  `Papers.arxiv_2310_09867.ker_le_ker_lieDerivation_nilpotentPart`, and
  `Papers.arxiv_2310_09867.lieDerivation_jordanDecomposition_baseChange_algebraicClosure`:
  unique Jordan--Chevalley decomposition of derivations over characteristic-zero fields, kernel
  inclusions, and compatibility with scalar extension to the algebraic closure.
- `Papers.arxiv_2310_09867.neretin_embedding_structured` and
  `Papers.arxiv_2310_09867.neretin_embedding`: every finite-dimensional Lie algebra over a
  characteristic-zero field embeds into a finite-dimensional splittable Lie algebra with reductive
  complement and an adapted nilpotent-radical filtration.

## Source correspondence

- `main.tex`, Subsection 3.2 (`\label{subsec: splittable}`,
  lines 307--310): definition of splittable Lie algebras and semidirect-sum characterization.
- `main.tex`, Subsection 3.3 (`\label{subsec: embedding}`,
  lines 355--426): Jordan--Chevalley decomposition of derivations, elementary expansions, and
  Neretin's embedding theorem over characteristic-zero fields.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct nonZeroDivisors

universe u v

namespace LieDerivation

section JordanChevalley

variable {K : Type u} {L : Type v}
  [Field K] [PerfectField K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

private noncomputable def endBaseChangeAlgHom (A : Type*) [CommSemiring A] [Algebra K A] :
    Module.End K L →ₐ[K] Module.End A (A ⊗[K] L) where
  toFun f := f.baseChange A
  map_one' := LinearMap.baseChange_one K L
  map_mul' f g := LinearMap.baseChange_mul f g
  map_zero' := LinearMap.baseChange_zero
  map_add' f g := LinearMap.baseChange_add f g
  commutes' r := by
    ext x
    simp [Algebra.algebraMap_eq_smul_one, LinearMap.baseChange_smul]

private theorem isSemisimple_baseChange (A : Type*) [Field A] [Algebra K A]
    {s : Module.End K L} (hs : s.IsSemisimple) :
    Module.End.IsSemisimple (s.baseChange A) := by
  let p := minpoly K s
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := p.map (algebraMap K A))
  · exact (PerfectField.separable_iff_squarefree.mpr hs.minpoly_squarefree).map.squarefree
  · rw [Polynomial.aeval_map_algebraMap]
    change Polynomial.aeval (endBaseChangeAlgHom A s) p = 0
    rw [Polynomial.aeval_algHom_apply]
    simp [p, endBaseChangeAlgHom, minpoly.aeval]

private theorem exists_jordan_parts (D : LieDerivation K L L) :
    ∃ dn ds : LieDerivation K L L,
      IsNilpotent dn.toLinearMap ∧ Module.End.IsSemisimple ds.toLinearMap ∧
      Commute dn.toLinearMap ds.toLinearMap ∧ D = dn + ds := by
  obtain ⟨n, hn_adj, s, hs_adj, hn_nil, hs_ss, hD_eq⟩ :=
    Module.End.exists_isNilpotent_isSemisimple (f := D.toLinearMap)
  have hcomm : Commute n s := by
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hn_adj hs_adj
    obtain ⟨p, rfl⟩ := hn_adj
    obtain ⟨q, rfl⟩ := hs_adj
    exact (Commute.all p q).map (Polynomial.aeval D.toLinearMap)
  let Kbar := AlgebraicClosure K
  obtain ⟨Nbar, Sbar, hN_adj, hS_adj, hN_nil, hS_ss, hDbar_eq⟩ :=
    (D.baseChange Kbar).exists_isNilpotent_isSemisimple
  have hcomm_bar : Commute Nbar.toLinearMap Sbar.toLinearMap := by
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hN_adj hS_adj
    obtain ⟨p, hp⟩ := hN_adj
    obtain ⟨q, hq⟩ := hS_adj
    rw [← hp, ← hq]
    exact (Commute.all p q).map (Polynomial.aeval (D.baseChange Kbar).toLinearMap)
  have huniq := Module.End.isNilpotent_isSemisimple_unique
    (n₁ := n.baseChange Kbar) (s₁ := s.baseChange Kbar)
    (n₂ := Nbar.toLinearMap) (s₂ := Sbar.toLinearMap)
    (hn_nil.map (endBaseChangeAlgHom Kbar).toRingHom)
    (isSemisimple_baseChange Kbar hs_ss)
    hN_nil hS_ss
    (hcomm.map (endBaseChangeAlgHom Kbar).toRingHom)
    hcomm_bar
    (by
      rw [← LinearMap.baseChange_add, ← hD_eq, ← LieDerivation.baseChange_toLinearMap, hDbar_eq]
      rfl)
  have hs_leib : ∀ x y : L, s ⁅x, y⁆ = ⁅x, s y⁆ + ⁅s x, y⁆ := by
    intro x y
    let φ₁ : L →ₗ[K] L := s.comp (LieAlgebra.ad K L x)
    let φ₂ : L →ₗ[K] L := (LieAlgebra.ad K L x).comp s + LieAlgebra.ad K L (s x)
    have hφ : φ₁ = φ₂ := LinearMap.baseChange_injective (R := K) (A := Kbar) <| by
      apply TensorProduct.AlgebraTensorModule.ext
      intro a z
      have hSbar : ∀ w, (s.baseChange Kbar) w = Sbar w := fun w ↦ DFunLike.congr_fun huniq.2 w
      have hleib := Sbar.apply_lie_eq_add ((1 : Kbar) ⊗ₜ[K] x) (a ⊗ₜ[K] z)
      simp only [LinearMap.baseChange_tmul, LinearMap.comp_apply, LinearMap.add_apply,
        LieAlgebra.ad_apply, φ₁, φ₂]
      have h1 : a ⊗ₜ[K] s ⁅x, z⁆ = Sbar ⁅(1 : Kbar) ⊗ₜ[K] x, a ⊗ₜ[K] z⁆ := by
        rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, ← hSbar, LinearMap.baseChange_tmul]
      rw [h1, hleib, ← hSbar, ← hSbar, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
        one_mul, TensorProduct.tmul_add]
    exact DFunLike.congr_fun hφ y
  let ds : LieDerivation K L L :=
    { toLinearMap := s
      leibniz' := fun x y ↦ by rw [hs_leib, ← lie_skew y, sub_neg_eq_add] }
  let dn : LieDerivation K L L := D - ds
  have hdn_lin : dn.toLinearMap = n := by
    ext x
    change D x - s x = n x
    have hDx : D x = n x + s x := DFunLike.congr_fun hD_eq x
    rw [hDx, add_sub_cancel_right]
  refine ⟨dn, ds, hdn_lin ▸ hn_nil, hs_ss, hdn_lin ▸ hcomm, (sub_add_cancel D ds).symm⟩

/-- The nilpotent part of a Lie derivation over a perfect field. -/
noncomputable def nilpotentPart (D : LieDerivation K L L) : LieDerivation K L L :=
  Classical.choose (exists_jordan_parts D)

/-- The semisimple part of a Lie derivation over a perfect field. -/
noncomputable def semisimplePart (D : LieDerivation K L L) : LieDerivation K L L :=
  Classical.choose (Classical.choose_spec (exists_jordan_parts D))

private theorem jordanParts_spec (D : LieDerivation K L L) :
    IsNilpotent D.nilpotentPart.toLinearMap ∧
      Module.End.IsSemisimple D.semisimplePart.toLinearMap ∧
      Commute D.nilpotentPart.toLinearMap D.semisimplePart.toLinearMap ∧
      D = D.nilpotentPart + D.semisimplePart :=
  Classical.choose_spec (Classical.choose_spec (exists_jordan_parts D))

private theorem isNilpotent_nilpotentPart (D : LieDerivation K L L) :
    IsNilpotent D.nilpotentPart.toLinearMap := (jordanParts_spec D).1

private theorem isSemisimple_semisimplePart (D : LieDerivation K L L) :
    Module.End.IsSemisimple D.semisimplePart.toLinearMap := (jordanParts_spec D).2.1

private theorem commute_nilpotentPart_semisimplePart (D : LieDerivation K L L) :
    Commute D.nilpotentPart.toLinearMap D.semisimplePart.toLinearMap := (jordanParts_spec D).2.2.1

private theorem nilpotentPart_add_semisimplePart (D : LieDerivation K L L) :
    D.nilpotentPart + D.semisimplePart = D := (jordanParts_spec D).2.2.2.symm

private theorem jordanParts_unique {D dn ds : LieDerivation K L L}
    (hn : IsNilpotent dn.toLinearMap) (hs : Module.End.IsSemisimple ds.toLinearMap)
    (hcomm : Commute dn.toLinearMap ds.toLinearMap) (hsum : D = dn + ds) :
    dn = D.nilpotentPart ∧ ds = D.semisimplePart := by
  have hlin : dn.toLinearMap + ds.toLinearMap =
      D.nilpotentPart.toLinearMap + D.semisimplePart.toLinearMap := by
    ext x
    change dn x + ds x = D.nilpotentPart x + D.semisimplePart x
    rw [← LieDerivation.add_apply, ← LieDerivation.add_apply, ← hsum,
      nilpotentPart_add_semisimplePart]
  obtain ⟨h1, h2⟩ := Module.End.isNilpotent_isSemisimple_unique hn hs
    (isNilpotent_nilpotentPart D) (isSemisimple_semisimplePart D)
    hcomm (commute_nilpotentPart_semisimplePart D) hlin
  exact ⟨LieDerivation.ext fun x ↦ DFunLike.congr_fun h1 x,
    LieDerivation.ext fun x ↦ DFunLike.congr_fun h2 x⟩

end JordanChevalley

end LieDerivation

namespace Papers.arxiv_2310_09867

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Splittable Lie algebras -/

section Splittable

/-- An `R`-Lie algebra `L` is splittable if its nilpotent radical admits a complementary `R`-Lie
subalgebra `S`, exhibiting `L` internally as `nilradical R L ⋊ S`. -/
def IsSplittable (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] : Prop :=
  ∃ S : LieSubalgebra R L, IsCompl (TauCeti.LieAlgebra.nilradical R L).toSubmodule S.toSubmodule

/-- Unfolding lemma for `IsSplittable`. -/
theorem isSplittable_def (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    IsSplittable R L ↔
      ∃ S : LieSubalgebra R L,
        IsCompl (TauCeti.LieAlgebra.nilradical R L).toSubmodule S.toSubmodule := Iff.rfl

/-- Every splittable `R`-Lie algebra `L` is isomorphic to an external semidirect sum
`↥(nilradical R L) ⋊⁅(LieIdeal.ad (nilradical R L)).comp S.incl⁆ ↥S` for a complementary
subalgebra `S`. -/
theorem exists_semiDirectSumEquiv_of_isSplittable {R : Type u} {L : Type v}
    [CommRing R] [LieRing L] [LieAlgebra R L] (h : IsSplittable R L) :
    ∃ (S : LieSubalgebra R L)
      (e : (↥(TauCeti.LieAlgebra.nilradical R L) ⋊⁅(LieIdeal.ad
        (TauCeti.LieAlgebra.nilradical R L)).comp S.incl⁆ ↥S) ≃ₗ⁅R⁆ L),
      (∀ n : TauCeti.LieAlgebra.nilradical R L, e (LieAlgebra.SemiDirectSum.inl _ n) = n) ∧
      (∀ s : S, e (LieAlgebra.SemiDirectSum.inr _ s) = s) :=
  let ⟨S, hS⟩ := h
  ⟨S, LieIdeal.semiDirectSumEquiv (TauCeti.LieAlgebra.nilradical R L) S hS,
    LieIdeal.semiDirectSumEquiv_inl _ S hS, LieIdeal.semiDirectSumEquiv_inr _ S hS⟩

/-- Any external semidirect sum `N ⋊⁅ψ⁆ S` whose right-projection kernel equals its nilpotent
radical is splittable. -/
theorem isSplittable_semiDirectSum_of_ker_projr_eq_nilradical {R N S : Type*} [CommRing R]
    [LieRing N] [LieAlgebra R N] [LieRing S] [LieAlgebra R S] (ψ : S →ₗ⁅R⁆ LieDerivation R N N)
    (hker : (LieAlgebra.SemiDirectSum.projr ψ).ker =
      TauCeti.LieAlgebra.nilradical R (N ⋊⁅ψ⁆ S)) : IsSplittable R (N ⋊⁅ψ⁆ S) :=
  ⟨(LieAlgebra.SemiDirectSum.inr ψ).range,
    hker ▸ LieAlgebra.SemiDirectSum.isCompl_ker_projr_range_inr ψ⟩

/-- Any external semidirect sum `N ⋊⁅ψ⁆ S` whose left-inclusion range has underlying submodule equal
to its nilpotent radical is splittable. -/
theorem isSplittable_semiDirectSum_of_range_inl_eq_nilradical {R N S : Type*} [CommRing R]
    [LieRing N] [LieAlgebra R N] [LieRing S] [LieAlgebra R S] (ψ : S →ₗ⁅R⁆ LieDerivation R N N)
    (hinl : (LieAlgebra.SemiDirectSum.inl ψ).range.toSubmodule =
      (TauCeti.LieAlgebra.nilradical R (N ⋊⁅ψ⁆ S)).toSubmodule) : IsSplittable R (N ⋊⁅ψ⁆ S) := by
  refine isSplittable_semiDirectSum_of_ker_projr_eq_nilradical ψ ?_
  rw [← LieSubmodule.toSubmodule_inj, ← hinl]; ext z
  exact ⟨fun hz ↦ ⟨z.left, LieAlgebra.SemiDirectSum.ext rfl (LieHom.mem_ker.mp hz).symm⟩,
    fun ⟨_, h⟩ ↦ h ▸ LieHom.mem_ker.mpr rfl⟩

end Splittable

/-! ### 2. Jordan--Chevalley decomposition of Lie derivations in characteristic zero -/

section DerivationJordan

/-- The kernel of a Lie derivation `D` over a characteristic-zero field is contained in the kernel
of its semisimple part `D.semisimplePart`. -/
theorem ker_le_ker_lieDerivation_semisimplePart {K : Type u} {L : Type v}
    [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (D : LieDerivation K L L) :
    LinearMap.ker D.toLinearMap ≤ LinearMap.ker D.semisimplePart.toLinearMap := by
  have hsum : D.nilpotentPart.toLinearMap + D.semisimplePart.toLinearMap = D.toLinearMap := by
    ext z
    change D.nilpotentPart z + D.semisimplePart z = D z
    rw [← LieDerivation.add_apply, LieDerivation.nilpotentPart_add_semisimplePart]
  have hcomm := LieDerivation.commute_nilpotentPart_semisimplePart D
  have hcommD : Commute D.toLinearMap D.semisimplePart.toLinearMap := by
    rw [← hsum]; exact hcomm.add_left (Commute.refl _)
  have hker_inv : ∀ z ∈ LinearMap.ker D.toLinearMap,
      D.semisimplePart.toLinearMap z ∈ LinearMap.ker D.toLinearMap := by
    intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    change (D.toLinearMap * D.semisimplePart.toLinearMap) z = 0
    rw [hcommD.eq]; change D.semisimplePart (D.toLinearMap z) = 0; rw [hz, map_zero]
  have hres_ss : Module.End.IsSemisimple (D.semisimplePart.toLinearMap.restrict hker_inv) :=
    (LieDerivation.isSemisimple_semisimplePart D).restrict
      ((Module.End.mem_invtSubmodule (f := D.semisimplePart.toLinearMap)).mpr hker_inv)
  have hres_nil : IsNilpotent (D.semisimplePart.toLinearMap.restrict hker_inv) := by
    obtain ⟨k, hk⟩ := LieDerivation.isNilpotent_nilpotentPart D
    refine ⟨k, LinearMap.ext fun z ↦ Subtype.ext ?_⟩
    have hneg : ∀ m : ℕ, ((D.semisimplePart.toLinearMap.restrict hker_inv ^ m) z : L) =
        (-1 : K) ^ m • ((D.nilpotentPart.toLinearMap ^ m) z.1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, LinearMap.restrict_apply, Subtype.coe_mk, ih,
          map_smul, pow_succ', mul_smul]
        have hmem : (D.nilpotentPart.toLinearMap ^ m) z.1 ∈ LinearMap.ker D.toLinearMap := by
          have hcommN : Commute D.toLinearMap D.nilpotentPart.toLinearMap := by
            rw [← hsum]; exact (Commute.refl _).add_left hcomm.symm
          rw [LinearMap.mem_ker]
          change (D.toLinearMap * D.nilpotentPart.toLinearMap ^ m) z.1 = 0
          rw [(hcommN.pow_right m).eq]
          change (D.nilpotentPart.toLinearMap ^ m) (D.toLinearMap z.1) = 0
          rw [LinearMap.mem_ker.mp z.2, map_zero]
        have hstep : D.semisimplePart.toLinearMap ((D.nilpotentPart.toLinearMap ^ m) z.1) =
            -(D.nilpotentPart.toLinearMap ((D.nilpotentPart.toLinearMap ^ m) z.1)) := by
          have h0 : D.nilpotentPart.toLinearMap ((D.nilpotentPart.toLinearMap ^ m) z.1) +
              D.semisimplePart.toLinearMap ((D.nilpotentPart.toLinearMap ^ m) z.1) = 0 := by
            rw [← LinearMap.add_apply, hsum]; exact LinearMap.mem_ker.mp hmem
          exact eq_neg_of_add_eq_zero_right h0
        rw [hstep, neg_one_smul, smul_neg, pow_succ', mul_apply_eq_comp]
    simp [hneg k, hk]
  have hres0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hres_nil hres_ss
  intro x hx
  rw [LinearMap.mem_ker]
  exact congrArg Subtype.val (DFunLike.congr_fun hres0 ⟨x, hx⟩)

/-- The kernel of a Lie derivation `D` over a characteristic-zero field is contained in the kernel
of its nilpotent part `D.nilpotentPart`. -/
theorem ker_le_ker_lieDerivation_nilpotentPart {K : Type u} {L : Type v}
    [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (D : LieDerivation K L L) :
    LinearMap.ker D.toLinearMap ≤ LinearMap.ker D.nilpotentPart.toLinearMap := by
  intro x hx; have hss := ker_le_ker_lieDerivation_semisimplePart D hx
  rw [LinearMap.mem_ker] at hx hss ⊢
  have hsum : D.nilpotentPart x + D.semisimplePart x = D x := by
    rw [← LieDerivation.add_apply, LieDerivation.nilpotentPart_add_semisimplePart]
  change D.nilpotentPart x = 0
  change D.semisimplePart x = 0 at hss
  change D x = 0 at hx
  rw [hss, add_zero] at hsum; exact hsum.trans hx

/-- Scalar extension of the nilpotent and semisimple derivation parts of `D` to the algebraic
closure `AlgebraicClosure K` agrees with the Jordan--Chevalley decomposition of
`D.baseChange (AlgebraicClosure K)`. -/
theorem lieDerivation_jordanDecomposition_baseChange_algebraicClosure {K : Type u} {L : Type v}
    [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (D : LieDerivation K L L) :
    D.nilpotentPart.baseChange (AlgebraicClosure K) =
        (D.baseChange (AlgebraicClosure K)).nilpotentPart ∧
      D.semisimplePart.baseChange (AlgebraicClosure K) =
        (D.baseChange (AlgebraicClosure K)).semisimplePart := by
  let Kbar := AlgebraicClosure K
  refine LieDerivation.jordanParts_unique
    (D := D.baseChange Kbar)
    (dn := D.nilpotentPart.baseChange Kbar)
    (ds := D.semisimplePart.baseChange Kbar) ?_ ?_ ?_ ?_
  · rw [LieDerivation.baseChange_toLinearMap]
    exact (LieDerivation.isNilpotent_nilpotentPart D).map
      (LieDerivation.endBaseChangeAlgHom Kbar).toRingHom
  · rw [LieDerivation.baseChange_toLinearMap]
    exact LieDerivation.isSemisimple_baseChange Kbar (LieDerivation.isSemisimple_semisimplePart D)
  · rw [LieDerivation.baseChange_toLinearMap, LieDerivation.baseChange_toLinearMap]
    exact (LieDerivation.commute_nilpotentPart_semisimplePart D).map
      (LieDerivation.endBaseChangeAlgHom Kbar).toRingHom
  · rw [← LieDerivation.baseChange_add, LieDerivation.nilpotentPart_add_semisimplePart]

/-- Every derivation `D` of a finite-dimensional Lie algebra over a characteristic-zero field
admits a unique additive Jordan--Chevalley decomposition `D = dn + ds` into commuting nilpotent and
semisimple Lie derivations. -/
theorem exists_lieDerivation_jordanDecomposition {K : Type u} {L : Type v}
    [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (D : LieDerivation K L L) :
    ∃! p : LieDerivation K L L × LieDerivation K L L,
      IsNilpotent p.1.toLinearMap ∧ Module.End.IsSemisimple p.2.toLinearMap ∧
      Commute p.1.toLinearMap p.2.toLinearMap ∧ D = p.1 + p.2 := by
  refine ⟨(D.nilpotentPart, D.semisimplePart), ?_, ?_⟩
  · exact ⟨LieDerivation.isNilpotent_nilpotentPart D,
      LieDerivation.isSemisimple_semisimplePart D,
      LieDerivation.commute_nilpotentPart_semisimplePart D,
      (LieDerivation.nilpotentPart_add_semisimplePart D).symm⟩
  · rintro ⟨dn, ds⟩ ⟨hn, hs, hcomm, hsum⟩
    obtain ⟨h1, h2⟩ := LieDerivation.jordanParts_unique hn hs hcomm hsum
    exact Prod.ext h1 h2

end DerivationJordan

/-! ### 3. Elementary expansions and Neretin's embedding theorem -/

section Neretin

section SemiDirectSimp
variable {R H G : Type*} [CommRing R] [LieRing H] [LieAlgebra R H] [LieRing G] [LieAlgebra R G]
  {ψ : G →ₗ⁅R⁆ LieDerivation R H H}
@[simp] private theorem sds_zero_left : (0 : H ⋊⁅ψ⁆ G).left = 0 := by
  rw [LieAlgebra.SemiDirectSum.zero_eq_mk]
@[simp] private theorem sds_zero_right : (0 : H ⋊⁅ψ⁆ G).right = 0 := by
  rw [LieAlgebra.SemiDirectSum.zero_eq_mk]
@[simp] private theorem sds_add_left (x y : H ⋊⁅ψ⁆ G) : (x + y).left = x.left + y.left := by
  rw [LieAlgebra.SemiDirectSum.add_eq_mk]
@[simp] private theorem sds_add_right (x y : H ⋊⁅ψ⁆ G) : (x + y).right = x.right + y.right := by
  rw [LieAlgebra.SemiDirectSum.add_eq_mk]
@[simp] private theorem sds_sub_left (x y : H ⋊⁅ψ⁆ G) : (x - y).left = x.left - y.left := by
  rw [LieAlgebra.SemiDirectSum.sub_eq_mk]
@[simp] private theorem sds_sub_right (x y : H ⋊⁅ψ⁆ G) : (x - y).right = x.right - y.right := by
  rw [LieAlgebra.SemiDirectSum.sub_eq_mk]
@[simp] private theorem sds_smul_left (t : R) (x : H ⋊⁅ψ⁆ G) : (t • x).left = t • x.left := by
  rw [LieAlgebra.SemiDirectSum.smul_eq_mk]
@[simp] private theorem sds_smul_right (t : R) (x : H ⋊⁅ψ⁆ G) : (t • x).right = t • x.right := by
  rw [LieAlgebra.SemiDirectSum.smul_eq_mk]
@[simp] private theorem sds_lie_left (x y : H ⋊⁅ψ⁆ G) :
    ⁅x, y⁆.left = ⁅x.left, y.left⁆ + ψ x.right y.left - ψ y.right x.left := by
  rw [LieAlgebra.SemiDirectSum.lie_eq_mk]
@[simp] private theorem sds_lie_right (x y : H ⋊⁅ψ⁆ G) : ⁅x, y⁆.right = ⁅x.right, y.right⁆ := by
  rw [LieAlgebra.SemiDirectSum.lie_eq_mk]
@[simp] private theorem sds_inl_left (x : H) : (LieAlgebra.SemiDirectSum.inl ψ x).left = x := rfl
@[simp] private theorem sds_inl_right (x : H) : (LieAlgebra.SemiDirectSum.inl ψ x).right = 0 := rfl
@[simp] private theorem sds_inr_left (x : G) : (LieAlgebra.SemiDirectSum.inr ψ x).left = 0 := rfl
@[simp] private theorem sds_inr_right (x : G) : (LieAlgebra.SemiDirectSum.inr ψ x).right = x := rfl
end SemiDirectSimp

private def lieSubalgebraOfSup {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (P : Submodule R L) (S : LieSubalgebra R L)
    (hPP : ∀ x ∈ P, ∀ y ∈ P, ⁅x, y⁆ ∈ P) (hPS : ∀ x ∈ P, ∀ s ∈ S, ⁅x, s⁆ ∈ P) :
    LieSubalgebra R L :=
  { P ⊔ S.toSubmodule with
    lie_mem' := fun {u₁ u₂} hu₁ hu₂ ↦ by
      obtain ⟨p₁, hp₁, s₁, hs₁, rfl⟩ := Submodule.mem_sup.mp hu₁
      obtain ⟨p₂, hp₂, s₂, hs₂, rfl⟩ := Submodule.mem_sup.mp hu₂; rw [add_lie, lie_add, lie_add]
      refine add_mem (add_mem (Submodule.mem_sup_left (hPP p₁ hp₁ p₂ hp₂))
        (Submodule.mem_sup_left (hPS p₁ hp₁ s₂ hs₂)))
        (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right (S.lie_mem hs₁ hs₂)))
      rw [← lie_skew s₁ p₂]; exact P.neg_mem (hPS p₂ hp₂ s₁ hs₁) }

private theorem disjoint_span_singleton_of_not_mem {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {P : Submodule K V} {x : V} (hx : x ∉ P) : Disjoint P (K ∙ x) := by
  rw [Submodule.disjoint_def]; intro w hwP hwx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hwx
  by_cases hc : c = 0
  · simp [hc]
  · exact False.elim (hx (by simpa [inv_smul_smul₀ hc] using P.smul_mem c⁻¹ hwP))

private theorem isCompl_ker_range_of_isSemisimple {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] {T : Module.End K W} (hT : T.IsSemisimple) :
    IsCompl (LinearMap.ker T) (LinearMap.range T) := by
  have hinv : LinearMap.ker T ∈ T.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule]; intro x hx; rw [Submodule.mem_comap]
    rw [LinearMap.mem_ker] at hx ⊢; rw [hx, map_zero]
  obtain ⟨Q, hQinv, hQcompl⟩ := Module.End.isSemisimple_iff.mp hT (LinearMap.ker T) hinv
  have hdisj : Disjoint (LinearMap.ker T) (LinearMap.range T) := by
    rw [Submodule.disjoint_def]; rintro y hy ⟨x, rfl⟩
    obtain ⟨k, hk, q, hq, rfl⟩ :=
      Submodule.mem_sup.mp (hQcompl.sup_eq_top ▸ Submodule.mem_top (x := x))
    have hTk : T k = 0 := hk
    exact Submodule.disjoint_def.mp hQcompl.disjoint (T (k + q)) hy
      (by rw [map_add, hTk, zero_add]; exact hQinv hq)
  refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker T) (LinearMap.range T)
  have hinf : Module.finrank K ↥(LinearMap.ker T ⊓ LinearMap.range T) = 0 := by
    rw [hdisj.eq_bot, finrank_bot]
  have hrn := LinearMap.finrank_range_add_finrank_ker T; omega

private theorem sup_iInf_ker_iSup_range_eq_top_of_commute_isSemisimple {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {m : ℕ} (T : Fin m → Module.End K W)
    (hcomm : ∀ i j, Commute (T i) (T j)) (hss : ∀ i, (T i).IsSemisimple) :
    (⨅ i : Fin m, LinearMap.ker (T i)) ⊔ (⨆ i : Fin m, LinearMap.range (T i)) = ⊤ := by
  induction m with
  | zero => rw [iInf_of_empty, top_sup_eq]
  | succ m ih =>
    let K₀ : Submodule K W := ⨅ i : Fin m, LinearMap.ker (T i.castSucc)
    have hKR₀ : K₀ ⊔ (⨆ i : Fin m, LinearMap.range (T i.castSucc)) = ⊤ :=
      ih (fun i ↦ T i.castSucc) (fun _ _ ↦ hcomm _ _) (fun _ ↦ hss _)
    let TL : Module.End K W := T (Fin.last m)
    have hK₀_inv : K₀ ∈ TL.invtSubmodule := by
      rw [Module.End.mem_invtSubmodule]; intro x hx; rw [Submodule.mem_comap, Submodule.mem_iInf]
      intro i; have hx_i : T i.castSucc x = 0 := (Submodule.mem_iInf _).mp hx i
      rw [LinearMap.mem_ker, show T i.castSucc (TL x) = (TL * T i.castSucc) x by
        rw [← (hcomm i.castSucc (Fin.last m)).eq]; rfl]
      change TL (T i.castSucc x) = 0; rw [hx_i, map_zero]
    let f : Module.End K K₀ := TL.restrict hK₀_inv
    have hf_compl := isCompl_ker_range_of_isSemisimple ((hss (Fin.last m)).restrict hK₀_inv)
    have hK₀_le : K₀ ≤ (⨅ i : Fin (m + 1), LinearMap.ker (T i)) ⊔ LinearMap.range TL := by
      intro x hx
      obtain ⟨u, hu, _, ⟨w, rfl⟩, huv⟩ := Submodule.mem_sup.mp
        (hf_compl.sup_eq_top ▸ Submodule.mem_top (x := (⟨x, hx⟩ : K₀)))
      rw [show x = (u : W) + (f w : W) from congrArg Subtype.val huv.symm]
      refine Submodule.add_mem_sup ((Submodule.mem_iInf _).mpr fun i ↦ ?_) ⟨(w : W), rfl⟩
      refine Fin.lastCases ?_ (fun j ↦ (Submodule.mem_iInf _).mp u.2 j) i
      rw [LinearMap.mem_ker] at hu ⊢; exact congrArg Subtype.val hu
    rw [eq_top_iff, ← hKR₀]
    exact sup_le (hK₀_le.trans (sup_le_sup_left
      (le_iSup (fun i : Fin (m + 1) ↦ LinearMap.range (T i)) (Fin.last m)) _))
      (le_sup_of_le_right (iSup_le fun i ↦
        le_iSup (fun j : Fin (m + 1) ↦ LinearMap.range (T j)) i.castSucc))

private theorem exists_codim_one_ideal_and_centralizer_elem {K : Type u} {A : Type*}
    [Field K] [CharZero K] [LieRing A] [LieAlgebra K A] [FiniteDimensional K A]
    (N : LieIdeal K A) [LieAlgebra.IsSolvable N] (hN_gt : TauCeti.LieAlgebra.nilradical K A < N)
    (S : LieSubalgebra K A) [LieAlgebra.HasCentralRadical K S]
    (hZ_ss : ∀ z ∈ LieAlgebra.center K S, (LieModule.toEnd K S N z).IsSemisimple) :
    ∃ (I : LieIdeal K A) (y : A), TauCeti.LieAlgebra.nilradical K A ≤ I ∧ I ≤ N ∧
      Module.finrank K I + 1 = Module.finrank K N ∧ y ∈ N ∧ y ∉ I ∧
      Disjoint I.toSubmodule (K ∙ y) ∧ I.toSubmodule ⊔ (K ∙ y) = N.toSubmodule ∧
      ∀ s ∈ S, ⁅y, s⁆ = 0 := by
  have hN_rad : N ≤ LieAlgebra.radical K A := le_sSup ‹LieAlgebra.IsSolvable N›
  have hlie_N : ⁅(⊤ : LieIdeal K A), N⁆ ≤ TauCeti.LieAlgebra.nilradical K A :=
    (LieSubmodule.mono_lie_right _ hN_rad).trans (TauCeti.LieAlgebra.lie_radical_le_nilradical K A)
  let U₀ := (TauCeti.LieAlgebra.nilradical K A).toSubmodule.comap N.toSubmodule.subtype
  obtain ⟨v₀, hv₀N, hv₀_not⟩ : ∃ v₀ ∈ N, v₀ ∉ TauCeti.LieAlgebra.nilradical K A := by
    by_contra! hall; exact hN_gt.not_ge hall
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K
    (fun h0 ↦ hv₀_not ((Submodule.Quotient.mk_eq_zero U₀).mp h0) : U₀.mkQ ⟨v₀, hv₀N⟩ ≠ 0)
  let ψ_lin : N →ₗ[K] K := φ.comp U₀.mkQ
  have hψ0 : ψ_lin ⟨v₀, hv₀N⟩ ≠ 0 := hφ
  have hψ_surj : Function.Surjective ψ_lin := fun c ↦
    ⟨(c * (ψ_lin ⟨v₀, hv₀N⟩)⁻¹) • (⟨v₀, hv₀N⟩ : N), by
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hψ0, mul_one]⟩
  let I_sub : Submodule K A := (LinearMap.ker ψ_lin).map N.toSubmodule.subtype
  have hI_le_N : I_sub ≤ N.toSubmodule := Submodule.map_subtype_le N.toSubmodule _
  have hnil_le_I : (TauCeti.LieAlgebra.nilradical K A).toSubmodule ≤ I_sub := fun x hx ↦
    ⟨⟨x, hN_gt.le hx⟩, by
      change φ (Submodule.Quotient.mk (p := U₀) ⟨x, hN_gt.le hx⟩) = 0
      rw [(Submodule.Quotient.mk_eq_zero U₀).mpr hx, map_zero], rfl⟩
  let I : LieIdeal K A :=
    { I_sub with
      lie_mem := fun {x _} hm ↦ hnil_le_I (hlie_N
        (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (hI_le_N hm))) }
  have hfinrank_I : Module.finrank K I + 1 = Module.finrank K N := by
    have heq : Module.finrank K I = Module.finrank K ↥(LinearMap.ker ψ_lin) :=
      (Submodule.equivMapOfInjective _ N.toSubmodule.injective_subtype _).finrank_eq.symm
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ_lin
    rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Module.finrank_self] at hrn; omega
  let W_Z : LieSubmodule K S N :=
    { carrier := { m : N | ∀ z ∈ LieAlgebra.center K S, ⁅z, m⁆ = 0 }
      add_mem' := fun {_ _} ha hb z hz ↦ by rw [lie_add, ha z hz, hb z hz, add_zero]
      zero_mem' := fun z _ ↦ lie_zero z
      smul_mem' := fun c {_} ha z hz ↦ by rw [lie_smul, ha z hz, smul_zero]
      lie_mem := fun {s _} hm z hz ↦ by
        have hzs : ⁅z, s⁆ = 0 := by
          rw [← lie_skew z s, (LieModule.mem_maxTrivSubmodule K S S z).mp hz s, neg_zero]
        rw [leibniz_lie, hzs, zero_lie, hm z hz, lie_zero, add_zero] }
  let bZ := Module.finBasis K ↥(LieAlgebra.center K S)
  let T := fun i ↦ LieModule.toEnd K S N (bZ i : S)
  have hT_comm : ∀ i j, Commute (T i) (T j) := fun i j ↦ sub_eq_zero.mp <| by
    rw [← Ring.lie_def, ← (LieModule.toEnd K S N).map_lie,
      (LieModule.mem_maxTrivSubmodule K S S (bZ j : S)).mp (bZ j).2 (bZ i : S), map_zero]
  have hker_eq : (⨅ i, LinearMap.ker (T i)) = W_Z.toSubmodule := by
    ext m; simp only [Submodule.mem_iInf, LinearMap.mem_ker, T, LieModule.toEnd_apply_apply]
    refine ⟨fun hm z hz ↦ ?_, fun hm i ↦ hm (bZ i : S) (bZ i).2⟩
    have hz_eq : ∑ i, bZ.repr ⟨z, hz⟩ i • (bZ i : S) = z := by
      conv_rhs => rw [← Subtype.coe_mk z hz, ← bZ.sum_repr ⟨z, hz⟩]
      push_cast; rfl
    calc ⁅z, m⁆ = LieModule.toEnd K S N (∑ i, bZ.repr ⟨z, hz⟩ i • (bZ i : S)) m := by
          rw [hz_eq]; rfl
      _ = ∑ i, bZ.repr ⟨z, hz⟩ i • LieModule.toEnd K S N (bZ i : S) m := by simp
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
        simp only [LieModule.toEnd_apply_apply, hm i, smul_zero]
  have hrange_le : (⨆ i, LinearMap.range (T i)) ≤ LinearMap.ker ψ_lin := by
    refine iSup_le fun i ↦ ?_; rintro _ ⟨m, rfl⟩
    obtain ⟨⟨m', hm'⟩, hm'_ker, hm'_eq⟩ :=
      hnil_le_I (hlie_N (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top ((bZ i : S) : A)) m.2))
    exact (Subtype.ext hm'_eq : (⟨m', hm'⟩ : N) = T i m) ▸ hm'_ker
  have hWZ_sup : W_Z.toSubmodule ⊔ LinearMap.ker ψ_lin = ⊤ := by
    rw [eq_top_iff, ← sup_iInf_ker_iSup_range_eq_top_of_commute_isSemisimple T hT_comm
      (fun i ↦ hZ_ss (bZ i : S) (bZ i).2), hker_eq]; exact sup_le_sup_left hrange_le _
  let I_N : LieSubmodule K S N :=
    { LinearMap.ker ψ_lin with
      lie_mem := fun {s m} _ ↦ by
        obtain ⟨⟨m', hm'⟩, hm'_ker, hm'_eq⟩ :=
          hnil_le_I (hlie_N (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (s : A)) m.2))
        exact (Subtype.ext hm'_eq : (⟨m', hm'⟩ : N) = ⁅s, m⁆) ▸ hm'_ker }
  let I_Z : LieSubmodule K S W_Z := I_N.comap W_Z.incl
  obtain ⟨P, hP⟩ := TauCeti.exists_isCompl_of_forall_center_lie_eq_smul
    (fun z hz ↦ ⟨(0 : K), fun w ↦ by rw [zero_smul]; exact Subtype.ext (w.2 z hz)⟩) I_Z
  have hP_ne_bot : P ≠ ⊥ := fun hP_bot ↦ by
    have hIZ_top : I_Z = ⊤ := by simpa [hP_bot] using hP.sup_eq_top
    have hWZ_le : W_Z.toSubmodule ≤ LinearMap.ker ψ_lin := fun w hw ↦
      show (⟨w, hw⟩ : W_Z) ∈ I_Z from hIZ_top ▸ LieSubmodule.mem_top _
    have hker_top : LinearMap.ker ψ_lin = ⊤ := by rwa [sup_eq_right.mpr hWZ_le] at hWZ_sup
    exact hφ (show (⟨v₀, hv₀N⟩ : N) ∈ LinearMap.ker ψ_lin from hker_top ▸ Submodule.mem_top)
  obtain ⟨p₀, hp₀P, hp₀_ne⟩ := (Submodule.ne_bot_iff P.toSubmodule).mp
    (mt (LieSubmodule.toSubmodule_eq_bot P).mp hP_ne_bot)
  let y : A := ((p₀ : W_Z) : N); have hyN : y ∈ N := ((p₀ : W_Z) : N).2
  have hy_not_I : y ∉ I := by
    rintro ⟨⟨m', hm'⟩, hm'_ker, hm'_eq⟩
    have hm'_p₀ : (⟨m', hm'⟩ : N) = (p₀ : N) := Subtype.ext hm'_eq
    have hp₀_IZ : p₀ ∈ I_Z := by change (p₀ : N) ∈ LinearMap.ker ψ_lin; rwa [← hm'_p₀]
    exact hp₀_ne (Submodule.disjoint_def.mp (LieSubmodule.isCompl_toSubmodule.mpr hP).disjoint
      p₀ hp₀_IZ hp₀P)
  have hdisj_Iy : Disjoint I.toSubmodule (K ∙ y) := disjoint_span_singleton_of_not_mem hy_not_I
  have hsup_Iy : I.toSubmodule ⊔ (K ∙ y) = N.toSubmodule := by
    have hle := sup_le hI_le_N ((Submodule.span_singleton_le_iff_mem y N.toSubmodule).mpr hyN)
    have hr := Submodule.finrank_sup_add_finrank_inf_eq I.toSubmodule (K ∙ y)
    rw [hdisj_Iy.eq_bot, finrank_bot, add_zero,
      finrank_span_singleton (fun h0 : y = 0 ↦ hy_not_I (h0 ▸ I.zero_mem))] at hr
    exact Submodule.eq_of_le_of_finrank_eq hle (hr.trans hfinrank_I)
  have hyS : ∀ s ∈ S, ⁅y, s⁆ = 0 := fun s hs ↦ by
    have hqI : ⁅(⟨s, hs⟩ : S), p₀⁆ ∈ I_Z := by
      obtain ⟨⟨m', hm'⟩, hm'_ker, hm'_eq⟩ :=
        hnil_le_I (hlie_N (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top s) hyN))
      have hm'_eq' : (⟨m', hm'⟩ : N) = ((⁅(⟨s, hs⟩ : S), p₀⁆ : W_Z) : N) := Subtype.ext hm'_eq
      change ((⁅(⟨s, hs⟩ : S), p₀⁆ : W_Z) : N) ∈ LinearMap.ker ψ_lin; rwa [← hm'_eq']
    have hq0 : ⁅(⟨s, hs⟩ : S), p₀⁆ = 0 := Submodule.disjoint_def.mp
      (LieSubmodule.isCompl_toSubmodule.mpr hP).disjoint _ hqI (P.lie_mem hp₀P)
    rw [← lie_skew y s, show ⁅s, y⁆ = 0 from congrArg (fun w : W_Z ↦ ((w : N) : A)) hq0, neg_zero]
  exact ⟨I, y, hnil_le_I, hI_le_N, hfinrank_I, hyN, hy_not_I, hdisj_Iy, hsup_Iy, hyS⟩

private theorem hasCentralRadical_prod_field {K S : Type*} [Field K] [LieRing S] [LieAlgebra K S]
    [LieAlgebra.HasCentralRadical K S] : LieAlgebra.HasCentralRadical K (S × K) := by
  refine LieAlgebra.hasCentralRadical_of_radical_le K (S × K) (sSup_le fun J hJ ↦ ?_)
  let _ : LieAlgebra.IsSolvable J := hJ
  let fstHom : S × K →ₗ⁅K⁆ S :=
    { toFun := Prod.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_lie' := rfl }
  have hJ_le : J.map fstHom ≤ LieAlgebra.center K S := by
    rw [← LieAlgebra.radical_eq_center]
    exact le_sSup (LieIdeal.isSolvable_map fstHom J fun s ↦ ⟨(s, 0), rfl⟩)
  intro p hp; rw [LieModule.mem_maxTrivSubmodule]; intro q
  have hp1 : p.1 ∈ LieAlgebra.center K S := hJ_le (LieIdeal.mem_map (f := fstHom) hp)
  exact Prod.ext ((LieModule.mem_maxTrivSubmodule K S S p.1).mp hp1 q.1)
    (by simp [Ring.lie_def, mul_comm])

private theorem center_fst_of_equiv_prod {K S S' : Type*} [CommRing K] [LieRing S] [LieAlgebra K S]
    [LieRing S'] [LieAlgebra K S'] (e : (S × K) ≃ₗ⁅K⁆ S') {s : S} {c : K}
    (h : e (s, c) ∈ LieAlgebra.center K S') : s ∈ LieAlgebra.center K S := by
  rw [LieModule.mem_maxTrivSubmodule]; intro t
  have h0 := (LieModule.mem_maxTrivSubmodule K S' S' (e (s, c))).mp h (e (t, 0))
  rw [← e.map_lie] at h0; exact congrArg Prod.fst (e.injective (h0.trans (map_zero e).symm))

private theorem isNilpotent_ad_of_injective_lieHom {K A B : Type*} [CommRing K]
    [LieRing A] [LieAlgebra K A] [LieRing B] [LieAlgebra K B]
    (ι : A →ₗ⁅K⁆ B) (hι : Function.Injective ι) {v : A}
    (hv : IsNilpotent (LieAlgebra.ad K B (ι v))) : IsNilpotent (LieAlgebra.ad K A v) := by
  obtain ⟨k, hk⟩ := hv; refine ⟨k, LinearMap.ext fun z ↦ hι ?_⟩
  rw [LinearMap.zero_apply, map_zero]
  have hpow : ∀ m : ℕ, ∀ w : A,
      ι ((LieAlgebra.ad K A v ^ m) w) = (LieAlgebra.ad K B (ι v) ^ m) (ι w) := fun m ↦ by
    induction m with
    | zero => exact fun _ ↦ rfl
    | succ m ih => intro w; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        LieAlgebra.ad_apply, ι.map_lie, ih w, LieAlgebra.ad_apply]
  rw [hpow k z, hk, LinearMap.zero_apply]

private def pairDerivHom {K H : Type*} [Field K] [LieRing H] [LieAlgebra K H]
    (dnH dsH : LieDerivation K H H) (hlie : ⁅dnH, dsH⁆ = 0) :
    (K × K) →ₗ⁅K⁆ LieDerivation K H H where
  toFun p := p.1 • dnH + p.2 • dsH
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' c p := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul,
    RingHom.id_apply, smul_add]
  map_lie' {p q} := by
    have hlie' : ⁅dsH, dnH⁆ = 0 := by rw [← lie_skew dsH dnH, hlie, neg_zero]
    have hpq : ⁅p, q⁆ = (0 : K × K) :=
      Prod.ext (by simp [Ring.lie_def, mul_comm]) (by simp [Ring.lie_def, mul_comm])
    rw [hpq]; simp only [Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero, add_lie, lie_add,
      smul_lie, lie_smul, lie_self, hlie, hlie', smul_zero]

@[simp] private theorem pairDerivHom_apply {K H : Type*} [Field K] [LieRing H] [LieAlgebra K H]
    (dnH dsH : LieDerivation K H H) (hlie : ⁅dnH, dsH⁆ = 0) (p : K × K) (x : H) :
    pairDerivHom dnH dsH hlie p x = p.1 • dnH x + p.2 • dsH x := rfl

private theorem elementary_expansion_step {K : Type u} {A : Type (max u v)}
    [Field K] [CharZero K] [LieRing A] [LieAlgebra K A] [FiniteDimensional K A]
    (N : LieIdeal K A) [LieAlgebra.IsSolvable N] (hN_gt : TauCeti.LieAlgebra.nilradical K A < N)
    (S : LieSubalgebra K A) (hCompl : IsCompl N.toSubmodule S.toSubmodule)
    [LieAlgebra.HasCentralRadical K S]
    (hZ_ss : ∀ z ∈ LieAlgebra.center K S, (LieModule.toEnd K S N z).IsSemisimple) :
    ∃ (A' : Type (max u v)) (_ : LieRing A') (_ : LieAlgebra K A') (_ : FiniteDimensional K A')
      (ι : A →ₗ⁅K⁆ A') (N' : LieIdeal K A') (S' : LieSubalgebra K A') (x' : A'),
      Function.Injective ι ∧ LieAlgebra.IsSolvable N' ∧
      TauCeti.LieAlgebra.nilradical K A' ≤ N' ∧ Module.finrank K N' = Module.finrank K N ∧
      IsCompl N'.toSubmodule S'.toSubmodule ∧ LieAlgebra.HasCentralRadical K S' ∧
      (∀ z' ∈ LieAlgebra.center K S', (LieModule.toEnd K S' N' z').IsSemisimple) ∧
      (TauCeti.LieAlgebra.nilradical K A').toSubmodule =
        (TauCeti.LieAlgebra.nilradical K A).toSubmodule.map ι.toLinearMap ⊔ (K ∙ x') ∧
      x' ∉ (TauCeti.LieAlgebra.nilradical K A).toSubmodule.map ι.toLinearMap ∧
      (∀ u : A, ⁅x', ι u⁆ ∈
        (TauCeti.LieAlgebra.nilradical K A).toSubmodule.map ι.toLinearMap) ∧
      LinearMap.range ι.toLinearMap ⊔
        (TauCeti.LieAlgebra.nilradical K A').toSubmodule = ⊤ := by
  obtain ⟨I, y, hnil_le_I, hI_le_N, hfinrank_I, hyN, hy_not_I, hdisj_Iy, hsup_Iy, hyS⟩ :=
    exists_codim_one_ideal_and_centralizer_elem N hN_gt S hZ_ss
  have hN_rad : N ≤ LieAlgebra.radical K A := le_sSup ‹LieAlgebra.IsSolvable N›
  have hdisj_IS : Disjoint I.toSubmodule S.toSubmodule := hCompl.disjoint.mono_left hI_le_N
  let H : LieSubalgebra K A := lieSubalgebraOfSup I.toSubmodule S (fun _ _ _ hy₂ ↦ I.lie_mem hy₂)
    (fun x hx s _ ↦ by rw [← lie_skew x s]; exact I.neg_mem (I.lie_mem hx))
  have hCompl_Hy : IsCompl H.toSubmodule (K ∙ y) := by
    refine ⟨Submodule.disjoint_def.mpr fun x hxH hxy ↦ ?_, codisjoint_iff.mpr ?_⟩
    · obtain ⟨i, hi, s, hs, hsum⟩ := Submodule.mem_sup.mp hxH
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxy
      have hs0 : s = 0 := Submodule.disjoint_def.mp hCompl.disjoint s
        ((eq_sub_of_add_eq' hsum).symm ▸ N.sub_mem (N.smul_mem c hyN) (hI_le_N hi)) hs
      rw [hs0, add_zero] at hsum
      exact Submodule.disjoint_def.mp hdisj_Iy (c • y) (hsum ▸ hi)
        (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self y))
    · change (I.toSubmodule ⊔ S.toSubmodule) ⊔ (K ∙ y) = ⊤
      rw [sup_right_comm, hsup_Iy]; exact hCompl.sup_eq_top
  let D : LieDerivation K A A := LieDerivation.ad K A y
  let dn : LieDerivation K A A := D.nilpotentPart; let ds : LieDerivation K A A := D.semisimplePart
  have hdn_plus_ds : ∀ x : A, dn x + ds x = ⁅y, x⁆ := fun x ↦ by
    rw [← LieDerivation.add_apply, LieDerivation.nilpotentPart_add_semisimplePart]; simp [D]
  have hcomm_dns : Commute dn.toLinearMap ds.toLinearMap :=
    LieDerivation.commute_nilpotentPart_semisimplePart D
  have hdn_S : ∀ s ∈ S, dn s = 0 := fun s hs ↦ LinearMap.mem_ker.mp <|
    ker_le_ker_lieDerivation_nilpotentPart D <| LinearMap.mem_ker.mpr <| by simpa [D] using hyS s hs
  have hds_S : ∀ s ∈ S, ds s = 0 := fun s hs ↦ LinearMap.mem_ker.mp <|
    ker_le_ker_lieDerivation_semisimplePart D <| LinearMap.mem_ker.mpr <| by
      simpa [D] using hyS s hs
  have hdn_N : ∀ x ∈ N, dn x ∈ TauCeti.LieAlgebra.nilradical K A := fun _ hx ↦
    dn.apply_mem_nilradical_of_mem_radical (hN_rad hx)
  have hds_N : ∀ x ∈ N, ds x ∈ TauCeti.LieAlgebra.nilradical K A := fun _ hx ↦
    ds.apply_mem_nilradical_of_mem_radical (hN_rad hx)
  have hdn_H : ∀ x ∈ H, dn x ∈ TauCeti.LieAlgebra.nilradical K A := fun x hx ↦ by
    obtain ⟨i, hi, s, hs, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, hdn_S s hs, add_zero]; exact hdn_N i (hI_le_N hi)
  have hds_H : ∀ x ∈ H, ds x ∈ TauCeti.LieAlgebra.nilradical K A := fun x hx ↦ by
    obtain ⟨i, hi, s, hs, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, hds_S s hs, add_zero]; exact hds_N i (hI_le_N hi)
  have hnil_le_H : (TauCeti.LieAlgebra.nilradical K A).toSubmodule ≤ H.toSubmodule :=
    le_trans (show (TauCeti.LieAlgebra.nilradical K A).toSubmodule ≤ I.toSubmodule from hnil_le_I)
      le_sup_left
  let dnH : LieDerivation K H H :=
    { toLinearMap := dn.toLinearMap.restrict fun x hx ↦ hnil_le_H (hdn_H x hx)
      leibniz' := fun a b ↦ Subtype.ext (dn.leibniz' a.1 b.1) }
  let dsH : LieDerivation K H H :=
    { toLinearMap := ds.toLinearMap.restrict fun x hx ↦ hnil_le_H (hds_H x hx)
      leibniz' := fun a b ↦ Subtype.ext (ds.leibniz' a.1 b.1) }
  have hdnH_coe : ∀ h : H, (dnH h : A) = dn (h : A) := fun _ ↦ rfl
  have hdsH_coe : ∀ h : H, (dsH h : A) = ds (h : A) := fun _ ↦ rfl
  have hlie_dnH_dsH : ⁅dnH, dsH⁆ = 0 := LieDerivation.ext fun x ↦
    Subtype.ext (sub_eq_zero.mpr (DFunLike.congr_fun hcomm_dns.eq x.1))
  let ψ := pairDerivHom dnH dsH hlie_dnH_dsH
  let x' : ↥H ⋊⁅ψ⁆ (K × K) := LieAlgebra.SemiDirectSum.inr ψ (1, 0)
  let z' : ↥H ⋊⁅ψ⁆ (K × K) := LieAlgebra.SemiDirectSum.inr ψ (0, 1)
  have hy_ne : y ≠ 0 := fun h0 ↦ hy_not_I (h0 ▸ I.zero_mem)
  let ey : K ≃ₗ[K] ↥(K ∙ y) := LinearEquiv.ofBijective
    ((LinearMap.toSpanSingleton K A y).codRestrict (K ∙ y)
      fun c ↦ Submodule.smul_mem _ c (Submodule.mem_span_singleton_self y))
    ⟨fun _ _ hc ↦ smul_left_injective K hy_ne (congrArg Subtype.val hc),
      fun ⟨_, hw⟩ ↦ let ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw; ⟨c, Subtype.ext hc⟩⟩
  let eHy := (Submodule.prodEquivOfIsCompl H.toSubmodule (K ∙ y) hCompl_Hy).symm
  let πH : A →ₗ[K] H := (LinearMap.fst K H ↥(K ∙ y)).comp eHy.toLinearMap
  let πy : A →ₗ[K] K := ey.symm.toLinearMap.comp ((LinearMap.snd K H ↥(K ∙ y)).comp eHy.toLinearMap)
  have hdecomp : ∀ u : A, (πH u : A) + πy u • y = u := fun u ↦
    (congrArg ((πH u : A) + ·) (congrArg Subtype.val (ey.apply_symm_apply _))).trans
      ((Submodule.prodEquivOfIsCompl H.toSubmodule (K ∙ y) hCompl_Hy).apply_symm_apply u)
  have hπ_of_sum : ∀ (h : H) (c : K), πH ((h : A) + c • y) = h ∧ πy ((h : A) + c • y) = c := by
    intro h c
    have heq := (Submodule.prodEquivOfIsCompl H.toSubmodule (K ∙ y) hCompl_Hy).symm_apply_apply
      (h, ey c)
    have h2 : (eHy ((h : A) + c • y)).2 = ey c := congrArg Prod.snd heq
    exact ⟨congrArg Prod.fst heq, by
      change ey.symm (eHy ((h : A) + c • y)).2 = c; rw [h2, ey.symm_apply_apply]⟩
  let ι : A →ₗ⁅K⁆ (↥H ⋊⁅ψ⁆ (K × K)) :=
    { toFun := fun u ↦ ⟨πH u, (πy u, πy u)⟩
      map_add' := fun _ _ ↦ LieAlgebra.SemiDirectSum.ext (by simp) (by ext <;> simp)
      map_smul' := fun _ _ ↦ LieAlgebra.SemiDirectSum.ext (by simp) (by ext <;> simp)
      map_lie' := fun {u₁ u₂} ↦ by
        let wH : H := ⁅πH u₁, πH u₂⁆ + πy u₁ • (dnH (πH u₂) + dsH (πH u₂)) -
          πy u₂ • (dnH (πH u₁) + dsH (πH u₁))
        have hlie_eq : ⁅u₁, u₂⁆ = (wH : A) + (0 : K) • y := by
          rw [← hdecomp u₁, ← hdecomp u₂]
          simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_smul, add_zero]
          rw [← lie_skew (πH u₁ : A) y, smul_neg]
          have hcast : (wH : A) = ⁅(πH u₁ : A), (πH u₂ : A)⁆ +
              πy u₁ • (dn (πH u₂ : A) + ds (πH u₂ : A)) -
              πy u₂ • (dn (πH u₁ : A) + ds (πH u₁ : A)) := rfl
          rw [hcast, hdn_plus_ds (πH u₁ : A), hdn_plus_ds (πH u₂ : A)]; abel
        obtain ⟨hπH_lie, hπy_lie⟩ := hπ_of_sum wH 0; rw [← hlie_eq] at hπH_lie hπy_lie
        refine LieAlgebra.SemiDirectSum.ext ?_ (Prod.ext ?_ ?_)
        · rw [sds_lie_left]; change πH ⁅u₁, u₂⁆ = _; rw [hπH_lie]; simp [wH, ψ, smul_add]
        · change πy ⁅u₁, u₂⁆ = ⁅πy u₁, πy u₂⁆; rw [hπy_lie, Ring.lie_def, mul_comm, sub_self]
        · change πy ⁅u₁, u₂⁆ = ⁅πy u₁, πy u₂⁆; rw [hπy_lie, Ring.lie_def, mul_comm, sub_self] }
  have hι_inj : Function.Injective ι := fun u₁ u₂ hu ↦ by
    have h1 : πH u₁ = πH u₂ := congrArg LieAlgebra.SemiDirectSum.left hu
    have h2 : πy u₁ = πy u₂ := congrArg (fun z : ↥H ⋊⁅ψ⁆ (K × K) ↦ z.right.1) hu
    rw [← hdecomp u₁, ← hdecomp u₂, h1, h2]
  have hι_H : ∀ h : H, ι (h : A) = LieAlgebra.SemiDirectSum.inl ψ h := fun h ↦ by
    obtain ⟨h1, h2⟩ := hπ_of_sum h 0; rw [zero_smul, add_zero] at h1 h2
    exact LieAlgebra.SemiDirectSum.ext h1 (Prod.ext h2 h2)
  have hι_y : ι y = x' + z' := by
    obtain ⟨h1, h2⟩ := hπ_of_sum 0 1; rw [ZeroMemClass.coe_zero, zero_add, one_smul] at h1 h2
    exact LieAlgebra.SemiDirectSum.ext (by simp [ι, x', z', h1]) (by ext <;> simp [ι, x', z', h2])
  let N' : LieIdeal K (↥H ⋊⁅ψ⁆ (K × K)) :=
    { carrier := { u | (u.left : A) ∈ I ∧ u.right.2 = 0 }
      add_mem' := fun {_ _} hu₁ hu₂ ↦ ⟨I.add_mem hu₁.1 hu₂.1, by simp [hu₁.2, hu₂.2]⟩
      zero_mem' := ⟨I.zero_mem, by simp⟩
      smul_mem' := fun c {_} hu ↦ ⟨I.smul_mem c hu.1, by simp [hu.2]⟩
      lie_mem := fun {v u} hu ↦ by
        refine ⟨?_, ?_⟩
        · rw [sds_lie_left]; change ⁅(v.left : A), (u.left : A)⁆ +
            (v.right.1 • dn (u.left : A) + v.right.2 • ds (u.left : A)) -
            (u.right.1 • dn (v.left : A) + u.right.2 • ds (v.left : A)) ∈ I
          rw [hu.2, zero_smul, add_zero]
          exact sub_mem (add_mem (I.lie_mem hu.1)
            (add_mem (I.smul_mem _ (hnil_le_I (hdn_N _ (hI_le_N hu.1))))
              (I.smul_mem _ (hnil_le_I (hds_N _ (hI_le_N hu.1))))))
            (I.smul_mem _ (hnil_le_I (hdn_H _ v.left.2)))
        · rw [sds_lie_right]; change ⁅v.right.2, u.right.2⁆ = 0
          rw [Ring.lie_def, mul_comm, sub_self] }
  let eN'_lin : ↥N' ≃ₗ[K] ↥I.toSubmodule × K :=
    { toFun := fun u ↦ (⟨(u.1.left : A), u.2.1⟩, u.1.right.1)
      invFun := fun p ↦ ⟨⟨⟨(p.1 : A), Submodule.mem_sup_left p.1.2⟩, (p.2, 0)⟩, ⟨p.1.2, rfl⟩⟩
      left_inv := fun u ↦ Subtype.ext (LieAlgebra.SemiDirectSum.ext rfl (Prod.ext rfl u.2.2.symm))
      right_inv := fun _ ↦ Prod.ext rfl rfl
      map_add' := fun _ _ ↦ Prod.ext (Subtype.ext (by simp)) (by simp)
      map_smul' := fun _ _ ↦ Prod.ext (Subtype.ext (by simp)) (by simp) }
  have hfinrank_N' : Module.finrank K N' = Module.finrank K N := by
    rw [eN'_lin.finrank_eq, Module.finrank_prod, Module.finrank_self]; exact hfinrank_I
  have hN'_solv : LieAlgebra.IsSolvable N' := by
    have : LieAlgebra.IsSolvable I := LieAlgebra.le_solvable_ideal_solvable hI_le_N inferInstance
    let projN' : ↥N' →ₗ⁅K⁆ K :=
      { toFun := fun u ↦ u.1.right.1, map_add' := fun _ _ ↦ by simp,
        map_smul' := fun _ _ ↦ by simp, map_lie' := by intro _ _; simp }
    let kerToI : projN'.ker →ₗ⁅K⁆ ↥I :=
      { toFun := fun u ↦ ⟨(u.1.1.left : A), u.1.2.1⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp), map_smul' := fun _ _ ↦ Subtype.ext (by simp)
        map_lie' := fun {u₁ u₂} ↦ Subtype.ext <| by
          have hψ₁ : ψ u₁.1.1.right = 0 := by
            rw [(Prod.ext u₁.2 u₁.1.2.2 : u₁.1.1.right = 0), map_zero]
          have hψ₂ : ψ u₂.1.1.right = 0 := by
            rw [(Prod.ext u₂.2 u₂.1.2.2 : u₂.1.1.right = 0), map_zero]
          change (⁅u₁.1.1, u₂.1.1⁆ : ↥H ⋊⁅ψ⁆ (K × K)).left.1 = _
          rw [sds_lie_left, hψ₁, hψ₂]; simp }
    have hker_inj : Function.Injective kerToI := fun u₁ u₂ hu ↦ Subtype.ext <| Subtype.ext <|
      LieAlgebra.SemiDirectSum.ext (Subtype.ext (congrArg (fun x : ↥I ↦ (x : A)) hu))
        (Prod.ext (u₁.2.trans u₂.2.symm) (u₁.1.2.2.trans u₂.1.2.2.symm))
    have : LieAlgebra.IsSolvable projN'.ker := hker_inj.lieAlgebra_isSolvable
    have : IsLieAbelian K := isMulCommutative_iff_isLieAbelian.mp inferInstance
    exact LieAlgebra.isSolvable_of_isSolvable_ker (f := projN') inferInstance inferInstance
  let eS' : (↥S × K) →ₗ⁅K⁆ (↥H ⋊⁅ψ⁆ (K × K)) :=
    { toFun := fun p ↦ ⟨⟨(p.1 : A), Submodule.mem_sup_right p.1.2⟩, (0, p.2)⟩
      map_add' := fun _ _ ↦ LieAlgebra.SemiDirectSum.ext (Subtype.ext (by simp)) (by ext <;> simp)
      map_smul' := fun _ _ ↦ LieAlgebra.SemiDirectSum.ext (Subtype.ext (by simp)) (by ext <;> simp)
      map_lie' := fun {p₁ p₂} ↦ LieAlgebra.SemiDirectSum.ext
        (Subtype.ext (by
          rw [sds_lie_left]; simp [ψ, hdsH_coe, hds_S _ p₁.1.2, hds_S _ p₂.1.2]))
        (Prod.ext (by simp [Ring.lie_def]) (by rw [sds_lie_right]; rfl)) }
  let S' : LieSubalgebra K (↥H ⋊⁅ψ⁆ (K × K)) := eS'.range
  have hmem_S' : ∀ u : ↥H ⋊⁅ψ⁆ (K × K), u ∈ S' ↔ (u.left : A) ∈ S ∧ u.right.1 = 0 := fun u ↦
    ⟨fun ⟨p, hp⟩ ↦ hp ▸ ⟨p.1.2, rfl⟩, fun ⟨huS, hur1⟩ ↦
      ⟨(⟨(u.left : A), huS⟩, u.right.2),
        LieAlgebra.SemiDirectSum.ext rfl (Prod.ext hur1.symm rfl)⟩⟩
  let equivS' : (↥S × K) ≃ₗ⁅K⁆ ↥S' :=
    { toFun := fun p ↦ ⟨eS' p, ⟨p, rfl⟩⟩
      invFun := fun u ↦ (⟨(u.1.left : A), ((hmem_S' u.1).mp u.2).1⟩, u.1.right.2)
      left_inv := fun _ ↦ Prod.ext rfl rfl
      right_inv := fun u ↦ Subtype.ext <| LieAlgebra.SemiDirectSum.ext rfl <|
        Prod.ext ((hmem_S' u.1).mp u.2).2.symm rfl
      map_add' := fun p₁ p₂ ↦ Subtype.ext (map_add eS' p₁ p₂)
      map_smul' := fun c p ↦ Subtype.ext (map_smul eS' c p)
      map_lie' := fun {p₁ p₂} ↦ Subtype.ext (eS'.map_lie p₁ p₂) }
  have hCompl_N'S' : IsCompl N'.toSubmodule S'.toSubmodule := by
    refine ⟨Submodule.disjoint_def.mpr fun u huN' huS' ↦ ?_, codisjoint_iff.mpr ?_⟩
    · obtain ⟨huS, hur1⟩ := (hmem_S' u).mp huS'
      exact LieAlgebra.SemiDirectSum.ext
        (Subtype.ext (Submodule.disjoint_def.mp hdisj_IS (u.left : A) huN'.1 huS))
        (Prod.ext hur1 huN'.2)
    · rw [eq_top_iff]; intro u _; obtain ⟨i, hi, s, hs, his⟩ := Submodule.mem_sup.mp u.left.2
      let uN : ↥H ⋊⁅ψ⁆ (K × K) := ⟨⟨i, Submodule.mem_sup_left hi⟩, (u.right.1, 0)⟩
      let uS : ↥H ⋊⁅ψ⁆ (K × K) := ⟨⟨s, Submodule.mem_sup_right hs⟩, (0, u.right.2)⟩
      have hu_sum : uN + uS = u := LieAlgebra.SemiDirectSum.ext
        (Subtype.ext (by simpa [uN, uS] using his)) (by ext <;> simp [uN, uS])
      exact hu_sum ▸ Submodule.add_mem_sup ⟨hi, rfl⟩ ((hmem_S' uS).mpr ⟨hs, rfl⟩)
  have hRed_prod : LieAlgebra.HasCentralRadical K (↥S × K) := hasCentralRadical_prod_field
  have hRed_S' : LieAlgebra.HasCentralRadical K S' := by
    refine LieAlgebra.hasCentralRadical_of_radical_le K S' (sSup_le fun J hJ ↦ ?_)
    let _ : LieAlgebra.IsSolvable J := hJ
    have hpre : J.comap equivS'.toLieHom ≤ LieAlgebra.center K (↥S × K) := by
      rw [← LieAlgebra.radical_eq_center]
      exact le_sSup (equivS'.toLieHom.lieIdealComap_injective J equivS'.injective
        |>.lieAlgebra_isSolvable)
    intro w hw; obtain ⟨p, rfl⟩ := equivS'.surjective w
    rw [LieModule.mem_maxTrivSubmodule]; intro q; obtain ⟨q₀, rfl⟩ := equivS'.surjective q
    change ⁅equivS' q₀, equivS' p⁆ = 0
    rw [← equivS'.map_lie, (LieModule.mem_maxTrivSubmodule K (↥S × K) (↥S × K) p).mp (hpre hw) q₀,
      map_zero]
  have hZ'_ss : ∀ z₀ ∈ LieAlgebra.center K S', (LieModule.toEnd K S' N' z₀).IsSemisimple := by
    intro z₀ hz₀; obtain ⟨⟨s₀, b₀⟩, rfl⟩ := equivS'.surjective z₀
    have hs₀_cent : s₀ ∈ LieAlgebra.center K S := center_fst_of_equiv_prod equivS' hz₀
    let z₁ : S' := equivS' (s₀, 0); let z₂ : S' := equivS' (0, 1)
    have hz₀_decomp : equivS' (s₀, b₀) = z₁ + b₀ • z₂ :=
      equivS'.symm.injective (by simp [z₁, z₂])
    let T₁ : Module.End K N' := LieModule.toEnd K S' N' z₁
    let T₂ : Module.End K N' := LieModule.toEnd K S' N' z₂
    have hT₁₂_comm : Commute T₁ (b₀ • T₂) := Commute.smul_right (sub_eq_zero.mp <| by
      rw [← Ring.lie_def, ← (LieModule.toEnd K S' N').map_lie]
      have hp0 : ⁅(s₀, (0 : K)), ((0 : S), (1 : K))⁆ = 0 :=
        Prod.ext (lie_zero s₀) (by simp [Ring.lie_def])
      have hz₁₂ : ⁅z₁, z₂⁆ = 0 := by
        change ⁅equivS' (s₀, 0), equivS' (0, 1)⁆ = 0; rw [← equivS'.map_lie, hp0, map_zero]
      rw [hz₁₂, map_zero]) b₀
    have hI_in_N_inv : (I.toSubmodule.comap N.toSubmodule.subtype) ∈
        (LieModule.toEnd K S N s₀).invtSubmodule := by
      rw [Module.End.mem_invtSubmodule]; intro m hm; exact I.lie_mem hm
    let f₁_I : Module.End K ↥I.toSubmodule :=
      { toFun := fun i ↦ ⟨⁅(s₀ : A), (i : A)⁆, I.lie_mem i.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (lie_add (s₀ : A) _ _)
        map_smul' := fun c _ ↦ Subtype.ext (lie_smul c (s₀ : A) _) }
    have hf₁_ss : f₁_I.IsSemisimple := by
      let eI : ↥(I.toSubmodule.comap N.toSubmodule.subtype) ≃ₗ[K] ↥I.toSubmodule :=
        { toFun := fun m ↦ ⟨(m.1 : A), m.2⟩, invFun := fun i ↦ ⟨⟨(i : A), hI_le_N i.2⟩, i.2⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact (eI.isSemisimple_iff ((LieModule.toEnd K S N s₀).restrict hI_in_N_inv) f₁_I
        (LinearMap.ext fun _ ↦ rfl)).mp ((hZ_ss s₀ hs₀_cent).restrict hI_in_N_inv)
    have hT₁_ss : T₁.IsSemisimple := by
      refine (eN'_lin.isSemisimple_iff T₁ (f₁_I.prodMap 0) (LinearMap.ext fun u ↦
          Prod.ext (Subtype.ext ?_) ?_)).mpr
        (hf₁_ss.prodMap Module.End.isSemisimple_zero)
      · change ⁅eS' (s₀, 0), u.1⁆.left.1 = ⁅(s₀ : A), (u.1.left : A)⁆
        rw [sds_lie_left]; simp [eS', ψ, hdnH_coe, hdsH_coe, hdn_S _ s₀.2, hds_S _ s₀.2]
      · change ⁅eS' (s₀, 0), u.1⁆.right.1 = 0; rw [sds_lie_right]; simp [eS', Ring.lie_def]
    have hI_ds_inv : I.toSubmodule ∈ Module.End.invtSubmodule ds.toLinearMap := by
      rw [Module.End.mem_invtSubmodule]; intro m hm; exact hnil_le_I (hds_N m (hI_le_N hm))
    have hds_ss : Module.End.IsSemisimple ds.toLinearMap :=
      LieDerivation.isSemisimple_semisimplePart D
    have hT₂_ss : T₂.IsSemisimple := by
      refine (eN'_lin.isSemisimple_iff T₂ ((ds.toLinearMap.restrict hI_ds_inv).prodMap 0)
          (LinearMap.ext fun u ↦ Prod.ext (Subtype.ext ?_) ?_)).mpr
        ((hds_ss.restrict hI_ds_inv).prodMap Module.End.isSemisimple_zero)
      · change ⁅eS' (0, 1), u.1⁆.left.1 = ds (u.1.left : A)
        rw [sds_lie_left]; simp [eS', ψ, hdnH_coe, hdsH_coe]
      · change ⁅eS' (0, 1), u.1⁆.right.1 = 0; rw [sds_lie_right]; simp [eS', Ring.lie_def]
    change (LieModule.toEnd K S' N' (equivS' (s₀, b₀))).IsSemisimple
    rw [hz₀_decomp, map_add, map_smul]
    exact Module.End.IsSemisimple.add_of_commute hT₁₂_comm hT₁_ss
      (Module.End.IsSemisimple_smul b₀ hT₂_ss)
  let M₀_sub : Submodule K (↥H ⋊⁅ψ⁆ (K × K)) :=
    (TauCeti.LieAlgebra.nilradical K A).toSubmodule.map ι.toLinearMap
  have hmem_M₀ : ∀ u : ↥H ⋊⁅ψ⁆ (K × K), u ∈ M₀_sub ↔
      (u.left : A) ∈ TauCeti.LieAlgebra.nilradical K A ∧ u.right = (0, 0) := fun u ↦
    ⟨fun ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ (show (ι ((⟨w, hnil_le_H hw⟩ : H) : A)).left.1 ∈ _ ∧
        (ι ((⟨w, hnil_le_H hw⟩ : H) : A)).right = (0, 0) by rw [hι_H]; exact ⟨hw, rfl⟩),
      fun ⟨hu_nil, hur⟩ ↦ ⟨(u.left : A), hu_nil, by
        change ι ((u.left : H) : A) = u; rw [hι_H]
        exact LieAlgebra.SemiDirectSum.ext rfl hur.symm⟩⟩
  let M₀_ideal : LieIdeal K (↥H ⋊⁅ψ⁆ (K × K)) :=
    { carrier := { u | (u.left : A) ∈ TauCeti.LieAlgebra.nilradical K A ∧ u.right = (0, 0) }
      add_mem' := fun {_ _} hu₁ hu₂ ↦
        ⟨(TauCeti.LieAlgebra.nilradical K A).add_mem hu₁.1 hu₂.1, by simp [hu₁.2, hu₂.2]⟩
      zero_mem' := ⟨(TauCeti.LieAlgebra.nilradical K A).zero_mem, by rw [sds_zero_right]; rfl⟩
      smul_mem' := fun c {_} hu ↦
        ⟨(TauCeti.LieAlgebra.nilradical K A).smul_mem c hu.1, by simp [hu.2]⟩
      lie_mem := fun {v u} hu ↦ by
        refine ⟨?_, ?_⟩
        · rw [sds_lie_left]; change ⁅(v.left : A), (u.left : A)⁆ +
            (v.right.1 • dn (u.left : A) + v.right.2 • ds (u.left : A)) -
            (u.right.1 • dn (v.left : A) + u.right.2 • ds (v.left : A)) ∈
            TauCeti.LieAlgebra.nilradical K A
          rw [hu.2]; simp only [zero_smul, add_zero, sub_zero]
          exact add_mem ((TauCeti.LieAlgebra.nilradical K A).lie_mem hu.1)
            (add_mem ((TauCeti.LieAlgebra.nilradical K A).smul_mem _
                (dn.apply_mem_nilradical_of_mem_nilradical hu.1))
              ((TauCeti.LieAlgebra.nilradical K A).smul_mem _
                (ds.apply_mem_nilradical_of_mem_nilradical hu.1)))
        · rw [sds_lie_right, hu.2]; exact lie_zero v.right }
  have hM₀_toSub : M₀_ideal.toSubmodule = M₀_sub := Submodule.ext fun u ↦ (hmem_M₀ u).symm
  have hM₀_le_nil : M₀_ideal ≤ TauCeti.LieAlgebra.nilradical K (↥H ⋊⁅ψ⁆ (K × K)) := by
    let fM₀ : ↥(TauCeti.LieAlgebra.nilradical K A) →ₗ⁅K⁆ M₀_ideal :=
      { toFun := fun n ↦ ⟨⟨⟨(n : A), hnil_le_H n.2⟩, 0⟩, ⟨n.2, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (LieAlgebra.SemiDirectSum.ext (Subtype.ext rfl) (by simp))
        map_smul' := fun _ _ ↦ Subtype.ext
          (LieAlgebra.SemiDirectSum.ext (Subtype.ext rfl) (by simp))
        map_lie' := fun {_ _} ↦ Subtype.ext (LieAlgebra.SemiDirectSum.ext
          (Subtype.ext (by simp [ψ]))
          (by change (0 : K × K) = ⁅(0 : K × K), (0 : K × K)⁆; exact (lie_zero _).symm)) }
    have hfM₀_surj : Function.Surjective fM₀ := fun u ↦
      ⟨⟨(u.1.left : A), u.2.1⟩, Subtype.ext (LieAlgebra.SemiDirectSum.ext rfl u.2.2.symm)⟩
    exact LieIdeal.le_nilradical K _ M₀_ideal hfM₀_surj.lieAlgebra_isNilpotent
  have hx'_mem_nil : x' ∈ TauCeti.LieAlgebra.nilradical K (↥H ⋊⁅ψ⁆ (K × K)) := by
    have hN'_le_rad : N' ≤ LieAlgebra.radical K (↥H ⋊⁅ψ⁆ (K × K)) := le_sSup hN'_solv
    obtain ⟨k, hk⟩ : IsNilpotent dn.toLinearMap := LieDerivation.isNilpotent_nilpotentPart D
    refine TauCeti.LieAlgebra.mem_nilradical_of_mem_radical_of_isNilpotent_ad
      (hN'_le_rad ⟨I.zero_mem, rfl⟩) ⟨k + 1, LinearMap.ext fun v ↦ ?_⟩
    have hpow : ∀ m : ℕ, ∀ h : H, ((dnH.toLinearMap ^ m) h : A) = (dn.toLinearMap ^ m) (h : A) := by
      intro m; induction m with
      | zero => exact fun _ ↦ rfl
      | succ m ih =>
        intro h; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        change (dnH ((dnH.toLinearMap ^ m) h) : A) = dn ((dn.toLinearMap ^ m) (h : A))
        rw [hdnH_coe, ih h]
    have had_iter : ∀ m : ℕ, (LieAlgebra.ad K (↥H ⋊⁅ψ⁆ (K × K)) x' ^ (m + 1)) v =
        ⟨(dnH.toLinearMap ^ (m + 1)) v.left, 0⟩ := fun m ↦ by
      induction m with
      | zero =>
        rw [zero_add, pow_one, LieAlgebra.ad_apply]
        refine LieAlgebra.SemiDirectSum.ext (by simp [x', ψ]) (Prod.ext ?_ ?_)
        · rw [sds_lie_right]; change ⁅(1 : K), v.right.1⁆ = 0; rw [Ring.lie_def, mul_comm, sub_self]
        · rw [sds_lie_right]; change ⁅(0 : K), v.right.2⁆ = 0; simp [Ring.lie_def]
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, LieAlgebra.ad_apply]
        refine LieAlgebra.SemiDirectSum.ext ?_ ?_
        · rw [sds_lie_left, pow_succ' dnH.toLinearMap (m + 1), mul_apply_eq_comp]
          simp [x', ψ]
        · rw [sds_lie_right]; exact lie_zero x'.right
    rw [had_iter k, LinearMap.zero_apply]
    have hk_left : ((dnH.toLinearMap ^ (k + 1)) v.left : A) = 0 := by
      rw [hpow (k + 1) v.left, pow_succ, hk, zero_mul, LinearMap.zero_apply]
    exact LieAlgebra.SemiDirectSum.ext
      (Subtype.ext (by rw [sds_zero_left]; exact hk_left)) (by rw [sds_zero_right])
  have hnil_ge :
      M₀_sub ⊔ (K ∙ x') ≤ (TauCeti.LieAlgebra.nilradical K (↥H ⋊⁅ψ⁆ (K × K))).toSubmodule :=
    sup_le (hM₀_toSub ▸ hM₀_le_nil) ((Submodule.span_singleton_le_iff_mem x' _).mpr hx'_mem_nil)
  let π_S_A : A →ₗ⁅K⁆ ↥S := (N.quotientEquivOfIsCompl S hCompl).toLieHom.comp N.mkQ
  let J_cent : LieIdeal K A := (LieAlgebra.center K S).comap π_S_A
  have hJ_solv : LieAlgebra.IsSolvable J_cent := by
    let res_c : J_cent →ₗ⁅K⁆ ↥(LieAlgebra.center K S) :=
      { toFun := fun x ↦ ⟨π_S_A x.1, x.2⟩
        map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add π_S_A x₁.1 x₂.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul π_S_A c x.1)
        map_lie' := fun {x₁ x₂} ↦ Subtype.ext (π_S_A.map_lie x₁.1 x₂.1) }
    let kerToN : res_c.ker →ₗ⁅K⁆ ↥N :=
      { toFun := fun x ↦ ⟨x.1.1, by
          have h0 : N.quotientEquivOfIsCompl S hCompl (N.mkQ x.1.1) = 0 :=
            congrArg Subtype.val x.2
          have hmk0 : N.mkQ x.1.1 = 0 := (N.quotientEquivOfIsCompl S hCompl).injective
            (h0.trans (map_zero _).symm)
          exact N.mkQ_ker ▸ LieHom.mem_ker.mpr hmk0⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_lie' := fun {_ _} ↦ rfl }
    have : LieAlgebra.IsSolvable res_c.ker :=
      Function.Injective.lieAlgebra_isSolvable (f := kerToN) fun _ _ hu ↦
        Subtype.ext (Subtype.ext (congrArg (fun x : ↥N ↦ (x : A)) hu))
    exact LieAlgebra.isSolvable_of_isSolvable_ker (f := res_c) inferInstance inferInstance
  have hnil_le :
      (TauCeti.LieAlgebra.nilradical K (↥H ⋊⁅ψ⁆ (K × K))).toSubmodule ≤ M₀_sub ⊔ (K ∙ x') := by
    intro w hw; let w₀ : ↥H ⋊⁅ψ⁆ (K × K) := w - w.right.1 • x'
    have hw₀_nil : w₀ ∈ TauCeti.LieAlgebra.nilradical K (↥H ⋊⁅ψ⁆ (K × K)) :=
      (TauCeti.LieAlgebra.nilradical K _).sub_mem hw
        ((TauCeti.LieAlgebra.nilradical K _).smul_mem _ hx'_mem_nil)
    let c : K := w.right.2; have hw₀_r : w₀.right = (0, c) := by ext <;> simp [w₀, x', c]
    obtain ⟨u, huI, s, hsS, hus⟩ := Submodule.mem_sup.mp w₀.left.2
    let uA' : ↥H ⋊⁅ψ⁆ (K × K) := ⟨⟨u, Submodule.mem_sup_left huI⟩, (0, 0)⟩
    let sA' : ↥H ⋊⁅ψ⁆ (K × K) := eS' (⟨s, hsS⟩, c)
    have hw₀_split : w₀ = uA' + sA' := LieAlgebra.SemiDirectSum.ext
      (Subtype.ext (by simpa [uA', sA', eS'] using hus.symm))
      (by rw [hw₀_r]; ext <;> simp [uA', sA', eS'])
    let π_S' : (↥H ⋊⁅ψ⁆ (K × K)) →ₗ⁅K⁆ ↥S' :=
      (N'.quotientEquivOfIsCompl S' hCompl_N'S').toLieHom.comp N'.mkQ
    have hπ_w₀ : π_S' w₀ = equivS' (⟨s, hsS⟩, c) := by
      have huN' : uA' ∈ N' := ⟨huI, rfl⟩
      have h0 : N'.mkQ uA' = 0 := LieHom.mem_ker.mp (by rwa [LieIdeal.mkQ_ker])
      change N'.quotientEquivOfIsCompl S' hCompl_N'S' (N'.mkQ w₀) = equivS' (⟨s, hsS⟩, c)
      rw [hw₀_split, map_add, h0, zero_add]
      exact N'.quotientEquivOfIsCompl_apply_mk_coe S' hCompl_N'S' (equivS' (⟨s, hsS⟩, c))
    have hrad_map : (LieAlgebra.radical K (↥H ⋊⁅ψ⁆ (K × K))).map π_S' ≤ LieAlgebra.center K S' := by
      rw [← LieAlgebra.radical_eq_center]
      exact le_sSup (LieIdeal.isSolvable_map π_S' (LieAlgebra.radical K _)
        ((N'.quotientEquivOfIsCompl S' hCompl_N'S').surjective.comp N'.surjective_mkQ))
    have hs_cent : (⟨s, hsS⟩ : S) ∈ LieAlgebra.center K S := center_fst_of_equiv_prod equivS'
      (hπ_w₀ ▸ hrad_map (LieIdeal.mem_map (TauCeti.LieAlgebra.nilradical_le_radical K _ hw₀_nil)))
    let v : A := u + s + c • y
    have hs_J : s ∈ J_cent := by
      rw [LieIdeal.mem_comap]
      change N.quotientEquivOfIsCompl S hCompl (N.mkQ ((⟨s, hsS⟩ : S) : A)) ∈ _
      rw [N.mkQ_apply, N.quotientEquivOfIsCompl_apply_mk_coe S hCompl]; exact hs_cent
    have hJ_le_rad : J_cent ≤ LieAlgebra.radical K A := le_sSup hJ_solv
    have hv_rad : v ∈ LieAlgebra.radical K A := (show v = (u + c • y) + s by dsimp [v]; abel) ▸
      (LieAlgebra.radical K A).add_mem
        (hN_rad (N.add_mem (hI_le_N huI) (N.smul_mem c hyN))) (hJ_le_rad hs_J)
    have hι_v : ι v = w₀ + c • x' := by
      have husH : u + s ∈ H := Submodule.add_mem_sup huI hsS
      calc ι v = ι ((⟨u + s, husH⟩ : H) : A) + c • ι y := by simp [v]
        _ = LieAlgebra.SemiDirectSum.inl ψ ⟨u + s, husH⟩ + c • (x' + z') := by rw [hι_H, hι_y]
        _ = w₀ + c • x' := by
          rw [hw₀_split]
          exact LieAlgebra.SemiDirectSum.ext (Subtype.ext (by simp [uA', sA', eS', x', z']))
            (by ext <;> simp [uA', sA', eS', x', z'])
    have hv_nil : v ∈ TauCeti.LieAlgebra.nilradical K A :=
      TauCeti.LieAlgebra.mem_nilradical_of_mem_radical_of_isNilpotent_ad hv_rad
        (isNilpotent_ad_of_injective_lieHom ι hι_inj
          (TauCeti.LieAlgebra.isNilpotent_ad_of_mem_nilradical
            (hι_v ▸ (TauCeti.LieAlgebra.nilradical K _).add_mem hw₀_nil
              ((TauCeti.LieAlgebra.nilradical K _).smul_mem c hx'_mem_nil))))
    have hs0 : s = 0 := Submodule.disjoint_def.mp hCompl.disjoint s
      ((show s = v - (u + c • y) by simp [v]) ▸
        N.sub_mem (hN_gt.le hv_nil) (N.add_mem (hI_le_N huI) (N.smul_mem c hyN))) hsS
    have hv_nil' : u + c • y ∈ TauCeti.LieAlgebra.nilradical K A := by simpa [v, hs0] using hv_nil
    have hcy_I : c • y ∈ I := (show c • y = (u + c • y) - u by abel) ▸
      I.sub_mem (hnil_le_I hv_nil') huI
    have hc0 : c = 0 := (smul_eq_zero.mp (Submodule.disjoint_def.mp hdisj_Iy (c • y) hcy_I
      (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self y)))).resolve_right hy_ne
    have hu_nil : u ∈ TauCeti.LieAlgebra.nilradical K A := by simpa [hc0] using hv_nil'
    have hw₀_M₀ : w₀ ∈ M₀_sub := (hmem_M₀ w₀).mpr ⟨by rw [← hus, hs0, add_zero]; exact hu_nil,
      by rw [hw₀_r, hc0]⟩
    rw [show w = w₀ + w.right.1 • x' from (sub_add_cancel w _).symm]
    exact Submodule.add_mem_sup hw₀_M₀
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x'))
  have hnil_eq : (TauCeti.LieAlgebra.nilradical K (↥H ⋊⁅ψ⁆ (K × K))).toSubmodule =
      M₀_sub ⊔ (K ∙ x') := le_antisymm hnil_le hnil_ge
  have hx'_not_M₀ : x' ∉ M₀_sub := fun hx ↦ one_ne_zero (congrArg Prod.fst ((hmem_M₀ x').mp hx).2)
  have hnil_le_N' : TauCeti.LieAlgebra.nilradical K (↥H ⋊⁅ψ⁆ (K × K)) ≤ N' := by
    rw [← LieSubmodule.toSubmodule_le_toSubmodule, hnil_eq]
    refine sup_le (fun u hu ↦ ?_) ((Submodule.span_singleton_le_iff_mem x' _).mpr ⟨I.zero_mem, rfl⟩)
    obtain ⟨hu_nil, hur⟩ := (hmem_M₀ u).mp hu; exact ⟨hnil_le_I hu_nil, congrArg Prod.snd hur⟩
  have hlie_x'_ι : ∀ u : A, ⁅x', ι u⁆ ∈ M₀_sub := fun u ↦ by
    have heq : ⁅x', ι u⁆ = ⟨dnH (πH u), (0, 0)⟩ := LieAlgebra.SemiDirectSum.ext (by simp [x', ι, ψ])
      (Prod.ext
        (by rw [sds_lie_right]; change ⁅(1 : K), πy u⁆ = 0; rw [Ring.lie_def, mul_comm, sub_self])
        (by rw [sds_lie_right]; change ⁅(0 : K), πy u⁆ = 0; simp [Ring.lie_def]))
    rw [heq, hmem_M₀]; exact ⟨hdn_H (πH u) (πH u).2, rfl⟩
  have hrange_sup : LinearMap.range ι.toLinearMap ⊔
      (TauCeti.LieAlgebra.nilradical K (↥H ⋊⁅ψ⁆ (K × K))).toSubmodule = ⊤ := by
    rw [eq_top_iff]; intro u _
    have hu_split : u = LieAlgebra.SemiDirectSum.inl ψ u.left + u.right.1 • x' +
        u.right.2 • (ι y - x') := by
      rw [hι_y, add_sub_cancel_left]
      exact LieAlgebra.SemiDirectSum.ext (by simp [x', z']) (by ext <;> simp [x', z'])
    rw [hu_split]
    exact add_mem (add_mem (Submodule.mem_sup_left ⟨(u.left : A), hι_H u.left⟩)
      (Submodule.mem_sup_right ((TauCeti.LieAlgebra.nilradical K _).smul_mem _ hx'_mem_nil)))
      (Submodule.smul_mem _ _ (sub_mem (Submodule.mem_sup_left ⟨y, rfl⟩)
        (Submodule.mem_sup_right hx'_mem_nil)))
  exact ⟨↥H ⋊⁅ψ⁆ (K × K), inferInstance, inferInstance, inferInstance, ι, N', S', x',
    hι_inj, hN'_solv, hnil_le_N', hfinrank_N', hCompl_N'S', hRed_S', hZ'_ss, hnil_eq, hx'_not_M₀,
    hlie_x'_ι, hrange_sup⟩

private theorem neretin_induction {K : Type u} [Field K] [CharZero K] :
    ∀ (d : ℕ) (A : Type (max u v)) [LieRing A] [LieAlgebra K A] [FiniteDimensional K A]
      (N : LieIdeal K A) [LieAlgebra.IsSolvable N] (_ : TauCeti.LieAlgebra.nilradical K A ≤ N)
      (S : LieSubalgebra K A) (_ : IsCompl N.toSubmodule S.toSubmodule)
      [LieAlgebra.HasCentralRadical K S]
      (_ : ∀ z ∈ LieAlgebra.center K S, (LieModule.toEnd K S N z).IsSemisimple)
      (_ : Module.finrank K N - Module.finrank K (TauCeti.LieAlgebra.nilradical K A) = d),
      ∃ (L' : Type (max u v)) (_ : LieRing L') (_ : LieAlgebra K L') (_ : FiniteDimensional K L')
        (f : A →ₗ⁅K⁆ L') (S' : LieSubalgebra K L')
        (x' : Fin d → L') (M : Fin (d + 1) → Submodule K L'),
        Function.Injective f ∧
        IsCompl (TauCeti.LieAlgebra.nilradical K L').toSubmodule S'.toSubmodule ∧
        LieAlgebra.HasCentralRadical K S' ∧
        Module.finrank K (TauCeti.LieAlgebra.nilradical K L') = Module.finrank K N ∧
        LinearMap.range f.toLinearMap ⊔
          (TauCeti.LieAlgebra.nilradical K L').toSubmodule = ⊤ ∧
        M 0 = (TauCeti.LieAlgebra.nilradical K A).toSubmodule.map f.toLinearMap ∧
        M (Fin.last d) = (TauCeti.LieAlgebra.nilradical K L').toSubmodule ∧
        (∀ m : Fin d, M m.succ = M m.castSucc ⊔ (K ∙ x' m) ∧ x' m ∉ M m.castSucc ∧
          (∀ u : A, ⁅x' m, f u⁆ ∈ M m.castSucc) ∧
          (∀ w ∈ M m.castSucc, ⁅x' m, w⁆ ∈ M m.castSucc)) := by
  intro d; induction d with
  | zero =>
    intro A _ _ _ N _ hnil_le_N S hCompl _ _ hd
    have hle_rank : Module.finrank K (TauCeti.LieAlgebra.nilradical K A) ≤ Module.finrank K N :=
      Submodule.finrank_mono hnil_le_N
    have heq_rank : Module.finrank K (TauCeti.LieAlgebra.nilradical K A) = Module.finrank K N := by
      omega
    have hnil_eq_N := Submodule.eq_of_le_of_finrank_eq hnil_le_N heq_rank
    refine ⟨A, inferInstance, inferInstance, inferInstance, LieHom.id, S, Fin.elim0,
      fun _ ↦ (TauCeti.LieAlgebra.nilradical K A).toSubmodule, Function.injective_id,
      hnil_eq_N.symm ▸ hCompl, inferInstance, heq_rank, ?_, ?_, rfl, fun m ↦ m.elim0⟩
    · rw [show (LieHom.id : A →ₗ⁅K⁆ A).toLinearMap = LinearMap.id from rfl,
        LinearMap.range_id, top_sup_eq]
    · rw [show (LieHom.id : A →ₗ⁅K⁆ A).toLinearMap = LinearMap.id from rfl, Submodule.map_id]
  | succ d ih =>
    intro A _ _ _ N _ hnil_le_N S hCompl _ hZ_ss hd
    have hN_gt : TauCeti.LieAlgebra.nilradical K A < N := lt_of_le_of_ne hnil_le_N fun heq ↦ by
      rw [heq, Nat.sub_self] at hd; exact Nat.succ_ne_zero d hd.symm
    obtain ⟨A₁, _, _, _, ι, N₁, S₁, x₁, hι_inj, hN₁_solv, hnil₁_le, hrank_N₁, hCompl₁,
      hRed₁, hZ₁_ss, hnil₁_eq, hx₁_not, hlie_x₁, hrange_ι⟩ :=
      elementary_expansion_step N hN_gt S hCompl hZ_ss
    have hrank_nil₁ : Module.finrank K (TauCeti.LieAlgebra.nilradical K A₁) =
        Module.finrank K (TauCeti.LieAlgebra.nilradical K A) + 1 := by
      have hdisj₁ := disjoint_span_singleton_of_not_mem hx₁_not
      have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq
        ((TauCeti.LieAlgebra.nilradical K A).toSubmodule.map ι.toLinearMap) (K ∙ x₁)
      rw [hdisj₁.eq_bot, finrank_bot, add_zero,
        finrank_span_singleton (fun h0 : x₁ = 0 ↦ hx₁_not (h0 ▸ Submodule.zero_mem _)),
        ← hnil₁_eq] at hsup_dim
      have hmap_dim : Module.finrank K
          ↥((TauCeti.LieAlgebra.nilradical K A).toSubmodule.map ι.toLinearMap) =
          Module.finrank K (TauCeti.LieAlgebra.nilradical K A) :=
        ((Submodule.equivMapOfInjective ι.toLinearMap hι_inj _).finrank_eq).symm
      change Module.finrank K ↥(TauCeti.LieAlgebra.nilradical K A₁).toSubmodule = _; omega
    obtain ⟨L', _, _, _, f₁, S', x'₁, M₁, hf₁_inj, hCompl_f, hRed_f, hrank_f, hrange_f₁,
      hM₁_0, hM₁_last, hM₁_step⟩ :=
      @ih A₁ _ _ _ N₁ hN₁_solv hnil₁_le S₁ hCompl₁ hRed₁ hZ₁_ss (by omega)
    let f : A →ₗ⁅K⁆ L' := f₁.comp ι
    have hrange_f :
        LinearMap.range f.toLinearMap ⊔ (TauCeti.LieAlgebra.nilradical K L').toSubmodule = ⊤ := by
      rw [eq_top_iff, ← hrange_f₁]; refine sup_le ?_ le_sup_right; rintro _ ⟨v₁, rfl⟩
      obtain ⟨_, ⟨u, rfl⟩, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp
        (hrange_ι ▸ Submodule.mem_top (x := v₁))
      rw [map_add]; refine add_mem (Submodule.mem_sup_left ⟨u, rfl⟩) (Submodule.mem_sup_right ?_)
      have hM₁_mono : Monotone M₁ :=
        Fin.monotone_iff_le_succ.mpr fun j ↦ (hM₁_step j).1 ▸ le_sup_left
      exact hM₁_last ▸ hM₁_mono (Fin.zero_le _) (hM₁_0 ▸ ⟨w₂, hw₂, rfl⟩)
    refine ⟨L', inferInstance, inferInstance, inferInstance, f, S', Fin.cons (f₁ x₁) x'₁,
      Fin.cons ((TauCeti.LieAlgebra.nilradical K A).toSubmodule.map f.toLinearMap) M₁,
      hf₁_inj.comp hι_inj, hCompl_f, hRed_f, hrank_f.trans hrank_N₁, hrange_f, rfl,
      hM₁_last, fun m ↦ Fin.cases ?_ (fun m' ↦ ?_) m⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · change M₁ 0 = (TauCeti.LieAlgebra.nilradical K A).toSubmodule.map f.toLinearMap ⊔
          (K ∙ f₁ x₁)
        rw [hM₁_0, hnil₁_eq, Submodule.map_sup, ← Submodule.map_comp, Submodule.map_span,
          Set.image_singleton]; rfl
      · change f₁ x₁ ∉ (TauCeti.LieAlgebra.nilradical K A).toSubmodule.map f.toLinearMap
        rintro ⟨u, hu, hu_eq⟩; exact hx₁_not ⟨u, hu, hf₁_inj hu_eq⟩
      · intro u; obtain ⟨n₀, hn₀, hn₀_eq⟩ := hlie_x₁ u; refine ⟨n₀, hn₀, ?_⟩
        change f₁ (ι n₀) = ⁅f₁ x₁, f₁ (ι u)⁆; rw [← f₁.map_lie]; exact congrArg f₁ hn₀_eq
      · rintro _ ⟨u, _, rfl⟩; obtain ⟨n₀, hn₀, hn₀_eq⟩ := hlie_x₁ u; refine ⟨n₀, hn₀, ?_⟩
        change f₁ (ι n₀) = ⁅f₁ x₁, f₁ (ι u)⁆; rw [← f₁.map_lie]; exact congrArg f₁ hn₀_eq
    · obtain ⟨h1, h2, h3, h4⟩ := hM₁_step m'; exact ⟨h1, h2, fun u ↦ h3 (ι u), h4⟩

/-- Structured Neretin embedding producing the canonical nilpotent-radical filtration and
commutation properties `(N1)`--`(N3)` used in the principal ideal domain lattice lifting. -/
theorem neretin_embedding_structured (K : Type u) (L : Type v) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    ∃ (L' : Type (max u v)) (_ : LieRing L') (_ : LieAlgebra K L') (_ : FiniteDimensional K L')
      (f : L →ₗ⁅K⁆ L') (S : LieSubalgebra K L') (r : ℕ)
      (x' : Fin r → L') (M : Fin (r + 1) → Submodule K L'),
      Function.Injective f ∧
      IsCompl (TauCeti.LieAlgebra.nilradical K L').toSubmodule S.toSubmodule ∧
      LieAlgebra.HasCentralRadical K S ∧
      Module.finrank K (TauCeti.LieAlgebra.nilradical K L') =
        Module.finrank K (LieAlgebra.radical K L) ∧
      LinearMap.range f.toLinearMap ⊔
        (TauCeti.LieAlgebra.nilradical K L').toSubmodule = ⊤ ∧
      M 0 = (TauCeti.LieAlgebra.nilradical K L).toSubmodule.map f.toLinearMap ∧
      M (Fin.last r) = (TauCeti.LieAlgebra.nilradical K L').toSubmodule ∧
      (∀ m : Fin r, M m.succ = M m.castSucc ⊔ (K ∙ x' m) ∧ x' m ∉ M m.castSucc ∧
        (∀ u : L, ⁅x' m, f u⁆ ∈ M m.castSucc) ∧
        (∀ w ∈ M m.castSucc, ⁅x' m, w⁆ ∈ M m.castSucc)) := by
  let L₀ : Type (max u v) := K ⊗[K] L
  let e₀ : L ≃ₗ⁅K⁆ L₀ :=
    { (TensorProduct.lid K L).symm with
      map_lie' := fun {x y} ↦ by
        change (1 : K) ⊗ₜ[K] ⁅x, y⁆ = ⁅(1 : K) ⊗ₜ[K] x, (1 : K) ⊗ₜ[K] y⁆
        rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul] }
  have : FiniteDimensional K L₀ := Module.Finite.equiv e₀.toLinearEquiv
  obtain ⟨S₀, hCompl₀⟩ := TauCeti.exists_leviComplement K L₀
  have : LieAlgebra.IsKilling K S₀ :=
    LieAlgebra.isKilling_of_equiv ((LieAlgebra.radical K L₀).quotientEquivOfIsCompl S₀ hCompl₀)
  have hRed₀ : LieAlgebra.HasCentralRadical K S₀ :=
    LieAlgebra.hasCentralRadical_of_radical_le K S₀
      ((LieAlgebra.HasTrivialRadical.radical_eq_bot (R := K) (L := S₀)).le.trans bot_le)
  have hZ₀_ss : ∀ z ∈ LieAlgebra.center K S₀,
      (LieModule.toEnd K S₀ (LieAlgebra.radical K L₀) z).IsSemisimple := fun z hz ↦ by
    have hcent_le : LieAlgebra.center K S₀ ≤ LieAlgebra.radical K S₀ :=
      le_sSup (inferInstance : LieAlgebra.IsSolvable (LieAlgebra.center K S₀))
    have hz_rad : z ∈ LieAlgebra.radical K S₀ := hcent_le hz
    rw [LieAlgebra.HasTrivialRadical.radical_eq_bot, LieSubmodule.mem_bot] at hz_rad
    rw [hz_rad, map_zero]; exact Module.End.isSemisimple_zero
  let r := Module.finrank K (LieAlgebra.radical K L₀) -
    Module.finrank K (TauCeti.LieAlgebra.nilradical K L₀)
  obtain ⟨L', _, _, _, f₀, S, x', M, hf₀_inj, hCompl, hRed, hrank, hrange₀,
    hM_0, hM_last, hM_step⟩ :=
    @neretin_induction K _ _ r L₀ _ _ _ (LieAlgebra.radical K L₀) inferInstance
      (TauCeti.LieAlgebra.nilradical_le_radical K L₀) S₀ hCompl₀ hRed₀ hZ₀_ss rfl
  let f : L →ₗ⁅K⁆ L' := f₀.comp e₀.toLieHom
  have hnil_e₀ : (TauCeti.LieAlgebra.nilradical K L).toSubmodule.map e₀.toLinearEquiv.toLinearMap =
      (TauCeti.LieAlgebra.nilradical K L₀).toSubmodule := by
    rw [← TauCeti.LieAlgebra.nilradical_map_equiv K L e₀,
      LieIdeal.coe_map_of_surjective e₀.surjective]; rfl
  have hrad_rank :
      Module.finrank K (LieAlgebra.radical K L₀) = Module.finrank K (LieAlgebra.radical K L) := by
    have hrad_eq : (LieAlgebra.radical K L).map e₀.toLieHom = LieAlgebra.radical K L₀ := by
      apply le_antisymm (le_sSup (LieIdeal.isSolvable_map e₀.toLieHom _ e₀.surjective))
      intro z hz
      have hpre : (LieAlgebra.radical K L₀).comap e₀.toLieHom ≤ LieAlgebra.radical K L :=
        le_sSup ((e₀.toLieHom.lieIdealComap_injective _ e₀.injective).lieAlgebra_isSolvable)
      have hmem : e₀.toLieHom (e₀.symm z) ∈ LieAlgebra.radical K L₀ := by
        change e₀ (e₀.symm z) ∈ _; rw [e₀.apply_symm_apply]; exact hz
      simpa using LieIdeal.mem_map (f := e₀.toLieHom) (hpre hmem)
    have hrad_sub : (LieAlgebra.radical K L).toSubmodule.map e₀.toLinearEquiv.toLinearMap =
        (LieAlgebra.radical K L₀).toSubmodule := by
      rw [← hrad_eq, LieIdeal.coe_map_of_surjective e₀.surjective]; rfl
    change Module.finrank K ↥(LieAlgebra.radical K L₀).toSubmodule =
      Module.finrank K ↥(LieAlgebra.radical K L).toSubmodule
    rw [← hrad_sub]
    exact ((Submodule.equivMapOfInjective e₀.toLinearEquiv.toLinearMap
      e₀.injective _).finrank_eq).symm
  have hrange_f : LinearMap.range f.toLinearMap = LinearMap.range f₀.toLinearMap := by
    ext z; simp only [LinearMap.mem_range, f, LieHom.coe_toLinearMap, LieHom.comp_apply]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨e₀ u, hu⟩, fun ⟨u₀, hu₀⟩ ↦ ⟨e₀.symm u₀, by simpa using hu₀⟩⟩
  refine ⟨L', inferInstance, inferInstance, inferInstance, f, S, r, x', M,
    hf₀_inj.comp e₀.injective, hCompl, hRed, hrank.trans hrad_rank,
    hrange_f.symm ▸ hrange₀, ?_, hM_last, fun m ↦ ?_⟩
  · rw [hM_0, ← hnil_e₀, ← Submodule.map_comp]; rfl
  · obtain ⟨h1, h2, h3, h4⟩ := hM_step m; exact ⟨h1, h2, fun u ↦ h3 (e₀ u), h4⟩

/-- Neretin's embedding theorem: every finite-dimensional Lie algebra `L` over a field `K` of
characteristic zero embeds into a finite-dimensional splittable `K`-Lie algebra `L'` admitting a
reductive complement `S` to its nilpotent radical. -/
theorem neretin_embedding (K : Type u) (L : Type v) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    ∃ (L' : Type (max u v)) (_ : LieRing L') (_ : LieAlgebra K L') (_ : FiniteDimensional K L')
      (f : L →ₗ⁅K⁆ L') (S : LieSubalgebra K L'), Function.Injective f ∧
      IsCompl (TauCeti.LieAlgebra.nilradical K L').toSubmodule S.toSubmodule ∧
      LieAlgebra.HasCentralRadical K S := by
  obtain ⟨L', _, _, _, f, S, _, _, _, hf, hCompl, hRed, _⟩ := neretin_embedding_structured K L
  exact ⟨L', inferInstance, inferInstance, inferInstance, f, S, hf, hCompl, hRed⟩

end Neretin

end Papers.arxiv_2310_09867
