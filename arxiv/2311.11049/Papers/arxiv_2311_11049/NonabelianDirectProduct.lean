module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumana Hatui, "On Projective
   representations of direct product of groups", arXiv:2311.11049,
   https://arxiv.org/abs/2311.11049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11049.DirectFactorAndGeneral
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Direct Product of Non-Abelian Groups and Nilpotency-Class-2 Examples (§5)

This module formalizes Section 5 (`\label{directproduct}`, `lines 1238–1335`) of Sumana Hatui,
*On Projective representations of direct product of groups* (`arXiv:2311.11049`), reducing the
construction of irreducible projective representations for bilinear `2`-cocycles on a direct
product of arbitrary groups `G₁ × G₂` to its abelianization `(G₁/G₁') × (G₂/G₂')`:

1. **Theorem `\label{anydirectproduct}` and abelianization lifts**: inflation isomorphism
   `schurMultiplierBilinear_abelianization_equiv` between bilinear Schur multipliers of
   `Abelianization G₁ × Abelianization G₂` and `G₁ × G₂`, cohomology inflation
   `exists_bilinear_abelianization_inflation`, and irreducibility of the lifted representation
   `η ∘ π` (`isIrreducibleProjectiveRep_lift_abelianization`) and its cohomological rescaling.
2. **Consequences `(1)–(2)`**: reduction of order-`p` bilinear cocycles via §3.3 when `G₁/G₁'` and
   `G₂/G₂'` are finite abelian `p`-groups (`exists_irreducible_of_abelianization_order_dvd_p`),
   and automatic `p`-torsion plus §3.1 realization when `G₂/G₂' ≅ (ℤ/pℤ)^s`
   (`nsmul_cohomologyClass_eq_zero_of_abelianization_elementary`,
   `exists_irreducible_of_abelianization_elementary`).
3. **Nilpotency-class-2 `p`-group example**: concrete non-abelian `p`-groups `Ex5G₁ p r` (order
   `p ^ (3 * r)`) and `Ex5G₂ p` (order `p ^ 3`) of nilpotency class `2`, verification of their
   presentations and abelianizations, and explicit verification of the two `p`-dimensional
   irreducible projective representations `(1)` and `(2)` matching Example `\ref{example1}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2311_11049.schurMultiplierBilinear_abelianization_equiv`,
  `Papers.arxiv_2311_11049.exists_bilinear_abelianization_inflation`,
  `Papers.arxiv_2311_11049.isIrreducibleProjectiveRep_lift_abelianization`,
  `Papers.arxiv_2311_11049.exists_irreducible_lift_abelianization_of_cohomologyClass_eq`.
* `Papers.arxiv_2311_11049.exists_irreducible_of_abelianization_order_dvd_p`,
  `Papers.arxiv_2311_11049.nsmul_cohomologyClass_eq_zero_of_abelianization_elementary`,
  `Papers.arxiv_2311_11049.exists_irreducible_of_abelianization_elementary`.
* `Papers.arxiv_2311_11049.Ex5G₁`, `Papers.arxiv_2311_11049.ex5x1`,
  `Papers.arxiv_2311_11049.ex5x2`, `Papers.arxiv_2311_11049.ex5z`,
  `Papers.arxiv_2311_11049.ex5G₁AbEquiv`.
* `Papers.arxiv_2311_11049.ex5Aut`, `Papers.arxiv_2311_11049.Ex5G₂`,
  `Papers.arxiv_2311_11049.ex5y1`, `Papers.arxiv_2311_11049.ex5y2`,
  `Papers.arxiv_2311_11049.ex5G₂Proj`, `Papers.arxiv_2311_11049.ex5G₂AbEquiv`.
* `Papers.arxiv_2311_11049.ex5ProdProj`, `Papers.arxiv_2311_11049.ex5Cocycle1`,
  `Papers.arxiv_2311_11049.ex5Rep1`, `Papers.arxiv_2311_11049.ex5Rep1_spec`,
  `Papers.arxiv_2311_11049.ex5Cocycle2`, `Papers.arxiv_2311_11049.ex5Rep2`,
  `Papers.arxiv_2311_11049.ex5Rep2_spec`.

## Source correspondence

* `Proj_Abelian.tex` (`arXiv:2311.11049`):
  - Section 5 (`\label{directproduct}`, `lines 1238–1270`): Theorem `\label{anydirectproduct}`
    and representation lift `ρ = η ∘ π`.
  - Section 5 (`lines 1303–1308`): Consequences `(1)` and `(2)`.
  - Section 5 (`lines 1310–1334`): Nilpotency-class-2 `p`-group Example `(1)` and `(2)`.

## Formalization Notes

None in Section 5 (`lines 1238–1335`).
-/

public section

namespace Papers.arxiv_2311_11049

open TauCeti ProjectiveRep groupCohomology
open scoped commutatorElement Matrix

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-! ### 1. Theorem `\label{anydirectproduct}` and Abelianization Lifts (§5) -/

section AnyDirectProduct

private noncomputable def schurMultiplierBilinearEquivH2 (H₁ H₂ : Type) [Group H₁] [Group H₂] :
    schurMultiplierBilinear ℂ H₁ H₂ ≃+
      bilinearH2 (G₁ := H₁) (G₂ := H₂) (M := ℂˣ) (fun _ _ ↦ rfl) where
  toFun c := ⟨c.1, (mem_bilinearH2_iff _).mpr
    ((mem_schurMultiplierBilinear_iff ℂ H₁ H₂).mp c.2)⟩
  invFun c := ⟨c.1, (mem_schurMultiplierBilinear_iff ℂ H₁ H₂).mpr
    ((mem_bilinearH2_iff _).mp c.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private theorem coe_schurMultiplierBilinearEquivH2_symm (H₁ H₂ : Type) [Group H₁] [Group H₂]
    (c : bilinearH2 (G₁ := H₁) (G₂ := H₂) (M := ℂˣ) (fun _ _ ↦ rfl)) :
    ((schurMultiplierBilinearEquivH2 H₁ H₂).symm c : schurMultiplier ℂ (H₁ × H₂)) = c.1 := by
  rfl

/-- **Theorem `\label{anydirectproduct}` (isomorphism part)** (`Proj_Abelian.tex`,
lines 1260–1268): inflation along `Abelianization.of × Abelianization.of` induces an additive
isomorphism between the bilinear Schur multipliers of `Abelianization G₁ × Abelianization G₂` and
`G₁ × G₂`. -/
noncomputable def schurMultiplierBilinear_abelianization_equiv
    (G₁ G₂ : Type) [Group G₁] [Group G₂] :
    schurMultiplierBilinear ℂ (Group.Abelianization G₁) (Group.Abelianization G₂) ≃+
      schurMultiplierBilinear ℂ G₁ G₂ :=
  (schurMultiplierBilinearEquivH2 (Group.Abelianization G₁) (Group.Abelianization G₂)).trans
    ((bilinearH2AbelianizationEquiv (G₁ := G₁) (G₂ := G₂) (M := ℂˣ)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).trans
    (schurMultiplierBilinearEquivH2 G₁ G₂).symm)

/-- Underlying cohomology-class inflation formula for
`schurMultiplierBilinear_abelianization_equiv`. -/
@[simp] theorem coe_schurMultiplierBilinear_abelianization_equiv
    (G₁ G₂ : Type) [Group G₁] [Group G₂]
    (c : schurMultiplierBilinear ℂ (Group.Abelianization G₁) (Group.Abelianization G₂)) :
    (schurMultiplierBilinear_abelianization_equiv G₁ G₂ c : schurMultiplier ℂ (G₁ × G₂)) =
      (groupCohomology.map
        (A := Rep.ofMulDistribMulAction (Group.Abelianization G₁ × Group.Abelianization G₂) ℂˣ)
        (B := Rep.ofMulDistribMulAction (G₁ × G₂) ℂˣ)
        (Group.Abelianization.of.prodMap Group.Abelianization.of)
        (Rep.resOfMulDistribMulActionHom (Group.Abelianization.of.prodMap Group.Abelianization.of)
          (fun _ _ ↦ rfl)) 2).hom c.1 := by
  change ((schurMultiplierBilinearEquivH2 G₁ G₂).symm
    (bilinearH2AbelianizationEquiv (G₁ := G₁) (G₂ := G₂) (M := ℂˣ)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (schurMultiplierBilinearEquivH2 (Group.Abelianization G₁) (Group.Abelianization G₂) c)) :
      schurMultiplier ℂ (G₁ × G₂)) = _
  rw [coe_schurMultiplierBilinearEquivH2_symm, bilinearH2AbelianizationEquiv_apply,
    coe_bilinearH2Pullback_apply]
  rfl

/-- **Theorem `\label{anydirectproduct}` (inflation part)** (`Proj_Abelian.tex`, lines 1260–1268):
for any bilinear `2`-cocycle `α` of `G₁ × G₂`, there exists a bilinear `2`-cocycle `β` of
`Abelianization G₁ × Abelianization G₂` whose inflation equals `[α]`. -/
theorem exists_bilinear_abelianization_inflation (G₁ G₂ : Type) [Group G₁] [Group G₂]
    (α : (G₁ × G₂) → (G₁ × G₂) → ℂˣ) [IsFactorSet α]
    (hα : IsBilinearCocycle G₁ G₂ α) :
    ∃ (β : (Group.Abelianization G₁ × Group.Abelianization G₂) →
        (Group.Abelianization G₁ × Group.Abelianization G₂) → ℂˣ) (_ : IsFactorSet β),
      IsBilinearCocycle (Group.Abelianization G₁) (Group.Abelianization G₂) β ∧
      (groupCohomology.map
        (A := Rep.ofMulDistribMulAction (Group.Abelianization G₁ × Group.Abelianization G₂) ℂˣ)
        (B := Rep.ofMulDistribMulAction (G₁ × G₂) ℂˣ)
        (Group.Abelianization.of.prodMap Group.Abelianization.of)
        (Rep.resOfMulDistribMulActionHom (Group.Abelianization.of.prodMap Group.Abelianization.of)
          (fun _ _ ↦ rfl)) 2).hom
        (IsFactorSet.toFactorSet β
          (trivialMulDistribMulAction_smul (G := Group.Abelianization G₁ × Group.Abelianization G₂)
            (M := ℂˣ))).cohomologyClass =
        (IsFactorSet.toFactorSet α
          (trivialMulDistribMulAction_smul (G := G₁ × G₂) (M := ℂˣ))).cohomologyClass := by
  let c : schurMultiplierBilinear ℂ G₁ G₂ :=
    ⟨(IsFactorSet.toFactorSet α
      (trivialMulDistribMulAction_smul (G := G₁ × G₂) (M := ℂˣ))).cohomologyClass,
      (isBilinearCocycle_def G₁ G₂ α).mp hα⟩
  let cAb := (schurMultiplierBilinear_abelianization_equiv G₁ G₂).symm c
  obtain ⟨b, hb⟩ := (mem_schurMultiplierBilinear_iff ℂ (Group.Abelianization G₁)
    (Group.Abelianization G₂)).mp cAb.2
  let β : (Group.Abelianization G₁ × Group.Abelianization G₂) →
      (Group.Abelianization G₁ × Group.Abelianization G₂) → ℂˣ := fun x y ↦ b y.1 x.2
  have hfs : IsFactorSet β :=
    { cocycle := fun x y z ↦ by
        simp only [β, Prod.fst_mul, Prod.snd_mul, map_mul, MonoidHom.mul_apply]
        apply Additive.ofMul.injective
        simp only [ofMul_mul]
        abel
      one_left := fun x ↦ by simp [β] }
  have hfs_eq : IsFactorSet.toFactorSet β
      (trivialMulDistribMulAction_smul (G := Group.Abelianization G₁ × Group.Abelianization G₂)
        (M := ℂˣ)) = FactorSet.bilinearFactorSet (fun _ _ ↦ rfl) b := by
    refine FactorSet.ext fun ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ ↦ ?_
    rw [IsFactorSet.toFactorSet_apply, FactorSet.bilinearFactorSet_apply]
  have hβ_eq : (IsFactorSet.toFactorSet β
      (trivialMulDistribMulAction_smul (G := Group.Abelianization G₁ × Group.Abelianization G₂)
        (M := ℂˣ))).cohomologyClass = cAb.1 := by
    rw [hfs_eq, hb]
  refine ⟨β, hfs, ?_, ?_⟩
  · exact (isBilinearCocycle_iff (Group.Abelianization G₁) (Group.Abelianization G₂) β).mpr
      ⟨b, congrArg FactorSet.cohomologyClass hfs_eq.symm⟩
  · rw [hβ_eq, ← coe_schurMultiplierBilinear_abelianization_equiv]
    exact congrArg Subtype.val
      ((schurMultiplierBilinear_abelianization_equiv G₁ G₂).apply_symm_apply c)

/-- Surjectivity of the product abelianization projection `Abelianization.of.prodMap
Abelianization.of`. -/
theorem abelianization_prodMap_surjective (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    Function.Surjective (Group.Abelianization.of.prodMap Group.Abelianization.of :
      G₁ × G₂ → Group.Abelianization G₁ × Group.Abelianization G₂) :=
  Function.Surjective.prodMap
    (fun x ↦ Quot.inductionOn x fun g ↦ ⟨g, rfl⟩)
    (fun y ↦ Quot.inductionOn y fun h ↦ ⟨h, rfl⟩)

/-- **Abelianization lift irreducibility** (`Proj_Abelian.tex`, lines 1269–1270): if `η` is an
irreducible `β`-projective representation of `Abelianization G₁ × Abelianization G₂`, then
`η ∘ π` is an irreducible `comap π β`-projective representation of `G₁ × G₂`, where
`π = Abelianization.of.prodMap Abelianization.of`. -/
theorem isIrreducibleProjectiveRep_lift_abelianization {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {η : (Group.Abelianization G₁ × Group.Abelianization G₂) → V ≃ₗ[ℂ] V}
    {β : (Group.Abelianization G₁ × Group.Abelianization G₂) →
      (Group.Abelianization G₁ × Group.Abelianization G₂) → ℂˣ}
    (hη : IsProjectiveRep η β) (hirr : IsIrreducibleProjectiveRep η) :
    let π := Group.Abelianization.of.prodMap Group.Abelianization.of
    IsProjectiveRep (fun g : G₁ × G₂ ↦ η (π g)) (fun g₁ g₂ ↦ β (π g₁) (π g₂)) ∧
      IsIrreducibleProjectiveRep (fun g : G₁ × G₂ ↦ η (π g)) := by
  intro π
  exact ⟨hη.comp π,
    (isIrreducibleProjectiveRep_comp_iff π (abelianization_prodMap_surjective G₁ G₂) η).mpr hirr⟩

/-- **Cohomological lift of irreducible projective representations** (`Proj_Abelian.tex`,
lines 1269–1270): whenever `inf([β]) = [α]` and `η ∈ Irr^β`, a normalized unit rescaling of
`η ∘ (Abelianization.of.prodMap Abelianization.of)` is an irreducible `α`-projective
representation of `G₁ × G₂`. -/
theorem exists_irreducible_lift_abelianization_of_cohomologyClass_eq
    {G₁ G₂ : Type} [Group G₁] [Group G₂] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {η : (Group.Abelianization G₁ × Group.Abelianization G₂) → V ≃ₗ[ℂ] V}
    {β : (Group.Abelianization G₁ × Group.Abelianization G₂) →
      (Group.Abelianization G₁ × Group.Abelianization G₂) → ℂˣ}
    (hη : IsProjectiveRep η β) (hirr : IsIrreducibleProjectiveRep η)
    {α : (G₁ × G₂) → (G₁ × G₂) → ℂˣ} [IsFactorSet α]
    (hinf : (groupCohomology.map
        (A := Rep.ofMulDistribMulAction (Group.Abelianization G₁ × Group.Abelianization G₂) ℂˣ)
        (B := Rep.ofMulDistribMulAction (G₁ × G₂) ℂˣ)
        (Group.Abelianization.of.prodMap Group.Abelianization.of)
        (Rep.resOfMulDistribMulActionHom (Group.Abelianization.of.prodMap Group.Abelianization.of)
          (fun _ _ ↦ rfl)) 2).hom
        hη.cohomologyClass =
      (IsFactorSet.toFactorSet α
        (trivialMulDistribMulAction_smul (G := G₁ × G₂) (M := ℂˣ))).cohomologyClass) :
    let π := Group.Abelianization.of.prodMap Group.Abelianization.of
    ∃ c : G₁ × G₂ → ℂˣ, c 1 = 1 ∧
      IsProjectiveRep (fun g ↦ (η (π g)).trans (LinearEquiv.smulOfUnit (c g))) α ∧
      IsIrreducibleProjectiveRep (fun g ↦ (η (π g)).trans (LinearEquiv.smulOfUnit (c g))) := by
  intro π
  have heq : (IsFactorSet.toFactorSet α
      (trivialMulDistribMulAction_smul (G := G₁ × G₂) (M := ℂˣ))).cohomologyClass =
      (hη.comp π).cohomologyClass := by
    rw [(hη.comp π).cohomologyClass_def, ← hinf, hη.cohomologyClass_def,
      ← FactorSet.cohomologyClass_comap]
    congr 1
    ext ⟨_, _⟩
    rw [IsProjectiveRep.factorSet_apply, FactorSet.comap_apply, IsProjectiveRep.factorSet_apply]
  exact exists_isIrreducibleProjectiveRep_of_cohomologyClass_eq_comap π
    (abelianization_prodMap_surjective G₁ G₂) hη hirr heq

end AnyDirectProduct

/-! ### 2. Consequences `(1)–(2)` for Abelianizations of `p`-Groups (§5, lines 1303–1308) -/

section DirectProductConsequences

private theorem abelianization_comp_surjective {H Q : Type*} [Group H] [Group Q]
    (e : Group.Abelianization H ≃* Q) :
    Function.Surjective (e.toMonoidHom.comp Group.Abelianization.of) :=
  e.surjective.comp fun a ↦ Quot.inductionOn a fun g ↦ ⟨g, rfl⟩

private theorem abelianization_comp_ker_le {H Q : Type*} [Group H] [Group Q]
    (e : Group.Abelianization H ≃* Q) :
    (e.toMonoidHom.comp Group.Abelianization.of).ker ≤ commutator H := by
  intro g hg
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.map_eq_one_iff] at hg
  exact (Group.Abelianization.ker_of H).le hg

private noncomputable def quotientBilinearEquivOfAbelianization {H₁ H₂ Q₁ Q₂ : Type}
    [Group H₁] [Group H₂] [Group Q₁] [Group Q₂]
    (e₁ : Group.Abelianization H₁ ≃* Q₁) (e₂ : Group.Abelianization H₂ ≃* Q₂) :
    bilinearH2 (G₁ := Q₁) (G₂ := Q₂) (M := ℂˣ) (fun _ _ ↦ rfl) ≃+
      bilinearH2 (G₁ := H₁) (G₂ := H₂) (M := ℂˣ) (fun _ _ ↦ rfl) :=
  bilinearH2QuotientEquiv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (e₁.toMonoidHom.comp Group.Abelianization.of) (abelianization_comp_surjective e₁)
    (abelianization_comp_ker_le e₁)
    (e₂.toMonoidHom.comp Group.Abelianization.of) (abelianization_comp_surjective e₂)
    (abelianization_comp_ker_le e₂)

private theorem coe_quotientBilinearEquivOfAbelianization {H₁ H₂ Q₁ Q₂ : Type}
    [Group H₁] [Group H₂] [Group Q₁] [Group Q₂]
    (e₁ : Group.Abelianization H₁ ≃* Q₁) (e₂ : Group.Abelianization H₂ ≃* Q₂)
    (c : bilinearH2 (G₁ := Q₁) (G₂ := Q₂) (M := ℂˣ) (fun _ _ ↦ rfl)) :
    (quotientBilinearEquivOfAbelianization e₁ e₂ c :
      H2 (Rep.ofMulDistribMulAction (H₁ × H₂) ℂˣ)) =
      (groupCohomology.map
        (A := Rep.ofMulDistribMulAction (Q₁ × Q₂) ℂˣ)
        (B := Rep.ofMulDistribMulAction (H₁ × H₂) ℂˣ)
        ((e₁.toMonoidHom.comp Group.Abelianization.of).prodMap
          (e₂.toMonoidHom.comp Group.Abelianization.of))
        (Rep.resOfMulDistribMulActionHom
          ((e₁.toMonoidHom.comp Group.Abelianization.of).prodMap
            (e₂.toMonoidHom.comp Group.Abelianization.of)) (fun _ _ ↦ rfl)) 2).hom c.1 := by
  change (bilinearH2QuotientEquiv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (e₁.toMonoidHom.comp Group.Abelianization.of) (abelianization_comp_surjective e₁)
    (abelianization_comp_ker_le e₁)
    (e₂.toMonoidHom.comp Group.Abelianization.of) (abelianization_comp_surjective e₂)
    (abelianization_comp_ker_le e₂) c : H2 (Rep.ofMulDistribMulAction (H₁ × H₂) ℂˣ)) = _
  rw [bilinearH2QuotientEquiv_apply, coe_bilinearH2Pullback_apply]

private theorem exists_irreducible_pullback_of_cohomologyClass_eq {H₁ H₂ Q₁ Q₂ : Type}
    [Group H₁] [Group H₂] [Group Q₁] [Group Q₂]
    (e₁ : Group.Abelianization H₁ ≃* Q₁) (e₂ : Group.Abelianization H₂ ≃* Q₂)
    {V : Type} [AddCommGroup V] [Module ℂ V] {σ : (Q₁ × Q₂) → V ≃ₗ[ℂ] V}
    {β : (Q₁ × Q₂) → (Q₁ × Q₂) → ℂˣ} (hσ : IsProjectiveRep σ β)
    (hirrσ : IsIrreducibleProjectiveRep σ) {α : (H₁ × H₂) → (H₁ × H₂) → ℂˣ} [IsFactorSet α]
    (hinf : (groupCohomology.map
        (A := Rep.ofMulDistribMulAction (Q₁ × Q₂) ℂˣ)
        (B := Rep.ofMulDistribMulAction (H₁ × H₂) ℂˣ)
        ((e₁.toMonoidHom.comp Group.Abelianization.of).prodMap
          (e₂.toMonoidHom.comp Group.Abelianization.of))
        (Rep.resOfMulDistribMulActionHom
          ((e₁.toMonoidHom.comp Group.Abelianization.of).prodMap
            (e₂.toMonoidHom.comp Group.Abelianization.of)) (fun _ _ ↦ rfl)) 2).hom
        hσ.cohomologyClass =
      (IsFactorSet.toFactorSet α
        (trivialMulDistribMulAction_smul (G := H₁ × H₂) (M := ℂˣ))).cohomologyClass) :
    ∃ ρ : (H₁ × H₂) → V ≃ₗ[ℂ] V, IsProjectiveRep ρ α ∧ IsIrreducibleProjectiveRep ρ := by
  let π := (e₁.toMonoidHom.comp Group.Abelianization.of).prodMap
    (e₂.toMonoidHom.comp Group.Abelianization.of)
  have hπ : Function.Surjective π :=
    (abelianization_comp_surjective e₁).prodMap (abelianization_comp_surjective e₂)
  have heq : (IsFactorSet.toFactorSet α
      (trivialMulDistribMulAction_smul (G := H₁ × H₂) (M := ℂˣ))).cohomologyClass =
      (hσ.comp π).cohomologyClass := by
    rw [(hσ.comp π).cohomologyClass_def, ← hinf, hσ.cohomologyClass_def,
      ← FactorSet.cohomologyClass_comap]
    congr 1
    ext ⟨_, _⟩
    rw [IsProjectiveRep.factorSet_apply, FactorSet.comap_apply, IsProjectiveRep.factorSet_apply]
  obtain ⟨_, -, hρ, hirrρ⟩ := exists_isIrreducibleProjectiveRep_of_cohomologyClass_eq_comap π hπ
    hσ hirrσ heq
  exact ⟨_, hρ, hirrρ⟩

private noncomputable def bilinearH2OfCocycle {H₁ H₂ : Type} [Group H₁] [Group H₂]
    (α : (H₁ × H₂) → (H₁ × H₂) → ℂˣ) [IsFactorSet α] (hα : IsBilinearCocycle H₁ H₂ α) :
    bilinearH2 (G₁ := H₁) (G₂ := H₂) (M := ℂˣ) (fun _ _ ↦ rfl) :=
  ⟨(IsFactorSet.toFactorSet α
    (trivialMulDistribMulAction_smul (G := H₁ × H₂) (M := ℂˣ))).cohomologyClass,
    (mem_bilinearH2_iff _).mpr ((mem_schurMultiplierBilinear_iff ℂ H₁ H₂).mp
      ((isBilinearCocycle_def H₁ H₂ α).mp hα))⟩

private theorem exists_irreducible_pullback_of_quotient_eq {H₁ H₂ Q₁ Q₂ : Type}
    [Group H₁] [Group H₂] [Group Q₁] [Group Q₂]
    (e₁ : Group.Abelianization H₁ ≃* Q₁) (e₂ : Group.Abelianization H₂ ≃* Q₂)
    {V : Type} [AddCommGroup V] [Module ℂ V] {σ : (Q₁ × Q₂) → V ≃ₗ[ℂ] V}
    {β : (Q₁ × Q₂) → (Q₁ × Q₂) → ℂˣ} [IsFactorSet β]
    (hσ : IsProjectiveRep σ β) (hirrσ : IsIrreducibleProjectiveRep σ)
    {α : (H₁ × H₂) → (H₁ × H₂) → ℂˣ} [IsFactorSet α] (hα : IsBilinearCocycle H₁ H₂ α)
    (hβ : (IsFactorSet.toFactorSet β
      (trivialMulDistribMulAction_smul (G := Q₁ × Q₂) (M := ℂˣ))).cohomologyClass =
      ((quotientBilinearEquivOfAbelianization e₁ e₂).symm
        (bilinearH2OfCocycle α hα)).1) :
    ∃ ρ : (H₁ × H₂) → V ≃ₗ[ℂ] V, IsProjectiveRep ρ α ∧ IsIrreducibleProjectiveRep ρ := by
  let eqv := quotientBilinearEquivOfAbelianization e₁ e₂
  let c := bilinearH2OfCocycle α hα
  have hσ_class : hσ.cohomologyClass =
      (IsFactorSet.toFactorSet β
        (trivialMulDistribMulAction_smul (G := Q₁ × Q₂) (M := ℂˣ))).cohomologyClass := by
    rw [hσ.cohomologyClass_def]
    congr 1
    exact FactorSet.ext fun q ↦
      (hσ.factorSet_apply q).trans (IsFactorSet.toFactorSet_apply _ _ q).symm
  have hinf := congrArg Subtype.val (eqv.apply_symm_apply c)
  change (quotientBilinearEquivOfAbelianization e₁ e₂ (eqv.symm c) :
    H2 (Rep.ofMulDistribMulAction (H₁ × H₂) ℂˣ)) = c.1 at hinf
  rw [coe_quotientBilinearEquivOfAbelianization, ← hβ, ← hσ_class] at hinf
  exact exists_irreducible_pullback_of_cohomologyClass_eq e₁ e₂ hσ hirrσ hinf

/-- **Consequence `(1)`** (`Proj_Abelian.tex`, lines 1304–1305): if `H₁/H₁' ≃* G₁ p r` and
`H₂/H₂' ≃* G₁ p m`, then every bilinear `2`-cocycle `α` of `H₁ × H₂` with `p • [α] = 0` admits a
finite-dimensional irreducible `α`-projective representation of dimension `p ^ C.rank`, obtained
by inflating the §3.3 construction along the abelianization projections. -/
theorem exists_irreducible_of_abelianization_order_dvd_p (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} {m : Fin s → ℕ} (hr : ∀ i, 1 ≤ r i) (hm : ∀ j, 1 ≤ m j)
    {H₁ H₂ : Type} [Group H₁] [Group H₂]
    (e₁ : Group.Abelianization H₁ ≃* G₁ p r) (e₂ : Group.Abelianization H₂ ≃* G₁ p m)
    (α : (H₁ × H₂) → (H₁ × H₂) → ℂˣ) [IsFactorSet α]
    (hα : IsBilinearCocycle H₁ H₂ α)
    (hp : p • (IsFactorSet.toFactorSet α
      (trivialMulDistribMulAction_smul (G := H₁ × H₂) (M := ℂˣ))).cohomologyClass = 0) :
    ∃ (C : Matrix (Fin t) (Fin s) (ZMod p)) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : Module.Finite ℂ V) (ρ : (H₁ × H₂) → V ≃ₗ[ℂ] V),
      IsProjectiveRep ρ α ∧ IsIrreducibleProjectiveRep ρ ∧ Module.finrank ℂ V = p ^ C.rank := by
  let eqv := quotientBilinearEquivOfAbelianization e₁ e₂
  let c := bilinearH2OfCocycle α hα
  let cQ := eqv.symm c
  obtain ⟨bQ, hbQ⟩ := (mem_bilinearH2_iff _).mp cQ.2
  let β : (G₁ p r × G₁ p m) → (G₁ p r × G₁ p m) → ℂˣ := fun x y ↦ bQ y.1 x.2
  have hfs : IsFactorSet β :=
    { cocycle := fun x y z ↦ by
        simp only [β, Prod.fst_mul, Prod.snd_mul, map_mul, MonoidHom.mul_apply]
        apply Additive.ofMul.injective
        simp only [ofMul_mul]
        abel
      one_left := fun x ↦ by simp [β] }
  have hfs_eq : IsFactorSet.toFactorSet β
      (trivialMulDistribMulAction_smul (G := G₁ p r × G₁ p m) (M := ℂˣ)) =
      FactorSet.bilinearFactorSet (fun _ _ ↦ rfl) bQ := by
    refine FactorSet.ext fun ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ ↦ ?_
    rw [IsFactorSet.toFactorSet_apply, FactorSet.bilinearFactorSet_apply]
  have hβ_eq : (IsFactorSet.toFactorSet β
      (trivialMulDistribMulAction_smul (G := G₁ p r × G₁ p m) (M := ℂˣ))).cohomologyClass =
      cQ.1 := by rw [hfs_eq, hbQ]
  have hβ_bil : IsBilinearCocycle (G₁ p r) (G₁ p m) β :=
    (isBilinearCocycle_iff (G₁ p r) (G₁ p m) β).mpr
      ⟨bQ, congrArg FactorSet.cohomologyClass hfs_eq.symm⟩
  have hcp : p • c = 0 := Subtype.ext hp
  have hβp : p • (IsFactorSet.toFactorSet β
      (trivialMulDistribMulAction_smul (G := G₁ p r × G₁ p m)
        (M := ℂˣ))).cohomologyClass = 0 := by
    rw [hβ_eq]
    exact congrArg Subtype.val ((map_nsmul eqv.symm p c).symm.trans (by rw [hcp, map_zero]))
  obtain ⟨C, V, _, _, _, σ, hσ, hirrσ, hdim⟩ :=
    exists_irreducible_of_general_order_dvd_p p hr hm β hβ_bil hβp
  obtain ⟨ρ, hρ, hirrρ⟩ := exists_irreducible_pullback_of_quotient_eq e₁ e₂ hσ hirrσ hα hβ_eq
  exact ⟨C, V, inferInstance, inferInstance, inferInstance, ρ, hρ, hirrρ, hdim⟩

/-- **Consequence `(2)` (torsion part)** (`Proj_Abelian.tex`, line 1307): whenever
`H₂/H₂' ≃* G₂ p s` (`≅ (ℤ/pℤ)^s`), every bilinear `2`-cocycle `α` of `H₁ × H₂` has cohomology
order dividing `p` (`p • [α] = 0`). -/
theorem nsmul_cohomologyClass_eq_zero_of_abelianization_elementary (p : ℕ) [Fact p.Prime]
    {t s : ℕ} {r : Fin t → ℕ} {H₁ H₂ : Type} [Group H₁] [Group H₂]
    (e₁ : Group.Abelianization H₁ ≃* G₁ p r) (e₂ : Group.Abelianization H₂ ≃* G₂ p s)
    (α : (H₁ × H₂) → (H₁ × H₂) → ℂˣ) [IsFactorSet α]
    (hα : IsBilinearCocycle H₁ H₂ α) :
    p • (IsFactorSet.toFactorSet α
      (trivialMulDistribMulAction_smul (G := H₁ × H₂) (M := ℂˣ))).cohomologyClass = 0 := by
  let eqv := quotientBilinearEquivOfAbelianization e₁ e₂
  let c := bilinearH2OfCocycle α hα
  obtain ⟨bQ, hbQ⟩ := (mem_bilinearH2_iff _).mp (eqv.symm c).2
  have hbQ_pow : p • Additive.ofMul bQ = 0 := by
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_ofMul, toMul_zero]
    apply DFunLike.ext; intro x; apply DFunLike.ext; intro y
    have hyp : y ^ p = 1 := funext fun j ↦
      Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
    change (bQ ^ p) x y = 1
    rw [MonoidHom.pow_apply, MonoidHom.pow_apply, ← map_pow, hyp, map_one]
  have hcQ_zero : p • (eqv.symm c) = 0 := by
    apply Subtype.ext
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, ← hbQ, ← bilinearH2Hom_apply, ← map_nsmul,
      hbQ_pow, map_zero]
  have hc_zero : p • c = 0 := by
    rw [← eqv.apply_symm_apply c, ← map_nsmul, hcQ_zero, map_zero]
  exact congrArg Subtype.val hc_zero

/-- **Consequence `(2)` (existence part)** (`Proj_Abelian.tex`, lines 1307–1308): if
`H₁/H₁' ≃* G₁ p r` and `H₂/H₂' ≃* G₂ p s`, then every bilinear `2`-cocycle `α` of `H₁ × H₂` is
cohomologous to the inflation of `bilinearCocycleOfMatrix p hr C` and admits an irreducible
`α`-projective representation of dimension `p ^ C.rank` lifted from §3.1. -/
theorem exists_irreducible_of_abelianization_elementary (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) {H₁ H₂ : Type} [Group H₁] [Group H₂]
    (e₁ : Group.Abelianization H₁ ≃* G₁ p r) (e₂ : Group.Abelianization H₂ ≃* G₂ p s)
    (α : (H₁ × H₂) → (H₁ × H₂) → ℂˣ) [IsFactorSet α]
    (hα : IsBilinearCocycle H₁ H₂ α) :
    ∃ (C : Matrix (Fin t) (Fin s) (ZMod p)) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : Module.Finite ℂ V) (ρ : (H₁ × H₂) → V ≃ₗ[ℂ] V),
      IsProjectiveRep ρ α ∧ IsIrreducibleProjectiveRep ρ ∧ Module.finrank ℂ V = p ^ C.rank := by
  let cQ := (quotientBilinearEquivOfAbelianization e₁ e₂).symm (bilinearH2OfCocycle α hα)
  let cQ' : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) :=
    ⟨cQ.1, (mem_schurMultiplierBilinear_iff ℂ (G₁ p r) (G₂ p s)).mpr
      ((mem_bilinearH2_iff _).mp cQ.2)⟩
  let C := schurMultiplierBilinearMatrixEquiv p hr cQ'
  have hC_eq : (IsFactorSet.toFactorSet (bilinearCocycleOfMatrix p hr C)
      (trivialMulDistribMulAction_smul (G := AbelianPProd p r s) (M := ℂˣ))).cohomologyClass =
      cQ.1 :=
    (coe_schurMultiplierBilinearMatrixEquiv_symm p hr C).symm.trans
      (congrArg Subtype.val ((schurMultiplierBilinearMatrixEquiv p hr).symm_apply_apply cQ'))
  obtain ⟨ρ, hρ, hirrρ⟩ := exists_irreducible_pullback_of_quotient_eq e₁ e₂
    (isProjectiveRep_rrefIndRep p hr C) (isIrreducibleProjectiveRep_rrefIndRep p hr C) hα hC_eq
  exact ⟨C, _, inferInstance, inferInstance, inferInstance, ρ, hρ, hirrρ,
    finrank_rrefIndRep p r C⟩

end DirectProductConsequences

/-! ### 3. Nilpotency-Class-2 `p`-Group Example (`Proj_Abelian.tex`, lines 1310–1334) -/

section NilpotencyClass2Example

private theorem nilpotencyClass_eq_two_of_commutator {G : Type*} [Group G]
    (hne : commutator G ≠ ⊥) (hle : commutator G ≤ Subgroup.center G) :
    Group.nilpotencyClass G = 2 := by
  have htop : Subgroup.upperCentralSeries G 2 = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro x
    rw [Subgroup.mem_upperCentralSeries_succ_iff]
    intro y
    rw [Subgroup.upperCentralSeries_one]
    exact hle (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
  have hnil : Group.IsNilpotent G := ⟨2, htop⟩
  have hle2 : Group.nilpotencyClass G ≤ 2 :=
    Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp htop
  have hnot1 : ¬ Group.nilpotencyClass G ≤ 1 := by
    rw [Group.IsNilpotent.nilpotencyClass_le_one_iff, ← commutator_eq_bot_iff]
    exact hne
  omega

/-- First nilpotency-class-2 `p`-group `G₁ = ⟨x₁, x₂ | [x₁, x₂] = z, x_i^{p^r} = z^{p^r} = 1⟩`,
realized as `TauCeti.HeisenbergGroup (ZMod (p ^ r))` (`Proj_Abelian.tex`, line 1313). -/
abbrev Ex5G₁ (p r : ℕ) : Type := TauCeti.HeisenbergGroup (ZMod (p ^ r))

/-- Generator `x₁` of `Ex5G₁ p r`. -/
def ex5x1 (p r : ℕ) : Ex5G₁ p r := ⟨1, 0, 0⟩

/-- Generator `x₂` of `Ex5G₁ p r`. -/
def ex5x2 (p r : ℕ) : Ex5G₁ p r := ⟨0, 1, 0⟩

/-- Central commutator generator `z = [x₁, x₂]` of `Ex5G₁ p r`. -/
def ex5z (p r : ℕ) : Ex5G₁ p r := ⟨0, 0, 1⟩

/-- Definitional unfolding of `ex5x1`. -/
theorem ex5x1_def (p r : ℕ) : ex5x1 p r = (⟨1, 0, 0⟩ : Ex5G₁ p r) := by rfl

/-- Definitional unfolding of `ex5x2`. -/
theorem ex5x2_def (p r : ℕ) : ex5x2 p r = (⟨0, 1, 0⟩ : Ex5G₁ p r) := by rfl

/-- Definitional unfolding of `ex5z`. -/
theorem ex5z_def (p r : ℕ) : ex5z p r = (⟨0, 0, 1⟩ : Ex5G₁ p r) := by rfl

/-- Presentation relation `[x₁, x₂] = z` in `Ex5G₁ p r`. -/
theorem ex5x1_comm_ex5x2 (p r : ℕ) : ⁅ex5x1 p r, ex5x2 p r⁆ = ex5z p r := by
  rw [HeisenbergGroup.commutatorElement_eq]
  ext <;> simp [ex5x1_def, ex5x2_def, ex5z_def]

/-- Presentation relation `x₁^{p^r} = 1` in `Ex5G₁ p r`. -/
theorem ex5x1_pow (p r : ℕ) : ex5x1 p r ^ (p ^ r) = 1 := by
  rw [HeisenbergGroup.pow_eq]
  ext <;> simp [ex5x1_def, nsmul_eq_mul]

/-- Presentation relation `x₂^{p^r} = 1` in `Ex5G₁ p r`. -/
theorem ex5x2_pow (p r : ℕ) : ex5x2 p r ^ (p ^ r) = 1 := by
  rw [HeisenbergGroup.pow_eq]
  ext <;> simp [ex5x2_def, nsmul_eq_mul]

/-- Presentation relation `z^{p^r} = 1` in `Ex5G₁ p r`. -/
theorem ex5z_pow (p r : ℕ) : ex5z p r ^ (p ^ r) = 1 := by
  rw [HeisenbergGroup.pow_eq]
  ext <;> simp [ex5z_def, nsmul_eq_mul]

/-- `Ex5G₁ p r` is a finite `p`-group of order `p ^ (3 * r)`. -/
theorem isPGroup_ex5G₁ (p r : ℕ) [Fact p.Prime] : IsPGroup p (Ex5G₁ p r) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  refine IsPGroup.of_card (n := 3 * r) ?_
  rw [HeisenbergGroup.card_eq, Nat.card_zmod, pow_mul']

/-- The commutator subgroup of `Ex5G₁ p r` is non-trivial when `1 ≤ r`. -/
theorem commutator_ex5G₁_ne_bot (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    commutator (Ex5G₁ p r) ≠ ⊥ := by
  intro hbot
  have hmem : ex5z p r ∈ commutator (Ex5G₁ p r) := by
    rw [← ex5x1_comm_ex5x2]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [hbot, Subgroup.mem_bot] at hmem
  have h10 : ((1 : ℕ) : ZMod (p ^ r)) = 0 := by
    simpa [ex5z_def] using congrArg HeisenbergGroup.z hmem
  have hgt : 1 < p ^ r := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
  have hv := congrArg ZMod.val h10
  rw [ZMod.val_natCast_of_lt hgt, ZMod.val_zero] at hv
  omega

/-- Every commutator of `Ex5G₁ p r` is central (`commutator (Ex5G₁ p r) ≤ center (Ex5G₁ p r)`). -/
theorem commutator_ex5G₁_le_center (p r : ℕ) :
    commutator (Ex5G₁ p r) ≤ Subgroup.center (Ex5G₁ p r) := by
  rw [HeisenbergGroup.commutator_eq_zAxis]
  exact HeisenbergGroup.zAxis_le_center

/-- `Ex5G₁ p r` has nilpotency class `2` when `1 ≤ r` and `p` is prime. -/
theorem nilpotencyClass_ex5G₁ (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    Group.nilpotencyClass (Ex5G₁ p r) = 2 :=
  nilpotencyClass_eq_two_of_commutator (commutator_ex5G₁_ne_bot p r hr)
    (commutator_ex5G₁_le_center p r)

private def heisenbergAbToG₁ (p r : ℕ) :
    Multiplicative (ZMod (p ^ r) × ZMod (p ^ r)) ≃* G₁ p ![r, r] where
  toFun v i := match i with
    | ⟨0, _⟩ => Multiplicative.ofAdd v.toAdd.1
    | ⟨1, _⟩ => Multiplicative.ofAdd v.toAdd.2
  invFun a := Multiplicative.ofAdd ((a 0).toAdd, (a 1).toAdd)
  left_inv _ := Multiplicative.toAdd.injective (Prod.ext rfl rfl)
  right_inv _ := funext fun i ↦ by fin_cases i <;> rfl
  map_mul' _ _ := funext fun i ↦ by fin_cases i <;> rfl

/-- Abelianization isomorphism `Abelianization (Ex5G₁ p r) ≃* G₁ p ![r, r]`
(`Proj_Abelian.tex`, lines 1313, 1320). -/
noncomputable def ex5G₁AbEquiv (p r : ℕ) : Group.Abelianization (Ex5G₁ p r) ≃* G₁ p ![r, r] :=
  TauCeti.HeisenbergGroup.abelianizationMulEquiv.trans (heisenbergAbToG₁ p r)

/-- Evaluation of `ex5G₁AbEquiv` on `Abelianization.of g`. -/
@[simp] theorem ex5G₁AbEquiv_of (p r : ℕ) (g : Ex5G₁ p r) :
    ex5G₁AbEquiv p r (Group.Abelianization.of g) = fun i : Fin 2 ↦ match i with
      | ⟨0, _⟩ => Multiplicative.ofAdd g.x
      | ⟨1, _⟩ => Multiplicative.ofAdd g.y := by
  change heisenbergAbToG₁ p r
    (TauCeti.HeisenbergGroup.abelianizationMulEquiv (Group.Abelianization.of g)) = _
  rw [TauCeti.HeisenbergGroup.abelianizationMulEquiv_of]
  funext i; fin_cases i <;> rfl

/-- Image of `ex5x1` in `G₁ p ![r, r]` is `xGen p ![r, r] 0`. -/
theorem ex5G₁AbEquiv_x1 (p r : ℕ) :
    ex5G₁AbEquiv p r (Group.Abelianization.of (ex5x1 p r)) = xGen p ![r, r] 0 := by
  funext i; fin_cases i <;> (simp [ex5x1_def, xGen_apply]; rfl)

/-- Image of `ex5x2` in `G₁ p ![r, r]` is `xGen p ![r, r] 1`. -/
theorem ex5G₁AbEquiv_x2 (p r : ℕ) :
    ex5G₁AbEquiv p r (Group.Abelianization.of (ex5x2 p r)) = xGen p ![r, r] 1 := by
  funext i; fin_cases i <;> (simp [ex5x2_def, xGen_apply]; rfl)

/-- Image of the central commutator `ex5z` in `G₁ p ![r, r]` is `1`. -/
theorem ex5G₁AbEquiv_z (p r : ℕ) :
    ex5G₁AbEquiv p r (Group.Abelianization.of (ex5z p r)) = 1 := by
  funext i; fin_cases i <;> (simp [ex5z_def]; rfl)

private theorem one_sub_prime_pow (p m : ℕ) :
    (1 - (p : ZMod (p ^ 2))) ^ m = 1 - (m : ZMod (p ^ 2)) * p := by
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ _ m, ih, Nat.cast_add, Nat.cast_one]
    calc (1 - (m : ZMod (p ^ 2)) * p) * (1 - p)
        = 1 - ((m : ZMod (p ^ 2)) + 1) * p + m * (p * p) := by ring
      _ = 1 - ((m : ZMod (p ^ 2)) + 1) * p := by rw [hp2, mul_zero, add_zero]

private theorem one_sub_prime_pow_prime (p : ℕ) :
    (1 - (p : ZMod (p ^ 2))) ^ p = 1 := by
  rw [one_sub_prime_pow, ← Nat.cast_mul, ← sq, ZMod.natCast_self, sub_zero]

private theorem one_sub_prime_pow_mod (p : ℕ) (k : ZMod p) (m : ℕ)
    (hm : (m : ZMod p) = k) :
    (1 - (p : ZMod (p ^ 2))) ^ m = (1 - (p : ZMod (p ^ 2))) ^ k.val := by
  have hm_eq : m % p = k.val := by
    have h := congrArg ZMod.val hm
    rwa [ZMod.val_natCast] at h
  conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, one_sub_prime_pow_prime, one_pow,
    one_mul, hm_eq]

/-- Action `Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod (p ^ 2)))` sending
`ofAdd k₂ ↦ (ofAdd k₁ ↦ ofAdd ((1 - p) ^ k₂.val * k₁))` (valid for all primes `p`, including
`p = 2`). -/
def ex5Aut (p : ℕ) [Fact p.Prime] :
    Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod (p ^ 2))) :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  { toFun := fun k₂ ↦
      { toFun := fun k₁ ↦
          Multiplicative.ofAdd ((1 - (p : ZMod (p ^ 2))) ^ k₂.toAdd.val * k₁.toAdd)
        invFun := fun k₁ ↦
          Multiplicative.ofAdd ((1 - (p : ZMod (p ^ 2))) ^ (-k₂.toAdd).val * k₁.toAdd)
        left_inv := fun k₁ ↦ by
          apply Multiplicative.toAdd.injective
          simp only [toAdd_ofAdd, ← mul_assoc, ← pow_add]
          rw [one_sub_prime_pow_mod p 0 ((-k₂.toAdd).val + k₂.toAdd.val) (by simp)]
          simp [ZMod.val_zero]
        right_inv := fun k₁ ↦ by
          apply Multiplicative.toAdd.injective
          simp only [toAdd_ofAdd, ← mul_assoc, ← pow_add]
          rw [one_sub_prime_pow_mod p 0 (k₂.toAdd.val + (-k₂.toAdd).val) (by simp)]
          simp [ZMod.val_zero]
        map_mul' := fun a b ↦ by
          apply Multiplicative.toAdd.injective
          simp [mul_add] }
    map_one' := MulEquiv.ext fun k₁ ↦ by simp
    map_mul' := fun a b ↦ MulEquiv.ext fun k₁ ↦ by
      apply Multiplicative.toAdd.injective
      simp only [MulAut.mul_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd, toAdd_mul]
      rw [← mul_assoc, ← pow_add,
        ← one_sub_prime_pow_mod p (a.toAdd + b.toAdd) (a.toAdd.val + b.toAdd.val) (by simp)] }

/-- Evaluation of `ex5Aut`. -/
@[simp] theorem ex5Aut_apply (p : ℕ) [Fact p.Prime] (k₂ : ZMod p) (k₁ : ZMod (p ^ 2)) :
    ex5Aut p (Multiplicative.ofAdd k₂) (Multiplicative.ofAdd k₁) =
      Multiplicative.ofAdd ((1 - (p : ZMod (p ^ 2))) ^ k₂.val * k₁) := by
  rfl

/-- Second nilpotency-class-2 `p`-group `G₂ = ⟨y₁, y₂ | [y₁, y₂] = y₁^p, y₁^{p²} = y₂^p = 1⟩`,
realized as `Multiplicative (ZMod (p ^ 2)) ⋊[ex5Aut p] Multiplicative (ZMod p)`
(`Proj_Abelian.tex`, line 1314). -/
abbrev Ex5G₂ (p : ℕ) [Fact p.Prime] : Type :=
  Multiplicative (ZMod (p ^ 2)) ⋊[ex5Aut p] Multiplicative (ZMod p)

/-- Generator `y₁` of `Ex5G₂ p` of order `p ^ 2`. -/
def ex5y1 (p : ℕ) [Fact p.Prime] : Ex5G₂ p :=
  SemidirectProduct.inl (Multiplicative.ofAdd 1)

/-- Generator `y₂` of `Ex5G₂ p` of order `p`. -/
def ex5y2 (p : ℕ) [Fact p.Prime] : Ex5G₂ p :=
  SemidirectProduct.inr (Multiplicative.ofAdd 1)

/-- Definitional unfolding of `ex5y1`. -/
theorem ex5y1_def (p : ℕ) [Fact p.Prime] :
    ex5y1 p = SemidirectProduct.inl (Multiplicative.ofAdd 1) := by rfl

/-- Definitional unfolding of `ex5y2`. -/
theorem ex5y2_def (p : ℕ) [Fact p.Prime] :
    ex5y2 p = SemidirectProduct.inr (Multiplicative.ofAdd 1) := by rfl

/-- Presentation relation `y₁^{p²} = 1` in `Ex5G₂ p`. -/
theorem ex5y1_pow (p : ℕ) [Fact p.Prime] : ex5y1 p ^ (p ^ 2) = 1 := by
  rw [ex5y1_def, ← map_pow]
  have h1 : (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ (p ^ 2) = 1 := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero]
  rw [h1, map_one]

/-- Presentation relation `y₂^p = 1` in `Ex5G₂ p`. -/
theorem ex5y2_pow (p : ℕ) [Fact p.Prime] : ex5y2 p ^ p = 1 := by
  rw [ex5y2_def, ← map_pow]
  have h1 : (Multiplicative.ofAdd (1 : ZMod p)) ^ p = 1 := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero]
  rw [h1, map_one]

/-- Presentation relation `[y₁, y₂] = y₁^p` in `Ex5G₂ p`. -/
theorem ex5y1_comm_ex5y2 (p : ℕ) [Fact p.Prime] :
    ⁅ex5y1 p, ex5y2 p⁆ = ex5y1 p ^ p := by
  have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
  rw [commutatorElement_def, ex5y1_def, ex5y2_def, ← map_pow]
  ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      SemidirectProduct.left_inr, SemidirectProduct.right_inr, mul_one, map_one, MulAut.one_apply,
      inv_one, ← ofAdd_neg, one_mul]
    rw [ex5Aut_apply, ← ofAdd_add, ← ofAdd_nsmul, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul,
      mul_one, h1, pow_one]
    ring
  · rw [SemidirectProduct.right_inl, toAdd_one]
    simp

/-- `Ex5G₂ p` is a finite `p`-group of order `p ^ 3`. -/
theorem isPGroup_ex5G₂ (p : ℕ) [Fact p.Prime] : IsPGroup p (Ex5G₂ p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  refine IsPGroup.of_card (n := 3) ?_
  rw [SemidirectProduct.card, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  ring

private theorem pow_prime_ex5y1_eq (p : ℕ) [Fact p.Prime] :
    ex5y1 p ^ p = SemidirectProduct.inl (Multiplicative.ofAdd (p : ZMod (p ^ 2))) := by
  rw [ex5y1_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

private theorem inl_mul_prime_mem_center (p : ℕ) [Fact p.Prime] (c : ZMod (p ^ 2)) :
    (SemidirectProduct.inl (Multiplicative.ofAdd (c * (p : ZMod (p ^ 2)))) : Ex5G₂ p) ∈
      Subgroup.center (Ex5G₂ p) := by
  rw [Subgroup.mem_center_iff]
  intro ⟨a, b⟩
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective b
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
  ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply, ex5Aut_apply, ← ofAdd_add,
      toAdd_ofAdd, one_sub_prime_pow]
    calc a + (1 - (b.val : ZMod (p ^ 2)) * p) * (c * p)
        = c * p + a - (b.val : ZMod (p ^ 2)) * c * (p * p) := by ring
      _ = c * p + a := by rw [hp2, mul_zero, sub_zero]
  · simp

/-- Quotient homomorphism `Ex5G₂ p →* G₂ p 2` sending `y₁ ↦ yGen 0` and `y₂ ↦ yGen 1`. -/
def ex5G₂Proj (p : ℕ) [Fact p.Prime] : Ex5G₂ p →* G₂ p 2 where
  toFun g j := if j = 0 then
    Multiplicative.ofAdd (castToZModP p (by decide : 1 ≤ 2) g.left.toAdd) else g.right
  map_one' := funext fun j ↦ by fin_cases j <;> simp
  map_mul' g h := funext fun j ↦ by
    fin_cases j
    · change Multiplicative.ofAdd (castToZModP p _ (g * h).left.toAdd) =
        Multiplicative.ofAdd (castToZModP p _ g.left.toAdd) *
          Multiplicative.ofAdd (castToZModP p _ h.left.toAdd)
      rw [SemidirectProduct.mul_left, toAdd_mul, ← ofAdd_add]
      congr 1
      obtain ⟨r, hr⟩ := Multiplicative.ofAdd.surjective g.right
      obtain ⟨l, hl⟩ := Multiplicative.ofAdd.surjective h.left
      rw [← hr, ← hl, ex5Aut_apply, toAdd_ofAdd, toAdd_ofAdd, one_sub_prime_pow, map_add, map_mul,
        map_sub, map_one, map_mul, map_natCast, castToZModP_natCast, ZMod.natCast_self,
        mul_zero, sub_zero, one_mul]
    · simp

/-- Evaluation of `ex5G₂Proj`. -/
@[simp] theorem ex5G₂Proj_apply (p : ℕ) [Fact p.Prime] (g : Ex5G₂ p) (j : Fin 2) :
    ex5G₂Proj p g j = if j = 0 then
      Multiplicative.ofAdd (castToZModP p (by decide : 1 ≤ 2) g.left.toAdd) else g.right := by
  rfl

/-- `ex5G₂Proj` is surjective. -/
theorem ex5G₂Proj_surjective (p : ℕ) [Fact p.Prime] : Function.Surjective (ex5G₂Proj p) := by
  intro b
  refine ⟨⟨Multiplicative.ofAdd ((b 0).toAdd.val : ZMod (p ^ 2)), b 1⟩, funext fun j ↦ ?_⟩
  fin_cases j <;> simp

/-- Kernel of `ex5G₂Proj` equals `Subgroup.closure {ex5y1 p ^ p}` and coincides with
`commutator (Ex5G₂ p)`. -/
theorem ker_ex5G₂Proj (p : ℕ) [Fact p.Prime] :
    (ex5G₂Proj p).ker = Subgroup.closure {ex5y1 p ^ p} := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · intro g hg
    rw [MonoidHom.mem_ker] at hg
    have h0 : castToZModP p (by decide : 1 ≤ 2) g.left.toAdd = 0 := by
      have h := congrArg Multiplicative.toAdd (congrFun hg 0)
      simpa using h
    have h1 : g.right = 1 := by simpa using congrFun hg 1
    have hval : (g.left.toAdd.val : ZMod p) = 0 := by
      rwa [← ZMod.natCast_zmod_val g.left.toAdd, castToZModP_natCast] at h0
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff g.left.toAdd.val p).mp hval
    have hg_eq : g = (ex5y1 p ^ p) ^ q := by
      rw [pow_prime_ex5y1_eq, ← map_pow]
      ext
      · simp only [SemidirectProduct.left_inl, ← ofAdd_nsmul, nsmul_eq_mul]
        congr 1; apply Multiplicative.toAdd.injective; rw [toAdd_ofAdd]
        have hnat : ((q * p : ℕ) : ZMod (p ^ 2)) = g.left.toAdd := by
          rw [mul_comm, ← hq, ZMod.natCast_zmod_val]
        simpa [Nat.cast_mul, mul_comm] using hnat.symm
      · rw [SemidirectProduct.right_inl, h1, toAdd_one]
    rw [hg_eq]
    exact Subgroup.pow_mem _ (Subgroup.subset_closure rfl) _
  · rintro _ rfl
    rw [SetLike.mem_coe, MonoidHom.mem_ker, pow_prime_ex5y1_eq]
    ext j; fin_cases j <;> simp

/-- `commutator (Ex5G₂ p) = Subgroup.closure {ex5y1 p ^ p}`. -/
theorem commutator_ex5G₂_eq (p : ℕ) [Fact p.Prime] :
    commutator (Ex5G₂ p) = Subgroup.closure {ex5y1 p ^ p} := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · rw [← ker_ex5G₂Proj p]
    exact Group.Abelianization.commutator_le_ker (ex5G₂Proj p)
  · rintro _ rfl
    rw [← ex5y1_comm_ex5y2]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The commutator subgroup of `Ex5G₂ p` is non-trivial. -/
theorem commutator_ex5G₂_ne_bot (p : ℕ) [Fact p.Prime] :
    commutator (Ex5G₂ p) ≠ ⊥ := by
  intro hbot
  have hmem : ex5y1 p ^ p ∈ commutator (Ex5G₂ p) := by
    rw [commutator_ex5G₂_eq]; exact Subgroup.subset_closure rfl
  rw [hbot, Subgroup.mem_bot, pow_prime_ex5y1_eq] at hmem
  have hp0 : (p : ZMod (p ^ 2)) = 0 := by
    simpa using congrArg (fun x : Ex5G₂ p ↦ x.left.toAdd) hmem
  have hlt : p < p ^ 2 := by
    have h1 : 1 < p := (Fact.out : p.Prime).one_lt
    nlinarith
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  have hv := congrArg ZMod.val hp0
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
  exact (Fact.out : p.Prime).ne_zero hv

/-- Every commutator of `Ex5G₂ p` is central (`commutator (Ex5G₂ p) ≤ center (Ex5G₂ p)`). -/
theorem commutator_ex5G₂_le_center (p : ℕ) [Fact p.Prime] :
    commutator (Ex5G₂ p) ≤ Subgroup.center (Ex5G₂ p) := by
  rw [commutator_ex5G₂_eq, Subgroup.closure_le]
  rintro _ rfl
  rw [pow_prime_ex5y1_eq]
  simpa using inl_mul_prime_mem_center p 1

/-- `Ex5G₂ p` has nilpotency class `2` for every prime `p` (including `p = 2`). -/
theorem nilpotencyClass_ex5G₂ (p : ℕ) [Fact p.Prime] :
    Group.nilpotencyClass (Ex5G₂ p) = 2 :=
  nilpotencyClass_eq_two_of_commutator (commutator_ex5G₂_ne_bot p)
    (commutator_ex5G₂_le_center p)

/-- Abelianization isomorphism `Abelianization (Ex5G₂ p) ≃* G₂ p 2`
(`Proj_Abelian.tex`, lines 1314, 1320). -/
noncomputable def ex5G₂AbEquiv (p : ℕ) [Fact p.Prime] : Group.Abelianization (Ex5G₂ p) ≃* G₂ p 2 :=
  (QuotientGroup.quotientMulEquivOfEq
    ((commutator_ex5G₂_eq p).trans (ker_ex5G₂Proj p).symm)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (ex5G₂Proj p) (ex5G₂Proj_surjective p))

/-- Evaluation of `ex5G₂AbEquiv` on `Abelianization.of g`. -/
@[simp] theorem ex5G₂AbEquiv_of (p : ℕ) [Fact p.Prime] (g : Ex5G₂ p) :
    ex5G₂AbEquiv p (Group.Abelianization.of g) = ex5G₂Proj p g := by rfl

/-- Image of `ex5y1` in `G₂ p 2` is `yGen p 2 0`. -/
theorem ex5G₂AbEquiv_y1 (p : ℕ) [Fact p.Prime] :
    ex5G₂AbEquiv p (Group.Abelianization.of (ex5y1 p)) = yGen p 2 0 := by
  funext j; fin_cases j <;> simp [ex5y1_def, yGen_apply]

/-- Image of `ex5y2` in `G₂ p 2` is `yGen p 2 1`. -/
theorem ex5G₂AbEquiv_y2 (p : ℕ) [Fact p.Prime] :
    ex5G₂AbEquiv p (Group.Abelianization.of (ex5y2 p)) = yGen p 2 1 := by
  funext j; fin_cases j <;> simp [ex5y2_def, yGen_apply]

/-- Positivity of exponents `![r, r]` when `1 ≤ r`. -/
theorem hr_ex5 (r : ℕ) (hr : 1 ≤ r) : ∀ i : Fin 2, 1 ≤ (![r, r] : Fin 2 → ℕ) i := by
  intro i; fin_cases i <;> exact hr

/-- Canonical projection `Ex5G₁ p r × Ex5G₂ p →* AbelianPProd p ![r, r] 2` factoring through
the abelianization `Ex5G₁/Ex5G₁' × Ex5G₂/Ex5G₂'`. -/
noncomputable def ex5ProdProj (p r : ℕ) [Fact p.Prime] :
    (Ex5G₁ p r × Ex5G₂ p) →* AbelianPProd p ![r, r] 2 :=
  ((ex5G₁AbEquiv p r).toMonoidHom.comp Group.Abelianization.of).prodMap
    ((ex5G₂AbEquiv p).toMonoidHom.comp Group.Abelianization.of)

/-- Evaluation of `ex5ProdProj`. -/
@[simp] theorem ex5ProdProj_apply (p r : ℕ) [Fact p.Prime] (g : Ex5G₁ p r × Ex5G₂ p) :
    ex5ProdProj p r g =
      (ex5G₁AbEquiv p r (Group.Abelianization.of g.1),
        ex5G₂AbEquiv p (Group.Abelianization.of g.2)) := by
  rfl

/-- `ex5ProdProj` is surjective. -/
theorem ex5ProdProj_surjective (p r : ℕ) [Fact p.Prime] :
    Function.Surjective (ex5ProdProj p r) :=
  (abelianization_comp_surjective (ex5G₁AbEquiv p r)).prodMap
    (abelianization_comp_surjective (ex5G₂AbEquiv p))

/-- Bilinear `2`-cocycle `(1)` on `Ex5G₁ p r × Ex5G₂ p` (`Proj_Abelian.tex`, line 1320):
`α(x₁^{m₁}x₂^{m₂}y₁^{k₁}y₂^{k₂}z^m, x₁^{m₁'}x₂^{m₂'}y₁^{k₁'}y₂^{k₂'}z^n) = ξ^{m₁'(k₁+k₂)}`. -/
noncomputable def ex5Cocycle1 (p : ℕ) {r : ℕ} (hr : 1 ≤ r) [Fact p.Prime]
    (g g' : Ex5G₁ p r × Ex5G₂ p) : ℂˣ :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  xi p ^ (castToZModP p hr g'.1.x *
    (castToZModP p (by decide : 1 ≤ 2) g.2.left.toAdd + g.2.right.toAdd)).val

/-- Definitional unfolding of `ex5Cocycle1`. -/
theorem ex5Cocycle1_def (p : ℕ) {r : ℕ} (hr : 1 ≤ r) [Fact p.Prime]
    (g g' : Ex5G₁ p r × Ex5G₂ p) :
    ex5Cocycle1 p hr g g' =
      xi p ^ (castToZModP p hr g'.1.x *
        (castToZModP p (by decide : 1 ≤ 2) g.2.left.toAdd + g.2.right.toAdd)).val := by
  rfl

/-- `ex5Cocycle1` is the inflation along `ex5ProdProj` of `example1Matrix1 p`. -/
theorem ex5Cocycle1_eq_bilinearCocycleOfMatrix (p : ℕ) {r : ℕ} (hr : 1 ≤ r) [Fact p.Prime]
    (g g' : Ex5G₁ p r × Ex5G₂ p) :
    ex5Cocycle1 p hr g g' =
      bilinearCocycleOfMatrix p (hr_ex5 r hr) (example1Matrix1 p)
        (ex5ProdProj p r g) (ex5ProdProj p r g') := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [ex5Cocycle1_def, ex5ProdProj_apply, ex5ProdProj_apply,
    bilinearCocycleOfMatrix_example1Matrix1]
  simp only [ex5G₁AbEquiv_of, ex5G₂AbEquiv_of, ex5G₂Proj_apply]
  rfl

/-- Normalized `2`-cocycle instance for `ex5Cocycle1`. -/
scoped instance instIsFactorSetEx5Cocycle1 (p : ℕ) {r : ℕ} (hr : 1 ≤ r) [Fact p.Prime] :
    IsFactorSet (ex5Cocycle1 p hr) where
  cocycle g₁ g₂ g₃ := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    simp_rw [ex5Cocycle1_eq_bilinearCocycleOfMatrix p hr]
    simpa [map_mul] using
      IsFactorSet.cocycle (α := bilinearCocycleOfMatrix p (hr_ex5 r hr) (example1Matrix1 p))
        (ex5ProdProj p r g₁) (ex5ProdProj p r g₂) (ex5ProdProj p r g₃)
  one_left g := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rw [ex5Cocycle1_eq_bilinearCocycleOfMatrix p hr, map_one]
    exact IsFactorSet.one_left (ex5ProdProj p r g)

/-- `ex5Cocycle1` is a bilinear `2`-cocycle on `Ex5G₁ p r × Ex5G₂ p`. -/
theorem isBilinearCocycle_ex5Cocycle1 (p : ℕ) {r : ℕ} (hr : 1 ≤ r) [Fact p.Prime] :
    IsBilinearCocycle (Ex5G₁ p r) (Ex5G₂ p) (ex5Cocycle1 p hr) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [isBilinearCocycle_iff]
  let bAb := bilinearPairingOfMatrix p (hr_ex5 r hr) (example1Matrix1 p)
  let b : Ex5G₁ p r →* Ex5G₂ p →* ℂˣ :=
    bAb.compBilinear ((ex5G₁AbEquiv p r).toMonoidHom.comp Group.Abelianization.of)
      ((ex5G₂AbEquiv p).toMonoidHom.comp Group.Abelianization.of)
  refine ⟨b, congrArg FactorSet.cohomologyClass (FactorSet.ext fun ⟨⟨g₁, g₂⟩, ⟨g₁', g₂'⟩⟩ ↦ ?_)⟩
  rw [FactorSet.bilinearFactorSet_apply, IsFactorSet.toFactorSet_apply,
    ex5Cocycle1_eq_bilinearCocycleOfMatrix p hr, bilinearCocycleOfMatrix_def,
    MonoidHom.compBilinear_apply, ex5ProdProj_apply, ex5ProdProj_apply,
    MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.coe_toMonoidHom]

/-- Explicit value `ξ^{m₁'(k₁ + k₂)}` of `ex5Cocycle1` on generator words
(`Proj_Abelian.tex`, line 1320). -/
theorem ex5Cocycle1_gens (p : ℕ) {r : ℕ} (hr : 1 ≤ r) [Fact p.Prime]
    (m₁ m₂ k₁ k₂ m m₁' m₂' k₁' k₂' n : ℕ) :
    let g : Ex5G₁ p r × Ex5G₂ p :=
      (ex5x1 p r, 1) ^ m₁ * (ex5x2 p r, 1) ^ m₂ * (1, ex5y1 p) ^ k₁ *
        (1, ex5y2 p) ^ k₂ * (ex5z p r, 1) ^ m
    let g' : Ex5G₁ p r × Ex5G₂ p :=
      (ex5x1 p r, 1) ^ m₁' * (ex5x2 p r, 1) ^ m₂' * (1, ex5y1 p) ^ k₁' *
        (1, ex5y2 p) ^ k₂' * (ex5z p r, 1) ^ n
    ex5Cocycle1 p hr g g' =
      xi p ^ (((m₁' : ZMod p) * ((k₁ : ZMod p) + (k₂ : ZMod p))).val) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro g g'
  rw [ex5Cocycle1_eq_bilinearCocycleOfMatrix p hr]
  have hg : ex5ProdProj p r g =
      (xGen p ![r, r] 0 ^ m₁ * xGen p ![r, r] 1 ^ m₂, yGen p 2 0 ^ k₁ * yGen p 2 1 ^ k₂) := by
    ext i <;> simp only [g, map_mul, map_pow, ex5ProdProj_apply, map_one, ex5G₁AbEquiv_x1,
      ex5G₁AbEquiv_x2, ex5G₁AbEquiv_z, ex5G₂AbEquiv_y1, ex5G₂AbEquiv_y2, Prod.fst_mul,
      Prod.pow_fst, Prod.snd_mul, Prod.pow_snd, one_pow, mul_one, one_mul]
  have hg' : ex5ProdProj p r g' =
      (xGen p ![r, r] 0 ^ m₁' * xGen p ![r, r] 1 ^ m₂', yGen p 2 0 ^ k₁' * yGen p 2 1 ^ k₂') := by
    ext i <;> simp only [g', map_mul, map_pow, ex5ProdProj_apply, map_one, ex5G₁AbEquiv_x1,
      ex5G₁AbEquiv_x2, ex5G₁AbEquiv_z, ex5G₂AbEquiv_y1, ex5G₂AbEquiv_y2, Prod.fst_mul,
      Prod.pow_fst, Prod.snd_mul, Prod.pow_snd, one_pow, mul_one, one_mul]
  rw [hg, hg', bilinearCocycleOfMatrix_example1Matrix1]
  congr 2
  have ha0 : castToZModP p (hr_ex5 r hr 0)
      ((xGen p ![r, r] 0 ^ m₁' * xGen p ![r, r] 1 ^ m₂') 0).toAdd = (m₁' : ZMod p) := by
    rw [Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, xGen_apply, xGen_apply]
    simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_pow, mul_one, ← ofAdd_nsmul,
      toAdd_ofAdd, nsmul_eq_mul, castToZModP_natCast]
  have hb0 : ((yGen p 2 0 ^ k₁ * yGen p 2 1 ^ k₂) 0).toAdd = (k₁ : ZMod p) := by
    simp [yGen_apply, ← ofAdd_nsmul, nsmul_eq_mul]
  have hb1 : ((yGen p 2 0 ^ k₁ * yGen p 2 1 ^ k₂) 1).toAdd = (k₂ : ZMod p) := by
    simp [yGen_apply, ← ofAdd_nsmul, nsmul_eq_mul]
  rw [ha0, hb0, hb1]

/-- Lifted `p`-dimensional projective representation `τ₁` for Example `\ref{directproduct}` `(1)`
(`Proj_Abelian.tex`, line 1322). -/
noncomputable def ex5Rep1 (p : ℕ) {r : ℕ} (hr : 1 ≤ r) [Fact p.Prime] :
    (Ex5G₁ p r × Ex5G₂ p) → (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ) :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  fun g ↦ example1Rep1 p (hr_ex5 r hr) (ex5ProdProj p r g)

/-- Definitional unfolding of `ex5Rep1`. -/
theorem ex5Rep1_def (p : ℕ) {r : ℕ} (hr : 1 ≤ r) [Fact p.Prime] (g : Ex5G₁ p r × Ex5G₂ p) :
    ex5Rep1 p hr g =
      have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      example1Rep1 p (hr_ex5 r hr) (ex5ProdProj p r g) := by rfl

/-- Full specification for Example `\ref{directproduct}` `(1)` (`Proj_Abelian.tex`,
lines 1318–1322): `ex5Rep1 p hr` is an irreducible `p`-dimensional `ex5Cocycle1`-projective
representation acting trivially on `z = [x₁, x₂]` and `y₁^p = [y₁, y₂]` and matching Example
`\ref{example1}` `(1)` on `x₁, x₂, y₁, y₂`. -/
theorem ex5Rep1_spec (p : ℕ) {r : ℕ} (hr : 1 ≤ r) [Fact p.Prime] :
    IsProjectiveRep (ex5Rep1 p hr) (ex5Cocycle1 p hr) ∧
      IsIrreducibleProjectiveRep (ex5Rep1 p hr) ∧
      Module.finrank ℂ (Fin p → ℂ) = p ∧
      ex5Rep1 p hr (ex5z p r, 1) = 1 ∧
      ex5Rep1 p hr (1, ex5y1 p ^ p) = 1 ∧
      (∀ m n : Fin p, ex5Rep1 p hr (ex5x1 p r, 1) (Pi.single n 1) m =
        if m = n then (xi p : ℂ) ^ (-(m : ℤ)) else 0) ∧
      ex5Rep1 p hr (ex5x2 p r, 1) = 1 ∧
      (∀ m n : Fin p, ex5Rep1 p hr (1, ex5y1 p) (Pi.single n 1) m =
        if (m : ZMod p) - (n : ZMod p) = 1 then 1 else 0) ∧
      (∀ m n : Fin p, ex5Rep1 p hr (1, ex5y2 p) (Pi.single n 1) m =
        if (m : ZMod p) - (n : ZMod p) = 1 then 1 else 0) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hproj0 := (isProjectiveRep_example1Rep1 p (hr_ex5 r hr)).comp (ex5ProdProj p r)
  have hfac : (fun g₁ g₂ ↦ bilinearCocycleOfMatrix p (hr_ex5 r hr) (example1Matrix1 p)
      (ex5ProdProj p r g₁) (ex5ProdProj p r g₂)) = ex5Cocycle1 p hr :=
    funext fun g₁ ↦ funext fun g₂ ↦ (ex5Cocycle1_eq_bilinearCocycleOfMatrix p hr g₁ g₂).symm
  have hproj : IsProjectiveRep (ex5Rep1 p hr) (ex5Cocycle1 p hr) := hfac ▸ hproj0
  have hirr : IsIrreducibleProjectiveRep (ex5Rep1 p hr) :=
    (isIrreducibleProjectiveRep_comp_iff (ex5ProdProj p r) (ex5ProdProj_surjective p r) _).mpr
      (isIrreducibleProjectiveRep_example1Rep1 p (hr_ex5 r hr))
  have hz : ex5Rep1 p hr (ex5z p r, 1) = 1 := by
    simp only [ex5Rep1_def, ex5ProdProj_apply, map_one, ex5G₁AbEquiv_z, Prod.mk_one_one]
    exact (isProjectiveRep_example1Rep1 p (hr_ex5 r hr)).map_one
  have hyp : ex5Rep1 p hr (1, ex5y1 p ^ p) = 1 := by
    simp only [ex5Rep1_def, ex5ProdProj_apply, map_one, map_pow, ex5G₂AbEquiv_y1]
    have hy1p : yGen p 2 0 ^ p = 1 := by
      ext j; simp [yGen_apply, ← ofAdd_nsmul, nsmul_eq_mul]
    rw [hy1p, Prod.mk_one_one]
    exact (isProjectiveRep_example1Rep1 p (hr_ex5 r hr)).map_one
  refine ⟨hproj, hirr, finrank_example1Rep1 p, hz, hyp, fun m n ↦ ?_, ?_, fun m n ↦ ?_,
    fun m n ↦ ?_⟩
  · simp only [ex5Rep1_def, ex5ProdProj_apply, map_one, ex5G₁AbEquiv_x1]
    exact example1Rep1_x1_single p (hr_ex5 r hr) m n
  · simp only [ex5Rep1_def, ex5ProdProj_apply, map_one, ex5G₁AbEquiv_x2]
    exact example1Rep1_x2 p (hr_ex5 r hr)
  · simp only [ex5Rep1_def, ex5ProdProj_apply, map_one, ex5G₂AbEquiv_y1]
    exact example1Rep1_y_single p (hr_ex5 r hr) 0 m n
  · simp only [ex5Rep1_def, ex5ProdProj_apply, map_one, ex5G₂AbEquiv_y2]
    exact example1Rep1_y_single p (hr_ex5 r hr) 1 m n

/-- Bilinear `2`-cocycle `(2)` on `Ex5G₁ p r × Ex5G₂ p` (`Proj_Abelian.tex`, line 1329):
`α(x₁^{m₁}x₂^{m₂}y₁^{k₁}y₂^{k₂}z^m, x₁^{m₁'}x₂^{m₂'}y₁^{k₁'}y₂^{k₂'}z^n) = ξ^{k₁(m₁'+m₂')}`. -/
noncomputable def ex5Cocycle2 (p : ℕ) {r : ℕ} (hr : 1 ≤ r) [Fact p.Prime]
    (g g' : Ex5G₁ p r × Ex5G₂ p) : ℂˣ :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  xi p ^ ((castToZModP p hr g'.1.x + castToZModP p hr g'.1.y) *
    castToZModP p (by decide : 1 ≤ 2) g.2.left.toAdd).val

/-- Definitional unfolding of `ex5Cocycle2`. -/
theorem ex5Cocycle2_def (p : ℕ) {r : ℕ} (hr : 1 ≤ r) [Fact p.Prime]
    (g g' : Ex5G₁ p r × Ex5G₂ p) :
    ex5Cocycle2 p hr g g' =
      xi p ^ ((castToZModP p hr g'.1.x + castToZModP p hr g'.1.y) *
        castToZModP p (by decide : 1 ≤ 2) g.2.left.toAdd).val := by rfl

/-- `ex5Cocycle2` is the inflation along `ex5ProdProj` of `example1Matrix2 p`. -/
theorem ex5Cocycle2_eq_bilinearCocycleOfMatrix (p : ℕ) {r : ℕ} (hr : 1 ≤ r) [Fact p.Prime]
    (g g' : Ex5G₁ p r × Ex5G₂ p) :
    ex5Cocycle2 p hr g g' =
      bilinearCocycleOfMatrix p (hr_ex5 r hr) (example1Matrix2 p)
        (ex5ProdProj p r g) (ex5ProdProj p r g') := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [ex5Cocycle2_def, ex5ProdProj_apply, ex5ProdProj_apply,
    bilinearCocycleOfMatrix_example1Matrix2]
  simp only [ex5G₁AbEquiv_of, ex5G₂AbEquiv_of, ex5G₂Proj_apply]
  rfl

/-- Normalized `2`-cocycle instance for `ex5Cocycle2`. -/
scoped instance instIsFactorSetEx5Cocycle2 (p : ℕ) {r : ℕ} (hr : 1 ≤ r) [Fact p.Prime] :
    IsFactorSet (ex5Cocycle2 p hr) where
  cocycle g₁ g₂ g₃ := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    simp_rw [ex5Cocycle2_eq_bilinearCocycleOfMatrix p hr]
    simpa [map_mul] using
      IsFactorSet.cocycle (α := bilinearCocycleOfMatrix p (hr_ex5 r hr) (example1Matrix2 p))
        (ex5ProdProj p r g₁) (ex5ProdProj p r g₂) (ex5ProdProj p r g₃)
  one_left g := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rw [ex5Cocycle2_eq_bilinearCocycleOfMatrix p hr, map_one]
    exact IsFactorSet.one_left (ex5ProdProj p r g)

/-- `ex5Cocycle2` is a bilinear `2`-cocycle on `Ex5G₁ p r × Ex5G₂ p`. -/
theorem isBilinearCocycle_ex5Cocycle2 (p : ℕ) {r : ℕ} (hr : 1 ≤ r) [Fact p.Prime] :
    IsBilinearCocycle (Ex5G₁ p r) (Ex5G₂ p) (ex5Cocycle2 p hr) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [isBilinearCocycle_iff]
  let bAb := bilinearPairingOfMatrix p (hr_ex5 r hr) (example1Matrix2 p)
  let b : Ex5G₁ p r →* Ex5G₂ p →* ℂˣ :=
    bAb.compBilinear ((ex5G₁AbEquiv p r).toMonoidHom.comp Group.Abelianization.of)
      ((ex5G₂AbEquiv p).toMonoidHom.comp Group.Abelianization.of)
  refine ⟨b, congrArg FactorSet.cohomologyClass (FactorSet.ext fun ⟨⟨g₁, g₂⟩, ⟨g₁', g₂'⟩⟩ ↦ ?_)⟩
  rw [FactorSet.bilinearFactorSet_apply, IsFactorSet.toFactorSet_apply,
    ex5Cocycle2_eq_bilinearCocycleOfMatrix p hr, bilinearCocycleOfMatrix_def,
    MonoidHom.compBilinear_apply, ex5ProdProj_apply, ex5ProdProj_apply,
    MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.coe_toMonoidHom]

/-- Explicit value `ξ^{k₁(m₁' + m₂')}` of `ex5Cocycle2` on generator words
(`Proj_Abelian.tex`, line 1329). -/
theorem ex5Cocycle2_gens (p : ℕ) {r : ℕ} (hr : 1 ≤ r) [Fact p.Prime]
    (m₁ m₂ k₁ k₂ m m₁' m₂' k₁' k₂' n : ℕ) :
    let g : Ex5G₁ p r × Ex5G₂ p :=
      (ex5x1 p r, 1) ^ m₁ * (ex5x2 p r, 1) ^ m₂ * (1, ex5y1 p) ^ k₁ *
        (1, ex5y2 p) ^ k₂ * (ex5z p r, 1) ^ m
    let g' : Ex5G₁ p r × Ex5G₂ p :=
      (ex5x1 p r, 1) ^ m₁' * (ex5x2 p r, 1) ^ m₂' * (1, ex5y1 p) ^ k₁' *
        (1, ex5y2 p) ^ k₂' * (ex5z p r, 1) ^ n
    ex5Cocycle2 p hr g g' =
      xi p ^ (((k₁ : ZMod p) * ((m₁' : ZMod p) + (m₂' : ZMod p))).val) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro g g'
  rw [ex5Cocycle2_eq_bilinearCocycleOfMatrix p hr]
  have hg : ex5ProdProj p r g =
      (xGen p ![r, r] 0 ^ m₁ * xGen p ![r, r] 1 ^ m₂, yGen p 2 0 ^ k₁ * yGen p 2 1 ^ k₂) := by
    ext i <;> simp only [g, map_mul, map_pow, ex5ProdProj_apply, map_one, ex5G₁AbEquiv_x1,
      ex5G₁AbEquiv_x2, ex5G₁AbEquiv_z, ex5G₂AbEquiv_y1, ex5G₂AbEquiv_y2, Prod.fst_mul,
      Prod.pow_fst, Prod.snd_mul, Prod.pow_snd, one_pow, mul_one, one_mul]
  have hg' : ex5ProdProj p r g' =
      (xGen p ![r, r] 0 ^ m₁' * xGen p ![r, r] 1 ^ m₂', yGen p 2 0 ^ k₁' * yGen p 2 1 ^ k₂') := by
    ext i <;> simp only [g', map_mul, map_pow, ex5ProdProj_apply, map_one, ex5G₁AbEquiv_x1,
      ex5G₁AbEquiv_x2, ex5G₁AbEquiv_z, ex5G₂AbEquiv_y1, ex5G₂AbEquiv_y2, Prod.fst_mul,
      Prod.pow_fst, Prod.snd_mul, Prod.pow_snd, one_pow, mul_one, one_mul]
  rw [hg, hg', bilinearCocycleOfMatrix_example1Matrix2]
  congr 2
  have ha0 : castToZModP p (hr_ex5 r hr 0)
      ((xGen p ![r, r] 0 ^ m₁' * xGen p ![r, r] 1 ^ m₂') 0).toAdd = (m₁' : ZMod p) := by
    rw [Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, xGen_apply, xGen_apply]
    simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_pow, mul_one, ← ofAdd_nsmul,
      toAdd_ofAdd, nsmul_eq_mul, castToZModP_natCast]
  have ha1 : castToZModP p (hr_ex5 r hr 1)
      ((xGen p ![r, r] 0 ^ m₁' * xGen p ![r, r] 1 ^ m₂') 1).toAdd = (m₂' : ZMod p) := by
    rw [Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, xGen_apply, xGen_apply]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, one_pow, one_mul, ← ofAdd_nsmul,
      toAdd_ofAdd, nsmul_eq_mul, mul_one, castToZModP_natCast]
  have hb0 : ((yGen p 2 0 ^ k₁ * yGen p 2 1 ^ k₂) 0).toAdd = (k₁ : ZMod p) := by
    simp [yGen_apply, ← ofAdd_nsmul, nsmul_eq_mul]
  rw [ha0, ha1, hb0, mul_comm]

/-- Lifted `p`-dimensional projective representation `τ₂` for Example `\ref{directproduct}` `(2)`
(`Proj_Abelian.tex`, line 1331). -/
noncomputable def ex5Rep2 (p : ℕ) {r : ℕ} (hr : 1 ≤ r) [Fact p.Prime] :
    (Ex5G₁ p r × Ex5G₂ p) → (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ) :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  fun g ↦ example1Rep2 p (hr_ex5 r hr) (ex5ProdProj p r g)

/-- Definitional unfolding of `ex5Rep2`. -/
theorem ex5Rep2_def (p : ℕ) {r : ℕ} (hr : 1 ≤ r) [Fact p.Prime] (g : Ex5G₁ p r × Ex5G₂ p) :
    ex5Rep2 p hr g =
      have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      example1Rep2 p (hr_ex5 r hr) (ex5ProdProj p r g) := by rfl

/-- Full specification for Example `\ref{directproduct}` `(2)` (`Proj_Abelian.tex`,
lines 1327–1332): `ex5Rep2 p hr` is an irreducible `p`-dimensional `ex5Cocycle2`-projective
representation acting trivially on `z = [x₁, x₂]` and `y₁^p = [y₁, y₂]` and matching Example
`\ref{example1}` `(2)` on `x₁, x₂, y₁, y₂`. -/
theorem ex5Rep2_spec (p : ℕ) {r : ℕ} (hr : 1 ≤ r) [Fact p.Prime] :
    IsProjectiveRep (ex5Rep2 p hr) (ex5Cocycle2 p hr) ∧
      IsIrreducibleProjectiveRep (ex5Rep2 p hr) ∧
      Module.finrank ℂ (Fin p → ℂ) = p ∧
      ex5Rep2 p hr (ex5z p r, 1) = 1 ∧
      ex5Rep2 p hr (1, ex5y1 p ^ p) = 1 ∧
      (∀ m n : Fin p, ex5Rep2 p hr (ex5x1 p r, 1) (Pi.single n 1) m =
        if m = n then (xi p : ℂ) ^ (-(m : ℤ)) else 0) ∧
      (∀ m n : Fin p, ex5Rep2 p hr (ex5x2 p r, 1) (Pi.single n 1) m =
        if m = n then (xi p : ℂ) ^ (-(m : ℤ)) else 0) ∧
      (∀ m n : Fin p, ex5Rep2 p hr (1, ex5y1 p) (Pi.single n 1) m =
        if (m : ZMod p) - (n : ZMod p) = 1 then 1 else 0) ∧
      ex5Rep2 p hr (1, ex5y2 p) = 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hproj0 := (isProjectiveRep_example1Rep2 p (hr_ex5 r hr)).comp (ex5ProdProj p r)
  have hfac : (fun g₁ g₂ ↦ bilinearCocycleOfMatrix p (hr_ex5 r hr) (example1Matrix2 p)
      (ex5ProdProj p r g₁) (ex5ProdProj p r g₂)) = ex5Cocycle2 p hr :=
    funext fun g₁ ↦ funext fun g₂ ↦ (ex5Cocycle2_eq_bilinearCocycleOfMatrix p hr g₁ g₂).symm
  have hproj : IsProjectiveRep (ex5Rep2 p hr) (ex5Cocycle2 p hr) := hfac ▸ hproj0
  have hirr : IsIrreducibleProjectiveRep (ex5Rep2 p hr) :=
    (isIrreducibleProjectiveRep_comp_iff (ex5ProdProj p r) (ex5ProdProj_surjective p r) _).mpr
      (isIrreducibleProjectiveRep_example1Rep2 p (hr_ex5 r hr))
  have hz : ex5Rep2 p hr (ex5z p r, 1) = 1 := by
    simp only [ex5Rep2_def, ex5ProdProj_apply, map_one, ex5G₁AbEquiv_z, Prod.mk_one_one]
    exact (isProjectiveRep_example1Rep2 p (hr_ex5 r hr)).map_one
  have hyp : ex5Rep2 p hr (1, ex5y1 p ^ p) = 1 := by
    simp only [ex5Rep2_def, ex5ProdProj_apply, map_one, map_pow, ex5G₂AbEquiv_y1]
    have hy1p : yGen p 2 0 ^ p = 1 := by
      ext j; simp [yGen_apply, ← ofAdd_nsmul, nsmul_eq_mul]
    rw [hy1p, Prod.mk_one_one]
    exact (isProjectiveRep_example1Rep2 p (hr_ex5 r hr)).map_one
  refine ⟨hproj, hirr, finrank_example1Rep2 p, hz, hyp, fun m n ↦ ?_, fun m n ↦ ?_,
    fun m n ↦ ?_, ?_⟩
  · simp only [ex5Rep2_def, ex5ProdProj_apply, map_one, ex5G₁AbEquiv_x1]
    exact example1Rep2_x_single p (hr_ex5 r hr) 0 m n
  · simp only [ex5Rep2_def, ex5ProdProj_apply, map_one, ex5G₁AbEquiv_x2]
    exact example1Rep2_x_single p (hr_ex5 r hr) 1 m n
  · simp only [ex5Rep2_def, ex5ProdProj_apply, map_one, ex5G₂AbEquiv_y1]
    exact example1Rep2_y1_single p (hr_ex5 r hr) m n
  · simp only [ex5Rep2_def, ex5ProdProj_apply, map_one, ex5G₂AbEquiv_y2]
    exact example1Rep2_y2 p (hr_ex5 r hr)

end NilpotencyClass2Example

end Papers.arxiv_2311_11049
