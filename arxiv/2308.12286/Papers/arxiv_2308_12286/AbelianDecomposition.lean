/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. Burkhart, "Fixed point
   conditions for non-coprime actions", arXiv:2308.12286, https://arxiv.org/abs/2308.12286, DOI:
   https://doi.org/10.1017/prm.2023.96. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Homological.Mackey
public import Papers.arxiv_2308_12286.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import TauCeti.Algebra.Module.Torsion.Decomposition
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Cartan--Eilenberg $p$-Primary Decomposition (`arxiv-2308.12286`, Section 2)

Formalizes the Cartan--Eilenberg $p$-primary decomposition `\eqref{eq:decomp}` for `H¹(J, N)` and
the resulting cohomological proof of `lem:ab` (`lem_ab_of_decompAddEquiv`) from Section 2
(`s:ab`) of Michael C. Burkhart, *Fixed point conditions for non-coprime actions*
(`arXiv:2308.12286`, DOI `10.1017/prm.2023.96`).

## Main declarations

- `invJAbelianAddEquivStableSubmodule`: additive equivalence identifying `invJAbelian J N K`
  with the `J`-stable submodule
  `groupCohomology.stableSubmodule K (Rep.ofMulDistribMulAction J N) 1`.
- `torsionBy_eq_pPowerTorsion`: equality between `(p ^ v_p(|J|))`-torsion and `p`-power torsion
  for `H¹(J, N)`.
- `decompAddEquiv`: Cartan--Eilenberg $p$-primary decomposition `\eqref{eq:decomp}`.
- `lem_ab_of_decompAddEquiv`: cohomological proof of Lemma `\ref{lem:ab}` over `Type` via
  `decompAddEquiv`.

## Source correspondence

`cohomol_decomp.tex` (`s:ab`, `lem:ab`, `\eqref{eq:decomp}`,
lines 106–110 and 202–226).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_12286

open scoped DirectSum IsMulCommutative Pointwise
open CategoryTheory groupCohomology

/-! ### 1. Identification of `invJAbelian` with `stableSubmodule` -/

section PPrimaryDecomp

private noncomputable def resRepInvHom (J N : Type) [Group J] [CommGroup N]
    [MulDistribMulAction J N] (K : Subgroup J) :
    Rep.ofMulDistribMulAction (↥K) N ⟶ Rep.res K.subtype (Rep.ofMulDistribMulAction J N) :=
  Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩

private theorem mem_invJAbelian_iff_isStableElement (J N : Type) [Group J] [CommGroup N]
    [MulDistribMulAction J N] (K : Subgroup J)
    (c : H1 (Rep.ofMulDistribMulAction (↥K) N)) :
    c ∈ invJAbelian J N K ↔
      groupCohomology.map (MonoidHom.id ↥K) (resRepInvHom J N K) 1 c ∈
        groupCohomology.stableSubmodule K (Rep.ofMulDistribMulAction J N) 1 := by
  obtain ⟨x, rfl⟩ := (quotientMulCoboundary₁AddEquivH1 (↥K) N).surjective c
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
  have hx : x = Additive.ofMul (QuotientGroup.mk f) := congrArg Additive.ofMul hf.symm
  rw [hx, mem_invJAbelian_iff_cocycle, invJMulCocycle₁_def,
    groupCohomology.mem_stableSubmodule_iff, groupCohomology.isStableElement_iff]
  simp only [quotientMulCoboundary₁AddEquivH1_apply_mk]
  let A := Rep.ofMulDistribMulAction J N
  let B := Rep.ofMulDistribMulAction (↥K) N
  have hmap_c : groupCohomology.map (MonoidHom.id ↥K) (resRepInvHom J N K) 1
      (H1π B (cocyclesOfIsMulCocycle₁ f.2)) =
      H1π (Rep.res K.subtype A)
        (mapCocycles₁ (MonoidHom.id ↥K) (resRepInvHom J N K) (cocyclesOfIsMulCocycle₁ f.2)) := by
    have hcomp := ConcreteCategory.congr_hom
      (H1π_comp_map (MonoidHom.id ↥K) (resRepInvHom J N K)) (cocyclesOfIsMulCocycle₁ f.2)
    simpa only [ConcreteCategory.comp_apply] using hcomp
  rw [hmap_c]
  refine ⟨fun h s ↦ ?_, fun h j ↦ ?_⟩
  · have hs := h s⁻¹
    let Hs := (TauCeti.mackeySubgroup s K K).subgroupOf K
    let Rs := Rep.res Hs.subtype (Rep.res K.subtype A)
    have hlhs := ConcreteCategory.congr_hom
      (H1π_comp_map Hs.subtype (𝟙 Rs))
      (mapCocycles₁ (MonoidHom.id ↥K) (resRepInvHom J N K) (cocyclesOfIsMulCocycle₁ f.2))
    have hrhs := ConcreteCategory.congr_hom
      (H1π_comp_map (TauCeti.mackeyToH s K K) (Rep.mackeyConjIso K K s A).hom)
      (mapCocycles₁ (MonoidHom.id ↥K) (resRepInvHom J N K) (cocyclesOfIsMulCocycle₁ f.2))
    simp only [ConcreteCategory.comp_apply] at hlhs hrhs
    rw [mackeyConjRes_def, hlhs, hrhs, eq_comm, H1π_eq_iff]
    obtain ⟨a, ha⟩ := hs
    let aR : ↥Rs := (Additive.ofMul a : Additive N)
    refine ⟨aR, funext fun y ↦ ?_⟩
    have hd01 : (d₀₁ Rs).hom aR y = Rs.ρ y aR - aR := d₀₁_hom_apply Rs aR y
    change (d₀₁ Rs).hom aR y =
      (mapCocycles₁ (TauCeti.mackeyToH s K K) (Rep.mackeyConjIso K K s A).hom
        (mapCocycles₁ (MonoidHom.id ↥K) (resRepInvHom J N K)
          (cocyclesOfIsMulCocycle₁ f.2))) y -
      (mapCocycles₁ Hs.subtype (𝟙 Rs)
        (mapCocycles₁ (MonoidHom.id ↥K) (resRepInvHom J N K)
          (cocyclesOfIsMulCocycle₁ f.2))) y
    rw [hd01, TauCeti.groupCohomology.mapCocycles₁_apply,
      TauCeti.groupCohomology.mapCocycles₁_apply,
      TauCeti.groupCohomology.mapCocycles₁_apply,
      TauCeti.groupCohomology.mapCocycles₁_apply]
    have hy_mem : ((y : K) : J) ∈ K ⊓ ConjAct.toConjAct s⁻¹⁻¹ • K := by
      have hyM := TauCeti.mem_mackeySubgroup_iff.mp (Subgroup.mem_subgroupOf.mp y.2)
      refine ⟨y.1.2, (mem_conjAct_inv_smul_iff K s⁻¹ (y : K)).mpr ?_⟩
      simpa using hyM.2
    have hay := ha ⟨((y : K) : J), hy_mem⟩
    dsimp only at hay
    have hconj_eq : TauCeti.mackeyToH s K K y =
        ⟨s⁻¹ * ((y : K) : J) * s⁻¹⁻¹, (mem_conjAct_inv_smul_iff K s⁻¹ (y : K)).mp hy_mem.2⟩ := by
      ext
      simp [TauCeti.coe_mackeyToH_apply]
    have hsub_eq : Hs.subtype y = ⟨((y : K) : J), hy_mem.1⟩ := Subtype.ext rfl
    rw [hconj_eq, hsub_eq]
    have hlhs_act : (Rs.ρ y aR - aR : ↥Rs) =
        ((Additive.ofMul (((y : K) : J) • a / a) : Additive N) : ↥Rs) := by
      change (Additive.ofMul (((y : K) : J) • a) - Additive.ofMul a : Additive N) = _
      rw [← ofMul_div]
    have hrhs_act : ((Rep.mackeyConjIso K K s A).hom.hom ((resRepInvHom J N K).hom
          (cocyclesOfIsMulCocycle₁ f.2 (MonoidHom.id ↥K
            ⟨s⁻¹ * ((y : K) : J) * s⁻¹⁻¹,
              (mem_conjAct_inv_smul_iff K s⁻¹ (y : K)).mp hy_mem.2⟩))) -
        (Rep.Hom.hom (𝟙 Rs)) ((resRepInvHom J N K).hom (cocyclesOfIsMulCocycle₁ f.2
          (MonoidHom.id ↥K ⟨((y : K) : J), hy_mem.1⟩))) : ↥Rs) =
        ((Additive.ofMul (s • f.1 ⟨s⁻¹ * ((y : K) : J) * s⁻¹⁻¹,
          (mem_conjAct_inv_smul_iff K s⁻¹ (y : K)).mp hy_mem.2⟩ /
          f.1 ⟨((y : K) : J), hy_mem.1⟩) : Additive N) : ↥Rs) := by
      rw [Rep.mackeyConjIso_hom_hom_apply]
      change (Additive.ofMul (s • f.1 ⟨s⁻¹ * ((y : K) : J) * s⁻¹⁻¹, _⟩) -
        Additive.ofMul (f.1 ⟨((y : K) : J), hy_mem.1⟩) : Additive N) = _
      rw [← ofMul_div]
    rw [hlhs_act, hrhs_act]
    change ((y : K) : J) • a / a = _ at hay
    exact congrArg (fun z : N ↦ (Additive.ofMul z : ↥Rs))
      (by simpa [inv_inv] using hay)
  · have hj := h j⁻¹
    let Hj := (TauCeti.mackeySubgroup j⁻¹ K K).subgroupOf K
    let Rj := Rep.res Hj.subtype (Rep.res K.subtype A)
    have hlhs := ConcreteCategory.congr_hom
      (H1π_comp_map Hj.subtype (𝟙 Rj))
      (mapCocycles₁ (MonoidHom.id ↥K) (resRepInvHom J N K) (cocyclesOfIsMulCocycle₁ f.2))
    have hrhs := ConcreteCategory.congr_hom
      (H1π_comp_map (TauCeti.mackeyToH j⁻¹ K K) (Rep.mackeyConjIso K K j⁻¹ A).hom)
      (mapCocycles₁ (MonoidHom.id ↥K) (resRepInvHom J N K) (cocyclesOfIsMulCocycle₁ f.2))
    simp only [ConcreteCategory.comp_apply] at hlhs hrhs
    rw [mackeyConjRes_def, hlhs, hrhs, eq_comm, H1π_eq_iff] at hj
    obtain ⟨a, ha⟩ := hj
    let b : N := Additive.toMul (a : Additive N)
    refine ⟨b, fun z ↦ ?_⟩
    dsimp only
    have hzM : (⟨(z : J), z.2.1⟩ : K) ∈ (TauCeti.mackeySubgroup j⁻¹ K K).subgroupOf K := by
      rw [Subgroup.mem_subgroupOf, TauCeti.mem_mackeySubgroup_iff]
      refine ⟨z.2.1, ?_⟩
      simpa using (mem_conjAct_inv_smul_iff K j z).mp z.2.2
    let y : Hj := ⟨⟨(z : J), z.2.1⟩, hzM⟩
    have hya := congrFun ha y
    have hd01 : (d₀₁ Rj).hom a y = Rj.ρ y a - a := d₀₁_hom_apply Rj a y
    change (d₀₁ Rj).hom a y =
      (mapCocycles₁ (TauCeti.mackeyToH j⁻¹ K K) (Rep.mackeyConjIso K K j⁻¹ A).hom
        (mapCocycles₁ (MonoidHom.id ↥K) (resRepInvHom J N K)
          (cocyclesOfIsMulCocycle₁ f.2))) y -
      (mapCocycles₁ Hj.subtype (𝟙 Rj)
        (mapCocycles₁ (MonoidHom.id ↥K) (resRepInvHom J N K)
          (cocyclesOfIsMulCocycle₁ f.2))) y at hya
    rw [hd01, TauCeti.groupCohomology.mapCocycles₁_apply,
      TauCeti.groupCohomology.mapCocycles₁_apply,
      TauCeti.groupCohomology.mapCocycles₁_apply,
      TauCeti.groupCohomology.mapCocycles₁_apply] at hya
    have hconj_eq : TauCeti.mackeyToH j⁻¹ K K y =
        ⟨j * (z : J) * j⁻¹, (mem_conjAct_inv_smul_iff K j z).mp z.2.2⟩ := by
      ext
      rw [TauCeti.coe_mackeyToH_apply, inv_inv]
    have hsub_eq : Hj.subtype y = ⟨(z : J), z.2.1⟩ := rfl
    rw [hconj_eq, hsub_eq] at hya
    have hlhs_act : (Rj.ρ y a - a : ↥Rj) =
        ((Additive.ofMul ((z : J) • b / b) : Additive N) : ↥Rj) := by
      change (Additive.ofMul ((z : J) • b) - Additive.ofMul b : Additive N) = _
      rw [← ofMul_div]
    have hrhs_act : ((Rep.mackeyConjIso K K j⁻¹ A).hom.hom ((resRepInvHom J N K).hom
          (cocyclesOfIsMulCocycle₁ f.2 (MonoidHom.id ↥K
            ⟨j * (z : J) * j⁻¹, (mem_conjAct_inv_smul_iff K j z).mp z.2.2⟩))) -
        (Rep.Hom.hom (𝟙 Rj)) ((resRepInvHom J N K).hom (cocyclesOfIsMulCocycle₁ f.2
          (MonoidHom.id ↥K ⟨(z : J), z.2.1⟩))) : ↥Rj) =
        ((Additive.ofMul (j⁻¹ • f.1 ⟨j * (z : J) * j⁻¹,
          (mem_conjAct_inv_smul_iff K j z).mp z.2.2⟩ / f.1 ⟨(z : J), z.2.1⟩) : Additive N) :
          ↥Rj) := by
      rw [Rep.mackeyConjIso_hom_hom_apply]
      change (Additive.ofMul (j⁻¹ • f.1 ⟨j * (z : J) * j⁻¹, _⟩) -
        Additive.ofMul (f.1 ⟨(z : J), z.2.1⟩) : Additive N) = _
      rw [← ofMul_div]
    rw [hlhs_act, hrhs_act] at hya
    exact Additive.ofMul.injective
      (show (Additive.ofMul ((z : J) • b / b) : Additive N) = _ from hya)

private theorem map_id_comp_inv {J N : Type} [Group J] [CommGroup N] [MulDistribMulAction J N]
    (K : Subgroup J) (c : H1 (Rep.ofMulDistribMulAction (↥K) N)) :
    groupCohomology.map (MonoidHom.id ↥K) (resRepHom J N K) 1
      (groupCohomology.map (MonoidHom.id ↥K) (resRepInvHom J N K) 1 c) = c := by
  have hc : groupCohomology.map (MonoidHom.id ↥K) (resRepInvHom J N K) 1 ≫
      groupCohomology.map (MonoidHom.id ↥K) (resRepHom J N K) 1 =
      𝟙 (H1 (Rep.ofMulDistribMulAction (↥K) N)) := by
    rw [← groupCohomology.map_comp, ← groupCohomology.map_id 1]
    refine groupCohomology.map_congr (MonoidHom.comp_id _) ?_ 1
    ext a
    rfl
  exact ConcreteCategory.congr_hom hc c

private theorem inv_comp_map_id {J N : Type} [Group J] [CommGroup N] [MulDistribMulAction J N]
    (K : Subgroup J) (ξ : groupCohomology (Rep.res K.subtype (Rep.ofMulDistribMulAction J N)) 1) :
    groupCohomology.map (MonoidHom.id ↥K) (resRepInvHom J N K) 1
      (groupCohomology.map (MonoidHom.id ↥K) (resRepHom J N K) 1 ξ) = ξ := by
  have hc : groupCohomology.map (MonoidHom.id ↥K) (resRepHom J N K) 1 ≫
      groupCohomology.map (MonoidHom.id ↥K) (resRepInvHom J N K) 1 =
      𝟙 (groupCohomology (Rep.res K.subtype (Rep.ofMulDistribMulAction J N)) 1) := by
    rw [← groupCohomology.map_comp, ← groupCohomology.map_id 1]
    refine groupCohomology.map_congr (MonoidHom.comp_id _) ?_ 1
    ext a
    rfl
  exact ConcreteCategory.congr_hom hc ξ

private theorem inv_mem_invJAbelian_of_mem_stable {J N : Type} [Group J] [CommGroup N]
    [MulDistribMulAction J N] (K : Subgroup J)
    {ξ : groupCohomology (Rep.res K.subtype (Rep.ofMulDistribMulAction J N)) 1}
    (hξ : ξ ∈ groupCohomology.stableSubmodule K (Rep.ofMulDistribMulAction J N) 1) :
    groupCohomology.map (MonoidHom.id ↥K) (resRepHom J N K) 1 ξ ∈ invJAbelian J N K := by
  rw [mem_invJAbelian_iff_isStableElement, inv_comp_map_id]
  exact hξ

private noncomputable def invJAbelianToStableHom {J N : Type} [Group J] [CommGroup N]
    [MulDistribMulAction J N] (K : Subgroup J) :
    invJAbelian J N K →+ groupCohomology.stableSubmodule K (Rep.ofMulDistribMulAction J N) 1 where
  toFun c :=
    ⟨(groupCohomology.map (MonoidHom.id ↥K) (resRepInvHom J N K) 1).hom c.1, by
      have hc : (c : H1 (Rep.ofMulDistribMulAction (↥K) N)) ∈ invJAbelian J N K := c.2
      exact (mem_invJAbelian_iff_isStableElement J N K c.1).mp hc⟩
  map_zero' := by
    apply Subtype.ext
    exact LinearMap.map_zero _
  map_add' c₁ c₂ := by
    apply Subtype.ext
    exact LinearMap.map_add _ c₁.1 c₂.1

private noncomputable def stableToInvJAbelianHom {J N : Type} [Group J] [CommGroup N]
    [MulDistribMulAction J N] (K : Subgroup J) :
    groupCohomology.stableSubmodule K (Rep.ofMulDistribMulAction J N) 1 →+ invJAbelian J N K where
  toFun ξ :=
    ⟨(groupCohomology.map (MonoidHom.id ↥K) (resRepHom J N K) 1).hom ξ.1, by
      have hξ : (ξ : groupCohomology (Rep.res K.subtype (Rep.ofMulDistribMulAction J N)) 1) ∈
          groupCohomology.stableSubmodule K (Rep.ofMulDistribMulAction J N) 1 := ξ.2
      exact inv_mem_invJAbelian_of_mem_stable K hξ⟩
  map_zero' := by
    apply Subtype.ext
    exact LinearMap.map_zero _
  map_add' ξ₁ ξ₂ := by
    apply Subtype.ext
    exact LinearMap.map_add _ ξ₁.1 ξ₂.1

/-- Additive equivalence between `invJAbelian J N K` and the `J`-stable submodule
`groupCohomology.stableSubmodule K (Rep.ofMulDistribMulAction J N) 1`. -/
noncomputable def invJAbelianAddEquivStableSubmodule {J N : Type} [Group J]
    [CommGroup N] [MulDistribMulAction J N] (K : Subgroup J) :
    invJAbelian J N K ≃+ groupCohomology.stableSubmodule K (Rep.ofMulDistribMulAction J N) 1 where
  toFun := invJAbelianToStableHom K
  invFun := stableToInvJAbelianHom K
  left_inv c := Subtype.ext (by
    change groupCohomology.map (MonoidHom.id ↥K) (resRepHom J N K) 1
        (groupCohomology.map (MonoidHom.id ↥K) (resRepInvHom J N K) 1 c.1) = c.1
    exact map_id_comp_inv K c.1)
  right_inv ξ := Subtype.ext (by
    change groupCohomology.map (MonoidHom.id ↥K) (resRepInvHom J N K) 1
        (groupCohomology.map (MonoidHom.id ↥K) (resRepHom J N K) 1 ξ.1) = ξ.1
    exact inv_comp_map_id K ξ.1)
  map_add' := (invJAbelianToStableHom K).map_add'

/-! ### 2. $p$-Primary Torsion Decomposition `\eqref{eq:decomp}` -/

private theorem eq_zero_of_coprime_nsmul {M : Type*} [AddCommGroup M] {a b : ℕ}
    (hcop : Nat.Coprime a b) {x : M} (ha : a • x = 0) (hb : b • x = 0) : x = 0 := by
  have hgcd : (Nat.gcd a b : ℤ) • x = 0 := by
    rw [Nat.gcd_eq_gcd_ab, add_smul, mul_comm (a : ℤ), mul_comm (b : ℤ),
      mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, ha, hb, smul_zero, smul_zero, add_zero]
  simpa [hcop.gcd_eq_one] using hgcd

/-- For `M = H¹(J, N)` and a prime factor `p ∣ |J|`, the `(p ^ v_p(|J|))`-torsion submodule of `M`
coincides with the `p`-power torsion `TauCeti.pPowerTorsion p ℤ M`. -/
theorem torsionBy_eq_pPowerTorsion {J N : Type} [Group J] [Finite J] [CommGroup N]
    [MulDistribMulAction J N] (p : (Nat.card J).primeFactors) :
    Submodule.torsionBy ℤ (H1 (Rep.ofMulDistribMulAction J N))
        ((p.1 ^ (Nat.card J).factorization p.1 : ℕ) : ℤ) =
      TauCeti.pPowerTorsion p.1 ℤ (H1 (Rep.ofMulDistribMulAction J N)) := by
  have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
  ext x
  rw [Submodule.mem_torsionBy_iff, TauCeti.mem_pPowerTorsion_iff,
    Nat.cast_smul_eq_nsmul ℤ _ x]
  refine ⟨fun h ↦ ⟨(Nat.card J).factorization p.1, h⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  let v := (Nat.card J).factorization p.1
  let m := Nat.card J / p.1 ^ v
  have hcard : p.1 ^ v * m = Nat.card J := Nat.mul_div_cancel' (Nat.ordProj_dvd (Nat.card J) p.1)
  have hndvd : ¬ p.1 ∣ m := Nat.not_dvd_ordCompl hp Nat.card_pos.ne'
  have hcop : Nat.Coprime (p.1 ^ k) m := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
  refine eq_zero_of_coprime_nsmul hcop ?_ ?_
  · rw [smul_comm, hk, smul_zero]
  · rw [← mul_smul, mul_comm m (p.1 ^ v), hcard]
    exact natCard_nsmul_eq_zero x

private noncomputable def internalTorsionAddEquiv {J N : Type} [Group J] [Finite J]
    [CommGroup N] [MulDistribMulAction J N] :
    (⨁ p : (Nat.card J).primeFactors,
      Submodule.torsionBy ℤ (H1 (Rep.ofMulDistribMulAction J N))
        ((p.1 ^ (Nat.card J).factorization p.1 : ℕ) : ℤ)) ≃+
      H1 (Rep.ofMulDistribMulAction J N) :=
  AddEquiv.ofBijective
    (DirectSum.coeAddMonoidHom fun p : (Nat.card J).primeFactors ↦
      Submodule.torsionBy ℤ (H1 (Rep.ofMulDistribMulAction J N))
        ((p.1 ^ (Nat.card J).factorization p.1 : ℕ) : ℤ))
    (TauCeti.Submodule.torsionBy_primeFactors_isInternal (R := ℤ)
      (M := H1 (Rep.ofMulDistribMulAction J N)) (N := Nat.card J) Nat.card_pos.ne' fun x ↦ by
        rw [Nat.cast_smul_eq_nsmul ℤ _ x]
        exact natCard_nsmul_eq_zero x)

private noncomputable def addSubgroupEqAddEquiv {M : Type*} [AddCommGroup M]
    {P Q : AddSubgroup M} (h : P = Q) : ↥P ≃+ ↥Q where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private noncomputable def linearEquivToAddEquiv {R M₁ M₂ : Type*} [Semiring R]
    [AddCommMonoid M₁] [AddCommMonoid M₂] {inst₁ : Module R M₁} {inst₂ : Module R M₂}
    (e : M₁ ≃ₗ[R] M₂) : M₁ ≃+ M₂ where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := e.map_add

private noncomputable def pComponentAddEquiv {J N : Type} [Group J] [Finite J] [CommGroup N]
    [MulDistribMulAction J N] (J_p : ∀ p : (Nat.card J).primeFactors, Sylow p.1 J)
    (p : (Nat.card J).primeFactors) :
    Submodule.torsionBy ℤ (H1 (Rep.ofMulDistribMulAction J N))
        ((p.1 ^ (Nat.card J).factorization p.1 : ℕ) : ℤ) ≃+
      invJAbelian J N (J_p p : Subgroup J) :=
  have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  ((addSubgroupEqAddEquiv
      (congrArg Submodule.toAddSubgroup (torsionBy_eq_pPowerTorsion p))).trans
    (linearEquivToAddEquiv (groupCohomology.sylowPPrimaryEquivStable p.1 (J_p p)
      (Rep.ofMulDistribMulAction J N) 0))).trans
    (invJAbelianAddEquivStableSubmodule (J_p p : Subgroup J)).symm

/-- Cartan–Eilenberg `p`-primary decomposition for `H¹(J, N)` as the direct sum over prime
divisors `p ∣ |J|` of `invJAbelian J N (J_p p)`. -/
noncomputable def decompAddEquiv {J N : Type} [Group J] [Finite J] [CommGroup N]
    [MulDistribMulAction J N] (J_p : ∀ p : (Nat.card J).primeFactors, Sylow p.1 J) :
    H1 (Rep.ofMulDistribMulAction J N) ≃+
      ⨁ p : (Nat.card J).primeFactors, invJAbelian J N (J_p p : Subgroup J) :=
  internalTorsionAddEquiv.symm.trans (DFinsupp.mapRange.addEquiv (pComponentAddEquiv J_p))

/-- The `p`-th component of `decompAddEquiv J_p c` is the restriction of `c` to the Sylow
`p`-subgroup `J_p p`, viewed inside `invJAbelian J N (J_p p)`. -/
theorem decompAddEquiv_apply {J N : Type} [Group J] [Finite J] [CommGroup N]
    [MulDistribMulAction J N] (J_p : ∀ p : (Nat.card J).primeFactors, Sylow p.1 J)
    (c : H1 (Rep.ofMulDistribMulAction J N)) (p : (Nat.card J).primeFactors) :
    decompAddEquiv J_p c p =
      ⟨groupCohomology.map (J_p p : Subgroup J).subtype (resRepHom J N (J_p p)) 1 c,
        res_mem_invJAbelian J N (J_p p : Subgroup J) c⟩ := by
  classical
  let A := Rep.ofMulDistribMulAction J N
  obtain ⟨z, rfl⟩ := internalTorsionAddEquiv.surjective c
  induction z using DirectSum.induction_on with
  | zero =>
    simp only [map_zero]
    rfl
  | of q xq =>
    let S : (Nat.card J).primeFactors → Submodule ℤ (H1 (Rep.ofMulDistribMulAction J N)) :=
      fun i ↦ Submodule.torsionBy ℤ (H1 (Rep.ofMulDistribMulAction J N))
        ((i.1 ^ (Nat.card J).factorization i.1 : ℕ) : ℤ)
    have hleft : decompAddEquiv J_p
        (internalTorsionAddEquiv (DirectSum.of (fun i ↦ ↥(S i)) q xq)) =
        DFinsupp.mapRange.addEquiv (pComponentAddEquiv J_p)
          (DirectSum.of (fun i ↦ ↥(S i)) q xq) := by
      dsimp [decompAddEquiv]
      exact congrArg (DFinsupp.mapRange.addEquiv (pComponentAddEquiv J_p))
        (internalTorsionAddEquiv.symm_apply_apply _)
    rw [hleft, DFinsupp.mapRange.addEquiv_apply]
    have hcoe : internalTorsionAddEquiv (DirectSum.of (fun i ↦ ↥(S i)) q xq) = xq.1 := by
      change DirectSum.coeAddMonoidHom S (DirectSum.of (fun i ↦ ↥(S i)) q xq) = xq.1
      rw [DirectSum.coeAddMonoidHom_of]
    rw [hcoe]
    change (DFinsupp.mapRange (fun i ↦ (pComponentAddEquiv (N := N) J_p i).toAddMonoidHom)
      (fun i ↦ map_zero _) (DirectSum.of (fun i ↦ ↥(S i)) q xq)) p = _
    rw [DFinsupp.mapRange_apply]
    by_cases hqp : q = p
    · subst hqp
      rw [DirectSum.of_eq_same]
      apply Subtype.ext
      have : Fact q.1.Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
      change (groupCohomology.map (MonoidHom.id ↥(J_p q : Subgroup J))
          (resRepHom J N (J_p q)) 1).hom
          ((groupCohomology.sylowPPrimaryEquivStable q.1 (J_p q) A 0
            ⟨xq.1, (torsionBy_eq_pPowerTorsion q).le xq.2⟩ :
            groupCohomology (Rep.res (J_p q : Subgroup J).subtype A) 1)) =
        groupCohomology.map (J_p q : Subgroup J).subtype (resRepHom J N (J_p q)) 1 xq.1
      rw [groupCohomology.coe_sylowPPrimaryEquivStable_apply]
      have hcomp : groupCohomology.map (J_p q : Subgroup J).subtype
            (𝟙 (Rep.res (J_p q : Subgroup J).subtype A)) 1 ≫
          groupCohomology.map (MonoidHom.id ↥(J_p q : Subgroup J))
            (resRepHom J N (J_p q)) 1 =
          groupCohomology.map (J_p q : Subgroup J).subtype (resRepHom J N (J_p q)) 1 := by
        rw [← groupCohomology.map_comp]
        refine groupCohomology.map_congr (MonoidHom.comp_id _) ?_ 1
        ext a
        rfl
      have hc := ConcreteCategory.congr_hom hcomp xq.1
      simpa only [ConcreteCategory.comp_apply] using hc
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hqp), map_zero]
      apply Subtype.ext
      change (0 : H1 (Rep.ofMulDistribMulAction ↥(J_p p : Subgroup J) N)) =
        groupCohomology.map (J_p p : Subgroup J).subtype (resRepHom J N (J_p p)) 1 xq.1
      symm
      have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
      have hq : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
      have hne : q.1 ≠ p.1 := fun h ↦ hqp (Subtype.ext h)
      have : Fact p.1.Prime := ⟨hp⟩
      have hcard_p : Nat.card ↥(J_p p : Subgroup J) = p.1 ^ (Nat.card J).factorization p.1 :=
        (J_p p).card_eq_multiplicity
      have h1 : (p.1 ^ (Nat.card J).factorization p.1) •
          groupCohomology.map (J_p p : Subgroup J).subtype (resRepHom J N (J_p p)) 1 xq.1 =
          0 := by
        rw [← hcard_p]
        exact natCard_nsmul_eq_zero _
      have h2 : (q.1 ^ (Nat.card J).factorization q.1) •
          groupCohomology.map (J_p p : Subgroup J).subtype (resRepHom J N (J_p p)) 1 xq.1 =
          0 := by
        rw [← map_nsmul]
        have hx0 : (q.1 ^ (Nat.card J).factorization q.1) • xq.1 = 0 := by
          simpa only [Nat.cast_smul_eq_nsmul ℤ _ xq.1] using
            (Submodule.mem_torsionBy_iff _ _).mp xq.2
        rw [hx0, map_zero]
      have hcop : Nat.Coprime (p.1 ^ (Nat.card J).factorization p.1)
          (q.1 ^ (Nat.card J).factorization q.1) :=
        ((Nat.coprime_primes hp hq).mpr hne.symm).pow _ _
      exact eq_zero_of_coprime_nsmul hcop h1 h2
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, DirectSum.add_apply]
    rw [hz₁, hz₂]
    rfl

/-! ### 3. Cohomological Proof of `lem:ab` over `Type` -/

/-- Cohomological proof of `lem:ab` over `Type` via the Cartan–Eilenberg `p`-primary
decomposition `decompAddEquiv`: two complements of a normal abelian subgroup `N` in a finite
group `G` are `G`-conjugate if and only if they are locally conjugate in `G`. -/
theorem lem_ab_of_decompAddEquiv {G : Type} [Group G] [Finite G] {N J J' : Subgroup G}
    [N.Normal] [IsMulCommutative N] (hJ : N.IsComplement' J) (hJ' : N.IsComplement' J') :
    (∃ g : G, ConjAct.toConjAct g • J = J') ↔ LocallyConjugate G J J' := by
  constructor
  · rintro ⟨g, hg⟩
    exact LocallyConjugate.of_conj g hg
  · intro hloc
    let _ := Subgroup.conjugationAction (N := N)
    rw [PaperLib.Subgroup.IsComplement'.exists_conjAct_smul_eq_iff_isMulCoboundary₁ hJ hJ']
    let c : ↥J → ↥N := fun x ↦
      PaperLib.Subgroup.IsComplement'.crossedProjectionRatio hJ hJ' (x : G)
    have hc : IsMulCocycle₁ c := fun a b ↦
      PaperLib.Subgroup.IsComplement'.isMulCocycle₁_crossedProjectionRatio hJ hJ' a b
    let f : { g : ↥J → ↥N // IsMulCocycle₁ g } := ⟨c, hc⟩
    let cClass : H1 (Rep.ofMulDistribMulAction (↥J) (↥N)) :=
      quotientMulCoboundary₁AddEquivH1 (↥J) (↥N) (Additive.ofMul (QuotientGroup.mk f))
    let J_p : ∀ p : (Nat.card ↥J).primeFactors, Sylow p.1 ↥J :=
      fun p ↦ Classical.arbitrary (Sylow p.1 ↥J)
    have hcomp_zero : decompAddEquiv J_p cClass = 0 := by
      ext p
      rw [decompAddEquiv_apply, DirectSum.zero_apply]
      have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
      obtain ⟨P', n, hn⟩ := hloc.exists_mem_conj_of_isComplement' hJ hJ' hp (J_p p)
      have hres_cob : IsMulCoboundary₁ (fun x : ↥(J_p p : Subgroup ↥J) ↦ c (x : ↥J)) := by
        refine ⟨n, fun x ↦ ?_⟩
        dsimp only [c]
        have hxP : ((x : ↥J) : G) ∈ (J_p p : Subgroup ↥J).map J.subtype :=
          Subgroup.mem_map_of_mem J.subtype x.2
        have hconj : (n : G) * ((x : ↥J) : G) * (n : G)⁻¹ ∈ J' := by
          have hmem : ConjAct.toConjAct (n : G) • ((x : ↥J) : G) ∈
              (P' : Subgroup ↥J').map J'.subtype := by
            rw [← hn]
            exact Subgroup.smul_mem_pointwise_smul _ _ _ hxP
          exact Subgroup.map_subtype_le _ hmem
        let j' : ↥J' := ⟨(n : G) * ((x : ↥J) : G) * (n : G)⁻¹, hconj⟩
        let m : ↥N := (x : ↥(J_p p : Subgroup ↥J)) • n / n
        have hprod : (m : G) * (j' : G) = ((x : ↥J) : G) := by
          simp only [m, j', Subgroup.coe_mul, Subgroup.smul_def,
            Subgroup.coe_conjugationAction_smul, div_eq_mul_inv, InvMemClass.coe_inv]
          group
        have hproj' : hJ'.crossedProjection ((x : ↥J) : G) = m := by
          rw [← hprod, hJ'.crossedProjection_mul m j']
        have hproj : hJ.crossedProjection ((x : ↥J) : G) = 1 :=
          hJ.crossedProjection_coe_right (x : ↥J)
        rw [PaperLib.Subgroup.IsComplement'.crossedProjectionRatio_apply, hproj', hproj, div_one]
      have hc_res_eq : groupCohomology.map (J_p p : Subgroup ↥J).subtype
            (resRepHom (↥J) (↥N) (J_p p)) 1 cClass = 0 := by
        let f_res : { g : ↥(J_p p : Subgroup ↥J) → ↥N // IsMulCocycle₁ g } :=
          ⟨fun x ↦ c (x : ↥J), fun a b ↦ hc a b⟩
        have hq : groupCohomology.map (J_p p : Subgroup ↥J).subtype
              (resRepHom (↥J) (↥N) (J_p p)) 1 cClass =
            quotientMulCoboundary₁AddEquivH1 (↥(J_p p : Subgroup ↥J)) (↥N)
              (Additive.ofMul (QuotientGroup.mk f_res)) := by
          simp only [cClass, quotientMulCoboundary₁AddEquivH1_apply_mk]
          have hcomp := ConcreteCategory.congr_hom
            (H1π_comp_map (J_p p : Subgroup ↥J).subtype (resRepHom (↥J) (↥N) (J_p p)))
            (cocyclesOfIsMulCocycle₁ f.2)
          simp only [ConcreteCategory.comp_apply] at hcomp
          exact hcomp.trans (congrArg _ (by ext y; rfl))
        rw [hq]
        have hf1 : QuotientGroup.mk f_res = 1 :=
          (QuotientGroup.eq_one_iff f_res).mpr ((mem_mulCoboundary₁Subgroup_iff).mpr hres_cob)
        rw [hf1, ofMul_one, map_zero]
      exact hc_res_eq
    have hc0 : cClass = 0 := (decompAddEquiv J_p).injective (hcomp_zero.trans (map_zero _).symm)
    have hq1 : (QuotientGroup.mk f :
        { g : ↥J → ↥N // IsMulCocycle₁ g } ⧸ mulCoboundary₁Subgroup (↥J) (↥N)) = 1 := by
      apply Additive.ofMul.injective
      apply (quotientMulCoboundary₁AddEquivH1 (↥J) (↥N)).injective
      simpa [cClass] using hc0
    obtain ⟨a, ha⟩ := (mem_mulCoboundary₁Subgroup_iff).mp ((QuotientGroup.eq_one_iff f).mp hq1)
    refine ⟨a, fun g ↦ ?_⟩
    obtain ⟨⟨n₀, j₀⟩, hg⟩ : ∃ p : ↥N × ↥J, (p.1 : G) * (p.2 : G) = g :=
      ⟨hJ.equiv g, hJ.equiv_fst_mul_equiv_snd g⟩
    rw [← hg]
    have hsmul : ((n₀ : G) * (j₀ : G)) • a = j₀ • a := by
      rw [mul_smul, Subgroup.conjugationAction_coe_smul]
      rfl
    have hratio : PaperLib.Subgroup.IsComplement'.crossedProjectionRatio hJ hJ'
        ((n₀ : G) * (j₀ : G)) = c j₀ := by
      rw [PaperLib.Subgroup.IsComplement'.isMulCocycle₁_crossedProjectionRatio hJ hJ'
          (n₀ : G) (j₀ : G),
        PaperLib.Subgroup.IsComplement'.crossedProjectionRatio_coe_eq_one hJ hJ' n₀,
        Subgroup.conjugationAction_coe_smul, mul_one]
    rw [hsmul, hratio, ha j₀]

end PPrimaryDecomp

end Papers.arxiv_2308_12286
