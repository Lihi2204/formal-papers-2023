module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gangyong Lee, "The rational hull of
   modules", arXiv:2309.12621, https://arxiv.org/abs/2309.12621v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Localization.MaximalQuotient.Polyform
public import PaperLib.RingTheory.Localization.MaximalQuotient.QuotientRing
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2309_12621.Counterexamples

import PaperLib.RingTheory.QuasiFrobenius.BassPapp
import Mathlib.Algebra.Module.Projective
import TauCeti.Algebra.Module.Injective.Basic

/-!
# Endomorphism Rings over Right Rings of Quotients and Rational Hulls

This module formalizes Corollary 2.19 (`lines 409–410`), Remark 2.20 (`lines 412–413`), and
Section 4 part 1 (`lines 541–598`: Theorem 4.1 through Corollary 4.6) of Gangyong Lee, *The rational
hull of modules* (`arXiv:2309.12621`). Example 4.7 (`lines 602–631`) lives in
`Papers/arxiv_2309_12621/CofiniteConstExample.lean`.

## Main declarations

- **Quasi-continuous and prime/semiprime/simple permanence (Cor 2.19, Rem 2.20)**:
  `maximalRightQuotient_isQuasiContinuous_right`, `maximalRightQuotient_isQuasiContinuous_self`,
  `isSimpleRing_maximalRightQuotient`, `isPrimeRing_maximalRightQuotient`,
  `isSemiprimeRing_maximalRightQuotient`.
- **Endomorphism rigidity over right rings of quotients (Thm 4.1, Rem 4.2, Cor 4.3)**:
  `endRingEquivOfIsRelDense_of_isRightQuotientRing`,
  `isRelDense_rightRangeSubmodule_injectiveHull`,
  `isRelDense_rightRangeSubmodule_of_isNonsingular`,
  `isRelDense_rightRangeSubmodule_of_injective_projective`, `endRingEquivOfProjective`.
- **Column-finite matrices & finitely generated free hulls (Ex 4.4, Thm 4.5, Cor 4.6)**:
  `ColumnFiniteMatrix`, `endFinsuppRingEquivColumnFiniteMatrix`,
  `cofiniteConstSubring_isMaximalRightQuotientRing`,
  `endFinsuppCofiniteConstEquivColumnFiniteMatrix`,
  `endRationalHullFinsuppEquivColumnFiniteMatrix`,
  `maximalRightQuotientEndEquivEndRationalHull`.

## Source correspondence

- `main.tex`, Corollary 2.19 (lines 409–410), Remark 2.20
  (`\label{qiemqi3}`, lines 412–413), and Section 4 part 1 (lines 541–598):
  - Cor 2.19 (409–410): `maximalRightQuotient_isQuasiContinuous_right`,
    `maximalRightQuotient_isQuasiContinuous_self`.
  - Rem 2.20 (`\label{qiemqi3}`, 412–413): `isSimpleRing_maximalRightQuotient`,
    `isPrimeRing_maximalRightQuotient`, `isSemiprimeRing_maximalRightQuotient`.
  - Thm 4.1 (`\label{subprojectivemaximal}`, 549–555):
    `endRingEquivOfIsRelDense_of_isRightQuotientRing`.
  - Rem 4.2(i)–(iii) (558–565): `isRelDense_rightRangeSubmodule_injectiveHull`,
    `isRelDense_rightRangeSubmodule_of_isNonsingular`,
    `isRelDense_rightRangeSubmodule_of_injective_projective`.
  - Cor 4.3 (`\label{subprojectivemaximal2}`, 572–574): `endRingEquivOfProjective`.
  - Ex 4.4 (576–580): `ColumnFiniteMatrix`, `endFinsuppRingEquivColumnFiniteMatrix`,
    `Ring.cofiniteConstSubring`, `cofiniteConstSubring_isMaximalRightQuotientRing`,
    `endFinsuppCofiniteConstEquivColumnFiniteMatrix`.
  - Thm 4.5 (`\label{maximalrational}`, 583–591): `endRationalHullFinsuppEquivColumnFiniteMatrix`.
  - Cor 4.6 (596–598): `maximalRightQuotientEndEquivEndRationalHull`.

## Formalization notes

None (see `Papers/arxiv_2309_12621/PolyformEndomorphism.lean` for Corollary 4.10 and
`Papers/arxiv_2309_12621/CofiniteConstExample.lean` for Example 4.7).
-/

public section

namespace Papers.arxiv_2309_12621

open PaperLib

universe u v w

/-! ### 0. Shared Product Rational-Completeness Helper -/

section InternalHelpers

private theorem isRationallyComplete_pi {A : Type u} [Ring A] {ι : Type*}
    {Y : Type v} [AddCommGroup Y] [Module A Y] [Small.{v} A]
    [Module.IsRationallyComplete A Y] :
    Module.IsRationallyComplete A (ι → Y) := by
  classical
  rw [Module.isRationallyComplete_iff]
  intro F _ _ g hg hden z
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have hg_rel₀ : (LinearMap.range g).IsRelDense Y :=
      (Submodule.isDenseSubmodule_iff_isRelDense_self.mp hden).of_injective_right
        (g := g ∘ₗ LinearMap.single A (fun _ : ι ↦ Y) i₀)
        (hg.comp fun _ _ h ↦ by simpa using congrFun h i₀)
    let e₀ := LinearEquiv.ofInjective g hg
    let π : ι → (F →ₗ[A] Y) := fun i ↦
      hg_rel₀.extensionOfIsRationallyComplete
        (LinearMap.proj i ∘ₗ e₀.symm.toLinearMap)
    let w : ι → Y := fun i ↦ π i z
    refine ⟨w, ?_⟩
    by_contra hne
    obtain ⟨b, ⟨v, hv⟩, hbne⟩ :=
      Submodule.isDenseSubmodule_iff.mp hden z (g w - z) (sub_ne_zero.mpr hne)
    have hbw : b • w = v := by
      ext i
      have h1 : π i (b • z) = π i (g v) := congrArg (π i) hv.symm
      have h2 : π i (g v) = v i := by
        change hg_rel₀.extensionOfIsRationallyComplete _ (e₀ v).1 = v i
        rw [hg_rel₀.extensionOfIsRationallyComplete_apply_coe]
        simp [e₀]
      rw [map_smul, h2] at h1
      exact h1
    apply hbne
    rw [smul_sub, ← map_smul, hbw, ← hv, sub_self]
  · have hsub : Subsingleton (ι → Y) := ⟨fun a b ↦ funext fun i ↦ (hι ⟨i⟩).elim⟩
    have hF_sub : Subsingleton F := ⟨fun x y ↦ by
      by_contra hxy
      obtain ⟨a, ⟨u, hu⟩, hane⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp
        hden.isEssential (x - y) (sub_ne_zero.mpr hxy)
      have hu0 : u = 0 := Subsingleton.elim u 0
      rw [hu0, map_zero] at hu
      exact hane hu.symm⟩
    exact ⟨0, Subsingleton.elim _ _⟩

end InternalHelpers

/-! ### 1. Corollaries 2.19 and 2.20: Permanence to Maximal Quotient Rings -/

section SectionTwoCorollaries

/-- **Corollary 2.19 (right $R$-module part)**: if $R$ is right quasi-continuous, then
`Ring.MaximalRightQuotient R` is quasi-continuous as a right $R$-module. -/
theorem maximalRightQuotient_isQuasiContinuous_right (R : Type u) [Ring R]
    [Module.IsQuasiContinuous Rᵐᵒᵖ R] :
    Module.IsQuasiContinuous Rᵐᵒᵖ (Ring.MaximalRightQuotient R) :=
  @Module.IsQuasiContinuous.rationalHull Rᵐᵒᵖ R _ _ _ _ inferInstance

private theorem end_op_smul_maximalRightQuotient (R : Type u) [Ring R]
    (e : Module.End Rᵐᵒᵖ (Ring.MaximalRightQuotient R))
    (q x : Ring.MaximalRightQuotient R) :
    e (MulOpposite.op q • x) = MulOpposite.op q • e x := by
  let ι := Ring.toMaximalRightQuotient R
  have hden : ∀ (h z : Ring.MaximalRightQuotient R), z ≠ 0 →
      ∃ r : R, h * ι r ∈ Set.range ι ∧ MulOpposite.op r • z ≠ 0 := by
    intro h z hz
    obtain ⟨r, hr1, hr2⟩ := (Ring.toMaximalRightQuotient_isRightQuotientRing R).2 h z hz
    exact ⟨r, hr1, by rwa [← Ring.mul_toMaximalRightQuotient]⟩
  exact RingHom.map_op_smul_of_relDense ι
    (fun m r ↦ (Ring.mul_toMaximalRightQuotient m r).symm) hden e (MulOpposite.op q) x

private noncomputable def restrictSubmoduleMaximalQuotient {R : Type u} [Ring R]
    (N : Submodule (Ring.MaximalRightQuotient R)ᵐᵒᵖ (Ring.MaximalRightQuotient R)) :
    Submodule Rᵐᵒᵖ (Ring.MaximalRightQuotient R) where
  carrier := N
  zero_mem' := N.zero_mem
  add_mem' := N.add_mem
  smul_mem' r _ hx := by
    rw [← MulOpposite.op_unop r, ← Ring.mul_toMaximalRightQuotient]
    exact N.smul_mem (MulOpposite.op (Ring.toMaximalRightQuotient R r.unop)) hx

private noncomputable def promoteSubmoduleMaximalQuotient {R : Type u} [Ring R]
    (D : Submodule Rᵐᵒᵖ (Ring.MaximalRightQuotient R))
    (hclosed : ∀ (x : Ring.MaximalRightQuotient R) (q : Ring.MaximalRightQuotient R),
      x ∈ D → x * q ∈ D) :
    Submodule (Ring.MaximalRightQuotient R)ᵐᵒᵖ (Ring.MaximalRightQuotient R) where
  carrier := D
  zero_mem' := D.zero_mem
  add_mem' := D.add_mem
  smul_mem' q _ hx := hclosed _ q.unop hx

/-- **Corollary 2.19 (ring part)**: the maximal right ring of quotients
`Ring.MaximalRightQuotient R` of a right quasi-continuous ring $R$ is a right quasi-continuous
ring. -/
theorem maximalRightQuotient_isQuasiContinuous_self (R : Type u) [Ring R]
    [Module.IsQuasiContinuous Rᵐᵒᵖ R] :
    Module.IsQuasiContinuous (Ring.MaximalRightQuotient R)ᵐᵒᵖ (Ring.MaximalRightQuotient R) := by
  let Q := Ring.MaximalRightQuotient R
  have hQC_R : Module.IsQuasiContinuous Rᵐᵒᵖ Q := maximalRightQuotient_isQuasiContinuous_right R
  refine { toIsExtending := ⟨fun N ↦ ?_⟩, hasC3 := ?_ }
  · obtain ⟨D, K, hDK, hND, hess⟩ := hQC_R.exists_isCompl_and_isEssential
      (restrictSubmoduleMaximalQuotient N)
    let e : Module.End Rᵐᵒᵖ Q := D.projection K hDK
    have hD_closed : ∀ x q : Q, x ∈ D → x * q ∈ D := fun x q hx ↦ by
      have hex : e x = x :=
        congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left hDK hx)
      have heq : e (x * q) = x * q := by
        change e (MulOpposite.op q • x) = MulOpposite.op q • x
        rw [end_op_smul_maximalRightQuotient R e q x, hex]
      exact heq ▸ Submodule.projection_apply_mem hDK (x * q)
    have hK_closed : ∀ x q : Q, x ∈ K → x * q ∈ K := fun x q hx ↦ by
      have hex : e x = 0 := LinearMap.mem_ker.mp ((Submodule.ker_projection hDK).symm ▸ hx)
      have heq : e (x * q) = 0 := by
        change e (MulOpposite.op q • x) = 0
        rw [end_op_smul_maximalRightQuotient R e q x, hex, smul_zero]
      exact (Submodule.ker_projection hDK) ▸ LinearMap.mem_ker.mpr heq
    let DQ := promoteSubmoduleMaximalQuotient D hD_closed
    let KQ := promoteSubmoduleMaximalQuotient K hK_closed
    refine ⟨DQ, KQ,
      ⟨Submodule.disjoint_def.mpr fun x hxD hxK ↦ Submodule.disjoint_def.mp hDK.disjoint x hxD hxK,
       codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩,
      fun x hx ↦ hND hx, ?_⟩
    · obtain ⟨d, hd, k, hk, rfl⟩ := Submodule.mem_sup.mp
        (hDK.sup_eq_top ▸ Submodule.mem_top : x ∈ D ⊔ K)
      exact Submodule.mem_sup.mpr ⟨d, hd, k, hk, rfl⟩
    · rw [TauCeti.isEssential_comap_subtype_iff]
      intro d hd hd0
      obtain ⟨r, hrN, hrd0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hess d hd hd0
      have hsmul : MulOpposite.op (Ring.toMaximalRightQuotient R r.unop) • d = r • d := by
        rw [← MulOpposite.op_unop r, ← Ring.mul_toMaximalRightQuotient]
        rfl
      refine ⟨MulOpposite.op (Ring.toMaximalRightQuotient R r.unop), ?_, ?_⟩
      · rw [hsmul]; exact hrN
      · rw [hsmul]; exact hrd0
  · rw [Module.hasC3_iff]
    intro D₁ D₂ ⟨K₁, hDK₁⟩ ⟨K₂, hDK₂⟩ hdisj
    let D₁R := restrictSubmoduleMaximalQuotient D₁
    let D₂R := restrictSubmoduleMaximalQuotient D₂
    let K₁R := restrictSubmoduleMaximalQuotient K₁
    let K₂R := restrictSubmoduleMaximalQuotient K₂
    have h1 : IsCompl D₁R K₁R :=
      ⟨Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ Submodule.disjoint_def.mp hDK₁.disjoint x hx₁ hx₂,
       codisjoint_iff_le_sup.mpr fun x _ ↦ by
         obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
           (hDK₁.sup_eq_top ▸ Submodule.mem_top : x ∈ D₁ ⊔ K₁)
         exact Submodule.mem_sup.mpr ⟨a, ha, b, hb, rfl⟩⟩
    have h2 : IsCompl D₂R K₂R :=
      ⟨Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ Submodule.disjoint_def.mp hDK₂.disjoint x hx₁ hx₂,
       codisjoint_iff_le_sup.mpr fun x _ ↦ by
         obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
           (hDK₂.sup_eq_top ▸ Submodule.mem_top : x ∈ D₂ ⊔ K₂)
         exact Submodule.mem_sup.mpr ⟨a, ha, b, hb, rfl⟩⟩
    have hdisjR : Disjoint D₁R D₂R :=
      Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ Submodule.disjoint_def.mp hdisj x hx₁ hx₂
    obtain ⟨LR, hLR⟩ := (Module.hasC3_iff (R := Rᵐᵒᵖ) (M := Q)).mp hQC_R.hasC3
      D₁R D₂R ⟨K₁R, h1⟩ ⟨K₂R, h2⟩ hdisjR
    let e : Module.End Rᵐᵒᵖ Q := (D₁R ⊔ D₂R).projection LR hLR
    have hLR_closed : ∀ x q : Q, x ∈ LR → x * q ∈ LR := fun x q hx ↦ by
      have hex : e x = 0 := LinearMap.mem_ker.mp ((Submodule.ker_projection hLR).symm ▸ hx)
      have heq : e (x * q) = 0 := by
        change e (MulOpposite.op q • x) = 0
        rw [end_op_smul_maximalRightQuotient R e q x, hex, smul_zero]
      exact (Submodule.ker_projection hLR) ▸ LinearMap.mem_ker.mpr heq
    let LQ := promoteSubmoduleMaximalQuotient LR hLR_closed
    refine ⟨LQ,
      ⟨Submodule.disjoint_def.mpr fun x hxD hxL ↦ ?_,
       codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hxD
      exact Submodule.disjoint_def.mp hLR.disjoint (u + v)
        (Submodule.add_mem_sup (show u ∈ D₁R from hu) (show v ∈ D₂R from hv)) hxL
    · obtain ⟨w, hw, l, hl, rfl⟩ := Submodule.mem_sup.mp
        (hLR.sup_eq_top ▸ Submodule.mem_top : x ∈ (D₁R ⊔ D₂R) ⊔ LR)
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
      exact Submodule.add_mem_sup (Submodule.add_mem_sup hu hv) hl

/-- **Remark 2.20 — simple permanence**: if $R$ is a simple ring and
$\iota : R \to+* H$ makes $H$ a right ring of quotients of $R$, then $H$ is simple. -/
theorem isSimpleRing_of_isRightQuotientRing {R : Type u} {H : Type v} [Ring R] [Ring H]
    {ι : R →+* H} (hι : ι.IsRightQuotientRing) [IsSimpleRing R] : IsSimpleRing H :=
  IsSimpleRing.of_isRightQuotientRing hι

/-- **Remark 2.20 — prime permanence**: if $R$ is a prime ring and
$\iota : R \to+* H$ makes $H$ a right ring of quotients of $R$, then $H$ is prime. -/
theorem isPrimeRing_of_isRightQuotientRing {R : Type u} {H : Type v} [Ring R] [Ring H]
    {ι : R →+* H} (hι : ι.IsRightQuotientRing) [IsPrimeRing R] : IsPrimeRing H :=
  IsPrimeRing.of_isRightQuotientRing hι

/-- **Remark 2.20 — semiprime permanence**: if $R$ is a semiprime ring and
$\iota : R \to+* H$ makes $H$ a right ring of quotients of $R$, then $H$ is semiprime. -/
theorem isSemiprimeRing_of_isRightQuotientRing {R : Type u} {H : Type v} [Ring R] [Ring H]
    {ι : R →+* H} (hι : ι.IsRightQuotientRing) [IsSemiprimeRing R] : IsSemiprimeRing H :=
  IsSemiprimeRing.of_isRightQuotientRing hι

/-- **Remark 2.20**: the maximal right ring of quotients of a simple ring is
simple. -/
theorem isSimpleRing_maximalRightQuotient (R : Type u) [Ring R] [IsSimpleRing R] :
    IsSimpleRing (Ring.MaximalRightQuotient R) :=
  IsSimpleRing.maximalRightQuotient

/-- **Remark 2.20**: the maximal right ring of quotients of a prime ring is
prime. -/
theorem isPrimeRing_maximalRightQuotient (R : Type u) [Ring R] [IsPrimeRing R] :
    IsPrimeRing (Ring.MaximalRightQuotient R) :=
  IsPrimeRing.maximalRightQuotient

/-- **Remark 2.20**: the maximal right ring of quotients of a semiprime ring is
semiprime. -/
theorem isSemiprimeRing_maximalRightQuotient (R : Type u) [Ring R] [IsSemiprimeRing R] :
    IsSemiprimeRing (Ring.MaximalRightQuotient R) :=
  IsSemiprimeRing.maximalRightQuotient

end SectionTwoCorollaries

/-! ### 2. Theorem 4.1, Remark 4.2, and Corollary 4.3: Endomorphism Rigidity -/

section EndomorphismRigidityPaper

/-- **Theorem 4.1**: for a right ring of quotients
$\iota : R \to+* H$ and a right $H$-module $M$, if $\iota(R)$ is $M_R$-dense in $H_R$, then
$\mathrm{End}_H(M) \simeq \mathrm{End}_R(M)$ via restriction of scalars along $\iota$. -/
def endRingEquivOfIsRelDense_of_isRightQuotientRing {R : Type u} {H : Type v} {M : Type w}
    [Ring R] [Ring H] {ι : R →+* H} (_hι : ι.IsRightQuotientRing)
    [AddCommGroup M] [Module Hᵐᵒᵖ M]
    (hden : @Submodule.IsRelDense M Rᵐᵒᵖ H _ _ ι.rightModule _ (Module.compHom M ι.op)
      ι.rightRangeSubmodule) :
    Module.End Hᵐᵒᵖ M ≃+* @Module.End Rᵐᵒᵖ M _ _ (Module.compHom M ι.op) :=
  RingHom.endRingEquivOfIsRelDense ι hden

/-- **Theorem 4.1 (`\label{subprojectivemaximal}`, compatible-instance form)**: when $M$ carries an
explicit right $R$-module structure compatible with $\iota : R \to+* H$ and $\iota(R)$ is
$M_R$-dense in $H_R$, $\mathrm{End}_H(M) \simeq \mathrm{End}_R(M)$. -/
def endRingEquivOfRelDense_of_isRightQuotientRing {R : Type u} {H : Type v} {M : Type w}
    [Ring R] [Ring H] {ι : R →+* H} (_hι : ι.IsRightQuotientRing)
    [AddCommGroup M] [Module Hᵐᵒᵖ M] [Module Rᵐᵒᵖ M]
    (hsmul : ∀ (m : M) (r : R), MulOpposite.op r • m = MulOpposite.op (ι r) • m)
    (hden : ∀ (h : H) (m : M), m ≠ 0 → ∃ r : R, h * ι r ∈ Set.range ι ∧ MulOpposite.op r • m ≠ 0) :
    Module.End Hᵐᵒᵖ M ≃+* Module.End Rᵐᵒᵖ M :=
  RingHom.endRingEquivOfRelDense ι hsmul hden

/-- **Remark 4.2(i)**: for any right ring of quotients $\iota : R \to+* H$, $\iota(R)$ is always
$E(R_R)$-dense in $H_R$. -/
theorem isRelDense_rightRangeSubmodule_injectiveHull {R : Type u} {H : Type v}
    [Ring R] [Ring H] {ι : R →+* H} (hι : ι.IsRightQuotientRing) :
    let _ : Small.{v} Rᵐᵒᵖ := small_of_injective (hι.1.comp MulOpposite.unop_injective)
    @Submodule.IsRelDense (Module.InjectiveHull Rᵐᵒᵖ R) Rᵐᵒᵖ H _ _ ι.rightModule _ _
      ι.rightRangeSubmodule := by
  let _ : Small.{v} Rᵐᵒᵖ := small_of_injective (hι.1.comp MulOpposite.unop_injective)
  let _ : Module Rᵐᵒᵖ H := ι.rightModule
  let ιLin : R →ₗ[Rᵐᵒᵖ] H :=
    { toFun := ι
      map_add' := map_add ι
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
        change ι (x * a) = ι x * ι a
        exact map_mul ι x a }
  have hι_inj : Function.Injective ιLin := hι.1
  have hdenH : ι.rightRangeSubmodule.IsDenseSubmodule :=
    ((RingHom.isRightQuotientRing_iff_isDenseSubmodule ι).mp hι).2
  obtain ⟨f, hf⟩ := Module.Injective.extension_property Rᵐᵒᵖ (Module.InjectiveHull Rᵐᵒᵖ R) R H
    ιLin hι_inj (Module.injectiveHullEmbed Rᵐᵒᵖ R)
  have hrange_ess_ι : TauCeti.IsEssential (LinearMap.range ιLin) := by
    have heq : LinearMap.range ιLin = ι.rightRangeSubmodule := by ext; rfl
    rw [heq]; exact hdenH.isEssential
  have hf_inj : Function.Injective f :=
    hrange_ess_ι.injective_of_injective_comp (hf ▸ Module.injectiveHullEmbed_injective Rᵐᵒᵖ R)
  have hrange_ess : TauCeti.IsEssential (LinearMap.range f) := by
    refine (Module.isEssential_range_injectiveHullEmbed Rᵐᵒᵖ R).mono ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨ι r, LinearMap.congr_fun hf r⟩
  rw [Submodule.isRelDense_iff]
  intro x y hy
  obtain ⟨s, ⟨h, hh⟩, hsy0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hrange_ess y hy
  have hh0 : h ≠ 0 := fun h0 ↦ hsy0 (by rw [← hh, h0, map_zero])
  obtain ⟨t, htsx, hth0⟩ := Submodule.isDenseSubmodule_iff.mp hdenH (s • x) h hh0
  refine ⟨t * s, by rwa [mul_smul], fun h0 ↦ hth0 (hf_inj ?_)⟩
  rw [mul_smul, ← hh, ← map_smul] at h0
  exact h0.trans (map_zero f).symm

/-- **Remark 4.2(ii)**: for any right ring of quotients $\iota : R \to+* H$ and any nonsingular
right $R$-module $M$, $\iota(R)$ is $M_R$-dense in $H_R$. -/
theorem isRelDense_rightRangeSubmodule_of_isNonsingular {R : Type u} {H : Type v} {M : Type w}
    [Ring R] [Ring H] {ι : R →+* H} (hι : ι.IsRightQuotientRing)
    [AddCommGroup M] [Module Rᵐᵒᵖ M] (hns : Module.IsNonsingular Rᵐᵒᵖ M) :
    @Submodule.IsRelDense M Rᵐᵒᵖ H _ _ ι.rightModule _ _ ι.rightRangeSubmodule := by
  let _ : Module Rᵐᵒᵖ H := ι.rightModule
  have hdenH : ι.rightRangeSubmodule.IsDenseSubmodule :=
    ((RingHom.isRightQuotientRing_iff_isDenseSubmodule ι).mp hι).2
  rw [Submodule.isRelDense_iff]
  intro x m hm
  let I : Ideal Rᵐᵒᵖ := ι.rightRangeSubmodule.comap (LinearMap.toSpanSingleton Rᵐᵒᵖ H x)
  have hI_ess : TauCeti.IsEssential I :=
    hdenH.isEssential.comap (LinearMap.toSpanSingleton Rᵐᵒᵖ H x)
  have hnot_le : ¬ I ≤ Ideal.torsionOf Rᵐᵒᵖ M m := fun hle ↦
    hm (Module.isNonsingular_iff_forall_ne_zero.mp hns m (hI_ess.mono hle))
  obtain ⟨r, hrI, hrm⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  exact ⟨r, by simpa [I] using hrI, by simpa [Ideal.mem_torsionOf_iff] using hrm⟩

/-- **Remark 4.2(iii)**: if $M$ embeds $H^{\mathrm{op}}$-linearly into a projective right
$H$-module $P$, then $\iota(R)$ is $M_R$-dense in $H_R$. -/
theorem isRelDense_rightRangeSubmodule_of_injective_projective {R : Type u} {H : Type v}
    {M P : Type w} [Ring R] [Ring H] {ι : R →+* H} (hι : ι.IsRightQuotientRing)
    [AddCommGroup M] [Module Hᵐᵒᵖ M] [AddCommGroup P] [Module Hᵐᵒᵖ P]
    [Module.Projective Hᵐᵒᵖ P] {f : M →ₗ[Hᵐᵒᵖ] P} (hf : Function.Injective f) :
    @Submodule.IsRelDense M Rᵐᵒᵖ H _ _ ι.rightModule _ (Module.compHom M ι.op)
      ι.rightRangeSubmodule := by
  let _ : Module Rᵐᵒᵖ H := ι.rightModule
  let _ : Module Rᵐᵒᵖ M := Module.compHom M ι.op
  let _ : Module Rᵐᵒᵖ P := Module.compHom P ι.op
  let _ : Module Rᵐᵒᵖ (P →₀ Hᵐᵒᵖ) := Module.compHom (P →₀ Hᵐᵒᵖ) ι.op
  have hdenH : ι.rightRangeSubmodule.IsRelDense H :=
    Submodule.isDenseSubmodule_iff_isRelDense_self.mp
      ((RingHom.isRightQuotientRing_iff_isDenseSubmodule ι).mp hι).2
  have hdenDF : ι.rightRangeSubmodule.IsRelDense (Π₀ _ : P, H) :=
    Submodule.isRelDense_dfinsupp_iff.mpr fun _ ↦ hdenH
  let eF : (P →₀ Hᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Π₀ _ : P, H) :=
    { toFun := fun g ↦ Finsupp.toDFinsupp (g.mapRange MulOpposite.unop rfl)
      map_add' := fun _ _ ↦ by ext p; rfl
      map_smul' := fun r g ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
        ext p
        change (MulOpposite.op (ι a) * g p).unop = (g p).unop * ι a
        rfl }
  have heF_inj : Function.Injective eF := fun g₁ g₂ h ↦ Finsupp.ext fun p ↦
    MulOpposite.unop_injective (DFunLike.congr_fun h p)
  obtain ⟨s, hs⟩ := (Module.projective_def (R := Hᵐᵒᵖ) (P := P)).mp inferInstance
  have hs_inj : Function.Injective s := hs.injective
  let fR : M →ₗ[Rᵐᵒᵖ] (P →₀ Hᵐᵒᵖ) :=
    { toFun := fun m ↦ s (f m)
      map_add' := fun _ _ ↦ by rw [map_add, map_add]
      map_smul' := fun r m ↦ by
        change s (f (ι.op r • m)) = ι.op r • s (f m)
        rw [f.map_smul, s.map_smul] }
  exact (hdenDF.of_injective_right heF_inj).of_injective_right (g := fR)
    (hs_inj.comp hf : Function.Injective fR)

/-- **Corollary 4.3**: for any right ring of quotients
$\iota : R \to+* H$ and any projective right $H$-module $M$,
$\mathrm{End}_H(M) \simeq \mathrm{End}_R(M)$. -/
def endRingEquivOfProjective {R : Type u} {H : Type v} {M : Type w}
    [Ring R] [Ring H] {ι : R →+* H} (hι : ι.IsRightQuotientRing)
    [AddCommGroup M] [Module Hᵐᵒᵖ M] [Module.Projective Hᵐᵒᵖ M] :
    Module.End Hᵐᵒᵖ M ≃+* @Module.End Rᵐᵒᵖ M _ _ (Module.compHom M ι.op) :=
  endRingEquivOfIsRelDense_of_isRightQuotientRing hι
    (isRelDense_rightRangeSubmodule_of_injective_projective hι
      (f := (LinearMap.id : M →ₗ[Hᵐᵒᵖ] M)) Function.injective_id)

end EndomorphismRigidityPaper

/-! ### 3. Column-Finite Matrices and Example 4.4 -/

section ColumnFiniteMatrices

/-- The ring $\mathsf{CFM}_\Lambda(A)$ of $\Lambda \times \Lambda$ column-finite matrices over
$A$, represented by its finitely supported columns `col j : Λ →₀ A`. -/
structure ColumnFiniteMatrix (Λ : Type u) (A : Type v) [Zero A] where
  /-- The `j`-th column of the column-finite matrix, finitely supported across rows `i : Λ`. -/
  col : Λ → (Λ →₀ A)

namespace ColumnFiniteMatrix

@[ext]
theorem ext_col {Λ : Type u} {A : Type v} [Zero A] {M N : ColumnFiniteMatrix Λ A}
    (h : ∀ j, M.col j = N.col j) : M = N := by
  cases M; cases N; congr 1; exact funext h

/-- Entry `(i, j)` of a column-finite matrix `M`. -/
@[expose] def entry {Λ : Type u} {A : Type v} [Zero A]
    (M : ColumnFiniteMatrix Λ A) (i j : Λ) : A :=
  M.col j i

@[simp]
theorem entry_apply {Λ : Type u} {A : Type v} [Zero A]
    (M : ColumnFiniteMatrix Λ A) (i j : Λ) :
    M.entry i j = M.col j i := rfl

section RingStructure

variable {Λ : Type u} {A : Type v} [Ring A]

private noncomputable def toEndFun (M : ColumnFiniteMatrix Λ A) : Module.End Aᵐᵒᵖ (Λ →₀ A) where
  toFun x := x.sum fun j a ↦ MulOpposite.op a • M.col j
  map_add' x y := Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ add_smul _ _ _)
  map_smul' r x := by
    obtain ⟨b, rfl⟩ := MulOpposite.op_surjective r
    rw [RingHom.id_apply, Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change MulOpposite.op (x j * b) • M.col j =
      MulOpposite.op b • (MulOpposite.op (x j) • M.col j)
    rw [MulOpposite.op_mul, mul_smul]

private noncomputable def ofEndFun (Φ : Module.End Aᵐᵒᵖ (Λ →₀ A)) : ColumnFiniteMatrix Λ A where
  col j := Φ (Finsupp.single j 1)

private lemma toEndFun_single (M : ColumnFiniteMatrix Λ A) (j : Λ) (a : A) :
    toEndFun M (Finsupp.single j a) = MulOpposite.op a • M.col j := by
  change (Finsupp.single j a).sum (fun k x ↦ MulOpposite.op x • M.col k) = _
  rw [Finsupp.sum_single_index (zero_smul Aᵐᵒᵖ (M.col j))]

private lemma ofEndFun_toEndFun (M : ColumnFiniteMatrix Λ A) : ofEndFun (toEndFun M) = M := by
  refine ColumnFiniteMatrix.ext_col fun j ↦ Finsupp.ext fun i ↦ ?_
  change toEndFun M (Finsupp.single j 1) i = M.col j i
  rw [toEndFun_single, MulOpposite.op_one, one_smul]

private lemma toEndFun_ofEndFun (Φ : Module.End Aᵐᵒᵖ (Λ →₀ A)) : toEndFun (ofEndFun Φ) = Φ := by
  refine LinearMap.ext fun x ↦ Finsupp.ext fun i ↦ ?_
  have hx : x = x.sum fun j a ↦ MulOpposite.op a • Finsupp.single j 1 := by
    conv_lhs => rw [← Finsupp.sum_single x]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext k; by_cases hjk : j = k <;> simp [hjk, MulOpposite.smul_eq_mul_unop]
  conv_rhs => rw [hx]
  change (x.sum fun j a ↦ MulOpposite.op a • Φ (Finsupp.single j 1)) i =
    (Φ (x.sum fun j a ↦ MulOpposite.op a • Finsupp.single j 1)) i
  rw [map_finsuppSum, Finsupp.sum_apply, Finsupp.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only; rw [Φ.map_smul]

end RingStructure

/-- Associative unital ring structure on `ColumnFiniteMatrix Λ A` over any ring `A`. -/
noncomputable instance instRing {Λ : Type u} {A : Type v} [Ring A] :
    Ring (ColumnFiniteMatrix Λ A) where
  add M N := ⟨M.col + N.col⟩
  add_assoc a b c := ext_col fun j ↦ add_assoc (a.col j) (b.col j) (c.col j)
  zero := ⟨0⟩
  zero_add a := ext_col fun j ↦ zero_add (a.col j)
  add_zero a := ext_col fun j ↦ add_zero (a.col j)
  neg M := ⟨-M.col⟩
  neg_add_cancel a := ext_col fun j ↦ neg_add_cancel (a.col j)
  add_comm a b := ext_col fun j ↦ add_comm (a.col j) (b.col j)
  sub M N := ⟨M.col - N.col⟩
  sub_eq_add_neg a b := ext_col fun j ↦ sub_eq_add_neg (a.col j) (b.col j)
  nsmul n M := ⟨n • M.col⟩
  nsmul_zero a := ext_col fun j ↦ zero_nsmul (a.col j)
  nsmul_succ n a := ext_col fun j ↦ succ_nsmul (a.col j) n
  zsmul z M := ⟨z • M.col⟩
  zsmul_zero' a := ext_col fun j ↦ zero_zsmul (a.col j)
  zsmul_succ' n a := ext_col fun j ↦ SubNegMonoid.zsmul_succ' n (a.col j)
  zsmul_neg' n a := ext_col fun j ↦ SubNegMonoid.zsmul_neg' n (a.col j)
  mul M N := ⟨fun j ↦ (N.col j).sum fun k a ↦ MulOpposite.op a • M.col k⟩
  mul_assoc a b c := by
    refine ext_col fun j ↦ ?_
    symm
    change (((c.col j).sum fun k x ↦ MulOpposite.op x • b.col k).sum fun l z ↦
        MulOpposite.op z • a.col l) =
      (c.col j).sum fun k x ↦
        MulOpposite.op x • ((b.col k).sum fun l y ↦ MulOpposite.op y • a.col l)
    have hz : ∀ l : Λ, MulOpposite.op (0 : A) • a.col l = 0 := fun _ ↦ by simp
    have ha : ∀ (l : Λ) (u w : A),
        MulOpposite.op (u + w) • a.col l =
          MulOpposite.op u • a.col l + MulOpposite.op w • a.col l :=
      fun _ _ _ ↦ by rw [MulOpposite.op_add, add_smul]
    rw [Finsupp.sum_sum_index hz ha]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [Finsupp.sum_smul_index' hz, Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change MulOpposite.op ((b.col k l) * c.col j k) • a.col l =
      MulOpposite.op (c.col j k) • (MulOpposite.op (b.col k l) • a.col l)
    rw [MulOpposite.op_mul, mul_smul]
  one := ⟨fun j ↦ Finsupp.single j 1⟩
  one_mul a := by
    refine ext_col fun j ↦ ?_
    change (a.col j).sum (fun k x ↦ MulOpposite.op x • Finsupp.single k (1 : A)) = a.col j
    have hterm : ∀ (k : Λ) (x : A),
        MulOpposite.op x • Finsupp.single k (1 : A) = Finsupp.single k x := fun k x ↦ by
      rw [Finsupp.smul_single, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul]
    simp_rw [hterm]; exact Finsupp.sum_single (a.col j)
  mul_one a := by
    refine ext_col fun j ↦ ?_
    change (Finsupp.single j (1 : A)).sum (fun k x ↦ MulOpposite.op x • a.col k) = a.col j
    rw [Finsupp.sum_single_index (by simp), MulOpposite.op_one, one_smul]
  left_distrib a b c := by
    refine ext_col fun j ↦ ?_
    change ((b.col j + c.col j).sum fun k x ↦ MulOpposite.op x • a.col k) =
      ((b.col j).sum fun k x ↦ MulOpposite.op x • a.col k) +
        ((c.col j).sum fun k x ↦ MulOpposite.op x • a.col k)
    exact Finsupp.sum_add_index' (fun _ ↦ by simp)
      (fun _ _ _ ↦ by rw [MulOpposite.op_add, add_smul])
  right_distrib a b c := by
    refine ext_col fun j ↦ ?_
    change ((c.col j).sum fun k x ↦ MulOpposite.op x • (a.col k + b.col k)) =
      ((c.col j).sum fun k x ↦ MulOpposite.op x • a.col k) +
        ((c.col j).sum fun k x ↦ MulOpposite.op x • b.col k)
    simp only [smul_add, Finsupp.sum_add]
  zero_mul a := by
    refine ext_col fun j ↦ ?_
    change ((a.col j).sum fun k x ↦ MulOpposite.op x • (0 : Λ →₀ A)) = 0; simp
  mul_zero a := by
    refine ext_col fun j ↦ ?_
    change ((0 : Λ →₀ A).sum fun k x ↦ MulOpposite.op x • a.col k) = 0
    exact Finsupp.sum_zero_index

/-- Entrywise functoriality of `ColumnFiniteMatrix Λ` along a ring isomorphism `A ≃+* B`. -/
noncomputable def mapRingEquiv (Λ : Type u) {A : Type v} {B : Type w} [Ring A] [Ring B]
    (e : A ≃+* B) : ColumnFiniteMatrix Λ A ≃+* ColumnFiniteMatrix Λ B where
  toFun M := ⟨fun j ↦ (M.col j).mapRange e (map_zero e)⟩
  invFun N := ⟨fun j ↦ (N.col j).mapRange e.symm (map_zero e.symm)⟩
  left_inv M := ext_col fun j ↦ Finsupp.ext fun i ↦ e.symm_apply_apply (M.col j i)
  right_inv N := ext_col fun j ↦ Finsupp.ext fun i ↦ e.apply_symm_apply (N.col j i)
  map_mul' M N := by
    refine ext_col fun j ↦ Finsupp.ext fun i ↦ ?_
    change e (((N.col j).sum fun k a ↦ MulOpposite.op a • M.col k) i) =
      (((N.col j).mapRange e (map_zero e)).sum fun k b ↦
        MulOpposite.op b • (M.col k).mapRange e (map_zero e)) i
    rw [Finsupp.sum_apply, Finsupp.sum_apply, map_finsuppSum,
      Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change e (M.col k i * N.col j k) = e (M.col k i) * e (N.col j k); exact map_mul e _ _
  map_add' M N := ext_col fun j ↦ Finsupp.ext fun i ↦ by
    change e (M.col j i + N.col j i) = e (M.col j i) + e (N.col j i); exact map_add e _ _

/-- Over `Unit`, `ColumnFiniteMatrix Unit A` is canonically ring-isomorphic to `A`. -/
noncomputable def unitRingEquiv (A : Type v) [Ring A] : ColumnFiniteMatrix Unit A ≃+* A where
  toFun M := M.col () ()
  invFun a := ⟨fun _ ↦ Finsupp.single () a⟩
  left_inv M := ext_col fun u ↦ Finsupp.ext fun v ↦ by cases u; cases v; simp
  right_inv a := by simp
  map_mul' M N := by
    have hN : N.col () = Finsupp.single () (N.col () ()) := Finsupp.ext fun u ↦ by cases u; simp
    change ((N.col ()).sum fun k a ↦ MulOpposite.op a • M.col k) () = M.col () () * N.col () ()
    rw [hN, Finsupp.sum_single_index (by simp)]; simp [MulOpposite.smul_eq_mul_unop]
  map_add' _ _ := rfl

/-- Over any `Unique` index type `Λ`, `ColumnFiniteMatrix Λ A` is canonically ring-isomorphic
to `A`. -/
noncomputable def uniqueRingEquiv (Λ : Type u) [Unique Λ] (A : Type v) [Ring A] :
    ColumnFiniteMatrix Λ A ≃+* A where
  toFun M := M.col default default
  invFun a := ⟨fun _ ↦ Finsupp.single default a⟩
  left_inv M := ext_col fun u ↦ Finsupp.ext fun v ↦ by
    rw [Unique.eq_default u, Unique.eq_default v]; simp
  right_inv a := by simp
  map_mul' M N := by
    have hN : N.col default = Finsupp.single default (N.col default default) :=
      Finsupp.ext fun u ↦ by rw [Unique.eq_default u]; simp
    change ((N.col default).sum fun k a ↦ MulOpposite.op a • M.col k) default =
      M.col default default * N.col default default
    rw [hN, Finsupp.sum_single_index (by simp)]; simp [MulOpposite.smul_eq_mul_unop]
  map_add' _ _ := rfl

end ColumnFiniteMatrix

/-- Canonical ring isomorphism $\mathrm{End}_A(A^{(\Lambda)}) \simeq \mathsf{CFM}_\Lambda(A)$. -/
noncomputable def endFinsuppRingEquivColumnFiniteMatrix
    (Λ : Type u) (A : Type v) [Ring A] :
    Module.End Aᵐᵒᵖ (Λ →₀ A) ≃+* ColumnFiniteMatrix Λ A where
  toFun := ColumnFiniteMatrix.ofEndFun
  invFun := ColumnFiniteMatrix.toEndFun
  left_inv := ColumnFiniteMatrix.toEndFun_ofEndFun
  right_inv := ColumnFiniteMatrix.ofEndFun_toEndFun
  map_mul' Φ Ψ := by
    refine ColumnFiniteMatrix.ext_col fun j ↦ Finsupp.ext fun i ↦ ?_
    change (Φ (Ψ (Finsupp.single j 1))) i =
      (((Ψ (Finsupp.single j 1)).sum fun k a ↦ MulOpposite.op a • Φ (Finsupp.single k 1))) i
    have hv : Ψ (Finsupp.single j 1) =
        (Ψ (Finsupp.single j 1)).sum fun k a ↦ MulOpposite.op a • Finsupp.single k (1 : A) := by
      conv_lhs => rw [← Finsupp.sum_single (Ψ (Finsupp.single j 1))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only
      rw [Finsupp.smul_single, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul]
    conv_lhs => rw [hv, map_finsuppSum]
    rw [Finsupp.sum_apply, Finsupp.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only; rw [Φ.map_smul]
  map_add' _ _ := ColumnFiniteMatrix.ext_col fun _ ↦ Finsupp.ext fun _ ↦ rfl

/-- **Example 4.4 (maximal right ring of quotients)**: for any index type $\iota$,
$Q = \prod_{k \in \iota} \mathbb{Z}_2$ is a maximal right ring of quotients of its subring
$R = \{(a_k) \in Q \mid a_k \text{ is eventually constant}\}$. -/
theorem cofiniteConstSubring_isMaximalRightQuotientRing (ι : Type u) :
    (Ring.cofiniteConstSubring ι).subtype.IsMaximalRightQuotientRing := by
  classical
  have hquot : (Ring.cofiniteConstSubring ι).subtype.IsRightQuotientRing := by
    rw [← Subring.isRightQuotientRing_def, Subring.isRightQuotientRing_iff]
    intro p q hq
    obtain ⟨k, hqk⟩ := Function.ne_iff.mp hq
    let ek : ι → ZMod 2 := Function.update (0 : ι → ZMod 2) k 1
    have hek_mem : ek ∈ Ring.cofiniteConstSubring ι :=
      ⟨0, (Set.finite_singleton k).subset fun j hj ↦ by
        by_contra hjk; exact hj (Function.update_of_ne hjk 1 (0 : ι → ZMod 2))⟩
    have hpek_mem : p * ek ∈ Ring.cofiniteConstSubring ι :=
      ⟨0, (Set.finite_singleton k).subset fun j hj ↦ by
        by_contra hjk
        exact hj (by simp [Pi.mul_apply, ek, Function.update_of_ne hjk])⟩
    refine ⟨ek, hek_mem, hpek_mem, fun h0 ↦ hqk ?_⟩
    simpa [Pi.mul_apply, ek] using congr_fun h0 k
  have hrc : @Module.IsRationallyComplete (Ring.cofiniteConstSubring ι)ᵐᵒᵖ (ι → ZMod 2) _ _
      (Ring.cofiniteConstSubring ι).subtype.rightModule := by
    let _ : Module (Ring.cofiniteConstSubring ι)ᵐᵒᵖ (ι → ZMod 2) :=
      (Ring.cofiniteConstSubring ι).subtype.rightModule
    let _ : Module.Injective (Ring.cofiniteConstSubring ι)ᵐᵒᵖ (ι → ZMod 2) :=
      Ring.injective_pi_zmod_two_cofiniteConstSubring ι
    infer_instance
  exact (RingHom.isMaximalRightQuotientRing_iff_isRationallyComplete_rightModule hquot).mpr hrc

/-- **Example 4.4 (endomorphism rings)**: for $Q = \prod_{k \in \iota} \mathbb{Z}_2$ and
$R = \{(a_k) \in Q \mid a_k \text{ is eventually constant}\}$,
$\mathrm{End}_R(Q^{(\Lambda)}) \simeq \mathrm{End}_Q(Q^{(\Lambda)}) \simeq
\mathsf{CFM}_\Lambda(Q)$. -/
noncomputable def endFinsuppCofiniteConstEquivColumnFiniteMatrix (ι : Type u) (Λ : Type v) :
    let R := Ring.cofiniteConstSubring ι
    let _ : Module Rᵐᵒᵖ (Λ →₀ (ι → ZMod 2)) := Module.compHom (Λ →₀ (ι → ZMod 2)) R.subtype.op
    Module.End Rᵐᵒᵖ (Λ →₀ (ι → ZMod 2)) ≃+* ColumnFiniteMatrix Λ (ι → ZMod 2) :=
  let R := Ring.cofiniteConstSubring ι
  let _ : Module Rᵐᵒᵖ (Λ →₀ (ι → ZMod 2)) := Module.compHom (Λ →₀ (ι → ZMod 2)) R.subtype.op
  let eOp : (ι → ZMod 2) ≃ₗ[(ι → ZMod 2)ᵐᵒᵖ] (ι → ZMod 2)ᵐᵒᵖ :=
    { MulOpposite.opEquiv with
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
        change MulOpposite.op (x * a) = MulOpposite.op a * MulOpposite.op x
        exact MulOpposite.op_mul x a }
  let _ : Module.Projective (ι → ZMod 2)ᵐᵒᵖ (Λ →₀ (ι → ZMod 2)) :=
    Module.Projective.of_equiv (Finsupp.mapRange.linearEquiv eOp).symm
  (endRingEquivOfProjective (cofiniteConstSubring_isMaximalRightQuotientRing ι).1
    (M := Λ →₀ (ι → ZMod 2))).symm.trans
    (endFinsuppRingEquivColumnFiniteMatrix Λ (ι → ZMod 2))

end ColumnFiniteMatrices

/-! ### 4. Theorem 4.5 and Corollary 4.6: Endomorphism Rings of Rational Hulls -/

section FreeRationalHullEndomorphisms

private def endFunRingEquivMatrix (A : Type u) [Ring A] (n : Type w) [Fintype n] [DecidableEq n] :
    Module.End Aᵐᵒᵖ (n → A) ≃+* Matrix n n A where
  toFun φ := Matrix.of fun i j ↦ φ (Function.update (0 : n → A) j 1) i
  invFun M :=
    { toFun := fun v i ↦ ∑ j : n, M i j * v j
      map_add' := fun u v ↦ funext fun i ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ funext fun i ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
        change (∑ j : n, M i j * (v j * a)) = (∑ j : n, M i j * v j) * a
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm }
  left_inv φ := LinearMap.ext fun v ↦ funext fun i ↦ by
    have hv : v = ∑ j : n, MulOpposite.op (v j) • Function.update (0 : n → A) j 1 := by
      ext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp [MulOpposite.smul_eq_mul_unop]
      · intro j _ hjk; simp [Function.update_of_ne (Ne.symm hjk)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    conv_rhs => rw [hv, map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    rw [Matrix.of_apply, φ.map_smul, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
  right_inv M := Matrix.ext fun i j ↦ by
    change (∑ k : n, M i k * Function.update (0 : n → A) j 1 k) = M i j
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Function.update_of_ne hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  map_mul' φ ψ := Matrix.ext fun i j ↦ by
    change φ (ψ (Function.update (0 : n → A) j 1)) i =
      ∑ k : n, φ (Function.update (0 : n → A) k 1) i * ψ (Function.update (0 : n → A) j 1) k
    have hψ : ψ (Function.update (0 : n → A) j 1) =
        ∑ k : n, MulOpposite.op (ψ (Function.update (0 : n → A) j 1) k) •
          Function.update (0 : n → A) k 1 := by
      ext r
      rw [Finset.sum_apply, Finset.sum_eq_single r]
      · simp [MulOpposite.smul_eq_mul_unop]
      · intro k _ hkr; simp [Function.update_of_ne (Ne.symm hkr)]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    conv_lhs => rw [hψ, map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [φ.map_smul, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  map_add' _ _ := rfl

private noncomputable def toCFMFun {Q : Type u} [Ring Q] {n : Type u} [Fintype n] [DecidableEq n]
    {Λ : Type u} (Φ : Module.End Qᵐᵒᵖ (Λ →₀ (n → Q))) :
    ColumnFiniteMatrix.{u, u} Λ (Module.End Qᵐᵒᵖ (n → Q)) := by
  classical
  exact
    { col := fun j ↦
        Finsupp.onFinset
          (Finset.univ.biUnion fun k : n ↦
            (Φ (Finsupp.single j (Function.update (0 : n → Q) k 1))).support)
          (fun i ↦
            { toFun := fun b ↦ Φ (Finsupp.single j b) i
              map_add' := fun b₁ b₂ ↦ by rw [Finsupp.single_add, map_add, Finsupp.add_apply]
              map_smul' := fun r b ↦ by
                rw [RingHom.id_apply, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply] })
          (fun i hi ↦ by
            by_contra hnot
            apply hi
            refine LinearMap.ext fun b ↦ funext fun r ↦ ?_
            change (Φ (Finsupp.single j b)) i r = 0
            have hb : b = ∑ k : n, MulOpposite.op (b k) • Function.update (0 : n → Q) k 1 := by
              ext s
              rw [Finset.sum_apply, Finset.sum_eq_single s]
              · simp [MulOpposite.smul_eq_mul_unop]
              · intro k _ hks; simp [Function.update_of_ne (Ne.symm hks)]
              · intro hs; exact absurd (Finset.mem_univ s) hs
            rw [hb, show Finsupp.single j
                (∑ k : n, MulOpposite.op (b k) • Function.update (0 : n → Q) k 1) =
                ∑ k : n, Finsupp.single j
                  (MulOpposite.op (b k) • Function.update (0 : n → Q) k 1)
                from map_sum (Finsupp.singleAddHom j) _ _,
              map_sum, Finsupp.finsetSum_apply, Finset.sum_apply]
            exact Finset.sum_eq_zero fun k _ ↦ by
              rw [← Finsupp.smul_single, map_smul, Finsupp.smul_apply, Pi.smul_apply]
              have hk0 : Φ (Finsupp.single j (Function.update (0 : n → Q) k 1)) i = 0 :=
                Finsupp.notMem_support_iff.mp fun hmem ↦
                  hnot (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hmem⟩)
              rw [hk0, Pi.zero_apply, smul_zero]) }

private noncomputable def ofCFMFun {Q : Type u} [Ring Q] {n : Type u}
    {Λ : Type u} (M : ColumnFiniteMatrix.{u, u} Λ (Module.End Qᵐᵒᵖ (n → Q))) :
    Module.End Qᵐᵒᵖ (Λ →₀ (n → Q)) where
  toFun x := x.sum fun j b ↦ (M.col j).mapRange (fun ψ : Module.End Qᵐᵒᵖ (n → Q) ↦ ψ b) (by simp)
  map_add' x y := Finsupp.sum_add_index'
    (fun _ ↦ Finsupp.ext fun _ ↦ funext fun _ ↦ by simp)
    (fun _ _ _ ↦ Finsupp.ext fun _ ↦ funext fun _ ↦ by simp)
  map_smul' r x := by
    rw [RingHom.id_apply,
      Finsupp.sum_smul_index' (fun _ ↦ Finsupp.ext fun _ ↦ funext fun _ ↦ by simp),
      Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finsupp.ext fun i ↦ funext fun s ↦ ?_
    simp [map_smul]

private lemma ofCFMFun_toCFMFun {Q : Type u} [Ring Q] {n : Type u} [Fintype n] [DecidableEq n]
    {Λ : Type u} (Φ : Module.End Qᵐᵒᵖ (Λ →₀ (n → Q))) :
    ofCFMFun (toCFMFun Φ) = Φ := by
  refine LinearMap.ext fun x ↦ Finsupp.ext fun i ↦ funext fun r ↦ ?_
  conv_rhs => rw [← Finsupp.sum_single x, map_finsuppSum]
  change ((x.sum fun j b ↦ ((toCFMFun Φ).col j).mapRange
    (fun ψ : Module.End Qᵐᵒᵖ (n → Q) ↦ ψ b) (by simp)) i) r =
    ((x.sum fun j b ↦ Φ (Finsupp.single j b)) i) r
  simp only [Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ rfl

private lemma ofCFMFun_single {Q : Type u} [Ring Q] {n : Type u}
    {Λ : Type u} (M : ColumnFiniteMatrix.{u, u} Λ (Module.End Qᵐᵒᵖ (n → Q)))
    (j : Λ) (b : n → Q) :
    ofCFMFun M (Finsupp.single j b) = (M.col j).mapRange (fun ψ ↦ ψ b) (by simp) := by
  change (Finsupp.single j b).sum
    (fun k c ↦ (M.col k).mapRange (fun ψ : Module.End Qᵐᵒᵖ (n → Q) ↦ ψ c) (by simp)) = _
  exact Finsupp.sum_single_index (Finsupp.ext fun _ ↦ funext fun _ ↦ by simp)

private lemma toCFMFun_ofCFMFun {Q : Type u} [Ring Q] {n : Type u} [Fintype n] [DecidableEq n]
    {Λ : Type u} (M : ColumnFiniteMatrix.{u, u} Λ (Module.End Qᵐᵒᵖ (n → Q))) :
    toCFMFun (ofCFMFun M) = M := by
  refine ColumnFiniteMatrix.ext_col fun j ↦ Finsupp.ext fun i ↦
    LinearMap.ext fun b ↦ funext fun r ↦ ?_
  change ((toCFMFun (ofCFMFun M)).col j i b) r = M.col j i b r
  dsimp only [toCFMFun]
  rw [Finsupp.onFinset_apply]
  change (ofCFMFun M (Finsupp.single j b) i) r = M.col j i b r
  rw [ofCFMFun_single, Finsupp.mapRange_apply]

private lemma ofCFMFun_mul {Q : Type u} [Ring Q] {n : Type u}
    {Λ : Type u} (M N : ColumnFiniteMatrix.{u, u} Λ (Module.End Qᵐᵒᵖ (n → Q))) :
    ofCFMFun (M * N) = ofCFMFun M * ofCFMFun N := by
  refine LinearMap.ext fun x ↦ Finsupp.ext fun i ↦ funext fun r ↦ ?_
  have hL : ∀ j b, (((M * N).col j).mapRange
        (fun ψ : Module.End Qᵐᵒᵖ (n → Q) ↦ ψ b) (by simp)) i =
      (ofCFMFun M (ofCFMFun N (Finsupp.single j b))) i := fun j b ↦ by
    rw [ofCFMFun_single]
    change (((N.col j).sum fun k α ↦ MulOpposite.op α • M.col k) i) b =
      (((N.col j).mapRange (fun ψ : Module.End Qᵐᵒᵖ (n → Q) ↦ ψ b) (by simp)).sum fun k c ↦
        (M.col k).mapRange (fun ψ : Module.End Qᵐᵒᵖ (n → Q) ↦ ψ c) (by simp)) i
    rw [Finsupp.sum_mapRange_index (fun _ ↦ Finsupp.ext fun _ ↦ funext fun _ ↦ by simp)]
    simp only [Finsupp.sum, Finsupp.finsetSum_apply, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ rfl
  change ((x.sum fun j b ↦ ((M * N).col j).mapRange
    (fun ψ : Module.End Qᵐᵒᵖ (n → Q) ↦ ψ b) (by simp)) i) r = (ofCFMFun M (ofCFMFun N x) i) r
  conv_rhs => rw [← Finsupp.sum_single x, map_finsuppSum, map_finsuppSum]
  simp only [Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ congrFun (hL j (x j)) r

private noncomputable def endFinsuppFunRingEquivColumnFiniteMatrixEnd
    (Q : Type u) [Ring Q] (n : Type u) [Fintype n] [DecidableEq n] (Λ : Type u) :
    Module.End Qᵐᵒᵖ (Λ →₀ (n → Q)) ≃+* ColumnFiniteMatrix.{u, u} Λ (Module.End Qᵐᵒᵖ (n → Q)) where
  toFun := toCFMFun
  invFun := ofCFMFun
  left_inv := ofCFMFun_toCFMFun
  right_inv := toCFMFun_ofCFMFun
  map_mul' Φ Ψ := by
    rw [← toCFMFun_ofCFMFun (toCFMFun Φ * toCFMFun Ψ), ofCFMFun_mul,
      ofCFMFun_toCFMFun, ofCFMFun_toCFMFun]
  map_add' _ _ :=
    ColumnFiniteMatrix.ext_col fun _ ↦ Finsupp.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

private theorem isRationallyComplete_finsupp_fun_maximalQuotient
    (R : Type u) [Ring R] (n : Type u) (Λ : Type u)
    (h : IsNoetherianRing Rᵐᵒᵖ ∨ Finite Λ) :
    Module.IsRationallyComplete Rᵐᵒᵖ (Λ →₀ (n → Ring.MaximalRightQuotient R)) := by
  classical
  let Q := Ring.MaximalRightQuotient R
  have hQ_rc : Module.IsRationallyComplete Rᵐᵒᵖ (n → Q) := isRationallyComplete_pi
  rcases h with hnoeth | hfin
  · rw [Module.isRationallyComplete_iff]
    intro F _ _ f hf hden z
    let E := Module.InjectiveHull Rᵐᵒᵖ (n → Q)
    let e₀ := Module.injectiveHullEmbed Rᵐᵒᵖ (n → Q)
    have hE_inj : Module.Injective Rᵐᵒᵖ (Λ →₀ E) := inferInstance
    let ιE : (Λ →₀ (n → Q)) →ₗ[Rᵐᵒᵖ] (Λ →₀ E) := Finsupp.mapRange.linearMap e₀
    have hιE_inj : Function.Injective ιE :=
      Finsupp.mapRange_injective e₀ (map_zero e₀) (Module.injectiveHullEmbed_injective Rᵐᵒᵖ _)
    obtain ⟨g, hg⟩ := hE_inj.out f hf ιE
    have hgf : g ∘ₗ f = ιE := LinearMap.ext hg
    have hg_inj : Function.Injective g :=
      hden.isEssential.injective_of_injective_comp (by rw [hgf]; exact hιE_inj)
    have hmem : ∀ k : Λ, g z k ∈ LinearMap.range e₀ := fun k ↦ by
      rw [← Module.isRationallyComplete_iff_rationalHullSubmodule_eq_range.mp hQ_rc]
      intro ϑ hϑ
      let φ : F →ₗ[Rᵐᵒᵖ] E := ϑ ∘ₗ (Finsupp.lapply k) ∘ₗ g
      have hker : LinearMap.range f ≤ LinearMap.ker φ := by
        rintro _ ⟨w, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, hg w]
        exact hϑ ⟨w k, rfl⟩
      have hφ0 : φ = 0 := by
        ext m; by_contra hm0
        obtain ⟨r, ⟨q, hq⟩, hr0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp
          (Module.isEssential_range_injectiveHullEmbed Rᵐᵒᵖ (n → Q)) (φ m) hm0
        have hq0 : q ≠ 0 := fun h0 ↦ hr0 (by rw [← hq, h0, map_zero])
        have hsq0 : f (Finsupp.single k q) ≠ 0 := fun h0 ↦ hq0 <| by
          simpa using DFunLike.congr_fun (hf (h0.trans (map_zero f).symm)) k
        obtain ⟨a, har, hasq⟩ := Submodule.isDenseSubmodule_iff.mp hden
          (r • m) (f (Finsupp.single k q)) hsq0
        have har0 : φ (a • (r • m)) = 0 := hker har
        rw [map_smul, map_smul, ← hq, ← map_smul] at har0
        have haq : a • q = 0 :=
          Module.injectiveHullEmbed_injective Rᵐᵒᵖ (n → Q) (har0.trans (map_zero e₀).symm)
        apply hasq; rw [← map_smul, Finsupp.smul_single, haq, Finsupp.single_zero, map_zero]
      exact LinearMap.congr_fun hφ0 z
    let w : Λ →₀ (n → Q) :=
      Finsupp.onFinset (g z).support (fun k ↦ (hmem k).choose) fun k hk ↦ by
        by_contra hk_not; apply hk
        apply Module.injectiveHullEmbed_injective Rᵐᵒᵖ (n → Q)
        rw [(hmem k).choose_spec, Finsupp.notMem_support_iff.mp hk_not, map_zero]
    refine ⟨w, hg_inj ?_⟩
    rw [hg w]; ext k; exact (hmem k).choose_spec
  · have : Finite Λ := hfin; have : Fintype Λ := Fintype.ofFinite Λ
    have hpi : Module.IsRationallyComplete Rᵐᵒᵖ (Λ → (n → Q)) := isRationallyComplete_pi
    exact (Finsupp.linearEquivFunOnFinite Rᵐᵒᵖ (n → Q) Λ).isRationallyComplete_iff.mpr hpi

private noncomputable def rationalHullFinsuppFreeEquiv
    (R : Type u) [Ring R] {M : Type u} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    {n : Type u} [Fintype n] [DecidableEq n] (eM : M ≃ₗ[Rᵐᵒᵖ] (n → R))
    (Λ : Type u) (h : IsNoetherianRing Rᵐᵒᵖ ∨ Finite Λ) :
    Module.RationalHull Rᵐᵒᵖ (Λ →₀ M) ≃ₗ[Rᵐᵒᵖ] (Λ →₀ (n → Ring.MaximalRightQuotient R)) := by
  classical
  let Q := Ring.MaximalRightQuotient R; let jR := Ring.toMaximalRightQuotient R
  let jLin : R →ₗ[Rᵐᵒᵖ] Q :=
    { toFun := jR
      map_add' := map_add jR
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
        change jR (x * a) = MulOpposite.op a • jR x
        rw [map_mul, ← Ring.mul_toMaximalRightQuotient] }
  let gFun : (n → R) →ₗ[Rᵐᵒᵖ] (n → Q) :=
    { toFun := fun v i ↦ jLin (v i)
      map_add' := fun _ _ ↦ funext fun i ↦ map_add jLin _ _
      map_smul' := fun r v ↦ funext fun i ↦ map_smul jLin r (v i) }
  let g : (Λ →₀ M) →ₗ[Rᵐᵒᵖ] (Λ →₀ (n → Q)) := Finsupp.mapRange.linearMap (gFun ∘ₗ eM.toLinearMap)
  have hg_inj : Function.Injective g :=
    Finsupp.mapRange_injective _ (map_zero _) fun a b hab ↦ eM.injective <| funext fun i ↦
      Ring.toMaximalRightQuotient_injective R (congrFun hab i)
  have hg_den : (LinearMap.range g).IsDenseSubmodule := by
    rw [Submodule.isDenseSubmodule_iff]
    intro x y hy
    have hfin : ∀ (T : Finset (Λ × n)) (r₀ : R), MulOpposite.op r₀ • y ≠ 0 →
        ∃ r : R, (∀ p ∈ T, x p.1 p.2 * jR (r₀ * r) ∈ Set.range jR) ∧
          MulOpposite.op (r₀ * r) • y ≠ 0 := by
      intro T; induction T using Finset.induction_on with
      | empty =>
        exact fun r₀ hr₀ ↦ ⟨1, fun _ hp ↦ (Finset.notMem_empty _ hp).elim, by simpa using hr₀⟩
      | insert a T _ ih =>
        intro r₀ hr₀; obtain ⟨r₁, hT, hy₁⟩ := ih r₀ hr₀
        obtain ⟨k₀, hyk₀⟩ := Finsupp.ne_iff.mp hy₁; obtain ⟨i₀, hyk₀i₀⟩ := Function.ne_iff.mp hyk₀
        have hyk₀i₀' : y k₀ i₀ * jR (r₀ * r₁) ≠ 0 := by
          rw [Ring.mul_toMaximalRightQuotient]
          simpa [Finsupp.smul_apply, Pi.smul_apply] using hyk₀i₀
        obtain ⟨r₂, ⟨c, hc⟩, hy₂⟩ := (Ring.toMaximalRightQuotient_isRightQuotientRing R).2
          (x a.1 a.2 * jR (r₀ * r₁)) (y k₀ i₀ * jR (r₀ * r₁)) hyk₀i₀'
        refine ⟨r₁ * r₂, fun p hp ↦ ?_, fun h0 ↦ hy₂ ?_⟩
        · rcases Finset.mem_insert.mp hp with rfl | hpT
          · exact ⟨c, by rw [← mul_assoc, map_mul, ← mul_assoc, hc]⟩
          · obtain ⟨d, hd⟩ := hT p hpT
            exact ⟨d * r₂, by rw [map_mul, hd, mul_assoc, ← map_mul, mul_assoc]⟩
        · have h0' := congrFun (DFunLike.congr_fun h0 k₀) i₀
          rw [Finsupp.smul_apply, Pi.smul_apply, ← Ring.mul_toMaximalRightQuotient,
            ← mul_assoc, map_mul, ← mul_assoc] at h0'
          exact h0'
    obtain ⟨r, hr, hry⟩ := hfin (x.support ×ˢ Finset.univ) 1 (by simpa using hy)
    have hcell : ∀ k : Λ, ∀ i : n, ∃ a : R, jR a = x k i * jR (1 * r) := fun k i ↦ by
      by_cases hk : k ∈ x.support
      · exact hr (k, i) (Finset.mem_product.mpr ⟨hk, Finset.mem_univ i⟩)
      · exact ⟨0, by simp [Finsupp.notMem_support_iff.mp hk]⟩
    let u : Λ →₀ M :=
      Finsupp.onFinset x.support (fun k ↦ eM.symm fun i ↦ (hcell k i).choose) fun k hk ↦ by
        by_contra hk_not; apply hk; rw [EmbeddingLike.map_eq_zero_iff]; ext i
        apply Ring.toMaximalRightQuotient_injective R
        rw [(hcell k i).choose_spec, Finsupp.notMem_support_iff.mp hk_not, Pi.zero_apply,
          zero_mul, Pi.zero_apply, map_zero]
    refine ⟨MulOpposite.op (1 * r), ⟨u, Finsupp.ext fun k ↦ funext fun i ↦ ?_⟩, hry⟩
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, Finsupp.smul_apply,
      Pi.smul_apply, ← Ring.mul_toMaximalRightQuotient]
    change jR (eM (u k) i) = x k i * jR (1 * r)
    have huk : eM (u k) = fun i ↦ (hcell k i).choose := by
      dsimp only [u]; rw [Finsupp.onFinset_apply, eM.apply_symm_apply]
    rw [huk]; exact (hcell k i).choose_spec
  have : Module.IsRationallyComplete Rᵐᵒᵖ (Λ →₀ (n → Q)) :=
    isRationallyComplete_finsupp_fun_maximalQuotient R n Λ h
  exact rationalHullEquivOfDense hg_inj hg_den

/-- **Theorem 4.5**: if $M$ is a finitely generated free right
$R$-module with $S = \mathrm{End}_R(M)$, and either $R$ is right Noetherian or $\Lambda$ is finite,
then $\mathrm{End}_R(\widetilde{E}(M^{(\Lambda)})) \simeq \mathsf{CFM}_\Lambda(Q(S))$. -/
noncomputable def endRationalHullFinsuppEquivColumnFiniteMatrix
    (R : Type u) [Ring R] {M : Type u} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    {n : Type u} [Fintype n] [DecidableEq n] (eM : M ≃ₗ[Rᵐᵒᵖ] (n → R))
    (Λ : Type u) (h : IsNoetherianRing Rᵐᵒᵖ ∨ Finite Λ) :
    Module.End Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ (Λ →₀ M)) ≃+*
      ColumnFiniteMatrix Λ (Ring.MaximalRightQuotient (Module.End Rᵐᵒᵖ M)) := by
  let Q := Ring.MaximalRightQuotient R
  let e1 : Module.End Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ (Λ →₀ M)) ≃+*
      Module.End Rᵐᵒᵖ (Λ →₀ (n → Q)) := (rationalHullFinsuppFreeEquiv R eM Λ h).conjRingEquiv
  let e2 : Module.End Rᵐᵒᵖ (Λ →₀ (n → Q)) ≃+* Module.End Qᵐᵒᵖ (Λ →₀ (n → Q)) :=
    (endRingEquivOfRelDense_of_isRightQuotientRing
      (Ring.toMaximalRightQuotient_isRightQuotientRing R)
      (fun m r ↦ by
        ext k i; rw [Finsupp.smul_apply, Pi.smul_apply]
        exact (Ring.mul_toMaximalRightQuotient (m k i) r).symm)
      fun h m hm ↦ by
        obtain ⟨k, hmk⟩ := Finsupp.ne_iff.mp hm; obtain ⟨i, hmki⟩ := Function.ne_iff.mp hmk
        obtain ⟨r, hr1, hr2⟩ := (Ring.toMaximalRightQuotient_isRightQuotientRing R).2 h (m k i) hmki
        refine ⟨r, hr1, fun h0 ↦ hr2 ?_⟩
        have h0' := congrFun (DFunLike.congr_fun h0 k) i
        rw [Finsupp.smul_apply, Pi.smul_apply, ← Ring.mul_toMaximalRightQuotient] at h0'
        exact h0').symm
  let e3 : Module.End Qᵐᵒᵖ (Λ →₀ (n → Q)) ≃+* ColumnFiniteMatrix Λ (Module.End Qᵐᵒᵖ (n → Q)) :=
    endFinsuppFunRingEquivColumnFiniteMatrixEnd Q n Λ
  let eEndR : Matrix n n R ≃+* Module.End Rᵐᵒᵖ M :=
    (endFunRingEquivMatrix R n).symm.trans eM.symm.conjRingEquiv
  let eQEnd : Module.End Qᵐᵒᵖ (n → Q) ≃+* Ring.MaximalRightQuotient (Module.End Rᵐᵒᵖ M) :=
    ((endFunRingEquivMatrix Q n).trans (Ring.maximalRightQuotientMatrixEquiv R n).symm).trans
      ((Ring.toMaximalRightQuotient_isMaximalRightQuotientRing (Matrix n n R)).unique_ringEquiv
        (by
          have heEndR_qr : eEndR.toRingHom.IsRightQuotientRing :=
            ⟨eEndR.injective, fun p q hq ↦ ⟨1, ⟨eEndR.symm p, by simp⟩, by simpa using hq⟩⟩
          have heEndRSymm_qr : eEndR.symm.toRingHom.IsRightQuotientRing :=
            ⟨eEndR.symm.injective, fun p q hq ↦ ⟨1, ⟨eEndR p, by simp⟩, by simpa using hq⟩⟩
          have hι : ((Ring.toMaximalRightQuotient (Module.End Rᵐᵒᵖ M)).comp
              eEndR.toRingHom).IsRightQuotientRing :=
            heEndR_qr.comp (Ring.toMaximalRightQuotient_isRightQuotientRing (Module.End Rᵐᵒᵖ M))
          refine ⟨hι, fun {H} _ ι hι' ↦ ?_⟩
          obtain ⟨σ, hσ, hσ_uniq⟩ :=
            (Ring.toMaximalRightQuotient_isMaximalRightQuotientRing (Module.End Rᵐᵒᵖ M)).2
              (ι.comp eEndR.symm.toRingHom) (heEndRSymm_qr.comp hι')
          refine ⟨σ, ?_, fun τ hτ ↦ hσ_uniq τ ?_⟩
          · ext A; simpa using DFunLike.congr_fun hσ (eEndR A)
          · ext A; simpa using DFunLike.congr_fun hτ (eEndR.symm A))).choose
  exact ((e1.trans e2).trans e3).trans (ColumnFiniteMatrix.mapRingEquiv Λ eQEnd)

/-- **Corollary 4.6**: for any finitely generated free right $R$-module $M$,
$Q(\mathrm{End}_R(M)) \simeq \mathrm{End}_R(\widetilde{E}(M))$. -/
noncomputable def maximalRightQuotientEndEquivEndRationalHull
    (R : Type u) [Ring R] {M : Type u} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    {n : Type u} [Fintype n] [DecidableEq n] (eM : M ≃ₗ[Rᵐᵒᵖ] (n → R)) :
    Ring.MaximalRightQuotient (Module.End Rᵐᵒᵖ M) ≃+*
      Module.End Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ M) := by
  let eThm :=
    endRationalHullFinsuppEquivColumnFiniteMatrix R eM PUnit.{u + 1} (Or.inr inferInstance)
  let eUnit : Module.RationalHull Rᵐᵒᵖ M ≃ₗ[Rᵐᵒᵖ]
      Module.RationalHull Rᵐᵒᵖ (PUnit.{u + 1} →₀ M) := by
    let e0 : M ≃ₗ[Rᵐᵒᵖ] (PUnit.{u + 1} →₀ M) :=
      ((Finsupp.linearEquivFunOnFinite Rᵐᵒᵖ M PUnit.{u + 1}).trans
      { toFun := fun f ↦ f PUnit.unit
        invFun := fun m _ ↦ m
        left_inv := fun f ↦ funext fun u ↦ by cases u; rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }).symm
    let g := (Module.rationalHullEmbed Rᵐᵒᵖ (PUnit.{u + 1} →₀ M)) ∘ₗ e0.toLinearMap
    exact rationalHullEquivOfDense ((Module.rationalHullEmbed_injective Rᵐᵒᵖ _).comp e0.injective)
      (by
        rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e0)]
        exact Module.isDenseSubmodule_range_rationalHullEmbed Rᵐᵒᵖ _)
  exact (ColumnFiniteMatrix.uniqueRingEquiv PUnit.{u + 1} _).symm.trans
    (eThm.symm.trans eUnit.symm.conjRingEquiv)

end FreeRationalHullEndomorphisms

end Papers.arxiv_2309_12621

