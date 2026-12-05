module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gangyong Lee, "The rational hull of
   modules", arXiv:2309.12621, https://arxiv.org/abs/2309.12621v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12621.ContinuousAndExamples
public import Papers.arxiv_2309_12621.Counterexamples
public import Papers.arxiv_2309_12621.QuotientEndomorphism

import PaperLib.RingTheory.QuasiFrobenius.BassPapp
import Mathlib.Algebra.Module.Projective
import TauCeti.Algebra.Module.Injective.Basic

/-!
# Polyform Modules, Quasi-Injective Endomorphisms, and Nonsingular Specializations

This module formalizes Section 4 part 2 (`lines 633–708`: Lemma 4.8 through Corollary 4.13) of
Gangyong Lee, *The rational hull of modules* (`arXiv:2309.12621`), including the disproof and
polyform repair of Corollary 4.10.

## Main declarations

- **Polyform/quasi-injective endomorphisms & Corollary 4.10 disproof + repair (Lem 4.8–Cor 4.13)**:
  `isPolyform_iff_rationalHull`, `endRingEquivRationalHullOfIsQuasiInjective_paper`,
  `isQuasiInjective_iff_bijective_endToRationalHull_of_isPolyform_paper`,
  `not_isRightSelfInjective_end_ratModInt`,
  `isEmpty_maximalRightQuotientEnd_ringEquiv_endRationalHull_ratModInt`,
  `not_forall_isQuasiInjective_maximalRightQuotientEnd_ringEquiv`,
  `nonvacuity_quasiInjectiveModule`,
  `maximalRightQuotientEndRingEquivEndRationalHull`, `upperTriangularBottomRightIdeal`,
  `rationalHullUpperTriangularBottomRightEquiv`,
  `not_surjective_rationalHullEmbed_upperTriangularBottomRight`,
  `endUpperTriangularBottomRightRingEquiv`,
  `fieldRingEquivEndRationalHullUpperTriangularBottomRight`,
  `endToInjectiveHullOfIsNonsingular`, `endToInjectiveHullOfIsNonsingular_injective`,
  `isQuasiInjective_iff_bijective_endToInjectiveHull`,
  `endRingEquivOfIsNonsingular`, `endRingEquivOfInjectiveProjective`,
  `endRingEquivInjectiveHull_of_isNonsingular_of_isQuasiInjective`,
  `endRingEquivRationalHull_of_isQuasiInjective_of_injective_projective`.

## Source correspondence

- `main.tex`, Section 4 part 2 (lines 633–708):
  - Lem 4.8 (`\label{perknmhr}`, 634–653): `isPolyform_iff_rationalHull`.
  - Prop 4.9 (`\label{qiiso}`, 658–670): `endRingEquivRationalHullOfIsQuasiInjective_paper`,
    `isQuasiInjective_iff_bijective_endToRationalHull_of_isPolyform_paper`.
  - Cor 4.10 (673–678): `not_isRightSelfInjective_end_ratModInt`,
    `isEmpty_maximalRightQuotientEnd_ringEquiv_endRationalHull_ratModInt`,
    `not_forall_isQuasiInjective_maximalRightQuotientEnd_ringEquiv`,
    `nonvacuity_quasiInjectiveModule`,
    `maximalRightQuotientEndRingEquivEndRationalHull`.
  - Ex 4.11 (683–685): `upperTriangularTwoSubring`, `upperTriangularBottomRightIdeal`,
    `rationalHullUpperTriangularBottomRightEquiv`,
    `not_surjective_rationalHullEmbed_upperTriangularBottomRight`,
    `endUpperTriangularBottomRightRingEquiv`,
    `fieldRingEquivEndRationalHullUpperTriangularBottomRight`.
  - Cor 4.12 (690–695): `endToInjectiveHullOfIsNonsingular`,
    `endToInjectiveHullOfIsNonsingular_injective`,
    `isQuasiInjective_iff_bijective_endToInjectiveHull`.
  - Cor 4.13(i)–(iv) (701–708): `endRingEquivOfIsNonsingular`,
    `endRingEquivOfInjectiveProjective`,
    `endRingEquivInjectiveHull_of_isNonsingular_of_isQuasiInjective`,
    `endRingEquivRationalHull_of_isQuasiInjective_of_injective_projective`.

## Formalization notes

- Corollary 4.10 (`lines 673–678`) asserts
  $Q(\mathrm{End}_R(M)) \cong \mathrm{End}_R(\widetilde{E}(M))$ for every quasi-injective module
  $M$ by claiming $\mathrm{End}_R(M)$ is right self-injective. Over $R = \mathbb{Z}$,
  $M = \mathbb{Q}/\mathbb{Z}$ is injective (hence quasi-injective) with $\widetilde{E}(M) = M$,
  but $\mathrm{End}_{\mathbb{Z}}(\mathbb{Q}/\mathbb{Z})$ is not right self-injective
  (multiplication by $2$ is regular in $\mathrm{End}_{\mathbb{Z}}(\mathbb{Q}/\mathbb{Z})$ yet
  not invertible on $\mathbb{Q}/\mathbb{Z}$). Adding `[Module.IsPolyform Rᵐᵒᵖ M]` (Utumi's
  endomorphism theorem) repairs the corollary.
-/

public section

namespace Papers.arxiv_2309_12621

open PaperLib

universe u v w

/-! ### 6. Lemma 4.8, Proposition 4.9, and Corollary 4.10 (Disproof & Repair) -/

section PolyformAndCorollary4_10

/-- **Lemma 4.8**: a right $R$-module $M$ is polyform if and only if its
rational hull $\widetilde{E}(M)$ is both polyform and quasi-injective. -/
theorem isPolyform_iff_rationalHull (R : Type u) (M : Type u) [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] :
    Module.IsPolyform Rᵐᵒᵖ M ↔
      Module.IsPolyform Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ M) ∧
        Module.IsQuasiInjective Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ M) :=
  @Module.isPolyform_iff_rationalHull Rᵐᵒᵖ M _ _ _

/-- **Proposition 4.9 (`\label{qiiso}`, forward direction)**: if $M$ is a quasi-injective right
$R$-module, then the canonical embedding
$\Omega : \mathrm{End}_R(M) \to \mathrm{End}_R(\widetilde{E}(M))$ is an isomorphism of rings. -/
noncomputable def endRingEquivRationalHullOfIsQuasiInjective_paper
    (R : Type u) (M : Type u) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    [Module.IsQuasiInjective Rᵐᵒᵖ M] :
    Module.End Rᵐᵒᵖ M ≃+* Module.End Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ M) :=
  @Module.endRingEquivRationalHullOfIsQuasiInjective Rᵐᵒᵖ M _ _ _ _

/-- **Proposition 4.9 (`\label{qiiso}`, polyform converse)**: when $M$ is a polyform right
$R$-module, $M$ is quasi-injective if and only if $\Omega : \mathrm{End}_R(M) \to
\mathrm{End}_R(\widetilde{E}(M))$ is bijective. -/
theorem isQuasiInjective_iff_bijective_endToRationalHull_of_isPolyform_paper
    (R : Type u) (M : Type u) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    [Module.IsPolyform Rᵐᵒᵖ M] :
    Module.IsQuasiInjective Rᵐᵒᵖ M ↔ Function.Bijective (Module.endToRationalHull Rᵐᵒᵖ M) :=
  @Module.isQuasiInjective_iff_bijective_endToRationalHull_of_isPolyform Rᵐᵒᵖ M _ _ _ _

/-- Scoped right `ℤ`-module structure on `ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)`. -/
scoped instance instModuleIntOpRatModInt :
    Module ℤᵐᵒᵖ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) where
  smul r x := r.unop • x
  one_smul x := one_zsmul x
  mul_smul r s x := by
    change (s.unop * r.unop) • x = r.unop • (s.unop • x)
    rw [mul_comm, mul_zsmul]
  smul_zero r := zsmul_zero r.unop
  smul_add r x y := smul_add r.unop x y
  add_smul r s x := add_smul r.unop s.unop x
  zero_smul x := zero_zsmul x

private theorem op_int_smul_ratModInt (n : ℤ) (x : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    MulOpposite.op n • x = n • x := rfl

/-- **Corollary 4.10 disproof (step 1)**: $\mathbb{Q}/\mathbb{Z}$ is injective (hence
quasi-injective) as a right $\mathbb{Z}$-module. -/
theorem injective_ratModInt_intOp :
    Module.Injective ℤᵐᵒᵖ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
  let M := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)
  let _ : DivisibleBy M ℤ :=
    { div := fun x n ↦ if n = 0 then 0 else QuotientAddGroup.mk (x.out / (n : ℚ))
      div_zero := fun _ ↦ by simp
      div_cancel := fun {n} x hn ↦ by
        have hqn : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
        simp only [hn, ↓reduceIte]
        have hmul : n • (QuotientAddGroup.mk (x.out / (n : ℚ)) : M) =
            QuotientAddGroup.mk (n • (x.out / (n : ℚ))) := rfl
        rw [hmul, zsmul_eq_mul, mul_div_cancel₀ _ hqn, QuotientAddGroup.out_eq'] }
  have hbaer : Module.Baer ℤ M := Module.Baer.of_divisible M
  rw [Module.injective_iff_forall_isBaerMultiplier]
  intro I α
  let I₀ : Ideal ℤ := I.comap (RingEquiv.toOpposite ℤ : ℤ →+* ℤᵐᵒᵖ)
  let α₀ : I₀ →ₗ[ℤ] M :=
    { toFun := fun n ↦ α ⟨MulOpposite.op n.1, n.2⟩
      map_add' := fun a b ↦
        (congrArg α (Subtype.ext (MulOpposite.op_add a.1 b.1))).trans (α.map_add _ _)
      map_smul' := fun r a ↦
        (congrArg α (Subtype.ext (show MulOpposite.op (r • a.1) =
            MulOpposite.op r • MulOpposite.op a.1 by
          rw [smul_eq_mul, smul_eq_mul, ← MulOpposite.op_mul, mul_comm]))).trans
          ((α.map_smul _ _).trans (op_int_smul_ratModInt r _)) }
  obtain ⟨β, hβ⟩ := hbaer I₀ α₀
  refine ⟨β 1, Ideal.isBaerMultiplier_iff.mpr fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨n, rfl⟩ := MulOpposite.op_surjective y
  have hβn : β n = n • β 1 := by simpa [zsmul_one] using map_zsmul β n 1
  rw [op_int_smul_ratModInt, ← hβn, hβ n hy]; rfl

/-- **Corollary 4.10 disproof (step 2)**: $\mathbb{Q}/\mathbb{Z}$ is quasi-injective over
$\mathbb{Z}$. -/
theorem isQuasiInjective_ratModInt_intOp :
    Module.IsQuasiInjective ℤᵐᵒᵖ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :=
  let _ : Module.Injective ℤᵐᵒᵖ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := injective_ratModInt_intOp
  inferInstance

private theorem two_mul_end_ratModInt_injective :
    Function.Injective fun φ : Module.End ℤᵐᵒᵖ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ↦
      (2 : Module.End ℤᵐᵒᵖ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) * φ := by
  intro φ ψ h
  have h0 : (2 : Module.End ℤᵐᵒᵖ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) * (φ - ψ) = 0 := by
    rw [mul_sub, sub_eq_zero]; exact h
  apply sub_eq_zero.mp
  ext x
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  let y : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) := QuotientAddGroup.mk (q / 2)
  have hy2 : (2 : ℤ) • y = QuotientAddGroup.mk q := by
    change QuotientAddGroup.mk ((2 : ℤ) • (q / 2)) = QuotientAddGroup.mk q
    rw [zsmul_eq_mul, Int.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
  have hEval := LinearMap.congr_fun h0 y
  change (2 : ℤ) • (φ - ψ) y = 0 at hEval
  rw [← op_int_smul_ratModInt 2, ← (φ - ψ).map_smul, op_int_smul_ratModInt 2, hy2] at hEval
  exact hEval

private theorem exists_two_mul_eq_one_maximalRightQuotient_end_ratModInt :
    ∃ u : Ring.MaximalRightQuotient (Module.End ℤᵐᵒᵖ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))),
      (2 : Ring.MaximalRightQuotient
        (Module.End ℤᵐᵒᵖ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))) * u = 1 := by
  let S := Module.End ℤᵐᵒᵖ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))
  let Q := Ring.MaximalRightQuotient S
  let j := Ring.toMaximalRightQuotient S
  let I : Submodule Sᵐᵒᵖ S := Submodule.span Sᵐᵒᵖ {(2 : S)}
  have h2_comm : ∀ a : S, a * (2 : S) = (2 : S) * a := fun a ↦ LinearMap.ext fun x ↦ by
    change a ((2 : ℕ) • x) = (2 : ℕ) • a x; rw [map_nsmul]
  have hI_mem : ∀ s : S, s * (2 : S) ∈ I := fun s ↦ by
    have hsmul : MulOpposite.op s • (2 : S) = (2 : S) * s := rfl
    rw [h2_comm s, ← hsmul]
    exact I.smul_mem (MulOpposite.op s) (Submodule.mem_span_singleton_self (2 : S))
  have hI_relQ : I.IsRelDense Q := by
    rw [Submodule.isRelDense_iff]
    intro p y hy
    obtain ⟨r, ⟨s, hs⟩, hyr⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp
      (Module.isEssential_range_rationalHullEmbed Sᵐᵒᵖ S) y hy
    refine ⟨MulOpposite.op (2 : S) * r, ?_, fun h0 ↦ hyr ?_⟩
    · rw [mul_smul]
      exact hI_mem (r • p)
    · have h2s : (2 : S) * s = 0 := Module.rationalHullEmbed_injective Sᵐᵒᵖ S <| by
        rw [mul_smul] at h0
        have hs' : MulOpposite.op (2 : S) • Module.rationalHullEmbed Sᵐᵒᵖ S s = 0 := by
          rw [hs]; exact h0
        rw [← map_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, h2_comm s] at hs'
        rw [map_zero]
        exact hs'
      have hs0 : s = 0 := two_mul_end_ratModInt_injective (by simpa using h2s)
      rw [← hs, hs0, map_zero]
  have h2_reg_right : ∀ s₁ s₂ : S, s₁ * (2 : S) = s₂ * (2 : S) → s₁ = s₂ := fun s₁ s₂ h ↦
    two_mul_end_ratModInt_injective <| by dsimp only; rw [← h2_comm s₁, ← h2_comm s₂]; exact h
  have hhalf : ∀ x : I, ∃ s : S, s * (2 : S) = x.1 := fun x ↦ by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.2
    refine ⟨r.unop, ?_⟩
    change (2 : S) * r.unop = x.1 at hr
    rw [h2_comm]; exact hr
  let α : I →ₗ[Sᵐᵒᵖ] Q :=
    { toFun := fun x ↦ j (hhalf x).choose
      map_add' := fun x y ↦ by
        have hsx := (hhalf x).choose_spec
        have hsy := (hhalf y).choose_spec
        have hsxy := (hhalf (x + y)).choose_spec
        have heq : (hhalf (x + y)).choose = (hhalf x).choose + (hhalf y).choose :=
          h2_reg_right _ _ (by rw [hsxy, add_mul, hsx, hsy]; rfl)
        rw [heq, map_add]
      map_smul' := fun r x ↦ by
        obtain ⟨t, rfl⟩ := MulOpposite.op_surjective r
        have hsx := (hhalf x).choose_spec
        have hsrx := (hhalf (MulOpposite.op t • x)).choose_spec
        have heq : (hhalf (MulOpposite.op t • x)).choose = (hhalf x).choose * t :=
          h2_reg_right _ _ <| by
            rw [hsrx, mul_assoc, h2_comm t, ← mul_assoc, hsx]; rfl
        rw [RingHom.id_apply, heq, map_mul, Ring.mul_toMaximalRightQuotient] }
  let β : S →ₗ[Sᵐᵒᵖ] Q := hI_relQ.extensionOfIsRationallyComplete α
  refine ⟨β 1, ?_⟩
  have h2_eq : (2 : Q) = j (2 : S) := by
    change ((2 : ℕ) : Q) = j ((2 : ℕ) : S)
    rw [map_natCast]
  have h2Q_comm : (2 : Q) * β 1 = β 1 * (2 : Q) := by
    simpa using (Nat.cast_commute (2 : ℕ) (β 1)).eq
  rw [h2Q_comm, h2_eq, Ring.mul_toMaximalRightQuotient, ← β.map_smul]
  have h12 : MulOpposite.op (2 : S) • (1 : S) = (⟨(2 : S), by simpa using hI_mem 1⟩ : I).1 := by
    change (1 : S) * (2 : S) = (2 : S); rw [one_mul]
  rw [h12, hI_relQ.extensionOfIsRationallyComplete_apply_coe]
  have hα2 : α ⟨(2 : S), by simpa using hI_mem 1⟩ = j 1 := by
    have hs2 := (hhalf ⟨(2 : S), by simpa using hI_mem 1⟩).choose_spec
    have heq : (hhalf ⟨(2 : S), by simpa using hI_mem 1⟩).choose = 1 :=
      h2_reg_right _ _ (hs2.trans (one_mul (2 : S)).symm)
    change j (hhalf ⟨(2 : S), by simpa using hI_mem 1⟩).choose = j 1
    rw [heq]
  rw [hα2, map_one]

/-- **Corollary 4.10 disproof (step 3)**: $Q(\mathrm{End}_{\mathbb{Z}}(\mathbb{Q}/\mathbb{Z}))$
is not ring-isomorphic to $\mathrm{End}_{\mathbb{Z}}(\widetilde{E}(\mathbb{Q}/\mathbb{Z}))$. -/
theorem isEmpty_maximalRightQuotientEnd_ringEquiv_endRationalHull_ratModInt :
    IsEmpty
      (Ring.MaximalRightQuotient (Module.End ℤᵐᵒᵖ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) ≃+*
        Module.End ℤᵐᵒᵖ (Module.RationalHull ℤᵐᵒᵖ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_two_mul_eq_one_maximalRightQuotient_end_ratModInt
  have heu : (2 : Module.End ℤᵐᵒᵖ (Module.RationalHull ℤᵐᵒᵖ
      (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))) * e u = 1 := by
    have hmap := congrArg e hu
    rw [map_mul, map_one] at hmap
    have he2 : e 2 = 2 := by
      change e ((2 : ℕ) : _) = ((2 : ℕ) : _)
      rw [map_natCast]
    rwa [he2] at hmap
  let M := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)
  let x₀ : M := QuotientAddGroup.mk (1 / 2 : ℚ)
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
    rcases h0 with ⟨n, hn⟩
    rw [zsmul_eq_mul, mul_one] at hn
    have h12 : (1 : ℚ) = (2 * n : ℤ) := by push_cast; linarith
    have h12' : (1 : ℤ) = 2 * n := Int.cast_injective h12
    omega
  have hx₀_2 : (2 : ℤ) • x₀ = 0 := by
    change QuotientAddGroup.mk ((2 : ℤ) • (1 / 2 : ℚ)) = 0
    rw [zsmul_eq_mul, Int.cast_ofNat, mul_one_div_cancel two_ne_zero, QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.mem_zmultiples (1 : ℚ)
  let j := Module.rationalHullEmbed ℤᵐᵒᵖ M
  have hjx₀ : j x₀ ≠ 0 := fun h0 ↦
    hx₀_ne (Module.rationalHullEmbed_injective ℤᵐᵒᵖ M (h0.trans (map_zero j).symm))
  have heval := LinearMap.congr_fun heu (j x₀)
  have h2e : ((2 : Module.End ℤᵐᵒᵖ (Module.RationalHull ℤᵐᵒᵖ M)) * e u) (j x₀) =
      (2 : ℤ) • e u (j x₀) := by
    change (2 : ℕ) • e u (j x₀) = (2 : ℤ) • e u (j x₀)
    rw [two_smul, two_zsmul]
  rw [h2e] at heval
  rw [← map_zsmul (e u) (2 : ℤ), ← map_zsmul j (2 : ℤ), hx₀_2, map_zero, map_zero] at heval
  exact hjx₀ heval.symm

/-- **Corollary 4.10 disproof (step 4)**: $\mathrm{End}_{\mathbb{Z}}(\mathbb{Q}/\mathbb{Z})$ is
not right self-injective even though $\mathbb{Q}/\mathbb{Z}$ is injective
(hence quasi-injective). -/
theorem not_isRightSelfInjective_end_ratModInt :
    ¬ Ring.IsRightSelfInjective (Module.End ℤᵐᵒᵖ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) := by
  intro hself
  let S := Module.End ℤᵐᵒᵖ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))
  have _ : Module.Injective Sᵐᵒᵖ S := hself.moduleInjective_op_self
  have hrc : Module.IsRationallyComplete Sᵐᵒᵖ S := inferInstance
  have hbij : Function.Bijective (Ring.toMaximalRightQuotient S) :=
    Module.isRationallyComplete_iff_bijective_rationalHullEmbed.mp hrc
  let e1 : Ring.MaximalRightQuotient S ≃+* S :=
    (RingEquiv.ofBijective (Ring.toMaximalRightQuotient S) hbij).symm
  have _ : Module.IsQuasiInjective ℤᵐᵒᵖ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :=
    isQuasiInjective_ratModInt_intOp
  let e2 : S ≃+* Module.End ℤᵐᵒᵖ
      (Module.RationalHull ℤᵐᵒᵖ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) :=
    Module.endRingEquivRationalHullOfIsQuasiInjective ℤᵐᵒᵖ _
  exact isEmpty_maximalRightQuotientEnd_ringEquiv_endRationalHull_ratModInt.false (e1.trans e2)

/-- **Corollary 4.10 disproof (universal negation)**: the literal statement of Corollary 4.10
(`main.tex:673–678`) fails in general without an additional polyform hypothesis, witnessed by
$R = \mathbb{Z}$ and $M = \mathbb{Q}/\mathbb{Z}$. -/
theorem not_forall_isQuasiInjective_maximalRightQuotientEnd_ringEquiv :
    ¬ ∀ (R M : Type) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
      [Module.IsQuasiInjective Rᵐᵒᵖ M],
      Nonempty (Ring.MaximalRightQuotient (Module.End Rᵐᵒᵖ M) ≃+*
        Module.End Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ M)) := by
  intro h
  have _ : Module.IsQuasiInjective ℤᵐᵒᵖ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :=
    isQuasiInjective_ratModInt_intOp
  obtain ⟨e⟩ := h ℤ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))
  exact isEmpty_maximalRightQuotientEnd_ringEquiv_endRationalHull_ratModInt.false e

/-- **Non-vacuity witness for Corollary 4.10**: the standing hypotheses of Corollary 4.10
(unital ring $R$, unital right $R$-module $M$, and quasi-injectivity of $M$) are jointly
satisfied by a nontrivial, non-subsingleton module ($R = \mathbb{Z}$,
$M = \mathbb{Q}/\mathbb{Z}$). -/
theorem nonvacuity_quasiInjectiveModule :
    ∃ (R M : Type) (_ : Ring R) (_ : AddCommGroup M) (_ : Module Rᵐᵒᵖ M),
      Module.IsQuasiInjective Rᵐᵒᵖ M ∧ Nontrivial M := by
  have hne : (QuotientAddGroup.mk (1 / 2 : ℚ) :
      ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ≠ 0 := by
    intro h0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
    rcases h0 with ⟨n, hn⟩
    rw [zsmul_eq_mul, mul_one] at hn
    have h12 : (1 : ℚ) = (2 * n : ℤ) := by push_cast; linarith
    have h12' : (1 : ℤ) = 2 * n := Int.cast_injective h12
    omega
  exact ⟨ℤ, ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ), inferInstance, inferInstance, inferInstance,
    isQuasiInjective_ratModInt_intOp, ⟨⟨_, _, hne⟩⟩⟩

/-- **Corollary 4.10 (sharp repair)**: if $M$ is a polyform quasi-injective right $R$-module, then
$Q(\mathrm{End}_R(M)) \simeq \mathrm{End}_R(\widetilde{E}(M))$. -/
noncomputable def maximalRightQuotientEndRingEquivEndRationalHull
    (R : Type u) (M : Type u) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    [Module.IsPolyform Rᵐᵒᵖ M] [Module.IsQuasiInjective Rᵐᵒᵖ M] :
    Ring.MaximalRightQuotient (Module.End Rᵐᵒᵖ M) ≃+*
      Module.End Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ M) := by
  let S := Module.End Rᵐᵒᵖ M
  have _ : Module.Injective Sᵐᵒᵖ S :=
    @Module.injective_op_end_of_isPolyform_of_isQuasiInjective Rᵐᵒᵖ M _ _ _ _ _
  have hrc : Module.IsRationallyComplete Sᵐᵒᵖ S := inferInstance
  have hbij : Function.Bijective (Ring.toMaximalRightQuotient S) :=
    Module.isRationallyComplete_iff_bijective_rationalHullEmbed.mp hrc
  let e1 : Ring.MaximalRightQuotient S ≃+* S :=
    (RingEquiv.ofBijective (Ring.toMaximalRightQuotient S) hbij).symm
  let e2 : S ≃+* Module.End Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ M) :=
    @Module.endRingEquivRationalHullOfIsQuasiInjective Rᵐᵒᵖ M _ _ _ _
  exact e1.trans e2

end PolyformAndCorollary4_10

/-! ### 7. Example 4.11, Corollary 4.12, and Corollary 4.13 -/

section Example4_11AndCorollaries

/-- The bottom-right minimal right ideal $M = \left(\begin{smallmatrix} 0 & 0 \\ 0 & F
\end{smallmatrix}\right)$ of $R = \left(\begin{smallmatrix} F & F \\ 0 & F
\end{smallmatrix}\right)$. -/
@[expose] def upperTriangularBottomRightIdeal (F : Type u) [Field F] :
    Submodule (upperTriangularTwoSubring F)ᵐᵒᵖ (upperTriangularTwoSubring F) where
  carrier := {A : upperTriangularTwoSubring F | A.1 0 0 = 0 ∧ A.1 0 1 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {A B} hA hB := ⟨by change A.1 0 0 + B.1 0 0 = 0; rw [hA.1, hB.1, add_zero],
    by change A.1 0 1 + B.1 0 1 = 0; rw [hA.2, hB.2, add_zero]⟩
  smul_mem' r {A} hA := by
    obtain ⟨x, rfl⟩ := MulOpposite.op_surjective r
    refine ⟨?_, ?_⟩
    · change (A.1 * x.1) 0 0 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, zero_mul, zero_mul, add_zero]
    · change (A.1 * x.1) 0 1 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, zero_mul, zero_mul, add_zero]

private def bottomRightElem {F : Type u} [Field F] (c : F) : upperTriangularBottomRightIdeal F :=
  ⟨⟨Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then c else 0, by simp⟩,
    ⟨by simp, by simp⟩⟩

private lemma bottomRightElem_eq {F : Type u} [Field F] (m : upperTriangularBottomRightIdeal F) :
    m = bottomRightElem (m.1.1 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bottomRightElem, m.2.1, m.2.2, mem_upperTriangularTwoSubring_iff.mp m.1.2]

private lemma bottomRightElem_mul_upperTri {F : Type u} [Field F]
    (c : F) (x : upperTriangularTwoSubring F) :
    (bottomRightElem c).1.1 * x.1 = (bottomRightElem (c * x.1 1 1)).1.1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [bottomRightElem, mem_upperTriangularTwoSubring_iff.mp x.2]

private lemma upperTri_mul_bottomRightElem {F : Type u} [Field F]
    (m : upperTriangularBottomRightIdeal F) (x : upperTriangularTwoSubring F) :
    m.1.1 * x.1 = (bottomRightElem (m.1.1 1 1 * x.1 1 1)).1.1 := by
  conv_lhs => rw [bottomRightElem_eq m]
  exact bottomRightElem_mul_upperTri (m.1.1 1 1) x

/-- **Example 4.11 (quasi-injectivity)**: $M = \left(\begin{smallmatrix} 0 & 0 \\ 0 & F
\end{smallmatrix}\right)$ is a quasi-injective right $R$-module. -/
theorem isQuasiInjective_upperTriangularBottomRightIdeal (F : Type u) [Field F] :
    Module.IsQuasiInjective (upperTriangularTwoSubring F)ᵐᵒᵖ
      (upperTriangularBottomRightIdeal F) := by
  rw [Module.isQuasiInjective_iff]
  intro N
  rw [LinearMap.isRelInjective_iff]
  intro g
  by_cases hN : N = ⊥
  · refine ⟨0, LinearMap.ext fun x ↦ ?_⟩
    have hx0 : x = 0 := by rcases x with ⟨xv, hx⟩; rw [hN] at hx; exact Subtype.ext hx
    subst hx0; simp
  · obtain ⟨m₀, hm₀N, hm₀0⟩ := (Submodule.ne_bot_iff N).mp hN
    have hm₀11 : m₀.1.1 1 1 ≠ 0 := fun h0 ↦ hm₀0 <| by
      rw [bottomRightElem_eq m₀, h0]
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    let c₀ : F := (m₀.1.1 1 1)⁻¹ * (g ⟨m₀, hm₀N⟩).1.1 1 1
    let φ : Module.End (upperTriangularTwoSubring F)ᵐᵒᵖ (upperTriangularBottomRightIdeal F) :=
      { toFun := fun m ↦ bottomRightElem (c₀ * m.1.1 1 1)
        map_add' := fun a b ↦ by
          ext i j; fin_cases i <;> fin_cases j <;> simp [bottomRightElem, mul_add]
        map_smul' := fun r m ↦ by
          obtain ⟨x, rfl⟩ := MulOpposite.op_surjective r
          apply Subtype.ext; apply Subtype.ext
          change (bottomRightElem (c₀ * (m.1.1 * x.1) 1 1)).1.1 =
            (bottomRightElem (c₀ * m.1.1 1 1)).1.1 * x.1
          rw [upperTri_mul_bottomRightElem m x, bottomRightElem_mul_upperTri (c₀ * m.1.1 1 1) x]
          simp [bottomRightElem, mul_assoc] }
    refine ⟨φ, LinearMap.ext fun x ↦ ?_⟩
    rw [bottomRightElem_eq (g x)]
    change bottomRightElem (c₀ * x.1.1.1 1 1) = bottomRightElem ((g x).1.1 1 1)
    congr 1
    let rx : upperTriangularTwoSubring F :=
      ⟨Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (m₀.1.1 1 1)⁻¹ * x.1.1.1 1 1 else 0, by simp⟩
    have hmul : MulOpposite.op rx • m₀ = x.1 := by
      rw [bottomRightElem_eq x.1]
      apply Subtype.ext; apply Subtype.ext
      change m₀.1.1 * rx.1 = (bottomRightElem (x.1.1.1 1 1)).1.1
      rw [upperTri_mul_bottomRightElem m₀ rx]
      simp [bottomRightElem, rx, mul_inv_cancel_left₀ hm₀11]
    have hx_eq : x = MulOpposite.op rx • ⟨m₀, hm₀N⟩ := Subtype.ext hmul.symm
    have hg_eq : (g x).1.1 1 1 = ((g ⟨m₀, hm₀N⟩).1.1 * rx.1) 1 1 := by
      have h1 : g x = MulOpposite.op rx • g ⟨m₀, hm₀N⟩ := by rw [hx_eq, g.map_smul]
      exact congrArg (fun z : upperTriangularBottomRightIdeal F ↦ z.1.1 1 1) h1
    rw [upperTri_mul_bottomRightElem (g ⟨m₀, hm₀N⟩) rx] at hg_eq
    simp only [bottomRightElem, Matrix.of_apply, and_self, ↓reduceIte, rx] at hg_eq
    rw [hg_eq]
    dsimp only [c₀]
    ring

/-- **Example 4.11 (nonsingularity)**: $M = \left(\begin{smallmatrix} 0 & 0 \\ 0 & F
\end{smallmatrix}\right)$ is a nonsingular right $R$-module. -/
theorem isNonsingular_upperTriangularBottomRightIdeal (F : Type u) [Field F] :
    Module.IsNonsingular (upperTriangularTwoSubring F)ᵐᵒᵖ
      (upperTriangularBottomRightIdeal F) := by
  rw [Module.isNonsingular_iff_forall_ne_zero]
  intro m hess
  by_contra hm0
  have hm11 : m.1.1 1 1 ≠ 0 := fun h0 ↦ hm0 <| by
    rw [bottomRightElem_eq m, h0]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  let e₂₂ : upperTriangularTwoSubring F :=
    ⟨Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0, by simp⟩
  obtain ⟨r, hrI, hr0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hess
    (MulOpposite.op e₂₂) (fun h0 ↦ by
      have h1 := congrArg (fun z : (upperTriangularTwoSubring F)ᵐᵒᵖ ↦ z.unop.1 1 1) h0
      simp [e₂₂] at h1)
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective r
  rw [Ideal.mem_torsionOf_iff] at hrI
  have hm_mul : m.1.1 1 1 * x.1 1 1 = 0 := by
    have h1 : (m.1.1 * (e₂₂.1 * x.1)) 1 1 = 0 :=
      congrArg (fun z : upperTriangularBottomRightIdeal F ↦ z.1.1 1 1) hrI
    rw [Matrix.mul_apply, Fin.sum_univ_two, mem_upperTriangularTwoSubring_iff.mp m.1.2,
      zero_mul, zero_add, Matrix.mul_apply, Fin.sum_univ_two] at h1
    simpa [e₂₂] using h1
  have hx11 : x.1 1 1 = 0 := (mul_eq_zero.mp hm_mul).resolve_left hm11
  apply hr0
  apply MulOpposite.unop_injective
  ext i j
  change (e₂₂.1 * x.1) i j = 0
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [e₂₂, hx11, mem_upperTriangularTwoSubring_iff.mp x.2]

/-- Scoped right `upperTriangularTwoSubring F`-module action on `Fin 2 → F` by row-vector
multiplication. -/
scoped instance instModuleUpperTriangularTwoOpFinTwo {F : Type u} [Field F] :
    Module (upperTriangularTwoSubring F)ᵐᵒᵖ (Fin 2 → F) where
  smul r u := Matrix.vecMul u r.unop.1
  one_smul u := Matrix.vecMul_one u
  mul_smul r s u := (Matrix.vecMul_vecMul u s.unop.1 r.unop.1).symm
  smul_zero _ := Matrix.zero_vecMul _
  smul_add r u v := Matrix.add_vecMul r.unop.1 u v
  add_smul r s u := Matrix.vecMul_add r.unop.1 s.unop.1 u
  zero_smul u := Matrix.vecMul_zero u

private def bottomRightToFinTwo (F : Type u) [Field F] :
    upperTriangularBottomRightIdeal F →ₗ[(upperTriangularTwoSubring F)ᵐᵒᵖ] (Fin 2 → F) where
  toFun m := ![0, m.1.1 1 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' r m := by
    obtain ⟨x, rfl⟩ := MulOpposite.op_surjective r
    ext i
    change ![0, (m.1.1 * x.1) 1 1] i = Matrix.vecMul ![0, m.1.1 1 1] x.1 i
    fin_cases i
    · simp [Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two,
        mem_upperTriangularTwoSubring_iff.mp x.2]
    · simp [Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
        mem_upperTriangularTwoSubring_iff.mp m.1.2]

private theorem isDenseSubmodule_range_bottomRightToFinTwo (F : Type u) [Field F] :
    (LinearMap.range (bottomRightToFinTwo F)).IsDenseSubmodule := by
  have hns : Module.IsNonsingular (upperTriangularTwoSubring F)ᵐᵒᵖ (Fin 2 → F) := by
    rw [Module.isNonsingular_iff_forall_ne_zero]
    intro u hess
    by_contra hu0
    let e₂₂ : upperTriangularTwoSubring F :=
      ⟨Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0, by simp⟩
    obtain ⟨r, hrI, hr0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hess
      (MulOpposite.op e₂₂) (fun h0 ↦ by
        have h1 := congrArg (fun z : (upperTriangularTwoSubring F)ᵐᵒᵖ ↦ z.unop.1 1 1) h0
        simp [e₂₂] at h1)
    obtain ⟨x, rfl⟩ := MulOpposite.op_surjective r
    rw [Ideal.mem_torsionOf_iff] at hrI
    have hx11 : x.1 1 1 = 0 := by
      by_cases hu1 : u 1 = 0
      · exfalso
        have hu0' : u 0 ≠ 0 := fun h0 ↦ hu0 (funext fun i ↦ by fin_cases i <;> assumption)
        let e₁₂ : upperTriangularTwoSubring F :=
          ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0, by simp⟩
        obtain ⟨r', hrI', hr0'⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hess
          (MulOpposite.op e₁₂) (fun h0 ↦ by
            have h1 := congrArg (fun z : (upperTriangularTwoSubring F)ᵐᵒᵖ ↦ z.unop.1 0 1) h0
            simp [e₁₂] at h1)
        obtain ⟨y, rfl⟩ := MulOpposite.op_surjective r'
        rw [Ideal.mem_torsionOf_iff] at hrI'
        have hy11 : y.1 1 1 = 0 := by
          have h1 : Matrix.vecMul u (e₁₂.1 * y.1) 1 = 0 := congrFun hrI' 1
          simp [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Fin.sum_univ_two,
            Matrix.mul_apply, e₁₂] at h1
          exact h1.resolve_left hu0'
        apply hr0'
        apply MulOpposite.unop_injective
        ext i j
        change (e₁₂.1 * y.1) i j = 0
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;>
          simp [e₁₂, hy11, mem_upperTriangularTwoSubring_iff.mp y.2]
      · have h1 : Matrix.vecMul u (e₂₂.1 * x.1) 1 = 0 := congrFun hrI 1
        simp [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Fin.sum_univ_two,
          Matrix.mul_apply, e₂₂] at h1
        exact h1.resolve_left hu1
    apply hr0
    apply MulOpposite.unop_injective
    ext i j
    change (e₂₂.1 * x.1) i j = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [e₂₂, hx11, mem_upperTriangularTwoSubring_iff.mp x.2]
  have _ : Module.IsPolyform (upperTriangularTwoSubring F)ᵐᵒᵖ (Fin 2 → F) := hns.isPolyform
  refine Module.IsPolyform.isDenseSubmodule_of_isEssential _ ?_
  rw [TauCeti.isEssential_iff_forall_exists_smul]
  intro u hu0
  by_cases hu1 : u 1 = 0
  · have hu0' : u 0 ≠ 0 := fun h0 ↦ hu0 (funext fun i ↦ by fin_cases i <;> assumption)
    let e₁₂ : upperTriangularTwoSubring F :=
      ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0, by simp⟩
    refine ⟨MulOpposite.op e₁₂, ⟨bottomRightElem (u 0), ?_⟩, ?_⟩
    · ext i
      change ![0, u 0] i = Matrix.vecMul u e₁₂.1 i
      fin_cases i <;> simp [e₁₂, Matrix.vecMul_apply, dotProduct]
    · intro h0
      have h1 : Matrix.vecMul u e₁₂.1 1 = 0 := congrFun h0 1
      exact hu0' (by simpa [e₁₂, Matrix.vecMul_apply, dotProduct] using h1)
  · let e₂₂ : upperTriangularTwoSubring F :=
      ⟨Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0, by simp⟩
    refine ⟨MulOpposite.op e₂₂, ⟨bottomRightElem (u 1), ?_⟩, ?_⟩
    · ext i
      change ![0, u 1] i = Matrix.vecMul u e₂₂.1 i
      fin_cases i <;> simp [e₂₂, Matrix.vecMul_apply, dotProduct]
    · intro h0
      have h1 : Matrix.vecMul u e₂₂.1 1 = 0 := congrFun h0 1
      exact hu1 (by simpa [e₂₂, Matrix.vecMul_apply, dotProduct] using h1)

private theorem isRationallyComplete_finTwo_upperTri (F : Type u) [Field F] :
    Module.IsRationallyComplete (upperTriangularTwoSubring F)ᵐᵒᵖ (Fin 2 → F) := by
  let row0 : Matrix (Fin 2) (Fin 2) F →ₗ[(upperTriangularTwoSubring F)ᵐᵒᵖ] (Fin 2 → F) :=
    { toFun := fun M ↦ M.row 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r M ↦ by
        obtain ⟨x, rfl⟩ := MulOpposite.op_surjective r
        exact Matrix.row_mul_eq_vecMul_row (i := 0) }
  let embed0 : (Fin 2 → F) →ₗ[(upperTriangularTwoSubring F)ᵐᵒᵖ] Matrix (Fin 2) (Fin 2) F :=
    { toFun := fun u ↦ Matrix.of fun i j ↦ if i = 0 then u j else 0
      map_add' := fun u v ↦ Matrix.ext fun i j ↦ by fin_cases i <;> simp
      map_smul' := fun r u ↦ by
        obtain ⟨x, rfl⟩ := MulOpposite.op_surjective r
        refine Matrix.ext fun i j ↦ ?_
        change (if i = 0 then Matrix.vecMul u x.1 j else 0) =
          ((Matrix.of fun i j ↦ if i = 0 then u j else 0) * x.1) i j
        fin_cases i
        · simp [Matrix.vecMul_apply, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
        · simp [Matrix.mul_apply] }
  have hinj : Module.Injective (upperTriangularTwoSubring F)ᵐᵒᵖ (Fin 2 → F) :=
    Module.Injective.of_leftInverse (injective_matrix_upperTriangularTwo F)
      embed0 row0 fun u ↦ by ext j; rfl
  exact @Module.Injective.instIsRationallyComplete _ _ _ _ _ hinj

/-- **Example 4.11 (rational hull)**: $\widetilde{E}(M) \simeq \left(\begin{smallmatrix} 0 & 0 \\
F & F \end{smallmatrix}\right)$ (realized as row vectors `Fin 2 → F`), so
$M \lneq \widetilde{E}(M)$. -/
noncomputable def rationalHullUpperTriangularBottomRightEquiv (F : Type u) [Field F] :
    Module.RationalHull (upperTriangularTwoSubring F)ᵐᵒᵖ
      (upperTriangularBottomRightIdeal F) ≃ₗ[(upperTriangularTwoSubring F)ᵐᵒᵖ] (Fin 2 → F) :=
  let _ : Module.IsRationallyComplete (upperTriangularTwoSubring F)ᵐᵒᵖ (Fin 2 → F) :=
    isRationallyComplete_finTwo_upperTri F
  rationalHullEquivOfDense
    (fun a b h ↦ by
      rw [bottomRightElem_eq a, bottomRightElem_eq b]
      have h1 : a.1.1 1 1 = b.1.1 1 1 := congrFun h 1
      rw [h1])
    (isDenseSubmodule_range_bottomRightToFinTwo F)

/-- **Example 4.11 (strict containment $M \lneq \widetilde{E}(M)$)**:
`Module.rationalHullEmbed` is not surjective for $M = \left(\begin{smallmatrix} 0 & 0 \\ 0 & F
\end{smallmatrix}\right)$. -/
theorem not_surjective_rationalHullEmbed_upperTriangularBottomRight (F : Type u) [Field F] :
    ¬ Function.Surjective (Module.rationalHullEmbed (upperTriangularTwoSubring F)ᵐᵒᵖ
      (upperTriangularBottomRightIdeal F)) := by
  intro hsurj
  have hrc : Module.IsRationallyComplete (upperTriangularTwoSubring F)ᵐᵒᵖ
      (upperTriangularBottomRightIdeal F) :=
    Module.isRationallyComplete_iff_bijective_rationalHullEmbed.mpr
      ⟨Module.rationalHullEmbed_injective _ _, hsurj⟩
  obtain ⟨m, hm⟩ := hrc.surjective_of_isDenseSubmodule_range (bottomRightToFinTwo F)
    (fun a b h ↦ by
      rw [bottomRightElem_eq a, bottomRightElem_eq b]
      rw [show a.1.1 1 1 = b.1.1 1 1 from congrFun h 1])
    (isDenseSubmodule_range_bottomRightToFinTwo F) ![1, 0]
  have h01 : (0 : F) = 1 := congrFun hm 0
  exact zero_ne_one h01

/-- **Example 4.11 (endomorphism ring of $M$)**:
$\mathrm{End}_R(M) \simeq \left(\begin{smallmatrix} 0 & 0 \\ 0 & F \end{smallmatrix}\right)
\simeq F$. -/
def endUpperTriangularBottomRightRingEquiv (F : Type u) [Field F] :
    Module.End (upperTriangularTwoSubring F)ᵐᵒᵖ (upperTriangularBottomRightIdeal F) ≃+* F where
  toFun φ := (φ (bottomRightElem 1)).1.1 1 1
  invFun c :=
    { toFun := fun m ↦ bottomRightElem (c * m.1.1 1 1)
      map_add' := fun a b ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [bottomRightElem, mul_add]
      map_smul' := fun r m ↦ by
        obtain ⟨x, rfl⟩ := MulOpposite.op_surjective r
        apply Subtype.ext; apply Subtype.ext
        change (bottomRightElem (c * (m.1.1 * x.1) 1 1)).1.1 =
          (bottomRightElem (c * m.1.1 1 1)).1.1 * x.1
        rw [upperTri_mul_bottomRightElem m x, bottomRightElem_mul_upperTri (c * m.1.1 1 1) x]
        simp [bottomRightElem, mul_assoc] }
  left_inv φ := LinearMap.ext fun m ↦ by
    let rm : upperTriangularTwoSubring F :=
      ⟨Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then m.1.1 1 1 else 0, by simp⟩
    have hm_eq : m = MulOpposite.op rm • bottomRightElem 1 := by
      rw [bottomRightElem_eq m]
      apply Subtype.ext; apply Subtype.ext
      change (bottomRightElem (m.1.1 1 1)).1.1 = (bottomRightElem (1 : F)).1.1 * rm.1
      rw [bottomRightElem_mul_upperTri (1 : F) rm]
      simp [rm]
    conv_rhs => rw [hm_eq, φ.map_smul]
    rw [bottomRightElem_eq (φ (bottomRightElem 1))]
    apply Subtype.ext; apply Subtype.ext
    change (bottomRightElem ((φ (bottomRightElem 1)).1.1 1 1 * m.1.1 1 1)).1.1 =
      (bottomRightElem ((φ (bottomRightElem 1)).1.1 1 1)).1.1 * rm.1
    rw [bottomRightElem_mul_upperTri ((φ (bottomRightElem 1)).1.1 1 1) rm]
    simp [rm]
  right_inv c := by simp [bottomRightElem]
  map_mul' φ ψ := by
    let rψ : upperTriangularTwoSubring F :=
      ⟨Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (ψ (bottomRightElem 1)).1.1 1 1 else 0, by simp⟩
    have hψ_eq : ψ (bottomRightElem 1) = MulOpposite.op rψ • bottomRightElem 1 := by
      rw [bottomRightElem_eq (ψ (bottomRightElem 1))]
      apply Subtype.ext; apply Subtype.ext
      change (bottomRightElem ((ψ (bottomRightElem 1)).1.1 1 1)).1.1 =
        (bottomRightElem (1 : F)).1.1 * rψ.1
      rw [bottomRightElem_mul_upperTri (1 : F) rψ]
      simp [rψ]
    change (φ (ψ (bottomRightElem 1))).1.1 1 1 = _
    conv_lhs => rw [hψ_eq, φ.map_smul]
    change ((φ (bottomRightElem 1)).1.1 * rψ.1) 1 1 = _
    rw [upperTri_mul_bottomRightElem (φ (bottomRightElem 1)) rψ]
    rfl
  map_add' _ _ := rfl

/-- **Example 4.11 (endomorphism ring of $\widetilde{E}(M)$)**:
$F \simeq \mathrm{End}_R(\widetilde{E}(M))$. -/
noncomputable def fieldRingEquivEndRationalHullUpperTriangularBottomRight (F : Type u) [Field F] :
    F ≃+* Module.End (upperTriangularTwoSubring F)ᵐᵒᵖ
      (Module.RationalHull (upperTriangularTwoSubring F)ᵐᵒᵖ
        (upperTriangularBottomRightIdeal F)) :=
  have _ : Module.IsQuasiInjective (upperTriangularTwoSubring F)ᵐᵒᵖ
      (upperTriangularBottomRightIdeal F) :=
    isQuasiInjective_upperTriangularBottomRightIdeal F
  (endUpperTriangularBottomRightRingEquiv F).symm.trans
    (Module.endRingEquivRationalHullOfIsQuasiInjective _ _)

/-- **Corollary 4.12 (`\cite[Exercises 7.32]{l}`, canonical embedding)**: for any nonsingular
right $R$-module $M$, there is a canonical ring homomorphism
$\Omega : \mathrm{End}_R(M) \to+* \mathrm{End}_R(E(M))$. -/
noncomputable def endToInjectiveHullOfIsNonsingular {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ]
    (hns : Module.IsNonsingular Rᵐᵒᵖ M) :
    Module.End Rᵐᵒᵖ M →+* Module.End Rᵐᵒᵖ (Module.InjectiveHull Rᵐᵒᵖ M) :=
  (Module.rationalHullEquivInjectiveHullOfIsNonsingular hns).conjRingEquiv.toRingHom.comp
    (Module.endToRationalHull Rᵐᵒᵖ M)

/-- **Corollary 4.12(i)**: for any nonsingular right $R$-module $M$, the canonical ring
homomorphism $\Omega : \mathrm{End}_R(M) \to+* \mathrm{End}_R(E(M))$ is injective. -/
theorem endToInjectiveHullOfIsNonsingular_injective {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ]
    (hns : Module.IsNonsingular Rᵐᵒᵖ M) :
    Function.Injective (endToInjectiveHullOfIsNonsingular hns) :=
  (Module.rationalHullEquivInjectiveHullOfIsNonsingular hns).conjRingEquiv.injective.comp
    (Module.endToRationalHull_injective Rᵐᵒᵖ M)

/-- **Corollary 4.12(ii)**: a nonsingular right $R$-module $M$ is quasi-injective if and only if
$\Omega : \mathrm{End}_R(M) \to+* \mathrm{End}_R(E(M))$ is bijective. -/
theorem isQuasiInjective_iff_bijective_endToInjectiveHull {R : Type u} {M : Type u}
    [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (hns : Module.IsNonsingular Rᵐᵒᵖ M) :
    Module.IsQuasiInjective Rᵐᵒᵖ M ↔
      Function.Bijective (endToInjectiveHullOfIsNonsingular.{u, u} hns) := by
  have _ : Module.IsPolyform Rᵐᵒᵖ M := hns.isPolyform
  rw [@Module.isQuasiInjective_iff_bijective_endToRationalHull_of_isPolyform Rᵐᵒᵖ M _ _ _ _]
  let eqv := Module.rationalHullEquivInjectiveHullOfIsNonsingular hns
  refine ⟨fun h ↦ eqv.conjRingEquiv.bijective.comp h,
    fun h ↦ ⟨Module.endToRationalHull_injective Rᵐᵒᵖ M, fun ψ ↦ ?_⟩⟩
  · obtain ⟨φ, hφ⟩ := h.2 (eqv.conjRingEquiv ψ)
    exact ⟨φ, eqv.conjRingEquiv.injective hφ⟩

private theorem isQuasiInjective_op_of_end_surjective {R H M : Type u}
    [Ring R] [Ring H] (ι : R →+* H) [AddCommGroup M] [Module Hᵐᵒᵖ M]
    (hsurj : ∀ (f : @Module.End Rᵐᵒᵖ M _ _ (Module.compHom M ι.op)) (h : Hᵐᵒᵖ) (m : M),
      f (h • m) = h • f m)
    (hQI : @Module.IsQuasiInjective Rᵐᵒᵖ M _ _ (Module.compHom M ι.op)) :
    Module.IsQuasiInjective Hᵐᵒᵖ M := by
  let _ : Module Rᵐᵒᵖ M := Module.compHom M ι.op
  let _ : Module.IsQuasiInjective Rᵐᵒᵖ M := hQI
  rw [Module.isQuasiInjective_iff]
  intro N
  rw [LinearMap.isRelInjective_iff]
  intro g
  let NR : Submodule Rᵐᵒᵖ M :=
    { carrier := N
      zero_mem' := N.zero_mem
      add_mem' := N.add_mem
      smul_mem' := fun r _ hx ↦ N.smul_mem (ι.op r) hx }
  let gR : NR →ₗ[Rᵐᵒᵖ] M :=
    { toFun := fun x ↦ g ⟨x.1, x.2⟩
      map_add' := fun _ _ ↦ g.map_add _ _
      map_smul' := fun r x ↦ g.map_smul (ι.op r) ⟨x.1, x.2⟩ }
  obtain ⟨f, hf⟩ := (LinearMap.isRelInjective_iff _ _).mp
    (Module.IsQuasiInjective.isRelInjective_subtype NR) gR
  let fH : Module.End Hᵐᵒᵖ M :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := hsurj f }
  refine ⟨fH, LinearMap.ext fun x ↦ ?_⟩
  exact LinearMap.congr_fun hf ⟨x.1, x.2⟩

private theorem isNonsingular_op_of_isRightQuotientRing {R : Type u} {H : Type v} {M : Type w}
    [Ring R] [Ring H] {ι : R →+* H} (hι : ι.IsRightQuotientRing)
    [AddCommGroup M] [Module Hᵐᵒᵖ M]
    (hns : @Module.IsNonsingular Rᵐᵒᵖ M _ _ (Module.compHom M ι.op)) :
    Module.IsNonsingular Hᵐᵒᵖ M := by
  let _ : Module Rᵐᵒᵖ M := Module.compHom M ι.op
  rw [Module.isNonsingular_iff_forall_ne_zero] at hns ⊢
  intro m hess
  apply hns m
  rw [TauCeti.isEssential_iff_forall_exists_smul]
  intro r hr0
  obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
  have hιa : MulOpposite.op (ι a) ≠ (0 : Hᵐᵒᵖ) := fun h0 ↦
    hr0 (congrArg MulOpposite.op (hι.1 ((MulOpposite.op_injective
      (h0.trans MulOpposite.op_zero.symm)).trans (map_zero ι).symm)))
  obtain ⟨h, hhI, hha0⟩ :=
    TauCeti.isEssential_iff_forall_exists_smul.mp hess (MulOpposite.op (ι a)) hιa
  obtain ⟨h₀, rfl⟩ := MulOpposite.op_surjective h
  have hmul0 : ι a * h₀ ≠ 0 := fun h0 ↦ hha0 <| by
    change MulOpposite.op (ι a * h₀) = 0; rw [h0, MulOpposite.op_zero]
  obtain ⟨s, ⟨b, hb⟩, hs0⟩ := hι.2 h₀ (ι a * h₀) hmul0
  refine ⟨MulOpposite.op b, ?_, ?_⟩
  · change MulOpposite.op (ι (a * b)) ∈ Ideal.torsionOf Hᵐᵒᵖ M m
    have hmul : ι (a * b) = (ι a * h₀) * ι s := by rw [map_mul, hb, mul_assoc]
    rw [hmul, MulOpposite.op_mul, ← smul_eq_mul]
    exact (Ideal.torsionOf Hᵐᵒᵖ M m).smul_mem (MulOpposite.op (ι s)) hhI
  · intro h0
    apply hs0
    have hab0 : a * b = 0 := MulOpposite.op_injective (h0.trans MulOpposite.op_zero.symm)
    have hιab : ι (a * b) = 0 := by rw [hab0, map_zero]
    rwa [map_mul, hb, ← mul_assoc] at hιab

/-- **Corollary 4.13(i)**: for a right ring of quotients $\iota : R \to+* H$ and a right
$H$-module $M$ that is nonsingular over $R$, $\mathrm{End}_H(M) \simeq \mathrm{End}_R(M)$. -/
def endRingEquivOfIsNonsingular {R : Type u} {H : Type v} {M : Type w}
    [Ring R] [Ring H] {ι : R →+* H} (hι : ι.IsRightQuotientRing)
    [AddCommGroup M] [Module Hᵐᵒᵖ M]
    (hns : @Module.IsNonsingular Rᵐᵒᵖ M _ _ (Module.compHom M ι.op)) :
    Module.End Hᵐᵒᵖ M ≃+* @Module.End Rᵐᵒᵖ M _ _ (Module.compHom M ι.op) :=
  endRingEquivOfIsRelDense_of_isRightQuotientRing hι
    (@isRelDense_rightRangeSubmodule_of_isNonsingular R H M _ _ ι hι _
      (Module.compHom M ι.op) hns)

/-- **Corollary 4.13(ii)**: for a right ring of quotients $\iota : R \to+* H$ and a right
$H$-module $M$ embedding $H^{\mathrm{op}}$-linearly into a projective right $H$-module $P$,
$\mathrm{End}_H(M) \simeq \mathrm{End}_R(M)$. -/
def endRingEquivOfInjectiveProjective {R : Type u} {H : Type v} {M P : Type w}
    [Ring R] [Ring H] {ι : R →+* H} (hι : ι.IsRightQuotientRing)
    [AddCommGroup M] [Module Hᵐᵒᵖ M] [AddCommGroup P] [Module Hᵐᵒᵖ P]
    [Module.Projective Hᵐᵒᵖ P] {f : M →ₗ[Hᵐᵒᵖ] P} (hf : Function.Injective f) :
    Module.End Hᵐᵒᵖ M ≃+* @Module.End Rᵐᵒᵖ M _ _ (Module.compHom M ι.op) :=
  endRingEquivOfIsRelDense_of_isRightQuotientRing hι
    (isRelDense_rightRangeSubmodule_of_injective_projective hι hf)

/-- **Corollary 4.13(iii)**: if $M$ is a right $H$-module over a right ring of quotients
$\iota : R \to+* H$ that is nonsingular and quasi-injective as a right $R$-module, then
$\mathrm{End}_R(M) \simeq \mathrm{End}_R(E_R(M))$ and
$\mathrm{End}_H(M) \simeq \mathrm{End}_H(E_H(M))$. -/
noncomputable def endRingEquivInjectiveHull_of_isNonsingular_of_isQuasiInjective
    {R H M : Type u} [Ring R] [Ring H]
    {ι : R →+* H} (hι : ι.IsRightQuotientRing)
    [AddCommGroup M] [Module Hᵐᵒᵖ M]
    (hns : @Module.IsNonsingular Rᵐᵒᵖ M _ _ (Module.compHom M ι.op))
    (hQI : @Module.IsQuasiInjective Rᵐᵒᵖ M _ _ (Module.compHom M ι.op)) :
    (@Module.End Rᵐᵒᵖ M _ _ (Module.compHom M ι.op) ≃+*
      @Module.End Rᵐᵒᵖ (@Module.InjectiveHull Rᵐᵒᵖ M _ _ (Module.compHom M ι.op) _) _ _
        (@Module.instModuleInjectiveHull Rᵐᵒᵖ M _ _ (Module.compHom M ι.op) _)) ×
    (Module.End Hᵐᵒᵖ M ≃+* Module.End Hᵐᵒᵖ (Module.InjectiveHull Hᵐᵒᵖ M)) := by
  let _ : Module Rᵐᵒᵖ M := Module.compHom M ι.op
  let _ : Module.IsQuasiInjective Rᵐᵒᵖ M := hQI
  have hnsH : Module.IsNonsingular Hᵐᵒᵖ M := isNonsingular_op_of_isRightQuotientRing hι hns
  have hQIH : Module.IsQuasiInjective Hᵐᵒᵖ M :=
    isQuasiInjective_op_of_end_surjective ι
      (fun f h m ↦ RingHom.map_op_smul_of_relDense ι (fun _ _ ↦ rfl)
        ((RingHom.isRelDense_rightRangeSubmodule_iff ι).mp
          (@isRelDense_rightRangeSubmodule_of_isNonsingular R H M _ _ ι hι _
            (Module.compHom M ι.op) hns)) f h m)
      hQI
  let _ : Module.IsQuasiInjective Hᵐᵒᵖ M := hQIH
  exact ⟨(Module.endRingEquivRationalHullOfIsQuasiInjective Rᵐᵒᵖ M).trans
      (Module.rationalHullEquivInjectiveHullOfIsNonsingular hns).conjRingEquiv,
    (Module.endRingEquivRationalHullOfIsQuasiInjective Hᵐᵒᵖ M).trans
      (Module.rationalHullEquivInjectiveHullOfIsNonsingular hnsH).conjRingEquiv⟩

/-- **Corollary 4.13(iv)**: if $M$ is a right $H$-module over a right ring of quotients
$\iota : R \to+* H$ that is quasi-injective as a right $R$-module and embeds
$H^{\mathrm{op}}$-linearly into a projective right $H$-module $P$, then
$\mathrm{End}_R(M) \simeq \mathrm{End}_R(\widetilde{E}_R(M))$ and
$\mathrm{End}_H(M) \simeq \mathrm{End}_H(\widetilde{E}_H(M))$. -/
noncomputable def endRingEquivRationalHull_of_isQuasiInjective_of_injective_projective
    {R H M P : Type u} [Ring R] [Ring H]
    {ι : R →+* H} (hι : ι.IsRightQuotientRing)
    [AddCommGroup M] [Module Hᵐᵒᵖ M] [AddCommGroup P] [Module Hᵐᵒᵖ P]
    [Module.Projective Hᵐᵒᵖ P] {f : M →ₗ[Hᵐᵒᵖ] P} (hf : Function.Injective f)
    (hQI : @Module.IsQuasiInjective Rᵐᵒᵖ M _ _ (Module.compHom M ι.op)) :
    (@Module.End Rᵐᵒᵖ M _ _ (Module.compHom M ι.op) ≃+*
      @Module.End Rᵐᵒᵖ (@Module.RationalHull Rᵐᵒᵖ M _ _ (Module.compHom M ι.op) _) _ _
        (@Module.RationalHull.instModule Rᵐᵒᵖ M _ _ (Module.compHom M ι.op) _)) ×
    (Module.End Hᵐᵒᵖ M ≃+* Module.End Hᵐᵒᵖ (Module.RationalHull Hᵐᵒᵖ M)) := by
  let _ : Module Rᵐᵒᵖ M := Module.compHom M ι.op
  let _ : Module.IsQuasiInjective Rᵐᵒᵖ M := hQI
  have hQIH : Module.IsQuasiInjective Hᵐᵒᵖ M :=
    isQuasiInjective_op_of_end_surjective ι
      (fun g h m ↦ RingHom.map_op_smul_of_relDense ι (fun _ _ ↦ rfl)
        ((RingHom.isRelDense_rightRangeSubmodule_iff ι).mp
          (isRelDense_rightRangeSubmodule_of_injective_projective hι hf)) g h m)
      hQI
  let _ : Module.IsQuasiInjective Hᵐᵒᵖ M := hQIH
  exact ⟨Module.endRingEquivRationalHullOfIsQuasiInjective Rᵐᵒᵖ M,
    Module.endRingEquivRationalHullOfIsQuasiInjective Hᵐᵒᵖ M⟩

end Example4_11AndCorollaries

end Papers.arxiv_2309_12621
