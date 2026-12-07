module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanija Mitrovic, Mahouton Norbert
   Hounkonnou, Paula Catarino, "Constructive semigroups with apartness -- a state of the art",
   arXiv:2304.07290, https://arxiv.org/abs/2304.07290v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07290.ApartnessSemigroups

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Co-ordered Semigroups with Apartness

This module formalizes Section 3.2.4 of Mitrović, Hounkonnou, and Catarino,
*Constructive semigroups with apartness -- a state of the art* (`arXiv:2304.07290`). Every theorem
and lemma is proved constructively using `{propext, Quot.sound}` only via `@[constructive_zf]`.

## Main declarations

* `IsCoquasiorderedSemigroup`, `IsCoorderedSemigroup`: co-quasiordered and co-ordered semigroups
  with apartness.
* `cbl_kappa_isCocongruence`, `cblQuotMul`, `cblApart_isApartSemigroup`,
  `cblCoorder_isCoCompat`, `cblCoorder_isCoorderedSemigroup`, `cblQuot_mk_isSEHom`,
  `lemma_ch_msa_cb2`: Birkhoff quotient semigroup with apartness and constructive Birkhoff's lemma
  for semigroups.
* `cp12_pullbackRel_isCoCompat`, `cp12_pullbackRel_isCoquasiorderedSemigroup`, `cp11Lift_isSEHom`,
  `thm_ch_msa_cp12_repaired`: pullback co-quasiordered semigroup and repaired factorization theorem.
* `cqo_semigroup_isSEHom_of_subset`, `cqo12Lift_isSEHom`, `cqo12LiftEq_isSEHom`,
  `thm_ch_msa_cqo_semigroup_repaired`, `thm_ch_msa_cqo_semigroup_eq_repaired`: repaired co-ordered
  semigroup factorization theorem matching the final theorem of Section 3.2.4.

## Source correspondence

* Section 3.2.4 (lines 1907–1978; Appendix lines 3582–3610):
  `IsCoquasiorderedSemigroup`, `IsCoorderedSemigroup`, `lemma_ch_msa_cb2`,
  `thm_ch_msa_cp12_repaired`, `thm_ch_msa_cqo_semigroup_repaired`, and
  `thm_ch_msa_cqo_semigroup_eq_repaired`.

## Formalization Notes

* `thm_ch_msa_cp12_repaired`: repairs Theorem 25 (lines 1947–1968) by strengthening `f : S → T`
  from an se-mapping to an se-homomorphism (needed for co-compatibility of `pullbackRel σ f` and
  the homomorphism property of `cp11Lift`), and corrects the codomain typo `S / κ_σᶜ` to `T / κ_σᶜ`.
* `thm_ch_msa_cqo_semigroup_repaired`: repairs the final theorem of Section 3.2.4 (Theorem 26,
  lines 1970–1978) by strengthening `T` from a co-quasiordered semigroup to a co-ordered semigroup
  `IsCoorderedSemigroup apT σ` (analogous to `thm_ch_msa_cqo12_repaired`), from which `IsSEHom`
  follows automatically once `f` preserves multiplication up to `≈` and `pullbackRel σ f ⊆ τ`.
* Choice-free quotient lift for general `[sT : Setoid T]` (`thm_ch_msa_cqo_semigroup_repaired`)
  targets `Quotient sT` via `cqo12Lift` (canonically apartness-isomorphic to `(T, sT, apT)` via
  `setoidQuot_mk_isApartIso`), avoiding `Classical.choice`, and is paired with the direct
  `T`-valued `thm_ch_msa_cqo_semigroup_eq_repaired` for `eqSetoid T`.
-/

public section

namespace Papers.arxiv_2304_07290

open scoped SetRel

/-! ### Section 3.2.4: Co-ordered Semigroups with Apartness -/

section CoorderedSemigroups

/-- A co-quasiordered semigroup `(S, ≈, #, ·; τ)` is a semigroup with apartness equipped with a
co-compatible co-quasiorder `τ`. -/
@[expose]
def IsCoquasiorderedSemigroup {S : Type*} [Setoid S] [Mul S] (ap τ : SetRel S S) : Prop :=
  IsApartSemigroup S ap ∧ IsCoquasiorder ap τ ∧ IsCoCompat τ

@[constructive_zf]
theorem isCoquasiorderedSemigroup_def {S : Type*} [Setoid S] [Mul S] (ap τ : SetRel S S) :
    IsCoquasiorderedSemigroup ap τ = (IsApartSemigroup S ap ∧ IsCoquasiorder ap τ ∧ IsCoCompat τ) :=
  rfl

@[constructive_zf, simp, grind =]
theorem isCoquasiorderedSemigroup_iff {S : Type*} [Setoid S] [Mul S] {ap τ : SetRel S S} :
    IsCoquasiorderedSemigroup ap τ ↔ IsApartSemigroup S ap ∧ IsCoquasiorder ap τ ∧ IsCoCompat τ :=
  Iff.rfl

/-- A co-ordered semigroup `(S, ≈, #, ·; τ)` is a semigroup with apartness equipped with a
co-compatible co-order `τ`. -/
@[expose]
def IsCoorderedSemigroup {S : Type*} [Setoid S] [Mul S] (ap τ : SetRel S S) : Prop :=
  IsApartSemigroup S ap ∧ IsCoorder ap τ ∧ IsCoCompat τ

@[constructive_zf]
theorem isCoorderedSemigroup_def {S : Type*} [Setoid S] [Mul S] (ap τ : SetRel S S) :
    IsCoorderedSemigroup ap τ = (IsApartSemigroup S ap ∧ IsCoorder ap τ ∧ IsCoCompat τ) := rfl

@[constructive_zf, simp, grind =]
theorem isCoorderedSemigroup_iff {S : Type*} [Setoid S] [Mul S] {ap τ : SetRel S S} :
    IsCoorderedSemigroup ap τ ↔ IsApartSemigroup S ap ∧ IsCoorder ap τ ∧ IsCoCompat τ :=
  Iff.rfl

/-- Every co-ordered semigroup is a co-quasiordered semigroup. -/
@[constructive_zf]
theorem IsCoorderedSemigroup.isCoquasiorderedSemigroup {S : Type*} [Setoid S] [Mul S]
    {ap τ : SetRel S S} (h : IsCoorderedSemigroup ap τ) : IsCoquasiorderedSemigroup ap τ :=
  ⟨h.1, h.2.1.1, h.2.2⟩

end CoorderedSemigroups

section BirkhoffSemigroup

variable {S : Type*} [Setoid S] [Mul S] {ap τ : SetRel S S}

/-- For a co-quasiordered semigroup `(S, ap, τ)`, `κ_τ = τ ∪ τ.inv` is a co-congruence on `S`.
-/
@[constructive_zf]
theorem cbl_kappa_isCocongruence (hS : IsCoquasiorderedSemigroup ap τ) :
    IsCocongruence ap (τ ∪ τ.inv) :=
  let _ : IsApartSemigroup S ap := hS.1
  ⟨kappaCoequiv ap hS.2.1, isCoCompat_union hS.2.2 (isCoCompat_inv hS.2.2)⟩

/-- Multiplication on the Birkhoff quotient `Quotient (cblSetoid ap hS.2.1)` for a co-quasiordered
semigroup. -/
@[expose, instance_reducible]
def cblQuotMul (hS : IsCoquasiorderedSemigroup ap τ) :
    Mul (Quotient (@cblSetoid S _ ap hS.1.toIsApartness τ hS.2.1)) :=
  let _ : IsApartSemigroup S ap := hS.1
  coequivQuotMul ap (cbl_kappa_isCocongruence hS)

@[constructive_zf]
theorem cblQuotMul_def (hS : IsCoquasiorderedSemigroup ap τ) :
    cblQuotMul hS =
      @coequivQuotMul S _ _ ap (τ ∪ τ.inv) hS.1.toIsApartness (cbl_kappa_isCocongruence hS) :=
  rfl

@[constructive_zf, simp]
theorem cblQuotMul_mk (hS : IsCoquasiorderedSemigroup ap τ) (x y : S) :
    (cblQuotMul hS).mul
        (Quotient.mk (@cblSetoid S _ ap hS.1.toIsApartness τ hS.2.1) x)
        (Quotient.mk (@cblSetoid S _ ap hS.1.toIsApartness τ hS.2.1) y) =
      Quotient.mk (@cblSetoid S _ ap hS.1.toIsApartness τ hS.2.1) (x * y) := rfl

/-- The Birkhoff quotient of a co-quasiordered semigroup is a semigroup with apartness. -/
@[constructive_zf]
theorem cblApart_isApartSemigroup (hS : IsCoquasiorderedSemigroup ap τ) :
    @IsApartSemigroup (Quotient (@cblSetoid S _ ap hS.1.toIsApartness τ hS.2.1))
      (eqSetoid _) (cblQuotMul hS) (@cblApart S _ ap hS.1.toIsApartness τ hS.2.1) :=
  let _ : IsApartSemigroup S ap := hS.1
  coequivQuotApart_isApartSemigroup ap (cbl_kappa_isCocongruence hS)

/-- `cblCoorder` on the Birkhoff quotient of a co-quasiordered semigroup is co-compatible. -/
@[constructive_zf]
theorem cblCoorder_isCoCompat (hS : IsCoquasiorderedSemigroup ap τ) :
    @IsCoCompat (Quotient (@cblSetoid S _ ap hS.1.toIsApartness τ hS.2.1))
      (cblQuotMul hS) (@cblCoorder S _ ap hS.1.toIsApartness τ hS.2.1) := by
  let _ : IsApartSemigroup S ap := hS.1
  let _ : Mul (Quotient (cblSetoid ap hS.2.1)) := cblQuotMul hS
  intro q₁ q₂ q₃ q₄ hq
  obtain ⟨_, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨_, rfl⟩ := Quotient.exists_rep q₂
  obtain ⟨_, rfl⟩ := Quotient.exists_rep q₃; obtain ⟨_, rfl⟩ := Quotient.exists_rep q₄
  exact hS.2.2 hq

/-- The Birkhoff quotient of a co-quasiordered semigroup is a co-ordered semigroup with
apartness. -/
@[constructive_zf]
theorem cblCoorder_isCoorderedSemigroup (hS : IsCoquasiorderedSemigroup ap τ) :
    @IsCoorderedSemigroup (Quotient (@cblSetoid S _ ap hS.1.toIsApartness τ hS.2.1))
      (eqSetoid _) (cblQuotMul hS)
      (@cblApart S _ ap hS.1.toIsApartness τ hS.2.1)
      (@cblCoorder S _ ap hS.1.toIsApartness τ hS.2.1) :=
  let _ : IsApartness ap := hS.1.toIsApartness
  ⟨cblApart_isApartSemigroup hS, cblCoorder_isCoorder ap hS.2.1, cblCoorder_isCoCompat hS⟩

/-- The Birkhoff projection `Quotient.mk (cblSetoid ap hS.2.1)` is an se-homomorphism. -/
@[constructive_zf]
theorem cblQuot_mk_isSEHom (hS : IsCoquasiorderedSemigroup ap τ) :
    @IsSEHom S (Quotient (@cblSetoid S _ ap hS.1.toIsApartness τ hS.2.1))
      _ (eqSetoid _) _ (cblQuotMul hS)
      ap (@cblApart S _ ap hS.1.toIsApartness τ hS.2.1)
      (Quotient.mk (@cblSetoid S _ ap hS.1.toIsApartness τ hS.2.1)) :=
  let _ : IsApartSemigroup S ap := hS.1
  coequivQuot_mk_isSEHom ap (cbl_kappa_isCocongruence hS)

/-- Lemma `ch-msa-cb2` (Constructive Birkhoff's Lemma for semigroups with apartness). -/
@[constructive_zf]
theorem lemma_ch_msa_cb2 (hS : IsCoquasiorderedSemigroup ap τ) :
    let hAp : IsApartness ap := hS.1.toIsApartness
    let _ := hAp
    IsCocongruence ap (τ ∪ τ.inv) ∧
      (@IsApartSemigroup (Quotient (cblSetoid ap hS.2.1)) (eqSetoid _)
          (cblQuotMul hS) (cblApart ap hS.2.1) ∧
        (∀ x y : S,
          Quotient.mk (cblSetoid ap hS.2.1) x = Quotient.mk (cblSetoid ap hS.2.1) y ↔
            (x, y) ∈ apartCompl (prodApart ap ap) (τ ∪ τ.inv)) ∧
        (∀ x y : S,
          (Quotient.mk (cblSetoid ap hS.2.1) x, Quotient.mk (cblSetoid ap hS.2.1) y) ∈
            cblApart ap hS.2.1 ↔ (x, y) ∈ τ ∪ τ.inv)) ∧
      (@IsCoorderedSemigroup (Quotient (cblSetoid ap hS.2.1)) (eqSetoid _)
          (cblQuotMul hS) (cblApart ap hS.2.1) (cblCoorder ap hS.2.1) ∧
        ∀ x y : S,
          (Quotient.mk (cblSetoid ap hS.2.1) x, Quotient.mk (cblSetoid ap hS.2.1) y) ∈
            cblCoorder ap hS.2.1 ↔ (x, y) ∈ τ) ∧
      (@IsSEHom S (Quotient (cblSetoid ap hS.2.1)) _ (eqSetoid _) _ (cblQuotMul hS)
          ap (cblApart ap hS.2.1) (Quotient.mk (cblSetoid ap hS.2.1)) ∧
        Function.Surjective (Quotient.mk (cblSetoid ap hS.2.1)) ∧
        (∀ ⦃x y : S⦄, (x, y) ∈ τ →
          (Quotient.mk (cblSetoid ap hS.2.1) x, Quotient.mk (cblSetoid ap hS.2.1) y) ∈
            cblCoorder ap hS.2.1) ∧
        (∀ ⦃x y : S⦄,
          (Quotient.mk (cblSetoid ap hS.2.1) x, Quotient.mk (cblSetoid ap hS.2.1) y) ∈
            cblCoorder ap hS.2.1 → (x, y) ∈ τ)) := by
  let _ : IsApartSemigroup S ap := hS.1
  refine ⟨cbl_kappa_isCocongruence hS,
    ⟨cblApart_isApartSemigroup hS,
     coequivQuot_mk_eq_iff_apartCompl ap (kappaCoequiv ap hS.2.1), fun x y ↦ ?_⟩,
    ⟨cblCoorder_isCoorderedSemigroup hS, mem_cblCoorder_mk ap hS.2.1⟩,
    ⟨cblQuot_mk_isSEHom hS, Quotient.mk_surjective, fun _ _ h ↦ h, fun _ _ h ↦ h⟩⟩
  change (x, y) ∈ τ ∪ τ.inv ↔ (x, y) ∈ τ ∪ τ.inv
  exact Iff.rfl

end BirkhoffSemigroup

section PullbackAndCoorderedFactorizations

/-- Pullback of a co-compatible co-quasiorder along an se-homomorphism is co-compatible. -/
@[constructive_zf]
theorem cp12_pullbackRel_isCoCompat {S T : Type*} [Setoid S] [Setoid T] [Mul S] [Mul T]
    {apS : SetRel S S} {apT : SetRel T T} {σ : SetRel T T} (hσ : IsCoquasiorder apT σ)
    (hc : IsCoCompat σ) {f : S → T} (hf : IsSEHom apS apT f) [IsApartness apT] :
    IsCoCompat (pullbackRel σ f) := fun x y z t h ↦
  hc (hσ.relExtensional (hf.2 x z) (hf.2 y t) (mem_pullbackRel_iff.mp h))

/-- Theorem `ch-msa-cp12` (i) repaired: the pullback `pullbackRel σ f` along an se-homomorphism
into a co-quasiordered semigroup `(T, apT, σ)` makes `(S, apS, pullbackRel σ f)` a co-quasiordered
semigroup. -/
@[constructive_zf]
theorem cp12_pullbackRel_isCoquasiorderedSemigroup {S T : Type*} [Setoid S] [Setoid T]
    [Mul S] [Mul T] {apS : SetRel S S} {apT : SetRel T T} {σ : SetRel T T}
    (hT : IsCoquasiorderedSemigroup apT σ) {f : S → T} (hf : IsSEHom apS apT f)
    [IsApartSemigroup S apS] : IsCoquasiorderedSemigroup apS (pullbackRel σ f) :=
  let _ : IsApartSemigroup T apT := hT.1
  ⟨‹_›, cp11_pullbackRel_isCoquasiorder hT.2.1 hf.1,
   cp12_pullbackRel_isCoCompat hT.2.1 hT.2.2 hf⟩

/-- The induced quotient lift `cp11Lift` is an se-homomorphism between Birkhoff quotients when
`f` is an se-homomorphism. -/
@[constructive_zf]
theorem cp11Lift_isSEHom {S T : Type*} [Setoid S] [Setoid T] [Mul S] [Mul T]
    {apS : SetRel S S} {apT : SetRel T T} {σ : SetRel T T}
    (hT : IsCoquasiorderedSemigroup apT σ) {f : S → T} (hf : IsSEHom apS apT f)
    [IsApartSemigroup S apS] :
    let hμS := cp12_pullbackRel_isCoquasiorderedSemigroup hT hf
    let _ : IsApartness apT := hT.1.toIsApartness
    @IsSEHom (Quotient (cblSetoid apS hμS.2.1)) (Quotient (cblSetoid apT hT.2.1))
      (eqSetoid _) (eqSetoid _) (cblQuotMul hμS) (cblQuotMul hT)
      (cblApart apS hμS.2.1) (cblApart apT hT.2.1) (cp11Lift apS apT hT.2.1 hμS.2.1) := by
  intro hμS
  let _ : IsApartSemigroup T apT := hT.1
  refine ⟨cp11Lift_isSEMap apS apT hT.2.1 hμS.2.1, fun q₁ q₂ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  exact Quotient.sound ((cblSetoid_r_iff apT hT.2.1).mpr
    ⟨hT.2.1.setoid_le_compl (hf.2 x y), hT.2.1.setoid_le_compl (Setoid.symm (hf.2 x y))⟩)

/-- Repaired Theorem `ch-msa-cp12`: requires `f : S → T` to be an se-homomorphism (and uses
codomain `T / κ_σᶜ` in `(v)`), giving `(i)` pullback co-quasiordered semigroup, `(ii)` quotient
co-congruence inside `cokerRel`, `(iii)` equality when `σ` is a co-order, `(iv)` co-ordered
Birkhoff quotient semigroup on `S`, and `(v)` isotone, reverse isotone, a-injective
se-homomorphism factorization via `cp11Lift`. -/
@[constructive_zf]
theorem thm_ch_msa_cp12_repaired {S T : Type*} [Setoid S] [Setoid T] [Mul S] [Mul T]
    (apS : SetRel S S) (apT : SetRel T T) {σ : SetRel T T} [IsApartSemigroup S apS]
    (hT : IsCoquasiorderedSemigroup apT σ) {f : S → T} (hf : IsSEHom apS apT f) :
    let hμS := cp12_pullbackRel_isCoquasiorderedSemigroup hT hf
    let _ : IsApartness apT := hT.1.toIsApartness
    IsCoquasiorderedSemigroup apS (pullbackRel σ f) ∧
      (IsCocongruence apS (pullbackRel σ f ∪ (pullbackRel σ f).inv) ∧
        pullbackRel σ f ∪ (pullbackRel σ f).inv ⊆ cokerRel apT f) ∧
      (IsCoorder apT σ → pullbackRel σ f ∪ (pullbackRel σ f).inv = cokerRel apT f) ∧
      @IsCoorderedSemigroup (Quotient (cblSetoid apS hμS.2.1)) (eqSetoid _)
        (cblQuotMul hμS) (cblApart apS hμS.2.1) (cblCoorder apS hμS.2.1) ∧
      ((∀ ⦃q₁ q₂ : Quotient (cblSetoid apS hμS.2.1)⦄,
          (q₁, q₂) ∈ cblCoorder apS hμS.2.1 →
            (cp11Lift apS apT hT.2.1 hμS.2.1 q₁,
              cp11Lift apS apT hT.2.1 hμS.2.1 q₂) ∈ cblCoorder apT hT.2.1) ∧
        (∀ ⦃q₁ q₂ : Quotient (cblSetoid apS hμS.2.1)⦄,
          (cp11Lift apS apT hT.2.1 hμS.2.1 q₁,
            cp11Lift apS apT hT.2.1 hμS.2.1 q₂) ∈ cblCoorder apT hT.2.1 →
            (q₁, q₂) ∈ cblCoorder apS hμS.2.1) ∧
        @IsAInjective (Quotient (cblSetoid apS hμS.2.1)) (Quotient (cblSetoid apT hT.2.1))
          (cblApart apS hμS.2.1) (cblApart apT hT.2.1) (cp11Lift apS apT hT.2.1 hμS.2.1) ∧
        @IsSEHom (Quotient (cblSetoid apS hμS.2.1)) (Quotient (cblSetoid apT hT.2.1))
          (eqSetoid _) (eqSetoid _) (cblQuotMul hμS) (cblQuotMul hT)
          (cblApart apS hμS.2.1) (cblApart apT hT.2.1) (cp11Lift apS apT hT.2.1 hμS.2.1) ∧
        cp11Lift apS apT hT.2.1 hμS.2.1 ∘ Quotient.mk (cblSetoid apS hμS.2.1) =
          Quotient.mk (cblSetoid apT hT.2.1) ∘ f) := by
  intro hμS
  let _ : IsApartSemigroup T apT := hT.1
  exact ⟨hμS, ⟨cbl_kappa_isCocongruence hμS, cp11_kappa_subset_cokerRel hT.2.1 f⟩,
    fun hco ↦ cp11_kappa_eq_cokerRel hco f, cblCoorder_isCoorderedSemigroup hμS,
    ⟨cp11Lift_isotone apS apT hT.2.1 hμS.2.1, cp11Lift_reverse_isotone apS apT hT.2.1 hμS.2.1,
     cp11Lift_isAInjective apS apT hT.2.1 hμS.2.1, cp11Lift_isSEHom hT hf,
     cp11Lift_comp_mk apS apT hT.2.1 hμS.2.1⟩⟩

/-- Under `IsCoquasiorderedSemigroup apS τ`, tight `apT`, `IsCoorderedSemigroup apT σ`,
multiplication preservation, and `pullbackRel σ f ⊆ τ`, `f : S → T` is automatically an
se-homomorphism. -/
@[constructive_zf]
theorem cqo_semigroup_isSEHom_of_subset {S T : Type*} [Setoid S] [Setoid T] [Mul S] [Mul T]
    {apS : SetRel S S} {apT : SetRel T T} {τ : SetRel S S}
    (hS : IsCoquasiorderedSemigroup apS τ) [IsTightApartness apT] {σ : SetRel T T}
    (hT : IsCoorderedSemigroup apT σ) {f : S → T}
    (hmul : ∀ x y : S, f (x * y) ≈ f x * f y) (hsub : pullbackRel σ f ⊆ τ) :
    IsSEHom apS apT f :=
  let _ : IsApartness apS := hS.1.toIsApartness
  ⟨cqo12_isSEMap_of_subset apS apT hS.2.1 hT.2.1 hsub, hmul⟩

/-- `cqo12Lift` is an se-homomorphism when `f` preserves multiplication up to `≈`. -/
@[constructive_zf]
theorem cqo12Lift_isSEHom {S T : Type*} [Setoid S] [sT : Setoid T] [Mul S] [Mul T]
    {apS : SetRel S S} {apT : SetRel T T} {τ : SetRel S S}
    (hS : IsCoquasiorderedSemigroup apS τ) [IsTightApartness apT] {σ : SetRel T T}
    (hT : IsCoorderedSemigroup apT σ) {f : S → T}
    (hmul : ∀ x y : S, f (x * y) ≈ f x * f y) (hsub : pullbackRel σ f ⊆ τ) :
    @IsSEHom (Quotient (@cblSetoid S _ apS hS.1.toIsApartness τ hS.2.1)) (Quotient sT)
      (eqSetoid _) (eqSetoid _) (cblQuotMul hS) (setoidQuotMul (ht := hT.1.mul_ext))
      (@cblApart S _ apS hS.1.toIsApartness τ hS.2.1) (setoidQuotApart apT)
      (@cqo12Lift S T _ sT apS apT hS.1.toIsApartness _ τ hS.2.1 σ hT.2.1 f hsub) := by
  let _ : IsApartSemigroup S apS := hS.1
  let _ : IsApartSemigroup T apT := hT.1
  refine ⟨cqo12Lift_isSEMap apS apT hS.2.1 hT.2.1 f hsub, fun q₁ q₂ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  exact Quotient.sound (hmul x y)

/-- `cqo12LiftEq` is an se-homomorphism into `(T, eqSetoid T, apT)` when `f` preserves
multiplication. -/
@[constructive_zf]
theorem cqo12LiftEq_isSEHom {S T : Type*} [Setoid S] [Mul S] [Mul T]
    {apS : SetRel S S} {apT : SetRel T T} {τ : SetRel S S}
    (hS : IsCoquasiorderedSemigroup apS τ)
    (ht : @IsTightApartness T (eqSetoid T) apT) {σ : SetRel T T}
    (hT : @IsCoorderedSemigroup T (eqSetoid T) _ apT σ) {f : S → T}
    (hmul : ∀ x y : S, f (x * y) = f x * f y) (hsub : pullbackRel σ f ⊆ τ) :
    @IsSEHom (Quotient (@cblSetoid S _ apS hS.1.toIsApartness τ hS.2.1)) T
      (eqSetoid _) (eqSetoid T) (cblQuotMul hS) _
      (@cblApart S _ apS hS.1.toIsApartness τ hS.2.1) apT
      (@cqo12LiftEq S T _ apS apT hS.1.toIsApartness ht τ hS.2.1 σ hT.2.1 f hsub) := by
  let _ : Setoid T := eqSetoid T
  let _ : IsApartSemigroup S apS := hS.1
  refine ⟨cqo12LiftEq_isSEMap apS ht hS.2.1 hT.2.1 f hsub, fun q₁ q₂ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  exact hmul x y

/-- Repaired final theorem of Section 3.2.4: given a co-quasiordered semigroup `(S, apS, τ)`,
a co-ordered semigroup `(T, apT, σ)` (repaired from co-quasiordered) with tight apartness `apT`,
and a multiplication-preserving map `f : S → T` with `pullbackRel σ f ⊆ τ`, `f` is automatically
an se-homomorphism and `cqo12Lift` is an se-homomorphism factoring `Quotient.mk sT ∘ f` through
`Quotient.mk (cblSetoid apS hS.2.1)`. -/
@[constructive_zf]
theorem thm_ch_msa_cqo_semigroup_repaired {S T : Type*} [Setoid S] [sT : Setoid T]
    [Mul S] [Mul T] {apS : SetRel S S} {apT : SetRel T T} {τ : SetRel S S}
    (hS : IsCoquasiorderedSemigroup apS τ) [IsTightApartness apT] {σ : SetRel T T}
    (hT : IsCoorderedSemigroup apT σ) {f : S → T}
    (hmul : ∀ x y : S, f (x * y) ≈ f x * f y) (hsub : pullbackRel σ f ⊆ τ) :
    IsSEHom apS apT f ∧
      @IsSEHom (Quotient (@cblSetoid S _ apS hS.1.toIsApartness τ hS.2.1)) (Quotient sT)
        (eqSetoid _) (eqSetoid _) (cblQuotMul hS) (setoidQuotMul (ht := hT.1.mul_ext))
        (@cblApart S _ apS hS.1.toIsApartness τ hS.2.1) (setoidQuotApart apT)
        (@cqo12Lift S T _ sT apS apT hS.1.toIsApartness _ τ hS.2.1 σ hT.2.1 f hsub) ∧
      @cqo12Lift S T _ sT apS apT hS.1.toIsApartness _ τ hS.2.1 σ hT.2.1 f hsub ∘
          Quotient.mk (@cblSetoid S _ apS hS.1.toIsApartness τ hS.2.1) =
        Quotient.mk sT ∘ f :=
  let _ : IsApartness apS := hS.1.toIsApartness
  ⟨cqo_semigroup_isSEHom_of_subset hS hT hmul hsub,
   cqo12Lift_isSEHom hS hT hmul hsub,
   cqo12Lift_comp_mk apS apT hS.2.1 hT.2.1 f hsub⟩

/-- Specialization of `thm_ch_msa_cqo_semigroup_repaired` to `(T, eqSetoid T)` using
`cqo12LiftEq`. -/
@[constructive_zf]
theorem thm_ch_msa_cqo_semigroup_eq_repaired {S T : Type*} [Setoid S] [Mul S] [Mul T]
    {apS : SetRel S S} {apT : SetRel T T} {τ : SetRel S S}
    (hS : IsCoquasiorderedSemigroup apS τ)
    (ht : @IsTightApartness T (eqSetoid T) apT) {σ : SetRel T T}
    (hT : @IsCoorderedSemigroup T (eqSetoid T) _ apT σ) {f : S → T}
    (hmul : ∀ x y : S, f (x * y) = f x * f y) (hsub : pullbackRel σ f ⊆ τ) :
    @IsSEHom S T _ (eqSetoid T) _ _ apS apT f ∧
      @IsSEHom (Quotient (@cblSetoid S _ apS hS.1.toIsApartness τ hS.2.1)) T
        (eqSetoid _) (eqSetoid T) (cblQuotMul hS) _
        (@cblApart S _ apS hS.1.toIsApartness τ hS.2.1) apT
        (@cqo12LiftEq S T _ apS apT hS.1.toIsApartness ht τ hS.2.1 σ hT.2.1 f hsub) ∧
      @cqo12LiftEq S T _ apS apT hS.1.toIsApartness ht τ hS.2.1 σ hT.2.1 f hsub ∘
          Quotient.mk (@cblSetoid S _ apS hS.1.toIsApartness τ hS.2.1) = f ∧
      (∀ ⦃q₁ q₂ : Quotient (@cblSetoid S _ apS hS.1.toIsApartness τ hS.2.1)⦄,
        (@cqo12LiftEq S T _ apS apT hS.1.toIsApartness ht τ hS.2.1 σ hT.2.1 f hsub q₁,
          @cqo12LiftEq S T _ apS apT hS.1.toIsApartness ht τ hS.2.1 σ hT.2.1 f hsub q₂) ∈ σ →
          (q₁, q₂) ∈ @cblCoorder S _ apS hS.1.toIsApartness τ hS.2.1) :=
  let _ : Setoid T := eqSetoid T
  let _ : IsApartness apS := hS.1.toIsApartness
  ⟨@cqo_semigroup_isSEHom_of_subset S T _ (eqSetoid T) _ _ apS apT τ hS ht σ hT f hmul hsub,
   cqo12LiftEq_isSEHom hS ht hT hmul hsub,
   cqo12LiftEq_comp_mk apS ht hS.2.1 hT.2.1 f hsub,
   cqo12LiftEq_reverse_isotone apS ht hS.2.1 hT.2.1 f hsub⟩

end PullbackAndCoorderedFactorizations

end Papers.arxiv_2304_07290
