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

public import Papers.arxiv_2304_07290.ApartnessSets

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Quotient Apartness, Isomorphism Theorems, and Constructive Birkhoff's Lemma

This module formalizes Section 3.1.4–3.1.5 of Mitrović, Hounkonnou, and Catarino,
*Constructive semigroups with apartness -- a state of the art* (`arXiv:2304.07290`).
Every theorem and lemma in this file is proved constructively using only `{propext, Quot.sound}`
and verified via `@[constructive_zf]` (zero `Classical.choice`).

## Main declarations

* `DefinesApartnessOn`, `QuotientRelCompat`, `lemma_ch_msa_l2b`, `quotientApart`,
  `quotientRelCompat_of_disjoint`: quotient apartness axioms `(Ap 6)` and `(Ap 6')` and
  canonical constructive quotient relations.
* `coequivSetoid`, `coequivQuotApart`, `thm_ch_msa_t_coe`, `thm_ch_msa_t_coe_apartCompl`:
  quotient set with apartness induced by a co-equivalence `κ` and its a-complement `κᶜ`.
* `setoidQuotApart`, `setoidQuotApart_isApartness`, `setoidQuotApart_isTightApartness`:
  canonical constructive apartness on `Quotient ‹Setoid T›` supporting choice-free lifts.
* `cokerRel`, `setoidKer`, `cokerQuotApart`, `cmrth2Lift`, `cmrth2LiftEq`, `thm_ch_msa_cmrth2`,
  `thm_ch_msa_cmrth2_eq`: co-kernel and the First Apartness Isomorphism Theorem for sets.
* `bhmApart`, `setoid_le_iff_isRelExtensional`, `thm_ch_msa_BHM_1`, `thm_ch_msa_BHM_1_eq`,
  `basicfactorLift`, `basicfactorLiftEq`, `thm_ch_msa_basicfactor_repaired`,
  `thm_ch_msa_basicfactor_eq_repaired`: general quotient apartness characterization and the
  repaired Second Apartness Isomorphism Theorem for sets.
* `kappaCoequiv`, `cblSetoid`, `cblApart`, `cblCoorder`, `lemma_ch_msa_cbl`: constructive
  Birkhoff's lemma reducing a co-quasiorder `τ` to a co-order on `S / (τ ∪ τ.inv)ᶜ`.
* `pullbackRel`, `cp11Lift`, `thm_ch_msa_cp11`, `cqo12Lift`, `cqo12LiftEq`, `cqo12LiftEq_unique`,
  `thm_ch_msa_cqo12_repaired`, `thm_ch_msa_cqo12_eq_repaired`: pullback co-quasiorders and
  factorization theorems for co-ordered sets with apartness.

## Source correspondence

* Section 3.1.4 (lines 1477–1582; Appendix 3119–3319):
  `DefinesApartnessOn`, `QuotientRelCompat`, `lemma_ch_msa_l2b`,
  `coequivSetoid`, `coequivQuotApart`, `thm_ch_msa_t_coe`,
  `cokerRel`, `cmrth2Lift`, `thm_ch_msa_cmrth2`,
  `thm_ch_msa_BHM_1`, `thm_ch_msa_basicfactor_repaired`.
* Section 3.1.5 (lines 1586–1652; Appendix 3321–3439):
  `lemma_ch_msa_cbl`, `pullbackRel`, `thm_ch_msa_cp11`, `thm_ch_msa_cqo12_repaired`.

## Source notes

* `lemma_ch_msa_l2b` omits the unused `IsCoquasiorder` / `IsEquiv` assumptions from the source;
  similarly `thm_ch_msa_cmrth2`, `thm_ch_msa_cmrth2_eq`, `thm_ch_msa_basicfactor_repaired`, and
  `thm_ch_msa_basicfactor_eq_repaired` omit the unused `IsApartness apS` assumption.
* `thm_ch_msa_BHM_1` (ii) makes explicit the standing compatibility `∀ ⦃x y : S⦄, x ≈ y → ε x y`
  needed for `Quotient.mk ε` to be extensional with respect to the ambient Bishop equality.
* `thm_ch_msa_basicfactor_repaired` (iii) repairs `(iii)` to `IsSetoidInj` (injectivity and
  factorization) since parts `(iv)` and `(v)` characterize when the lifted map is strongly
  extensional or a-injective.
* `thm_ch_msa_cqo12_repaired` strengthens Theorem 18 `σ` from `IsCoquasiorder` to `IsCoorder`
  (matching its proof invocation of Theorem 17 (iii)), from which `IsSEMap apS apT f` also
  follows.
* Choice-free quotient lifts for general `[sT : Setoid T]` (`cmrth2Lift`, `basicfactorLift`,
  `cqo12Lift`) target `Quotient sT` (canonically apartness-isomorphic to `(T, sT, apT)` via
  `setoidQuot_mk_isApartBij`) because `Quotient.lift` requires `=` rather than `sT.r`; direct
  `T`-valued counterparts (`*_eq`) are provided for `eqSetoid T`.
-/

public section

namespace Papers.arxiv_2304_07290

open scoped SetRel

/-! ### Section 3.1.4: Quotient Apartness `(Ap 6)` / `(Ap 6')` and Co-equivalence Quotients -/

section QuotientApartness

/-- Condition `(Ap 6)`: `α` defines an apartness `apQ` on `Quotient ε` when
`(⟦x⟧, ⟦y⟧) ∈ apQ ↔ (x, y) ∈ α`. -/
@[expose]
def DefinesApartnessOn {S : Type*} (ε : Setoid S)
    (apQ : SetRel (Quotient ε) (Quotient ε)) (α : SetRel S S) : Prop :=
  ∀ ⦃x y : S⦄, (Quotient.mk ε x, Quotient.mk ε y) ∈ apQ ↔ (x, y) ∈ α

/-- Unfolding lemma for `DefinesApartnessOn`. -/
@[constructive_zf]
theorem definesApartnessOn_def {S : Type*} (ε : Setoid S)
    (apQ : SetRel (Quotient ε) (Quotient ε)) (α : SetRel S S) :
    DefinesApartnessOn ε apQ α =
      ∀ ⦃x y : S⦄, (Quotient.mk ε x, Quotient.mk ε y) ∈ apQ ↔ (x, y) ∈ α := rfl

/-- Equivalence characterization of `DefinesApartnessOn`. -/
@[constructive_zf, simp, grind =]
theorem definesApartnessOn_iff {S : Type*} {ε : Setoid S}
    {apQ : SetRel (Quotient ε) (Quotient ε)} {α : SetRel S S} :
    DefinesApartnessOn ε apQ α ↔
      ∀ ⦃x y : S⦄, (Quotient.mk ε x, Quotient.mk ε y) ∈ apQ ↔ (x, y) ∈ α := Iff.rfl

/-- Condition `(Ap 6')`: `α` is compatible with `ε` (`ε x a → ε y b → ((x, y) ∈ α ↔ (a, b) ∈ α)`).
-/
@[expose]
def QuotientRelCompat {S : Type*} (ε : Setoid S) (α : SetRel S S) : Prop :=
  ∀ ⦃x a y b : S⦄, ε x a → ε y b → ((x, y) ∈ α ↔ (a, b) ∈ α)

/-- Unfolding lemma for `QuotientRelCompat`. -/
@[constructive_zf]
theorem quotientRelCompat_def {S : Type*} (ε : Setoid S) (α : SetRel S S) :
    QuotientRelCompat ε α =
      ∀ ⦃x a y b : S⦄, ε x a → ε y b → ((x, y) ∈ α ↔ (a, b) ∈ α) := rfl

/-- Equivalence characterization of `QuotientRelCompat`. -/
@[constructive_zf, simp, grind =]
theorem quotientRelCompat_iff {S : Type*} {ε : Setoid S} {α : SetRel S S} :
    QuotientRelCompat ε α ↔
      ∀ ⦃x a y b : S⦄, ε x a → ε y b → ((x, y) ∈ α ↔ (a, b) ∈ α) := Iff.rfl

/-- An extensional relation on `(S, ≈)` is `QuotientRelCompat` with respect to `‹Setoid S›`. -/
@[constructive_zf]
theorem QuotientRelCompat.of_isRelExtensional {S : Type*} [s : Setoid S] {α : SetRel S S}
    (h : IsRelExtensional α) : QuotientRelCompat s α :=
  fun _ _ _ _ hx hy ↦ ⟨fun hxy ↦ h hx hy hxy, fun hab ↦ h (s.symm' hx) (s.symm' hy) hab⟩

/-- Lemma `ch-msa-l2b`: `(Ap 6)` implies `(Ap 6')` on `Quotient ε` (without requiring unused
co-quasiorder assumptions on `α`). -/
@[constructive_zf]
theorem lemma_ch_msa_l2b {S : Type*} {ε : Setoid S}
    {apQ : SetRel (Quotient ε) (Quotient ε)} {α : SetRel S S}
    (h : DefinesApartnessOn ε apQ α) : QuotientRelCompat ε α := by
  intro x a y b hxa hyb
  rw [← h, ← h, Quotient.sound hxa, Quotient.sound hyb]

/-- Canonical constructive quotient relation on `Quotient ε` induced by a `QuotientRelCompat`
relation `α`. -/
@[expose]
def quotientApart {S : Type*} (ε : Setoid S) (α : SetRel S S)
    (h : QuotientRelCompat ε α) : SetRel (Quotient ε) (Quotient ε) :=
  {p | Quotient.lift₂ (s₁ := ε) (s₂ := ε) (fun x y ↦ (x, y) ∈ α)
    (fun _ _ _ _ hx hy ↦ propext (h hx hy)) p.1 p.2}

/-- Unfolding lemma for `quotientApart`. -/
@[constructive_zf]
theorem quotientApart_def {S : Type*} (ε : Setoid S) (α : SetRel S S)
    (h : QuotientRelCompat ε α) :
    quotientApart ε α h =
      {p | Quotient.lift₂ (s₁ := ε) (s₂ := ε) (fun x y ↦ (x, y) ∈ α)
        (fun _ _ _ _ hx hy ↦ propext (h hx hy)) p.1 p.2} := rfl

/-- Membership characterization for `quotientApart` on quotient representatives. -/
@[constructive_zf, simp, grind =]
theorem mem_quotientApart_mk {S : Type*} (ε : Setoid S) (α : SetRel S S)
    (h : QuotientRelCompat ε α) (x y : S) :
    (Quotient.mk ε x, Quotient.mk ε y) ∈ quotientApart ε α h ↔ (x, y) ∈ α := Iff.rfl

/-- `quotientApart ε α h` satisfies `DefinesApartnessOn ε _ α`. -/
@[constructive_zf]
theorem quotientApart_definesApartnessOn {S : Type*} (ε : Setoid S) (α : SetRel S S)
    (h : QuotientRelCompat ε α) : DefinesApartnessOn ε (quotientApart ε α h) α :=
  fun _ _ ↦ Iff.rfl

/-- Every irreflexive, symmetric, cotransitive `ε`-compatible relation induces an apartness on
`(Quotient ε, eqSetoid _)`. -/
@[constructive_zf]
theorem quotientApart_isApartness {S : Type*} (ε : Setoid S) (α : SetRel S S)
    (hirr : α.IsIrrefl) (hsym : α.IsSymm) (hcot : IsCotrans α)
    (h : QuotientRelCompat ε α) :
    @IsApartness (Quotient ε) (eqSetoid _) (quotientApart ε α h) := by
  let _ : Setoid (Quotient ε) := eqSetoid (Quotient ε)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hqq; obtain ⟨x, rfl⟩ := Quotient.exists_rep q; exact hirr.irrefl x hqq
  · intro q₁ q₂ hq; obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂; exact hsym.symm _ _ hq
  · intro q₁ q₂ q₃ hq; obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂; obtain ⟨z, rfl⟩ := Quotient.exists_rep q₃
    exact hcot (z := y) hq
  · intro q₁ q₂ q₃ hq heq; change q₂ = q₃ at heq; subst heq; exact hq

/-- A cotransitive relation disjoint from an equivalence `ε` is compatible with `ε`. -/
@[constructive_zf]
theorem quotientRelCompat_of_disjoint {S : Type*} {ε : Setoid S} {α : SetRel S S}
    (hcot : IsCotrans α) (hdisj : ∀ ⦃x y : S⦄, ε x y → (x, y) ∉ α) :
    QuotientRelCompat ε α := by
  have forward : ∀ ⦃x a y b : S⦄, ε x a → ε y b → (x, y) ∈ α → (a, b) ∈ α := by
    intro x a y b hxa hyb hxy
    rcases hcot (z := a) hxy with hxa' | hay
    · exact False.elim (hdisj hxa hxa')
    · rcases hcot (z := b) hay with hab | hby
      · exact hab
      · exact False.elim (hdisj (ε.symm' hyb) hby)
  intro x a y b hxa hyb
  exact ⟨forward hxa hyb, forward (ε.symm' hxa) (ε.symm' hyb)⟩

end QuotientApartness

section CoequivQuotient

variable {S : Type*} [Setoid S]

/-- The equivalence relation `(κᶜ : SetRel S S)` induced by a co-equivalence `κ`. -/
@[expose]
def coequivSetoid (ap : SetRel S S) [IsApartness ap] {κ : SetRel S S} (hκ : IsCoequiv ap κ) :
    Setoid S where
  r x y := (x, y) ∈ (κᶜ : SetRel S S)
  iseqv :=
    let hpre := (prop_ch_msa_senegcompl_iii hκ.1).1
    ⟨hpre.refl, fun hxy hyx ↦ hxy (hκ.2.symm _ _ hyx), fun hxy hyz ↦ hpre.trans _ _ _ hxy hyz⟩

/-- Unfolding lemma for `coequivSetoid`. -/
@[constructive_zf]
theorem coequivSetoid_def (ap : SetRel S S) [IsApartness ap] {κ : SetRel S S}
    (hκ : IsCoequiv ap κ) (x y : S) :
    (coequivSetoid ap hκ).r x y = ((x, y) ∈ (κᶜ : SetRel S S)) := rfl

/-- Membership characterization for `coequivSetoid`. -/
@[constructive_zf, simp]
theorem coequivSetoid_r_iff (ap : SetRel S S) [IsApartness ap] {κ : SetRel S S}
    (hκ : IsCoequiv ap κ) {x y : S} :
    (coequivSetoid ap hκ).r x y ↔ (x, y) ∉ κ := Iff.rfl

/-- Characterization of `coequivSetoid` via membership in `κᶜ`. -/
@[constructive_zf]
theorem coequivSetoid_r_iff_mem_compl (ap : SetRel S S) [IsApartness ap] {κ : SetRel S S}
    (hκ : IsCoequiv ap κ) {x y : S} :
    (coequivSetoid ap hκ).r x y ↔ (x, y) ∈ (κᶜ : SetRel S S) := Iff.rfl

/-- Equality of classes in `Quotient (coequivSetoid ap hκ)` is membership in `κᶜ`. -/
@[constructive_zf]
theorem coequivQuot_mk_eq_iff (ap : SetRel S S) [IsApartness ap] {κ : SetRel S S}
    (hκ : IsCoequiv ap κ) (a b : S) :
    Quotient.mk (coequivSetoid ap hκ) a = Quotient.mk (coequivSetoid ap hκ) b ↔
      (a, b) ∈ (κᶜ : SetRel S S) :=
  Quotient.eq

/-- Equality of classes in `Quotient (coequivSetoid ap hκ)` in terms of the apartness complement
`(a, b) ∈ apartCompl (prodApart ap ap) κ` (`(a, b) ⋈ κ`). -/
@[constructive_zf]
theorem coequivQuot_mk_eq_iff_apartCompl (ap : SetRel S S) [IsApartness ap] {κ : SetRel S S}
    (hκ : IsCoequiv ap κ) (a b : S) :
    Quotient.mk (coequivSetoid ap hκ) a = Quotient.mk (coequivSetoid ap hκ) b ↔
      (a, b) ∈ apartCompl (prodApart ap ap) κ := by
  rw [coequivQuot_mk_eq_iff, prop_ch_msa_senegcompl_ii hκ.1]

/-- Compatibility of `κ` with `coequivSetoid ap hκ`. -/
@[constructive_zf]
theorem coequivSetoid_compat (ap : SetRel S S) [IsApartness ap] {κ : SetRel S S}
    (hκ : IsCoequiv ap κ) :
    QuotientRelCompat (coequivSetoid ap hκ) κ :=
  quotientRelCompat_of_disjoint hκ.1.2 fun _ _ hxy hmem ↦ hxy hmem

/-- Canonical apartness relation on `Quotient (coequivSetoid ap hκ)` induced by `κ`. -/
@[expose]
def coequivQuotApart (ap : SetRel S S) [IsApartness ap] {κ : SetRel S S}
    (hκ : IsCoequiv ap κ) :
    SetRel (Quotient (coequivSetoid ap hκ)) (Quotient (coequivSetoid ap hκ)) :=
  quotientApart (coequivSetoid ap hκ) κ (coequivSetoid_compat ap hκ)

/-- Unfolding lemma for `coequivQuotApart`. -/
@[constructive_zf]
theorem coequivQuotApart_def (ap : SetRel S S) [IsApartness ap] {κ : SetRel S S}
    (hκ : IsCoequiv ap κ) :
    coequivQuotApart ap hκ =
      quotientApart (coequivSetoid ap hκ) κ (coequivSetoid_compat ap hκ) := rfl

/-- Membership characterization for `coequivQuotApart` on quotient representatives. -/
@[constructive_zf, simp, grind =]
theorem mem_coequivQuotApart_mk (ap : SetRel S S) [IsApartness ap] {κ : SetRel S S}
    (hκ : IsCoequiv ap κ) (x y : S) :
    (Quotient.mk (coequivSetoid ap hκ) x, Quotient.mk (coequivSetoid ap hκ) y) ∈
        coequivQuotApart ap hκ ↔ (x, y) ∈ κ := Iff.rfl

/-- `coequivQuotApart ap hκ` satisfies `DefinesApartnessOn (coequivSetoid ap hκ) _ κ`. -/
@[constructive_zf]
theorem coequivQuotApart_definesApartnessOn (ap : SetRel S S) [IsApartness ap] {κ : SetRel S S}
    (hκ : IsCoequiv ap κ) :
    DefinesApartnessOn (coequivSetoid ap hκ) (coequivQuotApart ap hκ) κ :=
  quotientApart_definesApartnessOn (coequivSetoid ap hκ) κ (coequivSetoid_compat ap hκ)

/-- `(κᶜ : SetRel S S)` is an equivalence relation for any co-equivalence `κ`. -/
@[constructive_zf]
theorem coequiv_compl_isEquiv (ap : SetRel S S) [IsApartness ap] {κ : SetRel S S}
    (hκ : IsCoequiv ap κ) :
    IsEquiv S (· ~[(κᶜ : SetRel S S)] ·) :=
  { refl := (coequivSetoid ap hκ).iseqv.refl
    symm := fun _ _ h ↦ (coequivSetoid ap hκ).iseqv.symm h
    trans := fun _ _ _ h₁ h₂ ↦ (coequivSetoid ap hκ).iseqv.trans h₁ h₂ }

omit [Setoid S] in
/-- A co-equivalence `κ` is associated with its complement `κᶜ` (`κ ⇷ κᶜ`). -/
@[constructive_zf]
theorem coequiv_isAssociated_compl {ap κ : SetRel S S} (hκ : IsCoequiv ap κ) :
    IsAssociated κ (κᶜ : SetRel S S) := by
  intro x y z hxy hyz
  rcases hκ.1.2 (z := z) hxy with hxz | hzy
  · exact hxz
  · exact False.elim (hyz (hκ.2.symm _ _ hzy))

/-- `(Quotient (coequivSetoid ap hκ), eqSetoid _, coequivQuotApart ap hκ)` is a set with
apartness. -/
@[constructive_zf]
theorem coequivQuotApart_isApartness (ap : SetRel S S) [IsApartness ap] {κ : SetRel S S}
    (hκ : IsCoequiv ap κ) :
    @IsApartness (Quotient (coequivSetoid ap hκ)) (eqSetoid _) (coequivQuotApart ap hκ) :=
  quotientApart_isApartness (coequivSetoid ap hκ) κ
    (isStronglyIrrefl_imp_irrefl hκ.1.1) hκ.2 hκ.1.2 (coequivSetoid_compat ap hκ)

/-- The canonical projection `Quotient.mk (coequivSetoid ap hκ)` is an se-surjection. -/
@[constructive_zf]
theorem coequivQuot_mk_isSESurj (ap : SetRel S S) [IsApartness ap] {κ : SetRel S S}
    (hκ : IsCoequiv ap κ) :
    @IsSESurj S (Quotient (coequivSetoid ap hκ)) _ (eqSetoid _) ap (coequivQuotApart ap hκ)
      (Quotient.mk (coequivSetoid ap hκ)) := by
  refine ⟨⟨fun _ _ hxy ↦ Quotient.sound (hκ.1.setoid_le_compl hxy),
    fun _ _ hxy ↦ hκ.1.1 hxy⟩, fun q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  exact ⟨x, rfl⟩

/-- Theorem `ch-msa-t-coe`: quotient set with apartness induced by a co-equivalence `κ`. -/
@[constructive_zf]
theorem thm_ch_msa_t_coe (ap : SetRel S S) [IsApartness ap] {κ : SetRel S S}
    (hκ : IsCoequiv ap κ) :
    (IsEquiv S (· ~[(κᶜ : SetRel S S)] ·) ∧ IsAssociated κ (κᶜ : SetRel S S)) ∧
      (@IsApartness (Quotient (coequivSetoid ap hκ)) (eqSetoid _) (coequivQuotApart ap hκ) ∧
        (∀ a b : S,
          Quotient.mk (coequivSetoid ap hκ) a = Quotient.mk (coequivSetoid ap hκ) b ↔
            (a, b) ∈ (κᶜ : SetRel S S)) ∧
        (∀ a b : S,
          (Quotient.mk (coequivSetoid ap hκ) a, Quotient.mk (coequivSetoid ap hκ) b) ∈
            coequivQuotApart ap hκ ↔ (a, b) ∈ κ)) ∧
      @IsSESurj S (Quotient (coequivSetoid ap hκ)) _ (eqSetoid _) ap (coequivQuotApart ap hκ)
        (Quotient.mk (coequivSetoid ap hκ)) :=
  ⟨⟨coequiv_compl_isEquiv ap hκ, coequiv_isAssociated_compl hκ⟩,
   ⟨coequivQuotApart_isApartness ap hκ, coequivQuot_mk_eq_iff ap hκ,
     fun a b ↦ mem_coequivQuotApart_mk ap hκ a b⟩,
   coequivQuot_mk_isSESurj ap hκ⟩

/-- Apartness-complement equality formulation of `thm_ch_msa_t_coe` (ii):
`⟦a⟧ = ⟦b⟧ ↔ (a, b) ∈ apartCompl (prodApart ap ap) κ`. -/
@[constructive_zf]
theorem thm_ch_msa_t_coe_apartCompl (ap : SetRel S S) [IsApartness ap]
    {κ : SetRel S S} (hκ : IsCoequiv ap κ) :
    (∀ a b : S,
      Quotient.mk (coequivSetoid ap hκ) a = Quotient.mk (coequivSetoid ap hκ) b ↔
        (a, b) ∈ apartCompl (prodApart ap ap) κ) ∧
      (∀ a b : S,
        (Quotient.mk (coequivSetoid ap hκ) a, Quotient.mk (coequivSetoid ap hκ) b) ∈
          coequivQuotApart ap hκ ↔ (a, b) ∈ κ) :=
  ⟨coequivQuot_mk_eq_iff_apartCompl ap hκ, fun a b ↦ mem_coequivQuotApart_mk ap hκ a b⟩

end CoequivQuotient

/-! ### Section 3.1.4 (cont.): Co-kernel, Setoid Quotients, and Isomorphism Theorems -/

section SetoidQuotient

variable {T : Type*} [sT : Setoid T]

/-- Canonical constructive apartness on `Quotient sT` induced by an apartness `apT` on
`(T, sT)`. -/
@[expose]
def setoidQuotApart (apT : SetRel T T) [IsApartness apT] :
    SetRel (Quotient sT) (Quotient sT) :=
  quotientApart sT apT fun _ _ _ _ hx hy ↦ IsApartness.congr hx hy

/-- Unfolding lemma for `setoidQuotApart`. -/
@[constructive_zf]
theorem setoidQuotApart_def (apT : SetRel T T) [IsApartness apT] :
    setoidQuotApart apT =
      quotientApart sT apT fun _ _ _ _ hx hy ↦ IsApartness.congr hx hy := rfl

/-- Membership characterization for `setoidQuotApart` on quotient representatives. -/
@[constructive_zf, simp, grind =]
theorem mem_setoidQuotApart_mk (apT : SetRel T T) [IsApartness apT] (x y : T) :
    (Quotient.mk sT x, Quotient.mk sT y) ∈ setoidQuotApart apT ↔ (x, y) ∈ apT := Iff.rfl

/-- `setoidQuotApart apT` satisfies `DefinesApartnessOn sT _ apT`. -/
@[constructive_zf]
theorem setoidQuotApart_definesApartnessOn (apT : SetRel T T) [IsApartness apT] :
    DefinesApartnessOn sT (setoidQuotApart apT) apT := fun _ _ ↦ Iff.rfl

/-- `(Quotient sT, eqSetoid _, setoidQuotApart apT)` is a set with apartness. -/
@[constructive_zf]
theorem setoidQuotApart_isApartness (apT : SetRel T T) [IsApartness apT] :
    @IsApartness (Quotient sT) (eqSetoid _) (setoidQuotApart apT) :=
  quotientApart_isApartness sT apT (IsApartness.isIrrefl apT) (IsApartness.isSymm apT)
    (fun _ _ _ h ↦ IsApartness.cotrans h) fun _ _ _ _ hx hy ↦ IsApartness.congr hx hy

/-- If `apT` is tight on `(T, sT)`, then `setoidQuotApart apT` is tight on
`(Quotient sT, eqSetoid _)`. -/
@[constructive_zf]
theorem setoidQuotApart_isTightApartness (apT : SetRel T T) [IsTightApartness apT] :
    @IsTightApartness (Quotient sT) (eqSetoid _) (setoidQuotApart apT) := by
  refine @IsTightApartness.mk (Quotient sT) (eqSetoid _) (setoidQuotApart apT)
    (setoidQuotApart_isApartness apT) ?_
  intro q₁ q₂ h
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  exact Quotient.sound (IsTightApartness.tight h)

/-- The canonical quotient projection `Quotient.mk sT : T → Quotient sT` is an apartness
bijection onto `(Quotient sT, eqSetoid _, setoidQuotApart apT)`. -/
@[constructive_zf]
theorem setoidQuot_mk_isApartBij (apT : SetRel T T) [IsApartness apT] :
    @IsApartBij T (Quotient sT) sT (eqSetoid _) apT (setoidQuotApart apT) (Quotient.mk sT) := by
  refine ⟨fun _ _ h ↦ h, ⟨fun _ _ h ↦ Quotient.sound h, fun _ _ h ↦ h⟩,
    fun _ _ h ↦ Quotient.exact h, fun q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  exact ⟨x, rfl⟩

end SetoidQuotient

section CokerAndFirstIso

/-- The co-kernel relation `coker f = {(x, y) | (f x, f y) ∈ apT}` induced by `f : S → T`. -/
@[expose]
def cokerRel {S T : Type*} (apT : SetRel T T) (f : S → T) : SetRel S S :=
  Prod.map f f ⁻¹' apT

/-- Unfolding lemma for `cokerRel`. -/
@[constructive_zf]
theorem cokerRel_def {S T : Type*} (apT : SetRel T T) (f : S → T) :
    cokerRel apT f = Prod.map f f ⁻¹' apT := rfl

/-- Membership characterization for `cokerRel`. -/
@[constructive_zf, simp, grind =]
theorem mem_cokerRel_iff {S T : Type*} {apT : SetRel T T} {f : S → T} {x y : S} :
    (x, y) ∈ cokerRel apT f ↔ (f x, f y) ∈ apT := Iff.rfl

/-- The setoid kernel `ker f` of `f : S → T` with respect to `[sT : Setoid T]`: `f x ≈ f y`. -/
@[expose]
def setoidKer {S T : Type*} [sT : Setoid T] (f : S → T) : Setoid S where
  r x y := f x ≈ f y
  iseqv := ⟨fun _ ↦ Setoid.refl _, fun h ↦ Setoid.symm h, fun h₁ h₂ ↦ Setoid.trans h₁ h₂⟩

/-- Unfolding lemma for `setoidKer`. -/
@[constructive_zf]
theorem setoidKer_def {S T : Type*} [sT : Setoid T] (f : S → T) (x y : S) :
    (setoidKer f).r x y = (f x ≈ f y) := rfl

/-- Equivalence characterization for `setoidKer`. -/
@[constructive_zf, simp]
theorem setoidKer_r_iff {S T : Type*} [sT : Setoid T] {f : S → T} {x y : S} :
    (setoidKer f).r x y ↔ f x ≈ f y := Iff.rfl

section CokerHelpers

variable {S T : Type*} [sT : Setoid T]

/-- Canonical quotient apartness on `Quotient (setoidKer f)` induced by `cokerRel apT f`. -/
@[expose]
def cokerQuotApart (apT : SetRel T T) [IsApartness apT] (f : S → T) :
    SetRel (Quotient (setoidKer f)) (Quotient (setoidKer f)) :=
  quotientApart (setoidKer f) (cokerRel apT f)
    fun _ _ _ _ hx hy ↦ IsApartness.congr (ap := apT) hx hy

/-- Unfolding lemma for `cokerQuotApart`. -/
@[constructive_zf]
theorem cokerQuotApart_def (apT : SetRel T T) [IsApartness apT] (f : S → T) :
    cokerQuotApart apT f =
      quotientApart (setoidKer f) (cokerRel apT f)
        fun _ _ _ _ hx hy ↦ IsApartness.congr (ap := apT) hx hy := rfl

/-- Membership characterization for `cokerQuotApart` on quotient representatives. -/
@[constructive_zf, simp, grind =]
theorem mem_cokerQuotApart_mk (apT : SetRel T T) [IsApartness apT] (f : S → T) (x y : S) :
    (Quotient.mk (setoidKer f) x, Quotient.mk (setoidKer f) y) ∈ cokerQuotApart apT f ↔
      (f x, f y) ∈ apT := Iff.rfl

/-- `cokerQuotApart apT f` satisfies `DefinesApartnessOn (setoidKer f) _ (cokerRel apT f)`. -/
@[constructive_zf]
theorem cokerQuotApart_definesApartnessOn (apT : SetRel T T) [IsApartness apT] (f : S → T) :
    DefinesApartnessOn (setoidKer f) (cokerQuotApart apT f) (cokerRel apT f) :=
  fun _ _ ↦ Iff.rfl

/-- `(Quotient (setoidKer f), eqSetoid _, cokerQuotApart apT f)` is a set with apartness. -/
@[constructive_zf]
theorem cokerQuotApart_isApartness (apT : SetRel T T) [IsApartness apT] (f : S → T) :
    @IsApartness (Quotient (setoidKer f)) (eqSetoid _) (cokerQuotApart apT f) :=
  quotientApart_isApartness (setoidKer f) (cokerRel apT f)
    ⟨fun x hxx ↦ IsApartness.irrefl (ap := apT) (f x) hxx⟩
    ⟨fun _ _ hxy ↦ IsApartness.symm (ap := apT) hxy⟩
    (fun _ _ _ h ↦ IsApartness.cotrans (ap := apT) h)
    fun _ _ _ _ hx hy ↦ IsApartness.congr (ap := apT) hx hy

/-- Constructive quotient lift `Quotient (setoidKer f) → Quotient sT` factoring
`Quotient.mk sT ∘ f` without requiring choice on `T`. -/
@[expose]
def cmrth2Lift (f : S → T) : Quotient (setoidKer f) → Quotient sT :=
  Quotient.lift (s := setoidKer f) (fun x ↦ Quotient.mk sT (f x)) fun _ _ h ↦ Quotient.sound h

/-- Unfolding lemma for `cmrth2Lift`. -/
@[constructive_zf]
theorem cmrth2Lift_def (f : S → T) :
    cmrth2Lift f =
      Quotient.lift (s := setoidKer f) (fun x ↦ Quotient.mk sT (f x))
        fun _ _ h ↦ Quotient.sound h := rfl

/-- Evaluation of `cmrth2Lift` on quotient classes. -/
@[constructive_zf, simp]
theorem cmrth2Lift_mk (f : S → T) (x : S) :
    cmrth2Lift f (Quotient.mk (setoidKer f) x) = Quotient.mk sT (f x) := rfl

/-- `cmrth2Lift` factors `Quotient.mk sT ∘ f` through `Quotient.mk (setoidKer f)`. -/
@[constructive_zf]
theorem cmrth2Lift_comp_mk (f : S → T) :
    cmrth2Lift f ∘ Quotient.mk (setoidKer f) = Quotient.mk sT ∘ f := rfl

/-- Uniqueness of `cmrth2Lift`. -/
@[constructive_zf]
theorem cmrth2Lift_unique (f : S → T) (ψ : Quotient (setoidKer f) → Quotient sT)
    (hψ : ψ ∘ Quotient.mk (setoidKer f) = Quotient.mk sT ∘ f) :
    ψ = cmrth2Lift f := by
  funext q; obtain ⟨x, rfl⟩ := Quotient.exists_rep q; exact congr_fun hψ x

/-- `cokerRel apT f` is associated with the kernel relation `{p | f p.1 ≈ f p.2}`. -/
@[constructive_zf]
theorem cokerRel_isAssociated_ker (apT : SetRel T T) [IsApartness apT] (f : S → T) :
    IsAssociated (cokerRel apT f) {p | f p.1 ≈ f p.2} :=
  fun _ _ _ hxy hyz ↦ IsApartness.ext_right (ap := apT) hxy hyz

/-- The kernel relation `{p | f p.1 ≈ f p.2}` is contained in `(cokerRel apT f)ᶜ`. -/
@[constructive_zf]
theorem ker_subset_cokerRel_compl (apT : SetRel T T) [IsApartness apT] (f : S → T) :
    {p : S × S | f p.1 ≈ f p.2} ⊆ (cokerRel apT f)ᶜ :=
  fun _ hxy hmem ↦ IsApartness.ne (mem_cokerRel_iff.mp hmem) hxy

/-- `cmrth2Lift f` is a-injective from `cokerQuotApart apT f` to `setoidQuotApart apT`. -/
@[constructive_zf]
theorem cmrth2Lift_isAInjective (apT : SetRel T T) [IsApartness apT] (f : S → T) :
    @IsAInjective (Quotient (setoidKer f)) (Quotient sT)
      (cokerQuotApart apT f) (setoidQuotApart apT) (cmrth2Lift f) := by
  intro q₁ q₂ hq
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂; exact hq

/-- `cmrth2Lift f` is an se-injection from `cokerQuotApart apT f` to `setoidQuotApart apT`. -/
@[constructive_zf]
theorem cmrth2Lift_isSEInj (apT : SetRel T T) [IsApartness apT] (f : S → T) :
    @IsSEInj (Quotient (setoidKer f)) (Quotient sT) (eqSetoid _) (eqSetoid _)
      (cokerQuotApart apT f) (setoidQuotApart apT) (cmrth2Lift f) := by
  refine ⟨⟨fun _ _ h ↦ congrArg (cmrth2Lift f) h, fun q₁ q₂ hq ↦ ?_⟩, fun q₁ q₂ hq ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂; exact hq
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
    change Quotient.mk sT (f x) = Quotient.mk sT (f y) at hq
    exact Quotient.sound (Quotient.exact (s := sT) hq)

/-- If `f` is setoid-surjective, `cmrth2Lift f` is an apartness bijection. -/
@[constructive_zf]
theorem cmrth2Lift_isApartBij (apT : SetRel T T) [IsApartness apT] {f : S → T}
    (hsurj : IsSetoidSurj f) :
    @IsApartBij (Quotient (setoidKer f)) (Quotient sT) (eqSetoid _) (eqSetoid _)
      (cokerQuotApart apT f) (setoidQuotApart apT) (cmrth2Lift f) := by
  refine ⟨cmrth2Lift_isAInjective apT f, (cmrth2Lift_isSEInj apT f).1,
    (cmrth2Lift_isSEInj apT f).2, fun q ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  obtain ⟨x, hx⟩ := hsurj y
  exact ⟨Quotient.mk (setoidKer f) x, Quotient.sound hx⟩

end CokerHelpers

/-- Direct quotient lift `Quotient (setoidKer f) → T` when `[Setoid T]` is `eqSetoid T`. -/
@[expose]
def cmrth2LiftEq {S T : Type*} (f : S → T) :
    Quotient (setoidKer (sT := eqSetoid T) f) → T :=
  Quotient.lift (s := setoidKer (sT := eqSetoid T) f) f fun _ _ h ↦ h

/-- Unfolding lemma for `cmrth2LiftEq`. -/
@[constructive_zf]
theorem cmrth2LiftEq_def {S T : Type*} (f : S → T) :
    cmrth2LiftEq f =
      Quotient.lift (s := setoidKer (sT := eqSetoid T) f) f fun _ _ h ↦ h := rfl

/-- Evaluation of `cmrth2LiftEq` on quotient classes. -/
@[constructive_zf, simp]
theorem cmrth2LiftEq_mk {S T : Type*} (f : S → T) (x : S) :
    cmrth2LiftEq f (Quotient.mk (setoidKer (sT := eqSetoid T) f) x) = f x := rfl

/-- `cmrth2LiftEq` factors `f` directly through `Quotient.mk (setoidKer f)`. -/
@[constructive_zf]
theorem cmrth2LiftEq_comp_mk {S T : Type*} (f : S → T) :
    cmrth2LiftEq f ∘ Quotient.mk (setoidKer (sT := eqSetoid T) f) = f := rfl

/-- Uniqueness of `cmrth2LiftEq`. -/
@[constructive_zf]
theorem cmrth2LiftEq_unique {S T : Type*} (f : S → T)
    (ψ : Quotient (setoidKer (sT := eqSetoid T) f) → T)
    (hψ : ψ ∘ Quotient.mk (setoidKer (sT := eqSetoid T) f) = f) :
    ψ = cmrth2LiftEq f := by
  funext q; obtain ⟨x, rfl⟩ := Quotient.exists_rep q; exact congr_fun hψ x

/-- `cokerRel apT f` is a co-equivalence on `S` when `f` is an se-mapping. -/
@[constructive_zf]
theorem cokerRel_isCoequiv {S T : Type*} [Setoid S] [Setoid T]
    {apS : SetRel S S} {apT : SetRel T T} {f : S → T} (hf : IsSEMap apS apT f)
    [IsApartness apT] : IsCoequiv apS (cokerRel apT f) :=
  ⟨⟨fun _ h ↦ hf.2 h, fun _ _ _ h ↦ IsApartness.cotrans (ap := apT) h⟩,
   ⟨fun _ _ h ↦ IsApartness.symm (ap := apT) h⟩⟩

/-- The quotient projection onto `Quotient (setoidKer f)` is an se-surjection when `f` is an
se-mapping. -/
@[constructive_zf]
theorem setoidKer_mk_isSESurj {S T : Type*} [Setoid S] [Setoid T]
    {apS : SetRel S S} (apT : SetRel T T) [IsApartness apT]
    {f : S → T} (hf : IsSEMap apS apT f) :
    @IsSESurj S (Quotient (setoidKer f)) _ (eqSetoid _) apS (cokerQuotApart apT f)
      (Quotient.mk (setoidKer f)) := by
  refine ⟨⟨fun _ _ hxy ↦ Quotient.sound (hf.1 hxy), fun _ _ hxy ↦ hf.2 hxy⟩, fun q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q; exact ⟨x, rfl⟩

/-- `cmrth2LiftEq f` is a-injective into `(T, apT)`. -/
@[constructive_zf]
theorem cmrth2LiftEq_isAInjective {S T : Type*} (apT : SetRel T T)
    (ht : @IsApartness T (eqSetoid T) apT) (f : S → T) :
    @IsAInjective (Quotient (setoidKer (sT := eqSetoid T) f)) T
      (@cokerQuotApart S T (eqSetoid T) apT ht f) apT (cmrth2LiftEq f) := by
  intro q₁ q₂ hq
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂; exact hq

/-- `cmrth2LiftEq f` is an se-injection into `(T, eqSetoid T, apT)`. -/
@[constructive_zf]
theorem cmrth2LiftEq_isSEInj {S T : Type*} (apT : SetRel T T)
    (ht : @IsApartness T (eqSetoid T) apT) (f : S → T) :
    @IsSEInj (Quotient (setoidKer (sT := eqSetoid T) f)) T (eqSetoid _) (eqSetoid T)
      (@cokerQuotApart S T (eqSetoid T) apT ht f) apT (cmrth2LiftEq f) := by
  refine ⟨⟨fun _ _ h ↦ congrArg (cmrth2LiftEq f) h, fun q₁ q₂ hq ↦ ?_⟩, fun q₁ q₂ hq ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂; exact hq
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
    change f x = f y at hq; exact Quotient.sound hq

/-- If `f : S → T` is surjective, `cmrth2LiftEq f` is an apartness bijection onto
`(T, eqSetoid T, apT)`. -/
@[constructive_zf]
theorem cmrth2LiftEq_isApartBij {S T : Type*} (apT : SetRel T T)
    (ht : @IsApartness T (eqSetoid T) apT) {f : S → T} (hsurj : Function.Surjective f) :
    @IsApartBij (Quotient (setoidKer (sT := eqSetoid T) f)) T (eqSetoid _) (eqSetoid T)
      (@cokerQuotApart S T (eqSetoid T) apT ht f) apT (cmrth2LiftEq f) := by
  refine ⟨cmrth2LiftEq_isAInjective apT ht f, (cmrth2LiftEq_isSEInj apT ht f).1,
    (cmrth2LiftEq_isSEInj apT ht f).2, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y; exact ⟨Quotient.mk (setoidKer (sT := eqSetoid T) f) x, rfl⟩

/-- Theorem `ch-msa-cmrth2` (First Apartness Isomorphism Theorem for sets with apartness). -/
@[constructive_zf]
theorem thm_ch_msa_cmrth2 {S T : Type*} [Setoid S] [sT : Setoid T]
    {apS : SetRel S S} (apT : SetRel T T) [IsApartness apT]
    {f : S → T} (hf : IsSEMap apS apT f) :
    IsCoequiv apS (cokerRel apT f) ∧
      (IsAssociated (cokerRel apT f) {p | f p.1 ≈ f p.2} ∧
        {p : S × S | f p.1 ≈ f p.2} ⊆ (cokerRel apT f)ᶜ) ∧
      (DefinesApartnessOn (setoidKer f) (cokerQuotApart apT f) (cokerRel apT f) ∧
        @IsApartness (Quotient (setoidKer f)) (eqSetoid _) (cokerQuotApart apT f)) ∧
      (@IsAInjective (Quotient (setoidKer f)) (Quotient sT)
          (cokerQuotApart apT f) (setoidQuotApart apT) (cmrth2Lift f) ∧
        @IsSEInj (Quotient (setoidKer f)) (Quotient sT) (eqSetoid _) (eqSetoid _)
          (cokerQuotApart apT f) (setoidQuotApart apT) (cmrth2Lift f) ∧
        cmrth2Lift f ∘ Quotient.mk (setoidKer f) = Quotient.mk sT ∘ f ∧
        @IsSESurj S (Quotient (setoidKer f)) _ (eqSetoid _) apS (cokerQuotApart apT f)
          (Quotient.mk (setoidKer f))) ∧
      (IsSetoidSurj f →
        @IsApartBij (Quotient (setoidKer f)) (Quotient sT) (eqSetoid _) (eqSetoid _)
          (cokerQuotApart apT f) (setoidQuotApart apT) (cmrth2Lift f)) :=
  ⟨cokerRel_isCoequiv hf, ⟨cokerRel_isAssociated_ker apT f, ker_subset_cokerRel_compl apT f⟩,
   ⟨cokerQuotApart_definesApartnessOn apT f, cokerQuotApart_isApartness apT f⟩,
   ⟨cmrth2Lift_isAInjective apT f, cmrth2Lift_isSEInj apT f,
     cmrth2Lift_comp_mk f, setoidKer_mk_isSESurj apT hf⟩,
   fun hsurj ↦ cmrth2Lift_isApartBij apT hsurj⟩

/-- Specialization of Theorem `ch-msa-cmrth2` to `(T, eqSetoid T)` using `cmrth2LiftEq`. -/
@[constructive_zf]
theorem thm_ch_msa_cmrth2_eq {S T : Type*} [Setoid S]
    {apS : SetRel S S} {apT : SetRel T T}
    (ht : @IsApartness T (eqSetoid T) apT) {f : S → T}
    (hf : @IsSEMap S T _ (eqSetoid T) apS apT f) :
    (@IsAInjective (Quotient (setoidKer (sT := eqSetoid T) f)) T
        (@cokerQuotApart S T (eqSetoid T) apT ht f) apT (cmrth2LiftEq f) ∧
      @IsSEInj (Quotient (setoidKer (sT := eqSetoid T) f)) T (eqSetoid _) (eqSetoid T)
        (@cokerQuotApart S T (eqSetoid T) apT ht f) apT (cmrth2LiftEq f) ∧
      cmrth2LiftEq f ∘ Quotient.mk (setoidKer (sT := eqSetoid T) f) = f ∧
      @IsSESurj S (Quotient (setoidKer (sT := eqSetoid T) f)) _ (eqSetoid _) apS
        (@cokerQuotApart S T (eqSetoid T) apT ht f)
        (Quotient.mk (setoidKer (sT := eqSetoid T) f))) ∧
      (Function.Surjective f →
        @IsApartBij (Quotient (setoidKer (sT := eqSetoid T) f)) T (eqSetoid _) (eqSetoid T)
          (@cokerQuotApart S T (eqSetoid T) apT ht f) apT (cmrth2LiftEq f)) :=
  ⟨⟨cmrth2LiftEq_isAInjective apT ht f, cmrth2LiftEq_isSEInj apT ht f,
     cmrth2LiftEq_comp_mk f, @setoidKer_mk_isSESurj S T _ (eqSetoid T) apS apT ht f hf⟩,
   fun hsurj ↦ cmrth2LiftEq_isApartBij apT ht hsurj⟩

end CokerAndFirstIso

section BHMAndSecondIso

/-- Canonical quotient apartness on `Quotient ε` induced by a cotransitive relation `κ` disjoint
from `ε`. -/
@[expose]
def bhmApart {S : Type*} (ε : Setoid S) (κ : SetRel S S) (hcot : IsCotrans κ)
    (hdisj : ∀ ⦃x y : S⦄, ε x y → (x, y) ∉ κ) : SetRel (Quotient ε) (Quotient ε) :=
  quotientApart ε κ (quotientRelCompat_of_disjoint hcot hdisj)

/-- Unfolding lemma for `bhmApart`. -/
@[constructive_zf]
theorem bhmApart_def {S : Type*} (ε : Setoid S) (κ : SetRel S S) (hcot : IsCotrans κ)
    (hdisj : ∀ ⦃x y : S⦄, ε x y → (x, y) ∉ κ) :
    bhmApart ε κ hcot hdisj = quotientApart ε κ (quotientRelCompat_of_disjoint hcot hdisj) := rfl

/-- Membership characterization for `bhmApart` on quotient representatives. -/
@[constructive_zf, simp, grind =]
theorem mem_bhmApart_mk {S : Type*} (ε : Setoid S) (κ : SetRel S S) (hcot : IsCotrans κ)
    (hdisj : ∀ ⦃x y : S⦄, ε x y → (x, y) ∉ κ) (x y : S) :
    (Quotient.mk ε x, Quotient.mk ε y) ∈ bhmApart ε κ hcot hdisj ↔ (x, y) ∈ κ := Iff.rfl

/-- `bhmApart ε κ hcot hdisj` satisfies `DefinesApartnessOn ε _ κ`. -/
@[constructive_zf]
theorem bhmApart_definesApartnessOn {S : Type*} (ε : Setoid S) (κ : SetRel S S)
    (hcot : IsCotrans κ) (hdisj : ∀ ⦃x y : S⦄, ε x y → (x, y) ∉ κ) :
    DefinesApartnessOn ε (bhmApart ε κ hcot hdisj) κ :=
  fun _ _ ↦ Iff.rfl

/-- `(Quotient ε, eqSetoid _, bhmApart ε κ hcot hdisj)` is a set with apartness when `κ` is
symmetric. -/
@[constructive_zf]
theorem bhmApart_isApartness {S : Type*} (ε : Setoid S) (κ : SetRel S S)
    (hsym : κ.IsSymm) (hcot : IsCotrans κ) (hdisj : ∀ ⦃x y : S⦄, ε x y → (x, y) ∉ κ) :
    @IsApartness (Quotient ε) (eqSetoid _) (bhmApart ε κ hcot hdisj) :=
  quotientApart_isApartness ε κ ⟨fun x hxx ↦ hdisj (ε.refl' x) hxx⟩ hsym hcot
    (quotientRelCompat_of_disjoint hcot hdisj)

/-- Theorem `ch-msa-BHM-1` (i): a co-equivalence `κ` defines an apartness on `Quotient ε` if and
only if `ε` and `κ` are disjoint. -/
@[constructive_zf]
theorem thm_ch_msa_BHM_1_i {S : Type*} [sS : Setoid S] (ap : SetRel S S) [hAp : IsApartness ap]
    (ε : Setoid S) {κ : SetRel S S} (hκ : IsCoequiv ap κ) :
    (∃ apQ : SetRel (Quotient ε) (Quotient ε),
      DefinesApartnessOn ε apQ κ ∧ @IsApartness (Quotient ε) (eqSetoid _) apQ) ↔
      ∀ ⦃x y : S⦄, ε x y → (x, y) ∉ κ := by
  constructor
  · rintro ⟨apQ, hdef, _⟩ x y hxy hmem
    have hcompat : QuotientRelCompat ε κ := lemma_ch_msa_l2b hdef
    have hyy : (y, y) ∈ κ := (hcompat hxy (ε.refl' y)).mp hmem
    exact (@isStronglyIrrefl_imp_irrefl S sS ap κ hκ.1.1 hAp).irrefl y hyy
  · intro hdisj
    exact ⟨bhmApart ε κ hκ.1.2 hdisj, bhmApart_definesApartnessOn ε κ hκ.1.2 hdisj,
      bhmApart_isApartness ε κ hκ.2 hκ.1.2 hdisj⟩

/-- Theorem `ch-msa-BHM-1` (ii): when `≈` refines `ε` and `ε` is disjoint from `κ`, the quotient
map `Quotient.mk ε` is an se-surjection onto
`(Quotient ε, eqSetoid _, bhmApart ε κ hκ.1.2 hdisj)`. -/
@[constructive_zf]
theorem thm_ch_msa_BHM_1_ii {S : Type*} [sS : Setoid S] {ap : SetRel S S}
    (ε : Setoid S) {κ : SetRel S S} (hκ : IsCoequiv ap κ)
    (hSub : ∀ ⦃x y : S⦄, sS.r x y → ε.r x y) (hdisj : ∀ ⦃x y : S⦄, ε x y → (x, y) ∉ κ) :
    @IsSESurj S (Quotient ε) sS (eqSetoid _) ap (bhmApart ε κ hκ.1.2 hdisj)
      (Quotient.mk ε) := by
  refine ⟨⟨fun _ _ hxy ↦ Quotient.sound (hSub hxy), fun _ _ hxy ↦ hκ.1.1 hxy⟩, fun q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q; exact ⟨x, rfl⟩

/-- Theorem `ch-msa-BHM-1`: characterization of quotient apartness on `Quotient ε` and strong
extensionality of the quotient projection under `∀ ⦃x y : S⦄, x ≈ y → ε x y`. -/
@[constructive_zf]
theorem thm_ch_msa_BHM_1 {S : Type*} [sS : Setoid S] (ap : SetRel S S) [hAp : IsApartness ap]
    (ε : Setoid S) {κ : SetRel S S} (hκ : IsCoequiv ap κ)
    (hSub : ∀ ⦃x y : S⦄, sS.r x y → ε.r x y) :
    ((∃ apQ : SetRel (Quotient ε) (Quotient ε),
      DefinesApartnessOn ε apQ κ ∧ @IsApartness (Quotient ε) (eqSetoid _) apQ) ↔
      ∀ ⦃x y : S⦄, ε x y → (x, y) ∉ κ) ∧
    (∀ hdisj : ∀ ⦃x y : S⦄, ε x y → (x, y) ∉ κ,
      @IsSESurj S (Quotient ε) sS (eqSetoid _) ap (bhmApart ε κ hκ.1.2 hdisj)
        (Quotient.mk ε)) :=
  ⟨@thm_ch_msa_BHM_1_i S sS ap hAp ε κ hκ,
   fun hdisj ↦ thm_ch_msa_BHM_1_ii (sS := sS) ε hκ hSub hdisj⟩

/-- For a `Setoid` `ε` on `(S, sS)`, `@IsRelExtensional S sS {p | ε.r p.1 p.2}` holds if and
only if `sS.r x y → ε.r x y` for all `x, y : S`. -/
@[constructive_zf]
theorem setoid_le_iff_isRelExtensional {S : Type*} [sS : Setoid S] (ε : Setoid S) :
    @IsRelExtensional S sS {p : S × S | ε.r p.1 p.2} ↔ ∀ ⦃x y : S⦄, sS.r x y → ε.r x y := by
  refine ⟨fun h x y hxy ↦ h (sS.refl' x) hxy (ε.refl' x), fun h x x' y y' hx hy hxy ↦ ?_⟩
  exact ε.trans' (ε.symm' (h hx)) (ε.trans' hxy (h hy))

/-- Specialization of `thm_ch_msa_BHM_1` to discrete Bishop equality `eqSetoid S`, where
`eqSetoid S ≤ ε` holds automatically by reflexivity. -/
@[constructive_zf]
theorem thm_ch_msa_BHM_1_eq {S : Type*} (ap : SetRel S S)
    (hAp : @IsApartness S (eqSetoid S) ap) (ε : Setoid S) {κ : SetRel S S}
    (hκ : IsCoequiv ap κ) :
    ((∃ apQ : SetRel (Quotient ε) (Quotient ε),
      DefinesApartnessOn ε apQ κ ∧ @IsApartness (Quotient ε) (eqSetoid _) apQ) ↔
      ∀ ⦃x y : S⦄, ε x y → (x, y) ∉ κ) ∧
    (∀ hdisj : ∀ ⦃x y : S⦄, ε x y → (x, y) ∉ κ,
      @IsSESurj S (Quotient ε) (eqSetoid S) (eqSetoid _) ap (bhmApart ε κ hκ.1.2 hdisj)
        (Quotient.mk ε)) :=
  @thm_ch_msa_BHM_1 S (eqSetoid S) ap hAp ε κ hκ fun _ _ hxy ↦ hxy ▸ ε.refl' _

section BasicFactorHelpers

variable {S T : Type*} [sT : Setoid T]

/-- Constructive quotient lift `Quotient (setoidKer f) → Quotient sT` for the Second
Apartness Isomorphism Theorem. -/
@[expose]
def basicfactorLift (f : S → T) : Quotient (setoidKer f) → Quotient sT :=
  Quotient.lift (s := setoidKer f) (fun x ↦ Quotient.mk sT (f x)) fun _ _ h ↦ Quotient.sound h

/-- Unfolding lemma for `basicfactorLift`. -/
@[constructive_zf]
theorem basicfactorLift_def (f : S → T) :
    basicfactorLift f =
      Quotient.lift (s := setoidKer f) (fun x ↦ Quotient.mk sT (f x))
        fun _ _ h ↦ Quotient.sound h := rfl

/-- Evaluation of `basicfactorLift` on quotient classes. -/
@[constructive_zf, simp]
theorem basicfactorLift_mk (f : S → T) (x : S) :
    basicfactorLift f (Quotient.mk (setoidKer f) x) = Quotient.mk sT (f x) := rfl

/-- `basicfactorLift f` factors `Quotient.mk sT ∘ f` through `Quotient.mk (setoidKer f)`. -/
@[constructive_zf]
theorem basicfactorLift_comp_mk (f : S → T) :
    basicfactorLift f ∘ Quotient.mk (setoidKer f) = Quotient.mk sT ∘ f := rfl

/-- `basicfactorLift f` is setoid-injective. -/
@[constructive_zf]
theorem basicfactorLift_isSetoidInj (f : S → T) :
    @IsSetoidInj (Quotient (setoidKer f)) (Quotient sT) (eqSetoid _) (eqSetoid _)
      (basicfactorLift f) := by
  intro q₁ q₂ hq
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  change Quotient.mk sT (f x) = Quotient.mk sT (f y) at hq
  exact Quotient.sound (Quotient.exact (s := sT) hq)

/-- `basicfactorLift f` is an se-mapping from `bhmApart (setoidKer f) κ hcot hdisj` to
`setoidQuotApart apT` if and only if `cokerRel apT f ⊆ κ`. -/
@[constructive_zf]
theorem basicfactorLift_isSEMap_iff (apT : SetRel T T) [IsApartness apT] (f : S → T)
    (κ : SetRel S S) (hcot : IsCotrans κ) (hdisj : ∀ ⦃x y : S⦄, f x ≈ f y → (x, y) ∉ κ) :
    @IsSEMap (Quotient (setoidKer f)) (Quotient sT) (eqSetoid _) (eqSetoid _)
      (bhmApart (setoidKer f) κ hcot hdisj) (setoidQuotApart apT) (basicfactorLift f) ↔
      cokerRel apT f ⊆ κ := by
  constructor
  · rintro hse ⟨x, y⟩ hxy
    exact hse.2 (x := Quotient.mk (setoidKer f) x) (y := Quotient.mk (setoidKer f) y) hxy
  · intro hsub
    refine ⟨fun _ _ h ↦ congrArg (basicfactorLift f) h, fun q₁ q₂ hq ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
    exact hsub hq

/-- `basicfactorLift f` is a-injective from `bhmApart (setoidKer f) κ hcot hdisj` to
`setoidQuotApart apT` if and only if `κ ⊆ cokerRel apT f`. -/
@[constructive_zf]
theorem basicfactorLift_isAInjective_iff (apT : SetRel T T) [IsApartness apT] (f : S → T)
    (κ : SetRel S S) (hcot : IsCotrans κ) (hdisj : ∀ ⦃x y : S⦄, f x ≈ f y → (x, y) ∉ κ) :
    @IsAInjective (Quotient (setoidKer f)) (Quotient sT)
      (bhmApart (setoidKer f) κ hcot hdisj) (setoidQuotApart apT) (basicfactorLift f) ↔
      κ ⊆ cokerRel apT f := by
  constructor
  · rintro hainj ⟨x, y⟩ hxy
    exact hainj (x := Quotient.mk (setoidKer f) x) (y := Quotient.mk (setoidKer f) y) hxy
  · intro hsub q₁ q₂ hq
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
    exact hsub hq

end BasicFactorHelpers

/-- Direct quotient lift `Quotient (setoidKer f) → T` when `[Setoid T]` is `eqSetoid T`. -/
@[expose]
def basicfactorLiftEq {S T : Type*} (f : S → T) :
    Quotient (setoidKer (sT := eqSetoid T) f) → T :=
  Quotient.lift (s := setoidKer (sT := eqSetoid T) f) f fun _ _ h ↦ h

/-- Unfolding lemma for `basicfactorLiftEq`. -/
@[constructive_zf]
theorem basicfactorLiftEq_def {S T : Type*} (f : S → T) :
    basicfactorLiftEq f =
      Quotient.lift (s := setoidKer (sT := eqSetoid T) f) f fun _ _ h ↦ h := rfl

/-- Evaluation of `basicfactorLiftEq` on quotient classes. -/
@[constructive_zf, simp]
theorem basicfactorLiftEq_mk {S T : Type*} (f : S → T) (x : S) :
    basicfactorLiftEq f (Quotient.mk (setoidKer (sT := eqSetoid T) f) x) = f x := rfl

/-- `basicfactorLiftEq f` factors `f` directly through `Quotient.mk (setoidKer f)`. -/
@[constructive_zf]
theorem basicfactorLiftEq_comp_mk {S T : Type*} (f : S → T) :
    basicfactorLiftEq f ∘ Quotient.mk (setoidKer (sT := eqSetoid T) f) = f := rfl

/-- `basicfactorLiftEq f` is setoid-injective into `(T, eqSetoid T)`. -/
@[constructive_zf]
theorem basicfactorLiftEq_isSetoidInj {S T : Type*} (f : S → T) :
    @IsSetoidInj (Quotient (setoidKer (sT := eqSetoid T) f)) T (eqSetoid _) (eqSetoid T)
      (basicfactorLiftEq f) := by
  intro q₁ q₂ hq
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  change f x = f y at hq; exact Quotient.sound hq

/-- Repaired Theorem `ch-msa-basicfactor` (Second Apartness Isomorphism Theorem for sets with
apartness): repairs `(iii)` to `IsSetoidInj` and factorization. -/
@[constructive_zf]
theorem thm_ch_msa_basicfactor_repaired {S T : Type*} [sS : Setoid S] [sT : Setoid T]
    {apS : SetRel S S} (apT : SetRel T T) [IsApartness apT]
    {f : S → T} (hf : IsExtMap f) {κ : SetRel S S} (hκ : IsCoequiv apS κ)
    (hdisj : ∀ ⦃x y : S⦄, f x ≈ f y → (x, y) ∉ κ) :
    (DefinesApartnessOn (setoidKer f) (bhmApart (setoidKer f) κ hκ.1.2 hdisj) κ ∧
        @IsApartness (Quotient (setoidKer f)) (eqSetoid _)
          (bhmApart (setoidKer f) κ hκ.1.2 hdisj)) ∧
      @IsSESurj S (Quotient (setoidKer f)) sS (eqSetoid _) apS
        (bhmApart (setoidKer f) κ hκ.1.2 hdisj) (Quotient.mk (setoidKer f)) ∧
      (@IsSetoidInj (Quotient (setoidKer f)) (Quotient sT) (eqSetoid _) (eqSetoid _)
          (basicfactorLift f) ∧
        basicfactorLift f ∘ Quotient.mk (setoidKer f) = Quotient.mk sT ∘ f) ∧
      (@IsSEMap (Quotient (setoidKer f)) (Quotient sT) (eqSetoid _) (eqSetoid _)
          (bhmApart (setoidKer f) κ hκ.1.2 hdisj) (setoidQuotApart apT) (basicfactorLift f) ↔
        cokerRel apT f ⊆ κ) ∧
      (@IsAInjective (Quotient (setoidKer f)) (Quotient sT)
          (bhmApart (setoidKer f) κ hκ.1.2 hdisj) (setoidQuotApart apT) (basicfactorLift f) ↔
        κ ⊆ cokerRel apT f) ∧
      (@IsSEMap (Quotient (setoidKer f)) (Quotient sT) (eqSetoid _) (eqSetoid _)
          (bhmApart (setoidKer f) κ hκ.1.2 hdisj) (setoidQuotApart apT) (basicfactorLift f) →
        IsSEMap apS apT f) := by
  refine ⟨⟨bhmApart_definesApartnessOn (setoidKer f) κ hκ.1.2 hdisj,
      bhmApart_isApartness (setoidKer f) κ hκ.2 hκ.1.2 hdisj⟩,
    @thm_ch_msa_BHM_1_ii S sS apS (setoidKer f) κ hκ (fun _ _ hxy ↦ hf hxy) hdisj,
    ⟨basicfactorLift_isSetoidInj f, basicfactorLift_comp_mk f⟩,
    basicfactorLift_isSEMap_iff apT f κ hκ.1.2 hdisj,
    basicfactorLift_isAInjective_iff apT f κ hκ.1.2 hdisj,
    fun hse ↦ ?_⟩
  have hsub : cokerRel apT f ⊆ κ := (basicfactorLift_isSEMap_iff apT f κ hκ.1.2 hdisj).mp hse
  exact ⟨hf, fun _ _ hxy ↦ hκ.1.1 (hsub hxy)⟩

/-- Specialization of `thm_ch_msa_basicfactor_repaired` to `(T, eqSetoid T)` using
`basicfactorLiftEq`. -/
@[constructive_zf]
theorem thm_ch_msa_basicfactor_eq_repaired {S T : Type*} [Setoid S]
    {apS : SetRel S S} {apT : SetRel T T}
    {f : S → T} (hf : @IsExtMap S T _ (eqSetoid T) f) {κ : SetRel S S} (hκ : IsCoequiv apS κ)
    (hdisj : ∀ ⦃x y : S⦄, f x = f y → (x, y) ∉ κ) :
    (@IsSetoidInj (Quotient (setoidKer (sT := eqSetoid T) f)) T (eqSetoid _) (eqSetoid T)
          (basicfactorLiftEq f) ∧
        basicfactorLiftEq f ∘ Quotient.mk (setoidKer (sT := eqSetoid T) f) = f) ∧
      (@IsSEMap (Quotient (setoidKer (sT := eqSetoid T) f)) T (eqSetoid _) (eqSetoid T)
          (bhmApart (setoidKer (sT := eqSetoid T) f) κ hκ.1.2 hdisj) apT
          (basicfactorLiftEq f) ↔ cokerRel apT f ⊆ κ) ∧
      (@IsAInjective (Quotient (setoidKer (sT := eqSetoid T) f)) T
          (bhmApart (setoidKer (sT := eqSetoid T) f) κ hκ.1.2 hdisj) apT
          (basicfactorLiftEq f) ↔ κ ⊆ cokerRel apT f) ∧
      (@IsSEMap (Quotient (setoidKer (sT := eqSetoid T) f)) T (eqSetoid _) (eqSetoid T)
          (bhmApart (setoidKer (sT := eqSetoid T) f) κ hκ.1.2 hdisj) apT
          (basicfactorLiftEq f) →
        @IsSEMap S T _ (eqSetoid T) apS apT f) := by
  refine ⟨⟨basicfactorLiftEq_isSetoidInj f, basicfactorLiftEq_comp_mk f⟩, ?_, ?_, ?_⟩
  · constructor
    · rintro hse ⟨x, y⟩ hxy; exact hse.2 (x := Quotient.mk _ x) (y := Quotient.mk _ y) hxy
    · intro hsub
      refine ⟨fun _ _ h ↦ congrArg (basicfactorLiftEq f) h, fun q₁ q₂ hq ↦ ?_⟩
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
      exact hsub hq
  · constructor
    · rintro hainj ⟨x, y⟩ hxy; exact hainj (x := Quotient.mk _ x) (y := Quotient.mk _ y) hxy
    · intro hsub q₁ q₂ hq
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
      exact hsub hq
  · intro hse
    refine ⟨hf, fun x y hxy ↦ hκ.1.1 ?_⟩
    exact hse.2 (x := Quotient.mk _ x) (y := Quotient.mk _ y) hxy

end BHMAndSecondIso

/-! ### Section 3.1.5: Constructive Birkhoff's Lemma & Co-ordered Set Factorizations -/

section ConstructiveBirkhoff

variable {S : Type*} [Setoid S] (ap : SetRel S S) [IsApartness ap]

/-- Lemma `ch-msa-cbl` (i): for any co-quasiorder `τ`, `κ_τ = τ ∪ τ.inv` is a co-equivalence. -/
@[constructive_zf]
theorem kappaCoequiv {τ : SetRel S S} (hτ : IsCoquasiorder ap τ) :
    IsCoequiv ap (τ ∪ τ.inv) := by
  refine ⟨lemma_ch_msa_cun hτ (lemma_ch_msa_sepl2_coquasiorder hτ), ⟨fun _ _ h ↦ ?_⟩⟩
  rcases h with hxy | hyx
  · exact Or.inr hxy
  · exact Or.inl hyx

/-- The Birkhoff quotient setoid `κ_τᶜ` on `S` associated with a co-quasiorder `τ`. -/
@[expose]
def cblSetoid {τ : SetRel S S} (hτ : IsCoquasiorder ap τ) : Setoid S :=
  coequivSetoid ap (kappaCoequiv ap hτ)

/-- Unfolding lemma for `cblSetoid`. -/
@[constructive_zf]
theorem cblSetoid_def {τ : SetRel S S} (hτ : IsCoquasiorder ap τ) :
    cblSetoid ap hτ = coequivSetoid ap (kappaCoequiv ap hτ) := rfl

/-- Membership characterization for `cblSetoid`. -/
@[constructive_zf, simp]
theorem cblSetoid_r_iff {τ : SetRel S S} (hτ : IsCoquasiorder ap τ) {x y : S} :
    (cblSetoid ap hτ).r x y ↔ (x, y) ∉ τ ∧ (y, x) ∉ τ := by
  change (x, y) ∉ τ ∪ τ.inv ↔ _
  simp only [Set.mem_union, SetRel.mem_inv, not_or]

/-- Complement-of-union characterization of `cblSetoid`. -/
@[constructive_zf]
theorem cblSetoid_r_iff_not_mem_union {τ : SetRel S S} (hτ : IsCoquasiorder ap τ) {x y : S} :
    (cblSetoid ap hτ).r x y ↔ (x, y) ∉ τ ∪ τ.inv := Iff.rfl

/-- Class equality characterization for `Quotient (cblSetoid ap hτ)`. -/
@[constructive_zf]
theorem cblQuot_mk_eq_iff {τ : SetRel S S} (hτ : IsCoquasiorder ap τ) (x y : S) :
    Quotient.mk (cblSetoid ap hτ) x = Quotient.mk (cblSetoid ap hτ) y ↔
      (x, y) ∈ ((τ ∪ τ.inv)ᶜ : SetRel S S) :=
  coequivQuot_mk_eq_iff ap (kappaCoequiv ap hτ) x y

/-- Canonical quotient apartness on `Quotient (cblSetoid ap hτ)` induced by `τ ∪ τ.inv`. -/
@[expose]
def cblApart {τ : SetRel S S} (hτ : IsCoquasiorder ap τ) :
    SetRel (Quotient (cblSetoid ap hτ)) (Quotient (cblSetoid ap hτ)) :=
  coequivQuotApart ap (kappaCoequiv ap hτ)

/-- Unfolding lemma for `cblApart`. -/
@[constructive_zf]
theorem cblApart_def {τ : SetRel S S} (hτ : IsCoquasiorder ap τ) :
    cblApart ap hτ = coequivQuotApart ap (kappaCoequiv ap hτ) := rfl

/-- Membership characterization for `cblApart` on quotient representatives. -/
@[constructive_zf, simp, grind =]
theorem mem_cblApart_mk {τ : SetRel S S} (hτ : IsCoquasiorder ap τ) (x y : S) :
    (Quotient.mk (cblSetoid ap hτ) x, Quotient.mk (cblSetoid ap hτ) y) ∈ cblApart ap hτ ↔
      (x, y) ∈ τ ∨ (y, x) ∈ τ := by
  change (x, y) ∈ τ ∪ τ.inv ↔ _
  simp only [Set.mem_union, SetRel.mem_inv]

/-- `(Quotient (cblSetoid ap hτ), eqSetoid _, cblApart ap hτ)` is a set with apartness. -/
@[constructive_zf]
theorem cblApart_isApartness {τ : SetRel S S} (hτ : IsCoquasiorder ap τ) :
    @IsApartness (Quotient (cblSetoid ap hτ)) (eqSetoid _) (cblApart ap hτ) :=
  coequivQuotApart_isApartness ap (kappaCoequiv ap hτ)

/-- Compatibility of `τ` with `cblSetoid ap hτ`. -/
@[constructive_zf]
theorem cblSetoid_compat_rel {τ : SetRel S S} (hτ : IsCoquasiorder ap τ) :
    QuotientRelCompat (cblSetoid ap hτ) τ :=
  quotientRelCompat_of_disjoint hτ.2 fun _ _ hxy hmem ↦ ((cblSetoid_r_iff ap hτ).mp hxy).1 hmem

/-- Canonical quotient co-order `Υ_τ` on `Quotient (cblSetoid ap hτ)` induced by `τ`. -/
@[expose]
def cblCoorder {τ : SetRel S S} (hτ : IsCoquasiorder ap τ) :
    SetRel (Quotient (cblSetoid ap hτ)) (Quotient (cblSetoid ap hτ)) :=
  quotientApart (cblSetoid ap hτ) τ (cblSetoid_compat_rel ap hτ)

/-- Unfolding lemma for `cblCoorder`. -/
@[constructive_zf]
theorem cblCoorder_def {τ : SetRel S S} (hτ : IsCoquasiorder ap τ) :
    cblCoorder ap hτ = quotientApart (cblSetoid ap hτ) τ (cblSetoid_compat_rel ap hτ) := rfl

/-- Membership characterization for `cblCoorder` on quotient representatives. -/
@[constructive_zf, simp, grind =]
theorem mem_cblCoorder_mk {τ : SetRel S S} (hτ : IsCoquasiorder ap τ) (x y : S) :
    (Quotient.mk (cblSetoid ap hτ) x, Quotient.mk (cblSetoid ap hτ) y) ∈ cblCoorder ap hτ ↔
      (x, y) ∈ τ := Iff.rfl

/-- `cblCoorder ap hτ` is a co-order on `(Quotient (cblSetoid ap hτ), cblApart ap hτ)`. -/
@[constructive_zf]
theorem cblCoorder_isCoorder {τ : SetRel S S} (hτ : IsCoquasiorder ap τ) :
    IsCoorder (cblApart ap hτ) (cblCoorder ap hτ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨q₁, q₂⟩ hq; obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂; exact Or.inl hq
  · intro q₁ q₂ q₃ hq; obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂; obtain ⟨z, rfl⟩ := Quotient.exists_rep q₃
    exact hτ.2 (z := z) hq
  · rintro ⟨q₁, q₂⟩ hq; obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂; exact hq

/-- The quotient map `Quotient.mk (cblSetoid ap hτ)` is an se-surjection onto
`(Quotient (cblSetoid ap hτ), eqSetoid _, cblApart ap hτ)`. -/
@[constructive_zf]
theorem cblQuot_mk_isSESurj {τ : SetRel S S} (hτ : IsCoquasiorder ap τ) :
    @IsSESurj S (Quotient (cblSetoid ap hτ)) _ (eqSetoid _) ap (cblApart ap hτ)
      (Quotient.mk (cblSetoid ap hτ)) :=
  coequivQuot_mk_isSESurj ap (kappaCoequiv ap hτ)

/-- Lemma `ch-msa-cbl` (Constructive Birkhoff's Lemma). -/
@[constructive_zf]
theorem lemma_ch_msa_cbl {τ : SetRel S S} (hτ : IsCoquasiorder ap τ) :
    IsCoequiv ap (τ ∪ τ.inv) ∧
      (@IsApartness (Quotient (cblSetoid ap hτ)) (eqSetoid _) (cblApart ap hτ) ∧
        (∀ x y : S,
          Quotient.mk (cblSetoid ap hτ) x = Quotient.mk (cblSetoid ap hτ) y ↔
            (x, y) ∈ ((τ ∪ τ.inv)ᶜ : SetRel S S)) ∧
        (∀ x y : S,
          (Quotient.mk (cblSetoid ap hτ) x, Quotient.mk (cblSetoid ap hτ) y) ∈ cblApart ap hτ ↔
            (x, y) ∈ τ ∪ τ.inv)) ∧
      (IsCoorder (cblApart ap hτ) (cblCoorder ap hτ) ∧
        ∀ x y : S,
          (Quotient.mk (cblSetoid ap hτ) x, Quotient.mk (cblSetoid ap hτ) y) ∈
              cblCoorder ap hτ ↔
            (x, y) ∈ τ) ∧
      (@IsSESurj S (Quotient (cblSetoid ap hτ)) _ (eqSetoid _) ap (cblApart ap hτ)
          (Quotient.mk (cblSetoid ap hτ)) ∧
        (∀ ⦃x y : S⦄, (x, y) ∈ τ →
          (Quotient.mk (cblSetoid ap hτ) x, Quotient.mk (cblSetoid ap hτ) y) ∈
            cblCoorder ap hτ) ∧
        (∀ ⦃x y : S⦄,
          (Quotient.mk (cblSetoid ap hτ) x, Quotient.mk (cblSetoid ap hτ) y) ∈
              cblCoorder ap hτ →
            (x, y) ∈ τ)) :=
  ⟨kappaCoequiv ap hτ,
   ⟨cblApart_isApartness ap hτ, cblQuot_mk_eq_iff ap hτ, fun _ _ ↦ Iff.rfl⟩,
   ⟨cblCoorder_isCoorder ap hτ, mem_cblCoorder_mk ap hτ⟩,
   ⟨cblQuot_mk_isSESurj ap hτ, fun _ _ h ↦ h, fun _ _ h ↦ h⟩⟩

end ConstructiveBirkhoff

section PullbackAndCoorderFactorizations

/-- The pullback relation `μ_f = {(x, y) | (f x, f y) ∈ σ}` along `f : S → T`. -/
@[expose]
def pullbackRel {S T : Type*} (σ : SetRel T T) (f : S → T) : SetRel S S :=
  Prod.map f f ⁻¹' σ

/-- Unfolding lemma for `pullbackRel`. -/
@[constructive_zf]
theorem pullbackRel_def {S T : Type*} (σ : SetRel T T) (f : S → T) :
    pullbackRel σ f = Prod.map f f ⁻¹' σ := rfl

/-- Membership characterization for `pullbackRel`. -/
@[constructive_zf, simp, grind =]
theorem mem_pullbackRel_iff {S T : Type*} {σ : SetRel T T} {f : S → T} {x y : S} :
    (x, y) ∈ pullbackRel σ f ↔ (f x, f y) ∈ σ := Iff.rfl

/-- Theorem `ch-msa-cp11` (i): if `f : S → T` is an se-mapping and `σ` is a co-quasiorder on `T`,
then `pullbackRel σ f` is a co-quasiorder on `S`. -/
@[constructive_zf]
theorem cp11_pullbackRel_isCoquasiorder {S T : Type*} [Setoid S] [Setoid T]
    {apS : SetRel S S} {apT : SetRel T T} {σ : SetRel T T} (hσ : IsCoquasiorder apT σ)
    {f : S → T} (hf : IsSEMap apS apT f) : IsCoquasiorder apS (pullbackRel σ f) :=
  ⟨fun _ h ↦ hf.2 (hσ.1 h), fun _ _ _ h ↦ hσ.2 h⟩

/-- Theorem `ch-msa-cp11` (ii): `κ_f = μ_f ∪ μ_f⁻¹` is a co-equivalence on `S`. -/
@[constructive_zf]
theorem cp11_kappa_isCoequiv {S T : Type*} [Setoid S] [Setoid T]
    {apS : SetRel S S} {apT : SetRel T T} {σ : SetRel T T}
    (hσ : IsCoquasiorder apT σ) {f : S → T} (hf : IsSEMap apS apT f) [IsApartness apS] :
    IsCoequiv apS (pullbackRel σ f ∪ (pullbackRel σ f).inv) :=
  kappaCoequiv apS (cp11_pullbackRel_isCoquasiorder hσ hf)

/-- Inclusion `pullbackRel σ f ∪ (pullbackRel σ f).inv ⊆ cokerRel apT f` for a co-quasiorder
`σ`. -/
@[constructive_zf]
theorem cp11_kappa_subset_cokerRel {S T : Type*} [Setoid T] {apT : SetRel T T}
    {σ : SetRel T T} (hσ : IsCoquasiorder apT σ) [IsApartness apT] (f : S → T) :
    pullbackRel σ f ∪ (pullbackRel σ f).inv ⊆ cokerRel apT f := by
  rintro ⟨x, y⟩ (hxy | hyx)
  · exact hσ.1 hxy
  · exact mem_cokerRel_iff.mpr (IsApartness.symm (hσ.1 hyx))

/-- Theorem `ch-msa-cp11` (iii): if `σ` is a co-order on `T`, then
`pullbackRel σ f ∪ (pullbackRel σ f).inv = cokerRel apT f`. -/
@[constructive_zf]
theorem cp11_kappa_eq_cokerRel {S T : Type*} [Setoid T] {apT : SetRel T T}
    {σ : SetRel T T} (hσ : IsCoorder apT σ) [IsApartness apT] (f : S → T) :
    pullbackRel σ f ∪ (pullbackRel σ f).inv = cokerRel apT f :=
  Set.Subset.antisymm (cp11_kappa_subset_cokerRel hσ.1 f) fun ⟨_, _⟩ hxy ↦ hσ.2 hxy

section CP11Lift

variable {S T : Type*} [Setoid S] [Setoid T] (apS : SetRel S S) (apT : SetRel T T)
  [IsApartness apS] [IsApartness apT] {σ : SetRel T T} (hσ : IsCoquasiorder apT σ)
  {f : S → T} (hμ : IsCoquasiorder apS (pullbackRel σ f))

/-- Canonical map `Quotient (cblSetoid apS hμ) → Quotient (cblSetoid apT hσ)` induced by
`f : S → T`. -/
@[expose]
def cp11Lift : Quotient (cblSetoid apS hμ) → Quotient (cblSetoid apT hσ) :=
  Quotient.lift (s := cblSetoid apS hμ) (fun x ↦ Quotient.mk (cblSetoid apT hσ) (f x))
    fun _ _ h ↦ Quotient.sound h

/-- Unfolding lemma for `cp11Lift`. -/
@[constructive_zf]
theorem cp11Lift_def :
    cp11Lift apS apT hσ hμ =
      Quotient.lift (s := cblSetoid apS hμ) (fun x ↦ Quotient.mk (cblSetoid apT hσ) (f x))
        fun _ _ h ↦ Quotient.sound h := rfl

/-- Evaluation of `cp11Lift` on quotient classes. -/
@[constructive_zf, simp]
theorem cp11Lift_mk (x : S) :
    cp11Lift apS apT hσ hμ (Quotient.mk (cblSetoid apS hμ) x) =
      Quotient.mk (cblSetoid apT hσ) (f x) := rfl

/-- `cp11Lift` commutes with the canonical Birkhoff quotient projections. -/
@[constructive_zf]
theorem cp11Lift_comp_mk :
    cp11Lift apS apT hσ hμ ∘ Quotient.mk (cblSetoid apS hμ) =
      Quotient.mk (cblSetoid apT hσ) ∘ f := rfl

/-- `cp11Lift` is isotone from `cblCoorder apS hμ` to `cblCoorder apT hσ`. -/
@[constructive_zf]
theorem cp11Lift_isotone :
    ∀ ⦃q₁ q₂ : Quotient (cblSetoid apS hμ)⦄,
      (q₁, q₂) ∈ cblCoorder apS hμ →
        (cp11Lift apS apT hσ hμ q₁, cp11Lift apS apT hσ hμ q₂) ∈ cblCoorder apT hσ := by
  intro q₁ q₂ hq; obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂; exact hq

/-- `cp11Lift` is reverse isotone from `cblCoorder apS hμ` to `cblCoorder apT hσ`. -/
@[constructive_zf]
theorem cp11Lift_reverse_isotone :
    ∀ ⦃q₁ q₂ : Quotient (cblSetoid apS hμ)⦄,
      (cp11Lift apS apT hσ hμ q₁, cp11Lift apS apT hσ hμ q₂) ∈ cblCoorder apT hσ →
        (q₁, q₂) ∈ cblCoorder apS hμ := by
  intro q₁ q₂ hq; obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂; exact hq

/-- `cp11Lift` is a-injective from `cblApart apS hμ` to `cblApart apT hσ`. -/
@[constructive_zf]
theorem cp11Lift_isAInjective :
    @IsAInjective (Quotient (cblSetoid apS hμ)) (Quotient (cblSetoid apT hσ))
      (cblApart apS hμ) (cblApart apT hσ) (cp11Lift apS apT hσ hμ) := by
  intro q₁ q₂ hq; obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂; exact hq

/-- `cp11Lift` is an se-mapping from `cblApart apS hμ` to `cblApart apT hσ`. -/
@[constructive_zf]
theorem cp11Lift_isSEMap :
    @IsSEMap (Quotient (cblSetoid apS hμ)) (Quotient (cblSetoid apT hσ)) (eqSetoid _) (eqSetoid _)
      (cblApart apS hμ) (cblApart apT hσ) (cp11Lift apS apT hσ hμ) := by
  refine ⟨fun _ _ h ↦ congrArg (cp11Lift apS apT hσ hμ) h, fun q₁ q₂ hq ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂; exact hq

end CP11Lift

/-- Theorem `ch-msa-cp11`: pullback co-quasiorder, co-equivalence, and Birkhoff quotient lift. -/
@[constructive_zf]
theorem thm_ch_msa_cp11 {S T : Type*} [Setoid S] [Setoid T]
    (apS : SetRel S S) (apT : SetRel T T) [IsApartness apS] [IsApartness apT]
    {σ : SetRel T T} (hσ : IsCoquasiorder apT σ) {f : S → T} (hf : IsSEMap apS apT f) :
    let hμ := cp11_pullbackRel_isCoquasiorder hσ hf
    IsCoquasiorder apS (pullbackRel σ f) ∧
      (IsCoequiv apS (pullbackRel σ f ∪ (pullbackRel σ f).inv) ∧
        pullbackRel σ f ∪ (pullbackRel σ f).inv ⊆ cokerRel apT f) ∧
      (IsCoorder apT σ → pullbackRel σ f ∪ (pullbackRel σ f).inv = cokerRel apT f) ∧
      (@IsApartness (Quotient (cblSetoid apS hμ)) (eqSetoid _) (cblApart apS hμ) ∧
        IsCoorder (cblApart apS hμ) (cblCoorder apS hμ)) ∧
      ((∀ ⦃q₁ q₂ : Quotient (cblSetoid apS hμ)⦄,
          (q₁, q₂) ∈ cblCoorder apS hμ →
            (cp11Lift apS apT hσ hμ q₁, cp11Lift apS apT hσ hμ q₂) ∈ cblCoorder apT hσ) ∧
        (∀ ⦃q₁ q₂ : Quotient (cblSetoid apS hμ)⦄,
          (cp11Lift apS apT hσ hμ q₁, cp11Lift apS apT hσ hμ q₂) ∈ cblCoorder apT hσ →
            (q₁, q₂) ∈ cblCoorder apS hμ) ∧
        @IsAInjective (Quotient (cblSetoid apS hμ)) (Quotient (cblSetoid apT hσ))
          (cblApart apS hμ) (cblApart apT hσ) (cp11Lift apS apT hσ hμ) ∧
        @IsSEMap (Quotient (cblSetoid apS hμ)) (Quotient (cblSetoid apT hσ))
          (eqSetoid _) (eqSetoid _)
          (cblApart apS hμ) (cblApart apT hσ) (cp11Lift apS apT hσ hμ) ∧
        cp11Lift apS apT hσ hμ ∘ Quotient.mk (cblSetoid apS hμ) =
          Quotient.mk (cblSetoid apT hσ) ∘ f) := by
  intro hμ
  exact ⟨hμ, ⟨cp11_kappa_isCoequiv hσ hf, cp11_kappa_subset_cokerRel hσ f⟩,
    fun hco ↦ cp11_kappa_eq_cokerRel hco f,
    ⟨cblApart_isApartness apS hμ, cblCoorder_isCoorder apS hμ⟩,
    ⟨cp11Lift_isotone apS apT hσ hμ, cp11Lift_reverse_isotone apS apT hσ hμ,
      cp11Lift_isAInjective apS apT hσ hμ, cp11Lift_isSEMap apS apT hσ hμ,
      cp11Lift_comp_mk apS apT hσ hμ⟩⟩

/-- Under `IsCoorder apT σ` and `pullbackRel σ f ⊆ τ`, we have `cokerRel apT f ⊆ τ ∪ τ.inv`. -/
@[constructive_zf]
theorem cqo12_cokerRel_subset_kappa {S T : Type*} [Setoid T] {apT : SetRel T T}
    {τ : SetRel S S} {σ : SetRel T T} (hσ : IsCoorder apT σ) [IsApartness apT] {f : S → T}
    (hsub : pullbackRel σ f ⊆ τ) :
    cokerRel apT f ⊆ τ ∪ τ.inv := by
  rw [← cp11_kappa_eq_cokerRel hσ f]
  rintro ⟨x, y⟩ (hxy | hyx)
  · exact Or.inl (hsub hxy)
  · exact Or.inr (hsub hyx)

/-- Under `IsCoquasiorder apS τ`, `IsCoorder apT σ`, tight apartness `apT`, and
`pullbackRel σ f ⊆ τ`, `f : S → T` is automatically an se-mapping. -/
@[constructive_zf]
theorem cqo12_isSEMap_of_subset {S T : Type*} [Setoid S] [Setoid T]
    (apS : SetRel S S) (apT : SetRel T T) [IsApartness apS] [IsTightApartness apT]
    {τ : SetRel S S} (hτ : IsCoquasiorder apS τ) {σ : SetRel T T} (hσ : IsCoorder apT σ)
    {f : S → T} (hsub : pullbackRel σ f ⊆ τ) : IsSEMap apS apT f := by
  refine ⟨fun x y hxy ↦ IsTightApartness.tight (ap := apT) fun hap ↦ ?_, fun x y hap ↦ ?_⟩
  · rcases cqo12_cokerRel_subset_kappa hσ hsub (mem_cokerRel_iff.mpr hap) with hτxy | hτyx
    · exact hτ.setoid_le_compl hxy hτxy
    · exact hτ.setoid_le_compl (Setoid.symm hxy) hτyx
  · rcases cqo12_cokerRel_subset_kappa hσ hsub (mem_cokerRel_iff.mpr hap) with hτxy | hτyx
    · exact hτ.1 hτxy
    · exact IsApartness.symm (hτ.1 hτyx)

/-- Well-definedness compatibility lemma for `cqo12Lift` and `cqo12LiftEq`. -/
@[constructive_zf]
theorem cqo12_lift_compat {S T : Type*} [Setoid S] [Setoid T]
    (apS : SetRel S S) (apT : SetRel T T) [IsApartness apS] [IsTightApartness apT]
    {τ : SetRel S S} (hτ : IsCoquasiorder apS τ) {σ : SetRel T T} (hσ : IsCoorder apT σ)
    {f : S → T} (hsub : pullbackRel σ f ⊆ τ) {x y : S}
    (hxy : (cblSetoid apS hτ).r x y) : f x ≈ f y := by
  refine IsTightApartness.tight (ap := apT) fun hap ↦ ?_
  rcases cqo12_cokerRel_subset_kappa hσ hsub (mem_cokerRel_iff.mpr hap) with hτxy | hτyx
  · exact ((cblSetoid_r_iff apS hτ).mp hxy).1 hτxy
  · exact ((cblSetoid_r_iff apS hτ).mp hxy).2 hτyx

section CQO12Lift

variable {S T : Type*} [Setoid S] [sT : Setoid T]
  (apS : SetRel S S) (apT : SetRel T T) [IsApartness apS] [IsTightApartness apT]
  {τ : SetRel S S} (hτ : IsCoquasiorder apS τ) {σ : SetRel T T} (hσ : IsCoorder apT σ)
  (f : S → T) (hsub : pullbackRel σ f ⊆ τ)

/-- Constructive Birkhoff factorization `Quotient (cblSetoid apS hτ) → Quotient sT` when
`σ` is a co-order on a tight apartness set `T` and `pullbackRel σ f ⊆ τ`. -/
@[expose]
def cqo12Lift : Quotient (cblSetoid apS hτ) → Quotient sT :=
  Quotient.lift (s := cblSetoid apS hτ) (fun x ↦ Quotient.mk sT (f x))
    fun _ _ hxy ↦ Quotient.sound (cqo12_lift_compat apS apT hτ hσ hsub hxy)

/-- Unfolding lemma for `cqo12Lift`. -/
@[constructive_zf]
theorem cqo12Lift_def :
    cqo12Lift apS apT hτ hσ f hsub =
      Quotient.lift (s := cblSetoid apS hτ) (fun x ↦ Quotient.mk sT (f x))
        fun _ _ hxy ↦ Quotient.sound (cqo12_lift_compat apS apT hτ hσ hsub hxy) := rfl

/-- Evaluation of `cqo12Lift` on quotient classes. -/
@[constructive_zf, simp]
theorem cqo12Lift_mk (x : S) :
    cqo12Lift apS apT hτ hσ f hsub (Quotient.mk (cblSetoid apS hτ) x) = Quotient.mk sT (f x) :=
  rfl

/-- `cqo12Lift` factors `Quotient.mk sT ∘ f` through `Quotient.mk (cblSetoid apS hτ)`. -/
@[constructive_zf]
theorem cqo12Lift_comp_mk :
    cqo12Lift apS apT hτ hσ f hsub ∘ Quotient.mk (cblSetoid apS hτ) = Quotient.mk sT ∘ f := rfl

/-- `cqo12Lift` is an se-mapping from `cblApart apS hτ` to `setoidQuotApart apT`. -/
@[constructive_zf]
theorem cqo12Lift_isSEMap :
    @IsSEMap (Quotient (cblSetoid apS hτ)) (Quotient sT) (eqSetoid _) (eqSetoid _)
      (cblApart apS hτ) (setoidQuotApart apT) (cqo12Lift apS apT hτ hσ f hsub) := by
  refine ⟨fun _ _ h ↦ congrArg (cqo12Lift apS apT hτ hσ f hsub) h, fun q₁ q₂ hq ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  exact cqo12_cokerRel_subset_kappa hσ hsub (mem_cokerRel_iff.mpr hq)

end CQO12Lift

section CQO12LiftEq

variable {S T : Type*} [Setoid S]
  (apS : SetRel S S) {apT : SetRel T T} [IsApartness apS]
  (ht : @IsTightApartness T (eqSetoid T) apT)
  {τ : SetRel S S} (hτ : IsCoquasiorder apS τ) {σ : SetRel T T}
  (hσ : @IsCoorder T apT σ) (f : S → T) (hsub : pullbackRel σ f ⊆ τ)

/-- Direct constructive Birkhoff factorization `Quotient (cblSetoid apS hτ) → T` when `[Setoid T]`
is `eqSetoid T`. -/
@[expose]
def cqo12LiftEq : Quotient (cblSetoid apS hτ) → T :=
  Quotient.lift (s := cblSetoid apS hτ) f fun _ _ hxy ↦
    @cqo12_lift_compat S T _ (eqSetoid T) apS apT _ ht τ hτ σ hσ f hsub _ _ hxy

/-- Unfolding lemma for `cqo12LiftEq`. -/
@[constructive_zf]
theorem cqo12LiftEq_def :
    cqo12LiftEq apS ht hτ hσ f hsub =
      Quotient.lift (s := cblSetoid apS hτ) f fun _ _ hxy ↦
        @cqo12_lift_compat S T _ (eqSetoid T) apS apT _ ht τ hτ σ hσ f hsub _ _ hxy := rfl

/-- Evaluation of `cqo12LiftEq` on quotient classes. -/
@[constructive_zf, simp]
theorem cqo12LiftEq_mk (x : S) :
    cqo12LiftEq apS ht hτ hσ f hsub (Quotient.mk (cblSetoid apS hτ) x) = f x := rfl

/-- `cqo12LiftEq` factors `f` directly through `Quotient.mk (cblSetoid apS hτ)`. -/
@[constructive_zf]
theorem cqo12LiftEq_comp_mk :
    cqo12LiftEq apS ht hτ hσ f hsub ∘ Quotient.mk (cblSetoid apS hτ) = f := rfl

/-- `cqo12LiftEq` is an se-mapping from `cblApart apS hτ` to `(T, eqSetoid T, apT)`. -/
@[constructive_zf]
theorem cqo12LiftEq_isSEMap :
    @IsSEMap (Quotient (cblSetoid apS hτ)) T (eqSetoid _) (eqSetoid T)
      (cblApart apS hτ) apT (cqo12LiftEq apS ht hτ hσ f hsub) := by
  let _ : Setoid T := eqSetoid T
  let _ : IsApartness apT := ht.toIsApartness
  refine ⟨fun _ _ h ↦ congrArg (cqo12LiftEq apS ht hτ hσ f hsub) h, fun q₁ q₂ hq ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  exact cqo12_cokerRel_subset_kappa hσ hsub (mem_cokerRel_iff.mpr hq)

/-- `cqo12LiftEq` is reverse isotone from `(Quotient (cblSetoid apS hτ), cblCoorder apS hτ)` to
`(T, σ)`. -/
@[constructive_zf]
theorem cqo12LiftEq_reverse_isotone :
    ∀ ⦃q₁ q₂ : Quotient (cblSetoid apS hτ)⦄,
      (cqo12LiftEq apS ht hτ hσ f hsub q₁, cqo12LiftEq apS ht hτ hσ f hsub q₂) ∈ σ →
        (q₁, q₂) ∈ cblCoorder apS hτ := by
  intro q₁ q₂ hq; obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂; exact hsub hq

/-- Uniqueness of `cqo12LiftEq` factoring `f` through `Quotient.mk (cblSetoid apS hτ)`. -/
@[constructive_zf]
theorem cqo12LiftEq_unique (ψ : Quotient (cblSetoid apS hτ) → T)
    (hψ : ψ ∘ Quotient.mk (cblSetoid apS hτ) = f) :
    ψ = cqo12LiftEq apS ht hτ hσ f hsub := by
  funext q
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  exact congr_fun hψ x

end CQO12LiftEq

/-- Repaired Theorem `ch-msa-cqo12`: given a co-quasiorder `τ` on `S`, a co-order `σ` (repaired
from `IsCoquasiorder`) on a tight apartness set `T`, and `f : S → T` with `pullbackRel σ f ⊆ τ`,
`f` is automatically an se-mapping and `cqo12Lift` is a well-defined se-mapping factoring
`Quotient.mk sT ∘ f` through `Quotient.mk (cblSetoid apS hτ)`. -/
@[constructive_zf]
theorem thm_ch_msa_cqo12_repaired {S T : Type*} [Setoid S] [sT : Setoid T]
    (apS : SetRel S S) (apT : SetRel T T) [IsApartness apS] [IsTightApartness apT]
    {τ : SetRel S S} (hτ : IsCoquasiorder apS τ) {σ : SetRel T T} (hσ : IsCoorder apT σ)
    {f : S → T} (hsub : pullbackRel σ f ⊆ τ) :
    IsSEMap apS apT f ∧
      @IsSEMap (Quotient (cblSetoid apS hτ)) (Quotient sT) (eqSetoid _) (eqSetoid _)
        (cblApart apS hτ) (setoidQuotApart apT) (cqo12Lift apS apT hτ hσ f hsub) ∧
      cqo12Lift apS apT hτ hσ f hsub ∘ Quotient.mk (cblSetoid apS hτ) = Quotient.mk sT ∘ f :=
  ⟨cqo12_isSEMap_of_subset apS apT hτ hσ hsub, cqo12Lift_isSEMap apS apT hτ hσ f hsub,
    cqo12Lift_comp_mk apS apT hτ hσ f hsub⟩

/-- Specialization of `thm_ch_msa_cqo12_repaired` to `(T, eqSetoid T)` using `cqo12LiftEq`. -/
@[constructive_zf]
theorem thm_ch_msa_cqo12_eq_repaired {S T : Type*} [Setoid S]
    (apS : SetRel S S) {apT : SetRel T T} [IsApartness apS]
    (ht : @IsTightApartness T (eqSetoid T) apT)
    {τ : SetRel S S} (hτ : IsCoquasiorder apS τ) {σ : SetRel T T} (hσ : IsCoorder apT σ)
    {f : S → T} (hsub : pullbackRel σ f ⊆ τ) :
    @IsSEMap S T _ (eqSetoid T) apS apT f ∧
      @IsSEMap (Quotient (cblSetoid apS hτ)) T (eqSetoid _) (eqSetoid T)
        (cblApart apS hτ) apT (cqo12LiftEq apS ht hτ hσ f hsub) ∧
      cqo12LiftEq apS ht hτ hσ f hsub ∘ Quotient.mk (cblSetoid apS hτ) = f ∧
      (∀ ⦃q₁ q₂ : Quotient (cblSetoid apS hτ)⦄,
        (cqo12LiftEq apS ht hτ hσ f hsub q₁, cqo12LiftEq apS ht hτ hσ f hsub q₂) ∈ σ →
          (q₁, q₂) ∈ cblCoorder apS hτ) :=
  ⟨@cqo12_isSEMap_of_subset S T _ (eqSetoid T) apS apT _ ht τ hτ σ hσ f hsub,
    cqo12LiftEq_isSEMap apS ht hτ hσ f hsub,
    cqo12LiftEq_comp_mk apS ht hτ hσ f hsub,
    cqo12LiftEq_reverse_isotone apS ht hτ hσ f hsub⟩

end PullbackAndCoorderFactorizations

end Papers.arxiv_2304_07290
