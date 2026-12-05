module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Widmer, "On the Northcott property
   for infinite extensions", arXiv:2310.11337, https://arxiv.org/abs/2310.11337, DOI:
   https://doi.org/10.2140/ent.2023.2.1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11337.WidmerCriterion

import PaperLib.NumberTheory.NumberField.RootDiscriminant
import TauCeti.NumberTheory.Height.NumberField

/-!
# Widmer's Nested-Tower Relative-Discriminant Criterion

This module formalizes Widmer's nested-tower relative-discriminant criterion (`\label{thm: 2}`,
`\label{reldiscond0}`) and both of its Section 1 proofs under standard Lean axioms from Martin
Widmer's *"On the Northcott property for infinite extensions"* (`arXiv:2310.11337v1`,
*Ess. Number Th.* 2 (2023), 1–14):

1. **Normalized relative-discriminant step invariant (`\label{reldiscond0}`, L456)**:
   `towerRelDiscrTerm` and `towerStepInf` for a nested tower $K = K_0 \subsetneq K_1 \subsetneq
   \dots$ of finite extensions of a number field $K$, together with its identity
   `towerRelDiscrTerm hle = (widmerDiscrTerm M F) ^ [K : ℚ]` when $F \subseteq M$.
2. **Proof via Widmer's refined discriminant criterion (`\label{thm: 2}`, Footnote 3, L541–542)**:
   `hasPropertyN_of_tendsto_towerStepInf_via_widmerCriterion`, deducing Property (N) from
   `hasPropertyN_of_liminf_proper_widmerDiscrInvariant_eq_top` (`\label{prop:1}`).
3. **Direct tower proof (`\label{thm: 2}`, L493–496)**:
   `hasPropertyN_of_tendsto_towerStepInf_direct` (and `hasPropertyN_of_tendsto_towerStepInf`),
   selecting the maximal tower field $K_{i_0}$ not containing $\alpha$ and applying Silverman's
   simplified lower bound `(\ref{ineq: Sil})` plus Northcott's theorem.

## Main declarations

* `Papers.«arxiv-2310.11337».hasPropertyN_coe_intermediateField`,
  `Papers.«arxiv-2310.11337».absNorm_relDiscr_eq_of_algEquiv`,
  `Papers.«arxiv-2310.11337».mem_iSup_of_monotone`,
  `Papers.«arxiv-2310.11337».adjoin_simple_extendScalars_eq_top`: reusable intermediate-field
  height, relative-discriminant invariance, and monotone tower membership helpers.
* `Papers.«arxiv-2310.11337».towerRelDiscrTerm`, `Papers.«arxiv-2310.11337».towerRelDiscrTerm_def`,
  `Papers.«arxiv-2310.11337».towerRelDiscrTerm_eq`,
  `Papers.«arxiv-2310.11337».one_le_towerRelDiscrTerm`,
  `Papers.«arxiv-2310.11337».towerRelDiscrTerm_eq_widmerDiscrTerm_pow`,
  `Papers.«arxiv-2310.11337».towerStepInf`, `Papers.«arxiv-2310.11337».towerStepInf_def`,
  `Papers.«arxiv-2310.11337».towerStepInf_le_towerRelDiscrTerm`,
  `Papers.«arxiv-2310.11337».one_le_towerStepInf`,
  `Papers.«arxiv-2310.11337».not_finiteDimensional_iSup_of_strictMono`,
  `Papers.«arxiv-2310.11337».hasPropertyN_of_tendsto_towerStepInf_via_widmerCriterion`,
  `Papers.«arxiv-2310.11337».hasPropertyN_of_tendsto_towerStepInf_direct`,
  `Papers.«arxiv-2310.11337».hasPropertyN_of_tendsto_towerStepInf`.

## Source correspondence

* `NforAb_rev.tex` (`arXiv:2310.11337v1`): Section 1
  (`\label{thm: 2}`, `\label{reldiscond0}`, L453–460; L493–496; Footnote 3, L541–542).
-/

public section

open Filter IntermediateField IsDedekindDomain Module NumberField
open scoped NumberField

namespace Papers.arxiv_2310_11337

/-! ### Widmer's Nested-Tower Criterion (`\label{thm: 2}`, `\label{reldiscond0}`) -/

section NestedTowerCriterion

private lemma finrank_field_pos (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] : 0 < Module.finrank F E := Module.finrank_pos

private lemma finrank_field_mul (K F E : Type*) [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E] :
    Module.finrank K F * Module.finrank F E = Module.finrank K E := Module.finrank_mul_finrank K F E

private lemma fd_of_le {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {M E : IntermediateField K Ω} [FiniteDimensional K E] (hle : M ≤ E) :
    FiniteDimensional K M :=
  FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion_injective hle)

/-- Every finite-dimensional intermediate field over a number field `K` inside a
characteristic-zero ambient field `Ω` satisfies the Northcott property. -/
theorem hasPropertyN_coe_intermediateField {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [CharZero Ω] [Algebra K Ω] (F : IntermediateField K Ω) [FiniteDimensional K F] :
    Field.HasPropertyN (F : Set Ω) := by
  let _ : NumberField ↥F := NumberField.of_module_finite K ↥F
  have him : (F.val : ↥F →+* Ω) '' Set.univ = (F : Set Ω) := by ext x; simp
  rw [← him, Field.hasPropertyN_image_iff]
  exact Field.hasPropertyN_numberField ↥F

/-- `IntermediateField.extendScalars hle` inherits a `NumberField` structure whenever `M` is
finite-dimensional over a number field `K`. -/
theorem numberField_extendScalars {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] {F M : IntermediateField K Ω} [FiniteDimensional K M] (hle : F ≤ M) :
    NumberField ↥(IntermediateField.extendScalars hle) :=
  let _ : NumberField ↥M := NumberField.of_module_finite K ↥M
  NumberField.of_ringEquiv ↥M ↥(IntermediateField.extendScalars hle)
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

/-- Absolute norms of relative discriminants over a number field `F` are invariant under
`F`-algebra equivalences `E ≃ₐ[F] E'`. -/
theorem absNorm_relDiscr_eq_of_algEquiv {F E E' : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Field E'] [NumberField E'] [Algebra F E']
    (e : E ≃ₐ[F] E') :
    Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) =
      Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E')) := by
  have h1 := NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr F E
  have h2 := NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr F E'
  rw [NumberField.discr_eq_discr_of_algEquiv E (e.restrictScalars ℚ),
    e.toLinearEquiv.finrank_eq] at h1
  exact Nat.mul_left_cancel (pow_pos (Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)) _)
    (h1.symm.trans h2)

/-- The normalized relative-discriminant quantity
$\mathrm{N}_{F/\mathbb{Q}}(D_{M/F})^{1 / ([M : K][M : F])}$ for finite extensions
$K \subseteq F \subseteq M$ inside an ambient field $\Omega$. -/
noncomputable def towerRelDiscrTerm {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] {F M : IntermediateField K Ω}
    [FiniteDimensional K F] [FiniteDimensional K M] (hle : F ≤ M) : ℝ :=
  let _ : NumberField ↥F := NumberField.of_module_finite K ↥F
  let _ : NumberField ↥M := NumberField.of_module_finite K ↥M
  let _ : NumberField ↥(IntermediateField.extendScalars hle) :=
    NumberField.of_ringEquiv ↥M ↥(IntermediateField.extendScalars hle)
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl,
        right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  (Ideal.absNorm (TauCeti.relDiscr (𝓞 ↥F) (𝓞 ↥(IntermediateField.extendScalars hle))) : ℝ) ^
    ((1 : ℝ) / ((Module.finrank K ↥M : ℝ) *
      (Module.finrank ↥F ↥(IntermediateField.extendScalars hle) : ℝ)))

/-- Unfolding lemma for `towerRelDiscrTerm`. -/
theorem towerRelDiscrTerm_def {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] {F M : IntermediateField K Ω}
    [FiniteDimensional K F] [FiniteDimensional K M] (hle : F ≤ M) :
    towerRelDiscrTerm hle =
      let _ : NumberField ↥F := NumberField.of_module_finite K ↥F
      let _ : NumberField ↥M := NumberField.of_module_finite K ↥M
      let _ : NumberField ↥(IntermediateField.extendScalars hle) :=
        NumberField.of_ringEquiv ↥M ↥(IntermediateField.extendScalars hle)
          { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl,
            right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 ↥F) (𝓞 ↥(IntermediateField.extendScalars hle))) : ℝ) ^
        ((1 : ℝ) / ((Module.finrank K ↥M : ℝ) *
          (Module.finrank ↥F ↥(IntermediateField.extendScalars hle) : ℝ))) := by
  rw [towerRelDiscrTerm]

/-- Evaluation of `towerRelDiscrTerm` when `NumberField` instances are in scope. -/
theorem towerRelDiscrTerm_eq {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] {F M : IntermediateField K Ω}
    [FiniteDimensional K F] [FiniteDimensional K M] (hle : F ≤ M)
    [NumberField ↥F] [NumberField ↥(IntermediateField.extendScalars hle)] :
    towerRelDiscrTerm hle =
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 ↥F) (𝓞 ↥(IntermediateField.extendScalars hle))) : ℝ) ^
        ((1 : ℝ) / ((Module.finrank K ↥M : ℝ) *
          (Module.finrank ↥F ↥(IntermediateField.extendScalars hle) : ℝ))) := by
  rw [towerRelDiscrTerm_def]

/-- Every `towerRelDiscrTerm hle` is at least `1`. -/
theorem one_le_towerRelDiscrTerm {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] {F M : IntermediateField K Ω}
    [FiniteDimensional K F] [FiniteDimensional K M] (hle : F ≤ M) :
    1 ≤ towerRelDiscrTerm hle := by
  let _ : NumberField ↥F := NumberField.of_module_finite K ↥F
  let _ : NumberField ↥(IntermediateField.extendScalars hle) := numberField_extendScalars hle
  rw [towerRelDiscrTerm_eq]
  refine Real.one_le_rpow ?_ (by positivity)
  exact_mod_cast NumberField.one_le_absNorm_relDiscr ↥F ↥(IntermediateField.extendScalars hle)

/-- When $F \subseteq M$, `towerRelDiscrTerm hle` equals `(widmerDiscrTerm M F) ^ [K : ℚ]`. -/
theorem towerRelDiscrTerm_eq_widmerDiscrTerm_pow {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [CharZero Ω] [Algebra K Ω] {F M : IntermediateField K Ω}
    [FiniteDimensional K F] [FiniteDimensional K M] (hle : F ≤ M) :
    towerRelDiscrTerm hle = (widmerDiscrTerm M F) ^ Module.finrank ℚ K := by
  let _ : NumberField ↥F := NumberField.of_module_finite K ↥F
  let _ : NumberField ↥(IntermediateField.extendScalars hle) := numberField_extendScalars hle
  let _ : NumberField ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)) :=
    numberField_extendScalars (le_sup_right : F ≤ M ⊔ F)
  have hsup : M ⊔ F = M := sup_of_le_left hle
  let e : ↥(IntermediateField.extendScalars hle) ≃ₐ[↥F]
      ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)) :=
    { toFun := fun x ↦ ⟨x.1, IsConcreteLE.le_iff.mp (le_sup_left : M ≤ M ⊔ F) x.2⟩
      invFun := fun y ↦ ⟨y.1, IsConcreteLE.le_iff.mp hsup.le y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have hfin_sup : Module.finrank ℚ ↥(M ⊔ F) = Module.finrank ℚ K * Module.finrank K ↥M := by
    rw [hsup, ← finrank_field_mul ℚ K ↥M]
  rw [towerRelDiscrTerm_eq, widmerDiscrTerm_eq, absNorm_relDiscr_eq_of_algEquiv e,
    e.toLinearEquiv.finrank_eq, hfin_sup, ← Real.rpow_natCast _ (Module.finrank ℚ K),
    ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  have hk_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (finrank_field_pos ℚ K).ne'
  have hm_ne : (Module.finrank K ↥M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (finrank_field_pos K ↥M).ne'
  have hd_ne :
      (Module.finrank ↥F ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (finrank_field_pos ↥F ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F))).ne'
  push_cast; field_simp [hk_ne, hm_ne, hd_ne]

private lemma widmerDiscrTerm_sup_left {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [CharZero Ω] [Algebra K Ω] (M F : IntermediateField K Ω)
    [FiniteDimensional K M] [FiniteDimensional K F] :
    widmerDiscrTerm (M ⊔ F) F = widmerDiscrTerm M F := by
  let _ : NumberField ↥F := NumberField.of_module_finite K ↥F
  let _ : NumberField ↥(IntermediateField.extendScalars (le_sup_right : F ≤ (M ⊔ F) ⊔ F)) :=
    numberField_extendScalars (le_sup_right : F ≤ (M ⊔ F) ⊔ F)
  let _ : NumberField ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)) :=
    numberField_extendScalars (le_sup_right : F ≤ M ⊔ F)
  have hsup : (M ⊔ F) ⊔ F = M ⊔ F := by rw [sup_assoc, sup_idem]
  let e : ↥(IntermediateField.extendScalars (le_sup_right : F ≤ (M ⊔ F) ⊔ F)) ≃ₐ[↥F]
      ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)) :=
    { toFun := fun x ↦ ⟨x.1, IsConcreteLE.le_iff.mp hsup.le x.2⟩
      invFun := fun y ↦ ⟨y.1, IsConcreteLE.le_iff.mp hsup.ge y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have hfin_Q : Module.finrank ℚ ↥((M ⊔ F) ⊔ F) = Module.finrank ℚ ↥(M ⊔ F) := by rw [hsup]
  rw [widmerDiscrTerm_eq, widmerDiscrTerm_eq,
    absNorm_relDiscr_eq_of_algEquiv e, e.toLinearEquiv.finrank_eq, hfin_Q]

/-- The step-`(i + 1)` infimum
$\inf_{K_i \subsetneq M \subseteq K_{i+1}}
  \mathrm{N}_{K_i/\mathbb{Q}}(D_{M/K_i})^{1 / ([M : K][M : K_i])}$
for a tower of finite extensions `tower : ℕ → IntermediateField K Ω`. -/
noncomputable def towerStepInf {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] (tower : ℕ → IntermediateField K Ω)
    [hfin : ∀ i, FiniteDimensional K (tower i)] (i : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ (M : IntermediateField K Ω) (h : tower i < M ∧ M ≤ tower (i + 1)),
    let _ := hfin (i + 1)
    let _ : FiniteDimensional K ↥M :=
      FiniteDimensional.of_injective (IntermediateField.inclusion h.2).toLinearMap
        (IntermediateField.inclusion_injective h.2)
    x = towerRelDiscrTerm h.1.le}

/-- Unfolding lemma for `towerStepInf`. -/
theorem towerStepInf_def {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] (tower : ℕ → IntermediateField K Ω)
    [hfin : ∀ i, FiniteDimensional K (tower i)] (i : ℕ) :
    towerStepInf tower i =
      sInf {x : ℝ | ∃ (M : IntermediateField K Ω) (h : tower i < M ∧ M ≤ tower (i + 1)),
        let _ := hfin (i + 1)
        let _ : FiniteDimensional K ↥M :=
          FiniteDimensional.of_injective (IntermediateField.inclusion h.2).toLinearMap
            (IntermediateField.inclusion_injective h.2)
        x = towerRelDiscrTerm h.1.le} := by
  rw [towerStepInf]

/-- Any `M` with `tower i < M` and `M ≤ tower (i + 1)` bounds `towerStepInf tower i` above. -/
theorem towerStepInf_le_towerRelDiscrTerm {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] (tower : ℕ → IntermediateField K Ω)
    [hfin : ∀ i, FiniteDimensional K (tower i)] {i : ℕ} {M : IntermediateField K Ω}
    [FiniteDimensional K M] (hlt : tower i < M) (hle : M ≤ tower (i + 1)) :
    towerStepInf tower i ≤ towerRelDiscrTerm hlt.le := by
  rw [towerStepInf_def]
  refine csInf_le ⟨1, fun _ ⟨M', h, hx⟩ ↦ ?_⟩ ⟨M, ⟨hlt, hle⟩, rfl⟩
  let _ := hfin (i + 1); let _ := fd_of_le h.2
  exact hx ▸ one_le_towerRelDiscrTerm h.1.le

/-- When `tower i < tower (i + 1)`, `1 ≤ towerStepInf tower i`. -/
theorem one_le_towerStepInf {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] (tower : ℕ → IntermediateField K Ω)
    [hfin : ∀ i, FiniteDimensional K (tower i)] {i : ℕ} (hlt : tower i < tower (i + 1)) :
    1 ≤ towerStepInf tower i := by
  rw [towerStepInf_def]
  refine le_csInf ⟨towerRelDiscrTerm hlt.le, tower (i + 1), ⟨hlt, le_rfl⟩, rfl⟩
    fun _ ⟨M, h, hx⟩ ↦ ?_
  let _ := hfin (i + 1); let _ := fd_of_le h.2
  exact hx ▸ one_le_towerRelDiscrTerm h.1.le

/-- Membership in the supremum `⨆ i : ℕ, tower i` of a monotone sequence of intermediate fields
is equivalent to membership in some level `tower i`. -/
theorem mem_iSup_of_monotone {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {tower : ℕ → IntermediateField K Ω} (hmono : Monotone tower) {x : Ω} :
    x ∈ ⨆ i, tower i ↔ ∃ i : ℕ, x ∈ tower i := by
  let U : Subfield Ω :=
    { carrier := ⋃ i : ℕ, (tower i : Set Ω)
      mul_mem' := fun {a b} ha hb ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨max i j,
          mul_mem (IsConcreteLE.le_iff.mp (hmono (le_max_left i j)) hi)
            (IsConcreteLE.le_iff.mp (hmono (le_max_right i j)) hj)⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, one_mem (tower 0)⟩
      add_mem' := fun {a b} ha hb ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨max i j,
          add_mem (IsConcreteLE.le_iff.mp (hmono (le_max_left i j)) hi)
            (IsConcreteLE.le_iff.mp (hmono (le_max_right i j)) hj)⟩
      zero_mem' := Set.mem_iUnion.mpr ⟨0, zero_mem (tower 0)⟩
      neg_mem' := fun {a} ha ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha; exact Set.mem_iUnion.mpr ⟨i, neg_mem hi⟩
      inv_mem' := fun {a} ha ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha; exact Set.mem_iUnion.mpr ⟨i, inv_mem hi⟩ }
  let UI : IntermediateField K Ω :=
    { U with algebraMap_mem' := fun r ↦ Set.mem_iUnion.mpr ⟨0, (tower 0).algebraMap_mem r⟩ }
  have heq : (⨆ i, tower i) = UI :=
    le_antisymm (iSup_le fun i _ hy ↦ Set.mem_iUnion.mpr ⟨i, hy⟩) fun _ hy ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
      exact IsConcreteLE.le_iff.mp (le_iSup tower i) hi
  rw [heq]; exact Set.mem_iUnion

private lemma exists_le_tower_of_finiteDimensional {K Ω : Type*} [Field K] [CharZero K]
    [Field Ω] [Algebra K Ω] {tower : ℕ → IntermediateField K Ω} (hmono : Monotone tower)
    {M : IntermediateField K Ω} [FiniteDimensional K M] (hM : M ≤ ⨆ i, tower i) :
    ∃ i : ℕ, M ≤ tower i := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K M
  have hmap : K⟮(α : Ω)⟯ = M := by
    calc K⟮(α : Ω)⟯ = (K⟮α⟯).map M.val := by
          rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
      _ = (⊤ : IntermediateField K M).map M.val := by rw [hα]
      _ = M := by ext x; simp
  obtain ⟨i, hi⟩ := (mem_iSup_of_monotone hmono).mp (IsConcreteLE.le_iff.mp hM α.2)
  exact ⟨i, hmap ▸ IntermediateField.adjoin_simple_le_iff.mpr hi⟩

/-- The union `⨆ i, tower i` of a strictly increasing tower of intermediate fields over a
characteristic-zero field `K` has infinite degree (`¬ FiniteDimensional K ↥(⨆ i, tower i)`). -/
theorem not_finiteDimensional_iSup_of_strictMono {K Ω : Type*} [Field K] [CharZero K]
    [Field Ω] [Algebra K Ω] {tower : ℕ → IntermediateField K Ω} (hmono : StrictMono tower) :
    ¬ FiniteDimensional K ↥(⨆ i, tower i) := by
  intro _
  obtain ⟨i, hi⟩ := exists_le_tower_of_finiteDimensional hmono.monotone
    (le_rfl : (⨆ j, tower j) ≤ ⨆ j, tower j)
  exact (not_le_of_gt (hmono (Nat.lt_succ_self i))) ((le_iSup tower (i + 1)).trans hi)

/-- **Widmer's nested-tower criterion via Widmer's discriminant invariant**:
if $K = K_0 \subsetneq K_1 \subsetneq K_2 \subsetneq \dots$ is a strictly increasing sequence of
finite extensions of a number field $K$ inside an algebraic extension $\Omega / \mathbb{Q}$ with
`towerStepInf tower i → ∞`, then $L = \bigcup_i K_i$ satisfies Property (N), deduced from
`hasPropertyN_of_liminf_proper_widmerDiscrInvariant_eq_top`. -/
theorem hasPropertyN_of_tendsto_towerStepInf_via_widmerCriterion
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [Algebra.IsAlgebraic ℚ Ω]
    (tower : ℕ → IntermediateField K Ω) [hfin : ∀ i, FiniteDimensional K (tower i)]
    (h0 : tower 0 = ⊥) (hmono : StrictMono tower)
    (htend : Filter.Tendsto (towerStepInf tower) Filter.atTop Filter.atTop) :
    Field.HasPropertyN ((⨆ i, tower i : IntermediateField K Ω) : Set Ω) := by
  classical
  refine hasPropertyN_of_liminf_proper_widmerDiscrInvariant_eq_top (⨆ i, tower i) ?_
  refine top_unique ((Filter.le_liminf_iff' (by isBoundedDefault) (by isBoundedDefault)).mpr ?_)
  intro b hb
  cases b with
  | bot => exact Filter.Eventually.of_forall fun _ ↦ bot_le
  | top => exact absurd hb (not_lt_of_ge le_top)
  | coe r =>
    let R : ℝ := max r 1 ^ Module.finrank ℚ K
    obtain ⟨I, hI⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop R)
    rw [Filter.eventually_cofinite]
    refine ((finite_intermediateField_le_of_finiteDimensional (tower I)).preimage
        (f := Subtype.val) (fun _ _ _ _ h ↦ Subtype.ext h)).subset fun M hM ↦ ?_
    simp only [Set.mem_ofPred_eq, not_le, EReal.coe_lt_coe_iff] at hM
    let _ : FiniteDimensional K ↥M.1 := M.2.1
    refine ⟨M.2.1, ?_⟩
    have hex : ∃ j : ℕ, M.1 ≤ tower j :=
      exists_le_tower_of_finiteDimensional hmono.monotone M.2.2.2
    let j := Nat.find hex
    have hj_le : M.1 ≤ tower j := Nat.find_spec hex
    have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 ↦
      (ne_of_gt M.2.2.1) (le_bot_iff.mp (by simpa [hj0, h0] using hj_le))
    let i := j - 1
    have hij : j = i + 1 := (Nat.sub_add_cancel hj_pos).symm
    have hi_not_le : ¬ M.1 ≤ tower i := Nat.find_min hex (by omega)
    let M' : IntermediateField K Ω := M.1 ⊔ tower i
    have hM'_gt : tower i < M' :=
      lt_of_le_of_ne le_sup_right fun heq ↦ hi_not_le (le_sup_left.trans heq.symm.le)
    have hM'_le : M' ≤ tower (i + 1) := sup_le (hij ▸ hj_le) (hmono (Nat.lt_succ_self i)).le
    have hstep : towerStepInf tower i ≤ R :=
      calc towerStepInf tower i
          ≤ towerRelDiscrTerm hM'_gt.le := towerStepInf_le_towerRelDiscrTerm tower hM'_gt hM'_le
        _ = (widmerDiscrTerm M.1 (tower i)) ^ Module.finrank ℚ K := by
            rw [towerRelDiscrTerm_eq_widmerDiscrTerm_pow, widmerDiscrTerm_sup_left]
        _ ≤ (widmerDiscrInvariant M.1) ^ Module.finrank ℚ K :=
            pow_le_pow_left₀ (zero_le_one.trans (one_le_widmerDiscrTerm M.1 (tower i)))
              (widmerDiscrTerm_le_widmerDiscrInvariant M.1 (tower i)) _
        _ ≤ R :=
            pow_le_pow_left₀ (zero_le_one.trans (one_le_widmerDiscrInvariant M.1))
              (hM.le.trans (le_max_left r 1)) _
    have hi_lt : i < I := by
      by_contra hge; exact (not_lt_of_ge hstep) (hI i (le_of_not_gt hge))
    exact hj_le.trans (hmono.monotone (by omega : j ≤ I))

/-- If `E = F ⊔ K⟮α⟯` for intermediate fields `F ≤ E` over `K`, then `α` generates
`IntermediateField.extendScalars hFE` over `F`. -/
theorem adjoin_simple_extendScalars_eq_top {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {F E : IntermediateField K Ω} (hFE : F ≤ E) {α : Ω} (hE_eq : E = F ⊔ K⟮α⟯) (hαE : α ∈ E) :
    (↥F)⟮(⟨α, hαE⟩ : ↥(IntermediateField.extendScalars hFE))⟯ = ⊤ := by
  rw [eq_top_iff]; intro x _
  have hFE_α : (↥F)⟮α⟯ = IntermediateField.extendScalars hFE :=
    le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr hαE) (by
      rw [← IntermediateField.restrictScalars_le_iff K,
        IntermediateField.extendScalars_restrictScalars, hE_eq]
      exact sup_le (fun y hy ↦ ((↥F)⟮α⟯).algebraMap_mem ⟨y, hy⟩)
        (IntermediateField.adjoin_simple_le_iff.mpr
          (IntermediateField.mem_adjoin_simple_self ↥F α)))
  have hx_mem : (x : Ω) ∈
      ((↥F)⟮(⟨α, hαE⟩ : ↥(IntermediateField.extendScalars hFE))⟯).map
        (IntermediateField.extendScalars hFE).val := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; exact hFE_α.symm ▸ x.2
  obtain ⟨y, hy, hyx⟩ := hx_mem
  rwa [Subtype.ext hyx] at hy

/-- **Direct tower proof of Widmer's nested-tower criterion**:
choosing the maximal tower field $K_{i_0}$ not containing $\alpha$ and applying
`silverman_simplified_lower_bound` bounds $i_0$ uniformly in terms of $X$, placing all elements
of $L$ of height at most $X$ inside a single number field $K_I$ and concluding by Northcott's
theorem (`Field.hasPropertyN_numberField`). -/
theorem hasPropertyN_of_tendsto_towerStepInf_direct
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    (tower : ℕ → IntermediateField K Ω) [hfin : ∀ i, FiniteDimensional K (tower i)]
    (h0 : tower 0 = ⊥) (hmono : StrictMono tower)
    (htend : Filter.Tendsto (towerStepInf tower) Filter.atTop Filter.atTop) :
    Field.HasPropertyN ((⨆ i, tower i : IntermediateField K Ω) : Set Ω) := by
  classical
  rw [Field.hasPropertyN_iff]
  have halg : ∀ α ∈ ((⨆ i, tower i : IntermediateField K Ω) : Set Ω), IsAlgebraic ℚ α := by
    intro α hαL
    obtain ⟨j, hj⟩ := (mem_iSup_of_monotone hmono.monotone).mp hαL
    exact (hasPropertyN_coe_intermediateField (tower j)).isAlgebraic_of_mem hj
  refine ⟨halg, fun X _ ↦ ?_⟩
  let R : ℝ := (2 * X) ^ (2 * Module.finrank ℚ K)
  obtain ⟨I, hI⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop R)
  refine ((hasPropertyN_coe_intermediateField (tower I)).finite_le X).subset
    fun α ⟨hαL, hαX⟩ ↦ ⟨?_, hαX⟩
  by_cases hα0 : α ∈ (⊥ : IntermediateField K Ω)
  · exact IsConcreteLE.le_iff.mp (hmono.monotone (Nat.zero_le I)) (h0.symm ▸ hα0)
  · have hex : ∃ j : ℕ, α ∈ tower j := (mem_iSup_of_monotone hmono.monotone).mp hαL
    let j := Nat.find hex
    have hj_mem : α ∈ tower j := Nat.find_spec hex
    have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 ↦ hα0 (h0 ▸ hj0 ▸ hj_mem)
    let i₀ := j - 1
    have hij : j = i₀ + 1 := (Nat.sub_add_cancel hj_pos).symm
    have hi₀_not : α ∉ tower i₀ := Nat.find_min hex (by omega)
    have hα_succ : α ∈ tower (i₀ + 1) := hij ▸ hj_mem
    let _ : NumberField ↥(tower (i₀ + 1)) := NumberField.of_module_finite K ↥(tower (i₀ + 1))
    have hα_int_K : IsIntegral K α :=
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ)
        (⟨α, hα_succ⟩ : ↥(tower (i₀ + 1)))).isIntegral.map
          ((tower (i₀ + 1)).val.restrictScalars ℚ)).tower_top
    let _ : FiniteDimensional K ↥K⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα_int_K
    let F := tower i₀
    let M : IntermediateField K Ω := F ⊔ K⟮α⟯
    have hαM : α ∈ M := IsConcreteLE.le_iff.mp (le_sup_right : K⟮α⟯ ≤ M)
      (IntermediateField.mem_adjoin_simple_self K α)
    have hFM_lt : F < M :=
      lt_of_le_of_ne le_sup_left fun heq ↦ hi₀_not (by change α ∈ F; rwa [heq])
    have hM_le : M ≤ tower (i₀ + 1) :=
      sup_le (hmono (Nat.lt_succ_self i₀)).le (IntermediateField.adjoin_simple_le_iff.mpr hα_succ)
    let _ : NumberField ↥F := NumberField.of_module_finite K ↥F
    let _ : NumberField ↥(IntermediateField.extendScalars hFM_lt.le) :=
      numberField_extendScalars hFM_lt.le
    let γ : ↥(IntermediateField.extendScalars hFM_lt.le) := ⟨α, hαM⟩
    have hsil := silverman_simplified_lower_bound
      (adjoin_simple_extendScalars_eq_top hFM_lt.le rfl hαM)
    rw [show NumberField.absMulHeight₁ γ = NumberField.absMulHeight₁ α from
      (NumberField.absMulHeight₁_map
        ((IntermediateField.extendScalars hFM_lt.le).val :
          ↥(IntermediateField.extendScalars hFM_lt.le) →+* Ω) γ).symm] at hsil
    have hsil2 :
        (Ideal.absNorm (TauCeti.relDiscr (𝓞 ↥F)
            (𝓞 ↥(IntermediateField.extendScalars hFM_lt.le))) : ℝ) ^
          ((1 : ℝ) / (2 * (Module.finrank ℚ ↥F : ℝ) *
            (Module.finrank ↥F ↥(IntermediateField.extendScalars hFM_lt.le) : ℝ) ^ 2)) ≤
          2 * X := by linarith [hsil, hαX]
    have hpow_le : towerRelDiscrTerm hFM_lt.le ≤ R := by
      let _ : IsScalarTower ℚ ↥F ↥(IntermediateField.extendScalars hFM_lt.le) :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have hfin_cast : (Module.finrank ℚ ↥F : ℝ) *
          (Module.finrank ↥F ↥(IntermediateField.extendScalars hFM_lt.le) : ℝ) =
          (Module.finrank ℚ K : ℝ) * (Module.finrank K ↥M : ℝ) := by
        exact_mod_cast (finrank_field_mul ℚ ↥F
          ↥(IntermediateField.extendScalars hFM_lt.le)).trans (finrank_field_mul ℚ K ↥M).symm
      have hk_ne : (Module.finrank ℚ K : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (finrank_field_pos ℚ K).ne'
      have hexp : (1 : ℝ) / ((Module.finrank K ↥M : ℝ) *
          (Module.finrank ↥F ↥(IntermediateField.extendScalars hFM_lt.le) : ℝ)) =
          ((1 : ℝ) / (2 * (Module.finrank ℚ ↥F : ℝ) *
            (Module.finrank ↥F ↥(IntermediateField.extendScalars hFM_lt.le) : ℝ) ^ 2)) *
            ((2 * Module.finrank ℚ K : ℕ) : ℝ) := by
        rw [sq, show 2 * (Module.finrank ℚ ↥F : ℝ) *
            ((Module.finrank ↥F ↥(IntermediateField.extendScalars hFM_lt.le) : ℝ) *
              (Module.finrank ↥F ↥(IntermediateField.extendScalars hFM_lt.le) : ℝ)) =
            2 * ((Module.finrank ℚ ↥F : ℝ) *
              (Module.finrank ↥F ↥(IntermediateField.extendScalars hFM_lt.le) : ℝ)) *
              (Module.finrank ↥F ↥(IntermediateField.extendScalars hFM_lt.le) : ℝ) by ring,
          hfin_cast, Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hk_ne]
      rw [towerRelDiscrTerm_eq, hexp, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) hsil2 _
    have hstep : towerStepInf tower i₀ ≤ R :=
      (towerStepInf_le_towerRelDiscrTerm tower hFM_lt hM_le).trans hpow_le
    have hi₀_lt : i₀ < I := by
      by_contra hge; exact (not_lt_of_ge hstep) (hI i₀ (le_of_not_gt hge))
    exact IsConcreteLE.le_iff.mp (hmono.monotone (by omega : i₀ + 1 ≤ I)) hα_succ

/-- **Widmer's nested-tower criterion**: for any number field $K$ and strictly increasing tower
$K = K_0 \subsetneq K_1 \subsetneq \dots$ of finite extensions inside a characteristic-zero
extension $\Omega / K$, if `towerStepInf tower i → ∞`, then $L = \bigcup_i K_i$ satisfies
Property (N). -/
theorem hasPropertyN_of_tendsto_towerStepInf
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    (tower : ℕ → IntermediateField K Ω) [hfin : ∀ i, FiniteDimensional K (tower i)]
    (h0 : tower 0 = ⊥) (hmono : StrictMono tower)
    (htend : Filter.Tendsto (towerStepInf tower) Filter.atTop Filter.atTop) :
    Field.HasPropertyN ((⨆ i, tower i : IntermediateField K Ω) : Set Ω) :=
  hasPropertyN_of_tendsto_towerStepInf_direct tower h0 hmono htend

end NestedTowerCriterion

end Papers.arxiv_2310_11337
