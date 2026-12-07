module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaas Pieter Hart, "Many subalgebras of
   $\mathcal{P}(\omega)/\mathit{fin}$", arXiv:2303.08491 (v4), https://arxiv.org/abs/2303.08491,
   DOI: https://doi.org/10.1016/j.topol.2025.109280. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08491.CocountableSections

import PaperLib.SetTheory.Descriptive.TotallyImperfect
import Mathlib.Analysis.Real.Cardinality

/-!
# Continuum-Fold Enumerations and Transfinite Recursion for $\{V\} \cup \{A_\alpha\}$

This module formalizes the continuum-fold enumerations and transfinite recursion constructing the
quadruple sequence `(a_t, b_t, u_t, v_t)` and sets `V` and `{A_α : α ∈ 𝔠}` from Section 3 of
Klaas Pieter Hart, *Many subalgebras of $\mathcal{P}(\omega)/\mathit{fin}$*
(`arXiv:2303.08491v4`):

1. **Rationals in `[0, 1]` (`Papers.arxiv_2303_08491.ratUnitInterval`)**: the countable subset of
   rational points in `unitInterval`, containing `0` and `1` and having cardinality `< 𝔠`.
2. **Continuum-fold enumerations (`UncountableImageF`, `UncountableClosed`, `pairEquiv`, `enumF`,
   `enumClosed`)**: surjective enumerations of `{f : CocountableIntervalMap // #f.imageS = 𝔠}` and
   `{F : Set unitInterval // IsClosed F ∧ ¬ F.Countable}` in which every element appears `𝔠` times.
3. **Transfinite construction (`bernsteinFamilySeq`, `bernsteinFamilyV`, `bernsteinFamilyA`)**:
   recursion along `Cardinal.continuum.{0}.ord.ToType` selecting four mutually distinct irrational
   points `(a, b, u, v)` at each stage `(α, β)` avoiding all previously chosen points, ensuring
   `a ∈ C(f_β)` with `u = f_β(a)` and `b, v ∈ F_β`.

## Main declarations

- `Papers.arxiv_2303_08491.ratUnitInterval`,
  `Papers.arxiv_2303_08491.zero_mem_ratUnitInterval`,
  `Papers.arxiv_2303_08491.one_mem_ratUnitInterval`,
  `Papers.arxiv_2303_08491.countable_ratUnitInterval`,
  `Papers.arxiv_2303_08491.card_ratUnitInterval_le_aleph0`,
  `Papers.arxiv_2303_08491.card_ratUnitInterval_lt_continuum`.
- `Papers.arxiv_2303_08491.UncountableImageF`,
  `Papers.arxiv_2303_08491.UncountableClosed`,
  `Papers.arxiv_2303_08491.pairEquiv`,
  `Papers.arxiv_2303_08491.enumF`,
  `Papers.arxiv_2303_08491.enumClosed`,
  `Papers.arxiv_2303_08491.card_preimage_enumF`,
  `Papers.arxiv_2303_08491.card_preimage_enumClosed`.
- `Papers.arxiv_2303_08491.bernsteinFamilyPrev`,
  `Papers.arxiv_2303_08491.bernsteinFamilyStep`,
  `Papers.arxiv_2303_08491.bernsteinFamilySeq`,
  `Papers.arxiv_2303_08491.bernsteinFamilyV`,
  `Papers.arxiv_2303_08491.bernsteinFamilyA`.

## Source correspondence

- `many-subalgebras.tex` (`arXiv:2303.08491v4`):
  - Section 3, lines 265--311 (Proposition 3.1, enumerations and transfinite recursion):
    `ratUnitInterval`, `UncountableImageF`, `UncountableClosed`, `pairEquiv`, `enumF`,
    `enumClosed`, `bernsteinFamilyPrev`, `bernsteinFamilyStep`, `bernsteinFamilySeq`,
    `bernsteinFamilyV`, `bernsteinFamilyA`.
-/

public section

namespace Papers.arxiv_2303_08491

open Descriptive Function Set TopologicalSpace
open scoped Cardinal Topology

/-! ### 1. Rationals in `[0, 1]` -/

/-- The subset of rational points in `unitInterval`. -/
@[expose] def ratUnitInterval : Set unitInterval :=
  {x : unitInterval | ∃ q : ℚ, (q : ℝ) = (x : ℝ)}

/-- Definitional unfolding of `ratUnitInterval`. -/
lemma ratUnitInterval_def :
    ratUnitInterval = {x : unitInterval | ∃ q : ℚ, (q : ℝ) = (x : ℝ)} :=
  rfl

@[simp, grind =]
theorem mem_ratUnitInterval_iff {x : unitInterval} :
    x ∈ ratUnitInterval ↔ ∃ q : ℚ, (q : ℝ) = (x : ℝ) :=
  Iff.rfl

/-- `0` belongs to `ratUnitInterval`. -/
@[grind .]
theorem zero_mem_ratUnitInterval : (0 : unitInterval) ∈ ratUnitInterval :=
  ⟨0, by simp⟩

/-- `1` belongs to `ratUnitInterval`. -/
@[grind .]
theorem one_mem_ratUnitInterval : (1 : unitInterval) ∈ ratUnitInterval :=
  ⟨1, by simp⟩

/-- The set `ratUnitInterval` of rationals in `[0, 1]` is countable. -/
theorem countable_ratUnitInterval : ratUnitInterval.Countable := by
  classical
  let toRat : ratUnitInterval → ℚ := fun x ↦ (mem_ratUnitInterval_iff.mp x.2).choose
  have hinj : Injective toRat := by
    intro x₁ x₂ h
    apply Subtype.ext
    apply Subtype.ext
    have h₁ : (toRat x₁ : ℝ) = (x₁.1 : ℝ) := (mem_ratUnitInterval_iff.mp x₁.2).choose_spec
    have h₂ : (toRat x₂ : ℝ) = (x₂.1 : ℝ) := (mem_ratUnitInterval_iff.mp x₂.2).choose_spec
    have hq : (toRat x₁ : ℝ) = (toRat x₂ : ℝ) := congrArg Rat.cast h
    exact h₁.symm.trans (hq.trans h₂)
  exact hinj.countable

/-- The set `ratUnitInterval` has cardinality at most `ℵ₀`. -/
theorem card_ratUnitInterval_le_aleph0 : #ratUnitInterval ≤ ℵ₀ :=
  countable_ratUnitInterval.le_aleph0

/-- The set `ratUnitInterval` has cardinality strictly less than `𝔠`. -/
theorem card_ratUnitInterval_lt_continuum : #ratUnitInterval < 𝔠 :=
  card_ratUnitInterval_le_aleph0.trans_lt Cardinal.aleph0_lt_continuum

/-! ### 2. Continuum-fold enumerations -/

/-- Maps in `CocountableIntervalMap` whose moved-point image `f[S(f)]` has cardinality `𝔠`. -/
@[expose] def UncountableImageF : Type :=
  {f : CocountableIntervalMap // #f.imageS = 𝔠}

/-- Definitional unfolding of `UncountableImageF`. -/
lemma uncountableImageF_def :
    UncountableImageF = {f : CocountableIntervalMap // #f.imageS = 𝔠} :=
  rfl

/-- Underlying `CocountableIntervalMap` of an element of `UncountableImageF`. -/
@[expose] def UncountableImageF.toMap (f : UncountableImageF) : CocountableIntervalMap :=
  f.1

/-- Definitional unfolding of `UncountableImageF.toMap`. -/
lemma UncountableImageF.toMap_def (f : UncountableImageF) : f.toMap = f.1 :=
  rfl

@[simp, grind =]
lemma UncountableImageF.toMap_mk (f : CocountableIntervalMap) (hf : #f.imageS = 𝔠) :
    UncountableImageF.toMap ⟨f, hf⟩ = f :=
  rfl

/-- Every element of `UncountableImageF` has moved-point image of cardinality `𝔠`. -/
lemma UncountableImageF.card_imageS (f : UncountableImageF) : #f.toMap.imageS = 𝔠 :=
  f.2

/-- Extensionality for `UncountableImageF`. -/
@[ext]
lemma UncountableImageF.ext {f₁ f₂ : UncountableImageF} (h : f₁.toMap = f₂.toMap) : f₁ = f₂ :=
  Subtype.ext h

/-- `UncountableImageF` is nonempty, witnessed by `CocountableIntervalMap.symm`. -/
instance instNonemptyUncountableImageF : Nonempty UncountableImageF :=
  ⟨⟨CocountableIntervalMap.symm, CocountableIntervalMap.card_imageS_symm⟩⟩

private lemma not_countable_univ_unitInterval : ¬ (univ : Set unitInterval).Countable := by
  intro h
  have hle : #(univ : Set unitInterval) ≤ ℵ₀ := h.le_aleph0
  rw [Cardinal.mk_univ, Cardinal.mk_unitInterval] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

/-- Uncountable closed subsets of `unitInterval`. -/
@[expose] def UncountableClosed : Type :=
  {F : Set unitInterval // IsClosed F ∧ ¬ F.Countable}

/-- Definitional unfolding of `UncountableClosed`. -/
lemma uncountableClosed_def :
    UncountableClosed = {F : Set unitInterval // IsClosed F ∧ ¬ F.Countable} :=
  rfl

/-- Underlying subset of `unitInterval` of an element of `UncountableClosed`. -/
@[expose] def UncountableClosed.carrier (F : UncountableClosed) : Set unitInterval :=
  F.1

/-- Definitional unfolding of `UncountableClosed.carrier`. -/
lemma UncountableClosed.carrier_def (F : UncountableClosed) : F.carrier = F.1 :=
  rfl

@[simp, grind =]
lemma UncountableClosed.carrier_mk (F : Set unitInterval) (h : IsClosed F ∧ ¬ F.Countable) :
    UncountableClosed.carrier ⟨F, h⟩ = F :=
  rfl

/-- Every element of `UncountableClosed` is closed in `unitInterval`. -/
lemma UncountableClosed.isClosed (F : UncountableClosed) : IsClosed F.carrier :=
  F.2.1

/-- Every element of `UncountableClosed` is uncountable. -/
lemma UncountableClosed.not_countable (F : UncountableClosed) : ¬ F.carrier.Countable :=
  F.2.2

/-- Extensionality for `UncountableClosed`. -/
@[ext]
lemma UncountableClosed.ext {F₁ F₂ : UncountableClosed} (h : F₁.carrier = F₂.carrier) :
    F₁ = F₂ :=
  Subtype.ext h

/-- `UncountableClosed` is nonempty, witnessed by `Set.univ`. -/
instance instNonemptyUncountableClosed : Nonempty UncountableClosed :=
  ⟨⟨univ, isClosed_univ, not_countable_univ_unitInterval⟩⟩

/-- Bijection between `Cardinal.continuum.{0}.ord.ToType` and its square. -/
noncomputable def pairEquiv :
    Cardinal.continuum.{0}.ord.ToType ≃
      Cardinal.continuum.{0}.ord.ToType × Cardinal.continuum.{0}.ord.ToType :=
  (Cardinal.eq.mp <| by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_ord_toType,
      Cardinal.continuum_mul_self]).some

/-- Existence of a surjective enumeration of `UncountableImageF` indexed by
`Cardinal.continuum.{0}.ord.ToType`. -/
lemma exists_surjective_uncountableImageF :
    ∃ enum : Cardinal.continuum.{0}.ord.ToType → UncountableImageF,
      Function.Surjective enum := by
  let g : UncountableImageF → CocountableIntervalMap := UncountableImageF.toMap
  have hg_inj : Injective g := fun _ _ h ↦ UncountableImageF.ext h
  have hle : #UncountableImageF ≤ #(Cardinal.continuum.{0}.ord.ToType) := by
    rw [Cardinal.mk_ord_toType 𝔠]
    exact (Cardinal.mk_le_of_injective hg_inj).trans card_cocountableIntervalMap_le_continuum
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hle
  exact ⟨Function.invFun f, Function.invFun_surjective f.injective⟩

/-- Enumeration of `UncountableImageF` indexed by `Cardinal.continuum.{0}.ord.ToType` in which
every element appears `𝔠` times. -/
noncomputable def enumF : Cardinal.continuum.{0}.ord.ToType → UncountableImageF :=
  fun β ↦ exists_surjective_uncountableImageF.choose (pairEquiv β).1

/-- Definitional unfolding of `enumF`. -/
lemma enumF_def :
    enumF = fun β ↦ exists_surjective_uncountableImageF.choose (pairEquiv β).1 := by
  rfl

/-- `enumF` surjects onto `UncountableImageF`. -/
theorem surjective_enumF : Function.Surjective enumF := by
  intro f
  obtain ⟨γ, hγ⟩ := exists_surjective_uncountableImageF.choose_spec f
  refine ⟨pairEquiv.symm (γ, γ), ?_⟩
  simp [enumF, hγ]

/-- Every element of `UncountableImageF` occurs `𝔠` times in `enumF`. -/
theorem card_preimage_enumF (f : UncountableImageF) :
    #{β : Cardinal.continuum.{0}.ord.ToType | enumF β = f} = 𝔠 := by
  apply le_antisymm
  · exact (Cardinal.mk_set_le _).trans_eq (Cardinal.mk_ord_toType 𝔠)
  · obtain ⟨γ, hγ⟩ := exists_surjective_uncountableImageF.choose_spec f
    let inj : Cardinal.continuum.{0}.ord.ToType →
        {β : Cardinal.continuum.{0}.ord.ToType | enumF β = f} :=
      fun δ ↦ ⟨pairEquiv.symm (γ, δ), by simp [enumF, hγ]⟩
    have hinj : Injective inj := fun δ₁ δ₂ h ↦ by
      have hsub : pairEquiv.symm (γ, δ₁) = pairEquiv.symm (γ, δ₂) := congrArg Subtype.val h
      exact congrArg Prod.snd (pairEquiv.symm.injective hsub)
    exact (Cardinal.mk_ord_toType 𝔠).symm.trans_le (Cardinal.mk_le_of_injective hinj)

/-- Existence of a surjective enumeration of `UncountableClosed` indexed by
`Cardinal.continuum.{0}.ord.ToType`. -/
lemma exists_surjective_uncountableClosed :
    ∃ enum : Cardinal.continuum.{0}.ord.ToType → UncountableClosed,
      Function.Surjective enum := by
  let g : UncountableClosed → {F : Set unitInterval | IsClosed F} := fun F ↦ ⟨F.carrier, F.isClosed⟩
  have hg_inj : Injective g := fun _ _ h ↦
    UncountableClosed.ext (congrArg (fun s : {F : Set unitInterval | IsClosed F} ↦ s.1) h)
  have hle : #UncountableClosed ≤ #(Cardinal.continuum.{0}.ord.ToType) := by
    rw [Cardinal.mk_ord_toType 𝔠]
    exact (Cardinal.mk_le_of_injective hg_inj).trans (card_isClosed_le_continuum unitInterval)
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hle
  exact ⟨Function.invFun f, Function.invFun_surjective f.injective⟩

/-- Enumeration of `UncountableClosed` indexed by `Cardinal.continuum.{0}.ord.ToType` in which
every element appears `𝔠` times. -/
noncomputable def enumClosed : Cardinal.continuum.{0}.ord.ToType → UncountableClosed :=
  fun β ↦ exists_surjective_uncountableClosed.choose (pairEquiv β).1

/-- Definitional unfolding of `enumClosed`. -/
lemma enumClosed_def :
    enumClosed = fun β ↦ exists_surjective_uncountableClosed.choose (pairEquiv β).1 := by
  rfl

/-- `enumClosed` surjects onto `UncountableClosed`. -/
theorem surjective_enumClosed : Function.Surjective enumClosed := by
  intro F
  obtain ⟨γ, hγ⟩ := exists_surjective_uncountableClosed.choose_spec F
  refine ⟨pairEquiv.symm (γ, γ), ?_⟩
  simp [enumClosed, hγ]

/-- Every element of `UncountableClosed` occurs `𝔠` times in `enumClosed`. -/
theorem card_preimage_enumClosed (F : UncountableClosed) :
    #{β : Cardinal.continuum.{0}.ord.ToType | enumClosed β = F} = 𝔠 := by
  apply le_antisymm
  · exact (Cardinal.mk_set_le _).trans_eq (Cardinal.mk_ord_toType 𝔠)
  · obtain ⟨γ, hγ⟩ := exists_surjective_uncountableClosed.choose_spec F
    let inj : Cardinal.continuum.{0}.ord.ToType →
        {β : Cardinal.continuum.{0}.ord.ToType | enumClosed β = F} :=
      fun δ ↦ ⟨pairEquiv.symm (γ, δ), by simp [enumClosed, hγ]⟩
    have hinj : Injective inj := fun δ₁ δ₂ h ↦ by
      have hsub : pairEquiv.symm (γ, δ₁) = pairEquiv.symm (γ, δ₂) := congrArg Subtype.val h
      exact congrArg Prod.snd (pairEquiv.symm.injective hsub)
    exact (Cardinal.mk_ord_toType 𝔠).symm.trans_le (Cardinal.mk_le_of_injective hinj)

/-! ### 3. Transfinite construction of `V` and `{A_α}` -/

/-- The avoidance set `P` at stage `t` of the recursion: `ratUnitInterval` together with all
four points chosen at earlier stages `s < t`. -/
def bernsteinFamilyPrev (t : Cardinal.continuum.{0}.ord.ToType)
    (prev : ∀ s : Cardinal.continuum.{0}.ord.ToType, s < t → Fin 4 → unitInterval) :
    Set unitInterval :=
  ratUnitInterval ∪
    range (fun p : {s : Cardinal.continuum.{0}.ord.ToType // s < t} × Fin 4 ↦ prev p.1.1 p.1.2 p.2)

/-- Definitional unfolding of `bernsteinFamilyPrev`. -/
lemma bernsteinFamilyPrev_def (t : Cardinal.continuum.{0}.ord.ToType)
    (prev : ∀ s : Cardinal.continuum.{0}.ord.ToType, s < t → Fin 4 → unitInterval) :
    bernsteinFamilyPrev t prev =
      ratUnitInterval ∪
        range (fun p : {s : Cardinal.continuum.{0}.ord.ToType // s < t} × Fin 4 ↦
          prev p.1.1 p.1.2 p.2) := by
  rfl

private lemma card_bernsteinFamilyPrev_lt_continuum (t : Cardinal.continuum.{0}.ord.ToType)
    (prev : ∀ s : Cardinal.continuum.{0}.ord.ToType, s < t → Fin 4 → unitInterval) :
    #(bernsteinFamilyPrev t prev) < 𝔠 := by
  have hι : #{s : Cardinal.continuum.{0}.ord.ToType // s < t} < 𝔠 :=
    card_Iio_continuum_ord_toType_lt t
  have hfin : #(Fin 4) < 𝔠 := by
    rw [Cardinal.mk_fintype, Fintype.card_fin]
    exact Cardinal.nat_lt_continuum 4
  have hprod : #({s : Cardinal.continuum.{0}.ord.ToType // s < t} × Fin 4) < 𝔠 := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hι hfin
  have hrange :
      #(range (fun p : {s : Cardinal.continuum.{0}.ord.ToType // s < t} × Fin 4 ↦
        prev p.1.1 p.1.2 p.2)) < 𝔠 :=
    Cardinal.mk_range_le.trans_lt hprod
  calc
    #(bernsteinFamilyPrev t prev)
      ≤ #ratUnitInterval +
          #(range (fun p : {s : Cardinal.continuum.{0}.ord.ToType // s < t} × Fin 4 ↦
            prev p.1.1 p.1.2 p.2)) := Cardinal.mk_union_le _ _
    _ < 𝔠 :=
      Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum card_ratUnitInterval_lt_continuum hrange

/-- Existence of the four distinct points `(a, b, u, v)` at stage `t` outside
`bernsteinFamilyPrev t prev`. -/
lemma bernsteinFamilyStep_exists (t : Cardinal.continuum.{0}.ord.ToType)
    (prev : ∀ s : Cardinal.continuum.{0}.ord.ToType, s < t → Fin 4 → unitInterval) :
    ∃ x : Fin 4 → unitInterval,
      (∀ i, x i ∉ bernsteinFamilyPrev t prev) ∧
      Pairwise (fun i j ↦ x i ≠ x j) ∧
      x 0 ∈ (enumF (pairEquiv t).2).toMap.chosenSection ∧
      (∀ ha : x 0 ∈ (enumF (pairEquiv t).2).toMap.dom,
        (enumF (pairEquiv t).2).toMap.apply (x 0) ha = x 2) ∧
      x 1 ∈ (enumClosed (pairEquiv t).2).carrier ∧
      x 3 ∈ (enumClosed (pairEquiv t).2).carrier := by
  let P := bernsteinFamilyPrev t prev
  let f : CocountableIntervalMap := (enumF (pairEquiv t).2).toMap
  let F : Set unitInterval := (enumClosed (pairEquiv t).2).carrier
  have hP : #P < 𝔠 := card_bernsteinFamilyPrev_lt_continuum t prev
  obtain ⟨a, haC, haP, haApply⟩ :=
    f.exists_mem_chosenSection_notMem_and_apply_notMem (enumF (pairEquiv t).2).card_imageS hP
  have haDom : a ∈ f.dom := f.chosenSection_subset_dom haC
  let u : unitInterval := f.apply a haDom
  have huP : u ∉ P := (haApply haDom).1
  have hua : u ≠ a := (haApply haDom).2
  let Q : Set unitInterval := insert a (insert u P)
  have hQ : #Q < 𝔠 := by
    have hP1 : #(insert u P : Set unitInterval) < 𝔠 :=
      (Cardinal.mk_insert_le).trans_lt <|
        Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hP
          (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum)
    exact (Cardinal.mk_insert_le).trans_lt <|
      Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hP1
        (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum)
  have hF : #F = 𝔠 :=
    card_eq_continuum_of_isClosed_not_countable
      (enumClosed (pairEquiv t).2).isClosed (enumClosed (pairEquiv t).2).not_countable
  have hdiff_inf : (F \ Q).Infinite := by
    intro hfin
    have hdiff_lt : #(F \ Q : Set unitInterval) < 𝔠 :=
      (@Cardinal.lt_aleph0_of_finite _ hfin.to_subtype).trans_le Cardinal.aleph0_le_continuum
    have hF_lt : #F < 𝔠 := by
      calc
        #F = #(F ∩ Q ∪ F \ Q : Set unitInterval) := by rw [Set.inter_union_sdiff]
        _ ≤ #(F ∩ Q : Set unitInterval) + #(F \ Q : Set unitInterval) := Cardinal.mk_union_le _ _
        _ ≤ #Q + #(F \ Q : Set unitInterval) :=
          add_le_add (Cardinal.mk_le_mk_of_subset inter_subset_right) le_rfl
        _ < 𝔠 := Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hQ hdiff_lt
    exact hF_lt.ne hF
  obtain ⟨b, ⟨hbF, hbQ⟩, v, ⟨hvF, hvQ⟩, hbv⟩ := hdiff_inf.nontrivial
  have hba : b ≠ a := fun h ↦ hbQ (h ▸ mem_insert a _)
  have hbu : b ≠ u := fun h ↦ hbQ (mem_insert_of_mem a (h ▸ mem_insert u P))
  have hbP : b ∉ P := fun h ↦ hbQ (mem_insert_of_mem a (mem_insert_of_mem u h))
  have hva : v ≠ a := fun h ↦ hvQ (h ▸ mem_insert a _)
  have hvu : v ≠ u := fun h ↦ hvQ (mem_insert_of_mem a (h ▸ mem_insert u P))
  have hvP : v ∉ P := fun h ↦ hvQ (mem_insert_of_mem a (mem_insert_of_mem u h))
  let x : Fin 4 → unitInterval
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => u
    | ⟨3, _⟩ => v
  refine ⟨x, ?_, ?_, haC, fun _ ↦ rfl, hbF, hvF⟩
  · intro i
    rcases i with ⟨i, hi⟩
    interval_cases i
    · exact haP
    · exact hbP
    · exact huP
    · exact hvP
  · intro i j hij
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j
    · exact (hij rfl).elim
    · exact hba.symm
    · exact hua.symm
    · exact hva.symm
    · exact hba
    · exact (hij rfl).elim
    · exact hbu
    · exact hbv
    · exact hua
    · exact hbu.symm
    · exact (hij rfl).elim
    · exact hvu.symm
    · exact hva
    · exact hbv.symm
    · exact hvu
    · exact (hij rfl).elim

/-- Transfinite step selecting `(a, b, u, v)` at stage `t`. -/
noncomputable def bernsteinFamilyStep (t : Cardinal.continuum.{0}.ord.ToType)
    (prev : ∀ s : Cardinal.continuum.{0}.ord.ToType, s < t → Fin 4 → unitInterval) :
    Fin 4 → unitInterval :=
  (bernsteinFamilyStep_exists t prev).choose

/-- Definitional unfolding of `bernsteinFamilyStep`. -/
lemma bernsteinFamilyStep_def (t : Cardinal.continuum.{0}.ord.ToType)
    (prev : ∀ s : Cardinal.continuum.{0}.ord.ToType, s < t → Fin 4 → unitInterval) :
    bernsteinFamilyStep t prev = (bernsteinFamilyStep_exists t prev).choose := by
  rfl

/-- Transfinite sequence of quadruples `(a_t, b_t, u_t, v_t)` constructed along
`Cardinal.continuum.{0}.ord.ToType`. -/
noncomputable def bernsteinFamilySeq :
    Cardinal.continuum.{0}.ord.ToType → Fin 4 → unitInterval :=
  WellFoundedLT.fix bernsteinFamilyStep

/-- Definitional unfolding of `bernsteinFamilySeq`. -/
lemma bernsteinFamilySeq_def :
    bernsteinFamilySeq = WellFoundedLT.fix bernsteinFamilyStep := by
  rfl

/-- Unfolding equation for `bernsteinFamilySeq`. -/
lemma bernsteinFamilySeq_eq (t : Cardinal.continuum.{0}.ord.ToType) :
    bernsteinFamilySeq t = bernsteinFamilyStep t (fun s _ ↦ bernsteinFamilySeq s) :=
  WellFoundedLT.fix_eq bernsteinFamilyStep t

/-- At stage `t`, `bernsteinFamilySeq t i` avoids `bernsteinFamilyPrev t`. -/
theorem bernsteinFamilySeq_notMem_prev (t : Cardinal.continuum.{0}.ord.ToType) (i : Fin 4) :
    bernsteinFamilySeq t i ∉ bernsteinFamilyPrev t (fun s _ ↦ bernsteinFamilySeq s) := by
  rw [bernsteinFamilySeq_eq, bernsteinFamilyStep_def]
  exact (bernsteinFamilyStep_exists t (fun s _ ↦ bernsteinFamilySeq s)).choose_spec.1 i

/-- The four coordinates of `bernsteinFamilySeq t` are pairwise distinct. -/
theorem bernsteinFamilySeq_pairwise_ne (t : Cardinal.continuum.{0}.ord.ToType) :
    Pairwise (fun i j ↦ bernsteinFamilySeq t i ≠ bernsteinFamilySeq t j) := by
  rw [bernsteinFamilySeq_eq, bernsteinFamilyStep_def]
  exact (bernsteinFamilyStep_exists t (fun s _ ↦ bernsteinFamilySeq s)).choose_spec.2.1

/-- Coordinate `0` of `bernsteinFamilySeq t` belongs to the chosen section of `f_β`. -/
theorem bernsteinFamilySeq_zero_mem_chosenSection (t : Cardinal.continuum.{0}.ord.ToType) :
    bernsteinFamilySeq t 0 ∈ (enumF (pairEquiv t).2).toMap.chosenSection := by
  rw [bernsteinFamilySeq_eq, bernsteinFamilyStep_def]
  exact (bernsteinFamilyStep_exists t (fun s _ ↦ bernsteinFamilySeq s)).choose_spec.2.2.1

/-- `f_β` maps coordinate `0` of `bernsteinFamilySeq t` to coordinate `2`. -/
theorem bernsteinFamilySeq_apply_zero_eq_two (t : Cardinal.continuum.{0}.ord.ToType) :
    ∀ ha : bernsteinFamilySeq t 0 ∈ (enumF (pairEquiv t).2).toMap.dom,
      (enumF (pairEquiv t).2).toMap.apply (bernsteinFamilySeq t 0) ha =
        bernsteinFamilySeq t 2 := by
  rw [bernsteinFamilySeq_eq, bernsteinFamilyStep_def]
  exact (bernsteinFamilyStep_exists t (fun s _ ↦ bernsteinFamilySeq s)).choose_spec.2.2.2.1

/-- Coordinate `1` of `bernsteinFamilySeq t` belongs to `F_β`. -/
theorem bernsteinFamilySeq_one_mem_closed (t : Cardinal.continuum.{0}.ord.ToType) :
    bernsteinFamilySeq t 1 ∈ (enumClosed (pairEquiv t).2).carrier := by
  rw [bernsteinFamilySeq_eq, bernsteinFamilyStep_def]
  exact (bernsteinFamilyStep_exists t (fun s _ ↦ bernsteinFamilySeq s)).choose_spec.2.2.2.2.1

/-- Coordinate `3` of `bernsteinFamilySeq t` belongs to `F_β`. -/
theorem bernsteinFamilySeq_three_mem_closed (t : Cardinal.continuum.{0}.ord.ToType) :
    bernsteinFamilySeq t 3 ∈ (enumClosed (pairEquiv t).2).carrier := by
  rw [bernsteinFamilySeq_eq, bernsteinFamilyStep_def]
  exact (bernsteinFamilyStep_exists t (fun s _ ↦ bernsteinFamilySeq s)).choose_spec.2.2.2.2.2

/-- Injectivity of `bernsteinFamilySeq` across all stages `t` and indices `i : Fin 4`. -/
theorem eq_of_bernsteinFamilySeq_eq {t₁ t₂ : Cardinal.continuum.{0}.ord.ToType}
    {i₁ i₂ : Fin 4} (h : bernsteinFamilySeq t₁ i₁ = bernsteinFamilySeq t₂ i₂) :
    t₁ = t₂ ∧ i₁ = i₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact False.elim <| bernsteinFamilySeq_notMem_prev t₂ i₂ <|
      Or.inr ⟨(⟨t₁, hlt⟩, i₁), h⟩
  · have hi : i₁ = i₂ := by
      by_contra hne
      exact bernsteinFamilySeq_pairwise_ne t₁ hne h
    exact ⟨rfl, hi⟩
  · exact False.elim <| bernsteinFamilySeq_notMem_prev t₁ i₁ <|
      Or.inr ⟨(⟨t₂, hgt⟩, i₂), h.symm⟩

/-- Every point `bernsteinFamilySeq t i` avoids `ratUnitInterval`. -/
theorem bernsteinFamilySeq_notMem_rat (t : Cardinal.continuum.{0}.ord.ToType) (i : Fin 4) :
    bernsteinFamilySeq t i ∉ ratUnitInterval :=
  fun h ↦ bernsteinFamilySeq_notMem_prev t i (Or.inl h)

/-- The auxiliary Bernstein set `V ⊆ (0, 1)` collecting the image points `u_{α,β}` and
second closed-set witnesses `v_{α,β}`. -/
@[expose] noncomputable def bernsteinFamilyV : Set unitInterval :=
  {x : unitInterval | ∃ t : Cardinal.continuum.{0}.ord.ToType,
    x = bernsteinFamilySeq t 2 ∨ x = bernsteinFamilySeq t 3}

/-- Definitional unfolding of `bernsteinFamilyV`. -/
lemma bernsteinFamilyV_def :
    bernsteinFamilyV =
      {x : unitInterval | ∃ t : Cardinal.continuum.{0}.ord.ToType,
        x = bernsteinFamilySeq t 2 ∨ x = bernsteinFamilySeq t 3} :=
  rfl

@[simp, grind =]
lemma mem_bernsteinFamilyV_iff {x : unitInterval} :
    x ∈ bernsteinFamilyV ↔
      ∃ t : Cardinal.continuum.{0}.ord.ToType,
        x = bernsteinFamilySeq t 2 ∨ x = bernsteinFamilySeq t 3 :=
  Iff.rfl

/-- The family `{A_α : α ∈ 𝔠}` of Bernstein subsets of `(0, 1)`. -/
@[expose] noncomputable def bernsteinFamilyA (α : Cardinal.continuum.{0}.ord.ToType) :
    Set unitInterval :=
  {x : unitInterval | ∃ β : Cardinal.continuum.{0}.ord.ToType,
    x = bernsteinFamilySeq (pairEquiv.symm (α, β)) 0 ∨
      x = bernsteinFamilySeq (pairEquiv.symm (α, β)) 1}

/-- Definitional unfolding of `bernsteinFamilyA`. -/
lemma bernsteinFamilyA_def (α : Cardinal.continuum.{0}.ord.ToType) :
    bernsteinFamilyA α =
      {x : unitInterval | ∃ β : Cardinal.continuum.{0}.ord.ToType,
        x = bernsteinFamilySeq (pairEquiv.symm (α, β)) 0 ∨
          x = bernsteinFamilySeq (pairEquiv.symm (α, β)) 1} :=
  rfl

@[simp, grind =]
lemma mem_bernsteinFamilyA_iff {α : Cardinal.continuum.{0}.ord.ToType} {x : unitInterval} :
    x ∈ bernsteinFamilyA α ↔
      ∃ β : Cardinal.continuum.{0}.ord.ToType,
        x = bernsteinFamilySeq (pairEquiv.symm (α, β)) 0 ∨
          x = bernsteinFamilySeq (pairEquiv.symm (α, β)) 1 :=
  Iff.rfl

end Papers.arxiv_2303_08491
