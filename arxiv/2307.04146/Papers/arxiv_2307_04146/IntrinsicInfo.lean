module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Houska, "Intrinsic Separation
   Principles", arXiv:2307.04146 (v1), https://arxiv.org/abs/2307.04146. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04146.MetaEnsemble

/-!
# Intrinsic Equivalence, Extrinsic Information, and Intrinsic Deviation

This module formalizes Section 3.5 and Section 3.6 of Boris Houska, *Intrinsic Separation
Principles*
(`arXiv:2307.04146v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_04146.CompactSetEquiv`, `Papers.arxiv_2307_04146.compactSetSetoid`:
  translation equivalence `X ≃ Y` on `Compacts (StateSpace n)`.
- `Papers.arxiv_2307_04146.IsIntrinsicallyEquiv`,
  `Papers.arxiv_2307_04146.ensembleSetoid`, `Papers.arxiv_2307_04146.MetaQuotient`:
  intrinsic equivalence `𝔛 ∼ 𝔜` on ensembles (Definition 1) and the
  meta quotient space `ℚ_c^n := 𝕀_c^n / ∼`.
- `Papers.arxiv_2307_04146.not_isIntrinsicallyEquiv_closure_of_unbounded` and
  `Papers.arxiv_2307_04146.IsIntrinsicallyEquiv.closure_of_isCompact`: unbounded
  counterexample and compactness-repaired Proposition 4.
- `Papers.arxiv_2307_04146.ensembleUnion`,
  `Papers.arxiv_2307_04146.IsExtrinsicMeasure`,
  `Papers.arxiv_2307_04146.IsIntrinsicMeasure`: extrinsic union operator and Definitions 2--3.
- `Papers.arxiv_2307_04146.extrinsicExpectation`,
  `Papers.arxiv_2307_04146.extrinsicDeviation`,
  `Papers.arxiv_2307_04146.IsIntrinsicDeviation`: lifted extrinsic expectation/deviation and
  intrinsic deviation axioms.
- `Papers.arxiv_2307_04146.maxDiamDeviation`,
  `isIntrinsicDeviation_maxDiam`: Lemma 1 and the Section 3.6 tutorial Example 1.

## Source correspondence

- `paper.tex` lines 377--433: `CompactSetEquiv`,
  `IsIntrinsicallyEquiv`, `not_isIntrinsicallyEquiv_closure_of_unbounded`,
  `IsIntrinsicallyEquiv.closure_of_isCompact`.
- `paper.tex` lines 436--534 (`\label{sec::intrinsic}`, Example 1): `MetaQuotient`,
  `ensembleUnion`, `IsExtrinsicMeasure`, `IsIntrinsicMeasure`, `affineMapEnsemble`,
  `extrinsicExpectation`, `extrinsicExpectation_similarity`,
  `extrinsicExpectation_linear_counterexample`, `extrinsicDeviation`, `IsIntrinsicDeviation`,
  `maxDiamDeviation`, `isIntrinsicDeviation_maxDiam`, `posteriorEnsemble1DCompact`.
-/

public section

namespace Papers.arxiv_2307_04146

open Set Filter Topology TopologicalSpace Metric Pointwise ENNReal

/-! ### Section 3.5: Intrinsic equivalence -/

section IntrinsicEquivalence

/-- Translation equivalence `X ≃ Y` on `Compacts (StateSpace n)` (Section 3.5, line 381):
`∃ a : StateSpace n, compactTranslate X a = Y`. -/
def CompactSetEquiv {n : ℕ} (X Y : Compacts (StateSpace n)) : Prop :=
  ∃ a : StateSpace n, compactTranslate X a = Y

/-- Unapplied definitional unfolding of `CompactSetEquiv`. -/
theorem compactSetEquiv_def (n : ℕ) :
    (CompactSetEquiv (n := n) :
      Compacts (StateSpace n) → Compacts (StateSpace n) → Prop) =
      fun X Y ↦ ∃ a : StateSpace n, compactTranslate X a = Y := by
  unfold CompactSetEquiv
  rfl

/-- Characterization of `CompactSetEquiv`. -/
@[simp, grind =]
theorem compactSetEquiv_iff {n : ℕ} {X Y : Compacts (StateSpace n)} :
    CompactSetEquiv X Y ↔ ∃ a : StateSpace n, compactTranslate X a = Y := Iff.rfl

/-- Reflexivity of `CompactSetEquiv`. -/
theorem compactSetEquiv_refl {n : ℕ} (X : Compacts (StateSpace n)) : CompactSetEquiv X X :=
  ⟨0, compactTranslate_zero X⟩

/-- Symmetry of `CompactSetEquiv`. -/
theorem compactSetEquiv_symm {n : ℕ} {X Y : Compacts (StateSpace n)}
    (h : CompactSetEquiv X Y) : CompactSetEquiv Y X := by
  rcases h with ⟨a, rfl⟩
  exact ⟨-a, by rw [compactTranslate_compactTranslate, add_neg_cancel, compactTranslate_zero]⟩

/-- Transitivity of `CompactSetEquiv`. -/
theorem compactSetEquiv_trans {n : ℕ} {X Y Z : Compacts (StateSpace n)}
    (hXY : CompactSetEquiv X Y) (hYZ : CompactSetEquiv Y Z) : CompactSetEquiv X Z := by
  rcases hXY with ⟨a, rfl⟩
  rcases hYZ with ⟨b, rfl⟩
  exact ⟨a + b, (compactTranslate_compactTranslate X a b).symm⟩

/-- Translation equivalence setoid on `Compacts (StateSpace n)`. -/
def compactSetSetoid (n : ℕ) : Setoid (Compacts (StateSpace n)) where
  r := CompactSetEquiv
  iseqv := ⟨compactSetEquiv_refl, compactSetEquiv_symm, compactSetEquiv_trans⟩

/-- Membership in the relation of `compactSetSetoid`. -/
@[simp, grind =]
theorem compactSetSetoid_iff {n : ℕ} {X Y : Compacts (StateSpace n)} :
    (compactSetSetoid n).r X Y ↔ CompactSetEquiv X Y := Iff.rfl

/-- `⊥` is translation-equivalent only to `⊥`. -/
theorem compactSetEquiv_bot_iff {n : ℕ} {Y : Compacts (StateSpace n)} :
    CompactSetEquiv (⊥ : Compacts (StateSpace n)) Y ↔ Y = ⊥ :=
  ⟨fun ⟨_, ha⟩ ↦ ha ▸ compactTranslate_bot _, fun h ↦ by subst h; exact compactSetEquiv_refl ⊥⟩

/-- Symmetric `⊥` equivalence characterization. -/
theorem compactSetEquiv_bot_right_iff {n : ℕ} {X : Compacts (StateSpace n)} :
    CompactSetEquiv X (⊥ : Compacts (StateSpace n)) ↔ X = ⊥ :=
  ⟨fun h ↦ compactSetEquiv_bot_iff.mp (compactSetEquiv_symm h),
    fun h ↦ by subst h; exact compactSetEquiv_refl ⊥⟩

/-- **Definition 1** (`\label{def::inequiv}`, lines 385--392):
two subsets `𝔛, 𝔜 ⊆ Compacts (StateSpace n)` are intrinsically equivalent (`𝔛 ∼ 𝔜`) if their
images in the quotient `Compacts (StateSpace n) / ≃` coincide. -/
def IsIntrinsicallyEquiv {n : ℕ} (𝔛 𝔜 : Set (Compacts (StateSpace n))) : Prop :=
  Quotient.mk (compactSetSetoid n) '' 𝔛 = Quotient.mk (compactSetSetoid n) '' 𝔜

/-- Definitional quotient-image characterization of `IsIntrinsicallyEquiv`. -/
theorem isIntrinsicallyEquiv_def {n : ℕ} (𝔛 𝔜 : Set (Compacts (StateSpace n))) :
    IsIntrinsicallyEquiv 𝔛 𝔜 ↔
      Quotient.mk (compactSetSetoid n) '' 𝔛 = Quotient.mk (compactSetSetoid n) '' 𝔜 := Iff.rfl

/-- Elementwise translation characterization of `IsIntrinsicallyEquiv` (lines 394--401). -/
theorem isIntrinsicallyEquiv_iff {n : ℕ} {𝔛 𝔜 : Set (Compacts (StateSpace n))} :
    IsIntrinsicallyEquiv 𝔛 𝔜 ↔
      (∀ X ∈ 𝔛, ∃ a : StateSpace n, compactTranslate X a ∈ 𝔜) ∧
        (∀ Y ∈ 𝔜, ∃ b : StateSpace n, compactTranslate Y b ∈ 𝔛) := by
  constructor
  · intro h
    refine ⟨fun X hX ↦ ?_, fun Y hY ↦ ?_⟩
    · rcases h ▸ mem_image_of_mem (Quotient.mk (compactSetSetoid n)) hX with ⟨Y, hY, hYX⟩
      obtain ⟨a, ha⟩ := compactSetEquiv_symm (Quotient.eq.mp hYX)
      exact ⟨a, ha ▸ hY⟩
    · rcases h.symm ▸ mem_image_of_mem (Quotient.mk (compactSetSetoid n)) hY with ⟨X, hX, hXY⟩
      obtain ⟨b, hb⟩ := compactSetEquiv_symm (Quotient.eq.mp hXY)
      exact ⟨b, hb ▸ hX⟩
  · rintro ⟨hXY, hYX⟩
    ext q
    rcases Quotient.exists_rep q with ⟨Z, rfl⟩
    constructor
    · rintro ⟨X, hX, hXZ⟩
      obtain ⟨a, ha⟩ := hXY X hX
      exact ⟨compactTranslate X a, ha, Quotient.sound
        (compactSetEquiv_trans (compactSetEquiv_symm ⟨a, rfl⟩) (Quotient.eq.mp hXZ))⟩
    · rintro ⟨Y, hY, hYZ⟩
      obtain ⟨b, hb⟩ := hYX Y hY
      exact ⟨compactTranslate Y b, hb, Quotient.sound
        (compactSetEquiv_trans (compactSetEquiv_symm ⟨b, rfl⟩) (Quotient.eq.mp hYZ))⟩

/-- Reflexivity of `IsIntrinsicallyEquiv`. -/
theorem isIntrinsicallyEquiv_refl {n : ℕ} (𝔛 : Set (Compacts (StateSpace n))) :
    IsIntrinsicallyEquiv 𝔛 𝔛 := by rfl

/-- Symmetry of `IsIntrinsicallyEquiv`. -/
theorem isIntrinsicallyEquiv_symm {n : ℕ} {𝔛 𝔜 : Set (Compacts (StateSpace n))}
    (h : IsIntrinsicallyEquiv 𝔛 𝔜) : IsIntrinsicallyEquiv 𝔜 𝔛 := h.symm

/-- Transitivity of `IsIntrinsicallyEquiv`. -/
theorem isIntrinsicallyEquiv_trans {n : ℕ} {𝔛 𝔜 ℨ : Set (Compacts (StateSpace n))}
    (h1 : IsIntrinsicallyEquiv 𝔛 𝔜) (h2 : IsIntrinsicallyEquiv 𝔜 ℨ) :
    IsIntrinsicallyEquiv 𝔛 ℨ := h1.trans h2

/-- Intrinsic equivalence setoid on `CompactEnsemble (StateSpace n)`. -/
def ensembleSetoid (n : ℕ) : Setoid (CompactEnsemble (StateSpace n)) where
  r 𝔛 𝔜 := IsIntrinsicallyEquiv (𝔛 : Set (Compacts (StateSpace n)))
    (𝔜 : Set (Compacts (StateSpace n)))
  iseqv := ⟨fun _ ↦ isIntrinsicallyEquiv_refl _, fun h ↦ isIntrinsicallyEquiv_symm h,
    fun h1 h2 ↦ isIntrinsicallyEquiv_trans h1 h2⟩

/-- Membership in the relation of `ensembleSetoid`. -/
@[simp, grind =]
theorem ensembleSetoid_iff {n : ℕ} {𝔛 𝔜 : CompactEnsemble (StateSpace n)} :
    (ensembleSetoid n).r 𝔛 𝔜 ↔
      IsIntrinsicallyEquiv (𝔛 : Set (Compacts (StateSpace n)))
        (𝔜 : Set (Compacts (StateSpace n))) := Iff.rfl

/-- The meta quotient space `ℚ_c^n := 𝕀_c^n / ∼` (Section 3.6, line 449). -/
def MetaQuotient (n : ℕ) : Type := Quotient (ensembleSetoid n)

/-- Canonical quotient map `𝕀_c^n → ℚ_c^n`. -/
def MetaQuotient.mk {n : ℕ} (𝔛 : CompactEnsemble (StateSpace n)) : MetaQuotient n :=
  Quotient.mk (ensembleSetoid n) 𝔛

/-- Quotient equality in `MetaQuotient n` coincides with `IsIntrinsicallyEquiv`. -/
@[simp]
theorem MetaQuotient.eq {n : ℕ} {𝔛 𝔜 : CompactEnsemble (StateSpace n)} :
    MetaQuotient.mk 𝔛 = MetaQuotient.mk 𝔜 ↔
      IsIntrinsicallyEquiv (𝔛 : Set (Compacts (StateSpace n)))
        (𝔜 : Set (Compacts (StateSpace n))) :=
  Quotient.eq (r := ensembleSetoid n)

/-- Lift a `MetaQuotient n`-invariant function `CompactEnsemble (StateSpace n) → β` to
`MetaQuotient n → β`. -/
def MetaQuotient.lift {n : ℕ} {β : Type*} (f : CompactEnsemble (StateSpace n) → β)
    (hf : ∀ 𝔛 𝔜 : CompactEnsemble (StateSpace n),
      IsIntrinsicallyEquiv (𝔛 : Set (Compacts (StateSpace n)))
        (𝔜 : Set (Compacts (StateSpace n))) → f 𝔛 = f 𝔜) :
    MetaQuotient n → β :=
  Quotient.lift f hf

/-- Evaluation of `MetaQuotient.lift` on `MetaQuotient.mk`. -/
@[simp]
theorem MetaQuotient.lift_mk {n : ℕ} {β : Type*} (f : CompactEnsemble (StateSpace n) → β)
    (hf : ∀ 𝔛 𝔜 : CompactEnsemble (StateSpace n),
      IsIntrinsicallyEquiv (𝔛 : Set (Compacts (StateSpace n)))
        (𝔜 : Set (Compacts (StateSpace n))) → f 𝔛 = f 𝔜)
    (𝔛 : CompactEnsemble (StateSpace n)) :
    MetaQuotient.lift f hf (MetaQuotient.mk 𝔛) = f 𝔛 := by
  unfold MetaQuotient.lift MetaQuotient.mk
  rfl

/-- Induction principle on `MetaQuotient n`. -/
theorem MetaQuotient.ind {n : ℕ} {P : MetaQuotient n → Prop}
    (h : ∀ 𝔛 : CompactEnsemble (StateSpace n), P (MetaQuotient.mk 𝔛))
    (q : MetaQuotient n) : P q :=
  Quotient.ind h q

private theorem isInformationEnsemble_pair_family (f g : ℕ → StateSpace 1) :
    IsInformationEnsemble ({(⊥ : Compacts (StateSpace 1))} ∪
      Set.range (fun x : StateSpace 1 ↦ ({x} : Compacts (StateSpace 1))) ∪
      Set.range (fun k : ℕ ↦ ({f k} : Compacts (StateSpace 1)) ⊔ {g k})) := by
  rw [isInformationEnsemble_iff_forall_le]
  refine ⟨Or.inl (Or.inl rfl), fun X hX Z hZX ↦ ?_⟩
  rcases hX with (rfl | ⟨x, rfl⟩) | ⟨k, rfl⟩
  · exact Or.inl (Or.inl (le_bot_iff.mp hZX))
  · rcases (Z : Set (StateSpace 1)).eq_empty_or_nonempty with hZe | ⟨z, hz⟩
    · exact Or.inl (Or.inl (Compacts.ext hZe))
    · refine Or.inl (Or.inr ⟨x, (Compacts.ext ?_).symm⟩)
      ext w
      exact ⟨fun hw ↦ hZX hw, fun hw ↦ by
        have hzx : z = x := hZX hz
        have hwx : w = x := hw
        rwa [hwx, ← hzx]⟩
  · have hsub : (Z : Set (StateSpace 1)) ⊆ {f k, g k} := fun _ hw ↦ hZX hw
    by_cases hf : f k ∈ (Z : Set (StateSpace 1)) <;> by_cases hg : g k ∈ (Z : Set (StateSpace 1))
    · refine Or.inr ⟨k, (Compacts.ext ?_).symm⟩
      ext w
      exact ⟨fun hw ↦ hZX hw, fun hw ↦ by rcases hw with rfl | rfl <;> assumption⟩
    · refine Or.inl (Or.inr ⟨f k, (Compacts.ext ?_).symm⟩)
      ext w
      exact ⟨fun hw ↦ (hsub hw).resolve_right (fun h ↦ hg (h ▸ hw)),
        fun hw ↦ by have : w = f k := hw; rwa [this]⟩
    · refine Or.inl (Or.inr ⟨g k, (Compacts.ext ?_).symm⟩)
      ext w
      exact ⟨fun hw ↦ (hsub hw).resolve_left (fun h ↦ hf (h ▸ hw)),
        fun hw ↦ by have : w = g k := hw; rwa [this]⟩
    · refine Or.inl (Or.inl (Compacts.ext ?_))
      ext w
      simp only [Compacts.coe_bot, mem_empty_iff_false, iff_false]
      intro hw
      rcases hsub hw with rfl | rfl <;> contradiction

private theorem compactTranslate_pair (x y a : StateSpace 1) :
    compactTranslate (({x} : Compacts (StateSpace 1)) ⊔ {y}) a =
      ({x + a} : Compacts (StateSpace 1)) ⊔ {y + a} := by
  ext z
  change z ∈ compactTranslate (({x} : Compacts (StateSpace 1)) ⊔ {y}) a ↔
    z ∈ ({x + a} : Compacts (StateSpace 1)) ⊔ {y + a}
  rw [mem_compactTranslate_iff]
  change z - a ∈ (({x} : Compacts (StateSpace 1)) ⊔ {y} : Set (StateSpace 1)) ↔
    z ∈ (({x + a} : Compacts (StateSpace 1)) ⊔ {y + a} : Set (StateSpace 1))
  simp only [Compacts.coe_singleton, mem_union, mem_singleton_iff]
  constructor
  · rintro (h | h) <;> [left; right] <;> exact eq_add_of_sub_eq h
  · rintro (rfl | rfl) <;> [left; right] <;> simp

private theorem dist_stateSpace1 (x y : StateSpace 1) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- Counterexample for **Proposition 4** (`\label{prop::ClosureEquiv}`, lines 405--433) without
compactness/boundedness of closures: two unbounded information ensembles `𝔛, 𝔜` in `StateSpace 1`
satisfying `𝔛 ∼ 𝔜` whose closures are not intrinsically equivalent. -/
theorem not_isIntrinsicallyEquiv_closure_of_unbounded :
    ∃ 𝔛 𝔜 : Set (Compacts (StateSpace 1)),
      IsInformationEnsemble 𝔛 ∧ IsInformationEnsemble 𝔜 ∧
        IsIntrinsicallyEquiv 𝔛 𝔜 ∧ ¬ IsIntrinsicallyEquiv (closure 𝔛) (closure 𝔜) := by
  let p0 : ℕ → StateSpace 1 := fun _ ↦ 0
  let p1 : ℕ → StateSpace 1 := fun k ↦ EuclideanSpace.single 0 (1 + 1 / ((k : ℝ) + 1))
  let q0 : ℕ → StateSpace 1 := fun k ↦ EuclideanSpace.single 0 (2 * (k : ℝ))
  let q1 : ℕ → StateSpace 1 :=
    fun k ↦ EuclideanSpace.single 0 (2 * (k : ℝ) + 1 + 1 / ((k : ℝ) + 1))
  let Xpair : ℕ → Compacts (StateSpace 1) := fun k ↦ ({p0 k} : Compacts (StateSpace 1)) ⊔ {p1 k}
  let Ypair : ℕ → Compacts (StateSpace 1) := fun k ↦ ({q0 k} : Compacts (StateSpace 1)) ⊔ {q1 k}
  let 𝔛 : Set (Compacts (StateSpace 1)) :=
    {(⊥ : Compacts (StateSpace 1))} ∪
      Set.range (fun x : StateSpace 1 ↦ ({x} : Compacts (StateSpace 1))) ∪ Set.range Xpair
  let 𝔜 : Set (Compacts (StateSpace 1)) :=
    {(⊥ : Compacts (StateSpace 1))} ∪
      Set.range (fun x : StateSpace 1 ↦ ({x} : Compacts (StateSpace 1))) ∪ Set.range Ypair
  have h𝔛 : IsInformationEnsemble 𝔛 := isInformationEnsemble_pair_family p0 p1
  have h𝔜 : IsInformationEnsemble 𝔜 := isInformationEnsemble_pair_family q0 q1
  have heq : IsIntrinsicallyEquiv 𝔛 𝔜 := by
    rw [isIntrinsicallyEquiv_iff]
    constructor
    · intro X hX
      rcases hX with (rfl | ⟨x, rfl⟩) | ⟨k, rfl⟩
      · exact ⟨0, by simp [𝔜]⟩
      · exact ⟨0, Or.inl (Or.inr ⟨x, by ext z; simp⟩)⟩
      · refine ⟨q0 k, Or.inr ⟨k, ?_⟩⟩
        rw [compactTranslate_pair]
        have hp0 : p0 k + q0 k = q0 k := by simp [p0]
        have hp1 : p1 k + q0 k = q1 k := by
          ext i; fin_cases i
          have hp10 : p1 k 0 = 1 + 1 / ((k : ℝ) + 1) := by simp [p1]
          have hq00 : q0 k 0 = 2 * (k : ℝ) := by simp [q0]
          have hq10 : q1 k 0 = 2 * (k : ℝ) + 1 + 1 / ((k : ℝ) + 1) := by simp [q1]
          change p1 k 0 + q0 k 0 = q1 k 0; rw [hp10, hq00, hq10]; ring
        rw [hp0, hp1]
    · intro Y hY
      rcases hY with (rfl | ⟨y, rfl⟩) | ⟨k, rfl⟩
      · exact ⟨0, by simp [𝔛]⟩
      · exact ⟨0, Or.inl (Or.inr ⟨y, by ext z; simp⟩)⟩
      · refine ⟨-q0 k, Or.inr ⟨k, ?_⟩⟩
        rw [compactTranslate_pair]
        have hq0 : q0 k + -q0 k = p0 k := by simp [p0]
        have hq1 : q1 k + -q0 k = p1 k := by
          ext i; fin_cases i
          have hp10 : p1 k 0 = 1 + 1 / ((k : ℝ) + 1) := by simp [p1]
          have hq00 : q0 k 0 = 2 * (k : ℝ) := by simp [q0]
          have hq10 : q1 k 0 = 2 * (k : ℝ) + 1 + 1 / ((k : ℝ) + 1) := by simp [q1]
          change q1 k 0 + -q0 k 0 = p1 k 0; rw [hp10, hq00, hq10]; ring
        rw [hq0, hq1]
  refine ⟨𝔛, 𝔜, h𝔛, h𝔜, heq, fun hcl ↦ ?_⟩
  let e1 : StateSpace 1 := EuclideanSpace.single 0 1
  let K0 : Compacts (StateSpace 1) := ({(0 : StateSpace 1)} : Compacts (StateSpace 1)) ⊔ {e1}
  have hK0_mem : K0 ∈ closure 𝔛 := by
    have hX_tendsto : Tendsto Xpair atTop (𝓝 K0) := by
      rw [tendsto_iff_edist_tendsto_0]
      have hinv : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [ENNReal.ofReal_zero] using
          ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
        (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun k ↦ ?_)
      rw [Compacts.edist_eq]
      refine hausdorffEDist_le_of_mem_edist ?_ ?_
      · intro x hx
        rcases hx with rfl | rfl
        · exact ⟨0, Or.inl rfl, by simp [p0]⟩
        · refine ⟨e1, Or.inr rfl, ?_⟩
          rw [edist_dist, dist_stateSpace1]
          have hp10 : p1 k 0 = 1 + 1 / ((k : ℝ) + 1) := by simp [p1]
          have he10 : e1 0 = 1 := by simp [e1]
          rw [hp10, he10, add_sub_cancel_left, abs_of_pos (by positivity)]
      · intro x hx
        rcases hx with rfl | rfl
        · exact ⟨p0 k, Or.inl rfl, by simp [p0]⟩
        · refine ⟨p1 k, Or.inr rfl, ?_⟩
          rw [edist_dist, dist_stateSpace1]
          have hp10 : p1 k 0 = 1 + 1 / ((k : ℝ) + 1) := by simp [p1]
          have he10 : e1 0 = 1 := by simp [e1]
          rw [hp10, he10]
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          have : (1 : ℝ) - (1 + 1 / ((k : ℝ) + 1)) = -(1 / ((k : ℝ) + 1)) := by ring
          rw [this, abs_neg, abs_of_pos hpos]
    exact mem_closure_of_tendsto hX_tendsto (Eventually.of_forall fun k ↦ Or.inr ⟨k, rfl⟩)
  rw [isIntrinsicallyEquiv_iff] at hcl
  obtain ⟨b, hb⟩ := hcl.1 K0 hK0_mem
  let Z := compactTranslate K0 b
  have hZ_diam : Metric.diam (Z : Set (StateSpace 1)) = 1 := by
    have htr : Metric.diam (Z : Set (StateSpace 1)) = Metric.diam (K0 : Set (StateSpace 1)) := by
      change Metric.diam ((· + b) '' (K0 : Set (StateSpace 1))) =
        Metric.diam (K0 : Set (StateSpace 1))
      exact (isometry_add_right b).diam_image (K0 : Set (StateSpace 1))
    rw [htr]
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_
      rw [dist_stateSpace1]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [e1]
    · have hdist : dist (0 : StateSpace 1) e1 = 1 := by rw [dist_stateSpace1]; simp [e1]
      rw [← hdist]
      exact Metric.dist_le_diam_of_mem K0.isCompact.isBounded (Or.inl rfl) (Or.inr rfl)
  rw [mem_closure_iff_seq_limit] at hb
  obtain ⟨Y, hY_mem, hY_tendsto⟩ := hb
  have hdiam_tendsto : Tendsto (fun m ↦ Metric.diam (Y m : Set (StateSpace 1))) atTop (𝓝 1) := by
    rw [← hZ_diam]
    exact ((isDeviationFun_diam 1).continuous.tendsto Z).comp hY_tendsto
  have hedist_tendsto : Tendsto (fun m ↦ edist (Y m) Z) atTop (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.mp hY_tendsto
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((hdiam_tendsto.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (hedist_tendsto.eventually (gt_mem_nhds (by simp : (0 : ℝ≥0∞) < ENNReal.ofReal 1))))
  let K : ℕ := Nat.ceil ((|b 0| + 2) / 2)
  have hlower : ∀ m ≥ M, 1 + 1 / ((K : ℝ) + 1) ≤ Metric.diam (Y m : Set (StateSpace 1)) := by
    intro m hm
    obtain ⟨hdiam_gt, hedist_lt⟩ := hM m hm
    rcases hY_mem m with (hbot | ⟨x, hx⟩) | ⟨k, hk⟩
    · have hbot' : Y m = ⊥ := hbot
      rw [hbot', Compacts.coe_bot, Metric.diam_empty] at hdiam_gt
      norm_num at hdiam_gt
    · rw [← hx, Compacts.coe_singleton, Metric.diam_singleton] at hdiam_gt
      norm_num at hdiam_gt
    · have hq0_mem : q0 k ∈ (Y m : Set (StateSpace 1)) := by rw [← hk]; exact Or.inl rfl
      rw [Compacts.edist_eq] at hedist_lt
      obtain ⟨z, hz, hqz⟩ := exists_edist_lt_of_hausdorffEDist_lt hq0_mem hedist_lt
      have hdist_lt1 : dist (q0 k) z < 1 := by
        rw [edist_dist] at hqz
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hqz
      rw [dist_stateSpace1] at hdist_lt1
      have hq00 : q0 k 0 = 2 * (k : ℝ) := by simp [q0]
      have hz_mem_Z : z ∈ Z := hz
      have hz_coord : z 0 = b 0 ∨ z 0 = 1 + b 0 := by
        rcases mem_compactTranslate_iff.mp hz_mem_Z with h0 | h1
        · left; have h0' : z - b = 0 := h0; rw [sub_eq_zero.mp h0']
        · right; have h1' : z - b = e1 := h1; rw [eq_add_of_sub_eq h1']; simp [e1]
      have hk_le_K : (k : ℝ) ≤ K := by
        have h2k_le : 2 * (k : ℝ) ≤ |b 0| + 2 := by
          rw [hq00, abs_lt] at hdist_lt1
          rcases hz_coord with hz0 | hz0 <;> linarith [le_abs_self (b 0), hdist_lt1.2]
        exact (by linarith : (k : ℝ) ≤ (|b 0| + 2) / 2).trans (Nat.le_ceil _)
      have hdiam_Yk : 1 + 1 / ((k : ℝ) + 1) ≤ Metric.diam (Y m : Set (StateSpace 1)) := by
        have hq1_mem : q1 k ∈ (Y m : Set (StateSpace 1)) := by rw [← hk]; exact Or.inr rfl
        have hdist_q : dist (q0 k) (q1 k) = 1 + 1 / ((k : ℝ) + 1) := by
          rw [dist_stateSpace1]
          have hq10 : q1 k 0 = 2 * (k : ℝ) + 1 + 1 / ((k : ℝ) + 1) := by simp [q1]
          rw [hq00, hq10]
          have hpos : (0 : ℝ) < 1 + 1 / ((k : ℝ) + 1) := by positivity
          have : 2 * (k : ℝ) - (2 * (k : ℝ) + 1 + 1 / ((k : ℝ) + 1)) =
              -(1 + 1 / ((k : ℝ) + 1)) := by ring
          rw [this, abs_neg, abs_of_pos hpos]
        rw [← hdist_q]
        exact Metric.dist_le_diam_of_mem (Y m).isCompact.isBounded hq0_mem hq1_mem
      exact (by gcongr : 1 + 1 / ((K : ℝ) + 1) ≤ 1 + 1 / ((k : ℝ) + 1)).trans hdiam_Yk
  have hle1 : 1 + 1 / ((K : ℝ) + 1) ≤ 1 :=
    ge_of_tendsto hdiam_tendsto (eventually_atTop.mpr ⟨M, hlower⟩)
  have hpos : (0 : ℝ) < 1 / ((K : ℝ) + 1) := by positivity
  linarith

private theorem closure_translate_of_isCompact {n : ℕ}
    {𝔛 𝔜 : Set (Compacts (StateSpace n))}
    (h𝔛c : IsCompact (closure 𝔛)) (h𝔜c : IsCompact (closure 𝔜))
    (h𝔜 : IsInformationEnsemble 𝔜)
    (hXY : ∀ X ∈ 𝔛, ∃ a : StateSpace n, compactTranslate X a ∈ 𝔜)
    {Xinf : Compacts (StateSpace n)} (hXinf : Xinf ∈ closure 𝔛) :
    ∃ a : StateSpace n, compactTranslate Xinf a ∈ closure 𝔜 := by
  by_cases hbot : Xinf = ⊥
  · exact ⟨0, by rw [hbot, compactTranslate_bot]; exact subset_closure h𝔜.bot_mem⟩
  · have hne : (Xinf : Set (StateSpace n)).Nonempty := by
      rw [nonempty_iff_ne_empty]
      exact fun hemp ↦ hbot (Compacts.ext hemp)
    rw [mem_closure_iff_seq_limit] at hXinf
    obtain ⟨X, hX_mem, hX_tendsto⟩ := hXinf
    have hedist_tendsto : Tendsto (fun k ↦ edist (X k) Xinf) atTop (𝓝 0) :=
      tendsto_iff_edist_tendsto_0.mp hX_tendsto
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hedist_tendsto.eventually (gt_mem_nhds zero_lt_one))
    let X' : ℕ → Compacts (StateSpace n) := fun k ↦ X (k + K₀)
    have hX'_mem : ∀ k, X' k ∈ 𝔛 := fun k ↦ hX_mem (k + K₀)
    have hX'_tendsto : Tendsto X' atTop (𝓝 Xinf) := hX_tendsto.comp (tendsto_add_atTop_nat K₀)
    have hX'_ne : ∀ k, (X' k : Set (StateSpace n)).Nonempty := fun k ↦ by
      have hk1 : edist (X' k) Xinf < 1 := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
      rw [Compacts.edist_eq, hausdorffEDist_comm] at hk1
      exact Metric.nonempty_of_hausdorffEDist_ne_top hne (ne_top_of_lt hk1)
    choose a ha_mem using fun k ↦ hXY (X' k) (hX'_mem k)
    obtain ⟨R₁, hR₁⟩ := (Compacts.isCompact_biUnion_coe_of_isCompact
      h𝔛c).isBounded.subset_closedBall (0 : StateSpace n)
    obtain ⟨R₂, hR₂⟩ := (Compacts.isCompact_biUnion_coe_of_isCompact
      h𝔜c).isBounded.subset_closedBall (0 : StateSpace n)
    have ha_bdd : ∀ k, a k ∈ closedBall (0 : StateSpace n) (R₁ + R₂) := fun k ↦ by
      obtain ⟨x, hx⟩ := hX'_ne k
      have hx_U : x ∈ ⋃ K ∈ closure 𝔛, (K : Set (StateSpace n)) :=
        mem_biUnion (subset_closure (hX'_mem k)) hx
      have hxa_U : x + a k ∈ ⋃ L ∈ closure 𝔜, (L : Set (StateSpace n)) := by
        refine mem_biUnion (subset_closure (ha_mem k)) ?_
        change x + a k ∈ compactTranslate (X' k) (a k)
        rw [mem_compactTranslate_iff, add_sub_cancel_right]
        exact hx
      have hx_norm : ‖x‖ ≤ R₁ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR₁ hx_U
      have hxa_norm : ‖x + a k‖ ≤ R₂ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR₂ hxa_U
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖(x + a k) - x‖ ≤ ‖x + a k‖ + ‖x‖ := norm_sub_le (x + a k) x
      have heq : (x + a k) - x = a k := by abel
      rw [heq] at htri
      linarith
    obtain ⟨aInf, _, φ, hφ_mono, haφ⟩ :=
      (isCompact_closedBall (0 : StateSpace n) (R₁ + R₂)).tendsto_subseq ha_bdd
    have htr_tendsto : Tendsto (fun m ↦ compactTranslate (X' (φ m)) (a (φ m))) atTop
        (𝓝 (compactTranslate Xinf aInf)) :=
      (continuous_compactTranslate.tendsto (Xinf, aInf)).comp
        ((hX'_tendsto.comp hφ_mono.tendsto_atTop).prodMk_nhds haφ)
    exact ⟨aInf, mem_closure_of_tendsto htr_tendsto (Eventually.of_forall fun m ↦ ha_mem (φ m))⟩

/-- **Repaired Proposition 4** (`\label{prop::ClosureEquiv}`, lines 405--433): if `𝔛, 𝔜` are
intrinsically equivalent information ensembles with compact closures, then `closure 𝔛` and
`closure 𝔜` are intrinsically equivalent. -/
theorem IsIntrinsicallyEquiv.closure_of_isCompact {n : ℕ}
    {𝔛 𝔜 : Set (Compacts (StateSpace n))}
    (h𝔛c : IsCompact (closure 𝔛)) (h𝔜c : IsCompact (closure 𝔜))
    (h𝔛 : IsInformationEnsemble 𝔛) (h𝔜 : IsInformationEnsemble 𝔜)
    (heq : IsIntrinsicallyEquiv 𝔛 𝔜) :
    IsIntrinsicallyEquiv (closure 𝔛) (closure 𝔜) := by
  rw [isIntrinsicallyEquiv_iff] at heq ⊢
  exact ⟨fun _ hX ↦ closure_translate_of_isCompact h𝔛c h𝔜c h𝔜 heq.1 hX,
    fun _ hY ↦ closure_translate_of_isCompact h𝔜c h𝔛c h𝔛 heq.2 hY⟩

end IntrinsicEquivalence

/-! ### Section 3.6: Extrinsic versus intrinsic information -/

section ExtrinsicAndIntrinsic

/-- The empty compact ensemble `{⊥} : CompactEnsemble (StateSpace n)`. -/
def botEnsemble (n : ℕ) : CompactEnsemble (StateSpace n) where
  carrier := ⟨{(⊥ : Compacts (StateSpace n))}, isCompact_singleton⟩
  isEnsemble := ⟨rfl, fun X hX _ ↦ by
    have hX' : X = ⊥ := hX
    rw [hX', bot_inf_eq]; rfl⟩

/-- Underlying set of `botEnsemble n`. -/
@[simp, grind =]
theorem coe_botEnsemble (n : ℕ) :
    (botEnsemble n : Set (Compacts (StateSpace n))) = {(⊥ : Compacts (StateSpace n))} := by
  unfold botEnsemble; rfl

/-- Membership in `botEnsemble n`. -/
@[simp, grind =]
theorem mem_botEnsemble_iff {n : ℕ} {X : Compacts (StateSpace n)} :
    X ∈ botEnsemble n ↔ X = ⊥ := Iff.rfl

/-- The singleton-generated information ensemble `{⊥, {x}} : CompactEnsemble (StateSpace n)`. -/
def singletonEnsemble {n : ℕ} (x : StateSpace n) : CompactEnsemble (StateSpace n) where
  carrier := ⟨{⊥, ({x} : Compacts (StateSpace n))}, isCompact_singleton.insert _⟩
  isEnsemble := ⟨Or.inl rfl, fun X hX Y ↦ by
    rcases hX with rfl | rfl
    · simp
    · by_cases hx : x ∈ (Y : Set (StateSpace n))
      · right; ext z
        simp only [Compacts.coe_inf, Compacts.coe_singleton, mem_inter_iff, mem_singleton_iff,
          and_iff_left_iff_imp]
        rintro rfl; exact hx
      · left; ext z
        simp only [Compacts.coe_inf, Compacts.coe_singleton, Compacts.coe_bot, mem_inter_iff,
          mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
        rintro rfl; exact hx⟩

/-- Underlying set of `singletonEnsemble x`. -/
@[simp, grind =]
theorem coe_singletonEnsemble {n : ℕ} (x : StateSpace n) :
    (singletonEnsemble x : Set (Compacts (StateSpace n))) =
      {⊥, ({x} : Compacts (StateSpace n))} := by
  unfold singletonEnsemble; rfl

/-- Membership in `singletonEnsemble x`. -/
@[simp, grind =]
theorem mem_singletonEnsemble_iff {n : ℕ} {x : StateSpace n} {X : Compacts (StateSpace n)} :
    X ∈ singletonEnsemble x ↔ X = ⊥ ∨ X = {x} := Iff.rfl

/-- Every information ensemble contains `⊥`, so the pure singleton collection `{ {x} }` is not
an information ensemble (Section 3.6, lines 470, 478 vs line 214). -/
theorem not_isInformationEnsemble_singleton_only {n : ℕ} (x : StateSpace n) :
    ¬ IsInformationEnsemble ({({x} : Compacts (StateSpace n))} :
      Set (Compacts (StateSpace n))) := by
  intro h
  have hbot : (⊥ : Compacts (StateSpace n)) = {x} := h.bot_mem
  have hx : x ∈ (⊥ : Compacts (StateSpace n)) := by rw [hbot]; exact mem_singleton x
  exact hx

/-- Extrinsic union set `⋃_{X ∈ 𝔛} X` of a compact information ensemble
(Section 3.6, lines 438, 444, 460). -/
def ensembleUnion {n : ℕ} (𝔛 : CompactEnsemble (StateSpace n)) : Compacts (StateSpace n) :=
  ⟨⋃ X ∈ (𝔛 : Set (Compacts (StateSpace n))), (X : Set (StateSpace n)),
    Compacts.isCompact_biUnion_coe_of_isCompact 𝔛.carrier.isCompact⟩

/-- Underlying set of `ensembleUnion 𝔛`. -/
@[simp, grind =]
theorem coe_ensembleUnion {n : ℕ} (𝔛 : CompactEnsemble (StateSpace n)) :
    (ensembleUnion 𝔛 : Set (StateSpace n)) =
      ⋃ X ∈ (𝔛 : Set (Compacts (StateSpace n))), (X : Set (StateSpace n)) := by
  unfold ensembleUnion; rfl

/-- Pointwise membership in `ensembleUnion 𝔛`. -/
@[simp, grind =]
theorem mem_ensembleUnion_iff {n : ℕ} {𝔛 : CompactEnsemble (StateSpace n)} {x : StateSpace n} :
    x ∈ ensembleUnion 𝔛 ↔
      ∃ X ∈ (𝔛 : Set (Compacts (StateSpace n))), x ∈ (X : Set (StateSpace n)) := by
  change x ∈ (ensembleUnion 𝔛 : Set (StateSpace n)) ↔ _
  simp only [coe_ensembleUnion, mem_iUnion, exists_prop]

/-- `ensembleUnion` is `1`-Lipschitz in extended Hausdorff distance:
`edist (ensembleUnion 𝔛) (ensembleUnion 𝔜) ≤ edist 𝔛 𝔜`. -/
theorem edist_ensembleUnion_le {n : ℕ} (𝔛 𝔜 : CompactEnsemble (StateSpace n)) :
    edist (ensembleUnion 𝔛) (ensembleUnion 𝔜) ≤ edist 𝔛 𝔜 := by
  rw [Compacts.edist_eq]
  refine hausdorffEDist_le_of_infEDist ?_ ?_
  · intro x hx
    rw [coe_ensembleUnion, mem_iUnion₂] at hx
    rcases hx with ⟨X, hX, hxX⟩
    have h𝔜_ne : (𝔜 : Set (Compacts (StateSpace n))).Nonempty := ⟨⊥, 𝔜.isEnsemble.bot_mem⟩
    obtain ⟨Y, hY, hXY⟩ := 𝔜.carrier.isCompact.exists_infEDist_eq_edist h𝔜_ne X
    calc
      infEDist x (ensembleUnion 𝔜 : Set (StateSpace n))
          ≤ infEDist x (Y : Set (StateSpace n)) :=
        infEDist_anti fun z hz ↦ mem_ensembleUnion_iff.mpr ⟨Y, hY, hz⟩
      _ ≤ hausdorffEDist (X : Set (StateSpace n)) (Y : Set (StateSpace n)) :=
        infEDist_le_hausdorffEDist_of_mem hxX
      _ = edist X Y := rfl
      _ = infEDist X (𝔜 : Set (Compacts (StateSpace n))) := hXY.symm
      _ ≤ hausdorffEDist (𝔛 : Set (Compacts (StateSpace n)))
            (𝔜 : Set (Compacts (StateSpace n))) := infEDist_le_hausdorffEDist_of_mem hX
      _ = edist 𝔛 𝔜 := rfl
  · intro y hy
    rw [coe_ensembleUnion, mem_iUnion₂] at hy
    rcases hy with ⟨Y, hY, hyY⟩
    have h𝔛_ne : (𝔛 : Set (Compacts (StateSpace n))).Nonempty := ⟨⊥, 𝔛.isEnsemble.bot_mem⟩
    obtain ⟨X, hX, hYX⟩ := 𝔛.carrier.isCompact.exists_infEDist_eq_edist h𝔛_ne Y
    calc
      infEDist y (ensembleUnion 𝔛 : Set (StateSpace n))
          ≤ infEDist y (X : Set (StateSpace n)) :=
        infEDist_anti fun z hz ↦ mem_ensembleUnion_iff.mpr ⟨X, hX, hz⟩
      _ ≤ hausdorffEDist (Y : Set (StateSpace n)) (X : Set (StateSpace n)) :=
        infEDist_le_hausdorffEDist_of_mem hyY
      _ = edist Y X := rfl
      _ = infEDist Y (𝔛 : Set (Compacts (StateSpace n))) := hYX.symm
      _ ≤ hausdorffEDist (𝔜 : Set (Compacts (StateSpace n)))
            (𝔛 : Set (Compacts (StateSpace n))) := infEDist_le_hausdorffEDist_of_mem hY
      _ = edist 𝔜 𝔛 := rfl
      _ = edist 𝔛 𝔜 := edist_comm _ _

/-- Continuity of `ensembleUnion : CompactEnsemble (StateSpace n) → Compacts (StateSpace n)`. -/
theorem continuous_ensembleUnion (n : ℕ) : Continuous (ensembleUnion (n := n)) :=
  (LipschitzWith.of_edist_le edist_ensembleUnion_le).continuous

/-- `ensembleUnion (botEnsemble n) = ⊥`. -/
@[simp, grind =]
theorem ensembleUnion_botEnsemble (n : ℕ) : ensembleUnion (botEnsemble n) = ⊥ := by
  ext x
  change x ∈ ensembleUnion (botEnsemble n) ↔
    x ∈ ((⊥ : Compacts (StateSpace n)) : Set (StateSpace n))
  rw [mem_ensembleUnion_iff]
  simp only [coe_botEnsemble, mem_singleton_iff, exists_eq_left, Compacts.coe_bot,
    mem_empty_iff_false]

/-- `ensembleUnion (singletonEnsemble x) = {x}`. -/
@[simp, grind =]
theorem ensembleUnion_singletonEnsemble {n : ℕ} (x : StateSpace n) :
    ensembleUnion (singletonEnsemble x) = {x} := by
  ext z
  change z ∈ ensembleUnion (singletonEnsemble x) ↔ z ∈ ({x} : Compacts (StateSpace n))
  rw [mem_ensembleUnion_iff]
  simp only [coe_singletonEnsemble, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨X, rfl | rfl, hz⟩
    · exact False.elim hz
    · exact hz
  · intro hz
    exact ⟨{x}, Or.inr rfl, hz⟩

/-- `ensembleUnion 𝔛 = ⊥` if and only if `𝔛 = botEnsemble n`. -/
theorem bot_ensembleUnion_iff {n : ℕ} {𝔛 : CompactEnsemble (StateSpace n)} :
    ensembleUnion 𝔛 = ⊥ ↔ 𝔛 = botEnsemble n := by
  constructor
  · intro h
    ext X
    change X ∈ (𝔛 : Set (Compacts (StateSpace n))) ↔ X ∈ botEnsemble n
    rw [mem_botEnsemble_iff]
    refine ⟨fun hX ↦ Compacts.ext ?_, fun hX ↦ hX ▸ 𝔛.isEnsemble.bot_mem⟩
    ext x
    simp only [Compacts.coe_bot, mem_empty_iff_false, iff_false]
    intro hx
    have hx_union : x ∈ (ensembleUnion 𝔛 : Set (StateSpace n)) :=
      mem_ensembleUnion_iff.mpr ⟨X, hX, hx⟩
    rw [h] at hx_union
    exact hx_union
  · rintro rfl
    exact ensembleUnion_botEnsemble n

/-- `ensembleUnion (𝔛.learn 𝔜) = ensembleUnion 𝔛 ⊓ ensembleUnion 𝔜`. -/
@[simp, grind =]
theorem ensembleUnion_learn {n : ℕ} (𝔛 𝔜 : CompactEnsemble (StateSpace n)) :
    ensembleUnion (𝔛.learn 𝔜) = ensembleUnion 𝔛 ⊓ ensembleUnion 𝔜 := by
  ext x
  change x ∈ ensembleUnion (𝔛.learn 𝔜) ↔
    x ∈ ((ensembleUnion 𝔛 ⊓ ensembleUnion 𝔜 : Compacts (StateSpace n)) : Set (StateSpace n))
  rw [mem_ensembleUnion_iff, Compacts.coe_inf, mem_inter_iff]
  constructor
  · rintro ⟨Z, hZ, hxZ⟩
    change Z ∈ 𝔛.learn 𝔜 at hZ
    rw [CompactEnsemble.mem_learn_iff] at hZ
    exact ⟨mem_ensembleUnion_iff.mpr ⟨Z, hZ.1, hxZ⟩, mem_ensembleUnion_iff.mpr ⟨Z, hZ.2, hxZ⟩⟩
  · rintro ⟨hxX, hxY⟩
    obtain ⟨X, hX, hxX'⟩ := mem_ensembleUnion_iff.mp hxX
    obtain ⟨Y, hY, hxY'⟩ := mem_ensembleUnion_iff.mp hxY
    refine ⟨X ⊓ Y, ?_, ⟨hxX', hxY'⟩⟩
    change X ⊓ Y ∈ 𝔛.learn 𝔜
    rw [CompactEnsemble.mem_learn_iff]
    refine ⟨𝔛.isEnsemble.inf_mem X hX Y, ?_⟩
    rw [inf_comm]
    exact 𝔜.isEnsemble.inf_mem Y hY X

/-- If `ensembleUnion 𝔛 = {x}`, then `𝔛 = singletonEnsemble x`. -/
theorem eq_singletonEnsemble_of_ensembleUnion_eq {n : ℕ}
    {𝔛 : CompactEnsemble (StateSpace n)} {x : StateSpace n}
    (h : ensembleUnion 𝔛 = {x}) : 𝔛 = singletonEnsemble x := by
  ext X
  change X ∈ (𝔛 : Set (Compacts (StateSpace n))) ↔ X ∈ singletonEnsemble x
  rw [mem_singletonEnsemble_iff]
  constructor
  · intro hX
    have hsub : (X : Set (StateSpace n)) ⊆ {x} := fun z hz ↦ by
      have hz_u : z ∈ (ensembleUnion 𝔛 : Set (StateSpace n)) :=
        mem_ensembleUnion_iff.mpr ⟨X, hX, hz⟩
      rwa [h] at hz_u
    rcases (X : Set (StateSpace n)).eq_empty_or_nonempty with hXe | ⟨z, hz⟩
    · exact Or.inl (Compacts.ext hXe)
    · right; ext w
      exact ⟨fun hw ↦ hsub hw, fun hw ↦ by
        have hzx : z = x := hsub hz
        have hwx : w = x := hw
        rwa [hwx, ← hzx]⟩
  · rintro (rfl | rfl)
    · exact 𝔛.isEnsemble.bot_mem
    · have hx_mem : x ∈ (ensembleUnion 𝔛 : Set (StateSpace n)) := by
        rw [h]; exact mem_singleton x
      obtain ⟨X₀, hX₀, hxX₀⟩ := mem_ensembleUnion_iff.mp hx_mem
      have hX₀_eq : X₀ = ({x} : Compacts (StateSpace n)) := by
        ext z
        exact ⟨fun hz ↦ by
          have hz_u : z ∈ (ensembleUnion 𝔛 : Set (StateSpace n)) :=
            mem_ensembleUnion_iff.mpr ⟨X₀, hX₀, hz⟩
          rwa [h] at hz_u, fun hz ↦ by have hzx : z = x := hz; rwa [hzx]⟩
      rwa [← hX₀_eq]

/-- **Definition 2** (`\label{def::extrinsic}`, lines 440--446): an information measure
`f : CompactEnsemble (StateSpace n) → ℝ` is extrinsic if it factors through `ensembleUnion`. -/
def IsExtrinsicMeasure {n : ℕ} (f : CompactEnsemble (StateSpace n) → ℝ) : Prop :=
  ∃ g : Compacts (StateSpace n) → ℝ, ∀ 𝔛 : CompactEnsemble (StateSpace n),
    f 𝔛 = g (ensembleUnion 𝔛)

/-- Characterization of `IsExtrinsicMeasure`. -/
theorem isExtrinsicMeasure_iff {n : ℕ} {f : CompactEnsemble (StateSpace n) → ℝ} :
    IsExtrinsicMeasure f ↔
      ∃ g : Compacts (StateSpace n) → ℝ, ∀ 𝔛 : CompactEnsemble (StateSpace n),
        f 𝔛 = g (ensembleUnion 𝔛) := Iff.rfl

/-- **Definition 3** (lines 452--457): an information measure
`f : CompactEnsemble (StateSpace n) → ℝ` is intrinsic if it factors through `MetaQuotient n`. -/
def IsIntrinsicMeasure {n : ℕ} (f : CompactEnsemble (StateSpace n) → ℝ) : Prop :=
  ∃ g : MetaQuotient n → ℝ, ∀ 𝔛 : CompactEnsemble (StateSpace n),
    f 𝔛 = g (MetaQuotient.mk 𝔛)

/-- Characterization of `IsIntrinsicMeasure`. -/
theorem isIntrinsicMeasure_iff {n : ℕ} {f : CompactEnsemble (StateSpace n) → ℝ} :
    IsIntrinsicMeasure f ↔
      ∃ g : MetaQuotient n → ℝ, ∀ 𝔛 : CompactEnsemble (StateSpace n),
        f 𝔛 = g (MetaQuotient.mk 𝔛) := Iff.rfl

/-- `IsIntrinsicMeasure f` is equivalent to invariance under `IsIntrinsicallyEquiv`. -/
theorem isIntrinsicMeasure_iff_invariant {n : ℕ}
    {f : CompactEnsemble (StateSpace n) → ℝ} :
    IsIntrinsicMeasure f ↔
      ∀ 𝔛 𝔜 : CompactEnsemble (StateSpace n),
        IsIntrinsicallyEquiv (𝔛 : Set (Compacts (StateSpace n)))
          (𝔜 : Set (Compacts (StateSpace n))) → f 𝔛 = f 𝔜 :=
  ⟨fun ⟨g, hg⟩ 𝔛 𝔜 heq ↦ by rw [hg 𝔛, hg 𝔜, MetaQuotient.eq.mpr heq],
    fun hinv ↦ ⟨MetaQuotient.lift f hinv, fun 𝔛 ↦ MetaQuotient.lift_mk f hinv 𝔛⟩⟩

/-- Translate an entire compact information ensemble `𝔛` by a vector `a : StateSpace n`:
`𝔛 + a := { compactTranslate X a | X ∈ 𝔛 }`. -/
noncomputable def translateEnsemble {n : ℕ} (𝔛 : CompactEnsemble (StateSpace n))
    (a : StateSpace n) : CompactEnsemble (StateSpace n) where
  carrier :=
    { carrier := (fun X : Compacts (StateSpace n) ↦ compactTranslate X a) ''
        (𝔛 : Set (Compacts (StateSpace n)))
      isCompact' := 𝔛.carrier.isCompact.image
        (continuous_compactTranslate.comp (continuous_id.prodMk continuous_const)) }
  isEnsemble := by
    refine ⟨⟨⊥, 𝔛.isEnsemble.bot_mem, compactTranslate_bot a⟩, ?_⟩
    rintro _ ⟨X, hX, rfl⟩ Y
    refine ⟨X ⊓ compactTranslate Y (-a), 𝔛.isEnsemble.inf_mem X hX _, ?_⟩
    ext z
    change z ∈ compactTranslate (X ⊓ compactTranslate Y (-a)) a ↔
      z ∈ (compactTranslate X a ⊓ Y : Set (StateSpace n))
    rw [mem_compactTranslate_iff]
    change z - a ∈ (X ⊓ compactTranslate Y (-a) : Set (StateSpace n)) ↔
      z ∈ (compactTranslate X a : Set (StateSpace n)) ∩ (Y : Set (StateSpace n))
    rw [mem_inter_iff, mem_inter_iff]
    change (z - a ∈ X ∧ z - a ∈ compactTranslate Y (-a)) ↔
      (z ∈ compactTranslate X a ∧ z ∈ Y)
    rw [mem_compactTranslate_iff, mem_compactTranslate_iff, sub_neg_eq_add, sub_add_cancel]

/-- Underlying set of `translateEnsemble 𝔛 a`. -/
@[simp, grind =]
theorem coe_translateEnsemble {n : ℕ} (𝔛 : CompactEnsemble (StateSpace n))
    (a : StateSpace n) :
    (translateEnsemble 𝔛 a : Set (Compacts (StateSpace n))) =
      (fun X : Compacts (StateSpace n) ↦ compactTranslate X a) ''
        (𝔛 : Set (Compacts (StateSpace n))) := by
  unfold translateEnsemble; rfl

/-- Membership in `translateEnsemble 𝔛 a`. -/
@[simp, grind =]
theorem mem_translateEnsemble_iff {n : ℕ} {𝔛 : CompactEnsemble (StateSpace n)}
    {a : StateSpace n} {Z : Compacts (StateSpace n)} :
    Z ∈ translateEnsemble 𝔛 a ↔
      ∃ X ∈ (𝔛 : Set (Compacts (StateSpace n))), compactTranslate X a = Z := Iff.rfl

/-- `translateEnsemble 𝔛 a` is intrinsically equivalent to `𝔛`. -/
theorem isIntrinsicallyEquiv_translateEnsemble {n : ℕ}
    (𝔛 : CompactEnsemble (StateSpace n)) (a : StateSpace n) :
    IsIntrinsicallyEquiv (translateEnsemble 𝔛 a : Set (Compacts (StateSpace n)))
      (𝔛 : Set (Compacts (StateSpace n))) := by
  rw [isIntrinsicallyEquiv_iff, coe_translateEnsemble]
  exact ⟨fun _ ⟨X, hX, h⟩ ↦ ⟨-a, by rw [← h]; simpa [compactTranslate_compactTranslate] using hX⟩,
    fun X hX ↦ ⟨a, X, hX, rfl⟩⟩

/-- `ensembleUnion` commutes with `translateEnsemble`. -/
@[simp, grind =]
theorem ensembleUnion_translateEnsemble {n : ℕ}
    (𝔛 : CompactEnsemble (StateSpace n)) (a : StateSpace n) :
    ensembleUnion (translateEnsemble 𝔛 a) = compactTranslate (ensembleUnion 𝔛) a := by
  ext z
  change z ∈ ensembleUnion (translateEnsemble 𝔛 a) ↔
    z ∈ compactTranslate (ensembleUnion 𝔛) a
  rw [mem_ensembleUnion_iff, mem_compactTranslate_iff, mem_ensembleUnion_iff]
  constructor
  · rintro ⟨Z, hZ, hz⟩
    change Z ∈ translateEnsemble 𝔛 a at hZ
    rw [mem_translateEnsemble_iff] at hZ
    rcases hZ with ⟨X, hX, rfl⟩
    exact ⟨X, hX, mem_compactTranslate_iff.mp hz⟩
  · rintro ⟨X, hX, hx⟩
    exact ⟨compactTranslate X a, mem_translateEnsemble_iff.mpr ⟨X, hX, rfl⟩,
      mem_compactTranslate_iff.mpr hx⟩

/-- Extrinsic expectation `𝔈(𝔛) := E(⋃_{X ∈ 𝔛} X)` (Section 3.6, line 460). -/
noncomputable def extrinsicExpectation {n : ℕ}
    (𝔛 : CompactEnsemble (StateSpace n)) : StateSpace n :=
  compactExpectation (ensembleUnion 𝔛)

/-- Unfolding of `extrinsicExpectation 𝔛`. -/
theorem extrinsicExpectation_eq {n : ℕ} (𝔛 : CompactEnsemble (StateSpace n)) :
    extrinsicExpectation 𝔛 = compactExpectation (ensembleUnion 𝔛) := by
  unfold extrinsicExpectation; rfl

/-- Continuity of `extrinsicExpectation` on `CompactEnsemble (StateSpace n)` (line 462). -/
theorem continuous_extrinsicExpectation (n : ℕ) : Continuous (extrinsicExpectation (n := n)) :=
  (continuous_compactExpectation n).comp (continuous_ensembleUnion n)

/-- Extrinsic expectation of `botEnsemble n` is `0`. -/
@[simp, grind =]
theorem extrinsicExpectation_botEnsemble (n : ℕ) :
    extrinsicExpectation (botEnsemble n) = 0 := by
  rw [extrinsicExpectation_eq, ensembleUnion_botEnsemble, compactExpectation_bot]

/-- Extrinsic expectation of `singletonEnsemble x` is `x`. -/
@[simp, grind =]
theorem extrinsicExpectation_singletonEnsemble {n : ℕ} (x : StateSpace n) :
    extrinsicExpectation (singletonEnsemble x) = x := by
  rw [extrinsicExpectation_eq, ensembleUnion_singletonEnsemble, compactExpectation_singleton]

/-- Translation equivariance of `extrinsicExpectation` on nonempty-union ensembles (line 464). -/
theorem extrinsicExpectation_translate {n : ℕ} {𝔛 : CompactEnsemble (StateSpace n)}
    (hne : (ensembleUnion 𝔛 : Set (StateSpace n)).Nonempty) (a : StateSpace n) :
    extrinsicExpectation (translateEnsemble 𝔛 a) = extrinsicExpectation 𝔛 + a := by
  rw [extrinsicExpectation_eq, ensembleUnion_translateEnsemble,
    compactExpectation_compactTranslate hne a, extrinsicExpectation_eq]

/-- Affine image `A 𝔛 + b := {A X + b | X ∈ 𝔛}` of a compact ensemble (`paper.tex` line 464). -/
def affineMapEnsemble {n m : ℕ} (A : StateSpace n →L[ℝ] StateSpace m) (b : StateSpace m)
    (𝔛 : CompactEnsemble (StateSpace n)) : CompactEnsemble (StateSpace m) :=
  𝔛.image (fun x ↦ A x + b) (A.continuous.add continuous_const)

/-- Underlying set of `affineMapEnsemble A b 𝔛`. -/
@[simp, grind =]
theorem coe_affineMapEnsemble {n m : ℕ} (A : StateSpace n →L[ℝ] StateSpace m) (b : StateSpace m)
    (𝔛 : CompactEnsemble (StateSpace n)) :
    ((affineMapEnsemble A b 𝔛 : CompactEnsemble (StateSpace m)) : Set (Compacts (StateSpace m))) =
      (fun X ↦ compactAffineMap A b X) '' (𝔛 : Set (Compacts (StateSpace n))) := by
  ext Y
  simp only [affineMapEnsemble, CompactEnsemble.coe_image, mem_ensembleImage_iff, mem_image]
  constructor <;> rintro ⟨X, hX, rfl⟩ <;> exact ⟨X, hX, Compacts.ext (by simp)⟩

/-- Extrinsic union of `affineMapEnsemble A b 𝔛` equals `compactAffineMap A b (ensembleUnion 𝔛)`. -/
@[simp, grind =]
theorem ensembleUnion_affineMapEnsemble {n m : ℕ} (A : StateSpace n →L[ℝ] StateSpace m)
    (b : StateSpace m) (𝔛 : CompactEnsemble (StateSpace n)) :
    ensembleUnion (affineMapEnsemble A b 𝔛) = compactAffineMap A b (ensembleUnion 𝔛) := by
  ext y
  change y ∈ ensembleUnion (affineMapEnsemble A b 𝔛) ↔
    y ∈ compactAffineMap A b (ensembleUnion 𝔛)
  rw [mem_ensembleUnion_iff, coe_affineMapEnsemble, ← SetLike.mem_coe, coe_compactAffineMap]
  simp only [mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨X, hX, hy⟩
    rw [coe_compactAffineMap] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨x, mem_ensembleUnion_iff.mpr ⟨X, hX, hx⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨X, hX, hxX⟩ := mem_ensembleUnion_iff.mp hx
    refine ⟨X, hX, ?_⟩
    rw [coe_compactAffineMap]
    exact ⟨x, hxX, rfl⟩

/-- Similarity and orthogonal equivariance of `extrinsicExpectation` (line 464). -/
theorem extrinsicExpectation_similarity {n : ℕ} {𝔛 : CompactEnsemble (StateSpace n)}
    (hne : (ensembleUnion 𝔛 : Set (StateSpace n)).Nonempty) {c : ℝ} (hc : 0 ≤ c)
    (U : StateSpace n →ₗᵢ[ℝ] StateSpace n) (b : StateSpace n) :
    extrinsicExpectation
        (affineMapEnsemble
          ((c • (U : StateSpace n →ₗ[ℝ] StateSpace n)).toContinuousLinearMap) b 𝔛) =
      c • U (extrinsicExpectation 𝔛) + b := by
  rw [extrinsicExpectation_eq, ensembleUnion_affineMapEnsemble,
    compactExpectation_similarity hne hc U b, extrinsicExpectation_eq]

/-- Counterexample for Section 3.6 (`paper.tex` line 464): `extrinsicExpectation` fails
general linear equivariance `𝔈(A 𝔛) = A 𝔈(𝔛)` in `n = 2` for
`𝔛 = {⊥, {(0,0)}, {(2,0)}, {(1,1)}}` and `A = diag(1, 2)`. -/
theorem extrinsicExpectation_linear_counterexample :
    let p₀ : StateSpace 2 := WithLp.toLp 2 ![0, 0]
    let p₁ : StateSpace 2 := WithLp.toLp 2 ![2, 0]
    let p₂ : StateSpace 2 := WithLp.toLp 2 ![1, 1]
    let 𝔛 : CompactEnsemble (StateSpace 2) :=
      { carrier := ⟨{(⊥ : Compacts (StateSpace 2)), {p₀}, {p₁}, {p₂}},
          ((isCompact_singleton.insert _).insert _).insert _⟩
        isEnsemble := ⟨Or.inl rfl, fun X hX Y ↦ by
          rcases hX with rfl | rfl | rfl | rfl
          · simp
          · by_cases h : p₀ ∈ (Y : Set (StateSpace 2))
            · right; left; ext z; simp [h]
            · left; ext z; simp [h]
          · by_cases h : p₁ ∈ (Y : Set (StateSpace 2))
            · right; right; left; ext z; simp [h]
            · left; ext z; simp [h]
          · by_cases h : p₂ ∈ (Y : Set (StateSpace 2))
            · right; right; right; ext z; simp [h]
            · left; ext z; simp [h]⟩ }
    let A : StateSpace 2 →L[ℝ] StateSpace 2 :=
      (Matrix.of ![![(1 : ℝ), 0], ![0, 2]]).toEuclideanLin.toContinuousLinearMap
    extrinsicExpectation (affineMapEnsemble A 0 𝔛) ≠ A (extrinsicExpectation 𝔛) := by
  intro p₀ p₁ p₂ 𝔛 A
  let K : Compacts (StateSpace 2) := ⟨{p₀, p₁, p₂}, (isCompact_singleton.insert _).insert _⟩
  have hU : ensembleUnion 𝔛 = K := by
    ext x
    change x ∈ ensembleUnion 𝔛 ↔ x ∈ (K : Set (StateSpace 2))
    rw [mem_ensembleUnion_iff]
    change (∃ X ∈ ({⊥, {p₀}, {p₁}, {p₂}} : Set (Compacts (StateSpace 2))),
      x ∈ (X : Set (StateSpace 2))) ↔ x ∈ ({p₀, p₁, p₂} : Set (StateSpace 2))
    constructor
    · rintro ⟨X, rfl | rfl | rfl | rfl, hx⟩
      · cases hx
      · exact Or.inl (mem_singleton_iff.mp hx)
      · exact Or.inr (Or.inl (mem_singleton_iff.mp hx))
      · exact Or.inr (Or.inr (mem_singleton_iff.mp hx))
    · rintro (rfl | rfl | rfl)
      · exact ⟨{p₀}, Or.inr (Or.inl rfl), mem_singleton p₀⟩
      · exact ⟨{p₁}, Or.inr (Or.inr (Or.inl rfl)), mem_singleton p₁⟩
      · exact ⟨{p₂}, Or.inr (Or.inr (Or.inr rfl)), mem_singleton p₂⟩
  rw [extrinsicExpectation_eq, ensembleUnion_affineMapEnsemble, extrinsicExpectation_eq, hU]
  exact compactExpectation_linear_counterexample

/-- Extrinsic deviation `𝔇(𝔛) := D(⋃_{X ∈ 𝔛} X)` (Section 3.6, line 460). -/
noncomputable def extrinsicDeviation {n : ℕ}
    (D : Compacts (StateSpace n) → ℝ) (𝔛 : CompactEnsemble (StateSpace n)) : ℝ :=
  D (ensembleUnion 𝔛)

/-- Unfolding of `extrinsicDeviation D 𝔛`. -/
theorem extrinsicDeviation_eq {n : ℕ} (D : Compacts (StateSpace n) → ℝ)
    (𝔛 : CompactEnsemble (StateSpace n)) :
    extrinsicDeviation D 𝔛 = D (ensembleUnion 𝔛) := by
  unfold extrinsicDeviation; rfl

/-- `extrinsicDeviation D` is an extrinsic information measure. -/
theorem isExtrinsicMeasure_extrinsicDeviation {n : ℕ}
    (D : Compacts (StateSpace n) → ℝ) : IsExtrinsicMeasure (extrinsicDeviation D) :=
  ⟨D, fun _ ↦ rfl⟩

/-- Continuity of `extrinsicDeviation D` when `D` is a deviation function (line 462). -/
theorem continuous_extrinsicDeviation {n : ℕ}
    {D : Compacts (StateSpace n) → ℝ} (hD : IsDeviationFun D) :
    Continuous (extrinsicDeviation D) :=
  hD.continuous.comp (continuous_ensembleUnion n)

/-- Property 1 of `extrinsicDeviation` (line 469): `𝔇(𝔛) ≥ 0`. -/
theorem extrinsicDeviation_nonneg {n : ℕ} {D : Compacts (StateSpace n) → ℝ}
    (hD : IsDeviationFun D) (𝔛 : CompactEnsemble (StateSpace n)) :
    0 ≤ extrinsicDeviation D 𝔛 :=
  hD.nonneg (ensembleUnion 𝔛)

/-- Property 2 of `extrinsicDeviation` (line 470, guarded by nonempty union and `⊥ ∈ 𝔛`):
`𝔇(𝔛) = 0 ↔ 𝔛 = {⊥, {𝔈(𝔛)}}`. -/
theorem extrinsicDeviation_eq_zero_iff {n : ℕ} {D : Compacts (StateSpace n) → ℝ}
    (hD : IsDeviationFun D) {𝔛 : CompactEnsemble (StateSpace n)}
    (hne : (ensembleUnion 𝔛 : Set (StateSpace n)).Nonempty) :
    extrinsicDeviation D 𝔛 = 0 ↔ 𝔛 = singletonEnsemble (extrinsicExpectation 𝔛) := by
  rw [extrinsicDeviation_eq, hD.eq_zero_iff (ensembleUnion 𝔛) hne, extrinsicExpectation_eq]
  exact ⟨fun h ↦ eq_singletonEnsemble_of_ensembleUnion_eq h,
    fun h ↦ by rw [h, ensembleUnion_singletonEnsemble, compactExpectation_singleton]⟩

/-- Property 3 of `extrinsicDeviation` (line 471): `𝔇(𝔛 - 𝔈(𝔛)) = 𝔇(𝔛)`. -/
theorem extrinsicDeviation_translate {n : ℕ} {D : Compacts (StateSpace n) → ℝ}
    (hD : IsDeviationFun D) (𝔛 : CompactEnsemble (StateSpace n)) :
    extrinsicDeviation D (translateEnsemble 𝔛 (-extrinsicExpectation 𝔛)) =
      extrinsicDeviation D 𝔛 := by
  rw [extrinsicDeviation_eq, extrinsicDeviation_eq, ensembleUnion_translateEnsemble,
    extrinsicExpectation_eq]
  by_cases hne : (ensembleUnion 𝔛 : Set (StateSpace n)).Nonempty
  · exact hD.translation_invariant (ensembleUnion 𝔛) hne
  · rw [not_nonempty_iff_eq_empty] at hne
    have hbot : ensembleUnion 𝔛 = ⊥ := Compacts.ext hne
    rw [hbot, compactTranslate_bot]

/-- Property 4 of `extrinsicDeviation` (line 472): `𝔇(𝔛 ⊓ 𝔜) ≤ 𝔇(𝔛)`. -/
theorem extrinsicDeviation_learn_le {n : ℕ} {D : Compacts (StateSpace n) → ℝ}
    (hD : IsDeviationFun D) (𝔛 𝔜 : CompactEnsemble (StateSpace n)) :
    extrinsicDeviation D (𝔛.learn 𝔜) ≤ extrinsicDeviation D 𝔛 := by
  rw [extrinsicDeviation_eq, extrinsicDeviation_eq, ensembleUnion_learn]
  exact hD.antitone_inf (ensembleUnion 𝔛) (ensembleUnion 𝔜)

/-- Axiom system for an intrinsic deviation measure `D : CompactEnsemble (StateSpace n) → ℝ`
(Section 3.6, lines 474--482). -/
structure IsIntrinsicDeviation {n : ℕ} (D : CompactEnsemble (StateSpace n) → ℝ) : Prop where
  /-- Continuity on `CompactEnsemble (StateSpace n)`. -/
  continuous : Continuous D
  /-- `D` is an intrinsic information measure. -/
  intrinsic : IsIntrinsicMeasure D
  /-- Non-negativity: `D(𝔛) ≥ 0`. -/
  nonneg : ∀ 𝔛 : CompactEnsemble (StateSpace n), 0 ≤ D 𝔛
  /-- Positive definiteness on nonempty-union ensembles (`D(𝔛) = 0 ↔ 𝔛 ∼ {⊥, {𝔈(𝔛)}}`). -/
  eq_zero_iff : ∀ 𝔛 : CompactEnsemble (StateSpace n),
    (ensembleUnion 𝔛 : Set (StateSpace n)).Nonempty →
    (D 𝔛 = 0 ↔
      IsIntrinsicallyEquiv (𝔛 : Set (Compacts (StateSpace n)))
        ({⊥, ({extrinsicExpectation 𝔛} : Compacts (StateSpace n))} :
          Set (Compacts (StateSpace n))))
  /-- Centering / translation invariance: `D(𝔛 - 𝔈(𝔛)) = D(𝔛)`. -/
  translation_invariant : ∀ 𝔛 : CompactEnsemble (StateSpace n),
    D (translateEnsemble 𝔛 (-extrinsicExpectation 𝔛)) = D 𝔛
  /-- Monotonicity under meta-learning: `D(𝔛 ⊓ 𝔜) ≤ D(𝔛)`. -/
  antitone_learn : ∀ 𝔛 𝔜 : CompactEnsemble (StateSpace n), D (𝔛.learn 𝔜) ≤ D 𝔛

/-- The maximal-diameter intrinsic deviation measure
`𝔇_∞^∘(𝔛) := sup_{X ∈ 𝔛} diam(X)` (Section 3.6, line 485). -/
noncomputable def maxDiamDeviation {n : ℕ} (𝔛 : CompactEnsemble (StateSpace n)) : ℝ :=
  sSup ((fun X : Compacts (StateSpace n) ↦ Metric.diam (X : Set (StateSpace n))) ''
    (𝔛 : Set (Compacts (StateSpace n))))

/-- Definitional unfolding of `maxDiamDeviation`. -/
theorem maxDiamDeviation_def {n : ℕ} (𝔛 : CompactEnsemble (StateSpace n)) :
    maxDiamDeviation 𝔛 =
      sSup ((fun X : Compacts (StateSpace n) ↦ Metric.diam (X : Set (StateSpace n))) ''
        (𝔛 : Set (Compacts (StateSpace n)))) := by
  unfold maxDiamDeviation; rfl

/-- Compactness attains the supremum in `maxDiamDeviation 𝔛`. -/
theorem exists_mem_maxDiamDeviation_eq {n : ℕ} (𝔛 : CompactEnsemble (StateSpace n)) :
    ∃ X ∈ (𝔛 : Set (Compacts (StateSpace n))),
      maxDiamDeviation 𝔛 = Metric.diam (X : Set (StateSpace n)) ∧
        ∀ Y ∈ (𝔛 : Set (Compacts (StateSpace n))),
          Metric.diam (Y : Set (StateSpace n)) ≤ Metric.diam (X : Set (StateSpace n)) :=
  𝔛.carrier.isCompact.exists_sSup_image_eq_and_ge ⟨⊥, 𝔛.isEnsemble.bot_mem⟩
    (isDeviationFun_diam n).continuous.continuousOn

/-- Every `X ∈ 𝔛` has `diam X ≤ maxDiamDeviation 𝔛`. -/
theorem diam_le_maxDiamDeviation {n : ℕ} {𝔛 : CompactEnsemble (StateSpace n)}
    {X : Compacts (StateSpace n)} (hX : X ∈ (𝔛 : Set (Compacts (StateSpace n)))) :
    Metric.diam (X : Set (StateSpace n)) ≤ maxDiamDeviation 𝔛 := by
  obtain ⟨Xstar, _, hmax, hge⟩ := exists_mem_maxDiamDeviation_eq 𝔛
  rw [hmax]; exact hge X hX

/-- Upper bound criterion for `maxDiamDeviation 𝔛`. -/
theorem maxDiamDeviation_le {n : ℕ} {𝔛 : CompactEnsemble (StateSpace n)} {r : ℝ}
    (hr : ∀ X ∈ (𝔛 : Set (Compacts (StateSpace n))),
      Metric.diam (X : Set (StateSpace n)) ≤ r) :
    maxDiamDeviation 𝔛 ≤ r := by
  obtain ⟨Xstar, hXstar, hmax, _⟩ := exists_mem_maxDiamDeviation_eq 𝔛
  rw [hmax]; exact hr Xstar hXstar

/-- Non-negativity of `maxDiamDeviation`. -/
theorem maxDiamDeviation_nonneg {n : ℕ} (𝔛 : CompactEnsemble (StateSpace n)) :
    0 ≤ maxDiamDeviation 𝔛 :=
  (Metric.diam_nonneg).trans (diam_le_maxDiamDeviation 𝔛.isEnsemble.bot_mem)

private theorem diam_le_add_two_mul_of_edist_lt {n : ℕ}
    {K L : Compacts (StateSpace n)} {r : ℝ} (hr : 0 < r) (hKL : edist K L < ENNReal.ofReal r) :
    Metric.diam (K : Set (StateSpace n)) ≤ Metric.diam (L : Set (StateSpace n)) + 2 * r := by
  by_cases hKne : (K : Set (StateSpace n)).Nonempty
  · have hLne : (L : Set (StateSpace n)).Nonempty := by
      rw [Compacts.edist_eq] at hKL
      exact Metric.nonempty_of_hausdorffEDist_ne_top hKne (ne_top_of_lt hKL)
    let A : NonemptyCompacts (StateSpace n) := ⟨K, hKne⟩
    let B : NonemptyCompacts (StateSpace n) := ⟨L, hLne⟩
    have hdist_lt : dist B A < r := by
      have hB : edist B A < ENNReal.ofReal r := by
        change edist L K < ENNReal.ofReal r
        rw [edist_comm]; exact hKL
      rw [edist_dist] at hB
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hB
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    obtain ⟨x', hx', hxx'⟩ := L.isCompact.exists_infDist_eq_dist hLne x
    obtain ⟨y', hy', hyy'⟩ := L.isCompact.exists_infDist_eq_dist hLne y
    have h1 : dist x x' ≤ dist B A := by
      rw [← hxx', dist_comm B A]
      exact Metric.infDist_le_hausdorffDist_of_mem hx (edist_ne_top A B)
    have h2 : dist y y' ≤ dist B A := by
      rw [← hyy', dist_comm B A]
      exact Metric.infDist_le_hausdorffDist_of_mem hy (edist_ne_top A B)
    have h3 : dist x' y' ≤ Metric.diam (L : Set (StateSpace n)) :=
      Metric.dist_le_diam_of_mem L.isCompact.isBounded hx' hy'
    linarith [dist_triangle4 x x' y' y, dist_comm y' y]
  · rw [not_nonempty_iff_eq_empty] at hKne
    rw [hKne, Metric.diam_empty]
    linarith [Metric.diam_nonneg (s := (L : Set (StateSpace n)))]

/-- Continuity of `maxDiamDeviation` on `CompactEnsemble (StateSpace n)`. -/
theorem continuous_maxDiamDeviation (n : ℕ) : Continuous (maxDiamDeviation (n := n)) := by
  rw [EMetric.continuous_iff]
  intro 𝔛 ε hε
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ENNReal.ofReal ε₀ < ε := by
    rcases eq_or_ne ε ⊤ with rfl | hne
    · exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩
    · refine ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' hne), ?_⟩
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_toReal hne, ENNReal.ofReal_ofNat]
      exact ENNReal.half_lt_self hε.ne' hne
  refine ⟨ENNReal.ofReal (ε₀ / 3), ENNReal.ofReal_pos.mpr (by linarith), fun 𝔜 h𝔜𝔛 ↦ ?_⟩
  have h1 : maxDiamDeviation 𝔜 ≤ maxDiamDeviation 𝔛 + 2 * (ε₀ / 3) := by
    obtain ⟨Ystar, hYstar, hmax, _⟩ := exists_mem_maxDiamDeviation_eq 𝔜
    rw [hmax]
    have hhed : hausdorffEDist (𝔜 : Set (Compacts (StateSpace n)))
        (𝔛 : Set (Compacts (StateSpace n))) < ENNReal.ofReal (ε₀ / 3) := h𝔜𝔛
    obtain ⟨X, hX, hYX⟩ := exists_edist_lt_of_hausdorffEDist_lt hYstar hhed
    have hle := diam_le_add_two_mul_of_edist_lt (r := ε₀ / 3) (by linarith) hYX
    linarith [diam_le_maxDiamDeviation hX]
  have h2 : maxDiamDeviation 𝔛 ≤ maxDiamDeviation 𝔜 + 2 * (ε₀ / 3) := by
    obtain ⟨Xstar, hXstar, hmax, _⟩ := exists_mem_maxDiamDeviation_eq 𝔛
    rw [hmax]
    have hhed : hausdorffEDist (𝔛 : Set (Compacts (StateSpace n)))
        (𝔜 : Set (Compacts (StateSpace n))) < ENNReal.ofReal (ε₀ / 3) := by
      rw [hausdorffEDist_comm]; exact h𝔜𝔛
    obtain ⟨Y, hY, hXY⟩ := exists_edist_lt_of_hausdorffEDist_lt hXstar hhed
    have hle := diam_le_add_two_mul_of_edist_lt (r := ε₀ / 3) (by linarith) hXY
    linarith [diam_le_maxDiamDeviation hY]
  rw [edist_dist, Real.dist_eq]
  have habs : |maxDiamDeviation 𝔜 - maxDiamDeviation 𝔛| < ε₀ := by
    rw [abs_lt]; constructor <;> linarith
  exact ((ENNReal.ofReal_lt_ofReal_iff hε₀_pos).mpr habs).trans hε₀_le

/-- Positive-definiteness of `maxDiamDeviation` on nonempty-union ensembles. -/
theorem maxDiamDeviation_eq_zero_iff_of_nonempty {n : ℕ}
    {𝔛 : CompactEnsemble (StateSpace n)}
    (hne : (ensembleUnion 𝔛 : Set (StateSpace n)).Nonempty) :
    maxDiamDeviation 𝔛 = 0 ↔
      IsIntrinsicallyEquiv (𝔛 : Set (Compacts (StateSpace n)))
        ({⊥, ({extrinsicExpectation 𝔛} : Compacts (StateSpace n))} :
          Set (Compacts (StateSpace n))) := by
  let y := extrinsicExpectation 𝔛
  constructor
  · intro hzero
    rw [isIntrinsicallyEquiv_iff]
    constructor
    · intro X hX
      have hdiam : Metric.diam (X : Set (StateSpace n)) = 0 :=
        le_antisymm ((diam_le_maxDiamDeviation hX).trans hzero.le) Metric.diam_nonneg
      rcases (X : Set (StateSpace n)).eq_empty_or_nonempty with hXe | ⟨x, hx⟩
      · have hXbot : X = ⊥ := Compacts.ext hXe
        exact ⟨0, Or.inl (by rw [hXbot, compactTranslate_bot])⟩
      · have hX_eq : X = ({x} : Compacts (StateSpace n)) := by
          have hsub : (X : Set (StateSpace n)).Subsingleton := fun u hu v hv ↦
            dist_le_zero.mp (hdiam ▸ Metric.dist_le_diam_of_mem X.isCompact.isBounded hu hv)
          exact Compacts.ext (hsub.eq_singleton_of_mem hx)
        refine ⟨y - x, Or.inr ?_⟩
        rw [hX_eq]
        ext z
        change z ∈ compactTranslate ({x} : Compacts (StateSpace n)) (y - x) ↔
          z ∈ ({extrinsicExpectation 𝔛} : Compacts (StateSpace n))
        rw [mem_compactTranslate_iff]
        change z - (y - x) ∈ ({x} : Set (StateSpace n)) ↔
          z ∈ ({extrinsicExpectation 𝔛} : Set (StateSpace n))
        simp only [mem_singleton_iff]
        dsimp only [y]
        exact ⟨fun hz ↦ (eq_add_of_sub_eq hz).trans (by abel), fun hz ↦ by rw [hz]; abel⟩
    · intro Y hY
      rcases hY with rfl | rfl
      · exact ⟨0, by rw [compactTranslate_bot]; exact 𝔛.isEnsemble.bot_mem⟩
      · obtain ⟨x₀, hx₀⟩ := hne
        obtain ⟨X₀, hX₀, hx₀X₀⟩ := mem_ensembleUnion_iff.mp hx₀
        have hx₀_mem : ({x₀} : Compacts (StateSpace n)) ∈ 𝔛 := by
          have hinf : X₀ ⊓ ({x₀} : Compacts (StateSpace n)) = {x₀} :=
            inf_of_le_right (singleton_subset_iff.mpr hx₀X₀)
          rw [← hinf]; exact 𝔛.isEnsemble.inf_mem X₀ hX₀ _
        refine ⟨x₀ - y, ?_⟩
        have heq : compactTranslate ({y} : Compacts (StateSpace n)) (x₀ - y) = {x₀} := by
          ext z
          change z ∈ compactTranslate ({y} : Compacts (StateSpace n)) (x₀ - y) ↔
            z ∈ ({x₀} : Compacts (StateSpace n))
          rw [mem_compactTranslate_iff]
          change z - (x₀ - y) ∈ ({y} : Set (StateSpace n)) ↔ z ∈ ({x₀} : Set (StateSpace n))
          simp only [mem_singleton_iff]
          exact ⟨fun hz ↦ (eq_add_of_sub_eq hz).trans (by abel), fun hz ↦ by rw [hz]; abel⟩
        rwa [heq]
  · intro heq
    rw [isIntrinsicallyEquiv_iff] at heq
    refine le_antisymm (maxDiamDeviation_le fun X hX ↦ ?_) (maxDiamDeviation_nonneg 𝔛)
    obtain ⟨a, ha⟩ := heq.1 X hX
    have hdiam : Metric.diam (X : Set (StateSpace n)) =
        Metric.diam (compactTranslate X a : Set (StateSpace n)) :=
      ((isometry_add_right a).diam_image (X : Set (StateSpace n))).symm
    rw [hdiam]
    rcases ha with hbot | hsing
    · rw [hbot]; simp
    · have hsing' : compactTranslate X a = {y} := hsing
      rw [hsing']; simp

private theorem diam_compactTranslate {n : ℕ} (X : Compacts (StateSpace n)) (a : StateSpace n) :
    Metric.diam (compactTranslate X a : Set (StateSpace n)) =
      Metric.diam (X : Set (StateSpace n)) := by
  rw [coe_compactTranslate]
  exact (isometry_add_right a).diam_image (X : Set (StateSpace n))

/-- **Lemma 1** (`\label{lem::IntrinsicDeviation}`, lines 491--512): `maxDiamDeviation` is an
intrinsic deviation measure on `CompactEnsemble (StateSpace n)`. -/
theorem isIntrinsicDeviation_maxDiam (n : ℕ) :
    IsIntrinsicDeviation (maxDiamDeviation (n := n)) where
  continuous := continuous_maxDiamDeviation n
  intrinsic := by
    rw [isIntrinsicMeasure_iff_invariant]
    intro 𝔛 𝔜 heq
    rw [isIntrinsicallyEquiv_iff] at heq
    apply le_antisymm
    · obtain ⟨Xstar, hXstar, hmax, _⟩ := exists_mem_maxDiamDeviation_eq 𝔛
      obtain ⟨a, ha⟩ := heq.1 Xstar hXstar
      rw [hmax, ← diam_compactTranslate Xstar a]
      exact diam_le_maxDiamDeviation ha
    · obtain ⟨Ystar, hYstar, hmax, _⟩ := exists_mem_maxDiamDeviation_eq 𝔜
      obtain ⟨b, hb⟩ := heq.2 Ystar hYstar
      rw [hmax, ← diam_compactTranslate Ystar b]
      exact diam_le_maxDiamDeviation hb
  nonneg := maxDiamDeviation_nonneg
  eq_zero_iff _ hne := maxDiamDeviation_eq_zero_iff_of_nonempty hne
  translation_invariant 𝔛 := by
    have heq := isIntrinsicallyEquiv_translateEnsemble 𝔛 (-extrinsicExpectation 𝔛)
    rw [isIntrinsicallyEquiv_iff] at heq
    apply le_antisymm
    · obtain ⟨Zstar, hZstar, hmax, _⟩ :=
        exists_mem_maxDiamDeviation_eq (translateEnsemble 𝔛 (-extrinsicExpectation 𝔛))
      obtain ⟨a, ha⟩ := heq.1 Zstar hZstar
      rw [hmax, ← diam_compactTranslate Zstar a]
      exact diam_le_maxDiamDeviation ha
    · obtain ⟨Xstar, hXstar, hmax, _⟩ := exists_mem_maxDiamDeviation_eq 𝔛
      obtain ⟨b, hb⟩ := heq.2 Xstar hXstar
      rw [hmax, ← diam_compactTranslate Xstar b]
      exact diam_le_maxDiamDeviation hb
  antitone_learn 𝔛 𝔜 := by
    refine maxDiamDeviation_le fun Z hZ ↦ ?_
    change Z ∈ 𝔛.learn 𝔜 at hZ
    rw [CompactEnsemble.mem_learn_iff] at hZ
    exact diam_le_maxDiamDeviation hZ.1

/-- Counterexample showing why `(ensembleUnion 𝔛 : Set _).Nonempty` is required in
`maxDiamDeviation_eq_zero_iff_of_nonempty`: on `botEnsemble 1` (`{⊥}`), `maxDiamDeviation`
vanishes yet `{⊥}` is not intrinsically equivalent to `{⊥, {0}}`. -/
theorem maxDiamDeviation_botEnsemble_counterexample :
    maxDiamDeviation (botEnsemble 1) = 0 ∧
      ¬ IsIntrinsicallyEquiv (botEnsemble 1 : Set (Compacts (StateSpace 1)))
        (singletonEnsemble (0 : StateSpace 1) : Set (Compacts (StateSpace 1))) := by
  refine ⟨le_antisymm (maxDiamDeviation_le fun X hX ↦ by
      have hX' : X = ⊥ := hX
      rw [hX']; simp) (maxDiamDeviation_nonneg (botEnsemble 1)), fun h ↦ ?_⟩
  rw [isIntrinsicallyEquiv_iff] at h
  obtain ⟨b, hb⟩ := h.2 ({(0 : StateSpace 1)} : Compacts (StateSpace 1)) (Or.inr rfl)
  have hbot : compactTranslate ({(0 : StateSpace 1)} : Compacts (StateSpace 1)) b = ⊥ := hb
  rw [compactTranslate_eq_bot_iff] at hbot
  have h0 : (0 : StateSpace 1) ∈ ({(0 : StateSpace 1)} : Compacts (StateSpace 1)) :=
    mem_singleton 0
  rw [hbot] at h0
  exact h0

/-! ### Section 3.6, Example 1: Prior vs posterior extrinsic and intrinsic deviation -/

section Example1

/-- The posterior ensemble `𝔛^+ = 𝔛 ⊓ 𝔙` of Section 3.4/3.6 packaged as a
`CompactEnsemble (StateSpace 1)` (compact since closed subset of `[-3, 3]`-upper Vietoris). -/
def posteriorEnsemble1DCompact : CompactEnsemble (StateSpace 1) where
  carrier :=
    { carrier := ((priorEnsemble1D.toClosedEnsemble.learn sensorEnsemble1D :
        ClosedEnsemble (StateSpace 1)) : Set (Compacts (StateSpace 1)))
      isCompact' := by
        let B : Set (StateSpace 1) := {x | x 0 ∈ Icc (-3 : ℝ) 3}
        have hB_cl : IsClosed B :=
          isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
        have hB_bdd : Bornology.IsBounded B := by
          rw [Metric.isBounded_iff]
          refine ⟨6, fun x hx y hy ↦ ?_⟩
          rw [dist_stateSpace1, abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
        have hsub : ((priorEnsemble1D.toClosedEnsemble.learn sensorEnsemble1D :
            ClosedEnsemble (StateSpace 1)) : Set (Compacts (StateSpace 1))) ⊆
            Compacts.vietorisUpper B := by
          rw [posteriorEnsemble1D_eq]
          rintro X ⟨a, ha⟩ x hx
          have h := ha x hx
          exact ⟨(le_max_right a (-3)).trans h.1, by linarith [h.2, min_le_left 1 a]⟩
        exact (Compacts.isCompact_vietorisUpper
          (isCompact_iff_isClosed_bounded.mpr ⟨hB_cl, hB_bdd⟩)).of_isClosed_subset
          (priorEnsemble1D.toClosedEnsemble.learn sensorEnsemble1D).carrier.isClosed hsub }
  isEnsemble := (priorEnsemble1D.toClosedEnsemble.learn sensorEnsemble1D).isEnsemble

/-- Underlying set of `posteriorEnsemble1DCompact` matches
`priorEnsemble1D.toClosedEnsemble.learn sensorEnsemble1D`. -/
@[simp, grind =]
theorem coe_posteriorEnsemble1DCompact :
    (posteriorEnsemble1DCompact : Set (Compacts (StateSpace 1))) =
      ((priorEnsemble1D.toClosedEnsemble.learn sensorEnsemble1D :
        ClosedEnsemble (StateSpace 1)) : Set (Compacts (StateSpace 1))) := by
  unfold posteriorEnsemble1DCompact; rfl

/-- Explicit interval characterization of `posteriorEnsemble1DCompact` (via
`posteriorEnsemble1D_eq`). -/
theorem mem_posteriorEnsemble1DCompact_iff {X : Compacts (StateSpace 1)} :
    X ∈ posteriorEnsemble1DCompact ↔
      ∃ a : ℝ, ∀ x ∈ (X : Set (StateSpace 1)), x 0 ∈ Icc (max a (-3)) (2 + min 1 a) := by
  change X ∈ (posteriorEnsemble1DCompact : Set (Compacts (StateSpace 1))) ↔ _
  rw [coe_posteriorEnsemble1DCompact, posteriorEnsemble1D_eq]
  rfl

private theorem coe_ensembleUnion_prior1D :
    (ensembleUnion priorEnsemble1D : Set (StateSpace 1)) =
      {x : StateSpace 1 | x 0 ∈ Icc (-3 : ℝ) 3} := by
  ext x
  simp only [coe_ensembleUnion, mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨X, hX, hx⟩
    change X ∈ priorEnsemble1D at hX
    rw [mem_priorEnsemble1D_iff] at hX
    exact hX x hx
  · intro hx
    refine ⟨{x}, ?_, mem_singleton x⟩
    change ({x} : Compacts (StateSpace 1)) ∈ priorEnsemble1D
    rw [mem_priorEnsemble1D_iff]
    intro z hz
    have hzx : z = x := hz
    rwa [hzx]

private theorem coe_ensembleUnion_posterior1D :
    (ensembleUnion posteriorEnsemble1DCompact : Set (StateSpace 1)) =
      {x : StateSpace 1 | x 0 ∈ Icc (-3 : ℝ) 3} := by
  ext x
  simp only [coe_ensembleUnion, mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨X, hX, hx⟩
    obtain ⟨a, ha⟩ := mem_posteriorEnsemble1DCompact_iff.mp hX
    have h := ha x hx
    exact ⟨(le_max_right a (-3)).trans h.1, by linarith [h.2, min_le_left 1 a]⟩
  · intro hx
    refine ⟨{x}, mem_posteriorEnsemble1DCompact_iff.mpr ⟨x 0, fun z hz ↦ ?_⟩, mem_singleton x⟩
    have hzx : z = x := hz; rw [hzx]
    refine ⟨max_le le_rfl hx.1, ?_⟩
    rcases le_total 1 (x 0) with h1 | h1
    · rw [min_eq_left h1]; linarith [hx.2]
    · rw [min_eq_right h1]; linarith

private theorem diam_interval_neg3_3 :
    Metric.diam {x : StateSpace 1 | x 0 ∈ Icc (-3 : ℝ) 3} = 6 := by
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
    rw [dist_stateSpace1, abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · let a : StateSpace 1 := EuclideanSpace.single 0 (-3)
    let b : StateSpace 1 := EuclideanSpace.single 0 3
    have hbdd : Bornology.IsBounded {x : StateSpace 1 | x 0 ∈ Icc (-3 : ℝ) 3} := by
      rw [Metric.isBounded_iff]
      refine ⟨6, fun x hx y hy ↦ ?_⟩
      rw [dist_stateSpace1, abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have hdist : dist a b = 6 := by rw [dist_stateSpace1]; simp [a, b]; norm_num
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem hbdd (by simp [a]) (by simp [b])

/-- **Example 1** (lines 525--534): with `D = diam`, the extrinsic deviations of prior and
posterior coincide (`𝔇(𝔛) = 𝔇(𝔛^+) = 6`), whereas the intrinsic deviation strictly decreases
(`𝔇_∞^∘(𝔛) = 6 > 2 = 𝔇_∞^∘(𝔛^+)`). -/
theorem example1_extrinsic_and_intrinsic_deviation :
    let diam : Compacts (StateSpace 1) → ℝ := fun K ↦ Metric.diam (K : Set (StateSpace 1))
    extrinsicDeviation diam priorEnsemble1D = 6 ∧
      extrinsicDeviation diam posteriorEnsemble1DCompact = 6 ∧
      maxDiamDeviation priorEnsemble1D = 6 ∧
      maxDiamDeviation posteriorEnsemble1DCompact = 2 := by
  intro diam
  have hExtPrior : extrinsicDeviation diam priorEnsemble1D = 6 := by
    rw [extrinsicDeviation_eq]
    change Metric.diam (ensembleUnion priorEnsemble1D : Set (StateSpace 1)) = 6
    rw [coe_ensembleUnion_prior1D, diam_interval_neg3_3]
  have hExtPost : extrinsicDeviation diam posteriorEnsemble1DCompact = 6 := by
    rw [extrinsicDeviation_eq]
    change Metric.diam (ensembleUnion posteriorEnsemble1DCompact : Set (StateSpace 1)) = 6
    rw [coe_ensembleUnion_posterior1D, diam_interval_neg3_3]
  have hIntPrior : maxDiamDeviation priorEnsemble1D = 6 := by
    apply le_antisymm
    · refine maxDiamDeviation_le fun X hX ↦ ?_
      change X ∈ priorEnsemble1D at hX
      rw [mem_priorEnsemble1D_iff] at hX
      refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
      rw [dist_stateSpace1, abs_le]
      have hx' := hX x hx; have hy' := hX y hy
      constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]
    · let a : StateSpace 1 := EuclideanSpace.single 0 (-3)
      let b : StateSpace 1 := EuclideanSpace.single 0 3
      let K : Compacts (StateSpace 1) := ({a} : Compacts (StateSpace 1)) ⊔ {b}
      have hK_mem : K ∈ priorEnsemble1D := by
        rw [mem_priorEnsemble1D_iff]
        intro x hx
        rcases hx with rfl | rfl <;> simp [a, b]
      have hdist : dist a b = 6 := by rw [dist_stateSpace1]; simp [a, b]; norm_num
      have hle : dist a b ≤ Metric.diam (K : Set (StateSpace 1)) :=
        Metric.dist_le_diam_of_mem K.isCompact.isBounded (Or.inl rfl) (Or.inr rfl)
      rw [hdist] at hle
      exact hle.trans (diam_le_maxDiamDeviation hK_mem)
  have hIntPost : maxDiamDeviation posteriorEnsemble1DCompact = 2 := by
    apply le_antisymm
    · refine maxDiamDeviation_le fun X hX ↦ ?_
      obtain ⟨c, hc⟩ := mem_posteriorEnsemble1DCompact_iff.mp hX
      refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
      rw [dist_stateSpace1, abs_le]
      have hxc := hc x hx; have hyc := hc y hy
      have h1 : c ≤ max c (-3) := le_max_left c (-3)
      have h2 : 2 + min 1 c ≤ c + 2 := by linarith [min_le_right 1 c]
      constructor <;> linarith [hxc.1, hxc.2, hyc.1, hyc.2]
    · let a : StateSpace 1 := EuclideanSpace.single 0 (-1)
      let b : StateSpace 1 := EuclideanSpace.single 0 1
      let K : Compacts (StateSpace 1) := ({a} : Compacts (StateSpace 1)) ⊔ {b}
      have hK_mem : K ∈ posteriorEnsemble1DCompact := by
        rw [mem_posteriorEnsemble1DCompact_iff]
        exact ⟨-1, fun x hx ↦ by rcases hx with rfl | rfl <;> simp [a, b]; norm_num⟩
      have hdist : dist a b = 2 := by rw [dist_stateSpace1]; simp [a, b]; norm_num
      have hle : dist a b ≤ Metric.diam (K : Set (StateSpace 1)) :=
        Metric.dist_le_diam_of_mem K.isCompact.isBounded (Or.inl rfl) (Or.inr rfl)
      rw [hdist] at hle
      exact hle.trans (diam_le_maxDiamDeviation hK_mem)
  exact ⟨hExtPrior, hExtPost, hIntPrior, hIntPost⟩

end Example1

end ExtrinsicAndIntrinsic

end Papers.arxiv_2307_04146
