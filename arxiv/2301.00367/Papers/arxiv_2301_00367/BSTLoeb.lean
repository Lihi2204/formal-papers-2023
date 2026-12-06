module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Hrbacek, Mikhail G. Katz,
   "Constructing nonstandard hulls and Loeb measures in internal set theories",
   arXiv:2301.00367, https://arxiv.org/abs/2301.00367, DOI: https://doi.org/10.1017/bsl.2022.43.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00367.BSTHulls
public import Papers.arxiv_2301_00367.LebesgueFromLoeb
public import Papers.arxiv_2301_00367.LoebMeasure

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# `BST` Coding Construction of Loeb Measures and Lebesgue Measure (Subsections 4.5–4.6)

This module formalizes Subsections 4.5 and 4.6 of Hrbacek and Katz (`arXiv:2301.00367`) inside a
`BST` extension `e : ZFSet.{u} ↪ₑ[Language.set] M`, constructing the Loeb measure space of
Subsection 4.5 directly on `quotientW` ($O^I / w$, Definition 3.10) and bridging Proposition 4.12
and Subsection 4.6 to `LoebMeasure.lean` and `LebesgueFromLoeb.lean` via `bstUltrafilter` and
`bstNatUltrafilter`:

1. **Loeb measures in `BST` (Subsection 4.5)**:
   - `bstLoebCarrier`, `bstLoebCarrierEquiv`: $[\Omega]_w \subseteq O^I / w$ (`quotientW e I w O`)
     canonically identified with `loebCarrier (bstUltrafilter e I w hw) M_fam`.
   - `bstLoebCyl`, `bstLoebAlgebra`, `bstLoebAddContent`, `bstLoebSigmaAlgebra`,
     `bstLoebPreMeasure`, `bstLoebMeasure` (requiring `IsGoodW e w`).
   - `bstLoebAddContent_iUnion_eq_tsum` (Lemma 4.9 under `IsGoodW e w`).
   - **Proposition 4.12 (`embedding`) in `BST`**:
     - `bst_loebSigmaAlgebraEmbedding` and `bst_loebMeasureAlgebraEmbedding`: sharp repaired
       embeddings directly under `IsGoodW e w`, `IsGoodW e z`, and
       `∀ x, IsWStandard e w x → IsWStandard e z x` ($\mathbb{S}_w \subseteq \mathbb{S}_z$).
2. **Lebesgue measure from Loeb measure in `BST` (Subsection 4.6, Theorem 4.13)**:
   - Given any nonstandard integer `ν ∈_M e ZFSet.omega` (`¬ IsStandard e ν`),
     `bstNatUltrafilter e ν hν` is countably incomplete (`isCountablyIncomplete_bstNatUltrafilter`),
     bridging `loebLebesgueSet (bstNatUltrafilter e ν hν) ...` and
     `loebLebesgueMeasure (bstNatUltrafilter e ν hν) ...` to Lebesgue measurable sets and
     Lebesgue measure on `[0, 1]` (`bst_mem_loebLebesgueSet_iff_nullMeasurableSet`,
     `bst_loebLebesgueMeasure_eq_volume`).

## Source correspondence

- `main.tex` (`arXiv:2301.00367`, §4.5–4.6, lines 995–1182).
-/

public section

namespace Papers.arxiv_2301_00367

open Cardinal Filter FirstOrder FirstOrder.Language FirstOrder.Language.Structure MeasureTheory
open scoped ENNReal Function

universe u v w

section BSTLoebMeasure

variable {M : Type w} [Language.set.Structure M] (e : ZFSet.{u} ↪ₑ[Language.set] M)

/-- The Loeb carrier $[\Omega]_w$ realized inside `quotientW e I w O` ($O^I / w$). -/
@[expose] def bstLoebCarrier {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (M_fam : InternalFinAddMeasure O I) : Type (u + 1) :=
  { q : quotientW e I w O //
    Filter.Germ.LiftRel (· ∈ ·) (quotientWEquivUltrapower e hw O q)
      (M_fam.Ω : Filter.Germ (bstUltrafilter e I w hw : Filter I) (Set O)) }

/-- Canonical equivalence between `bstLoebCarrier e hw M_fam` and
`loebCarrier (bstUltrafilter e I w hw) M_fam`. -/
noncomputable def bstLoebCarrierEquiv {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (M_fam : InternalFinAddMeasure O I) :
    bstLoebCarrier e hw M_fam ≃ loebCarrier (bstUltrafilter e I w hw) M_fam where
  toFun q := loebCarrier.mk (quotientWEquivUltrapower e hw O q.1) q.2
  invFun x := ⟨(quotientWEquivUltrapower e hw O).symm (loebCarrier.val x), by
    simpa only [Equiv.apply_symm_apply] using loebCarrier.mem_Ω x⟩
  left_inv q := Subtype.ext (by
    change (quotientWEquivUltrapower e hw O).symm
      (loebCarrier.val (loebCarrier.mk (quotientWEquivUltrapower e hw O q.1) q.2)) = q.1
    rw [loebCarrier.val_mk, Equiv.symm_apply_apply])
  right_inv x := loebCarrier.ext (by
    change loebCarrier.val (loebCarrier.mk
      (quotientWEquivUltrapower e hw O ((quotientWEquivUltrapower e hw O).symm (loebCarrier.val x)))
      _) = loebCarrier.val x
    rw [loebCarrier.val_mk, Equiv.apply_symm_apply])

/-- Underlying ultrafilter-carrier element of `bstLoebCarrierEquiv e hw M_fam q`. -/
@[simp]
theorem bstLoebCarrierEquiv_apply_val {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (M_fam : InternalFinAddMeasure O I) (q : bstLoebCarrier e hw M_fam) :
    loebCarrier.val (bstLoebCarrierEquiv e hw M_fam q) =
      quotientWEquivUltrapower e hw O q.1 := by
  change loebCarrier.val (loebCarrier.mk (quotientWEquivUltrapower e hw O q.1) q.2) =
    quotientWEquivUltrapower e hw O q.1
  rw [loebCarrier.val_mk (M := M_fam)]

/-- Underlying `quotientW` element of `(bstLoebCarrierEquiv e hw M_fam).symm x`. -/
@[simp]
theorem bstLoebCarrierEquiv_symm_apply_val {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (M_fam : InternalFinAddMeasure O I)
    (x : loebCarrier (bstUltrafilter e I w hw) M_fam) :
    ((bstLoebCarrierEquiv e hw M_fam).symm x).1 =
      (quotientWEquivUltrapower e hw O).symm (loebCarrier.val x) := by rfl

/-- Cylinder subset $[X]_w \subseteq [\Omega]_w$ in `bstLoebCarrier e hw M_fam`. -/
noncomputable def bstLoebCyl {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (M_fam : InternalFinAddMeasure O I) (X : I → Set O) : Set (bstLoebCarrier e hw M_fam) :=
  bstLoebCarrierEquiv e hw M_fam ⁻¹' loebCyl (bstUltrafilter e I w hw) M_fam X

/-- Definitional unfolding of `bstLoebCyl`. -/
theorem bstLoebCyl_def {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (M_fam : InternalFinAddMeasure O I) (X : I → Set O) :
    bstLoebCyl e hw M_fam X =
      bstLoebCarrierEquiv e hw M_fam ⁻¹'
        loebCyl (bstUltrafilter e I w hw) M_fam X := by rfl

/-- Membership characterization of `bstLoebCyl`. -/
@[simp]
theorem mem_bstLoebCyl_iff {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (M_fam : InternalFinAddMeasure O I) (X : I → Set O) (q : bstLoebCarrier e hw M_fam) :
    q ∈ bstLoebCyl e hw M_fam X ↔
      bstLoebCarrierEquiv e hw M_fam q ∈
        loebCyl (bstUltrafilter e I w hw) M_fam X := by rfl

/-- Preimage of `bstLoebCyl` under `(bstLoebCarrierEquiv e hw M_fam).symm` is `loebCyl`. -/
@[simp]
theorem preimage_bstLoebCarrierEquiv_symm_bstLoebCyl {I O : ZFSet.{u}} {w : M}
    (hw : memM w (e I)) (M_fam : InternalFinAddMeasure O I) (X : I → Set O) :
    (bstLoebCarrierEquiv e hw M_fam).symm ⁻¹' bstLoebCyl e hw M_fam X =
      loebCyl (bstUltrafilter e I w hw) M_fam X := by
  ext x; simp [bstLoebCyl_def e hw M_fam X]

/-- Full-space cylinder `bstLoebCyl e hw M_fam M_fam.Ω = Set.univ`. -/
@[simp]
theorem bstLoebCyl_univ {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (M_fam : InternalFinAddMeasure O I) :
    bstLoebCyl e hw M_fam M_fam.Ω = Set.univ := by
  rw [bstLoebCyl_def, loebCyl_univ (bstUltrafilter e I w hw) M_fam, Set.preimage_univ]

/-- Loeb algebra $\mathcal{B}_w$ on `bstLoebCarrier e hw M_fam`. -/
def bstLoebAlgebra {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (M_fam : InternalFinAddMeasure O I) : Set (Set (bstLoebCarrier e hw M_fam)) :=
  { S | ∃ X : I → Set O,
    (∀ᶠ i in (bstUltrafilter e I w hw : Filter I), X i ∈ M_fam.algebra i) ∧
    S = bstLoebCyl e hw M_fam X }

/-- Definitional unfolding of `bstLoebAlgebra`. -/
theorem bstLoebAlgebra_def {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (M_fam : InternalFinAddMeasure O I) :
    bstLoebAlgebra e hw M_fam =
      { S | ∃ X : I → Set O,
        (∀ᶠ i in (bstUltrafilter e I w hw : Filter I), X i ∈ M_fam.algebra i) ∧
        S = bstLoebCyl e hw M_fam X } := by rfl

/-- Membership characterization of `bstLoebAlgebra`. -/
theorem mem_bstLoebAlgebra_iff {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (M_fam : InternalFinAddMeasure O I) {S : Set (bstLoebCarrier e hw M_fam)} :
    S ∈ bstLoebAlgebra e hw M_fam ↔
      ∃ X : I → Set O,
        (∀ᶠ i in (bstUltrafilter e I w hw : Filter I), X i ∈ M_fam.algebra i) ∧
        S = bstLoebCyl e hw M_fam X := by rfl

/-- Every cylinder of an internal algebra family belongs to `bstLoebAlgebra`. -/
theorem bstLoebCyl_mem_bstLoebAlgebra {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {M_fam : InternalFinAddMeasure O I} {X : I → Set O}
    (hX : ∀ᶠ i in (bstUltrafilter e I w hw : Filter I), X i ∈ M_fam.algebra i) :
    bstLoebCyl e hw M_fam X ∈ bstLoebAlgebra e hw M_fam :=
  ⟨X, hX, rfl⟩

theorem isSetAlgebra_bstLoebAlgebra {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (M_fam : InternalFinAddMeasure O I) :
    MeasureTheory.IsSetAlgebra (bstLoebAlgebra e hw M_fam) := by
  have heq : bstLoebAlgebra e hw M_fam =
      (fun T ↦ (bstLoebCarrierEquiv e hw M_fam) ⁻¹' T) ''
        loebAlgebra (bstUltrafilter e I w hw) M_fam := by
    ext S
    simp only [bstLoebAlgebra, Set.mem_image, mem_loebAlgebra_iff, bstLoebCyl, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
      exact ⟨X, hX, rfl⟩
  rw [heq]
  have hAlg := isSetAlgebra_loebAlgebra (bstUltrafilter e I w hw) M_fam
  refine
    { empty_mem := ⟨∅, hAlg.empty_mem, rfl⟩
      compl_mem := by
        intro s hs
        rcases hs with ⟨T, hT, rfl⟩
        exact ⟨Tᶜ, hAlg.compl_mem hT, rfl⟩
      union_mem := by
        intro s t hs ht
        rcases hs with ⟨T₁, hT₁, rfl⟩
        rcases ht with ⟨T₂, hT₂, rfl⟩
        exact ⟨T₁ ∪ T₂, hAlg.union_mem hT₁ hT₂, rfl⟩ }

/-- Loeb finitely-additive content $m_w$ on `bstLoebAlgebra e hw M_fam`. -/
noncomputable def bstLoebAddContent {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (M_fam : InternalFinAddMeasure O I) :
    MeasureTheory.AddContent ℝ≥0∞ (bstLoebAlgebra e hw M_fam) :=
  (isSetAlgebra_bstLoebAlgebra e hw M_fam).isSetRing.addContent_of_union
    (fun S ↦ loebAddContent (bstUltrafilter e I w hw) M_fam
      ((bstLoebCarrierEquiv e hw M_fam).symm ⁻¹' S))
    (by simp)
    (by
      rintro S₁ S₂ ⟨X₁, hX₁, rfl⟩ ⟨X₂, hX₂, rfl⟩ hdisj
      have h1 : (bstLoebCarrierEquiv e hw M_fam).symm ⁻¹' bstLoebCyl e hw M_fam X₁ =
          loebCyl (bstUltrafilter e I w hw) M_fam X₁ := by
        ext x; simp [bstLoebCyl]
      have h2 : (bstLoebCarrierEquiv e hw M_fam).symm ⁻¹' bstLoebCyl e hw M_fam X₂ =
          loebCyl (bstUltrafilter e I w hw) M_fam X₂ := by
        ext x; simp [bstLoebCyl]
      have h12 : (bstLoebCarrierEquiv e hw M_fam).symm ⁻¹'
          (bstLoebCyl e hw M_fam X₁ ∪ bstLoebCyl e hw M_fam X₂) =
          loebCyl (bstUltrafilter e I w hw) M_fam X₁ ∪
            loebCyl (bstUltrafilter e I w hw) M_fam X₂ := by
        ext x; simp [bstLoebCyl]
      have hdisj' : Disjoint (loebCyl (bstUltrafilter e I w hw) M_fam X₁)
          (loebCyl (bstUltrafilter e I w hw) M_fam X₂) := by
        rw [← h1, ← h2]
        exact hdisj.preimage _
      rw [h1, h2, h12]
      exact MeasureTheory.addContent_union
        (isSetAlgebra_loebAlgebra (bstUltrafilter e I w hw) M_fam).isSetRing
        (loebCyl_mem_loebAlgebra hX₁) (loebCyl_mem_loebAlgebra hX₂) hdisj')

@[simp]
theorem bstLoebAddContent_bstLoebCyl {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (M_fam : InternalFinAddMeasure O I) {X : I → Set O}
    (_hX : ∀ᶠ i in (bstUltrafilter e I w hw : Filter I), X i ∈ M_fam.algebra i) :
    bstLoebAddContent e hw M_fam (bstLoebCyl e hw M_fam X) =
      loebAddContent (bstUltrafilter e I w hw) M_fam
        (loebCyl (bstUltrafilter e I w hw) M_fam X) := by
  change loebAddContent (bstUltrafilter e I w hw) M_fam
      ((bstLoebCarrierEquiv e hw M_fam).symm ⁻¹' bstLoebCyl e hw M_fam X) =
    loebAddContent (bstUltrafilter e I w hw) M_fam
      (loebCyl (bstUltrafilter e I w hw) M_fam X)
  have heq : (bstLoebCarrierEquiv e hw M_fam).symm ⁻¹' bstLoebCyl e hw M_fam X =
      loebCyl (bstUltrafilter e I w hw) M_fam X := by
    ext x; simp [bstLoebCyl]
  rw [heq]

/-- **Lemma 4.9 (`BST` formulation)**: When `w ∈_M e I` is good (`IsGoodW e w`), any countable
pairwise disjoint union of sets in `bstLoebAlgebra e hw M_fam` that belongs to
`bstLoebAlgebra e hw M_fam` reduces to a finite union and `bstLoebAddContent` is σ-additive. -/
theorem bstLoebAddContent_iUnion_eq_tsum {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (hgood : IsGoodW e w) (M_fam : InternalFinAddMeasure O I)
    {A : ℕ → Set (bstLoebCarrier e hw M_fam)}
    (hA : ∀ k, A k ∈ bstLoebAlgebra e hw M_fam) (hdisj : Pairwise (Disjoint on A))
    (hUnion : (⋃ k, A k) ∈ bstLoebAlgebra e hw M_fam) :
    (∃ n : ℕ, (⋃ k, A k) = ⋃ k ≤ n, A k) ∧
      bstLoebAddContent e hw M_fam (⋃ k, A k) =
        ∑' k, bstLoebAddContent e hw M_fam (A k) := by
  have hUw : (bstUltrafilter e I w hw : Filter I).IsCountablyIncomplete :=
    (isGoodW_iff_isCountablyIncomplete e hw).mp hgood
  let eqv := bstLoebCarrierEquiv e hw M_fam
  let B : ℕ → Set (loebCarrier (bstUltrafilter e I w hw) M_fam) := fun k ↦ eqv.symm ⁻¹' A k
  have hB : ∀ k, B k ∈ loebAlgebra (bstUltrafilter e I w hw) M_fam := by
    intro k
    obtain ⟨X, hX, hk⟩ := hA k
    refine mem_loebAlgebra_iff.mpr ⟨X, hX, ?_⟩
    ext x; simp [B, hk, bstLoebCyl, eqv]
  have hB_disj : Pairwise (Disjoint on B) := fun i j hij ↦ (hdisj hij).preimage eqv.symm
  have hB_union : (⋃ k, B k) ∈ loebAlgebra (bstUltrafilter e I w hw) M_fam := by
    obtain ⟨X, hX, hu⟩ := hUnion
    refine mem_loebAlgebra_iff.mpr ⟨X, hX, ?_⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, B]
    have hx : eqv.symm x ∈ ⋃ k, A k ↔ eqv.symm x ∈ bstLoebCyl e hw M_fam X := by rw [hu]
    simpa [bstLoebCyl, eqv] using hx
  obtain ⟨⟨n, hn⟩, hsum⟩ :=
    loebAddContent_iUnion_eq_tsum hUw hB hB_disj hB_union
  have hpre : ∀ k, eqv ⁻¹' B k = A k := fun k ↦ by ext q; simp [B]
  have hfinite : (⋃ k, A k) = ⋃ k ≤ n, A k := by
    ext q
    have hq := Set.ext_iff.mp hn (eqv q)
    simpa [B] using hq
  refine ⟨⟨n, hfinite⟩, ?_⟩
  have hval : ∀ S ∈ bstLoebAlgebra e hw M_fam,
      bstLoebAddContent e hw M_fam S =
        loebAddContent (bstUltrafilter e I w hw) M_fam (eqv.symm ⁻¹' S) := by
    rintro S ⟨X, hX, rfl⟩
    rw [bstLoebAddContent_bstLoebCyl e hw M_fam hX]
    have heq : eqv.symm ⁻¹' bstLoebCyl e hw M_fam X =
        loebCyl (bstUltrafilter e I w hw) M_fam X := by
      ext x; simp [bstLoebCyl, eqv]
    rw [heq]
  rw [hval _ hUnion]
  have hBu_eq : eqv.symm ⁻¹' (⋃ k, A k) = ⋃ k, B k := by ext x; simp [B]
  rw [hBu_eq, hsum]
  refine tsum_congr fun k ↦ ?_
  rw [hval _ (hA k)]

/-- The Carathéodory σ-algebra $\overline{\mathcal{B}}_w$ on `bstLoebCarrier e hw M_fam`. -/
@[instance_reducible]
def bstLoebSigmaAlgebra {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (M_fam : InternalFinAddMeasure O I) : MeasurableSpace (bstLoebCarrier e hw M_fam) :=
  MeasurableSpace.generateFrom (bstLoebAlgebra e hw M_fam)

/-- Definitional unfolding of `bstLoebSigmaAlgebra`. -/
theorem bstLoebSigmaAlgebra_def {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (M_fam : InternalFinAddMeasure O I) :
    bstLoebSigmaAlgebra e hw M_fam =
      MeasurableSpace.generateFrom (bstLoebAlgebra e hw M_fam) := by rfl

/-- Every set in `bstLoebAlgebra e hw M_fam` is measurable for `bstLoebSigmaAlgebra`. -/
theorem measurableSet_of_mem_bstLoebAlgebra {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {M_fam : InternalFinAddMeasure O I} {S : Set (bstLoebCarrier e hw M_fam)}
    (hS : S ∈ bstLoebAlgebra e hw M_fam) :
    MeasurableSet[bstLoebSigmaAlgebra e hw M_fam] S :=
  MeasurableSpace.measurableSet_generateFrom hS

/-- `bstLoebCarrierEquiv` is measurable from `bstLoebSigmaAlgebra` to `loebSigmaAlgebra`. -/
theorem measurable_bstLoebCarrierEquiv {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (M_fam : InternalFinAddMeasure O I) :
    @Measurable (bstLoebCarrier e hw M_fam) (loebCarrier (bstUltrafilter e I w hw) M_fam)
      (bstLoebSigmaAlgebra e hw M_fam) (loebSigmaAlgebra (bstUltrafilter e I w hw) M_fam)
      (bstLoebCarrierEquiv e hw M_fam) := by
  rw [loebSigmaAlgebra_def]
  refine @measurable_generateFrom _ _ (bstLoebSigmaAlgebra e hw M_fam)
    (loebAlgebra (bstUltrafilter e I w hw) M_fam) (bstLoebCarrierEquiv e hw M_fam) ?_
  rintro S hS
  rw [mem_loebAlgebra_iff] at hS
  obtain ⟨X, hX, rfl⟩ := hS
  exact measurableSet_of_mem_bstLoebAlgebra e hw (bstLoebCyl_mem_bstLoebAlgebra e hw hX)

/-- `(bstLoebCarrierEquiv e hw M_fam).symm` is measurable from `loebSigmaAlgebra` to
`bstLoebSigmaAlgebra`. -/
theorem measurable_bstLoebCarrierEquiv_symm {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (M_fam : InternalFinAddMeasure O I) :
    @Measurable (loebCarrier (bstUltrafilter e I w hw) M_fam) (bstLoebCarrier e hw M_fam)
      (loebSigmaAlgebra (bstUltrafilter e I w hw) M_fam) (bstLoebSigmaAlgebra e hw M_fam)
      (bstLoebCarrierEquiv e hw M_fam).symm := by
  refine @measurable_generateFrom _ _ (loebSigmaAlgebra (bstUltrafilter e I w hw) M_fam)
    (bstLoebAlgebra e hw M_fam) (bstLoebCarrierEquiv e hw M_fam).symm ?_
  rintro S hS
  rw [mem_bstLoebAlgebra_iff] at hS
  obtain ⟨X, hX, rfl⟩ := hS
  rw [preimage_bstLoebCarrierEquiv_symm_bstLoebCyl]
  exact measurableSet_of_mem_loebAlgebra (loebCyl_mem_loebAlgebra hX)

/-- The Carathéodory measure $\overline{m}_w$ on `bstLoebSigmaAlgebra e hw M_fam`. -/
noncomputable def bstLoebPreMeasure {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (hgood : IsGoodW e w) (M_fam : InternalFinAddMeasure O I) :
    @MeasureTheory.Measure (bstLoebCarrier e hw M_fam) (bstLoebSigmaAlgebra e hw M_fam) :=
  @MeasureTheory.Measure.map (loebCarrier (bstUltrafilter e I w hw) M_fam)
    (bstLoebCarrier e hw M_fam) (loebSigmaAlgebra (bstUltrafilter e I w hw) M_fam)
    (bstLoebSigmaAlgebra e hw M_fam) (bstLoebCarrierEquiv e hw M_fam).symm
    (loebPreMeasure (bstUltrafilter e I w hw) M_fam
      ((isGoodW_iff_isCountablyIncomplete e hw).mp hgood))

/-- Definitional unfolding of `bstLoebPreMeasure`. -/
theorem bstLoebPreMeasure_def {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (hgood : IsGoodW e w) (M_fam : InternalFinAddMeasure O I) :
    bstLoebPreMeasure e hw hgood M_fam =
      @MeasureTheory.Measure.map (loebCarrier (bstUltrafilter e I w hw) M_fam)
        (bstLoebCarrier e hw M_fam) (loebSigmaAlgebra (bstUltrafilter e I w hw) M_fam)
        (bstLoebSigmaAlgebra e hw M_fam) (bstLoebCarrierEquiv e hw M_fam).symm
        (loebPreMeasure (bstUltrafilter e I w hw) M_fam
          ((isGoodW_iff_isCountablyIncomplete e hw).mp hgood)) := by rfl

/-- On every set `S ∈ bstLoebAlgebra e hw M_fam`, `bstLoebPreMeasure` agrees with
`bstLoebAddContent`. -/
theorem bstLoebPreMeasure_apply_eq {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (hgood : IsGoodW e w) (M_fam : InternalFinAddMeasure O I)
    {S : Set (bstLoebCarrier e hw M_fam)} (hS : S ∈ bstLoebAlgebra e hw M_fam) :
    bstLoebPreMeasure e hw hgood M_fam S = bstLoebAddContent e hw M_fam S := by
  rw [bstLoebPreMeasure_def, @MeasureTheory.Measure.map_apply _ _
    (loebSigmaAlgebra (bstUltrafilter e I w hw) M_fam) (bstLoebSigmaAlgebra e hw M_fam) _ _
    (measurable_bstLoebCarrierEquiv_symm e hw M_fam) _
    (measurableSet_of_mem_bstLoebAlgebra e hw hS)]
  obtain ⟨X, hX, rfl⟩ := (mem_bstLoebAlgebra_iff e hw M_fam).mp hS
  rw [preimage_bstLoebCarrierEquiv_symm_bstLoebCyl,
    loebPreMeasure_apply_eq _ (loebCyl_mem_loebAlgebra hX),
    bstLoebAddContent_bstLoebCyl e hw M_fam hX]

/-- Value of `bstLoebPreMeasure` on the full space `Set.univ`. -/
theorem bstLoebPreMeasure_univ {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (hgood : IsGoodW e w) (M_fam : InternalFinAddMeasure O I) :
    bstLoebPreMeasure e hw hgood M_fam Set.univ =
      (bstUltrafilter e I w hw).st
        ((fun i ↦ M_fam.μ i (M_fam.Ω i)) :
          Filter.Germ (bstUltrafilter e I w hw : Filter I) ℝ≥0∞) := by
  rw [bstLoebPreMeasure_def, @MeasureTheory.Measure.map_apply _ _
    (loebSigmaAlgebra (bstUltrafilter e I w hw) M_fam) (bstLoebSigmaAlgebra e hw M_fam) _ _
    (measurable_bstLoebCarrierEquiv_symm e hw M_fam) _ MeasurableSet.univ,
    Set.preimage_univ, loebPreMeasure_univ]

/-- The completed Loeb measure $\widehat{m}_w$ on `NullMeasurableSpace` of
`bstLoebPreMeasure e hw hgood M_fam`. -/
noncomputable def bstLoebMeasure {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (hgood : IsGoodW e w) (M_fam : InternalFinAddMeasure O I) :
    @MeasureTheory.Measure
      (@MeasureTheory.NullMeasurableSpace (bstLoebCarrier e hw M_fam)
        (bstLoebSigmaAlgebra e hw M_fam) (bstLoebPreMeasure e hw hgood M_fam))
      (@MeasureTheory.NullMeasurableSpace.instMeasurableSpace (bstLoebCarrier e hw M_fam)
        (bstLoebSigmaAlgebra e hw M_fam) (bstLoebPreMeasure e hw hgood M_fam)) :=
  @MeasureTheory.Measure.completion (bstLoebCarrier e hw M_fam)
    (bstLoebSigmaAlgebra e hw M_fam) (bstLoebPreMeasure e hw hgood M_fam)

/-- Definitional unfolding of `bstLoebMeasure`. -/
theorem bstLoebMeasure_def {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (hgood : IsGoodW e w) (M_fam : InternalFinAddMeasure O I) :
    bstLoebMeasure e hw hgood M_fam =
      @MeasureTheory.Measure.completion (bstLoebCarrier e hw M_fam)
        (bstLoebSigmaAlgebra e hw M_fam) (bstLoebPreMeasure e hw hgood M_fam) := by rfl

/-- `bstLoebMeasure` evaluates identically to `bstLoebPreMeasure` on every subset. -/
theorem bstLoebMeasure_apply {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (hgood : IsGoodW e w) (M_fam : InternalFinAddMeasure O I)
    (S : Set (bstLoebCarrier e hw M_fam)) :
    bstLoebMeasure e hw hgood M_fam S = bstLoebPreMeasure e hw hgood M_fam S := by rfl

/-- `bstLoebMeasure` on `Set.univ` equals `bstLoebPreMeasure` on `Set.univ`. -/
theorem bstLoebMeasure_univ {I O : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (hgood : IsGoodW e w) (M_fam : InternalFinAddMeasure O I) :
    bstLoebMeasure e hw hgood M_fam Set.univ =
      bstLoebPreMeasure e hw hgood M_fam Set.univ := by rfl

/-- **Sharp Repaired Proposition 4.12 (`embedding`, `BST` formulation)**:
For good `w ∈_M e I` and `z ∈_M e J` with $\mathbb{S}_w \subseteq \mathbb{S}_z$
(`∀ x, IsWStandard e w x → IsWStandard e z x`), there exists `h : J → I` with `h(z) = w`
inducing injective σ-algebra and measure-algebra embeddings on `loebSigmaAlgebra` and
`LoebMeasureAlgebra` for `bstUltrafilter e I w hw` and `bstUltrafilter e J z hz`. -/
theorem bst_loebSigmaAlgebraEmbedding {I J O : ZFSet.{u}} {w z : M}
    (hw : memM w (e I)) (hz : memM z (e J))
    (hgoodW : IsGoodW e w) (_hgoodZ : IsGoodW e z)
    (hsub : ∀ x : M, IsWStandard e w x → IsWStandard e z x)
    (M_fam : InternalFinAddMeasure O I) :
    ∃ (h : J → I) (_ : evalAt e J (fun j ↦ (h j).1) z = w)
      (H : { S : Set (loebCarrier (bstUltrafilter e I w hw) M_fam) //
          MeasurableSet[loebSigmaAlgebra (bstUltrafilter e I w hw) M_fam] S } →
        { S : Set (loebCarrier (bstUltrafilter e J z hz) (M_fam.comap h)) //
          MeasurableSet[loebSigmaAlgebra (bstUltrafilter e J z hz) (M_fam.comap h)] S }),
      Function.Injective H ∧
      (H ⟨∅, MeasurableSet.empty⟩).1 = ∅ ∧
      (H ⟨Set.univ, MeasurableSet.univ⟩).1 = Set.univ ∧
      (∀ B, (H ⟨B.1ᶜ, B.2.compl⟩).1 = (H B).1ᶜ) ∧
      (∀ B : ℕ → { S : Set (loebCarrier (bstUltrafilter e I w hw) M_fam) //
          MeasurableSet[loebSigmaAlgebra (bstUltrafilter e I w hw) M_fam] S },
        (H ⟨⋃ k, (B k).1, MeasurableSet.iUnion fun k ↦ (B k).2⟩).1 = ⋃ k, (H (B k)).1) ∧
      (∀ (X : I → Set O)
        (hX : ∀ᶠ i in (bstUltrafilter e I w hw : Filter I), X i ∈ M_fam.algebra i),
        (H ⟨loebCyl (bstUltrafilter e I w hw) M_fam X,
          measurableSet_of_mem_loebAlgebra (loebCyl_mem_loebAlgebra hX)⟩).1 =
          loebCyl (bstUltrafilter e J z hz) (M_fam.comap h) (X ∘ h)) ∧
      (∀ [SigmaFinite (loebPreMeasure (bstUltrafilter e I w hw) M_fam
          ((isGoodW_iff_isCountablyIncomplete e hw).mp hgoodW))] B,
        loebPreMeasure (bstUltrafilter e J z hz) (M_fam.comap h)
          ((isGoodW_iff_isCountablyIncomplete e hz).mp _hgoodZ) (H B).1 =
          loebPreMeasure (bstUltrafilter e I w hw) M_fam
            ((isGoodW_iff_isCountablyIncomplete e hw).mp hgoodW) B.1) := by
  obtain ⟨h, heval, hmap⟩ := subuniverse_subset_exists_map e hw hz hsub
  have hUw := (isGoodW_iff_isCountablyIncomplete e hw).mp hgoodW
  have hUz := (isGoodW_iff_isCountablyIncomplete e hz).mp _hgoodZ
  obtain ⟨H, h1, h2, h3, h4, h5, h6, h7⟩ :=
    loebSigmaAlgebraEmbedding (M := M_fam) hmap hUw
  exact ⟨h, heval, H, h1, h2, h3, h4, h5, h6, fun [SigmaFinite _] B ↦ h7 hUz B⟩

/-- Any map `h : J → I` satisfying `h(z) = w` pushes `bstUltrafilter e J z hz` forward to
`bstUltrafilter e I w hw`. -/
theorem bstUltrafilter_eq_map_of_evalAt {I J : ZFSet.{u}} {w z : M}
    (hw : memM w (e I)) (hz : memM z (e J)) {h : J → I}
    (heval : evalAt e J (fun j ↦ (h j).1) z = w) :
    bstUltrafilter e I w hw = (bstUltrafilter e J z hz).map h := by
  ext S
  rw [Ultrafilter.mem_map, mem_bstUltrafilter_iff, mem_bstUltrafilter_iff, ← heval,
    evalAt_mem_std_iff e (fun j ↦ (h j).1) (sepOfSet I S) hz]
  have hsep : (J.sep fun a ↦ ∃ ha : a ∈ J, (h ⟨a, ha⟩).1 ∈ sepOfSet I S) =
      sepOfSet J (h ⁻¹' S) := by
    ext a
    simp only [ZFSet.mem_sep, mem_sepOfSet_iff, Set.mem_preimage]
    constructor
    · rintro ⟨ha, _, _, hmem⟩
      exact ⟨ha, hmem⟩
    · rintro ⟨ha, hmem⟩
      exact ⟨ha, ha, (h ⟨a, ha⟩).2, hmem⟩
  rw [hsep, ← mem_bstUltrafilter_iff e hz]

/-- **Completion-Level Repaired Proposition 4.12 (`embedding`, `BST` formulation)** under
`IsGoodW e w`, `IsGoodW e z`, and $\mathbb{S}_w \subseteq \mathbb{S}_z$. -/
theorem bst_loebMeasureAlgebraEmbedding {I J O : ZFSet.{u}} {w z : M}
    (hw : memM w (e I)) (hz : memM z (e J))
    (hgoodW : IsGoodW e w) (hgoodZ : IsGoodW e z)
    (hsub : ∀ x : M, IsWStandard e w x → IsWStandard e z x)
    (M_fam : InternalFinAddMeasure O I)
    [SigmaFinite (loebPreMeasure (bstUltrafilter e I w hw) M_fam
      ((isGoodW_iff_isCountablyIncomplete e hw).mp hgoodW))] :
    ∃ (h : J → I) (heval : evalAt e J (fun j ↦ (h j).1) z = w)
      (H : LoebMeasureAlgebra (bstUltrafilter e I w hw) M_fam
          ((isGoodW_iff_isCountablyIncomplete e hw).mp hgoodW) →
        LoebMeasureAlgebra (bstUltrafilter e J z hz) (M_fam.comap h)
          ((isGoodW_iff_isCountablyIncomplete e hz).mp hgoodZ)),
      Function.Injective H ∧
      H ⟦⟨∅, MeasurableSet.empty.nullMeasurableSet⟩⟧ =
        ⟦⟨∅, MeasurableSet.empty.nullMeasurableSet⟩⟧ ∧
      H ⟦⟨Set.univ, MeasurableSet.univ.nullMeasurableSet⟩⟧ =
        ⟦⟨Set.univ, MeasurableSet.univ.nullMeasurableSet⟩⟧ ∧
      (∀ B B', H ⟦B⟧ = ⟦B'⟧ → H ⟦⟨B.1ᶜ, B.2.compl⟩⟧ = ⟦⟨B'.1ᶜ, B'.2.compl⟩⟧) ∧
      (∀ (B : ℕ → { S : Set (loebCarrier (bstUltrafilter e I w hw) M_fam) //
          MeasureTheory.NullMeasurableSet S
            (loebPreMeasure (bstUltrafilter e I w hw) M_fam
              ((isGoodW_iff_isCountablyIncomplete e hw).mp hgoodW)) })
        (B' : ℕ → { S : Set (loebCarrier (bstUltrafilter e J z hz) (M_fam.comap h)) //
          MeasureTheory.NullMeasurableSet S
            (loebPreMeasure (bstUltrafilter e J z hz) (M_fam.comap h)
              ((isGoodW_iff_isCountablyIncomplete e hz).mp hgoodZ)) }),
        (∀ k, H ⟦B k⟧ = ⟦B' k⟧) →
        H ⟦⟨⋃ k, (B k).1, MeasureTheory.NullMeasurableSet.iUnion fun k ↦ (B k).2⟩⟧ =
          ⟦⟨⋃ k, (B' k).1, MeasureTheory.NullMeasurableSet.iUnion fun k ↦ (B' k).2⟩⟧) ∧
      (∀ (X : I → Set O)
        (hX : ∀ᶠ i in (bstUltrafilter e I w hw : Filter I), X i ∈ M_fam.algebra i),
        H ⟦⟨loebCyl (bstUltrafilter e I w hw) M_fam X,
            (measurableSet_of_mem_loebAlgebra (loebCyl_mem_loebAlgebra hX)).nullMeasurableSet⟩⟧ =
          ⟦⟨loebCyl (bstUltrafilter e J z hz) (M_fam.comap h) (X ∘ h),
            (measurableSet_of_mem_loebAlgebra
              (loebCyl_mem_loebAlgebra (Filter.Eventually.mono
                (Ultrafilter.mem_map.mp
                  (bstUltrafilter_eq_map_of_evalAt e hw hz heval ▸ hX :
                    ∀ᶠ i in (((bstUltrafilter e J z hz).map h : Ultrafilter I) : Filter I),
                      X i ∈ M_fam.algebra i))
                fun j hj ↦ by
                  rw [InternalFinAddMeasure.comap_algebra]; exact hj))).nullMeasurableSet⟩⟧) ∧
      (∀ B B', H ⟦B⟧ = ⟦B'⟧ →
        loebMeasure (bstUltrafilter e J z hz) (M_fam.comap h)
          ((isGoodW_iff_isCountablyIncomplete e hz).mp hgoodZ) B'.1 =
        loebMeasure (bstUltrafilter e I w hw) M_fam
          ((isGoodW_iff_isCountablyIncomplete e hw).mp hgoodW) B.1) := by
  obtain ⟨h, heval, hmap⟩ := subuniverse_subset_exists_map e hw hz hsub
  have hUw := (isGoodW_iff_isCountablyIncomplete e hw).mp hgoodW
  have hUz := (isGoodW_iff_isCountablyIncomplete e hz).mp hgoodZ
  obtain ⟨H, h1, h2, h3, h4, h5, h6, h7⟩ :=
    loebMeasureAlgebraEmbedding (M := M_fam) hmap hUw hUz
  exact ⟨h, heval, H, h1, h2, h3, h4, h5, h6, h7⟩

end BSTLoebMeasure

/-! ### Subsection 4.6: Lebesgue Measure from Loeb Measure in `BST` -/

section BSTLebesgueFromLoeb

variable {M : Type w} [Language.set.Structure M] (e : ZFSet.{u} ↪ₑ[Language.set] M)

/-- Standard ultrafilter on `ℕ` induced by a nonstandard natural number `ν ∈_M e ZFSet.omega`. -/
noncomputable def bstNatUltrafilter (ν : M) (hν : memM ν (e ZFSet.omega.{u})) : Ultrafilter ℕ :=
  (bstUltrafilter e ZFSet.omega.{u} ν hν).map zfOmegaEquivNat

/-- Definitional unfolding of `bstNatUltrafilter`. -/
theorem bstNatUltrafilter_def (ν : M) (hν : memM ν (e ZFSet.omega.{u})) :
    bstNatUltrafilter e ν hν = (bstUltrafilter e ZFSet.omega.{u} ν hν).map zfOmegaEquivNat := by
  rfl

/-- Membership characterization of `bstNatUltrafilter`. -/
theorem mem_bstNatUltrafilter_iff (ν : M) (hν : memM ν (e ZFSet.omega.{u})) (S : Set ℕ) :
    S ∈ bstNatUltrafilter e ν hν ↔
      zfOmegaEquivNat ⁻¹' S ∈ bstUltrafilter e ZFSet.omega.{u} ν hν := by
  rfl

/-- When `ν ∈_M e ZFSet.omega` is nonstandard (`¬ IsStandard e ν`), `bstNatUltrafilter e ν hν`
is countably incomplete. -/
theorem isCountablyIncomplete_bstNatUltrafilter [IsBSTExtension e]
    {ν : M} (hν : memM ν (e ZFSet.omega.{u})) (hns : ¬ IsStandard e ν) :
    (bstNatUltrafilter e ν hν : Filter ℕ).IsCountablyIncomplete := by
  have hgood : IsGoodW e ν := isGoodW_of_nonstandard_nat e hν hns
  have hinc :
      (bstUltrafilter e ZFSet.omega.{u} ν hν : Filter ↥ZFSet.omega.{u}).IsCountablyIncomplete :=
    (isGoodW_iff_isCountablyIncomplete e hν).mp hgood
  have hmap : ((bstNatUltrafilter e ν hν).map zfOmegaEquivNat.symm : Ultrafilter ↥ZFSet.omega.{u}) =
      bstUltrafilter e ZFSet.omega.{u} ν hν := by
    rw [bstNatUltrafilter, Ultrafilter.map_map]
    simp [Function.comp_def]
  have hmap_filt :
      (((bstNatUltrafilter e ν hν).map zfOmegaEquivNat.symm :
          Ultrafilter ↥ZFSet.omega.{u}) : Filter ↥ZFSet.omega.{u}) =
        (bstUltrafilter e ZFSet.omega.{u} ν hν : Filter ↥ZFSet.omega.{u}) :=
    congrArg (fun U : Ultrafilter ↥ZFSet.omega.{u} ↦ (U : Filter ↥ZFSet.omega.{u})) hmap
  exact isCountablyIncomplete_of_map (h := zfOmegaEquivNat.symm) (hmap_filt ▸ hinc)

/-- **Theorem 4.13 & Albeverio et al. Proposition 3.2.5 (`BST` formulation)**:
For any nonstandard integer `ν ∈_M e ZFSet.omega` in any `BST` extension `e`, the Loeb
Lebesgue σ-algebra `loebLebesgueSet (bstNatUltrafilter e ν hν) ...` coincides with the Lebesgue
measurable subsets of `[0, 1]` and `loebLebesgueMeasure` equals Lebesgue measure. -/
theorem bst_mem_loebLebesgueSet_iff_nullMeasurableSet [IsBSTExtension e]
    {ν : M} (hν : memM ν (e ZFSet.omega.{u})) (hns : ¬ IsStandard e ν)
    {A : Set (Set.Icc (0 : ℝ) 1)} :
    A ∈ loebLebesgueSet (bstNatUltrafilter e ν hν)
        (isCountablyIncomplete_bstNatUltrafilter e hν hns) ↔
      MeasureTheory.NullMeasurableSet (Subtype.val '' A)
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  mem_loebLebesgueSet_iff_nullMeasurableSet _ _

theorem bst_loebLebesgueMeasure_eq_volume [IsBSTExtension e]
    {ν : M} (hν : memM ν (e ZFSet.omega.{u})) (hns : ¬ IsStandard e ν)
    {A : Set (Set.Icc (0 : ℝ) 1)}
    (hA : A ∈ loebLebesgueSet (bstNatUltrafilter e ν hν)
      (isCountablyIncomplete_bstNatUltrafilter e hν hns)) :
    loebLebesgueMeasure (bstNatUltrafilter e ν hν)
        (isCountablyIncomplete_bstNatUltrafilter e hν hns) A =
      MeasureTheory.volume (Subtype.val '' A) :=
  loebLebesgueMeasure_eq_volume _ _ hA

end BSTLebesgueFromLoeb

end Papers.arxiv_2301_00367
