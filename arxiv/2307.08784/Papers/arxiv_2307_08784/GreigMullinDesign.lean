module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamari Nakic, "The first example of a
   simple $2-(81,6,2)$ design", arXiv:2307.08784v1, https://arxiv.org/abs/2307.08784v1, DOI:
   https://doi.org/10.1016/j.exco.2021.100005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import PaperLib.Combinatorics.BlockDesign.IndexedDesign

/-!
# Greig–Mullin Non-Simple `2-(81, 6, 2)` Design

Explicit construction and verification of Greig–Mullin's non-simple `2-(81, 6, 2)` block design
with `16` pairs of repeated blocks, built by inflating a symmetric `(16, 6, 2)` biplane difference
set in `Fin 4 → ZMod 2` via the transversal design `TD(6, 5)` over `ZMod 5` and adjoining `16`
pairs of identical `6`-blocks on an infinite point `none`.

## Main declarations

- `Papers.arxiv_2307_08784.GMPoint`, `Papers.arxiv_2307_08784.GMBlockIdx`,
  `Papers.arxiv_2307_08784.card_gmPoint`, `Papers.arxiv_2307_08784.card_gmBlockIdx`: `81`-point
  and `432`-block index carriers.
- `Papers.arxiv_2307_08784.gmDiffList`, `Papers.arxiv_2307_08784.injective_gmDiffList`,
  `Papers.arxiv_2307_08784.gmBiplaneDiffSet`,
  `Papers.arxiv_2307_08784.isDifferenceSet_gmBiplaneDiffSet`,
  `Papers.arxiv_2307_08784.isSymmetricBIBD_gmBiplaneDiffSetDevelopment`,
  `Papers.arxiv_2307_08784.card_filter_subset_gmBiplaneDiffSet`: symmetric `(16, 6, 2)` biplane
  difference set in `Fin 4 → ZMod 2` and pair-containment count.
- `Papers.arxiv_2307_08784.tdEval`, `Papers.arxiv_2307_08784.existsUnique_tdEval_eq`: linear
  evaluation map for the transversal design `TD(6, 5)` over `ZMod 5` and unique solvability for
  distinct rows.
- `Papers.arxiv_2307_08784.gmBlocks`, `Papers.arxiv_2307_08784.card_gmBlocks`,
  `Papers.arxiv_2307_08784.isBIBD_gmBlocks`, `Papers.arxiv_2307_08784.not_isSimple_gmBlocks`,
  `Papers.arxiv_2307_08784.card_filter_gmBlocks_eq_inl`,
  `Papers.arxiv_2307_08784.card_filter_gmBlocks_eq_inr`,
  `Papers.arxiv_2307_08784.card_distinct_gmBlocks`,
  `Papers.arxiv_2307_08784.card_simple_blocks_gmBlocks`,
  `Papers.arxiv_2307_08784.card_repeated_blocks_gmBlocks`,
  `Papers.arxiv_2307_08784.card_repeated_blocks_gt_one_gmBlocks`,
  `Papers.arxiv_2307_08784.isEmpty_iso_gmBlocks_of_isSimple`: full `2-(81, 6, 2)` BIBD
  verification, non-simplicity, exact block-multiplicity census (`400` blocks of multiplicity `1`
  and `16` blocks of multiplicity `2`), and non-isomorphism with any simple design.

## Source correspondence

- `main.tex` (Section 2, lines 190–194), citing Greig–Mullin
  Example 2.7 (*Handbook of Combinatorial Designs*, 2nd ed., p. 237):
  - `Papers.arxiv_2307_08784.GMPoint`, `Papers.arxiv_2307_08784.GMBlockIdx`,
    `Papers.arxiv_2307_08784.gmBlocks`: explicit `81`-point, `432`-block construction.
  - `Papers.arxiv_2307_08784.isBIBD_gmBlocks`, `Papers.arxiv_2307_08784.not_isSimple_gmBlocks`,
    `Papers.arxiv_2307_08784.card_repeated_blocks_gmBlocks`,
    `Papers.arxiv_2307_08784.isEmpty_iso_gmBlocks_of_isSimple`: verification that the Greig–Mullin
    design is a `2-(81, 6, 2)` design with `16` pairs of repeated blocks and hence cannot be
    isomorphic to any simple `2-(81, 6, 2)` design.
-/

@[expose] public section

namespace Papers.arxiv_2307_08784

open BlockIncidence

section Carriers

/-- The `81`-point carrier for the Greig–Mullin `2-(81, 6, 2)` design, consisting of `none`
together with `80` finite points `(g, t) : (Fin 4 → ZMod 2) × ZMod 5`. -/
abbrev GMPoint : Type := Option ((Fin 4 → ZMod 2) × ZMod 5)

/-- The `432`-element block index type for the Greig–Mullin `2-(81, 6, 2)` design: `400`
inflated `TD(6, 5)` blocks indexed by `(Fin 4 → ZMod 2) × ZMod 5 × ZMod 5` and `32` blocks
indexed by `(Fin 4 → ZMod 2) × Fin 2` (forming `16` duplicated pairs). -/
abbrev GMBlockIdx : Type :=
  ((Fin 4 → ZMod 2) × ZMod 5 × ZMod 5) ⊕ ((Fin 4 → ZMod 2) × Fin 2)

/-- The point carrier `Papers.arxiv_2307_08784.GMPoint` has cardinality `81`. -/
theorem card_gmPoint : Fintype.card GMPoint = 81 := by
  simp [GMPoint]

/-- The block index carrier `Papers.arxiv_2307_08784.GMBlockIdx` has cardinality `432`. -/
theorem card_gmBlockIdx : Fintype.card GMBlockIdx = 432 := by
  simp [GMBlockIdx]

end Carriers

section BiplaneDifferenceSet

/-- Enumeration of the `6` elements of a `(16, 6, 2)` biplane difference set in
`Fin 4 → ZMod 2`. -/
def gmDiffList : Fin 6 → (Fin 4 → ZMod 2)
  | 0 => ![0, 0, 0, 0]
  | 1 => ![1, 0, 0, 0]
  | 2 => ![0, 1, 0, 0]
  | 3 => ![0, 0, 1, 0]
  | 4 => ![0, 0, 0, 1]
  | 5 => ![1, 1, 1, 1]

@[simp, grind =] lemma gmDiffList_zero : gmDiffList 0 = ![0, 0, 0, 0] := rfl
@[simp, grind =] lemma gmDiffList_one : gmDiffList 1 = ![1, 0, 0, 0] := rfl
@[simp, grind =] lemma gmDiffList_two : gmDiffList 2 = ![0, 1, 0, 0] := rfl
@[simp, grind =] lemma gmDiffList_three : gmDiffList 3 = ![0, 0, 1, 0] := rfl
@[simp, grind =] lemma gmDiffList_four : gmDiffList 4 = ![0, 0, 0, 1] := rfl
@[simp, grind =] lemma gmDiffList_five : gmDiffList 5 = ![1, 1, 1, 1] := rfl

/-- The `6`-element indexing map `Papers.arxiv_2307_08784.gmDiffList` is injective. -/
theorem injective_gmDiffList : Function.Injective gmDiffList := by decide

/-- The `(16, 6, 2)` biplane difference set in `Fin 4 → ZMod 2` given by the image of
`Papers.arxiv_2307_08784.gmDiffList`. -/
def gmBiplaneDiffSet : Finset (Fin 4 → ZMod 2) := Finset.univ.image gmDiffList

/-- Definitional unfolding of `Papers.arxiv_2307_08784.gmBiplaneDiffSet`. -/
lemma gmBiplaneDiffSet_def : gmBiplaneDiffSet = Finset.univ.image gmDiffList := rfl

/-- An element `g : Fin 4 → ZMod 2` lies in `Papers.arxiv_2307_08784.gmBiplaneDiffSet` iff it equals
`gmDiffList i` for some `i : Fin 6`. -/
@[simp, grind =]
lemma mem_gmBiplaneDiffSet_iff {g : Fin 4 → ZMod 2} :
    g ∈ gmBiplaneDiffSet ↔ ∃ i : Fin 6, gmDiffList i = g := by
  simp [gmBiplaneDiffSet]

/-- `Papers.arxiv_2307_08784.gmBiplaneDiffSet` has cardinality `6`. -/
@[simp]
lemma card_gmBiplaneDiffSet : gmBiplaneDiffSet.card = 6 := by
  rw [gmBiplaneDiffSet, Finset.card_image_of_injective _ injective_gmDiffList, Finset.card_fin]

/-- `Papers.arxiv_2307_08784.gmBiplaneDiffSet` is a `(16, 6, 2)`-difference set in
`Fin 4 → ZMod 2`. -/
theorem isDifferenceSet_gmBiplaneDiffSet : gmBiplaneDiffSet.IsDifferenceSet 16 6 2 := by
  rw [Finset.isDifferenceSet_iff]
  refine ⟨by simp, card_gmBiplaneDiffSet, ?_⟩
  decide

/-- The development `gmBiplaneDiffSet.differenceSetDevelopment` is a symmetric `(16, 6, 2)`-BIBD. -/
theorem isSymmetricBIBD_gmBiplaneDiffSetDevelopment :
    gmBiplaneDiffSet.differenceSetDevelopment.IsSymmetricBIBD 16 6 2 :=
  isDifferenceSet_gmBiplaneDiffSet.isSymmetricBIBD_differenceSetDevelopment
    (by decide) (by decide)

/-- Right translation `h ↦ gmBiplaneDiffSet.image (· + h)` is injective on `Fin 4 → ZMod 2`. -/
theorem injective_gmBiplaneDiffSet_image_add_right :
    Function.Injective fun h : Fin 4 → ZMod 2 ↦ gmBiplaneDiffSet.image (· + h) :=
  isDifferenceSet_gmBiplaneDiffSet.injective_image_add_right (by decide) (by decide)

/-- Every pair of distinct elements `g₁ ≠ g₂` in `Fin 4 → ZMod 2` is contained in exactly `2`
translates `gmBiplaneDiffSet.image (· + h)`. -/
theorem card_filter_subset_gmBiplaneDiffSet {g₁ g₂ : Fin 4 → ZMod 2} (hne : g₁ ≠ g₂) :
    ((Finset.univ : Finset (Fin 4 → ZMod 2)).filter
      fun h ↦ {g₁, g₂} ⊆ gmBiplaneDiffSet.image (· + h)).card = 2 := by
  have hdev := isDifferenceSet_gmBiplaneDiffSet.card_filter_subset_differenceSetDevelopment
    (by decide) (by decide) (Finset.card_pair hne)
  rw [Finset.differenceSetDevelopment_def, Finset.filter_image,
    Finset.card_image_of_injective _ injective_gmBiplaneDiffSet_image_add_right] at hdev
  exact hdev

end BiplaneDifferenceSet

section TransversalDesign

/-- Linear evaluation map for the `6 × 5` transversal design `TD(6, 5)` over `ZMod 5`. -/
def tdEval : Fin 6 → ZMod 5 → ZMod 5 → ZMod 5
  | 0, _, b => b
  | 1, a, _ => a
  | 2, a, b => a + b
  | 3, a, b => a + 2 * b
  | 4, a, b => a + 3 * b
  | 5, a, b => a + 4 * b

@[simp, grind =] lemma tdEval_zero (a b : ZMod 5) : tdEval 0 a b = b := rfl
@[simp, grind =] lemma tdEval_one (a b : ZMod 5) : tdEval 1 a b = a := rfl
@[simp, grind =] lemma tdEval_two (a b : ZMod 5) : tdEval 2 a b = a + b := rfl
@[simp, grind =] lemma tdEval_three (a b : ZMod 5) : tdEval 3 a b = a + 2 * b := rfl
@[simp, grind =] lemma tdEval_four (a b : ZMod 5) : tdEval 4 a b = a + 3 * b := rfl
@[simp, grind =] lemma tdEval_five (a b : ZMod 5) : tdEval 5 a b = a + 4 * b := rfl

private def tdCoeff : Fin 6 → ZMod 5 × ZMod 5
  | 0 => (0, 1)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (1, 4)

private lemma tdEval_eq_linear (i : Fin 6) (a b : ZMod 5) :
    tdEval i a b = (tdCoeff i).1 * a + (tdCoeff i).2 * b := by
  fin_cases i <;> dsimp [tdCoeff] <;> ring

private lemma tdCoeff_det_ne_zero :
    ∀ i j : Fin 6, i ≠ j → (tdCoeff i).1 * (tdCoeff j).2 - (tdCoeff i).2 * (tdCoeff j).1 ≠ 0 := by
  decide

/-- For any two distinct groups `i ≠ j` in `Fin 6` and values `t₁, t₂ : ZMod 5`, there is a unique
pair `(a, b) : ZMod 5 × ZMod 5` satisfying `tdEval i a b = t₁` and `tdEval j a b = t₂`. -/
theorem existsUnique_tdEval_eq {i j : Fin 6} (hij : i ≠ j) (t₁ t₂ : ZMod 5) :
    ∃! p : ZMod 5 × ZMod 5, tdEval i p.1 p.2 = t₁ ∧ tdEval j p.1 p.2 = t₂ := by
  have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  let c₁ := (tdCoeff i).1
  let d₁ := (tdCoeff i).2
  let c₂ := (tdCoeff j).1
  let d₂ := (tdCoeff j).2
  let Δ : ZMod 5 := c₁ * d₂ - d₁ * c₂
  have hΔ : Δ ≠ 0 := tdCoeff_det_ne_zero i j hij
  let a₀ : ZMod 5 := (d₂ * t₁ - d₁ * t₂) / Δ
  let b₀ : ZMod 5 := (-c₂ * t₁ + c₁ * t₂) / Δ
  refine ⟨(a₀, b₀), ⟨?_, ?_⟩, ?_⟩
  · rw [tdEval_eq_linear]
    calc
      (tdCoeff i).1 * a₀ + (tdCoeff i).2 * b₀
        = (c₁ * (d₂ * t₁ - d₁ * t₂) + d₁ * (-c₂ * t₁ + c₁ * t₂)) / Δ := by
            dsimp [a₀, b₀, c₁, d₁, c₂, d₂]; ring
      _ = (Δ * t₁) / Δ := by dsimp [Δ]; ring
      _ = t₁ := mul_div_cancel_left₀ t₁ hΔ
  · rw [tdEval_eq_linear]
    calc
      (tdCoeff j).1 * a₀ + (tdCoeff j).2 * b₀
        = (c₂ * (d₂ * t₁ - d₁ * t₂) + d₂ * (-c₂ * t₁ + c₁ * t₂)) / Δ := by
            dsimp [a₀, b₀, c₁, d₁, c₂, d₂]; ring
      _ = (Δ * t₂) / Δ := by dsimp [Δ]; ring
      _ = t₂ := mul_div_cancel_left₀ t₂ hΔ
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    rw [tdEval_eq_linear] at ha hb
    change c₁ * a + d₁ * b = t₁ at ha
    change c₂ * a + d₂ * b = t₂ at hb
    ext <;> dsimp [a₀, b₀]
    · rw [eq_div_iff hΔ]
      calc
        a * Δ = d₂ * (c₁ * a + d₁ * b) - d₁ * (c₂ * a + d₂ * b) := by
          dsimp [Δ]; ring
        _ = d₂ * t₁ - d₁ * t₂ := by rw [ha, hb]
    · rw [eq_div_iff hΔ]
      calc
        b * Δ = -c₂ * (c₁ * a + d₁ * b) + c₁ * (c₂ * a + d₂ * b) := by
          dsimp [Δ]; ring
        _ = -c₂ * t₁ + c₁ * t₂ := by rw [ha, hb]

end TransversalDesign

section GreigMullinDesign

/-- The `432`-block family of the Greig–Mullin `2-(81, 6, 2)` design on
`Papers.arxiv_2307_08784.GMPoint`:
- `Sum.inl (h, a, b)` gives the `400` inflated blocks `{some (gmDiffList i + h, tdEval i a b)}`;
- `Sum.inr (g, k)` gives the `16` duplicated pairs of blocks `{none} ∪ {some (g, t) | t : ZMod 5}`.
-/
def gmBlocks : GMBlockIdx → Finset GMPoint
  | Sum.inl (h, a, b) => Finset.univ.image fun i : Fin 6 ↦ some (gmDiffList i + h, tdEval i a b)
  | Sum.inr (g, _) => insert none ((Finset.univ : Finset (ZMod 5)).image fun t ↦ some (g, t))

/-- Definitional unfolding of `Papers.arxiv_2307_08784.gmBlocks` on `Sum.inl`. -/
lemma gmBlocks_inl_def (h : Fin 4 → ZMod 2) (a b : ZMod 5) :
    gmBlocks (Sum.inl (h, a, b)) =
      Finset.univ.image fun i : Fin 6 ↦ some (gmDiffList i + h, tdEval i a b) :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2307_08784.gmBlocks` on `Sum.inr`. -/
lemma gmBlocks_inr_def (g : Fin 4 → ZMod 2) (k : Fin 2) :
    gmBlocks (Sum.inr (g, k)) =
      insert none ((Finset.univ : Finset (ZMod 5)).image fun t ↦ some (g, t)) :=
  rfl

@[simp]
lemma none_notMem_gmBlocks_inl (x : (Fin 4 → ZMod 2) × ZMod 5 × ZMod 5) :
    none ∉ gmBlocks (Sum.inl x) := by
  rcases x with ⟨h, a, b⟩
  simp [gmBlocks_inl_def]

@[simp]
lemma some_mem_gmBlocks_inl_iff {p : (Fin 4 → ZMod 2) × ZMod 5}
    {x : (Fin 4 → ZMod 2) × ZMod 5 × ZMod 5} :
    some p ∈ gmBlocks (Sum.inl x) ↔
      ∃ i : Fin 6, gmDiffList i + x.1 = p.1 ∧ tdEval i x.2.1 x.2.2 = p.2 := by
  rcases x with ⟨h, a, b⟩
  rw [gmBlocks_inl_def, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, Option.some.injEq, Prod.ext_iff]

@[simp]
lemma none_mem_gmBlocks_inr (y : (Fin 4 → ZMod 2) × Fin 2) :
    none ∈ gmBlocks (Sum.inr y) := by
  rcases y with ⟨g, k⟩
  simp [gmBlocks_inr_def]

@[simp]
lemma some_mem_gmBlocks_inr_iff {p : (Fin 4 → ZMod 2) × ZMod 5}
    {y : (Fin 4 → ZMod 2) × Fin 2} :
    some p ∈ gmBlocks (Sum.inr y) ↔ p.1 = y.1 := by
  rcases p with ⟨g', t'⟩
  rcases y with ⟨g, k⟩
  rw [gmBlocks_inr_def, Finset.mem_insert, Finset.mem_image]
  simp only [Option.some_ne_none, Finset.mem_univ, true_and, Option.some.injEq, Prod.ext_iff,
    false_or]
  exact ⟨fun ⟨t, hg, _⟩ ↦ hg.symm, fun hg ↦ ⟨t', hg.symm, rfl⟩⟩

/-- Every block of `Papers.arxiv_2307_08784.gmBlocks` has cardinality `6`. -/
theorem card_gmBlocks (b : GMBlockIdx) : (gmBlocks b).card = 6 := by
  rcases b with ⟨h, a, b⟩ | ⟨g, k⟩
  · rw [gmBlocks_inl_def, Finset.card_image_of_injective]
    · exact Finset.card_fin 6
    · intro i₁ i₂ heq
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      exact injective_gmDiffList (add_right_cancel heq.1)
  · rw [gmBlocks_inr_def, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
    · simp
    · intro t₁ t₂ heq
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      exact heq.2
    · simp

private lemma card_filter_sum_type {α β : Type*} [Fintype α] [Fintype β]
    (p : α ⊕ β → Prop) [DecidablePred p] :
    ((Finset.univ : Finset (α ⊕ β)).filter p).card =
      ((Finset.univ : Finset α).filter (fun a ↦ p (Sum.inl a))).card +
        ((Finset.univ : Finset β).filter (fun b ↦ p (Sum.inr b))).card := by
  rw [Finset.card_filter, Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter]

private lemma card_filter_inr_fst_eq (g : Fin 4 → ZMod 2) :
    ((Finset.univ : Finset ((Fin 4 → ZMod 2) × Fin 2)).filter (fun y ↦ g = y.1)).card = 2 := by
  have heq :
      ((Finset.univ : Finset ((Fin 4 → ZMod 2) × Fin 2)).filter (fun y ↦ g = y.1)) =
        (Finset.univ : Finset (Fin 2)).image (fun k ↦ (g, k)) := by
    ext ⟨g', k'⟩
    simp [eq_comm]
  rw [heq, Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ by injection h), Finset.card_fin]

private lemma card_filter_pair_none_some (g : Fin 4 → ZMod 2) (t : ZMod 5) :
    ((Finset.univ : Finset GMBlockIdx).filter
      fun b ↦ none ∈ gmBlocks b ∧ some (g, t) ∈ gmBlocks b).card = 2 := by
  rw [card_filter_sum_type]
  have hinl :
      ((Finset.univ : Finset ((Fin 4 → ZMod 2) × ZMod 5 × ZMod 5)).filter
        fun x ↦ none ∈ gmBlocks (Sum.inl x) ∧ some (g, t) ∈ gmBlocks (Sum.inl x)).card = 0 := by
    simp
  have hinr :
      ((Finset.univ : Finset ((Fin 4 → ZMod 2) × Fin 2)).filter
        fun y ↦ none ∈ gmBlocks (Sum.inr y) ∧ some (g, t) ∈ gmBlocks (Sum.inr y)).card = 2 := by
    simp only [none_mem_gmBlocks_inr, some_mem_gmBlocks_inr_iff, true_and]
    exact card_filter_inr_fst_eq g
  rw [hinl, hinr, zero_add]

private lemma card_filter_pair_some_same (g : Fin 4 → ZMod 2) {t₁ t₂ : ZMod 5} (ht : t₁ ≠ t₂) :
    ((Finset.univ : Finset GMBlockIdx).filter
      fun b ↦ some (g, t₁) ∈ gmBlocks b ∧ some (g, t₂) ∈ gmBlocks b).card = 2 := by
  rw [card_filter_sum_type]
  have hinl :
      ((Finset.univ : Finset ((Fin 4 → ZMod 2) × ZMod 5 × ZMod 5)).filter
        fun x ↦ some (g, t₁) ∈ gmBlocks (Sum.inl x) ∧
          some (g, t₂) ∈ gmBlocks (Sum.inl x)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨h, a, b⟩ _ ⟨h₁, h₂⟩
    rw [some_mem_gmBlocks_inl_iff] at h₁ h₂
    rcases h₁ with ⟨i₁, hg₁, ht₁⟩
    rcases h₂ with ⟨i₂, hg₂, ht₂⟩
    have hi : i₁ = i₂ := injective_gmDiffList (add_right_cancel (hg₁.trans hg₂.symm))
    subst hi
    exact ht (ht₁.symm.trans ht₂)
  have hinr :
      ((Finset.univ : Finset ((Fin 4 → ZMod 2) × Fin 2)).filter
        fun y ↦ some (g, t₁) ∈ gmBlocks (Sum.inr y) ∧
          some (g, t₂) ∈ gmBlocks (Sum.inr y)).card = 2 := by
    simp only [some_mem_gmBlocks_inr_iff, and_self]
    exact card_filter_inr_fst_eq g
  rw [hinl, hinr, zero_add]

private lemma card_filter_pair_some_ne {g₁ g₂ : Fin 4 → ZMod 2} (hg : g₁ ≠ g₂) (t₁ t₂ : ZMod 5) :
    ((Finset.univ : Finset GMBlockIdx).filter
      fun b ↦ some (g₁, t₁) ∈ gmBlocks b ∧ some (g₂, t₂) ∈ gmBlocks b).card = 2 := by
  rw [card_filter_sum_type]
  have hinr :
      ((Finset.univ : Finset ((Fin 4 → ZMod 2) × Fin 2)).filter
        fun y ↦ some (g₁, t₁) ∈ gmBlocks (Sum.inr y) ∧
          some (g₂, t₂) ∈ gmBlocks (Sum.inr y)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro y _ ⟨h₁, h₂⟩
    rw [some_mem_gmBlocks_inr_iff] at h₁ h₂
    exact hg (h₁.trans h₂.symm)
  have hinl :
      ((Finset.univ : Finset ((Fin 4 → ZMod 2) × ZMod 5 × ZMod 5)).filter
        fun x ↦ some (g₁, t₁) ∈ gmBlocks (Sum.inl x) ∧
          some (g₂, t₂) ∈ gmBlocks (Sum.inl x)).card = 2 := by
    refine Eq.trans ?_ (card_filter_subset_gmBiplaneDiffSet hg)
    refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
    · rintro ⟨h, a, b⟩ hx
      rw [Finset.mem_filter] at hx ⊢
      rcases hx.2 with ⟨h₁, h₂⟩
      rw [some_mem_gmBlocks_inl_iff] at h₁ h₂
      rcases h₁ with ⟨i, hgi, _⟩
      rcases h₂ with ⟨j, hgj, _⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨Finset.mem_image.mpr ⟨gmDiffList i, mem_gmBiplaneDiffSet_iff.mpr ⟨i, rfl⟩, hgi⟩,
        Finset.mem_image.mpr ⟨gmDiffList j, mem_gmBiplaneDiffSet_iff.mpr ⟨j, rfl⟩, hgj⟩⟩
    · rintro ⟨h₁, a₁, b₁⟩ hx₁ ⟨h₂, a₂, b₂⟩ hx₂ (hh : h₁ = h₂)
      subst hh
      rw [Finset.mem_filter] at hx₁ hx₂
      rcases hx₁.2 with ⟨h1a, h1b⟩
      rcases hx₂.2 with ⟨h2a, h2b⟩
      rw [some_mem_gmBlocks_inl_iff] at h1a h1b h2a h2b
      rcases h1a with ⟨i₁, hgi₁, hti₁⟩
      rcases h1b with ⟨j₁, hgj₁, htj₁⟩
      rcases h2a with ⟨i₂, hgi₂, hti₂⟩
      rcases h2b with ⟨j₂, hgj₂, htj₂⟩
      have hi : i₁ = i₂ := injective_gmDiffList (add_right_cancel (hgi₁.trans hgi₂.symm))
      have hj : j₁ = j₂ := injective_gmDiffList (add_right_cancel (hgj₁.trans hgj₂.symm))
      subst hi hj
      have hij : i₁ ≠ j₁ := fun heq ↦ hg (hgi₁.symm.trans (heq ▸ hgj₁))
      obtain ⟨p, -, huniq⟩ := existsUnique_tdEval_eq hij t₁ t₂
      have hp₁ := huniq (a₁, b₁) ⟨hti₁, htj₁⟩
      have hp₂ := huniq (a₂, b₂) ⟨hti₂, htj₂⟩
      have hab : (a₁, b₁) = (a₂, b₂) := hp₁.trans hp₂.symm
      injection hab with ha hb
      exact Prod.ext rfl (Prod.ext ha hb)
    · intro h hh
      rw [Finset.mem_filter] at hh
      have hsub := hh.2
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_image,
        Finset.mem_image] at hsub
      rcases hsub.1 with ⟨d₁, hd₁, hgd₁⟩
      rcases hsub.2 with ⟨d₂, hd₂, hgd₂⟩
      rcases mem_gmBiplaneDiffSet_iff.mp hd₁ with ⟨i, rfl⟩
      rcases mem_gmBiplaneDiffSet_iff.mp hd₂ with ⟨j, rfl⟩
      have hij : i ≠ j := fun heq ↦ hg (hgd₁.symm.trans (heq ▸ hgd₂))
      obtain ⟨⟨a, b⟩, ⟨hta, htb⟩, _⟩ := existsUnique_tdEval_eq hij t₁ t₂
      refine ⟨(h, a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [some_mem_gmBlocks_inl_iff, some_mem_gmBlocks_inl_iff]
      exact ⟨⟨i, hgd₁, hta⟩, ⟨j, hgd₂, htb⟩⟩
  rw [hinl, hinr]

/-- Every pair of distinct points `p₁ ≠ p₂` in `Papers.arxiv_2307_08784.GMPoint` is contained in
`2` indexed blocks of `Papers.arxiv_2307_08784.gmBlocks`. -/
theorem card_filter_pair_gmBlocks {p₁ p₂ : GMPoint} (hne : p₁ ≠ p₂) :
    ((Finset.univ : Finset GMBlockIdx).filter fun b ↦ p₁ ∈ gmBlocks b ∧ p₂ ∈ gmBlocks b).card =
      2 := by
  rcases p₁ with _ | ⟨g₁, t₁⟩ <;> rcases p₂ with _ | ⟨g₂, t₂⟩
  · exact absurd rfl hne
  · exact card_filter_pair_none_some g₂ t₂
  · have hswap :
        ((Finset.univ : Finset GMBlockIdx).filter
          fun b ↦ some (g₁, t₁) ∈ gmBlocks b ∧ none ∈ gmBlocks b) =
          ((Finset.univ : Finset GMBlockIdx).filter
            fun b ↦ none ∈ gmBlocks b ∧ some (g₁, t₁) ∈ gmBlocks b) := by
      ext b; simp [and_comm]
    rw [hswap]
    exact card_filter_pair_none_some g₁ t₁
  · by_cases hg : g₁ = g₂
    · subst hg
      have ht : t₁ ≠ t₂ := fun heq ↦ hne (heq ▸ rfl)
      exact card_filter_pair_some_same g₁ ht
    · exact card_filter_pair_some_ne hg t₁ t₂

/-- `Papers.arxiv_2307_08784.gmBlocks` is an indexed `(81, 6, 2)`-BIBD. -/
theorem isBIBD_gmBlocks : IsBIBD gmBlocks 81 6 2 := by
  rw [isBIBD_iff]
  refine ⟨card_gmPoint, by decide, card_gmBlocks, fun T hT ↦ ?_⟩
  obtain ⟨p₁, p₂, hne, rfl⟩ := Finset.card_eq_two.mp hT
  have heq :
      (Finset.univ : Finset GMBlockIdx).filter (fun b ↦ {p₁, p₂} ⊆ gmBlocks b) =
        (Finset.univ : Finset GMBlockIdx).filter
          (fun b ↦ p₁ ∈ gmBlocks b ∧ p₂ ∈ gmBlocks b) := by
    ext b; simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  rw [heq]
  exact card_filter_pair_gmBlocks hne

/-- `Papers.arxiv_2307_08784.gmBlocks` is not simple, because `Sum.inr (0, 0)` and `Sum.inr (0, 1)`
index the same block. -/
theorem not_isSimple_gmBlocks : ¬ IsSimple gmBlocks :=
  not_isSimple_of_eq (b₁ := Sum.inr (0, 0)) (b₂ := Sum.inr (0, 1)) (by simp) rfl

/-- The `400`-block subfamily `fun x ↦ gmBlocks (Sum.inl x)` is injective. -/
theorem gmBlocks_inl_injective :
    Function.Injective fun x : (Fin 4 → ZMod 2) × ZMod 5 × ZMod 5 ↦ gmBlocks (Sum.inl x) := by
  rintro ⟨h₁, a₁, b₁⟩ ⟨h₂, a₂, b₂⟩ heq
  dsimp only at heq
  have hsub : ∀ {h a b h' a' b'}, gmBlocks (Sum.inl (h, a, b)) = gmBlocks (Sum.inl (h', a', b')) →
      gmBiplaneDiffSet.image (· + h) ⊆ gmBiplaneDiffSet.image (· + h') := by
    intro h a b h' a' b' hblk g hg
    simp only [Finset.mem_image, mem_gmBiplaneDiffSet_iff] at hg ⊢
    rcases hg with ⟨_, ⟨i, rfl⟩, rfl⟩
    have hmem : some (gmDiffList i + h, tdEval i a b) ∈ gmBlocks (Sum.inl (h', a', b')) := by
      rw [← hblk, some_mem_gmBlocks_inl_iff]
      exact ⟨i, rfl, rfl⟩
    rw [some_mem_gmBlocks_inl_iff] at hmem
    rcases hmem with ⟨j, hgj, _⟩
    exact ⟨gmDiffList j, ⟨j, rfl⟩, hgj⟩
  have himg : gmBiplaneDiffSet.image (· + h₁) = gmBiplaneDiffSet.image (· + h₂) :=
    Finset.Subset.antisymm (hsub heq) (hsub heq.symm)
  have hh : h₁ = h₂ := injective_gmBiplaneDiffSet_image_add_right himg
  subst hh
  have hmem0 : some (gmDiffList 0 + h₁, b₁) ∈ gmBlocks (Sum.inl (h₁, a₂, b₂)) := by
    rw [← heq, some_mem_gmBlocks_inl_iff]
    exact ⟨0, rfl, rfl⟩
  have hmem1 : some (gmDiffList 1 + h₁, a₁) ∈ gmBlocks (Sum.inl (h₁, a₂, b₂)) := by
    rw [← heq, some_mem_gmBlocks_inl_iff]
    exact ⟨1, rfl, rfl⟩
  rw [some_mem_gmBlocks_inl_iff] at hmem0 hmem1
  rcases hmem0 with ⟨i₀, hgi₀, hb⟩
  rcases hmem1 with ⟨i₁, hgi₁, ha⟩
  have hi₀ : i₀ = 0 := injective_gmDiffList (add_right_cancel hgi₀)
  have hi₁ : i₁ = 1 := injective_gmDiffList (add_right_cancel hgi₁)
  subst hi₀ hi₁
  simp only [tdEval_zero] at hb
  simp only [tdEval_one] at ha
  rw [ha, hb]

/-- No `Sum.inl` block of `Papers.arxiv_2307_08784.gmBlocks` equals a `Sum.inr` block. -/
theorem gmBlocks_inl_ne_inr (x : (Fin 4 → ZMod 2) × ZMod 5 × ZMod 5)
    (y : (Fin 4 → ZMod 2) × Fin 2) :
    gmBlocks (Sum.inl x) ≠ gmBlocks (Sum.inr y) := by
  intro heq
  have hmem : none ∈ gmBlocks (Sum.inl x) := heq ▸ none_mem_gmBlocks_inr y
  exact none_notMem_gmBlocks_inl x hmem

/-- Two `Sum.inr` blocks `gmBlocks (Sum.inr y₁)` and `gmBlocks (Sum.inr y₂)` are equal iff
`y₁.1 = y₂.1`. -/
@[simp]
theorem gmBlocks_inr_eq_iff {y₁ y₂ : (Fin 4 → ZMod 2) × Fin 2} :
    gmBlocks (Sum.inr y₁) = gmBlocks (Sum.inr y₂) ↔ y₁.1 = y₂.1 := by
  rcases y₁ with ⟨g₁, k₁⟩
  rcases y₂ with ⟨g₂, k₂⟩
  refine ⟨fun heq ↦ ?_, fun h ↦ by dsimp only at h; subst h; rfl⟩
  have hmem : some (g₁, (0 : ZMod 5)) ∈ gmBlocks (Sum.inr (g₂, k₂)) := by
    rw [← heq, some_mem_gmBlocks_inr_iff]
  rw [some_mem_gmBlocks_inr_iff] at hmem
  exact hmem

/-- Every `Sum.inl` block occurs with multiplicity `1` in `Papers.arxiv_2307_08784.gmBlocks`. -/
theorem card_filter_gmBlocks_eq_inl (x : (Fin 4 → ZMod 2) × ZMod 5 × ZMod 5) :
    ((Finset.univ : Finset GMBlockIdx).filter fun b ↦ gmBlocks b = gmBlocks (Sum.inl x)).card =
      1 := by
  have heq :
      ((Finset.univ : Finset GMBlockIdx).filter fun b ↦ gmBlocks b = gmBlocks (Sum.inl x)) =
        {Sum.inl x} := by
    ext b
    rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨_, hb⟩ ↦ ?_, fun hb ↦ ⟨Finset.mem_univ _, hb ▸ rfl⟩⟩
    rcases b with x' | y
    · exact congrArg Sum.inl (gmBlocks_inl_injective hb)
    · exact absurd hb.symm (gmBlocks_inl_ne_inr x y)
  rw [heq, Finset.card_singleton]

/-- Every `Sum.inr` block occurs with multiplicity `2` in `Papers.arxiv_2307_08784.gmBlocks`. -/
theorem card_filter_gmBlocks_eq_inr (y : (Fin 4 → ZMod 2) × Fin 2) :
    ((Finset.univ : Finset GMBlockIdx).filter fun b ↦ gmBlocks b = gmBlocks (Sum.inr y)).card =
      2 := by
  rcases y with ⟨g, k⟩
  have heq :
      ((Finset.univ : Finset GMBlockIdx).filter fun b ↦
          gmBlocks b = gmBlocks (Sum.inr (g, k))) =
        (Finset.univ : Finset (Fin 2)).image (fun j ↦ Sum.inr (g, j)) := by
    ext b
    rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨fun ⟨_, hb⟩ ↦ ?_, ?_⟩
    · rcases b with x | ⟨g', j⟩
      · exact absurd hb (gmBlocks_inl_ne_inr x (g, k))
      · rw [gmBlocks_inr_eq_iff] at hb
        dsimp only at hb
        exact ⟨j, Finset.mem_univ _, hb ▸ rfl⟩
    · rintro ⟨j, -, rfl⟩
      exact ⟨Finset.mem_univ _, rfl⟩
  rw [heq, Finset.card_image_of_injective _
    (fun j₁ j₂ h ↦ by injection h with h'; exact (Prod.ext_iff.mp h').2), Finset.card_fin]

/-- The image `(Finset.univ : Finset GMBlockIdx).image gmBlocks` has `416` distinct blocks. -/
theorem card_distinct_gmBlocks :
    ((Finset.univ : Finset GMBlockIdx).image gmBlocks).card = 416 := by
  have heq :
      (Finset.univ : Finset GMBlockIdx).image gmBlocks =
        (Finset.univ.image fun x : (Fin 4 → ZMod 2) × ZMod 5 × ZMod 5 ↦ gmBlocks (Sum.inl x)) ∪
          (Finset.univ.image fun g : Fin 4 → ZMod 2 ↦ gmBlocks (Sum.inr (g, 0))) := by
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨x | ⟨g, k⟩, rfl⟩
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨g, rfl⟩
    · rintro (⟨x, rfl⟩ | ⟨g, rfl⟩)
      · exact ⟨Sum.inl x, rfl⟩
      · exact ⟨Sum.inr (g, 0), rfl⟩
  have hdisj :
      Disjoint
        (Finset.univ.image fun x : (Fin 4 → ZMod 2) × ZMod 5 × ZMod 5 ↦ gmBlocks (Sum.inl x))
        (Finset.univ.image fun g : Fin 4 → ZMod 2 ↦ gmBlocks (Sum.inr (g, 0))) := by
    rw [Finset.disjoint_left]
    rintro _ hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨x, -, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨g, -, hg⟩
    exact gmBlocks_inl_ne_inr x (g, 0) hg.symm
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ gmBlocks_inl_injective,
    Finset.card_image_of_injective _ (fun g₁ g₂ h ↦ gmBlocks_inr_eq_iff.mp h)]
  simp

/-- Exactly `400` distinct blocks of `Papers.arxiv_2307_08784.gmBlocks` appear with
multiplicity `1`. -/
theorem card_simple_blocks_gmBlocks :
    (((Finset.univ : Finset GMBlockIdx).image gmBlocks).filter fun S ↦
      ((Finset.univ : Finset GMBlockIdx).filter fun b ↦ gmBlocks b = S).card = 1).card = 400 := by
  have heq :
      (((Finset.univ : Finset GMBlockIdx).image gmBlocks).filter fun S ↦
        ((Finset.univ : Finset GMBlockIdx).filter fun b ↦ gmBlocks b = S).card = 1) =
        (Finset.univ.image fun x : (Fin 4 → ZMod 2) × ZMod 5 × ZMod 5 ↦ gmBlocks (Sum.inl x)) := by
    ext S
    rw [Finset.mem_filter, Finset.mem_image, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x | y, -, rfl⟩, hmult⟩
      · exact ⟨x, Finset.mem_univ _, rfl⟩
      · rw [card_filter_gmBlocks_eq_inr y] at hmult
        omega
    · rintro ⟨x, -, rfl⟩
      exact ⟨⟨Sum.inl x, Finset.mem_univ _, rfl⟩, card_filter_gmBlocks_eq_inl x⟩
  rw [heq, Finset.card_image_of_injective _ gmBlocks_inl_injective]
  simp

/-- Exactly `16` distinct blocks of `Papers.arxiv_2307_08784.gmBlocks` appear with multiplicity `2`
(`16` pairs of repeated blocks). -/
theorem card_repeated_blocks_gmBlocks :
    (((Finset.univ : Finset GMBlockIdx).image gmBlocks).filter fun S ↦
      ((Finset.univ : Finset GMBlockIdx).filter fun b ↦ gmBlocks b = S).card = 2).card = 16 := by
  have heq :
      (((Finset.univ : Finset GMBlockIdx).image gmBlocks).filter fun S ↦
        ((Finset.univ : Finset GMBlockIdx).filter fun b ↦ gmBlocks b = S).card = 2) =
        (Finset.univ.image fun g : Fin 4 → ZMod 2 ↦ gmBlocks (Sum.inr (g, 0))) := by
    ext S
    rw [Finset.mem_filter, Finset.mem_image, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x | ⟨g, _⟩, -, rfl⟩, hmult⟩
      · rw [card_filter_gmBlocks_eq_inl x] at hmult
        omega
      · exact ⟨g, Finset.mem_univ _, rfl⟩
    · rintro ⟨g, -, rfl⟩
      exact ⟨⟨Sum.inr (g, 0), Finset.mem_univ _, rfl⟩, card_filter_gmBlocks_eq_inr (g, 0)⟩
  rw [heq, Finset.card_image_of_injective _ (fun g₁ g₂ h ↦ gmBlocks_inr_eq_iff.mp h)]
  simp

/-- Exactly `16` distinct blocks of `Papers.arxiv_2307_08784.gmBlocks` appear more than once. -/
theorem card_repeated_blocks_gt_one_gmBlocks :
    (((Finset.univ : Finset GMBlockIdx).image gmBlocks).filter fun S ↦
      1 < ((Finset.univ : Finset GMBlockIdx).filter fun b ↦ gmBlocks b = S).card).card = 16 := by
  have heq :
      (((Finset.univ : Finset GMBlockIdx).image gmBlocks).filter fun S ↦
        1 < ((Finset.univ : Finset GMBlockIdx).filter fun b ↦ gmBlocks b = S).card) =
        (((Finset.univ : Finset GMBlockIdx).image gmBlocks).filter fun S ↦
          ((Finset.univ : Finset GMBlockIdx).filter fun b ↦ gmBlocks b = S).card = 2) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, and_congr_right_iff]
    rintro ⟨x | y, rfl⟩
    · simp [card_filter_gmBlocks_eq_inl x]
    · simp [card_filter_gmBlocks_eq_inr y]
  rw [heq]
  exact card_repeated_blocks_gmBlocks

/-- No simple block design is isomorphic to `Papers.arxiv_2307_08784.gmBlocks`. -/
theorem isEmpty_iso_gmBlocks_of_isSimple {P B : Type*} {blocks : B → Finset P}
    (h : IsSimple blocks) : IsEmpty (Iso blocks gmBlocks) :=
  Iso.isEmpty_of_isSimple_of_not_isSimple h not_isSimple_gmBlocks

end GreigMullinDesign

end Papers.arxiv_2307_08784
