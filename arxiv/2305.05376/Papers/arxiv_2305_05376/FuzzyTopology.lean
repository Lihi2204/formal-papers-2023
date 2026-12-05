module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zanyar A. Ameen, "A note on somewhat fuzzy
   continuity", arXiv:2305.05376 (v1), https://arxiv.org/abs/2305.05376, DOI:
   https://doi.org/10.22105/jfea.2022.356442.1230. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05376.Defs

/-!
# Fuzzy Semiopen Calculus and Yalvaç's Lemma (`arXiv:2305.05376v1`)

This module develops the semiopen, semiclosed, semi-interior, and semi-closure calculus on
canonical Chang fuzzy topological spaces (`FuzzyTopology.FuzzyTopologicalSpace`) and proves
Lemma 1.2 of Zanyar A. Ameen, *A note on somewhat fuzzy continuity* (`arXiv:2305.05376v1`), using
standard Lean axioms:

1. **Fuzzy semiopen and semiclosed sets**: inclusion of fuzzy open sets into fuzzy semiopen sets
   (`isFuzzyOpen_isFuzzySemiopen`), closure of fuzzy semiopen sets under arbitrary joins
   (`isFuzzySemiopen_sSup`), complement duality (`isFuzzySemiclosed_compl_iff`), and the dual
   interior-closure characterization of fuzzy semiclosed sets
   (`isFuzzySemiclosed_iff_interior_closure_le`).
2. **Fuzzy semi-interior and semi-closure**: order, monotonicity, and preservation of semiopenness
   and semiclosedness for `fuzzySemiInterior` and `fuzzySemiClosure`.
3. **Yalvaç's inequalities** (Lemma 1.2):
   - `fuzzyInterior_le_fuzzySemiInterior`: $\mathrm{Int}(\lambda) \le \mathrm{Int}_s(\lambda)$,
   - `fuzzySemiClosure_le_fuzzyClosure`: $\mathrm{Cl}_s(\lambda) \le \mathrm{Cl}(\lambda)$.

## Main declarations

- `Papers.arxiv_2305_05376.fuzzyInterior_bot`: `T.interior ⊥ = ⊥`.
- `Papers.arxiv_2305_05376.isFuzzyOpen_isFuzzySemiopen`,
  `Papers.arxiv_2305_05376.isFuzzySemiopen_bot`,
  `Papers.arxiv_2305_05376.isFuzzySemiopen_top`,
  `Papers.arxiv_2305_05376.isFuzzySemiopen_sSup`:
  fuzzy semiopenness properties.
- `Papers.arxiv_2305_05376.isFuzzySemiclosed_compl_iff`,
  `Papers.arxiv_2305_05376.isFuzzySemiopen_compl_iff`,
  `Papers.arxiv_2305_05376.isFuzzySemiclosed_iff_exists_isFuzzySemiopen_compl`,
  `Papers.arxiv_2305_05376.isFuzzySemiclosed_iff_interior_closure_le`,
  `Papers.arxiv_2305_05376.isFuzzyClosed_isFuzzySemiclosed`,
  `Papers.arxiv_2305_05376.isFuzzySemiclosed_sInf`:
  fuzzy semiclosedness properties.
- `Papers.arxiv_2305_05376.fuzzySemiInterior_le`,
  `Papers.arxiv_2305_05376.le_fuzzySemiInterior`,
  `Papers.arxiv_2305_05376.isFuzzySemiopen_fuzzySemiInterior`,
  `Papers.arxiv_2305_05376.fuzzySemiInterior_mono`,
  `Papers.arxiv_2305_05376.fuzzySemiInterior_bot`,
  `Papers.arxiv_2305_05376.le_fuzzySemiClosure`,
  `Papers.arxiv_2305_05376.fuzzySemiClosure_le`,
  `Papers.arxiv_2305_05376.isFuzzySemiclosed_fuzzySemiClosure`,
  `Papers.arxiv_2305_05376.fuzzySemiClosure_mono`:
  fuzzy semi-interior and fuzzy semi-closure calculus.
- `Papers.arxiv_2305_05376.fuzzyInterior_le_fuzzySemiInterior`,
  `Papers.arxiv_2305_05376.fuzzySemiClosure_le_fuzzyClosure`:
  Lemma 1.2(i)–(ii).

## Source correspondence

All references point to
`A_note_on_somewhat_continuous_functions_Final.tex`
(`arXiv:2305.05376v1`):

- Section 1 semi-notions (lines 77–78): `isFuzzyOpen_isFuzzySemiopen`, `isFuzzySemiopen_sSup`,
  `isFuzzySemiclosed_iff_interior_closure_le`, and the `fuzzySemiInterior` / `fuzzySemiClosure`
  calculus.
- Lemma 1.2 (lines 79–85):
  `fuzzyInterior_le_fuzzySemiInterior` and `fuzzySemiClosure_le_fuzzyClosure`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_05376

open unitInterval FuzzySet FuzzyTopology

section SemiopenSemiclosed

variable {X : Type*} (T : FuzzyTopologicalSpace X)

/-- The fuzzy interior of `⊥` is `⊥`. -/
@[simp]
lemma fuzzyInterior_bot : T.interior ⊥ = ⊥ :=
  le_antisymm (T.interior_le ⊥) bot_le

/-- Every fuzzy open set is fuzzy semiopen. -/
lemma isFuzzyOpen_isFuzzySemiopen {μ : LFuzzySet unitInterval X} (hμ : T.IsOpen μ) :
    IsFuzzySemiopen T μ := by
  rw [isFuzzySemiopen_iff, T.interior_eq_iff_isOpen.mpr hμ]
  exact T.le_closure μ

/-- The zero fuzzy set `⊥` is fuzzy semiopen. -/
lemma isFuzzySemiopen_bot : IsFuzzySemiopen T ⊥ :=
  isFuzzyOpen_isFuzzySemiopen T T.isOpen_bot

/-- The constant-one fuzzy set `⊤` is fuzzy semiopen. -/
lemma isFuzzySemiopen_top : IsFuzzySemiopen T ⊤ :=
  isFuzzyOpen_isFuzzySemiopen T T.isOpen_top

/-- Arbitrary joins of fuzzy semiopen sets are fuzzy semiopen. -/
lemma isFuzzySemiopen_sSup {S : Set (LFuzzySet unitInterval X)}
    (hS : ∀ μ ∈ S, IsFuzzySemiopen T μ) : IsFuzzySemiopen T (sSup S) := by
  rw [isFuzzySemiopen_iff]
  refine sSup_le fun μ hμ ↦ ((isFuzzySemiopen_iff T).mp (hS μ hμ)).trans ?_
  exact T.closure_mono (T.interior_mono (le_sSup hμ))

/-- `μ.compl` is fuzzy semiclosed iff `μ` is fuzzy semiopen. -/
lemma isFuzzySemiclosed_compl_iff {μ : LFuzzySet unitInterval X} :
    IsFuzzySemiclosed T μ.compl ↔ IsFuzzySemiopen T μ := by
  rw [isFuzzySemiclosed_def, LFuzzySet.compl_compl]

/-- `μ.compl` is fuzzy semiopen iff `μ` is fuzzy semiclosed. -/
lemma isFuzzySemiopen_compl_iff {μ : LFuzzySet unitInterval X} :
    IsFuzzySemiopen T μ.compl ↔ IsFuzzySemiclosed T μ :=
  (isFuzzySemiclosed_iff T (μ := μ)).symm

/-- A fuzzy set is fuzzy semiclosed iff it is the fuzzy complement of a fuzzy semiopen set. -/
lemma isFuzzySemiclosed_iff_exists_isFuzzySemiopen_compl {μ : LFuzzySet unitInterval X} :
    IsFuzzySemiclosed T μ ↔
      ∃ α : LFuzzySet unitInterval X, IsFuzzySemiopen T α ∧ μ = α.compl := by
  constructor
  · intro hμ
    exact ⟨μ.compl, (isFuzzySemiclosed_iff T).mp hμ, (LFuzzySet.compl_compl μ).symm⟩
  · rintro ⟨α, hα, rfl⟩
    exact (isFuzzySemiclosed_compl_iff T).mpr hα

/-- Characterization of fuzzy semiclosedness via `T.interior (T.closure μ) ≤ μ`. -/
lemma isFuzzySemiclosed_iff_interior_closure_le {μ : LFuzzySet unitInterval X} :
    IsFuzzySemiclosed T μ ↔ T.interior (T.closure μ) ≤ μ := by
  rw [isFuzzySemiclosed_iff, isFuzzySemiopen_iff, T.interior_compl, T.closure_compl,
    LFuzzySet.compl_le_compl_iff]

/-- Every fuzzy closed set is fuzzy semiclosed. -/
lemma isFuzzyClosed_isFuzzySemiclosed {μ : LFuzzySet unitInterval X}
    (hμ : T.IsClosed μ) : IsFuzzySemiclosed T μ :=
  (isFuzzySemiclosed_iff T).mpr (isFuzzyOpen_isFuzzySemiopen T (T.isClosed_iff.mp hμ))

/-- Arbitrary meets of fuzzy semiclosed sets are fuzzy semiclosed. -/
lemma isFuzzySemiclosed_sInf {S : Set (LFuzzySet unitInterval X)}
    (hS : ∀ μ ∈ S, IsFuzzySemiclosed T μ) : IsFuzzySemiclosed T (sInf S) := by
  rw [isFuzzySemiclosed_iff, LFuzzySet.compl_sInf]
  refine isFuzzySemiopen_sSup T ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact (isFuzzySemiclosed_iff T).mp (hS μ hμ)

/-- The fuzzy semi-interior of `μ` is contained in `μ`: `fuzzySemiInterior T μ ≤ μ`. -/
lemma fuzzySemiInterior_le (μ : LFuzzySet unitInterval X) : fuzzySemiInterior T μ ≤ μ := by
  rw [fuzzySemiInterior_def]
  exact sSup_le fun _ h ↦ h.1

/-- Every fuzzy semiopen set contained in `μ` is contained in `fuzzySemiInterior T μ`. -/
lemma le_fuzzySemiInterior {ν μ : LFuzzySet unitInterval X}
    (hνμ : ν ≤ μ) (hν : IsFuzzySemiopen T ν) : ν ≤ fuzzySemiInterior T μ := by
  rw [fuzzySemiInterior_def]
  exact le_sSup ⟨hνμ, hν⟩

/-- The fuzzy semi-interior `fuzzySemiInterior T μ` is fuzzy semiopen. -/
lemma isFuzzySemiopen_fuzzySemiInterior (μ : LFuzzySet unitInterval X) :
    IsFuzzySemiopen T (fuzzySemiInterior T μ) := by
  rw [fuzzySemiInterior_def]
  exact isFuzzySemiopen_sSup T fun _ h ↦ h.2

/-- Fuzzy semi-interior is monotone: `μ₁ ≤ μ₂ → fuzzySemiInterior T μ₁ ≤ fuzzySemiInterior T μ₂`. -/
lemma fuzzySemiInterior_mono {μ₁ μ₂ : LFuzzySet unitInterval X} (h : μ₁ ≤ μ₂) :
    fuzzySemiInterior T μ₁ ≤ fuzzySemiInterior T μ₂ :=
  le_fuzzySemiInterior T ((fuzzySemiInterior_le T μ₁).trans h)
    (isFuzzySemiopen_fuzzySemiInterior T μ₁)

/-- The fuzzy semi-interior of `⊥` is `⊥`. -/
@[simp]
lemma fuzzySemiInterior_bot : fuzzySemiInterior T ⊥ = ⊥ :=
  le_antisymm (fuzzySemiInterior_le T ⊥) bot_le

/-- Every fuzzy set is contained in its fuzzy semi-closure: `μ ≤ fuzzySemiClosure T μ`. -/
lemma le_fuzzySemiClosure (μ : LFuzzySet unitInterval X) : μ ≤ fuzzySemiClosure T μ := by
  rw [fuzzySemiClosure_def]
  exact le_sInf fun _ h ↦ h.1

/-- Every fuzzy semiclosed set containing `μ` contains `fuzzySemiClosure T μ`. -/
lemma fuzzySemiClosure_le {μ ν : LFuzzySet unitInterval X}
    (hμν : μ ≤ ν) (hν : IsFuzzySemiclosed T ν) : fuzzySemiClosure T μ ≤ ν := by
  rw [fuzzySemiClosure_def]
  exact sInf_le ⟨hμν, hν⟩

/-- The fuzzy semi-closure `fuzzySemiClosure T μ` is fuzzy semiclosed. -/
lemma isFuzzySemiclosed_fuzzySemiClosure (μ : LFuzzySet unitInterval X) :
    IsFuzzySemiclosed T (fuzzySemiClosure T μ) := by
  rw [fuzzySemiClosure_def]
  exact isFuzzySemiclosed_sInf T fun _ h ↦ h.2

/-- Fuzzy semi-closure is monotone: `μ₁ ≤ μ₂ → fuzzySemiClosure T μ₁ ≤ fuzzySemiClosure T μ₂`. -/
lemma fuzzySemiClosure_mono {μ₁ μ₂ : LFuzzySet unitInterval X} (h : μ₁ ≤ μ₂) :
    fuzzySemiClosure T μ₁ ≤ fuzzySemiClosure T μ₂ :=
  fuzzySemiClosure_le T (h.trans (le_fuzzySemiClosure T μ₂))
    (isFuzzySemiclosed_fuzzySemiClosure T μ₂)

/-- Yalvaç's interior inequality: for every fuzzy set `μ` in a fuzzy topological space `T`,
`T.interior μ ≤ fuzzySemiInterior T μ`. -/
theorem fuzzyInterior_le_fuzzySemiInterior (μ : LFuzzySet unitInterval X) :
    T.interior μ ≤ fuzzySemiInterior T μ :=
  le_fuzzySemiInterior T (T.interior_le μ)
    (isFuzzyOpen_isFuzzySemiopen T (T.isOpen_interior μ))

/-- Yalvaç's closure inequality: for every fuzzy set `μ` in a fuzzy topological space `T`,
`fuzzySemiClosure T μ ≤ T.closure μ`. -/
theorem fuzzySemiClosure_le_fuzzyClosure (μ : LFuzzySet unitInterval X) :
    fuzzySemiClosure T μ ≤ T.closure μ :=
  fuzzySemiClosure_le T (T.le_closure μ)
    (isFuzzyClosed_isFuzzySemiclosed T (T.isClosed_closure μ))

end SemiopenSemiclosed

end Papers.arxiv_2305_05376
