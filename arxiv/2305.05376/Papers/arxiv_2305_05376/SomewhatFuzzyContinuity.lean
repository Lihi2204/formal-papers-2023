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

public import Papers.arxiv_2305_05376.FuzzyTopology

/-!
# Main Equivalences for Somewhat Fuzzy Continuity and Openness (`arXiv:2305.05376v1`)

This module formalizes Section 2 (Lemmas 2.1–2.3, Diagrams 1–2, and Theorem 2.5) of Zanyar A.
Ameen, *A note on somewhat fuzzy continuity* (`arXiv:2305.05376v1`), on canonical Chang fuzzy
topological spaces (`FuzzyTopology.FuzzyTopologicalSpace`), using standard Lean axioms:

1. **Closure characterization of fuzzy semiopen sets** (Lemma 2.1):
   `isFuzzySemiopen_iff_fuzzyClosure_eq`: for every fuzzy set $\lambda$ in $(X, \mathcal{T})$ (in
   particular for non-zero $\lambda$), $\lambda$ is fuzzy semiopen iff
   $\mathrm{Cl}(\lambda) = \mathrm{Cl}(\mathrm{Int}(\lambda))$.
2. **Non-vanishing interior of non-zero fuzzy semiopen sets** (Lemma 2.2):
   `fuzzyInterior_ne_bot_of_isFuzzySemiopen`: if $\lambda \ne 0$ is fuzzy semiopen, then
   $\mathrm{Int}(\lambda) \ne 0$.
3. **Equivalence of somewhat fuzzy open and semiopen sets** (Lemma 2.3 and Diagram 1):
   `isSomewhatFuzzyOpen_iff_isSomewhatFuzzySemiopen`: $\lambda$ is somewhat fuzzy open iff
   $\lambda$ is somewhat fuzzy semiopen, and
   `fuzzyInterior_ne_bot_iff_fuzzySemiInterior_ne_bot`:
   $\mathrm{Int}(\lambda) \ne 0 \iff \mathrm{Int}_s(\lambda) \ne 0$.
4. **Main equivalence theorem** (Theorem 2.5 and Diagram 2): for $f : (X, \mathcal{T}) \to
   (Y, \mathcal{U})$,
   - `isSomewhatFuzzyContinuous_iff_isSomewhatFuzzySemicontinuous`:
     $f$ is somewhat fuzzy continuous iff $f$ is somewhat fuzzy semicontinuous,
   - `isSomewhatFuzzyOpenMap_iff_isSomewhatFuzzySemiopenMap`:
     $f$ is somewhat fuzzy open iff $f$ is somewhat fuzzy semiopen.

## Main declarations

- `Papers.arxiv_2305_05376.isSomewhatFuzzyOpen_bot`,
  `Papers.arxiv_2305_05376.isSomewhatFuzzySemiopen_bot`: base cases at `⊥`.
- `Papers.arxiv_2305_05376.isFuzzySemiopen_iff_fuzzyClosure_eq`,
  `Papers.arxiv_2305_05376.fuzzyInterior_ne_bot_of_isFuzzySemiopen`,
  `Papers.arxiv_2305_05376.isSomewhatFuzzyOpen_iff_isSomewhatFuzzySemiopen`,
  `Papers.arxiv_2305_05376.fuzzyInterior_ne_bot_iff_fuzzySemiInterior_ne_bot`:
  Lemmas 2.1, 2.2, and 2.3.
- `Papers.arxiv_2305_05376.isFuzzySemiopen_isSomewhatFuzzyOpen`,
  `Papers.arxiv_2305_05376.isFuzzyOpen_isSomewhatFuzzyOpen`,
  `Papers.arxiv_2305_05376.isFuzzyContinuous_isFuzzySemicontinuous`,
  `Papers.arxiv_2305_05376.isFuzzySemicontinuous_isSomewhatFuzzyContinuous`,
  `Papers.arxiv_2305_05376.isFuzzyContinuous_isSomewhatFuzzyContinuous`,
  `Papers.arxiv_2305_05376.isFuzzyOpenMap_isFuzzySemiopenMap`,
  `Papers.arxiv_2305_05376.isFuzzySemiopenMap_isSomewhatFuzzyOpenMap`,
  `Papers.arxiv_2305_05376.isFuzzyOpenMap_isSomewhatFuzzyOpenMap`:
  implications of Diagrams 1 and 2.
- `Papers.arxiv_2305_05376.isSomewhatFuzzyContinuous_iff_isSomewhatFuzzySemicontinuous`,
  `Papers.arxiv_2305_05376.isSomewhatFuzzyOpenMap_iff_isSomewhatFuzzySemiopenMap`:
  Theorem 2.5(1)–(2).

## Source correspondence

All references point to
`A_note_on_somewhat_continuous_functions_Final.tex`
(`arXiv:2305.05376v1`):

- Lemma 2.1 (`\label{L1}`, lines 123–130):
  `isFuzzySemiopen_iff_fuzzyClosure_eq`.
- Lemma 2.2 (`\label{L2}`, lines 132–137):
  `fuzzyInterior_ne_bot_of_isFuzzySemiopen`.
- Lemma 2.3 (`\label{L3}`, lines 140–147):
  `isSomewhatFuzzyOpen_iff_isSomewhatFuzzySemiopen`,
  `fuzzyInterior_ne_bot_iff_fuzzySemiInterior_ne_bot`.
- Diagram 1 (`\label{D1}`, lines 150–157):
  `isFuzzyOpen_isFuzzySemiopen`,
  `isFuzzySemiopen_isSomewhatFuzzyOpen`,
  `isSomewhatFuzzyOpen_iff_isSomewhatFuzzySemiopen`.
- Diagram 2 (`\label{D2}`, lines 205–224):
  `isFuzzyContinuous_isFuzzySemicontinuous`,
  `isFuzzySemicontinuous_isSomewhatFuzzyContinuous`,
  `isFuzzyContinuous_isSomewhatFuzzyContinuous`,
  `isFuzzyOpenMap_isFuzzySemiopenMap`,
  `isFuzzySemiopenMap_isSomewhatFuzzyOpenMap`,
  `isFuzzyOpenMap_isSomewhatFuzzyOpenMap`.
- Theorem 2.5 (lines 227–236):
  `isSomewhatFuzzyContinuous_iff_isSomewhatFuzzySemicontinuous`,
  `isSomewhatFuzzyOpenMap_iff_isSomewhatFuzzySemiopenMap`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_05376

open unitInterval FuzzySet FuzzyTopology

section SomewhatFuzzySets

variable {X : Type*} (T : FuzzyTopologicalSpace X)

/-- The zero fuzzy set `⊥` is somewhat fuzzy open. -/
lemma isSomewhatFuzzyOpen_bot : IsSomewhatFuzzyOpen T ⊥ :=
  (isSomewhatFuzzyOpen_iff T).mpr (Or.inl rfl)

/-- The zero fuzzy set `⊥` is somewhat fuzzy semiopen. -/
lemma isSomewhatFuzzySemiopen_bot : IsSomewhatFuzzySemiopen T ⊥ :=
  (isSomewhatFuzzySemiopen_iff T).mpr (Or.inl rfl)

/-- For every fuzzy set `μ` in `T`, `μ` is fuzzy semiopen if and only if
`T.closure μ = T.closure (T.interior μ)`. -/
theorem isFuzzySemiopen_iff_fuzzyClosure_eq (μ : LFuzzySet unitInterval X) :
    IsFuzzySemiopen T μ ↔ T.closure μ = T.closure (T.interior μ) := by
  constructor
  · intro hsemi
    rw [isFuzzySemiopen_iff] at hsemi
    refine le_antisymm ?_ (T.closure_mono (T.interior_le μ))
    exact T.closure_le (T.isClosed_closure _) hsemi
  · intro heq
    rw [isFuzzySemiopen_iff, ← heq]
    exact T.le_closure μ

/-- For every non-zero fuzzy set `μ ≠ ⊥` in `T`, if `μ` is fuzzy semiopen then
`T.interior μ ≠ ⊥`. -/
theorem fuzzyInterior_ne_bot_of_isFuzzySemiopen {μ : LFuzzySet unitInterval X}
    (hμ : μ ≠ ⊥) (hsemi : IsFuzzySemiopen T μ) :
    T.interior μ ≠ ⊥ := by
  intro hint
  have hcl : T.closure μ = ⊥ := by
    rw [(isFuzzySemiopen_iff_fuzzyClosure_eq T μ).mp hsemi, hint, T.closure_bot]
  apply hμ
  exact le_antisymm (hcl ▸ T.le_closure μ) bot_le

/-- A fuzzy set `μ` in `T` is somewhat fuzzy open if and only if it is somewhat fuzzy
semiopen. -/
theorem isSomewhatFuzzyOpen_iff_isSomewhatFuzzySemiopen (μ : LFuzzySet unitInterval X) :
    IsSomewhatFuzzyOpen T μ ↔ IsSomewhatFuzzySemiopen T μ := by
  by_cases hμ : μ = ⊥
  · simp [hμ]
  · simp only [isSomewhatFuzzyOpen_iff, isSomewhatFuzzySemiopen_iff, hμ, false_or]
    constructor
    · intro hint hsemi
      apply hint
      exact le_antisymm (hsemi ▸ fuzzyInterior_le_fuzzySemiInterior T μ) bot_le
    · intro hsemi
      have hex : ∃ ν : LFuzzySet unitInterval X,
          (ν ≤ μ ∧ IsFuzzySemiopen T ν) ∧ ν ≠ ⊥ := by
        by_contra! hall
        apply hsemi
        rw [fuzzySemiInterior_def]
        refine le_antisymm (sSup_le fun ν hν ↦ ?_) bot_le
        rw [hall ν hν]
      obtain ⟨ν, ⟨hνμ, hνsemi⟩, hνne⟩ := hex
      have hνint : T.interior ν ≠ ⊥ :=
        fuzzyInterior_ne_bot_of_isFuzzySemiopen T hνne hνsemi
      intro hint
      apply hνint
      exact le_antisymm (hint ▸ T.interior_mono hνμ) bot_le

/-- Equivalence of non-vanishing fuzzy interior and non-vanishing fuzzy semi-interior for every
fuzzy set `μ` in `T`. -/
theorem fuzzyInterior_ne_bot_iff_fuzzySemiInterior_ne_bot (μ : LFuzzySet unitInterval X) :
    T.interior μ ≠ ⊥ ↔ fuzzySemiInterior T μ ≠ ⊥ := by
  by_cases hμ : μ = ⊥
  · simp [hμ]
  · simpa [isSomewhatFuzzyOpen_iff, isSomewhatFuzzySemiopen_iff, hμ] using
      isSomewhatFuzzyOpen_iff_isSomewhatFuzzySemiopen T μ

/-- Every fuzzy semiopen set in `T` is somewhat fuzzy open. -/
theorem isFuzzySemiopen_isSomewhatFuzzyOpen {μ : LFuzzySet unitInterval X}
    (hμ : IsFuzzySemiopen T μ) : IsSomewhatFuzzyOpen T μ := by
  rw [isSomewhatFuzzyOpen_iff]
  by_cases hbot : μ = ⊥
  · exact Or.inl hbot
  · exact Or.inr (fuzzyInterior_ne_bot_of_isFuzzySemiopen T hbot hμ)

/-- Every fuzzy open set in `T` is somewhat fuzzy open. -/
theorem isFuzzyOpen_isSomewhatFuzzyOpen {μ : LFuzzySet unitInterval X}
    (hμ : T.IsOpen μ) : IsSomewhatFuzzyOpen T μ :=
  isFuzzySemiopen_isSomewhatFuzzyOpen T (isFuzzyOpen_isFuzzySemiopen T hμ)

end SomewhatFuzzySets

section SomewhatFuzzyMaps

variable {X Y : Type*} (T : FuzzyTopologicalSpace X) (U : FuzzyTopologicalSpace Y)

/-- Every fuzzy continuous function `f` from `T` to `U` is fuzzy semicontinuous. -/
theorem isFuzzyContinuous_isFuzzySemicontinuous {f : X → Y}
    (hf : IsFuzzyContinuous T U f) : IsFuzzySemicontinuous T U f :=
  (isFuzzySemicontinuous_iff T U).mpr fun β hβ ↦
    isFuzzyOpen_isFuzzySemiopen T ((isFuzzyContinuous_iff T U).mp hf β hβ)

/-- Every fuzzy semicontinuous function `f` from `T` to `U` is somewhat fuzzy continuous. -/
theorem isFuzzySemicontinuous_isSomewhatFuzzyContinuous {f : X → Y}
    (hf : IsFuzzySemicontinuous T U f) : IsSomewhatFuzzyContinuous T U f :=
  (isSomewhatFuzzyContinuous_iff T U).mpr fun β hβ ↦
    isFuzzySemiopen_isSomewhatFuzzyOpen T ((isFuzzySemicontinuous_iff T U).mp hf β hβ)

/-- Every fuzzy continuous function `f` from `T` to `U` is somewhat fuzzy continuous. -/
theorem isFuzzyContinuous_isSomewhatFuzzyContinuous {f : X → Y}
    (hf : IsFuzzyContinuous T U f) : IsSomewhatFuzzyContinuous T U f :=
  isFuzzySemicontinuous_isSomewhatFuzzyContinuous T U
    (isFuzzyContinuous_isFuzzySemicontinuous T U hf)

/-- Every fuzzy open function `f` from `T` to `U` is fuzzy semiopen. -/
theorem isFuzzyOpenMap_isFuzzySemiopenMap {f : X → Y}
    (hf : IsFuzzyOpenMap T U f) : IsFuzzySemiopenMap T U f :=
  (isFuzzySemiopenMap_iff T U).mpr fun α hα ↦
    isFuzzyOpen_isFuzzySemiopen U ((isFuzzyOpenMap_iff T U).mp hf α hα)

/-- Every fuzzy semiopen function `f` from `T` to `U` is somewhat fuzzy open. -/
theorem isFuzzySemiopenMap_isSomewhatFuzzyOpenMap {f : X → Y}
    (hf : IsFuzzySemiopenMap T U f) : IsSomewhatFuzzyOpenMap T U f :=
  (isSomewhatFuzzyOpenMap_iff T U).mpr fun α hα ↦
    isFuzzySemiopen_isSomewhatFuzzyOpen U ((isFuzzySemiopenMap_iff T U).mp hf α hα)

/-- Every fuzzy open function `f` from `T` to `U` is somewhat fuzzy open. -/
theorem isFuzzyOpenMap_isSomewhatFuzzyOpenMap {f : X → Y}
    (hf : IsFuzzyOpenMap T U f) : IsSomewhatFuzzyOpenMap T U f :=
  isFuzzySemiopenMap_isSomewhatFuzzyOpenMap T U
    (isFuzzyOpenMap_isFuzzySemiopenMap T U hf)

/-- A function `f` from `T` to `U` is somewhat fuzzy continuous if and only if it is somewhat
fuzzy semicontinuous. -/
theorem isSomewhatFuzzyContinuous_iff_isSomewhatFuzzySemicontinuous (f : X → Y) :
    IsSomewhatFuzzyContinuous T U f ↔ IsSomewhatFuzzySemicontinuous T U f := by
  simp only [isSomewhatFuzzyContinuous_iff, isSomewhatFuzzySemicontinuous_iff,
    isSomewhatFuzzyOpen_iff_isSomewhatFuzzySemiopen T]

/-- A function `f` from `T` to `U` is somewhat fuzzy open if and only if it is somewhat fuzzy
semiopen. -/
theorem isSomewhatFuzzyOpenMap_iff_isSomewhatFuzzySemiopenMap (f : X → Y) :
    IsSomewhatFuzzyOpenMap T U f ↔ IsSomewhatFuzzySemiopenMap T U f := by
  simp only [isSomewhatFuzzyOpenMap_iff, isSomewhatFuzzySemiopenMap_iff,
    isSomewhatFuzzyOpen_iff_isSomewhatFuzzySemiopen U]

end SomewhatFuzzyMaps

end Papers.arxiv_2305_05376
