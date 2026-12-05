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

public import PaperLib.Topology.SoftTopology.Defs

/-!
# Soft Semi-Operators and Somewhat Soft Open Sets (`arXiv:2305.05376v1`)

This module develops the soft semiopen, soft semiclosed, soft semi-interior, soft semi-closure, and
somewhat soft open infrastructure underlying the soft-topology counterpart stated in the concluding
remark at the end of Section 2 of Zanyar A. Ameen, *A note on somewhat fuzzy continuity*
(`arXiv:2305.05376v1`), built directly on the canonical Shabir–Naz soft topology carrier
`_root_.SoftTopology X E` and its interior/closure operators (`τ.interior`, `τ.closure`) from
`PaperLib.Topology.SoftTopology.Defs`:

1. **Soft semiopen and soft semiclosed sets**: Chen's `SoftTopology.IsSoftSemiopen` and
   `SoftTopology.IsSoftSemiclosed` (with closure under arbitrary suprema/infima and complement
   duality `SoftTopology.isSoftSemiclosed_iff_interior_closure_le`).
2. **Soft semi-interior and soft semi-closure**: `SoftTopology.softSemiInterior` and
   `SoftTopology.softSemiClosure`, satisfying `SoftTopology.softInterior_le_softSemiInterior` and
   `SoftTopology.softSemiClosure_le_softClosure`.
3. **Somewhat soft open and semiopen sets and their equivalence**:
   `SoftTopology.IsSomewhatSoftOpen`, `SoftTopology.IsSomewhatSoftSemiopen`,
   `SoftTopology.isSoftSemiopen_iff_softClosure_eq`,
   `SoftTopology.softInterior_ne_bot_of_isSoftSemiopen`,
   `SoftTopology.isSomewhatSoftOpen_iff_isSomewhatSoftSemiopen`, and
   `SoftTopology.softInterior_ne_bot_iff_softSemiInterior_ne_bot`.

## Main declarations

- `Papers.arxiv_2305_05376.SoftTopology.IsSoftSemiopen`,
  `Papers.arxiv_2305_05376.SoftTopology.IsSoftSemiclosed`,
  `Papers.arxiv_2305_05376.SoftTopology.softSemiInterior`,
  `Papers.arxiv_2305_05376.SoftTopology.softSemiClosure`: soft semiopen/semiclosed predicates
  and semi-operators on `_root_.SoftTopology`.
- `Papers.arxiv_2305_05376.SoftTopology.IsSomewhatSoftOpen`,
  `Papers.arxiv_2305_05376.SoftTopology.IsSomewhatSoftSemiopen`: somewhat soft open and somewhat
  soft semiopen sets.
- `Papers.arxiv_2305_05376.SoftTopology.softInterior_le_softSemiInterior`,
  `Papers.arxiv_2305_05376.SoftTopology.softSemiClosure_le_softClosure`,
  `Papers.arxiv_2305_05376.SoftTopology.isSoftSemiopen_iff_softClosure_eq`,
  `Papers.arxiv_2305_05376.SoftTopology.softInterior_ne_bot_of_isSoftSemiopen`,
  `Papers.arxiv_2305_05376.SoftTopology.isSomewhatSoftOpen_iff_isSomewhatSoftSemiopen`,
  `Papers.arxiv_2305_05376.SoftTopology.softInterior_ne_bot_iff_softSemiInterior_ne_bot`:
  soft-topology counterparts of the preliminary inequalities and set-level lemmas.

## Source correspondence

All references point to
`A_note_on_somewhat_continuous_functions_Final.tex`
(`arXiv:2305.05376v1`):

- Section 2 concluding remark on soft topology (line 240, citing Ameen, Asaad, and Al-shami
  `\cite{z2}`): `SoftTopology.IsSoftSemiopen`, `SoftTopology.IsSoftSemiclosed`,
  `SoftTopology.softSemiInterior`, `SoftTopology.softSemiClosure`,
  `SoftTopology.IsSomewhatSoftOpen`, `SoftTopology.IsSomewhatSoftSemiopen`,
  `SoftTopology.softInterior_le_softSemiInterior`,
  `SoftTopology.softSemiClosure_le_softClosure`,
  `SoftTopology.isSoftSemiopen_iff_softClosure_eq`,
  `SoftTopology.softInterior_ne_bot_of_isSoftSemiopen`,
  `SoftTopology.isSomewhatSoftOpen_iff_isSomewhatSoftSemiopen`,
  `SoftTopology.softInterior_ne_bot_iff_softSemiInterior_ne_bot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_05376

namespace SoftTopology

section OperatorsAndSets

variable {X E : Type*} (τ : _root_.SoftTopology X E)

/-- A soft set `F` is soft semiopen in `τ` (Chen) if `F ≤ τ.closure (τ.interior F)`. -/
def IsSoftSemiopen (F : SoftSet X E) : Prop :=
  F ≤ τ.closure (τ.interior F)

/-- Definitional unfolding of `SoftTopology.IsSoftSemiopen`. -/
lemma isSoftSemiopen_def (F : SoftSet X E) :
    IsSoftSemiopen τ F = (F ≤ τ.closure (τ.interior F)) := by rfl

/-- Characterization of `SoftTopology.IsSoftSemiopen`. -/
@[simp, grind =]
lemma isSoftSemiopen_iff {F : SoftSet X E} :
    IsSoftSemiopen τ F ↔ F ≤ τ.closure (τ.interior F) := Iff.rfl

/-- Every soft open set is soft semiopen. -/
lemma isSoftOpen_isSoftSemiopen {F : SoftSet X E} (hF : τ.IsOpen F) :
    IsSoftSemiopen τ F := by
  rw [isSoftSemiopen_iff, τ.interior_eq_iff_isOpen.mpr hF]
  exact τ.le_closure F

/-- Arbitrary suprema of soft semiopen sets are soft semiopen. -/
lemma isSoftSemiopen_sSup {S : Set (SoftSet X E)} (hS : ∀ F ∈ S, IsSoftSemiopen τ F) :
    IsSoftSemiopen τ (sSup S) := by
  rw [isSoftSemiopen_iff]
  refine sSup_le fun F hF ↦ ((isSoftSemiopen_iff τ).mp (hS F hF)).trans ?_
  exact τ.closure_mono (τ.interior_mono (le_sSup hF))

/-- The bottom (null) soft set is soft semiopen. -/
lemma isSoftSemiopen_bot : IsSoftSemiopen τ (⊥ : SoftSet X E) :=
  isSoftOpen_isSoftSemiopen τ τ.isOpen_bot

/-- The top (absolute) soft set is soft semiopen. -/
lemma isSoftSemiopen_top : IsSoftSemiopen τ (⊤ : SoftSet X E) :=
  isSoftOpen_isSoftSemiopen τ τ.isOpen_top

/-- A soft set `F` is soft semiclosed in `τ` if its soft complement `Fᶜ` is soft semiopen. -/
def IsSoftSemiclosed (F : SoftSet X E) : Prop :=
  IsSoftSemiopen τ Fᶜ

/-- Definitional unfolding of `SoftTopology.IsSoftSemiclosed`. -/
lemma isSoftSemiclosed_def (F : SoftSet X E) :
    IsSoftSemiclosed τ F = IsSoftSemiopen τ Fᶜ := by rfl

/-- Characterization of `SoftTopology.IsSoftSemiclosed`. -/
@[simp, grind =]
lemma isSoftSemiclosed_iff {F : SoftSet X E} :
    IsSoftSemiclosed τ F ↔ IsSoftSemiopen τ Fᶜ := Iff.rfl

/-- A soft set `F` is soft semiclosed iff `τ.interior (τ.closure F) ≤ F`. -/
lemma isSoftSemiclosed_iff_interior_closure_le {F : SoftSet X E} :
    IsSoftSemiclosed τ F ↔ τ.interior (τ.closure F) ≤ F := by
  rw [isSoftSemiclosed_iff, isSoftSemiopen_iff, τ.interior_compl, τ.closure_compl,
    compl_le_compl_iff_le]

/-- Every soft closed set is soft semiclosed. -/
lemma isSoftClosed_isSoftSemiclosed {F : SoftSet X E} (hF : τ.IsClosed F) :
    IsSoftSemiclosed τ F := by
  rw [isSoftSemiclosed_iff]
  exact isSoftOpen_isSoftSemiopen τ ((τ.isOpen_compl_iff).mpr hF)

/-- Arbitrary infima of soft semiclosed sets are soft semiclosed. -/
lemma isSoftSemiclosed_sInf {S : Set (SoftSet X E)} (hS : ∀ F ∈ S, IsSoftSemiclosed τ F) :
    IsSoftSemiclosed τ (sInf S) := by
  rw [isSoftSemiclosed_iff_interior_closure_le]
  refine le_sInf fun F hF ↦ ?_
  exact (τ.interior_mono (τ.closure_mono (sInf_le hF))).trans
    ((isSoftSemiclosed_iff_interior_closure_le τ).mp (hS F hF))

/-- The soft semi-interior of `F : SoftSet X E` in `τ`, defined as the supremum of all soft
semiopen soft sets contained in `F`. -/
def softSemiInterior (F : SoftSet X E) : SoftSet X E :=
  sSup {U : SoftSet X E | U ≤ F ∧ IsSoftSemiopen τ U}

/-- Definitional unfolding of `SoftTopology.softSemiInterior`. -/
lemma softSemiInterior_def (F : SoftSet X E) :
    softSemiInterior τ F = sSup {U : SoftSet X E | U ≤ F ∧ IsSoftSemiopen τ U} := by rfl

/-- `softSemiInterior τ F` is contained in `F`. -/
lemma softSemiInterior_le (F : SoftSet X E) : softSemiInterior τ F ≤ F := by
  rw [softSemiInterior_def]
  exact sSup_le fun _ h ↦ h.1

/-- Every soft semiopen soft set contained in `F` is contained in `softSemiInterior τ F`. -/
lemma le_softSemiInterior {U F : SoftSet X E} (hUF : U ≤ F) (hU : IsSoftSemiopen τ U) :
    U ≤ softSemiInterior τ F := by
  rw [softSemiInterior_def]
  exact le_sSup ⟨hUF, hU⟩

/-- The soft semi-interior `softSemiInterior τ F` is soft semiopen. -/
lemma isSoftSemiopen_softSemiInterior (F : SoftSet X E) :
    IsSoftSemiopen τ (softSemiInterior τ F) := by
  rw [softSemiInterior_def]
  exact isSoftSemiopen_sSup τ fun _ h ↦ h.2

/-- Soft semi-interior is monotone with respect to soft inclusion. -/
lemma softSemiInterior_mono {F G : SoftSet X E} (h : F ≤ G) :
    softSemiInterior τ F ≤ softSemiInterior τ G :=
  le_softSemiInterior τ ((softSemiInterior_le τ F).trans h)
    (isSoftSemiopen_softSemiInterior τ F)

/-- The soft semi-interior of the bottom soft set is bottom. -/
@[simp]
lemma softSemiInterior_bot : softSemiInterior τ (⊥ : SoftSet X E) = ⊥ :=
  le_bot_iff.mp (softSemiInterior_le τ ⊥)

/-- The soft semi-closure of `F : SoftSet X E` in `τ`, defined as the infimum of all soft
semiclosed soft sets containing `F`. -/
def softSemiClosure (F : SoftSet X E) : SoftSet X E :=
  sInf {C : SoftSet X E | F ≤ C ∧ IsSoftSemiclosed τ C}

/-- Definitional unfolding of `SoftTopology.softSemiClosure`. -/
lemma softSemiClosure_def (F : SoftSet X E) :
    softSemiClosure τ F = sInf {C : SoftSet X E | F ≤ C ∧ IsSoftSemiclosed τ C} := by rfl

/-- Every soft set is contained in its soft semi-closure. -/
lemma le_softSemiClosure (F : SoftSet X E) : F ≤ softSemiClosure τ F := by
  rw [softSemiClosure_def]
  exact le_sInf fun _ h ↦ h.1

/-- Every soft semiclosed soft set containing `F` contains `softSemiClosure τ F`. -/
lemma softSemiClosure_le {F C : SoftSet X E} (hFC : F ≤ C) (hC : IsSoftSemiclosed τ C) :
    softSemiClosure τ F ≤ C := by
  rw [softSemiClosure_def]
  exact sInf_le ⟨hFC, hC⟩

/-- The soft semi-closure `softSemiClosure τ F` is soft semiclosed. -/
lemma isSoftSemiclosed_softSemiClosure (F : SoftSet X E) :
    IsSoftSemiclosed τ (softSemiClosure τ F) := by
  rw [softSemiClosure_def]
  exact isSoftSemiclosed_sInf τ fun _ h ↦ h.2

/-- Soft semi-closure is monotone with respect to soft inclusion. -/
lemma softSemiClosure_mono {F G : SoftSet X E} (h : F ≤ G) :
    softSemiClosure τ F ≤ softSemiClosure τ G :=
  softSemiClosure_le τ (h.trans (le_softSemiClosure τ G))
    (isSoftSemiclosed_softSemiClosure τ G)

/-- In any soft topological space `τ`, `τ.interior F ≤ softSemiInterior τ F`. -/
theorem softInterior_le_softSemiInterior (F : SoftSet X E) :
    τ.interior F ≤ softSemiInterior τ F :=
  le_softSemiInterior τ (τ.interior_le F)
    (isSoftOpen_isSoftSemiopen τ (τ.isOpen_interior F))

/-- In any soft topological space `τ`, `softSemiClosure τ F ≤ τ.closure F`. -/
theorem softSemiClosure_le_softClosure (F : SoftSet X E) :
    softSemiClosure τ F ≤ τ.closure F :=
  softSemiClosure_le τ (τ.le_closure F)
    (isSoftClosed_isSoftSemiclosed τ (τ.isClosed_closure F))

/-- A soft set `F` is somewhat soft open in `τ` if `F = ⊥` or `τ.interior F ≠ ⊥`. -/
def IsSomewhatSoftOpen (F : SoftSet X E) : Prop :=
  F = ⊥ ∨ τ.interior F ≠ ⊥

/-- Definitional unfolding of `SoftTopology.IsSomewhatSoftOpen`. -/
lemma isSomewhatSoftOpen_def (F : SoftSet X E) :
    IsSomewhatSoftOpen τ F = (F = ⊥ ∨ τ.interior F ≠ ⊥) := by rfl

/-- Characterization of `SoftTopology.IsSomewhatSoftOpen`. -/
@[simp, grind =]
lemma isSomewhatSoftOpen_iff {F : SoftSet X E} :
    IsSomewhatSoftOpen τ F ↔ F = ⊥ ∨ τ.interior F ≠ ⊥ := Iff.rfl

/-- Characterization of `SoftTopology.IsSomewhatSoftOpen` via non-null soft open subsets. -/
lemma isSomewhatSoftOpen_iff_exists_softOpen {F : SoftSet X E} :
    IsSomewhatSoftOpen τ F ↔ (F ≠ ⊥ → ∃ U : SoftSet X E, τ.IsOpen U ∧ U ≠ ⊥ ∧ U ≤ F) := by
  rw [isSomewhatSoftOpen_iff, or_iff_not_imp_left]
  refine imp_congr_right fun _ ↦ ?_
  constructor
  · intro hint
    exact ⟨τ.interior F, τ.isOpen_interior F, hint, τ.interior_le F⟩
  · rintro ⟨U, hUo, hUne, hUF⟩ hbot
    exact hUne (le_bot_iff.mp (hbot ▸ τ.interior_maximal hUF hUo))

/-- The bottom soft set is somewhat soft open. -/
lemma isSomewhatSoftOpen_bot : IsSomewhatSoftOpen τ (⊥ : SoftSet X E) :=
  Or.inl rfl

/-- A soft set `F` is somewhat soft semiopen in `τ` if `F = ⊥` or `softSemiInterior τ F ≠ ⊥`. -/
def IsSomewhatSoftSemiopen (F : SoftSet X E) : Prop :=
  F = ⊥ ∨ softSemiInterior τ F ≠ ⊥

/-- Definitional unfolding of `SoftTopology.IsSomewhatSoftSemiopen`. -/
lemma isSomewhatSoftSemiopen_def (F : SoftSet X E) :
    IsSomewhatSoftSemiopen τ F = (F = ⊥ ∨ softSemiInterior τ F ≠ ⊥) := by rfl

/-- Characterization of `SoftTopology.IsSomewhatSoftSemiopen`. -/
@[simp, grind =]
lemma isSomewhatSoftSemiopen_iff {F : SoftSet X E} :
    IsSomewhatSoftSemiopen τ F ↔ F = ⊥ ∨ softSemiInterior τ F ≠ ⊥ := Iff.rfl

/-- The bottom soft set is somewhat soft semiopen. -/
lemma isSomewhatSoftSemiopen_bot : IsSomewhatSoftSemiopen τ (⊥ : SoftSet X E) :=
  Or.inl rfl

/-- A soft set `F` is soft semiopen in `τ` iff `τ.closure F = τ.closure (τ.interior F)`. -/
theorem isSoftSemiopen_iff_softClosure_eq (F : SoftSet X E) :
    IsSoftSemiopen τ F ↔ τ.closure F = τ.closure (τ.interior F) := by
  constructor
  · intro hsemi
    refine le_antisymm ?_ (τ.closure_mono (τ.interior_le F))
    exact τ.closure_minimal ((isSoftSemiopen_iff τ).mp hsemi) (τ.isClosed_closure _)
  · intro heq
    rw [isSoftSemiopen_iff, ← heq]
    exact τ.le_closure F

/-- Every non-null soft semiopen set in `τ` has non-null soft interior. -/
theorem softInterior_ne_bot_of_isSoftSemiopen {F : SoftSet X E}
    (hF : F ≠ ⊥) (hsemi : IsSoftSemiopen τ F) : τ.interior F ≠ ⊥ := by
  intro hint
  have hcl : τ.closure F = ⊥ := by
    rw [(isSoftSemiopen_iff_softClosure_eq τ F).mp hsemi, hint, τ.closure_bot]
  exact hF (le_bot_iff.mp (hcl ▸ τ.le_closure F))

/-- A soft set `F` is somewhat soft open in `τ` if and only if it is somewhat soft semiopen. -/
theorem isSomewhatSoftOpen_iff_isSomewhatSoftSemiopen (F : SoftSet X E) :
    IsSomewhatSoftOpen τ F ↔ IsSomewhatSoftSemiopen τ F := by
  by_cases hF : F = ⊥
  · simp [hF]
  · simp only [isSomewhatSoftOpen_iff, isSomewhatSoftSemiopen_iff, hF, false_or]
    constructor
    · intro hint hsemi
      exact hint (le_bot_iff.mp (hsemi ▸ softInterior_le_softSemiInterior τ F))
    · intro hsemi
      have hex : ∃ U : SoftSet X E, (U ≤ F ∧ IsSoftSemiopen τ U) ∧ U ≠ ⊥ := by
        by_contra! hall
        apply hsemi
        rw [softSemiInterior_def]
        exact le_bot_iff.mp (sSup_le fun U hU ↦ le_of_eq (hall U hU))
      obtain ⟨U, ⟨hUF, hUsemi⟩, hUne⟩ := hex
      have hUint := softInterior_ne_bot_of_isSoftSemiopen τ hUne hUsemi
      intro hint
      exact hUint (le_bot_iff.mp (hint ▸ τ.interior_mono hUF))

/-- For every soft set `F`, `τ.interior F ≠ ⊥` if and only if `softSemiInterior τ F ≠ ⊥`. -/
theorem softInterior_ne_bot_iff_softSemiInterior_ne_bot (F : SoftSet X E) :
    τ.interior F ≠ ⊥ ↔ softSemiInterior τ F ≠ ⊥ := by
  by_cases hF : F = ⊥
  · simp [hF]
  · simpa [isSomewhatSoftOpen_iff, isSomewhatSoftSemiopen_iff, hF] using
      isSomewhatSoftOpen_iff_isSomewhatSoftSemiopen τ F

/-- Every soft semiopen set in `τ` is somewhat soft open. -/
theorem isSoftSemiopen_isSomewhatSoftOpen {F : SoftSet X E} (hF : IsSoftSemiopen τ F) :
    IsSomewhatSoftOpen τ F := by
  rw [isSomewhatSoftOpen_iff]
  by_cases hne : F = ⊥
  · exact Or.inl hne
  · exact Or.inr (softInterior_ne_bot_of_isSoftSemiopen τ hne hF)

/-- Every soft open set in `τ` is somewhat soft open. -/
theorem isSoftOpen_isSomewhatSoftOpen {F : SoftSet X E} (hF : τ.IsOpen F) :
    IsSomewhatSoftOpen τ F :=
  isSoftSemiopen_isSomewhatSoftOpen τ (isSoftOpen_isSoftSemiopen τ hF)

end OperatorsAndSets

end SoftTopology

end Papers.arxiv_2305_05376
