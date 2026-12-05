module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Gillen, Jonathan Michala,
   "Characterizing Rothe Diagrams", arXiv:2303.11392, https://arxiv.org/abs/2303.11392. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11392.Basic

/-!
# Numbering Condition, Step-Out Avoidance, and Rothe Characterization

This module formalizes Sections 2.3 and 2.4 together with the numbering/step-out characterization
of Rothe diagrams in Section 3 of Ben Gillen and Jonathan Michala, *Characterizing Rothe Diagrams*
(`arXiv:2303.11392`):

1. **Horizontal and vertical numbering** (`hLabel`, `vLabel`, `IsEnumerated`): row-by-row left-to-
   right numbering starting at `i` in row `i`, column-by-column bottom-to-top numbering starting at
   `j` in column `j`, transposition duality, strict monotonicity along rows and columns, and the
   direct counting proof that every Rothe diagram `rotheDiagram w` is enumerated.
2. **Step-out avoidance** (`IsStepOut`, `IsStepOutAvoiding`): absence of a bubble labeled `n`
   together with a strictly northeast bubble labeled `n + 1`, the `hLabel + 2 ≤ hLabel` bound for
   strictly northeast pairs of bubbles in `rotheDiagram w`, and step-out avoidance for all Rothe
   diagrams.
3. **Uniqueness and full characterization** (`unique_of_isEnumerated_of_isStepOutAvoiding`,
   `isRotheDiagram_iff_enumerated_and_stepOutAvoiding`): row-by-row induction proving that an
   enumerated, step-out avoiding bubble diagram is uniquely determined by its row-count sequence,
   yielding the characterization `IsRotheDiagram D ↔ IsEnumerated D ∧ IsStepOutAvoiding D`.
4. **Benchmark examples**: verification of numbering and step-out properties on
   `exRothe152869347`, `exD1`, and `exD2`.

## Main declarations

- `Papers.arxiv_2303_11392.hLabel`, `vLabel`, `IsEnumerated`, `hLabel_transpose`,
  `vLabel_transpose`, `isEnumerated_transpose`, `hLabel_strictMono_row`, `vLabel_strictMono_col`,
  `le_hLabel`, `le_vLabel`, `hLabel_lt_add_rowCount`, `isEnumerated_rotheDiagram`.
- `Papers.arxiv_2303_11392.IsStepOut`, `IsStepOutAvoiding`, `isStepOut_iff`,
  `isStepOutAvoiding_iff`, `isStepOut_iff_vLabel`, `add_two_le_hLabel_rotheDiagram`,
  `isStepOutAvoiding_rotheDiagram`.
- `Papers.arxiv_2303_11392.unique_of_isEnumerated_of_isStepOutAvoiding`,
  `isRotheDiagram_iff_enumerated_and_stepOutAvoiding`.
- `Papers.arxiv_2303_11392.isEnumerated_exRothe152869347`, `isEnumerated_exD1`,
  `not_isEnumerated_exD2`, `isStepOutAvoiding_exRothe152869347`, `not_isStepOutAvoiding_exD1`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.3: `hLabel`, `vLabel`, `IsEnumerated`,
  `isEnumerated_rotheDiagram`, `isEnumerated_exRothe152869347`, `isEnumerated_exD1`,
  `not_isEnumerated_exD2`.
- Section 2.4: `IsStepOut`, `IsStepOutAvoiding`,
  `isStepOutAvoiding_rotheDiagram`, `isStepOutAvoiding_exRothe152869347`,
  `not_isStepOutAvoiding_exD1`.
- Section 3: `unique_of_isEnumerated_of_isStepOutAvoiding`,
  `isRotheDiagram_iff_enumerated_and_stepOutAvoiding`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_11392

section NumberingCondition

/-- Horizontal numbering label of cell $(i, j)$ in a bubble diagram $D$: starts at $i$ for the
leftmost bubble in row $i$ and increases by $1$ for each bubble in row $i$ strictly to the left of
column $j$. -/
@[expose] def hLabel (D : BubbleDiagram) (i j : ℕ+) : ℕ :=
  (i : ℕ) + (D.filter fun p ↦ p.1 = i ∧ p.2 < j).card

/-- Vertical numbering label of cell $(i, j)$ in a bubble diagram $D$: starts at $j$ for the
bottommost bubble in column $j$ and increases by $1$ for each bubble in column $j$ strictly below
row $i$. -/
@[expose] def vLabel (D : BubbleDiagram) (i j : ℕ+) : ℕ :=
  (j : ℕ) + (D.filter fun p ↦ p.2 = j ∧ p.1 < i).card

theorem hLabel_def (D : BubbleDiagram) (i j : ℕ+) :
    hLabel D i j = (i : ℕ) + (D.filter fun p ↦ p.1 = i ∧ p.2 < j).card :=
  rfl

theorem vLabel_def (D : BubbleDiagram) (i j : ℕ+) :
    vLabel D i j = (j : ℕ) + (D.filter fun p ↦ p.2 = j ∧ p.1 < i).card :=
  rfl

/-- A bubble diagram $D$ is enumerated (satisfies the numbering condition) if its horizontal and
vertical numberings agree at every bubble $(i, j) \in D$. -/
@[expose] def IsEnumerated (D : BubbleDiagram) : Prop :=
  ∀ ⦃i j : ℕ+⦄, (i, j) ∈ D → hLabel D i j = vLabel D i j

@[simp, grind =]
theorem isEnumerated_iff {D : BubbleDiagram} :
    IsEnumerated D ↔ ∀ ⦃i j : ℕ+⦄, (i, j) ∈ D → hLabel D i j = vLabel D i j :=
  Iff.rfl

theorem isEnumerated_iff_ball {D : BubbleDiagram} :
    IsEnumerated D ↔ ∀ p ∈ D, hLabel D p.1 p.2 = vLabel D p.1 p.2 :=
  ⟨fun h ⟨_, _⟩ hij ↦ h hij, fun h _ _ hij ↦ h _ hij⟩

/-- Horizontal numbering on `transpose D` at $(j, i)$ equals vertical numbering on `D` at
$(i, j)$. -/
@[simp]
theorem hLabel_transpose (D : BubbleDiagram) (j i : ℕ+) :
    hLabel (transpose D) j i = vLabel D i j := by
  rw [hLabel_def, vLabel_def]
  congr 1
  refine Finset.card_bij (fun p _ ↦ p.swap)
    (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, mem_transpose_iff] at hp ⊢
    exact ⟨hp.1, by simpa using hp.2⟩
  · simp only [Finset.mem_filter] at hq
    exact ⟨q.swap, Finset.mem_filter.mpr
      ⟨mem_transpose_iff.mpr (by simpa using hq.1), by simpa using hq.2⟩, Prod.swap_swap q⟩

/-- Vertical numbering on `transpose D` at $(j, i)$ equals horizontal numbering on `D` at
$(i, j)$. -/
@[simp]
theorem vLabel_transpose (D : BubbleDiagram) (j i : ℕ+) :
    vLabel (transpose D) j i = hLabel D i j := by
  simpa [transpose_transpose] using (hLabel_transpose (transpose D) i j).symm

/-- Transposition preserves the numbering condition. -/
theorem isEnumerated_transpose {D : BubbleDiagram} :
    IsEnumerated (transpose D) ↔ IsEnumerated D := by
  refine ⟨fun h i j hij ↦ ?_, fun h j i hji ↦ ?_⟩
  · have h' := h (mem_transpose_mk_iff.mpr hij)
    rw [hLabel_transpose, vLabel_transpose] at h'
    exact h'.symm
  · rw [hLabel_transpose, vLabel_transpose]
    exact (h (mem_transpose_mk_iff.mp hji)).symm

theorem IsEnumerated.transpose {D : BubbleDiagram} (h : IsEnumerated D) :
    IsEnumerated (transpose D) :=
  isEnumerated_transpose.mpr h

theorem le_hLabel (D : BubbleDiagram) (i j : ℕ+) : (i : ℕ) ≤ hLabel D i j :=
  Nat.le_add_right _ _

theorem le_vLabel (D : BubbleDiagram) (i j : ℕ+) : (j : ℕ) ≤ vLabel D i j :=
  Nat.le_add_right _ _

theorem hLabel_mono_row {D : BubbleDiagram} {i j₁ j₂ : ℕ+} (hj : j₁ ≤ j₂) :
    hLabel D i j₁ ≤ hLabel D i j₂ := by
  rw [hLabel_def, hLabel_def]
  refine Nat.add_le_add_left (Finset.card_le_card fun p hp ↦ ?_) _
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, lt_of_lt_of_le hp.2.2 hj⟩

theorem vLabel_mono_col {D : BubbleDiagram} {i₁ i₂ j : ℕ+} (hi : i₁ ≤ i₂) :
    vLabel D i₁ j ≤ vLabel D i₂ j := by
  rw [← hLabel_transpose, ← hLabel_transpose]
  exact hLabel_mono_row hi

/-- Horizontal labels strictly increase moving rightward across bubbles in row $i$. -/
theorem hLabel_strictMono_row {D : BubbleDiagram} {i j₁ j₂ : ℕ+}
    (h₁ : (i, j₁) ∈ D) (hj : j₁ < j₂) : hLabel D i j₁ < hLabel D i j₂ := by
  rw [hLabel_def, hLabel_def]
  refine Nat.add_lt_add_left (Finset.card_lt_card ⟨fun p hp ↦ ?_, fun hsub ↦ ?_⟩) _
  · simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.trans hj⟩
  · have hmem : (i, j₁) ∈ D.filter fun p ↦ p.1 = i ∧ p.2 < j₁ :=
      hsub (Finset.mem_filter.mpr ⟨h₁, rfl, hj⟩)
    simp only [Finset.mem_filter] at hmem
    exact hmem.2.2.false

/-- Vertical labels strictly increase moving upward across bubbles in column $j$. -/
theorem vLabel_strictMono_col {D : BubbleDiagram} {i₁ i₂ j : ℕ+}
    (h₁ : (i₁, j) ∈ D) (hi : i₁ < i₂) : vLabel D i₁ j < vLabel D i₂ j := by
  rw [← hLabel_transpose, ← hLabel_transpose]
  exact hLabel_strictMono_row (mem_transpose_mk_iff.mpr h₁) hi

theorem card_filter_row_lt_eq_hLabel_sub (D : BubbleDiagram) (i j : ℕ+) :
    (D.filter fun p ↦ p.1 = i ∧ p.2 < j).card = hLabel D i j - i := by
  rw [hLabel_def, Nat.add_sub_cancel_left]

theorem card_filter_col_lt_eq_vLabel_sub (D : BubbleDiagram) (i j : ℕ+) :
    (D.filter fun p ↦ p.2 = j ∧ p.1 < i).card = vLabel D i j - j := by
  rw [vLabel_def, Nat.add_sub_cancel_left]

/-- Every bubble $(i, j) \in D$ receives horizontal label strictly below
$i + \mathrm{rowCount}\,D\,i$. -/
theorem hLabel_lt_add_rowCount {D : BubbleDiagram} {i j : ℕ+} (h : (i, j) ∈ D) :
    hLabel D i j < (i : ℕ) + rowCount D i := by
  rw [hLabel_def, rowCount_def]
  refine Nat.add_lt_add_left (Finset.card_lt_card ⟨fun p hp ↦ ?_, fun hsub ↦ ?_⟩) _
  · simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  · have hmem := hsub (Finset.mem_filter.mpr ⟨h, rfl⟩)
    simp only [Finset.mem_filter] at hmem
    exact hmem.2.2.false

theorem hLabel_mem_Ico_rowCount {D : BubbleDiagram} {i j : ℕ+} (h : (i, j) ∈ D) :
    hLabel D i j ∈ Finset.Ico (i : ℕ) ((i : ℕ) + rowCount D i) :=
  Finset.mem_Ico.mpr ⟨le_hLabel D i j, hLabel_lt_add_rowCount h⟩

/-- Splitting row $i$ of $D$ at column $j$ expresses `rowCount D i` in terms of `hLabel D i j - i`
and the number of bubbles strictly to the right of $(i, j)$. -/
theorem rowCount_eq_hLabel_sub_add_one_add {D : BubbleDiagram} {i j : ℕ+} (h : (i, j) ∈ D) :
    rowCount D i = (hLabel D i j - i) + 1 + (D.filter fun p ↦ p.1 = i ∧ j < p.2).card := by
  rw [rowCount_def, ← card_filter_row_lt_eq_hLabel_sub]
  have hle :
      (D.filter fun p ↦ p.1 = i ∧ p.2 ≤ j).card =
        (D.filter fun p ↦ p.1 = i ∧ p.2 < j).card + 1 := by
    rw [← Finset.card_insert_of_notMem (a := (i, j)) (by simp)]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Prod.ext_iff]
    constructor
    · rintro ⟨hpD, rfl, hpj⟩
      rcases lt_or_eq_of_le hpj with hlt | rfl
      · exact Or.inr ⟨hpD, rfl, hlt⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hpD, rfl, hlt⟩)
      · exact ⟨h, rfl, le_rfl⟩
      · exact ⟨hpD, rfl, hlt.le⟩
  rw [← hle]
  have hsplit :=
    Finset.card_filter_add_card_filter_not (s := D.filter (·.1 = i)) (p := fun p ↦ p.2 ≤ j)
  have hleft :
      (D.filter (·.1 = i)).filter (fun p ↦ p.2 ≤ j) = D.filter fun p ↦ p.1 = i ∧ p.2 ≤ j := by
    ext p; simp [and_assoc]
  have hright :
      (D.filter (·.1 = i)).filter (fun p ↦ ¬ p.2 ≤ j) = D.filter fun p ↦ p.1 = i ∧ j < p.2 := by
    ext p; simp [and_assoc, not_le]
  rw [hleft, hright] at hsplit
  exact hsplit.symm

/-- Every bubble $(i, j) \in D$ receives vertical label strictly below
$j + \mathrm{rowCount}\,(D^T)\,j$. -/
theorem vLabel_lt_add_rowCount_transpose {D : BubbleDiagram} {i j : ℕ+} (h : (i, j) ∈ D) :
    vLabel D i j < (j : ℕ) + rowCount (transpose D) j := by
  rw [← hLabel_transpose]
  exact hLabel_lt_add_rowCount (mem_transpose_mk_iff.mpr h)

/-- The empty diagram satisfies the numbering condition vacuously. -/
theorem isEnumerated_empty : IsEnumerated (∅ : BubbleDiagram) := by
  intro i j hij
  simp at hij

/-- Every Rothe diagram $\mathbb{D}(w)$ satisfies the numbering condition. -/
theorem isEnumerated_rotheDiagram (w : FinitaryPosPerm) : IsEnumerated (rotheDiagram w) := by
  intro i q hiq
  obtain ⟨hqw, hiw⟩ := mem_rotheDiagram_iff.mp hiq
  let D := rotheDiagram w
  have hrow_card :
      (D.filter fun p ↦ p.1 = i ∧ p.2 < q).card =
        ((Finset.Ico (1 : ℕ+) q).filter fun x ↦ i < w.1.symm x).card := by
    refine Finset.card_bij (fun p _ ↦ p.2)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun x hx ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hp ⊢
      have hp' := mem_rotheDiagram_iff.mp hp.1
      rw [hp.2.1] at hp'
      exact ⟨⟨bot_le, hp.2.2⟩, hp'.2⟩
    · simp only [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.1.trans hp₂.2.1.symm) h
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hx
      refine ⟨(i, x), Finset.mem_filter.mpr ⟨mem_rotheDiagram_iff.mpr ⟨?_, hx.2⟩, rfl, hx.1.2⟩, rfl⟩
      exact hx.1.2.trans hqw
  have hcol_card :
      (D.filter fun p ↦ p.2 = q ∧ p.1 < i).card =
        ((Finset.Ico (1 : ℕ+) i).filter fun a ↦ q < w.1 a).card := by
    refine Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun a ha ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hp ⊢
      have hp' := mem_rotheDiagram_iff.mp hp.1
      rw [hp.2.1] at hp'
      exact ⟨⟨bot_le, hp.2.2⟩, hp'.1⟩
    · simp only [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext h (hp₁.2.1.trans hp₂.2.1.symm)
    · simp only [Finset.mem_filter, Finset.mem_Ico] at ha
      refine ⟨(a, q), Finset.mem_filter.mpr ⟨mem_rotheDiagram_iff.mpr ⟨ha.2, ?_⟩, rfl, ha.1.2⟩, rfl⟩
      exact ha.1.2.trans hiw
  have hrow_split :=
    Finset.card_filter_add_card_filter_not
      (s := Finset.Ico (1 : ℕ+) q) (p := fun x ↦ i < w.1.symm x)
  have hcol_split :=
    Finset.card_filter_add_card_filter_not (s := Finset.Ico (1 : ℕ+) i) (p := fun a ↦ q < w.1 a)
  have hcross :
      ((Finset.Ico (1 : ℕ+) q).filter fun x ↦ ¬ i < w.1.symm x).card =
        ((Finset.Ico (1 : ℕ+) i).filter fun a ↦ ¬ q < w.1 a).card := by
    refine Finset.card_bij (fun x _ ↦ w.1.symm x)
      (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ w.1.symm.injective h) (fun a ha ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_Ico, not_lt] at hx ⊢
      have hne : w.1.symm x ≠ i := by
        intro heq
        have hxq : x = w.1 i := (Equiv.symm_apply_eq w.1).mp heq
        exact (hx.1.2.trans hqw).ne hxq
      exact ⟨⟨bot_le, lt_of_le_of_ne hx.2 hne⟩, by simpa using hx.1.2.le⟩
    · simp only [Finset.mem_filter, Finset.mem_Ico, not_lt] at ha ⊢
      have hne : w.1 a ≠ q := by
        intro heq
        have haq : a = w.1.symm q := (Equiv.eq_symm_apply w.1).mpr heq
        exact (ha.1.2.trans hiw).ne haq
      refine ⟨w.1 a, ⟨⟨bot_le, lt_of_le_of_ne ha.2 hne⟩, ?_⟩, w.1.symm_apply_apply a⟩
      simpa using ha.1.2.le
  have hq_card : (Finset.Ico (1 : ℕ+) q).card + 1 = (q : ℕ) := by
    have hqp : 1 ≤ (q : ℕ) := q.pos
    simp only [PNat.card_Ico, PNat.one_coe]
    omega
  have hi_card : (Finset.Ico (1 : ℕ+) i).card + 1 = (i : ℕ) := by
    have hip : 1 ≤ (i : ℕ) := i.pos
    simp only [PNat.card_Ico, PNat.one_coe]
    omega
  rw [hLabel_def, vLabel_def, hrow_card, hcol_card]
  omega

end NumberingCondition

section StepOutAvoidance

/-- A step-out in a bubble diagram $D$ is a pair of bubbles $(i_1, j_1), (i_2, j_2) \in D$ with
$(i_2, j_2)$ strictly northeast of $(i_1, j_1)$ ($i_1 < i_2$ and $j_1 < j_2$) such that the
horizontal label of $(i_2, j_2)$ exceeds that of $(i_1, j_1)$ by $1$. -/
@[expose] def IsStepOut (D : BubbleDiagram) (i₁ j₁ i₂ j₂ : ℕ+) : Prop :=
  (i₁, j₁) ∈ D ∧ (i₂, j₂) ∈ D ∧ i₁ < i₂ ∧ j₁ < j₂ ∧ hLabel D i₂ j₂ = hLabel D i₁ j₁ + 1

/-- A bubble diagram $D$ is step-out avoiding if it contains no step-out pair of bubbles. -/
@[expose] def IsStepOutAvoiding (D : BubbleDiagram) : Prop :=
  ∀ ⦃i₁ j₁ i₂ j₂ : ℕ+⦄, ¬ IsStepOut D i₁ j₁ i₂ j₂

theorem isStepOut_def (D : BubbleDiagram) (i₁ j₁ i₂ j₂ : ℕ+) :
    IsStepOut D i₁ j₁ i₂ j₂ ↔
      (i₁, j₁) ∈ D ∧ (i₂, j₂) ∈ D ∧ i₁ < i₂ ∧ j₁ < j₂ ∧ hLabel D i₂ j₂ = hLabel D i₁ j₁ + 1 :=
  Iff.rfl

@[simp, grind =]
theorem isStepOut_iff {D : BubbleDiagram} {i₁ j₁ i₂ j₂ : ℕ+} :
    IsStepOut D i₁ j₁ i₂ j₂ ↔
      (i₁, j₁) ∈ D ∧ (i₂, j₂) ∈ D ∧ i₁ < i₂ ∧ j₁ < j₂ ∧ hLabel D i₂ j₂ = hLabel D i₁ j₁ + 1 :=
  Iff.rfl

theorem isStepOutAvoiding_def (D : BubbleDiagram) :
    IsStepOutAvoiding D ↔ ∀ ⦃i₁ j₁ i₂ j₂ : ℕ+⦄, ¬ IsStepOut D i₁ j₁ i₂ j₂ :=
  Iff.rfl

@[simp, grind =]
theorem isStepOutAvoiding_iff {D : BubbleDiagram} :
    IsStepOutAvoiding D ↔
      ∀ ⦃i₁ j₁ i₂ j₂ : ℕ+⦄,
        (i₁, j₁) ∈ D → (i₂, j₂) ∈ D → i₁ < i₂ → j₁ < j₂ → hLabel D i₂ j₂ ≠ hLabel D i₁ j₁ + 1 := by
  refine ⟨fun h i₁ j₁ i₂ j₂ h₁ h₂ hi hj heq ↦ h ⟨h₁, h₂, hi, hj, heq⟩, ?_⟩
  rintro h i₁ j₁ i₂ j₂ ⟨h₁, h₂, hi, hj, heq⟩
  exact h h₁ h₂ hi hj heq

/-- For an enumerated diagram, step-outs may equivalently be expressed using vertical labels. -/
theorem isStepOut_iff_vLabel {D : BubbleDiagram} (hE : IsEnumerated D) {i₁ j₁ i₂ j₂ : ℕ+} :
    IsStepOut D i₁ j₁ i₂ j₂ ↔
      (i₁, j₁) ∈ D ∧ (i₂, j₂) ∈ D ∧ i₁ < i₂ ∧ j₁ < j₂ ∧ vLabel D i₂ j₂ = vLabel D i₁ j₁ + 1 := by
  rw [isStepOut_iff]
  constructor
  · rintro ⟨h₁, h₂, hi, hj, heq⟩
    refine ⟨h₁, h₂, hi, hj, ?_⟩
    rwa [← hE h₁, ← hE h₂]
  · rintro ⟨h₁, h₂, hi, hj, heq⟩
    refine ⟨h₁, h₂, hi, hj, ?_⟩
    rwa [hE h₁, hE h₂]

/-- For an enumerated diagram, step-out avoidance is invariant under transposition. -/
theorem isStepOutAvoiding_transpose_iff {D : BubbleDiagram} (hE : IsEnumerated D) :
    IsStepOutAvoiding (transpose D) ↔ IsStepOutAvoiding D := by
  have hET : IsEnumerated (transpose D) := hE.transpose
  rw [isStepOutAvoiding_def, isStepOutAvoiding_def]
  constructor
  · intro h i₁ j₁ i₂ j₂ hso
    rw [isStepOut_iff_vLabel hE] at hso
    rcases hso with ⟨h₁, h₂, hi, hj, heq⟩
    apply h (i₁ := j₁) (j₁ := i₁) (i₂ := j₂) (j₂ := i₂)
    refine ⟨mem_transpose_mk_iff.mpr h₁, mem_transpose_mk_iff.mpr h₂, hj, hi, ?_⟩
    simpa [hLabel_transpose] using heq
  · intro h j₁ i₁ j₂ i₂ hso
    rw [isStepOut_iff_vLabel hET] at hso
    rcases hso with ⟨h₁, h₂, hj, hi, heq⟩
    apply h (i₁ := i₁) (j₁ := j₁) (i₂ := i₂) (j₂ := j₂)
    refine ⟨mem_transpose_mk_iff.mp h₁, mem_transpose_mk_iff.mp h₂, hi, hj, ?_⟩
    simpa [vLabel_transpose] using heq

/-- The empty diagram is vacuously step-out avoiding. -/
theorem isStepOutAvoiding_empty : IsStepOutAvoiding (∅ : BubbleDiagram) := by
  intro i₁ j₁ i₂ j₂ h
  simp at h

/-- In any Rothe diagram $\mathbb{D}(w)$, a strictly northeast pair of bubbles has horizontal
labels separated by at least $2$. -/
theorem add_two_le_hLabel_rotheDiagram {w : FinitaryPosPerm} {i₁ q₁ i₂ q₂ : ℕ+}
    (h₁ : (i₁, q₁) ∈ rotheDiagram w) (h₂ : (i₂, q₂) ∈ rotheDiagram w)
    (hi : i₁ < i₂) (hq : q₁ < q₂) :
    hLabel (rotheDiagram w) i₁ q₁ + 2 ≤ hLabel (rotheDiagram w) i₂ q₂ := by
  let D := rotheDiagram w
  let S := (Finset.Icc (1 : ℕ+) q₁).filter fun x ↦ (i₁, x) ∈ D
  have hS_card : S.card = (D.filter fun p ↦ p.1 = i₁ ∧ p.2 < q₁).card + 1 := by
    have hsub :
        (Finset.Icc (1 : ℕ+) q₁).filter (fun x ↦ (i₁, x) ∈ D) =
          insert q₁ ((Finset.Ico (1 : ℕ+) q₁).filter fun x ↦ (i₁, x) ∈ D) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨h1x, hxq⟩, hxD⟩
        rcases lt_or_eq_of_le hxq with hlt | rfl
        · exact Or.inr ⟨⟨h1x, hlt⟩, hxD⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨⟨h1x, hlt⟩, hxD⟩)
        · exact ⟨⟨bot_le, le_rfl⟩, h₁⟩
        · exact ⟨⟨h1x, hlt.le⟩, hxD⟩
    have hnot : q₁ ∉ (Finset.Ico (1 : ℕ+) q₁).filter fun x ↦ (i₁, x) ∈ D := by
      simp
    have hbij :
        ((Finset.Ico (1 : ℕ+) q₁).filter fun x ↦ (i₁, x) ∈ D).card =
          (D.filter fun p ↦ p.1 = i₁ ∧ p.2 < q₁).card := by
      refine Finset.card_bij (fun x _ ↦ (i₁, x))
        (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2) (fun ⟨a, b⟩ hp ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_Ico] at hx
        exact Finset.mem_filter.mpr ⟨hx.2, rfl, hx.1.2⟩
      · simp only [Finset.mem_filter] at hp
        rcases hp with ⟨hpD, rfl, hb⟩
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨bot_le, hb⟩, hpD⟩, rfl⟩
    change ((Finset.Icc (1 : ℕ+) q₁).filter fun x ↦ (i₁, x) ∈ D).card = _
    rw [hsub, Finset.card_insert_of_notMem hnot, hbij]
  let S₁ := S.filter fun x ↦ i₂ < w.1.symm x
  let S₂ := S.filter fun x ↦ ¬ i₂ < w.1.symm x
  have hS_split : S.card = S₁.card + S₂.card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun x ↦ i₂ < w.1.symm x)).symm
  have hq₂w : q₂ < w.1 i₂ := (mem_rotheDiagram_iff.mp h₂).1
  have hS₁_le : S₁.card ≤ (D.filter fun p ↦ p.1 = i₂ ∧ p.2 < q₂).card := by
    refine Finset.card_le_card_of_injOn (fun x ↦ (i₂, x)) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2)
    simp only [S₁, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx
    have hxq₂ : x < q₂ := hx.1.1.2.trans_lt hq
    exact Finset.mem_filter.mpr ⟨mem_rotheDiagram_iff.mpr ⟨hxq₂.trans hq₂w, hx.2⟩, rfl, hxq₂⟩
  have hS₂_le : S₂.card ≤ (Finset.Ioo i₁ i₂).card := by
    refine Finset.card_le_card_of_injOn w.1.symm (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ w.1.symm.injective h)
    simp only [S₂, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo,
      not_lt] at hx ⊢
    have h1 := (mem_rotheDiagram_iff.mp hx.1.2).2
    have hne : w.1.symm x ≠ i₂ := by
      intro heq
      have hxw : x = w.1 i₂ := (Equiv.symm_apply_eq w.1).mp heq
      exact (hx.1.1.2.trans_lt (hq.trans hq₂w)).ne hxw
    exact ⟨h1, lt_of_le_of_ne hx.2 hne⟩
  have hIoo : (i₁ : ℕ) + (Finset.Ioo i₁ i₂).card + 1 = (i₂ : ℕ) := by
    have hii : (i₁ : ℕ) < (i₂ : ℕ) := hi
    rw [PNat.card_Ioo]
    omega
  change hLabel D i₁ q₁ + 2 ≤ hLabel D i₂ q₂
  rw [hLabel_def, hLabel_def]
  omega

/-- Every Rothe diagram $\mathbb{D}(w)$ is step-out avoiding. -/
theorem isStepOutAvoiding_rotheDiagram (w : FinitaryPosPerm) :
    IsStepOutAvoiding (rotheDiagram w) := by
  intro i₁ q₁ i₂ q₂ ⟨h₁, h₂, hi, hq, heq⟩
  have hle := add_two_le_hLabel_rotheDiagram h₁ h₂ hi hq
  omega

end StepOutAvoidance

section EnumeratedStepOutCharacterization

private def rowCols (D : BubbleDiagram) (i : ℕ+) : Finset ℕ+ :=
  (D.filter (·.1 = i)).image Prod.snd

private lemma mem_rowCols_iff {D : BubbleDiagram} {i j : ℕ+} :
    j ∈ rowCols D i ↔ (i, j) ∈ D := by
  simp only [rowCols, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨⟨a, b⟩, ⟨hpD, ha⟩, hb⟩ ↦ ha ▸ hb ▸ hpD, fun h ↦ ⟨(i, j), ⟨h, rfl⟩, rfl⟩⟩

private lemma card_rowCols (D : BubbleDiagram) (i : ℕ+) :
    (rowCols D i).card = rowCount D i := by
  rw [rowCols, rowCount_def]
  refine Finset.card_image_of_injOn fun p hp q hq h ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
  exact Prod.ext (hp.2.trans hq.2.symm) h

private lemma image_hLabel_rowCols (D : BubbleDiagram) (i : ℕ+) :
    (rowCols D i).image (hLabel D i) = Finset.Ico (i : ℕ) ((i : ℕ) + rowCount D i) := by
  refine Finset.eq_of_subset_of_card_le (fun n hn ↦ ?_) ?_
  · simp only [Finset.mem_image, mem_rowCols_iff] at hn
    obtain ⟨j, hj, rfl⟩ := hn
    exact hLabel_mem_Ico_rowCount hj
  · have hinj : Set.InjOn (hLabel D i) (rowCols D i : Set ℕ+) := by
      intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_coe, mem_rowCols_iff] at hj₁ hj₂
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exact absurd heq (hLabel_strictMono_row hj₁ hlt).ne
      · rfl
      · exact absurd heq.symm (hLabel_strictMono_row hj₂ hgt).ne
    rw [Finset.card_image_of_injOn hinj, card_rowCols, Nat.card_Ico, Nat.add_sub_cancel_left]

private lemma vLabel_eq_of_lt_iff {D₁ D₂ : BubbleDiagram} {i : ℕ+}
    (hprev : ∀ i' : ℕ+, i' < i → ∀ j : ℕ+, (i', j) ∈ D₁ ↔ (i', j) ∈ D₂) (j : ℕ+) :
    vLabel D₁ i j = vLabel D₂ i j := by
  rw [vLabel_def, vLabel_def]
  congr 2
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hpD, hp2, hp1⟩
    exact ⟨(hprev p.1 hp1 p.2).mp hpD, hp2, hp1⟩
  · rintro ⟨hpD, hp2, hp1⟩
    exact ⟨(hprev p.1 hp1 p.2).mpr hpD, hp2, hp1⟩

private lemma ne_vLabel_of_lt_mem {D : BubbleDiagram} (hE : IsEnumerated D)
    (hS : IsStepOutAvoiding D) {i j₁ j₂ : ℕ+} (h₂ : (i, j₂) ∈ D) (hj : j₁ < j₂) :
    vLabel D i j₁ ≠ vLabel D i j₂ := by
  intro heq
  let C : Finset ℕ+ := (D.filter fun p ↦ p.2 = j₁ ∧ p.1 < i).image Prod.fst
  have hC_ne : C.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hfilt : (D.filter fun p ↦ p.2 = j₁ ∧ p.1 < i) = ∅ := by
      simpa [C] using hne
    have hv1 : vLabel D i j₁ = (j₁ : ℕ) := by
      rw [vLabel_def, hfilt, Finset.card_empty, add_zero]
    have hv2 : (j₂ : ℕ) ≤ vLabel D i j₂ := le_vLabel D i j₂
    have hj_nat : (j₁ : ℕ) < (j₂ : ℕ) := hj
    omega
  let i₀ : ℕ+ := C.max' hC_ne
  have hi₀_mem : i₀ ∈ C := Finset.max'_mem C hC_ne
  have hi₀_D : (i₀, j₁) ∈ D := by
    simp only [C, Finset.mem_image, Finset.mem_filter] at hi₀_mem
    obtain ⟨⟨a, b⟩, ⟨hpD, hb, _⟩, ha⟩ := hi₀_mem
    exact ha ▸ hb ▸ hpD
  have hi₀_lt : i₀ < i := by
    simp only [C, Finset.mem_image, Finset.mem_filter] at hi₀_mem
    obtain ⟨⟨a, _⟩, ⟨_, _, hp1⟩, ha⟩ := hi₀_mem
    exact ha ▸ hp1
  have hC_sub :
      D.filter (fun p ↦ p.2 = j₁ ∧ p.1 < i) =
        insert (i₀, j₁) (D.filter fun p ↦ p.2 = j₁ ∧ p.1 < i₀) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_insert, Prod.ext_iff]
    constructor
    · rintro ⟨hpD, rfl, hp1⟩
      have hp_mem : a ∈ C := by
        simp only [C, Finset.mem_image, Finset.mem_filter]
        exact ⟨(a, b), ⟨hpD, rfl, hp1⟩, rfl⟩
      have hle : a ≤ i₀ := Finset.le_max' C a hp_mem
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact Or.inr ⟨hpD, rfl, hlt⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hpD, rfl, hlt⟩)
      · exact ⟨hi₀_D, rfl, hi₀_lt⟩
      · exact ⟨hpD, rfl, hlt.trans hi₀_lt⟩
  have hnot_mem : (i₀, j₁) ∉ D.filter fun p ↦ p.2 = j₁ ∧ p.1 < i₀ := by
    simp
  have hv_succ : vLabel D i j₁ = vLabel D i₀ j₁ + 1 := by
    rw [vLabel_def, vLabel_def, hC_sub, Finset.card_insert_of_notMem hnot_mem]
    omega
  have hso : IsStepOut D i₀ j₁ i j₂ := by
    refine ⟨hi₀_D, h₂, hi₀_lt, hj, ?_⟩
    rw [hE hi₀_D, hE h₂, ← heq, hv_succ]
  exact hS hso

/-- Uniqueness for enumerated, step-out avoiding diagrams with a given row-count sequence. -/
theorem unique_of_isEnumerated_of_isStepOutAvoiding {D₁ D₂ : BubbleDiagram}
    (hE₁ : IsEnumerated D₁) (hS₁ : IsStepOutAvoiding D₁)
    (hE₂ : IsEnumerated D₂) (hS₂ : IsStepOutAvoiding D₂)
    (hrow : rowCountFinsupp D₁ = rowCountFinsupp D₂) : D₁ = D₂ := by
  have hrow_eq : ∀ i : ℕ+, rowCount D₁ i = rowCount D₂ i := fun i ↦ by
    have h := DFunLike.congr_fun hrow i.natPred
    simpa [rowCountFinsupp_apply] using h
  have hcell : ∀ n : ℕ, ∀ i : ℕ+, (i : ℕ) = n → ∀ j : ℕ+, (i, j) ∈ D₁ ↔ (i, j) ∈ D₂ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi j
      subst hi
      have hprev : ∀ i' : ℕ+, i' < i → ∀ j' : ℕ+, (i', j') ∈ D₁ ↔ (i', j') ∈ D₂ :=
        fun i' hi' j' ↦ ih (i' : ℕ) hi' i' rfl j'
      have hv_eq : ∀ j' : ℕ+, vLabel D₁ i j' = vLabel D₂ i j' :=
        vLabel_eq_of_lt_iff hprev
      have him_eq :
          (rowCols D₁ i).image (hLabel D₁ i) = (rowCols D₂ i).image (hLabel D₂ i) := by
        rw [image_hLabel_rowCols, image_hLabel_rowCols, hrow_eq i]
      constructor
      · intro h1
        have hmem1 : hLabel D₁ i j ∈ (rowCols D₁ i).image (hLabel D₁ i) :=
          Finset.mem_image_of_mem _ (mem_rowCols_iff.mpr h1)
        rw [him_eq] at hmem1
        obtain ⟨j₂, hj₂, hlab⟩ := Finset.mem_image.mp hmem1
        rw [mem_rowCols_iff] at hj₂
        have hv12 : vLabel D₁ i j = vLabel D₂ i j₂ := by
          rw [← hE₁ h1, ← hE₂ hj₂, hlab]
        rcases lt_trichotomy j j₂ with hlt | rfl | hgt
        · exfalso
          exact ne_vLabel_of_lt_mem hE₂ hS₂ hj₂ hlt ((hv_eq j).symm.trans hv12)
        · exact hj₂
        · exfalso
          exact ne_vLabel_of_lt_mem hE₁ hS₁ h1 hgt ((hv_eq j₂).trans hv12.symm)
      · intro h2
        have hmem2 : hLabel D₂ i j ∈ (rowCols D₂ i).image (hLabel D₂ i) :=
          Finset.mem_image_of_mem _ (mem_rowCols_iff.mpr h2)
        rw [← him_eq] at hmem2
        obtain ⟨j₁, hj₁, hlab⟩ := Finset.mem_image.mp hmem2
        rw [mem_rowCols_iff] at hj₁
        have hv21 : vLabel D₂ i j = vLabel D₁ i j₁ := by
          rw [← hE₂ h2, ← hE₁ hj₁, hlab]
        rcases lt_trichotomy j j₁ with hlt | rfl | hgt
        · exfalso
          exact ne_vLabel_of_lt_mem hE₁ hS₁ hj₁ hlt ((hv_eq j).trans hv21)
        · exact hj₁
        · exfalso
          exact ne_vLabel_of_lt_mem hE₂ hS₂ h2 hgt ((hv_eq j₁).symm.trans hv21.symm)
  ext ⟨i, j⟩
  exact hcell (i : ℕ) i rfl j

/-- A finite bubble diagram is a Rothe diagram if and only if it satisfies the numbering condition
and is step-out avoiding. -/
theorem isRotheDiagram_iff_enumerated_and_stepOutAvoiding (D : BubbleDiagram) :
    IsRotheDiagram D ↔ IsEnumerated D ∧ IsStepOutAvoiding D := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨isEnumerated_rotheDiagram w, isStepOutAvoiding_rotheDiagram w⟩
  · rintro ⟨hE, hS⟩
    obtain ⟨R, ⟨hR_rothe, hR_row⟩, _⟩ :=
      existsUnique_rotheDiagram_of_rowCount (rowCountFinsupp D)
    obtain ⟨w, rfl⟩ := hR_rothe
    have hEq : D = rotheDiagram w :=
      unique_of_isEnumerated_of_isStepOutAvoiding hE hS
        (isEnumerated_rotheDiagram w) (isStepOutAvoiding_rotheDiagram w) hR_row.symm
    exact ⟨w, hEq⟩

end EnumeratedStepOutCharacterization

section NumberingAndStepOutExamples

/-- The 12-bubble Rothe diagram $\mathbb{D}(152869347)$ is enumerated. -/
theorem isEnumerated_exRothe152869347 : IsEnumerated exRothe152869347 :=
  rotheDiagram_perm152869347 ▸ isEnumerated_rotheDiagram perm152869347

/-- The non-Rothe diagram $D_1 = \{(1, 1), (2, 2)\}$ satisfies the numbering condition. -/
theorem isEnumerated_exD1 : IsEnumerated exD1 :=
  isEnumerated_iff_ball.mpr (by decide)

/-- The non-Rothe diagram $D_2 = \{(1, 2), (2, 1)\}$ fails the numbering condition. -/
theorem not_isEnumerated_exD2 : ¬ IsEnumerated exD2 := by
  intro h
  have h12 := h (by decide : (1, 2) ∈ exD2)
  exact absurd h12 (by decide)

/-- The 12-bubble Rothe diagram $\mathbb{D}(152869347)$ is step-out avoiding. -/
theorem isStepOutAvoiding_exRothe152869347 : IsStepOutAvoiding exRothe152869347 :=
  rotheDiagram_perm152869347 ▸ isStepOutAvoiding_rotheDiagram perm152869347

/-- The diagram $D_1 = \{(1, 1), (2, 2)\}$ fails step-out avoidance because $(1, 1)$ has label $1$
and $(2, 2)$ has label $2$. -/
theorem not_isStepOutAvoiding_exD1 : ¬ IsStepOutAvoiding exD1 := by
  intro h
  exact h (i₁ := 1) (j₁ := 1) (i₂ := 2) (j₂ := 2) (isStepOut_iff.mpr (by decide))

end NumberingAndStepOutExamples

end Papers.arxiv_2303_11392
