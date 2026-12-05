module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Kuklinski, Nick Vogel, "Blind Number
   Sequencing", arXiv:2311.16084, https://arxiv.org/abs/2311.16084. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_16084/README.md.
-/

public import Papers.arxiv_2311_16084.BlindGame
public import Papers.arxiv_2311_16084.EqualSpacing
public import Papers.arxiv_2311_16084.RepeatedGames
public import Papers.arxiv_2311_16084.GridModel

/-!
# Blind Number Sequencing: Online Grid Game and Row-Major Reduction

Formalizes the online `n × n` blind grid sequencing game (`GridStrategy`, `gridPlayPrefix`,
`gridSequenceWin`, `gridWinProb`), measurability of grid winning events, and the row-major
embedding from `n²`-element 1D sequences to `n × n` grids (`rowMajorCell`, `rowMajorIdx`,
`rowMajorGridStrategy`, `winProb_le_gridWinProb`) from Kuklinski and Vogel, *Blind Number
Sequencing* (`arXiv:2311.16084`).

## Main declarations

- `Papers.arxiv_2311_16084.GridStrategy`, `Papers.arxiv_2311_16084.gridPlayPrefix`,
  `Papers.arxiv_2311_16084.gridSequenceWin`,
  `Papers.arxiv_2311_16084.measurableSet_gridSequenceWin`,
  `Papers.arxiv_2311_16084.gridWinProb`: online `n × n` grid game and win probability.
- `Papers.arxiv_2311_16084.rowMajorCell`, `Papers.arxiv_2311_16084.rowMajorIdx`,
  `Papers.arxiv_2311_16084.rowMajorGridStrategy`,
  `Papers.arxiv_2311_16084.blindSequenceWin_imp_gridSequenceWin`,
  `Papers.arxiv_2311_16084.winProb_le_gridWinProb`: row-major simulation and dominance.

## Source correspondence

- `main.tex` (Section 6, line 217).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open TauCeti.Probability (uniformMeasure uniformMeasure_apply)

namespace Papers.arxiv_2311_16084

/-! ### Online `n × n` Grid Game -/

/-- An online strategy for the `n × n` blind grid sequencing game selects a cell `(i, j)` at
each turn `t < n * n` as a jointly Borel measurable function of the history and current draw. -/
structure GridStrategy (n : ℕ) where
  /-- Cell choice at turn `t < n * n` given previous draws and the current draw. -/
  choose : (t : ℕ) → t < n * n → (Fin t → ℝ) → ℝ → Fin n × Fin n
  /-- Joint Borel measurability of the cell choice at every turn `t < n * n`. -/
  measurable_choose :
    ∀ (t : ℕ) (ht : t < n * n), Measurable (fun p : (Fin t → ℝ) × ℝ ↦ choose t ht p.1 p.2)

/-- Single turn transition of the online `n × n` grid game. -/
def gridPlayStep {n : ℕ} (g : GridState n) (c : Fin n × Fin n) (y : ℝ) :
    Option (GridState n) :=
  let _ := Classical.propDecidable
  if h : CanInsertGrid g c.1 c.2 y then some (insertGrid g c.1 c.2 y h) else none

theorem gridPlayStep_eq_some_of_canInsert {n : ℕ} {g : GridState n} {c : Fin n × Fin n}
    {y : ℝ} (h : CanInsertGrid g c.1 c.2 y) :
    gridPlayStep g c y = some (insertGrid g c.1 c.2 y h) := by
  classical
  dsimp only [gridPlayStep]; exact dite_eq_left h

theorem gridPlayStep_eq_some_iff {n : ℕ} {g : GridState n} {c : Fin n × Fin n} {y : ℝ}
    {g' : GridState n} :
    gridPlayStep g c y = some g' ↔
      ∃ h : CanInsertGrid g c.1 c.2 y, g' = insertGrid g c.1 c.2 y h := by
  classical
  dsimp only [gridPlayStep]; split_ifs with h
  · exact ⟨fun hs ↦ ⟨h, (Option.some.inj hs).symm⟩, fun ⟨_, hg⟩ ↦ congrArg some hg.symm⟩
  · exact ⟨fun hs ↦ by simp at hs, fun ⟨h', _⟩ ↦ absurd h' h⟩

theorem gridPlayStep_eq_none_iff {n : ℕ} {g : GridState n} {c : Fin n × Fin n} {y : ℝ} :
    gridPlayStep g c y = none ↔ ¬ CanInsertGrid g c.1 c.2 y := by
  classical
  dsimp only [gridPlayStep]; split_ifs with h
  · exact iff_of_false (by simp) (not_not.2 h)
  · exact iff_of_true rfl h

/-- Prefix execution of strategy `γ` on a sequence `x : Fin (n * n) → ℝ` over `t` turns. -/
def gridPlayPrefix (n : ℕ) (γ : GridStrategy n) (x : Fin (n * n) → ℝ) :
    ℕ → Option (GridState n)
  | 0 => some (emptyGridState n)
  | t + 1 =>
    if ht : t < n * n then
      (gridPlayPrefix n γ x t).bind fun g ↦
        let h : Fin t → ℝ := fun i ↦ x ⟨i.1, lt_trans i.isLt ht⟩
        gridPlayStep g (γ.choose t ht h (x ⟨t, ht⟩)) (x ⟨t, ht⟩)
    else none

@[simp] theorem gridPlayPrefix_zero (n : ℕ) (γ : GridStrategy n) (x : Fin (n * n) → ℝ) :
    gridPlayPrefix n γ x 0 = some (emptyGridState n) := by rfl

theorem gridPlayPrefix_succ (n : ℕ) (γ : GridStrategy n) (x : Fin (n * n) → ℝ)
    {t : ℕ} (ht : t < n * n) :
    gridPlayPrefix n γ x (t + 1) =
      (gridPlayPrefix n γ x t).bind fun g ↦
        let h : Fin t → ℝ := fun i ↦ x ⟨i.1, lt_trans i.isLt ht⟩
        gridPlayStep g (γ.choose t ht h (x ⟨t, ht⟩)) (x ⟨t, ht⟩) := by
  rw [gridPlayPrefix]; simp [ht]

/-- Winning predicate for the `n × n` grid game under strategy `γ` on input `x`. -/
def gridSequenceWin (n : ℕ) (γ : GridStrategy n) (x : Fin (n * n) → ℝ) : Prop :=
  (gridPlayPrefix n γ x (n * n)).isSome

theorem gridSequenceWin_def (n : ℕ) (γ : GridStrategy n) (x : Fin (n * n) → ℝ) :
    gridSequenceWin n γ x = (gridPlayPrefix n γ x (n * n)).isSome := by rfl

@[simp] theorem gridSequenceWin_zero (γ : GridStrategy 0) (x : Fin (0 * 0) → ℝ) :
    gridSequenceWin 0 γ x := by
  simp [gridSequenceWin_def]

@[simp] theorem gridSequenceWin_one_iff (γ : GridStrategy 1) (x : Fin (1 * 1) → ℝ) :
    gridSequenceWin 1 γ x ↔ x 0 ∈ Ioo (0 : ℝ) 1 := by
  rw [gridSequenceWin_def, gridPlayPrefix_succ 1 γ x (by decide : 0 < 1 * 1),
    gridPlayPrefix_zero, Option.bind_some]
  change (gridPlayStep (emptyGridState 1)
    (γ.choose 0 (by decide) (fun i ↦ x ⟨i.1, Fin.elim0 i⟩) (x 0)) (x 0)).isSome = true ↔
    x 0 ∈ Ioo (0 : ℝ) 1
  cases hstep : gridPlayStep (emptyGridState 1)
      (γ.choose 0 (by decide) (fun i ↦ x ⟨i.1, Fin.elim0 i⟩) (x 0)) (x 0) with
  | none =>
    rw [gridPlayStep_eq_none_iff, canInsertGrid_iff] at hstep
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact fun hx0 ↦ hstep ⟨emptyGridState_entries 1 _ _, hx0,
      fun _ _ _ _ _ hy ↦ by simp at hy, fun _ _ _ _ _ hy ↦ by simp at hy⟩
  | some g =>
    obtain ⟨hcan, _⟩ := gridPlayStep_eq_some_iff.1 hstep
    exact iff_of_true rfl ((canInsertGrid_iff _ _ _ _).1 hcan).2.1

/-! ### Measurability of `gridSequenceWin` -/

private lemma measurable_apply_countable {X β ι : Type*} [MeasurableSpace X]
    [MeasurableSpace β] [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {k : X → ι} (hk : Measurable k) {g : ι → X → β} (hg : ∀ i, Measurable (g i)) :
    Measurable fun x ↦ g (k x) x := fun S hS ↦ by
  rw [show (fun x ↦ g (k x) x) ⁻¹' S = ⋃ i : ι, (k ⁻¹' {i} ∩ g i ⁻¹' S) by ext x; simp]
  exact MeasurableSet.iUnion fun i ↦ (hk (measurableSet_singleton i)).inter (hg i hS)

private def rawCanInsertGrid {n : ℕ} (e : Fin n → Fin n → Option ℝ) (c : Fin n × Fin n)
    (y : ℝ) : Prop :=
  e c.1 c.2 = none ∧ y ∈ Ioo (0 : ℝ) 1 ∧
    (∀ i₁ j₁ : Fin n, ∀ z : ℝ, i₁ ≤ c.1 → j₁ ≤ c.2 → e i₁ j₁ = some z → z < y) ∧
    (∀ i₂ j₂ : Fin n, ∀ z : ℝ, c.1 ≤ i₂ → c.2 ≤ j₂ → e i₂ j₂ = some z → y < z)

private lemma rawCanInsertGrid_iff_canInsert {n : ℕ} (g : GridState n) (c : Fin n × Fin n)
    (y : ℝ) : rawCanInsertGrid g.entries c y ↔ CanInsertGrid g c.1 c.2 y := by
  rw [canInsertGrid_iff]; rfl

private lemma measurableSet_rawCanInsertGrid {n : ℕ} (c : Fin n × Fin n) :
    MeasurableSet {p : (Fin n → Fin n → Option ℝ) × ℝ | rawCanInsertGrid p.1 c p.2} := by
  have hcell : ∀ i j : Fin n, Measurable fun p : (Fin n → Fin n → Option ℝ) × ℝ ↦ p.1 i j :=
    fun i j ↦ (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
  have hval : ∀ i j : Fin n,
      Measurable fun p : (Fin n → Fin n → Option ℝ) × ℝ ↦ (p.1 i j).elim (0 : ℝ) id :=
    fun i j ↦ (Option.measurable_elim 0 measurable_id).comp (hcell i j)
  have hnone : ∀ i j : Fin n,
      MeasurableSet {p : (Fin n → Fin n → Option ℝ) × ℝ | p.1 i j = none} :=
    fun i j ↦ Option.measurableSet_none.preimage (hcell i j)
  have hEq : {p : (Fin n → Fin n → Option ℝ) × ℝ | rawCanInsertGrid p.1 c p.2} =
      {p : (Fin n → Fin n → Option ℝ) × ℝ | p.1 c.1 c.2 = none} ∩
      (Prod.snd ⁻¹' Ioo (0 : ℝ) 1) ∩
      (⋂ i₁ : Fin n, ⋂ j₁ : Fin n, if i₁ ≤ c.1 ∧ j₁ ≤ c.2 then
        {p : (Fin n → Fin n → Option ℝ) × ℝ | p.1 i₁ j₁ = none} ∪
          {p : (Fin n → Fin n → Option ℝ) × ℝ | (p.1 i₁ j₁).elim (0 : ℝ) id < p.2}
        else Set.univ) ∩
      (⋂ i₂ : Fin n, ⋂ j₂ : Fin n, if c.1 ≤ i₂ ∧ c.2 ≤ j₂ then
        {p : (Fin n → Fin n → Option ℝ) × ℝ | p.1 i₂ j₂ = none} ∪
          {p : (Fin n → Fin n → Option ℝ) × ℝ | p.2 < (p.1 i₂ j₂).elim (0 : ℝ) id}
        else Set.univ) := by
    ext ⟨e, y⟩
    simp only [mem_ofPred_eq, rawCanInsertGrid, mem_inter_iff, mem_preimage, mem_Ioo, mem_iInter]
    refine ⟨fun ⟨hc, hy, hlo, hhi⟩ ↦ ⟨⟨⟨hc, hy⟩, fun i₁ j₁ ↦ ?_⟩, fun i₂ j₂ ↦ ?_⟩,
        fun ⟨⟨⟨hc, hy⟩, hlo⟩, hhi⟩ ↦ ⟨hc, hy, fun i₁ j₁ z hi hj hz ↦ ?_,
          fun i₂ j₂ z hi hj hz ↦ ?_⟩⟩
    · split_ifs with h <;> simp only [mem_union, mem_ofPred_eq, mem_univ]
      cases ho : e i₁ j₁ with
      | none => exact Or.inl rfl | some z => exact Or.inr (by simpa using hlo _ _ z h.1 h.2 ho)
    · split_ifs with h <;> simp only [mem_union, mem_ofPred_eq, mem_univ]
      cases ho : e i₂ j₂ with
      | none => exact Or.inl rfl | some z => exact Or.inr (by simpa using hhi _ _ z h.1 h.2 ho)
    · have h1 := hlo i₁ j₁
      simp only [hi, hj, and_self, ↓reduceIte, mem_union, mem_ofPred_eq, hz] at h1
      exact h1.resolve_left (by simp)
    · have h2 := hhi i₂ j₂
      simp only [hi, hj, and_self, ↓reduceIte, mem_union, mem_ofPred_eq, hz] at h2
      exact h2.resolve_left (by simp)
  rw [hEq]
  refine (((hnone c.1 c.2).inter (measurableSet_Ioo.preimage measurable_snd)).inter
    (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ ?_)).inter
    (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ ?_) <;> split_ifs <;> first
      | exact MeasurableSet.univ
      | exact (hnone _ _).union (measurableSet_lt (hval _ _) measurable_snd)
      | exact (hnone _ _).union (measurableSet_lt measurable_snd (hval _ _))

private def rawGridStep {n : ℕ} (e : Fin n → Fin n → Option ℝ) (c : Fin n × Fin n)
    (y : ℝ) : Option (Fin n → Fin n → Option ℝ) :=
  let _ := Classical.propDecidable
  if rawCanInsertGrid e c y then
    some (fun a b ↦ if a = c.1 ∧ b = c.2 then some y else e a b)
  else none

private lemma measurable_rawGridStep {n : ℕ} :
    Measurable fun p : (Fin n → Fin n → Option ℝ) × (Fin n × Fin n) × ℝ ↦
      rawGridStep p.1 p.2.1 p.2.2 := by
  classical
  have hk : Measurable fun p : (Fin n → Fin n → Option ℝ) × (Fin n × Fin n) × ℝ ↦ p.2.1 :=
    measurable_fst.comp measurable_snd
  refine measurable_apply_countable (β := Option (Fin n → Fin n → Option ℝ)) hk
    (g := fun c p ↦ rawGridStep p.1 c p.2.2) fun c ↦ ?_
  have hproj : Measurable fun p : (Fin n → Fin n → Option ℝ) × (Fin n × Fin n) × ℝ ↦
      (p.1, p.2.2) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  refine Measurable.ite ((measurableSet_rawCanInsertGrid c).preimage hproj)
    (Option.measurable_some.comp (measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦ ?_))
    measurable_const
  by_cases hab : a = c.1 ∧ b = c.2
  · simp only [hab, and_self, ↓reduceIte]
    exact Option.measurable_some.comp (measurable_snd.comp measurable_snd)
  · simp only [hab, ↓reduceIte]
    exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp measurable_fst)

private lemma rawGridStep_eq_gridPlayStep {n : ℕ} (g : GridState n) (c : Fin n × Fin n)
    (y : ℝ) : rawGridStep g.entries c y = (gridPlayStep g c y).map GridState.entries := by
  classical
  cases hstep : gridPlayStep g c y with
  | none =>
    rw [gridPlayStep_eq_none_iff, ← rawCanInsertGrid_iff_canInsert] at hstep
    simp [rawGridStep, hstep]
  | some g' =>
    obtain ⟨hcan, rfl⟩ := gridPlayStep_eq_some_iff.1 hstep
    have hraw : rawCanInsertGrid g.entries c y := (rawCanInsertGrid_iff_canInsert g c y).2 hcan
    simp only [rawGridStep, hraw, ↓reduceIte, Option.map_some, Option.some.injEq]
    funext a b; simp [insertGrid_entries]

private lemma measurable_gridPlayPrefix_entries (n : ℕ) (γ : GridStrategy n) (t : ℕ) :
    Measurable fun x : Fin (n * n) → ℝ ↦ (gridPlayPrefix n γ x t).map GridState.entries := by
  induction t with
  | zero => simp [gridPlayPrefix_zero, measurable_const]
  | succ t ih =>
    by_cases ht : t < n * n
    · let idx : Fin (n * n) := ⟨t, ht⟩
      have harg : Measurable fun x : Fin (n * n) → ℝ ↦
          ((fun i : Fin t ↦ x ⟨i.1, lt_trans i.isLt ht⟩), x idx) :=
        (measurable_pi_iff.2 fun i ↦ measurable_pi_apply
          (⟨i.1, lt_trans i.isLt ht⟩ : Fin (n * n))).prodMk (measurable_pi_apply idx)
      have hEq : (fun x : Fin (n * n) → ℝ ↦
          (gridPlayPrefix n γ x (t + 1)).map GridState.entries) = fun x ↦
            if (gridPlayPrefix n γ x t).map GridState.entries = none then none else
              rawGridStep (((gridPlayPrefix n γ x t).map GridState.entries).elim
                (fun _ _ ↦ none) id) (γ.choose t ht (fun i ↦ x ⟨i.1, lt_trans i.isLt ht⟩)
                  (x idx)) (x idx) := by
        funext x; rw [gridPlayPrefix_succ n γ x ht]
        cases gridPlayPrefix n γ x t with
        | none => rfl | some g => simp [rawGridStep_eq_gridPlayStep, idx]
      rw [hEq]
      exact Measurable.ite (ih Option.measurableSet_none) measurable_const
        (measurable_rawGridStep.comp (((Option.measurable_elim (fun _ _ ↦ none) measurable_id).comp
          ih).prodMk (((γ.measurable_choose t ht).comp harg).prodMk (measurable_pi_apply idx))))
    · rw [show (fun x : Fin (n * n) → ℝ ↦ (gridPlayPrefix n γ x (t + 1)).map GridState.entries) =
        fun _ ↦ none from funext fun x ↦ by simp [gridPlayPrefix, ht]]
      exact measurable_const

/-- For every `n` and measurable `GridStrategy n`, `{x | gridSequenceWin n γ x}` is Borel
measurable in `Fin (n * n) → ℝ`. -/
theorem measurableSet_gridSequenceWin (n : ℕ) (γ : GridStrategy n) :
    MeasurableSet {x : Fin (n * n) → ℝ | gridSequenceWin n γ x} :=
  (Option.measurableSet_none.compl.preimage
    (measurable_gridPlayPrefix_entries n γ (n * n))).congr
    (by ext x; cases h : gridPlayPrefix n γ x (n * n) <;> simp [gridSequenceWin_def, h])

/-- Win probability of the `n × n` blind grid game under strategy `γ`. -/
def gridWinProb (n : ℕ) (γ : GridStrategy n) : ℝ :=
  (uniformPiMeasure (n * n)).real {x : Fin (n * n) → ℝ | gridSequenceWin n γ x}

theorem gridWinProb_def (n : ℕ) (γ : GridStrategy n) :
    gridWinProb n γ =
      (uniformPiMeasure (n * n)).real {x : Fin (n * n) → ℝ | gridSequenceWin n γ x} := by rfl

theorem gridWinProb_nonneg (n : ℕ) (γ : GridStrategy n) : 0 ≤ gridWinProb n γ :=
  measureReal_nonneg

theorem gridWinProb_le_one (n : ℕ) (γ : GridStrategy n) : gridWinProb n γ ≤ 1 :=
  measureReal_le_one

@[simp] theorem gridWinProb_zero (γ : GridStrategy 0) : gridWinProb 0 γ = 1 := by
  rw [gridWinProb_def]; simp [measureReal_def]

@[simp] theorem gridWinProb_one (γ : GridStrategy 1) : gridWinProb 1 γ = 1 := by
  rw [gridWinProb_def, show {x : Fin (1 * 1) → ℝ | gridSequenceWin 1 γ x} =
      Set.univ.pi (fun _ : Fin (1 * 1) ↦ Ioo (0 : ℝ) 1) by
    ext x; simp only [mem_ofPred_eq, gridSequenceWin_one_iff, mem_univ_pi]
    exact ⟨fun hx i ↦ Fin.eq_zero i ▸ hx, fun h ↦ h 0⟩, measureReal_def, uniformPiMeasure_pi]
  have hIoo : uniformMeasure 0 1 (Ioo (0 : ℝ) 1) = 1 := by
    rw [uniformMeasure_apply, inter_eq_left.2 Ioo_subset_Ioc_self, Real.volume_Ioo]; norm_num
  simp [hIoo]

/-! ### Row-Major Reduction from `n²`-Challenge to `n × n` Grid -/

/-- Row-major grid coordinates `(k / n, k % n)` for linear index `k : Fin (n * n)`. -/
def rowMajorCell {n : ℕ} (k : Fin (n * n)) : Fin n × Fin n :=
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_lt_zero _ k.isLt)
  (⟨(k : ℕ) / n, Nat.div_lt_of_lt_mul k.isLt⟩, ⟨(k : ℕ) % n, Nat.mod_lt (k : ℕ) hn⟩)

/-- Linear row-major index `i * n + j` for grid cell `(i, j) : Fin n × Fin n`. -/
def rowMajorIdx {n : ℕ} (c : Fin n × Fin n) : Fin (n * n) :=
  ⟨(c.1 : ℕ) * n + (c.2 : ℕ), by
    calc (c.1 : ℕ) * n + (c.2 : ℕ)
      _ < (c.1 : ℕ) * n + n := Nat.add_lt_add_left c.2.isLt _
      _ = ((c.1 : ℕ) + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n c.1.isLt⟩

@[simp] theorem rowMajorIdx_rowMajorCell {n : ℕ} (k : Fin (n * n)) :
    rowMajorIdx (rowMajorCell k) = k := by
  refine Fin.ext ?_; dsimp only [rowMajorIdx, rowMajorCell]
  rw [mul_comm, Nat.div_add_mod]

@[simp] theorem rowMajorCell_rowMajorIdx {n : ℕ} (c : Fin n × Fin n) :
    rowMajorCell (rowMajorIdx c) = c := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 c.1)
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only [rowMajorCell, rowMajorIdx]
  · rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt c.2.isLt, add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2.isLt]

/-- First coordinate value of `rowMajorCell k` as `k / n`. -/
theorem rowMajorCell_fst_val {n : ℕ} (k : Fin (n * n)) :
    ((rowMajorCell k).1 : ℕ) = (k : ℕ) / n := by rfl

/-- Second coordinate value of `rowMajorCell k` as `k % n`. -/
theorem rowMajorCell_snd_val {n : ℕ} (k : Fin (n * n)) :
    ((rowMajorCell k).2 : ℕ) = (k : ℕ) % n := by rfl

/-- Linear value of `rowMajorIdx (i, j)` as `i * n + j`. -/
theorem rowMajorIdx_val {n : ℕ} (c : Fin n × Fin n) :
    (rowMajorIdx c : ℕ) = (c.1 : ℕ) * n + (c.2 : ℕ) := by rfl

/-- Equivalence between `Fin (n * n)` and `Fin n × Fin n` via row-major indexing. -/
def rowMajorEquiv (n : ℕ) : Fin (n * n) ≃ Fin n × Fin n where
  toFun := rowMajorCell
  invFun := rowMajorIdx
  left_inv := rowMajorIdx_rowMajorCell
  right_inv := rowMajorCell_rowMajorIdx

theorem rowMajorIdx_lt_of_le {n : ℕ} {c₁ c₂ : Fin n × Fin n}
    (h1 : c₁.1 ≤ c₂.1) (h2 : c₁.2 ≤ c₂.2) (hne : c₁ ≠ c₂) :
    rowMajorIdx c₁ < rowMajorIdx c₂ := by
  rw [Fin.lt_def]; dsimp only [rowMajorIdx]
  rcases eq_or_lt_of_le h1 with h1eq | h1lt
  · have h2lt : c₁.2 < c₂.2 := lt_of_le_of_ne h2 fun h2eq ↦ hne (Prod.ext h1eq h2eq)
    rw [h1eq]; exact Nat.add_lt_add_left h2lt _
  · calc (c₁.1 : ℕ) * n + (c₁.2 : ℕ)
      _ < (c₁.1 : ℕ) * n + n := Nat.add_lt_add_left c₁.2.isLt _
      _ = ((c₁.1 : ℕ) + 1) * n := by ring
      _ ≤ (c₂.1 : ℕ) * n := Nat.mul_le_mul_right n h1lt
      _ ≤ (c₂.1 : ℕ) * n + (c₂.2 : ℕ) := Nat.le_add_right _ _

/-- Bound ensuring the slot selected by `σ` inside bin `i` fits in `Fin m`. -/
theorem chooseSlot1D_lt_m (σ : BlindStrategy) {m : ℕ} (v : PartialState m)
    (i : Fin (placedCount v + 1)) (hi : 0 < binSizes v i) (u : ℝ) :
    binLoIdx v i + (σ.slot (binSizes v i - 1) u : ℕ) < m :=
  (Nat.add_lt_add_left (lt_of_lt_of_eq (σ.slot (binSizes v i - 1) u).isLt
    (Nat.sub_add_cancel hi)) (binLoIdx v i)).trans_le
    ((by rw [binSizes_def]; exact Nat.add_sub_of_le (binLoIdx_le_binHiIdx v i) :
      binLoIdx v i + binSizes v i = binHiIdx v i) ▸ binHiIdx_le_n v i)

/-- Next 1D slot chosen by `σ` when placing `y` into partial state `v`, or `none` if `y` fits
into no open bin of `v`. -/
def chooseSlot1D (σ : BlindStrategy) {m : ℕ} (v : PartialState m) (y : ℝ) : Option (Fin m) :=
  let _ := Classical.propDecidable
  if h : ∃ i : Fin (placedCount v + 1),
      y ∈ Ioo (binBoundaries v i.castSucc) (binBoundaries v i.succ) ∧ 0 < binSizes v i then
    let i := Classical.choose h
    let u := (y - binBoundaries v i.castSucc) /
      (binBoundaries v i.succ - binBoundaries v i.castSucc)
    some ⟨binLoIdx v i + (σ.slot (binSizes v i - 1) u : ℕ),
      chooseSlot1D_lt_m σ v i (Classical.choose_spec h).2 u⟩
  else none

/-- Explicit value of `chooseSlot1D` when `y` lies strictly inside nonempty bin `i`. -/
theorem chooseSlot1D_eq_some_of_mem {σ : BlindStrategy} {m : ℕ} {v : PartialState m}
    {y : ℝ} {i : Fin (placedCount v + 1)} (hbin : 0 < binSizes v i)
    (hy : y ∈ Ioo (binBoundaries v i.castSucc) (binBoundaries v i.succ)) :
    let u := (y - binBoundaries v i.castSucc) /
      (binBoundaries v i.succ - binBoundaries v i.castSucc)
    chooseSlot1D σ v y = some ⟨binLoIdx v i + (σ.slot (binSizes v i - 1) u : ℕ),
      chooseSlot1D_lt_m σ v i hbin u⟩ := by
  classical
  have hex : ∃ j : Fin (placedCount v + 1),
      y ∈ Ioo (binBoundaries v j.castSucc) (binBoundaries v j.succ) ∧ 0 < binSizes v j :=
    ⟨i, hy, hbin⟩
  have hj : Classical.choose hex = i := by_contra fun hne ↦ Set.disjoint_left.1
    (Order.pairwiseDisjoint_Ioo_castSucc_succ
      (isStrictIntervalSubdivision_binBoundaries v).isIntervalSubdivision.monotone
      trivial trivial hne) (Classical.choose_spec hex).1 hy
  dsimp only [chooseSlot1D]; rw [dite_eq_left hex]; congr 1; apply Fin.ext
  have hspec := hj; subst hspec; rfl

private lemma chooseSlot1D_eq_none_iff {σ : BlindStrategy} {m : ℕ} {v : PartialState m}
    {y : ℝ} : chooseSlot1D σ v y = none ↔ ¬ ∃ i : Fin (placedCount v + 1),
      y ∈ Ioo (binBoundaries v i.castSucc) (binBoundaries v i.succ) ∧ 0 < binSizes v i := by
  classical
  dsimp only [chooseSlot1D]; split_ifs with h
  · exact iff_of_false (by simp) (not_not.2 h)
  · exact iff_of_true rfl h

/-- Equivalence between `chooseSlot1D` returning slot `k` and `playStep` inserting `y` at `k`. -/
theorem playStep_eq_some_iff_chooseSlot1D {σ : BlindStrategy} {m : ℕ}
    {v : PartialState m} {y : ℝ} {k : Fin m} :
    chooseSlot1D σ v y = some k ↔
      ∃ hky : CanInsert v k y, playStep σ v y = some (insertSlot v k y hky) := by
  constructor
  · intro hk
    have hex : ∃ i : Fin (placedCount v + 1),
        y ∈ Ioo (binBoundaries v i.castSucc) (binBoundaries v i.succ) ∧ 0 < binSizes v i :=
      by_contra fun hnone ↦ by rw [chooseSlot1D_eq_none_iff.2 hnone] at hk; cases hk
    obtain ⟨i, hy, hbin⟩ := hex
    rw [chooseSlot1D_eq_some_of_mem (σ := σ) hbin hy, Option.some.injEq] at hk
    obtain ⟨hky, hstep⟩ := playStep_eq_some_of_mem (σ := σ) hbin hy
    exact ⟨hk ▸ hky, hk ▸ hstep⟩
  · rintro ⟨hky, hstep⟩
    obtain ⟨i, hbin, hy, _, hv'⟩ := (playStep_eq_some_iff σ v y _).1 hstep
    rw [chooseSlot1D_eq_some_of_mem (σ := σ) hbin hy, Option.some.injEq]
    by_contra hne
    have hv'_self : (insertSlot v k y hky).entries k = some y := by simp
    rw [hv', insertSlot_entries] at hv'_self
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h.symm hne)] at hv'_self
    rw [((canInsert_iff v k y).1 hky).1] at hv'_self; cases hv'_self

/-- Sequential 1D prefix simulation on an arbitrary `t`-element history `h : Fin t → ℝ`. -/
def playPrefix1D (σ : BlindStrategy) (m : ℕ) : (t : ℕ) → (Fin t → ℝ) → Option (PartialState m)
  | 0, _ => some (emptyPartialState m)
  | t + 1, h =>
    (playPrefix1D σ m t (Fin.init h)).bind fun v ↦ playStep σ v (h (Fin.last t))

@[simp] theorem playPrefix1D_zero (σ : BlindStrategy) (m : ℕ) (h : Fin 0 → ℝ) :
    playPrefix1D σ m 0 h = some (emptyPartialState m) := by rfl

theorem playPrefix1D_succ (σ : BlindStrategy) (m t : ℕ) (h : Fin (t + 1) → ℝ) :
    playPrefix1D σ m (t + 1) h =
      (playPrefix1D σ m t (Fin.init h)).bind fun v ↦ playStep σ v (h (Fin.last t)) := by rfl

theorem playPrefix1D_eq_playPrefix (σ : BlindStrategy) {m : ℕ} (x : Fin m → ℝ)
    {t : ℕ} (ht : t ≤ m) :
    playPrefix1D σ m t (fun i ↦ x ⟨i.1, lt_of_lt_of_le i.isLt ht⟩) = playPrefix σ x t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [playPrefix1D_succ, playPrefix_succ σ x ht]
    have hinit : Fin.init (fun i : Fin (t + 1) ↦ x ⟨i.1, lt_of_lt_of_le i.isLt ht⟩) =
        fun i : Fin t ↦ x ⟨i.1, lt_of_lt_of_le i.isLt (Nat.le_of_lt ht)⟩ := rfl
    rw [hinit, ih (Nat.le_of_lt ht)]; rfl

/-! #### Measurability of 1D Prefix Simulation -/

private def rawBdLo {m : ℕ} (e : Fin m → Option ℝ) (y : ℝ) : ℝ :=
  Finset.univ.fold max (0 : ℝ) fun j : Fin m ↦
    if (e j).isSome ∧ (e j).elim (0 : ℝ) id < y then (e j).elim (0 : ℝ) id else 0

private def rawBdHi {m : ℕ} (e : Fin m → Option ℝ) (y : ℝ) : ℝ :=
  Finset.univ.fold min (1 : ℝ) fun j : Fin m ↦
    if (e j).isSome ∧ y < (e j).elim (0 : ℝ) id then (e j).elim (0 : ℝ) id else 1

private def rawLo1D {m : ℕ} (e : Fin m → Option ℝ) (y : ℝ) : ℕ :=
  Finset.univ.fold max (0 : ℕ) fun j : Fin m ↦
    if (e j).isSome ∧ (e j).elim (0 : ℝ) id < y then (j : ℕ) + 1 else 0

private def rawHi1D {m : ℕ} (e : Fin m → Option ℝ) (y : ℝ) : ℕ :=
  Finset.univ.fold min m fun j : Fin m ↦
    if (e j).isSome ∧ y < (e j).elim (0 : ℝ) id then (j : ℕ) else m

private def rawSlotIdx1D (σ : BlindStrategy) {m : ℕ} (e : Fin m → Option ℝ) (y : ℝ) : ℕ :=
  let lo := rawLo1D e y
  let hi := rawHi1D e y
  let val := if hi - lo - 1 < m then
    lo + (σ.slot (hi - lo - 1) ((y - rawBdLo e y) / (rawBdHi e y - rawBdLo e y)) : ℕ)
  else m
  let _ := Classical.propDecidable
  if y ∈ Ioo (0 : ℝ) 1 ∧ (∀ j : Fin m, e j ≠ some y) ∧ lo < hi ∧ hi ≤ m then val else m

private def rawStep1D (σ : BlindStrategy) {m : ℕ} (e : Fin m → Option ℝ) (y : ℝ) :
    Option (Fin m → Option ℝ) :=
  let idx := rawSlotIdx1D σ e y
  if h : idx < m then some (Function.update e ⟨idx, h⟩ (some y)) else none

private lemma measurable_fold_op {X β ι : Type*} [MeasurableSpace X] [MeasurableSpace β]
    (op : β → β → β) [Std.Commutative op] [Std.Associative op]
    (hop : Measurable fun q : β × β ↦ op q.1 q.2)
    (s : Finset ι) (c : β) (f : ι → X → β) (hf : ∀ i, Measurable (f i)) :
    Measurable fun x ↦ s.fold op c (fun i ↦ f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [measurable_const]
  | @insert a s ha ih =>
    have hfun : (fun x ↦ (insert a s).fold op c (fun i ↦ f i x)) =
        fun x ↦ op (f a x) (s.fold op c (fun i ↦ f i x)) :=
      funext fun x ↦ Finset.fold_insert ha
    rw [hfun]; exact hop.comp ((hf a).prodMk ih)

private lemma measurableSet_opt_lt {m : ℕ} (j : Fin m) :
    MeasurableSet {p : (Fin m → Option ℝ) × ℝ |
      (p.1 j).isSome = true ∧ (p.1 j).elim (0 : ℝ) id < p.2} := by
  have hj : Measurable fun p : (Fin m → Option ℝ) × ℝ ↦ p.1 j :=
    (measurable_pi_apply j).comp measurable_fst
  have hv : Measurable fun p : (Fin m → Option ℝ) × ℝ ↦ (p.1 j).elim (0 : ℝ) id :=
    (Option.measurable_elim 0 measurable_id).comp hj
  exact ((hj Option.measurableSet_none.compl).inter (measurableSet_lt hv measurable_snd)).congr
    (by ext p; simp [Option.isSome_iff_ne_none])

private lemma measurableSet_opt_gt {m : ℕ} (j : Fin m) :
    MeasurableSet {p : (Fin m → Option ℝ) × ℝ |
      (p.1 j).isSome = true ∧ p.2 < (p.1 j).elim (0 : ℝ) id} := by
  have hj : Measurable fun p : (Fin m → Option ℝ) × ℝ ↦ p.1 j :=
    (measurable_pi_apply j).comp measurable_fst
  have hv : Measurable fun p : (Fin m → Option ℝ) × ℝ ↦ (p.1 j).elim (0 : ℝ) id :=
    (Option.measurable_elim 0 measurable_id).comp hj
  exact ((hj Option.measurableSet_none.compl).inter (measurableSet_lt measurable_snd hv)).congr
    (by ext p; simp [Option.isSome_iff_ne_none])

private lemma measurable_rawBdLo (m : ℕ) :
    Measurable fun p : (Fin m → Option ℝ) × ℝ ↦ rawBdLo p.1 p.2 :=
  measurable_fold_op max (measurable_fst.max measurable_snd) _ 0 _ fun j ↦
    Measurable.ite (measurableSet_opt_lt j) ((Option.measurable_elim 0 measurable_id).comp
      ((measurable_pi_apply j).comp measurable_fst)) measurable_const

private lemma measurable_rawBdHi (m : ℕ) :
    Measurable fun p : (Fin m → Option ℝ) × ℝ ↦ rawBdHi p.1 p.2 :=
  measurable_fold_op min (measurable_fst.min measurable_snd) _ 1 _ fun j ↦
    Measurable.ite (measurableSet_opt_gt j) ((Option.measurable_elim 0 measurable_id).comp
      ((measurable_pi_apply j).comp measurable_fst)) measurable_const

private lemma measurable_rawLo1D (m : ℕ) :
    Measurable fun p : (Fin m → Option ℝ) × ℝ ↦ rawLo1D p.1 p.2 :=
  measurable_fold_op max (measurable_of_countable fun q : ℕ × ℕ ↦ max q.1 q.2) _ 0 _ fun j ↦
    Measurable.ite (measurableSet_opt_lt j) measurable_const measurable_const

private lemma measurable_rawHi1D (m : ℕ) :
    Measurable fun p : (Fin m → Option ℝ) × ℝ ↦ rawHi1D p.1 p.2 :=
  measurable_fold_op min (measurable_of_countable fun q : ℕ × ℕ ↦ min q.1 q.2) _ m _ fun j ↦
    Measurable.ite (measurableSet_opt_gt j) measurable_const measurable_const

private lemma measurable_rawSlotIdx1D (σ : BlindStrategy) (m : ℕ) :
    Measurable fun p : (Fin m → Option ℝ) × ℝ ↦ rawSlotIdx1D σ p.1 p.2 := by
  classical
  have hmLo := measurable_rawLo1D m
  have hmHi := measurable_rawHi1D m
  have hm_u : Measurable fun p : (Fin m → Option ℝ) × ℝ ↦
      (p.2 - rawBdLo p.1 p.2) / (rawBdHi p.1 p.2 - rawBdLo p.1 p.2) :=
    (measurable_snd.sub (measurable_rawBdLo m)).div
      ((measurable_rawBdHi m).sub (measurable_rawBdLo m))
  have hm_cond : MeasurableSet {p : (Fin m → Option ℝ) × ℝ |
      p.2 ∈ Ioo (0 : ℝ) 1 ∧ (∀ j : Fin m, p.1 j ≠ some p.2) ∧
        rawLo1D p.1 p.2 < rawHi1D p.1 p.2 ∧ rawHi1D p.1 p.2 ≤ m} := by
    have hneq : ∀ j : Fin m,
        MeasurableSet {p : (Fin m → Option ℝ) × ℝ | p.1 j ≠ some p.2} := fun j ↦ by
      have hj : Measurable fun p : (Fin m → Option ℝ) × ℝ ↦ p.1 j :=
        (measurable_pi_apply j).comp measurable_fst
      rw [show {p : (Fin m → Option ℝ) × ℝ | p.1 j ≠ some p.2} =
          {p : (Fin m → Option ℝ) × ℝ | p.1 j = none} ∪
            {p : (Fin m → Option ℝ) × ℝ | (p.1 j).elim (0 : ℝ) id ≠ p.2} by
        ext ⟨e, y⟩; cases h : e j <;> simp [h]]
      exact (Option.measurableSet_none.preimage hj).union
        (measurableSet_eq_fun ((Option.measurable_elim 0 measurable_id).comp hj)
          measurable_snd).compl
    rw [show {p : (Fin m → Option ℝ) × ℝ |
        p.2 ∈ Ioo (0 : ℝ) 1 ∧ (∀ j : Fin m, p.1 j ≠ some p.2) ∧
          rawLo1D p.1 p.2 < rawHi1D p.1 p.2 ∧ rawHi1D p.1 p.2 ≤ m} =
        (Prod.snd ⁻¹' Ioo 0 1) ∩
          ((⋂ j : Fin m, {p : (Fin m → Option ℝ) × ℝ | p.1 j ≠ some p.2}) ∩
          ({p : (Fin m → Option ℝ) × ℝ | rawLo1D p.1 p.2 < rawHi1D p.1 p.2} ∩
          {p : (Fin m → Option ℝ) × ℝ | rawHi1D p.1 p.2 ≤ m})) by ext p; simp]
    exact (measurableSet_Ioo.preimage measurable_snd).inter ((MeasurableSet.iInter hneq).inter
      ((measurableSet_lt hmLo hmHi).inter (measurableSet_le hmHi measurable_const)))
  have hm_k : Measurable fun p : (Fin m → Option ℝ) × ℝ ↦
      rawHi1D p.1 p.2 - rawLo1D p.1 p.2 - 1 :=
    (measurable_of_countable fun q : ℕ × ℕ ↦ q.1 - q.2 - 1).comp (hmHi.prodMk hmLo)
  have hm_val : ∀ k : ℕ, Measurable fun p : (Fin m → Option ℝ) × ℝ ↦
      if k < m then rawLo1D p.1 p.2 + (σ.slot k ((p.2 - rawBdLo p.1 p.2) /
        (rawBdHi p.1 p.2 - rawBdLo p.1 p.2)) : ℕ) else m := fun k ↦ by
    by_cases hk : k < m
    · simp only [hk, ↓reduceIte]
      have hslot : Measurable fun p : (Fin m → Option ℝ) × ℝ ↦
          (σ.slot k ((p.2 - rawBdLo p.1 p.2) / (rawBdHi p.1 p.2 - rawBdLo p.1 p.2)) : ℕ) :=
        (measurable_of_countable fun z : Fin (k + 1) ↦ (z : ℕ)).comp
          ((σ.measurable_slot k).comp hm_u)
      exact (measurable_of_countable fun q : ℕ × ℕ ↦ q.1 + q.2).comp (hmLo.prodMk hslot)
    · simp [hk, measurable_const]
  exact Measurable.ite hm_cond (measurable_apply_countable hm_k hm_val) measurable_const

private lemma measurable_rawStep1D (σ : BlindStrategy) (m : ℕ) :
    Measurable fun p : (Fin m → Option ℝ) × ℝ ↦ rawStep1D σ p.1 p.2 := by
  have hm_upd : ∀ idx : ℕ, Measurable fun p : (Fin m → Option ℝ) × ℝ ↦
      if h : idx < m then some (Function.update p.1 ⟨idx, h⟩ (some p.2)) else none :=
    fun idx ↦ by
      by_cases h : idx < m
      · simp only [h, ↓reduceDIte]
        exact Option.measurable_some.comp (measurable_pi_iff.2 fun j ↦ by
          by_cases hj : j = ⟨idx, h⟩ <;> simp only [Function.update_apply, hj, ↓reduceIte]
          · exact Option.measurable_some.comp measurable_snd
          · exact (measurable_pi_apply j).comp measurable_fst)
      · simp [h, measurable_const]
  exact measurable_apply_countable (measurable_rawSlotIdx1D σ m) hm_upd

private lemma partialState_entries_lt_iff {m : ℕ} {v : PartialState m}
    {i : Fin (placedCount v + 1)} {y : ℝ}
    (hy : y ∈ Ioo (binBoundaries v i.castSucc) (binBoundaries v i.succ)) (j : Fin m) :
    ((v.entries j).isSome ∧ (v.entries j).elim (0 : ℝ) id < y) ↔
      ∃ t : Fin (placedCount v), (t : ℕ) < (i : ℕ) ∧ placedPos v t = j := by
  have hsub := isStrictIntervalSubdivision_binBoundaries v
  constructor
  · rintro ⟨hsome, hlt⟩
    obtain ⟨t, rfl⟩ := (range_placedPos v ▸ (Finset.mem_coe.2 ((mem_placedSet_iff v j).2 hsome)) :
      j ∈ Set.range (placedPos v))
    refine ⟨t, ?_, rfl⟩
    have hval : placedVal v t < y := by simpa [entries_placedPos v t] using hlt
    by_contra hnot
    have hle : i.succ ≤ t.castSucc.succ := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_succ, Fin.val_castSucc]; omega
    linarith [(hsub.isIntervalSubdivision.monotone hle).trans_eq (binBoundaries_castSucc_succ v t),
      hy.2]
  · rintro ⟨t, ht, rfl⟩
    have hle : t.castSucc.succ ≤ i.castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ, Fin.val_castSucc]; omega
    have hlt : placedVal v t < y := by
      rw [← binBoundaries_castSucc_succ v t]
      exact (hsub.isIntervalSubdivision.monotone hle).trans_lt hy.1
    simp [entries_placedPos v t, hlt]

private lemma partialState_entries_gt_iff {m : ℕ} {v : PartialState m}
    {i : Fin (placedCount v + 1)} {y : ℝ}
    (hy : y ∈ Ioo (binBoundaries v i.castSucc) (binBoundaries v i.succ)) (j : Fin m) :
    ((v.entries j).isSome ∧ y < (v.entries j).elim (0 : ℝ) id) ↔
      ∃ t : Fin (placedCount v), (i : ℕ) ≤ (t : ℕ) ∧ placedPos v t = j := by
  have hsub := isStrictIntervalSubdivision_binBoundaries v
  constructor
  · rintro ⟨hsome, hlt⟩
    obtain ⟨t, rfl⟩ := (range_placedPos v ▸ (Finset.mem_coe.2 ((mem_placedSet_iff v j).2 hsome)) :
      j ∈ Set.range (placedPos v))
    refine ⟨t, ?_, rfl⟩
    have hval : y < placedVal v t := by simpa [entries_placedPos v t] using hlt
    by_contra hnot
    have hle : t.castSucc.succ ≤ i.castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.val_castSucc]; omega
    linarith [(binBoundaries_castSucc_succ v t).symm.trans_le
      (hsub.isIntervalSubdivision.monotone hle), hy.1]
  · rintro ⟨t, ht, rfl⟩
    have hle : i.succ ≤ t.castSucc.succ := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_succ, Fin.val_castSucc]; omega
    have hlt : y < placedVal v t := by
      rw [← binBoundaries_castSucc_succ v t]
      exact hy.2.trans_le (hsub.isIntervalSubdivision.monotone hle)
    simp [entries_placedPos v t, hlt]

private lemma fold_max_eq_of_le {ι β : Type*} [Fintype ι] [LinearOrder β]
    {c b : β} {f : ι → β} (hcb : c ≤ b) (hfb : ∀ j, f j ≤ b)
    (hw : c = b ∨ ∃ j, f j = b) : Finset.univ.fold max c f = b := by
  refine le_antisymm ?_ ?_
  · rw [Finset.fold_max_le]; exact ⟨hcb, fun j _ ↦ hfb j⟩
  · rw [Finset.le_fold_max]
    rcases hw with rfl | ⟨j, hj⟩
    · exact Or.inl le_rfl
    · exact Or.inr ⟨j, Finset.mem_univ j, hj ▸ le_rfl⟩

private lemma fold_min_eq_of_le {ι β : Type*} [Fintype ι] [LinearOrder β]
    {c b : β} {f : ι → β} (hbc : b ≤ c) (hbf : ∀ j, b ≤ f j)
    (hw : c = b ∨ ∃ j, f j = b) : Finset.univ.fold min c f = b := by
  refine le_antisymm ?_ ?_
  · rw [Finset.fold_min_le]
    rcases hw with rfl | ⟨j, hj⟩
    · exact Or.inl le_rfl
    · exact Or.inr ⟨j, Finset.mem_univ j, hj ▸ le_rfl⟩
  · rw [Finset.le_fold_min]; exact ⟨hbc, fun j _ ↦ hbf j⟩

private lemma rawSlotIdx1D_eq_chooseSlot1D (σ : BlindStrategy) {m : ℕ} (v : PartialState m)
    (y : ℝ) :
    (let idx := rawSlotIdx1D σ v.entries y
     if h : idx < m then some (⟨idx, h⟩ : Fin m) else none) = chooseSlot1D σ v y := by
  classical
  have hsub := isStrictIntervalSubdivision_binBoundaries v
  by_cases hy_ok : y ∈ Ioo (0 : ℝ) 1 ∧ (∀ j : Fin m, v.entries j ≠ some y)
  · have hy_ne_bd : ∀ j : Fin (placedCount v + 2), y ≠ binBoundaries v j := fun j ↦ by
      cases j using Fin.cases with
      | zero => rw [binBoundaries_zero]; exact hy_ok.1.1.ne'
      | succ a => cases a using Fin.lastCases with
        | last => rw [Fin.succ_last, binBoundaries_last]; exact hy_ok.1.2.ne
        | cast t =>
          rw [binBoundaries_castSucc_succ]; intro heq
          exact hy_ok.2 (placedPos v t) (by rw [entries_placedPos, heq])
    obtain ⟨i, hi_mem, _⟩ := hsub.isIntervalSubdivision.existsUnique_mem_Ioc
      ⟨hy_ok.1.1, hy_ok.1.2.le⟩
    have hi_oo : y ∈ Ioo (binBoundaries v i.castSucc) (binBoundaries v i.succ) :=
      ⟨hi_mem.1, lt_of_le_of_ne hi_mem.2 (hy_ne_bd i.succ)⟩
    have hlo_val : rawLo1D v.entries y = binLoIdx v i := by
      dsimp only [rawLo1D]; cases i using Fin.cases with
      | zero =>
        rw [binLoIdx_zero]; refine fold_max_eq_of_le le_rfl (fun j ↦ ?_) (Or.inl rfl)
        split_ifs with h
        · obtain ⟨t, ht, _⟩ := (partialState_entries_lt_iff hi_oo j).1 h; simp at ht
        · exact le_rfl
      | succ t0 =>
        rw [binLoIdx_succ]
        refine fold_max_eq_of_le (Nat.zero_le _) (fun j ↦ ?_) (Or.inr ⟨placedPos v t0, ?_⟩)
        · split_ifs with h
          · obtain ⟨t, ht, rfl⟩ := (partialState_entries_lt_iff hi_oo j).1 h
            exact Nat.succ_le_succ ((placedPos v).monotone
              (Fin.le_iff_val_le_val.2 (by simp at ht; omega)))
          · exact Nat.zero_le _
        · simp [(partialState_entries_lt_iff hi_oo (placedPos v t0)).2 ⟨t0, by simp, rfl⟩]
    have hhi_val : rawHi1D v.entries y = binHiIdx v i := by
      dsimp only [rawHi1D]; rcases Fin.eq_castSucc_or_eq_last i with ⟨t0, rfl⟩ | rfl
      · rw [binHiIdx_castSucc]
        refine fold_min_eq_of_le (placedPos v t0).isLt.le (fun j ↦ ?_)
          (Or.inr ⟨placedPos v t0, ?_⟩)
        · split_ifs with h
          · obtain ⟨t, ht, rfl⟩ := (partialState_entries_gt_iff hi_oo j).1 h
            exact (placedPos v).monotone (Fin.le_iff_val_le_val.2 ht)
          · exact (placedPos v t0).isLt.le
        · simp [(partialState_entries_gt_iff hi_oo (placedPos v t0)).2 ⟨t0, by simp, rfl⟩]
      · rw [binHiIdx_last]; refine fold_min_eq_of_le le_rfl (fun j ↦ ?_) (Or.inl rfl)
        split_ifs with h
        · obtain ⟨t, ht, _⟩ := (partialState_entries_gt_iff hi_oo j).1 h; simp at ht; omega
        · exact le_rfl
    have hbdLo_val : rawBdLo v.entries y = binBoundaries v i.castSucc := by
      dsimp only [rawBdLo]; cases i using Fin.cases with
      | zero =>
        rw [Fin.castSucc_zero, binBoundaries_zero]
        refine fold_max_eq_of_le le_rfl (fun j ↦ ?_) (Or.inl rfl)
        split_ifs with h
        · obtain ⟨t, ht, _⟩ := (partialState_entries_lt_iff hi_oo j).1 h; simp at ht
        · exact le_rfl
      | succ t0 =>
        rw [binBoundaries_succ_castSucc]
        refine fold_max_eq_of_le (placedVal_mem_Ioo v t0).1.le (fun j ↦ ?_)
          (Or.inr ⟨placedPos v t0, ?_⟩)
        · split_ifs with h
          · obtain ⟨t, ht, rfl⟩ := (partialState_entries_lt_iff hi_oo j).1 h
            simpa [entries_placedPos v t] using (placedVal_strictMono v).monotone
              (Fin.le_iff_val_le_val.2 (by simp at ht; omega))
          · exact (placedVal_mem_Ioo v t0).1.le
        · have hlt := (partialState_entries_lt_iff hi_oo (placedPos v t0)).2 ⟨t0, by simp, rfl⟩
          rw [ite_eq_left_iff.2 (fun hn ↦ absurd hlt hn), entries_placedPos v t0]; rfl
    have hbdHi_val : rawBdHi v.entries y = binBoundaries v i.succ := by
      dsimp only [rawBdHi]; rcases Fin.eq_castSucc_or_eq_last i with ⟨t0, rfl⟩ | rfl
      · rw [binBoundaries_castSucc_succ]
        refine fold_min_eq_of_le (placedVal_mem_Ioo v t0).2.le (fun j ↦ ?_)
          (Or.inr ⟨placedPos v t0, ?_⟩)
        · split_ifs with h
          · obtain ⟨t, ht, rfl⟩ := (partialState_entries_gt_iff hi_oo j).1 h
            simpa [entries_placedPos v t] using (placedVal_strictMono v).monotone
              (Fin.le_iff_val_le_val.2 ht)
          · exact (placedVal_mem_Ioo v t0).2.le
        · have hgt := (partialState_entries_gt_iff hi_oo (placedPos v t0)).2 ⟨t0, by simp, rfl⟩
          rw [ite_eq_left_iff.2 (fun hn ↦ absurd hgt hn), entries_placedPos v t0]; rfl
      · rw [Fin.succ_last, binBoundaries_last]
        refine fold_min_eq_of_le le_rfl (fun j ↦ ?_) (Or.inl rfl)
        split_ifs with h
        · obtain ⟨t, ht, _⟩ := (partialState_entries_gt_iff hi_oo j).1 h; simp at ht; omega
        · exact le_rfl
    by_cases hbin : 0 < binSizes v i
    · have hlt_lh : rawLo1D v.entries y < rawHi1D v.entries y := by
        rw [hlo_val, hhi_val]; rw [binSizes_def] at hbin; omega
      have hbound : rawHi1D v.entries y ≤ m := by rw [hhi_val]; exact binHiIdx_le_n v i
      have hk : rawHi1D v.entries y - rawLo1D v.entries y - 1 < m := by omega
      have hcond : y ∈ Ioo (0 : ℝ) 1 ∧ (∀ j : Fin m, v.entries j ≠ some y) ∧
          rawLo1D v.entries y < rawHi1D v.entries y ∧ rawHi1D v.entries y ≤ m :=
        ⟨hy_ok.1, hy_ok.2, hlt_lh, hbound⟩
      have hidx_val : rawSlotIdx1D σ v.entries y = binLoIdx v i + (σ.slot (binSizes v i - 1)
          ((y - binBoundaries v i.castSucc) /
            (binBoundaries v i.succ - binBoundaries v i.castSucc)) : ℕ) := by
        dsimp only [rawSlotIdx1D]; split_ifs
        rw [hlo_val, hhi_val, hbdLo_val, hbdHi_val, ← binSizes_def]
      have hidx_lt : rawSlotIdx1D σ v.entries y < m := by
        rw [hidx_val]; exact chooseSlot1D_lt_m σ v i hbin _
      rw [dite_eq_left hidx_lt, chooseSlot1D_eq_some_of_mem (σ := σ) hbin hi_oo]
      congr 1; exact Fin.ext hidx_val
    · have hnlt : ¬ rawLo1D v.entries y < rawHi1D v.entries y := by
        rw [hlo_val, hhi_val]; rw [binSizes_def] at hbin; omega
      have hidx_m : rawSlotIdx1D σ v.entries y = m := by
        dsimp only [rawSlotIdx1D]; split_ifs with h <;> first | rfl | exact absurd h.2.2.1 hnlt
      rw [dite_eq_right (by rw [hidx_m]; exact lt_irrefl m)]
      symm; refine chooseSlot1D_eq_none_iff.2 fun ⟨j, hj_oo, hj_bin⟩ ↦ hbin ?_
      have hj_eq : j = i := by_contra fun hne ↦ Set.disjoint_left.1
        (Order.pairwiseDisjoint_Ioo_castSucc_succ hsub.isIntervalSubdivision.monotone
          trivial trivial hne) hj_oo hi_oo
      exact hj_eq ▸ hj_bin
  · have hidx_m : rawSlotIdx1D σ v.entries y = m := by
      dsimp only [rawSlotIdx1D]; split_ifs with h <;> first | rfl | exact absurd ⟨h.1, h.2.1⟩ hy_ok
    rw [dite_eq_right (by rw [hidx_m]; exact lt_irrefl m)]
    symm; refine chooseSlot1D_eq_none_iff.2 fun ⟨i, hi_oo, _⟩ ↦ hy_ok
      ⟨⟨(hsub.isIntervalSubdivision.mem_Icc i.castSucc).1.trans_lt hi_oo.1,
        hi_oo.2.trans_le (hsub.isIntervalSubdivision.mem_Icc i.succ).2⟩, fun j heq ↦ ?_⟩
    obtain ⟨t, rfl⟩ := (range_placedPos v ▸ (Finset.mem_coe.2
      ((mem_placedSet_iff v j).2 (by rw [heq]; rfl))) : j ∈ Set.range (placedPos v))
    have hbd : binBoundaries v t.castSucc.succ = y := by
      rw [binBoundaries_castSucc_succ]
      exact Option.some.inj ((entries_placedPos v t).symm.trans heq)
    rcases lt_or_ge t.castSucc.succ i.succ with hlt | hge
    · have hle : t.castSucc.succ ≤ i.castSucc := by
        rw [Fin.lt_def, Fin.val_succ, Fin.val_succ, Fin.val_castSucc] at hlt
        rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ, Fin.val_castSucc]; omega
      linarith [hsub.isIntervalSubdivision.monotone hle, hi_oo.1]
    · linarith [hsub.isIntervalSubdivision.monotone hge, hi_oo.2]

private lemma rawStep1D_eq_playStep (σ : BlindStrategy) {m : ℕ} (v : PartialState m) (y : ℝ) :
    rawStep1D σ v.entries y = (playStep σ v y).map PartialState.entries := by
  have hslot := rawSlotIdx1D_eq_chooseSlot1D σ v y
  dsimp only [rawStep1D]; split_ifs with hlt
  · rw [dite_eq_left hlt] at hslot
    obtain ⟨_, hstep⟩ := playStep_eq_some_iff_chooseSlot1D.1 hslot.symm
    rw [hstep, Option.map_some, Option.some.injEq]; funext j; simp [Function.update_apply]
  · rw [dite_eq_right hlt] at hslot
    have hnone : playStep σ v y = none := by_contra fun hne ↦ by
      obtain ⟨v', hv'⟩ := Option.ne_none_iff_exists'.1 hne
      obtain ⟨i, hbin, hy, _, _⟩ := (playStep_eq_some_iff σ v y v').1 hv'
      rw [chooseSlot1D_eq_some_of_mem (σ := σ) hbin hy] at hslot; cases hslot
    simp [hnone]

private def rawPrefix1D (σ : BlindStrategy) (m : ℕ) :
    (t : ℕ) → (Fin t → ℝ) → Option (Fin m → Option ℝ)
  | 0, _ => some (fun _ ↦ none)
  | t + 1, h => (rawPrefix1D σ m t (Fin.init h)).bind fun e ↦ rawStep1D σ e (h (Fin.last t))

private lemma rawPrefix1D_eq_playPrefix1D (σ : BlindStrategy) (m t : ℕ) (h : Fin t → ℝ) :
    rawPrefix1D σ m t h = (playPrefix1D σ m t h).map PartialState.entries := by
  induction t with
  | zero => rw [rawPrefix1D, playPrefix1D, Option.map_some, Option.some.injEq]; funext i; simp
  | succ t ih =>
    rw [rawPrefix1D, playPrefix1D_succ, ih (Fin.init h)]
    cases hp : playPrefix1D σ m t (Fin.init h) with
    | none => rfl | some v => simp [rawStep1D_eq_playStep]

private lemma measurable_rawPrefix1D (σ : BlindStrategy) (m t : ℕ) :
    Measurable (rawPrefix1D σ m t) := by
  induction t with
  | zero => simp [rawPrefix1D, measurable_const]
  | succ t ih =>
    have hprev : Measurable fun h : Fin (t + 1) → ℝ ↦ rawPrefix1D σ m t (Fin.init h) :=
      ih.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.castSucc)
    have hEq : rawPrefix1D σ m (t + 1) = fun h ↦
        if rawPrefix1D σ m t (Fin.init h) = none then none else
          rawStep1D σ ((rawPrefix1D σ m t (Fin.init h)).elim (fun _ ↦ none) id)
            (h (Fin.last t)) := by
      funext h; rw [rawPrefix1D]; cases rawPrefix1D σ m t (Fin.init h) <;> simp
    rw [hEq]
    exact Measurable.ite (hprev Option.measurableSet_none) measurable_const
      ((measurable_rawStep1D σ m).comp
        (((Option.measurable_elim (fun _ ↦ none) measurable_id).comp hprev).prodMk
          (measurable_pi_apply (Fin.last t))))

/-- Grid strategy on `n × n` induced by a 1D `BlindStrategy` via row-major placement. -/
def rowMajorGridStrategy (n : ℕ) (σ : BlindStrategy) : GridStrategy n where
  choose t ht h y :=
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_lt_zero _ ht)
    match (playPrefix1D σ (n * n) t h).bind fun v ↦ chooseSlot1D σ v y with
    | some k => rowMajorCell k
    | none => (⟨0, hn⟩, ⟨0, hn⟩)
  measurable_choose t ht := by
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_lt_zero _ ht)
    let defCell : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    let f : ℕ → Fin n × Fin n := fun idx ↦
      if h : idx < n * n then rowMajorCell ⟨idx, h⟩ else defCell
    have hEq : (fun p : (Fin t → ℝ) × ℝ ↦
        match (playPrefix1D σ (n * n) t p.1).bind fun v ↦ chooseSlot1D σ v p.2 with
        | some k => rowMajorCell k
        | none => defCell) = fun p ↦ f (if rawPrefix1D σ (n * n) t p.1 = none then n * n else
          rawSlotIdx1D σ ((rawPrefix1D σ (n * n) t p.1).elim (fun _ ↦ none) id) p.2) := by
      funext ⟨h, y⟩
      rw [rawPrefix1D_eq_playPrefix1D]
      cases hp : playPrefix1D σ (n * n) t h with
      | none => simp [f]
      | some v =>
        simp only [Option.map_some, Option.bind_some, Option.elim_some, id_eq,
          reduceCtorEq, ↓reduceIte]
        have hslot := rawSlotIdx1D_eq_chooseSlot1D σ v y
        dsimp only at hslot; rw [← hslot]; dsimp only [f]
        split_ifs with hlt <;> rfl
    rw [hEq]
    have hprev : Measurable fun p : (Fin t → ℝ) × ℝ ↦ rawPrefix1D σ (n * n) t p.1 :=
      (measurable_rawPrefix1D σ (n * n) t).comp measurable_fst
    exact (measurable_of_countable f).comp (Measurable.ite (hprev Option.measurableSet_none)
      measurable_const ((measurable_rawSlotIdx1D σ (n * n)).comp
        (((Option.measurable_elim (fun _ ↦ none) measurable_id).comp hprev).prodMk
          measurable_snd)))

theorem rowMajorGridStrategy_choose (n : ℕ) (σ : BlindStrategy) {t : ℕ} (ht : t < n * n)
    (h : Fin t → ℝ) (y : ℝ) :
    (rowMajorGridStrategy n σ).choose t ht h y =
      have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_lt_zero _ ht)
      match (playPrefix1D σ (n * n) t h).bind fun v ↦ chooseSlot1D σ v y with
      | some k => rowMajorCell k
      | none => (⟨0, hn⟩, ⟨0, hn⟩) := by
  rfl

/-- Whenever 1D sequential play under `σ` succeeds for `t` steps, the row-major grid strategy
also succeeds for `t` steps with matching entries along `rowMajorIdx`. -/
theorem gridPlayPrefix_rowMajor_invariant (n : ℕ) (σ : BlindStrategy)
    (x : Fin (n * n) → ℝ) :
    ∀ t ≤ n * n, ∀ v : PartialState (n * n), playPrefix σ x t = some v →
      ∃ g : GridState n, gridPlayPrefix n (rowMajorGridStrategy n σ) x t = some g ∧
        ∀ c : Fin n × Fin n, g.entries c.1 c.2 = v.entries (rowMajorIdx c) := by
  intro t; induction t with
  | zero =>
    intro _ v hv; rw [playPrefix_zero, Option.some.injEq] at hv; subst hv
    exact ⟨emptyGridState n, gridPlayPrefix_zero _ _ _, fun c ↦ by simp⟩
  | succ t ih =>
    intro ht v' hv'; rw [playPrefix_succ σ x ht] at hv'
    cases hp : playPrefix σ x t with
    | none => simp [hp] at hv'
    | some v =>
      rw [hp, Option.bind_some] at hv'
      obtain ⟨g, hg, hinv⟩ := ih (Nat.le_of_lt ht) v hp
      obtain ⟨i, hbin, hy, _, hv'eq⟩ := (playStep_eq_some_iff σ v (x ⟨t, ht⟩) v').1 hv'
      let k : Fin (n * n) := ⟨binLoIdx v i + (σ.slot (binSizes v i - 1)
        ((x ⟨t, ht⟩ - binBoundaries v i.castSucc) /
          (binBoundaries v i.succ - binBoundaries v i.castSucc)) : ℕ),
        chooseSlot1D_lt_m σ v i hbin _⟩
      have hch_1d : chooseSlot1D σ v (x ⟨t, ht⟩) = some k :=
        chooseSlot1D_eq_some_of_mem (σ := σ) hbin hy
      obtain ⟨hkv, _⟩ := playStep_eq_some_iff_chooseSlot1D.1 hch_1d
      rw [canInsert_iff] at hkv
      have hcell : (rowMajorGridStrategy n σ).choose t ht
          (fun j ↦ x ⟨j.1, lt_trans j.isLt ht⟩) (x ⟨t, ht⟩) = rowMajorCell k := by
        rw [rowMajorGridStrategy_choose, playPrefix1D_eq_playPrefix σ x (Nat.le_of_lt ht), hp,
          Option.bind_some, hch_1d]
      let c := rowMajorCell k
      have hcan : CanInsertGrid g c.1 c.2 (x ⟨t, ht⟩) := by
        rw [canInsertGrid_iff]
        refine ⟨?_, hkv.2.1, fun i₁ j₁ z hi hj hz ↦ ?_, fun i₂ j₂ z hi hj hz ↦ ?_⟩
        · rw [hinv c, rowMajorIdx_rowMajorCell]; exact hkv.1
        · have hne : (i₁, j₁) ≠ c := fun heq ↦ by
            rw [hinv (i₁, j₁), heq, rowMajorIdx_rowMajorCell, hkv.1] at hz; cases hz
          have hlt := rowMajorIdx_lt_of_le hi hj hne
          rw [rowMajorIdx_rowMajorCell] at hlt; rw [hinv (i₁, j₁)] at hz
          exact (hkv.2.2 hz).1 hlt
        · have hne : c ≠ (i₂, j₂) := fun heq ↦ by
            rw [hinv (i₂, j₂), ← heq, rowMajorIdx_rowMajorCell, hkv.1] at hz; cases hz
          have hlt := rowMajorIdx_lt_of_le hi hj hne
          rw [rowMajorIdx_rowMajorCell] at hlt; rw [hinv (i₂, j₂)] at hz
          exact (hkv.2.2 hz).2 hlt
      refine ⟨insertGrid g c.1 c.2 (x ⟨t, ht⟩) hcan, ?_, fun d ↦ ?_⟩
      · rw [gridPlayPrefix_succ n _ x ht, hg, Option.bind_some]; dsimp only
        rw [hcell, gridPlayStep_eq_some_of_canInsert hcan]
      · rw [insertGrid_entries, hv'eq, insertSlot_entries]
        change (if d.1 = c.1 ∧ d.2 = c.2 then some (x ⟨t, ht⟩) else g.entries d.1 d.2) =
          if rowMajorIdx d = k then some (x ⟨t, ht⟩) else v.entries (rowMajorIdx d)
        by_cases hdc : d.1 = c.1 ∧ d.2 = c.2
        · have hdc' : d = c := Prod.ext hdc.1 hdc.2
          rw [ite_eq_left_iff.2 (fun hn ↦ absurd hdc hn), hdc']
          dsimp only [c]; rw [rowMajorIdx_rowMajorCell]; simp
        · have hne_idx : rowMajorIdx d ≠ k := fun heq ↦ hdc (by
            have : d = c := by rw [← rowMajorCell_rowMajorIdx d, heq]
            exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩)
          rw [ite_eq_right_iff.2 (fun hp' ↦ absurd hp' hdc),
            ite_eq_right_iff.2 (fun hp' ↦ absurd hp' hne_idx)]
          exact hinv d

/-- If `x` wins the `n²`-number 1D blind game under `σ`, then `x` wins the `n × n` grid game
under `rowMajorGridStrategy n σ`. -/
theorem blindSequenceWin_imp_gridSequenceWin (n : ℕ) (σ : BlindStrategy)
    (x : Fin (n * n) → ℝ) :
    blindSequenceWin (n * n) σ x → gridSequenceWin n (rowMajorGridStrategy n σ) x := by
  intro hwin
  rw [blindSequenceWin_iff_eliminationTurn_eq_none, eliminationTurn_eq_none_iff_isSome] at hwin
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hwin
  obtain ⟨g, hg, _⟩ := gridPlayPrefix_rowMajor_invariant n σ x (n * n) le_rfl v hv
  rw [gridSequenceWin_def, hg]; rfl

/-- The win probability of `rowMajorGridStrategy n σ` on the `n × n` grid is at least `winProb
(n * n) σ`. -/
theorem winProb_le_gridWinProb (n : ℕ) (σ : BlindStrategy) :
    winProb (n * n) σ ≤ gridWinProb n (rowMajorGridStrategy n σ) := by
  rw [winProb_def, gridWinProb_def]
  exact measureReal_mono (fun x hx ↦ blindSequenceWin_imp_gridSequenceWin n σ x hx)
    (measure_ne_top _ _)

end Papers.arxiv_2311_16084
