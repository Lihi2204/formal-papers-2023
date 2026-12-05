module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Kuklinski, Nick Vogel, "Blind Number
   Sequencing", arXiv:2311.16084, https://arxiv.org/abs/2311.16084. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_16084/README.md.
-/

public import PaperLib.Order.Interval.Subdivision
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Blind Number Sequencing: Core Game Model, Strategies, and Win Probability

Formalizes the sequential blind number sequencing game on i.i.d. `Uniform(0, 1)` random
variables from Section 2 of Kuklinski and Vogel, *Blind Number Sequencing* (`arXiv:2311.16084`).

## Main declarations

- `Papers.arxiv_2311_16084.uniformPiMeasure`: product uniform law on `[0, 1]^n`.
- `Papers.arxiv_2311_16084.BlindStrategy`: measurable rules `slot k : ℝ → Fin (k + 1)`.
- `Papers.arxiv_2311_16084.CutoffStrategy`: monotone interval-subdivision cutoffs on `[0, 1]`
  and their induced step-function `BlindStrategy`.
- `Papers.arxiv_2311_16084.blindSequenceWin`: genuine recursive sequential game predicate on
  `x : Fin n → ℝ`.
- `Papers.arxiv_2311_16084.winProb`: probability of `blindSequenceWin` under
  `uniformPiMeasure n`.
- `Papers.arxiv_2311_16084.winProb_eq_integral` and
  `Papers.arxiv_2311_16084.winProb_cutoff_eq_sum`: the integral convolution recurrence and
  piecewise cutoff formula (Equation (1)).

## Source correspondence

- `main.tex` (Section 2, lines 49–58).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section 5).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open TauCeti.Probability (uniformMeasure isProbabilityMeasure_uniformMeasure_zero_one
  uniformMeasure_apply uniformMeasure_eq_smul integral_uniformMeasure ae_mem_Ioc_uniformMeasure
  map_uniformMeasure_affine)

namespace Papers.arxiv_2311_16084

/-! ### Product Uniform Measure -/

/-- The canonical product uniform probability measure on `[0, 1]^n` (`Measure.pi` of
`TauCeti.Probability.uniformMeasure 0 1`). -/
def uniformPiMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1

/-- Definitional expansion of `uniformPiMeasure`. -/
theorem uniformPiMeasure_def (n : ℕ) :
    uniformPiMeasure n = Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1 := by
  rfl

instance instIsProbabilityMeasure_uniformPiMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformPiMeasure n) := by
  rw [uniformPiMeasure_def]; infer_instance

theorem uniformPiMeasure_univ (n : ℕ) : uniformPiMeasure n Set.univ = 1 := measure_univ

theorem uniformPiMeasure_pi {n : ℕ} (s : Fin n → Set ℝ) :
    uniformPiMeasure n (Set.univ.pi s) = ∏ i : Fin n, uniformMeasure 0 1 (s i) := by
  rw [uniformPiMeasure_def, Measure.pi_pi]

/-! ### Strategies and Cutoff Step Functions -/

/-- A general blind number sequencing strategy assigns, for each remaining list length `k + 1`,
a measurable placement rule `slot k : ℝ → Fin (k + 1)` mapping an incoming value in `[0, 1]` to
a 0-based slot index in `{0, ..., k}`. -/
structure BlindStrategy where
  /-- Placement rule for a game of length `k + 1`. -/
  slot : (k : ℕ) → ℝ → Fin (k + 1)
  /-- Measurability of each placement rule. -/
  measurable_slot : ∀ k : ℕ, Measurable (slot k)

/-- A step-function strategy specified at each length `k + 1` by a monotone interval
subdivision `0 = α_{k,0} ≤ α_{k,1} ≤ ... ≤ α_{k,k+1} = 1` (`Order.IsIntervalSubdivision`). -/
structure CutoffStrategy where
  /-- Boundary nodes `α k j` for `j : Fin (k + 2)` at length `k + 1`. -/
  cutoff : (k : ℕ) → Fin (k + 2) → ℝ
  /-- Each level forms an interval subdivision of `[0, 1]`. -/
  isSubdivision : ∀ k : ℕ, Order.IsIntervalSubdivision (cutoff k) 0 1

/-- The canonical 0-based bin index assigned by a subdivision `α : Fin (k + 2) → ℝ` to `x : ℝ`:
the least `j : Fin (k + 1)` with `x < α j.succ`, or `Fin.last k` if none exists. -/
def cutoffSlot (k : ℕ) (α : Fin (k + 2) → ℝ) (x : ℝ) : Fin (k + 1) :=
  let _ := Classical.propDecidable
  if h : ∃ j : Fin (k + 1), x < α j.succ
  then Fin.find (fun j : Fin (k + 1) ↦ x < α j.succ) h
  else Fin.last k

/-- Characterization of `cutoffSlot k α x = Fin.last k`. -/
theorem cutoffSlot_eq_last_iff (k : ℕ) (α : Fin (k + 2) → ℝ) (x : ℝ) :
    cutoffSlot k α x = Fin.last k ↔ ∀ j : Fin (k + 1), j < Fin.last k → α j.succ ≤ x := by
  classical
  dsimp only [cutoffSlot]; split_ifs with h
  · refine ⟨fun hfind j hj ↦ ?_, fun hall ↦ le_antisymm (Fin.le_last _) (not_lt.1 fun hlt ↦ ?_)⟩
    · rw [← hfind] at hj; exact le_of_not_gt (Fin.find_min h hj)
    · exact absurd (Fin.find_spec h) (not_lt_of_ge (hall _ hlt))
  · exact ⟨fun _ j _ ↦ le_of_not_gt fun hj ↦ h ⟨j, hj⟩, fun _ ↦ rfl⟩

/-- Characterization of `cutoffSlot k α x = m` for `m < Fin.last k`. -/
theorem cutoffSlot_eq_of_lt_iff (k : ℕ) (α : Fin (k + 2) → ℝ) (x : ℝ)
    {m : Fin (k + 1)} (hm : m < Fin.last k) :
    cutoffSlot k α x = m ↔ x < α m.succ ∧ ∀ j : Fin (k + 1), j < m → α j.succ ≤ x := by
  classical
  dsimp only [cutoffSlot]; split_ifs with h
  · simp only [Fin.find_eq_iff, not_lt]
  · exact ⟨fun heq ↦ absurd (heq ▸ hm) (lt_irrefl _), fun hm' ↦ absurd ⟨m, hm'.1⟩ h⟩

/-- Every cutoff placement function `cutoffSlot k α` is Borel measurable on `ℝ`. -/
theorem measurable_cutoffSlot (k : ℕ) (α : Fin (k + 2) → ℝ) :
    Measurable (cutoffSlot k α) := by
  have hsingle : ∀ m : Fin (k + 1), MeasurableSet (cutoffSlot k α ⁻¹' {m}) := fun m ↦ by
    rcases eq_or_lt_of_le (Fin.le_last m) with rfl | hm
    · rw [show cutoffSlot k α ⁻¹' {Fin.last k} =
          ⋂ j ∈ ({j : Fin (k + 1) | j < Fin.last k} : Set (Fin (k + 1))), Ici (α j.succ) by
        ext x; simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq, mem_Ici]
        exact cutoffSlot_eq_last_iff k α x]
      exact MeasurableSet.biInter (Set.to_countable _) fun _ _ ↦ measurableSet_Ici
    · rw [show cutoffSlot k α ⁻¹' {m} = Iio (α m.succ) ∩
          ⋂ j ∈ ({j : Fin (k + 1) | j < m} : Set (Fin (k + 1))), Ici (α j.succ) by
        ext x; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_Iio, mem_iInter,
          mem_ofPred_eq, mem_Ici]
        exact cutoffSlot_eq_of_lt_iff k α x hm]
      exact measurableSet_Iio.inter
        (MeasurableSet.biInter (Set.to_countable _) fun _ _ ↦ measurableSet_Ici)
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable s) fun m _ ↦ hsingle m

/-- On the open cell `(α j.castSucc, α j.succ)` of a monotone subdivision, `cutoffSlot k α`
evaluates to `j`. -/
theorem cutoffSlot_eq_of_mem_Ioo {k : ℕ} {α : Fin (k + 2) → ℝ} (hα : Monotone α)
    {j : Fin (k + 1)} {x : ℝ} (hx : x ∈ Ioo (α j.castSucc) (α j.succ)) :
    cutoffSlot k α x = j := by
  have hprev : ∀ i : Fin (k + 1), i < j → α i.succ ≤ x := fun i hij ↦ by
    have hle : i.succ ≤ j.castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; rw [Fin.lt_def] at hij; omega
    exact (hα hle).trans hx.1.le
  rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hj
  · exact (cutoffSlot_eq_last_iff k α x).2 hprev
  · exact (cutoffSlot_eq_of_lt_iff k α x hj).2 ⟨hx.2, hprev⟩

/-- The `BlindStrategy` induced by a `CutoffStrategy`. -/
def CutoffStrategy.toBlindStrategy (c : CutoffStrategy) : BlindStrategy where
  slot k := cutoffSlot k (c.cutoff k)
  measurable_slot k := measurable_cutoffSlot k (c.cutoff k)

/-- Definitional expansion of `CutoffStrategy.toBlindStrategy`. -/
theorem CutoffStrategy.toBlindStrategy_def (c : CutoffStrategy) :
    c.toBlindStrategy =
      ⟨fun k ↦ cutoffSlot k (c.cutoff k), fun k ↦ measurable_cutoffSlot k (c.cutoff k)⟩ := by
  rfl

@[simp]
theorem CutoffStrategy.toBlindStrategy_slot (c : CutoffStrategy) (k : ℕ) (x : ℝ) :
    c.toBlindStrategy.slot k x = cutoffSlot k (c.cutoff k) x := by
  rfl

/-! ### Sequential Game Predicate and Measurability -/

/-- The genuine sequential game-execution predicate: starting with an empty list of length `n`,
receiving `x 0, x 1, ..., x (n - 1)` one at a time, and placing each incoming element into the
sub-interval slot dictated by `σ` at the current remaining list length, every element lands in
`Ioo 0 1`, all elements are distinct from the pivot, the pivot's rank matches the chosen slot, and
both left and right sublists (rescaled to `(0, 1)`) win recursively. -/
def blindSequenceWin : (n : ℕ) → BlindStrategy → (Fin n → ℝ) → Prop
  | 0, _, _ => True
  | m + 1, σ, x =>
    let x₀ := x 0
    let rest := Fin.tail x
    let k := σ.slot m x₀
    let L := Finset.univ.filter fun i : Fin m ↦ rest i < x₀
    let R := Finset.univ.filter fun i : Fin m ↦ x₀ < rest i
    x₀ ∈ Ioo (0 : ℝ) 1 ∧
      (∀ i : Fin m, rest i ∈ Ioo (0 : ℝ) 1 ∧ rest i ≠ x₀) ∧
      ∃ (hL : L.card = (k : ℕ)) (hR : R.card = m - (k : ℕ)),
        blindSequenceWin (k : ℕ) σ
          (fun j : Fin (k : ℕ) ↦ rest (L.orderEmbOfFin hL j) / x₀) ∧
        blindSequenceWin (m - (k : ℕ)) σ
          (fun j : Fin (m - (k : ℕ)) ↦ (rest (R.orderEmbOfFin hR j) - x₀) / (1 - x₀))
termination_by n => n
decreasing_by
  · exact k.isLt
  · exact Nat.lt_succ_of_le (Nat.sub_le m k)

@[simp]
theorem blindSequenceWin_zero (σ : BlindStrategy) (x : Fin 0 → ℝ) :
    blindSequenceWin 0 σ x := by
  simp [blindSequenceWin]

theorem blindSequenceWin_succ_iff (m : ℕ) (σ : BlindStrategy) (x : Fin (m + 1) → ℝ) :
    blindSequenceWin (m + 1) σ x ↔
      let x₀ := x 0
      let rest := Fin.tail x
      let k := σ.slot m x₀
      let L := Finset.univ.filter fun i : Fin m ↦ rest i < x₀
      let R := Finset.univ.filter fun i : Fin m ↦ x₀ < rest i
      x₀ ∈ Ioo (0 : ℝ) 1 ∧
        (∀ i : Fin m, rest i ∈ Ioo (0 : ℝ) 1 ∧ rest i ≠ x₀) ∧
        ∃ (hL : L.card = (k : ℕ)) (hR : R.card = m - (k : ℕ)),
          blindSequenceWin (k : ℕ) σ
            (fun j : Fin (k : ℕ) ↦ rest (L.orderEmbOfFin hL j) / x₀) ∧
          blindSequenceWin (m - (k : ℕ)) σ
            (fun j : Fin (m - (k : ℕ)) ↦ (rest (R.orderEmbOfFin hR j) - x₀) / (1 - x₀)) := by
  rw [blindSequenceWin]

@[simp]
theorem blindSequenceWin_one_iff (σ : BlindStrategy) (x : Fin 1 → ℝ) :
    blindSequenceWin 1 σ x ↔ x 0 ∈ Ioo (0 : ℝ) 1 := by
  rw [blindSequenceWin_succ_iff]
  refine ⟨fun h ↦ h.1, fun hx₀ ↦ ⟨hx₀, fun i ↦ Fin.elim0 i, ?_⟩⟩
  generalize σ.slot 0 (x 0) = k; obtain rfl : k = 0 := Fin.eq_zero k
  exact ⟨by simp, by simp, by simp, by simp⟩

private lemma blindSequenceWin_finset_congr {m k : ℕ} (σ : BlindStrategy) (f : Fin m → ℝ)
    {S T : Finset (Fin m)} (hST : S = T) (hS : S.card = k) (hT : T.card = k) :
    blindSequenceWin k σ (fun j ↦ f (S.orderEmbOfFin hS j)) ↔
      blindSequenceWin k σ (fun j ↦ f (T.orderEmbOfFin hT j)) := by
  subst hST; rfl

theorem blindSequenceWin_succ_cons_iff (m : ℕ) (σ : BlindStrategy)
    (x₀ : ℝ) (rest : Fin m → ℝ) :
    blindSequenceWin (m + 1) σ (Fin.cons x₀ rest) ↔
      ∃ (k : Fin (m + 1)) (S : Finset (Fin m)) (hS : S.card = (k : ℕ))
        (hSc : Sᶜ.card = m - (k : ℕ)),
        x₀ ∈ Ioo (0 : ℝ) 1 ∧ σ.slot m x₀ = k ∧
        (∀ i ∈ S, rest i ∈ Ioo (0 : ℝ) x₀) ∧ (∀ i ∉ S, rest i ∈ Ioo x₀ 1) ∧
        blindSequenceWin (k : ℕ) σ (fun j ↦ rest (S.orderEmbOfFin hS j) / x₀) ∧
        blindSequenceWin (m - (k : ℕ)) σ
          (fun j ↦ (rest (Sᶜ.orderEmbOfFin hSc j) - x₀) / (1 - x₀)) := by
  rw [blindSequenceWin_succ_iff]; dsimp only; simp only [Fin.cons_zero, Fin.tail_cons]
  let L := Finset.univ.filter fun i : Fin m ↦ rest i < x₀
  let R := Finset.univ.filter fun i : Fin m ↦ x₀ < rest i
  constructor
  · rintro ⟨hx₀, hrest, hL, hR, hwL, hwR⟩
    have hRL : R = Lᶜ := by
      ext i; simp only [R, L, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt]; exact ⟨fun h ↦ h.le, fun h ↦ lt_of_le_of_ne h (hrest i).2.symm⟩
    exact ⟨σ.slot m x₀, L, hL, by rw [← hRL]; exact hR, hx₀, rfl,
      fun i hi ↦ ⟨(hrest i).1.1, (Finset.mem_filter.1 hi).2⟩,
      fun i hi ↦ ⟨lt_of_le_of_ne
        (not_lt.1 fun h ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) (hrest i).2.symm,
        (hrest i).1.2⟩,
      hwL, (blindSequenceWin_finset_congr σ (fun i ↦ (rest i - x₀) / (1 - x₀))
        hRL hR (by rw [← hRL]; exact hR)).1 hwR⟩
  · rintro ⟨k, S, hS, hSc, hx₀, hk, hmemL, hmemR, hwL, hwR⟩; subst hk
    have hrest : ∀ i : Fin m, rest i ∈ Ioo (0 : ℝ) 1 ∧ rest i ≠ x₀ := fun i ↦ by
      by_cases hi : i ∈ S
      · exact ⟨⟨(hmemL i hi).1, (hmemL i hi).2.trans hx₀.2⟩, (hmemL i hi).2.ne⟩
      · exact ⟨⟨hx₀.1.trans (hmemR i hi).1, (hmemR i hi).2⟩, (hmemR i hi).1.ne'⟩
    have hLS : L = S := by
      ext i; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hi ↦ by_contra fun hni ↦ absurd hi (not_lt.2 (hmemR i hni).1.le),
        fun hi ↦ (hmemL i hi).2⟩
    have hRS : R = Sᶜ := by
      ext i; simp only [R, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hi hni ↦ absurd hi (not_lt.2 (hmemL i hni).2.le), fun hi ↦ (hmemR i hi).1⟩
    have hL : L.card = (σ.slot m x₀ : ℕ) := by rw [hLS]; exact hS
    have hR : R.card = m - (σ.slot m x₀ : ℕ) := by rw [hRS]; exact hSc
    exact ⟨hx₀, hrest, hL, hR,
      (blindSequenceWin_finset_congr σ (fun i ↦ rest i / x₀) hLS.symm hS hL).1 hwL,
      (blindSequenceWin_finset_congr σ (fun i ↦ (rest i - x₀) / (1 - x₀))
        hRS.symm hSc hR).1 hwR⟩

private lemma measurableSet_pi_forall_Ioo {m : ℕ} (T : Finset (Fin m)) (a b : ℝ) :
    MeasurableSet {rest : Fin m → ℝ | ∀ i ∈ T, rest i ∈ Ioo a b} := by
  rw [show {rest : Fin m → ℝ | ∀ i ∈ T, rest i ∈ Ioo a b} =
      ⋂ i ∈ (T : Set (Fin m)), (fun rest : Fin m → ℝ ↦ rest i) ⁻¹' Ioo a b by ext; simp]
  exact MeasurableSet.biInter (Set.to_countable _) fun i _ ↦
    measurableSet_Ioo.preimage (measurable_pi_apply i)

private def winFiberPiece {m : ℕ} (σ : BlindStrategy) (x₀ : ℝ) (k : Fin (m + 1))
    (S : Finset (Fin m)) (hS : S.card = (k : ℕ)) : Set (Fin m → ℝ) :=
  have hSc : Sᶜ.card = m - (k : ℕ) := by rw [Finset.card_compl, Fintype.card_fin, hS]
  { rest : Fin m → ℝ | (∀ i ∈ S, rest i ∈ Ioo 0 x₀) ∧ (∀ i ∉ S, rest i ∈ Ioo x₀ 1) ∧
    (fun j ↦ rest (S.orderEmbOfFin hS j) / x₀) ∈
      {y : Fin (k : ℕ) → ℝ | blindSequenceWin (k : ℕ) σ y} ∧
    (fun j ↦ (rest (Sᶜ.orderEmbOfFin hSc j) - x₀) / (1 - x₀)) ∈
      {y : Fin (m - (k : ℕ)) → ℝ | blindSequenceWin (m - (k : ℕ)) σ y} }

private lemma measurableSet_winFiberPiece {m : ℕ} (σ : BlindStrategy) (x₀ : ℝ)
    (k : Fin (m + 1)) (S : Finset (Fin m)) (hS : S.card = (k : ℕ))
    (hWk : MeasurableSet {y : Fin (k : ℕ) → ℝ | blindSequenceWin (k : ℕ) σ y})
    (hWr : MeasurableSet {y : Fin (m - (k : ℕ)) → ℝ | blindSequenceWin (m - (k : ℕ)) σ y}) :
    MeasurableSet (winFiberPiece σ x₀ k S hS) :=
  (measurableSet_pi_forall_Ioo S 0 x₀).inter
    (((by simpa only [Finset.mem_compl] using measurableSet_pi_forall_Ioo Sᶜ x₀ 1 :
      MeasurableSet {rest : Fin m → ℝ | ∀ i ∉ S, rest i ∈ Ioo x₀ 1})).inter
    ((hWk.preimage (Measurable.of_eval (f := fun (rest : Fin m → ℝ) j ↦
      rest (S.orderEmbOfFin hS j) / x₀)
      fun _ ↦ (measurable_pi_apply _).div measurable_const)).inter
    (hWr.preimage (Measurable.of_eval (f := fun (rest : Fin m → ℝ) j ↦
      (rest (Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hS]) j) - x₀) /
        (1 - x₀))
      fun _ ↦ ((measurable_pi_apply _).sub measurable_const).div measurable_const))))

/-- For every length `n` and measurable strategy `σ`, the winning event
`{x | blindSequenceWin n σ x}` is Borel measurable in `Fin n → ℝ`. -/
theorem measurableSet_blindSequenceWin (n : ℕ) (σ : BlindStrategy) :
    MeasurableSet {x : Fin n → ℝ | blindSequenceWin n σ x} := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp only [blindSequenceWin_zero, Set.ofPred_true, MeasurableSet.univ]
    · have hx0 : Measurable fun x : Fin (m + 1) → ℝ ↦ x 0 := measurable_pi_apply 0
      have htail : ∀ i : Fin m, Measurable fun x : Fin (m + 1) → ℝ ↦ Fin.tail x i :=
        fun i ↦ measurable_pi_apply i.succ
      let piece (k : Fin (m + 1)) (S : Finset (Fin m)) (hS : S.card = (k : ℕ)) :
          Set (Fin (m + 1) → ℝ) :=
        have hSc : Sᶜ.card = m - (k : ℕ) := by rw [Finset.card_compl, Fintype.card_fin, hS]
        ((fun x : Fin (m + 1) → ℝ ↦ x 0) ⁻¹' Ioo 0 1) ∩ ((fun x ↦ σ.slot m (x 0)) ⁻¹' {k}) ∩
          (⋂ i ∈ (S : Set (Fin m)), ({x | 0 < Fin.tail x i} ∩ {x | Fin.tail x i < x 0})) ∩
          (⋂ i ∈ ((Sᶜ : Finset (Fin m)) : Set (Fin m)),
            ({x | x 0 < Fin.tail x i} ∩ {x | Fin.tail x i < 1})) ∩
          ((fun x j ↦ Fin.tail x (S.orderEmbOfFin hS j) / x 0) ⁻¹'
            {y | blindSequenceWin (k : ℕ) σ y}) ∩
          ((fun x j ↦ (Fin.tail x (Sᶜ.orderEmbOfFin hSc j) - x 0) / (1 - x 0)) ⁻¹'
            {y | blindSequenceWin (m - (k : ℕ)) σ y})
      have hEq : {x : Fin (m + 1) → ℝ | blindSequenceWin (m + 1) σ x} =
          ⋃ k : Fin (m + 1), ⋃ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard (k : ℕ) :
            Set (Finset (Fin m))), if hS : S.card = (k : ℕ) then piece k S hS else ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Finset.mem_coe,
          Finset.mem_powersetCard, Finset.subset_univ, true_and]
        rw [← Fin.cons_self_tail x, blindSequenceWin_succ_cons_iff]
        simp only [Fin.cons_self_tail]
        refine ⟨fun ⟨k, S, hS, _, hx₀, hk, hL, hR, hwL, hwR⟩ ↦ ⟨k, S, hS, ?_⟩,
          fun ⟨k, S, hS, hx⟩ ↦ ?_⟩
        · rw [dite_eq_left hS]; simpa [piece, mem_inter_iff, mem_preimage, mem_singleton_iff,
            mem_iInter, Finset.mem_coe, Finset.mem_compl, Set.mem_Ioo] using
            ⟨⟨⟨⟨⟨hx₀, hk⟩, hL⟩, hR⟩, hwL⟩, hwR⟩
        · rw [dite_eq_left hS] at hx; simp only [piece, mem_inter_iff, mem_preimage,
            mem_singleton_iff, mem_iInter, Finset.mem_coe, Finset.mem_compl, Set.mem_Ioo,
            mem_ofPred_eq] at hx
          exact ⟨k, S, hS, by rw [Finset.card_compl, Fintype.card_fin, hS],
            hx.1.1.1.1.1, hx.1.1.1.1.2, hx.1.1.1.2, hx.1.1.2, hx.1.2, hx.2⟩
      rw [hEq]; refine MeasurableSet.iUnion fun k ↦
        MeasurableSet.biUnion (Set.to_countable _) fun S hSmem ↦ ?_
      have hS : S.card = (k : ℕ) := (Finset.mem_powersetCard.1 hSmem).2
      have hSc : Sᶜ.card = m - (k : ℕ) := by rw [Finset.card_compl, Fintype.card_fin, hS]
      rw [dite_eq_left hS]
      refine ((((measurableSet_Ioo.preimage hx0).inter
        ((measurableSet_singleton k).preimage ((σ.measurable_slot m).comp hx0))).inter
        (MeasurableSet.biInter (Set.to_countable _) fun i _ ↦
          (measurableSet_lt measurable_const (htail i)).inter
            (measurableSet_lt (htail i) hx0))).inter
        (MeasurableSet.biInter (Set.to_countable _) fun i _ ↦
          (measurableSet_lt hx0 (htail i)).inter
            (measurableSet_lt (htail i) measurable_const))).inter
        ((ih (k : ℕ) k.isLt).preimage (Measurable.of_eval
          (f := fun (x : Fin (m + 1) → ℝ) j ↦ Fin.tail x (S.orderEmbOfFin hS j) / x 0)
          fun j ↦ (htail (S.orderEmbOfFin hS j)).div hx0)) |>.inter
        ((ih (m - (k : ℕ)) (Nat.lt_succ_of_le (Nat.sub_le m k))).preimage (Measurable.of_eval
          (f := fun (x : Fin (m + 1) → ℝ) j ↦
            (Fin.tail x (Sᶜ.orderEmbOfFin hSc j) - x 0) / (1 - x 0))
          fun j ↦ ((htail (Sᶜ.orderEmbOfFin hSc j)).sub hx0).div (measurable_const.sub hx0)))

/-! ### Scaling and Product-Splitting Lemmas for Uniform Measure -/

private lemma uniformMeasure_Ioo_zero_one : uniformMeasure 0 1 (Ioo (0 : ℝ) 1) = 1 := by
  rw [uniformMeasure_apply, inter_eq_left.2 Ioo_subset_Ioc_self, Real.volume_Ioo]; norm_num

private lemma uniformMeasure_restrict_Ioo_affine {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hab : a < b) :
    ((uniformMeasure 0 1).restrict (Ioo a b)).map (fun z : ℝ ↦ (z - a) / (b - a)) =
      ENNReal.ofReal (b - a) • uniformMeasure 0 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hrest : (uniformMeasure 0 1).restrict (Ioo a b) = volume.restrict (Ioc a b) := by
    rw [show uniformMeasure 0 1 = volume.restrict (Ioc (0 : ℝ) 1) by
        rw [uniformMeasure_eq_smul]; norm_num,
      Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.2 (show Ioo a b ⊆ Ioc (0 : ℝ) 1 from
        fun z hz ↦ ⟨ha.trans_lt hz.1, hz.2.le.trans hb⟩),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hvol : volume.restrict (Ioc a b) = ENNReal.ofReal (b - a) • uniformMeasure a b := by
    rw [uniformMeasure_eq_smul, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hba).ne' ENNReal.ofReal_ne_top, one_smul]
  rw [hrest, hvol, (map_uniformMeasure_affine hab).symm,
    Measure.map_smul _ (by fun_prop : Measurable _).aemeasurable,
    Measure.map_map (by fun_prop) (by fun_prop),
    show (fun z : ℝ ↦ (z - a) / (b - a)) ∘ (fun x : ℝ ↦ a + (b - a) * x) = id by
      funext x; simp [hba.ne'], Measure.map_id]

private lemma measure_pi_restrict_univ_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (μ i)]
    (s : ∀ i, Set (α i)) :
    (Measure.pi μ).restrict (Set.univ.pi s) = Measure.pi fun i ↦ (μ i).restrict (s i) := by
  refine Measure.ext_pi fun t ht ↦ ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi ht), ← Set.pi_inter_distrib,
    Measure.pi_pi, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.restrict_apply (ht i)).symm

private lemma measure_pi_const_smul {k : ℕ} (c : ℝ≥0∞) (hc : c ≠ ⊤) (μ : Measure ℝ)
    [IsFiniteMeasure μ] :
    (Measure.pi fun _ : Fin k ↦ c • μ) = c ^ k • (Measure.pi fun _ : Fin k ↦ μ) := by
  have : IsFiniteMeasure (c • μ) :=
    ⟨by simpa only [smul_apply, smul_eq_mul] using
      ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ Set.univ)⟩
  refine Measure.ext_pi fun t _ ↦ ?_
  simp only [Measure.pi_pi, smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma uniformPiMeasure_restrict_map_pi {k : ℕ} {s : Set ℝ}
    {f : ℝ → ℝ} (hf : Measurable f) {c : ℝ} (hc : 0 ≤ c)
    (hmap_single :
      ((uniformMeasure 0 1).restrict s).map f = ENNReal.ofReal c • uniformMeasure 0 1)
    {A : Set (Fin k → ℝ)} (hA : MeasurableSet A) :
    uniformPiMeasure k ((Set.univ.pi fun _ : Fin k ↦ s) ∩ ((fun u (j : Fin k) ↦ f (u j)) ⁻¹' A)) =
      ENNReal.ofReal (c ^ k) * uniformPiMeasure k A := by
  have hfm : Measurable (fun (u : Fin k → ℝ) (j : Fin k) ↦ f (u j)) :=
    Measurable.of_eval (f := fun (u : Fin k → ℝ) (j : Fin k) ↦ f (u j))
      fun j ↦ hf.comp (measurable_pi_apply j)
  rw [Set.inter_comm, ← Measure.restrict_apply (hA.preimage hfm),
    uniformPiMeasure_def, measure_pi_restrict_univ_pi]
  have hmap : Measure.map (fun (u : Fin k → ℝ) (j : Fin k) ↦ f (u j))
      (Measure.pi fun _ : Fin k ↦ (uniformMeasure 0 1).restrict s) =
      Measure.pi fun _ : Fin k ↦ ENNReal.ofReal c • uniformMeasure 0 1 := by
    rw [Measure.pi_map_pi (fun _ ↦ hf.aemeasurable)]; simp only [hmap_single]
  rw [← Measure.map_apply hfm hA, hmap, measure_pi_const_smul _ ENNReal.ofReal_ne_top,
    smul_apply, smul_eq_mul, ENNReal.ofReal_pow hc]

private lemma finset_orderEmbEquiv_bijective {m k : ℕ} (S : Finset (Fin m)) (hS : S.card = k) :
    Function.Bijective (fun j : Fin k ↦ (⟨S.orderEmbOfFin hS j,
      Finset.orderEmbOfFin_mem S hS j⟩ : {i : Fin m // i ∈ S})) := by
  refine ⟨fun j₁ j₂ h ↦ (S.orderEmbOfFin hS).injective (congrArg Subtype.val h), ?_⟩
  rintro ⟨i, hi⟩
  obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin S hS ▸ hi : i ∈ Set.range (S.orderEmbOfFin hS))
  exact ⟨j, rfl⟩

/-- Splitting product uniform measure on `Fin m → ℝ` according to which coordinates `S` fall in
`Ioo 0 x₀` and which coordinates `Sᶜ` fall in `Ioo x₀ 1`, followed by rescaling each block back to
`(0, 1)`. -/
theorem uniformPiMeasure_split_Ioo {m k : ℕ} {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (S : Finset (Fin m)) (hS : S.card = k) (hSc : Sᶜ.card = m - k)
    {A : Set (Fin k → ℝ)} (hA : MeasurableSet A)
    {B : Set (Fin (m - k) → ℝ)} (hB : MeasurableSet B) :
    uniformPiMeasure m
      { y : Fin m → ℝ |
        (∀ i ∈ S, y i ∈ Ioo (0 : ℝ) x₀) ∧ (∀ i ∉ S, y i ∈ Ioo x₀ 1) ∧
        (fun j : Fin k ↦ y (S.orderEmbOfFin hS j) / x₀) ∈ A ∧
        (fun j : Fin (m - k) ↦ (y (Sᶜ.orderEmbOfFin hSc j) - x₀) / (1 - x₀)) ∈ B } =
      ENNReal.ofReal (x₀ ^ k * (1 - x₀) ^ (m - k)) *
        uniformPiMeasure k A * uniformPiMeasure (m - k) B := by
  let p : Fin m → Prop := fun i ↦ i ∈ S
  let eLInv : Fin k ≃ Subtype p := Equiv.ofBijective _ (finset_orderEmbEquiv_bijective S hS)
  let eRInv : Fin (m - k) ≃ {i : Fin m // i ∈ Sᶜ} :=
    Equiv.ofBijective _ (finset_orderEmbEquiv_bijective Sᶜ hSc)
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ ℝ) p
  let eRSubtype : ({i : Fin m // ¬ p i} ≃ {i : Fin m // i ∈ Sᶜ}) :=
    Equiv.subtypeEquivRight fun i ↦ (Finset.mem_compl).symm
  let Φ : (Fin m → ℝ) ≃ᵐ (Fin k → ℝ) × (Fin (m - k) → ℝ) :=
    eSplit.trans ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eLInv.symm).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (eRSubtype.trans eRInv.symm)))
  have hmpΦ : MeasurePreserving Φ (uniformPiMeasure m)
      ((uniformPiMeasure k).prod (uniformPiMeasure (m - k))) := by
    rw [show (⇑Φ : (Fin m → ℝ) → (Fin k → ℝ) × (Fin (m - k) → ℝ)) =
        Prod.map ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eLInv.symm)
          ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (eRSubtype.trans eRInv.symm)) ∘ ⇑eSplit by
      ext y <;> rfl]
    simp only [uniformPiMeasure_def]
    refine ((measurePreserving_piCongrLeft (fun _ : Fin k ↦ uniformMeasure 0 1) eLInv.symm).prod
      (measurePreserving_piCongrLeft (fun _ : Fin (m - k) ↦ uniformMeasure 0 1)
        (eRSubtype.trans eRInv.symm))).comp ?_
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m ↦ uniformMeasure 0 1) p
  let E₁ : Set (Fin k → ℝ) :=
    (Set.univ.pi fun _ : Fin k ↦ Ioo (0 : ℝ) x₀) ∩ ((fun u (j : Fin k) ↦ u j / x₀) ⁻¹' A)
  let E₂ : Set (Fin (m - k) → ℝ) :=
    (Set.univ.pi fun _ : Fin (m - k) ↦ Ioo x₀ 1) ∩
      ((fun v (j : Fin (m - k)) ↦ (v j - x₀) / (1 - x₀)) ⁻¹' B)
  have hΦ_eval : ∀ y : Fin m → ℝ, Φ y = (fun j : Fin k ↦ y (S.orderEmbOfFin hS j),
      fun j : Fin (m - k) ↦ y (Sᶜ.orderEmbOfFin hSc j)) := fun y ↦ by
    ext j
    · change ((MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) eLInv.symm) (eSplit y).1) j = _
      simpa [eSplit, eLInv] using MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : Fin k ↦ ℝ) eLInv.symm (eSplit y).1 (eLInv j)
    · change ((MeasurableEquiv.piCongrLeft (fun _ : Fin (m - k) ↦ ℝ)
          (eRSubtype.trans eRInv.symm)) (eSplit y).2) j = _
      simpa [eSplit, eRSubtype, eRInv] using MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : Fin (m - k) ↦ ℝ) (eRSubtype.trans eRInv.symm) (eSplit y).2
          (eRSubtype.symm (eRInv j))
  have hpre : { y : Fin m → ℝ | (∀ i ∈ S, y i ∈ Ioo 0 x₀) ∧ (∀ i ∉ S, y i ∈ Ioo x₀ 1) ∧
      (fun j : Fin k ↦ y (S.orderEmbOfFin hS j) / x₀) ∈ A ∧
      (fun j : Fin (m - k) ↦ (y (Sᶜ.orderEmbOfFin hSc j) - x₀) / (1 - x₀)) ∈ B } =
      Φ ⁻¹' (E₁ ×ˢ E₂) := by
    ext y; simp only [mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, E₁, E₂, Set.mem_inter_iff,
      Set.mem_univ_pi, hΦ_eval]
    refine ⟨fun ⟨hyL, hyR, hAy, hBy⟩ ↦
        ⟨⟨fun j ↦ hyL _ (Finset.orderEmbOfFin_mem S hS j), hAy⟩,
         ⟨fun j ↦ hyR _ (Finset.mem_compl.1 (Finset.orderEmbOfFin_mem Sᶜ hSc j)), hBy⟩⟩,
      fun ⟨⟨hu, hAu⟩, ⟨hv, hBv⟩⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, hAu, hBv⟩⟩
    · let ⟨j, hj⟩ := (Finset.range_orderEmbOfFin S hS ▸ hi : i ∈ Set.range (S.orderEmbOfFin hS))
      exact hj ▸ hu j
    · let ⟨j, hj⟩ := (Finset.range_orderEmbOfFin Sᶜ hSc ▸ Finset.mem_compl.2 hi :
        i ∈ Set.range (Sᶜ.orderEmbOfFin hSc))
      exact hj ▸ hv j
  have hE₁m : MeasurableSet E₁ := (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).inter
    (hA.preimage (Measurable.of_eval (f := fun (u : Fin k → ℝ) j ↦ u j / x₀)
      fun j ↦ (measurable_pi_apply j).div measurable_const))
  have hE₂m : MeasurableSet E₂ := (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).inter
    (hB.preimage (Measurable.of_eval (f := fun (v : Fin (m - k) → ℝ) j ↦ (v j - x₀) / (1 - x₀))
      fun j ↦ ((measurable_pi_apply j).sub measurable_const).div measurable_const))
  rw [hpre, hmpΦ.measure_preimage (hE₁m.prod hE₂m).nullMeasurableSet, Measure.prod_prod]
  dsimp only [E₁, E₂]
  rw [uniformPiMeasure_restrict_map_pi (k := k) (f := fun z : ℝ ↦ z / x₀) (by fun_prop) hx₀.1.le
      (by simpa only [sub_zero] using
        uniformMeasure_restrict_Ioo_affine le_rfl hx₀.2.le hx₀.1) hA,
    uniformPiMeasure_restrict_map_pi (k := m - k) (f := fun z : ℝ ↦ (z - x₀) / (1 - x₀))
      (by fun_prop) (sub_nonneg.mpr hx₀.2.le)
      (uniformMeasure_restrict_Ioo_affine hx₀.1.le le_rfl hx₀.2) hB,
    ENNReal.ofReal_mul (pow_nonneg hx₀.1.le _)]
  ring

/-! ### Win Probability and Integral Recurrences -/

/-- The probability of winning the `n`-number blind sequencing game under strategy `σ` with
i.i.d. `Uniform(0, 1)` inputs. -/
def winProb (n : ℕ) (σ : BlindStrategy) : ℝ :=
  (uniformPiMeasure n).real {x : Fin n → ℝ | blindSequenceWin n σ x}

/-- Definitional expansion of `winProb`. -/
theorem winProb_def (n : ℕ) (σ : BlindStrategy) :
    winProb n σ = (uniformPiMeasure n).real {x : Fin n → ℝ | blindSequenceWin n σ x} := by
  rfl

theorem winProb_nonneg (n : ℕ) (σ : BlindStrategy) : 0 ≤ winProb n σ := measureReal_nonneg

theorem winProb_le_one (n : ℕ) (σ : BlindStrategy) : winProb n σ ≤ 1 := measureReal_le_one

@[simp]
theorem winProb_zero (σ : BlindStrategy) : winProb 0 σ = 1 := by
  rw [winProb_def]; simp [measureReal_def]

@[simp]
theorem winProb_one (σ : BlindStrategy) : winProb 1 σ = 1 := by
  rw [winProb_def, show {x : Fin 1 → ℝ | blindSequenceWin 1 σ x} =
      Set.univ.pi (fun _ : Fin 1 ↦ Ioo (0 : ℝ) 1) by
    ext x; simp only [mem_ofPred_eq, blindSequenceWin_one_iff, mem_univ_pi]
    exact ⟨fun hx i ↦ Fin.eq_zero i ▸ hx, fun h ↦ h 0⟩, measureReal_def, uniformPiMeasure_pi]
  simp [uniformMeasure_Ioo_zero_one]

private def winIntegrand (m : ℕ) (σ : BlindStrategy) (x : ℝ) : ℝ :=
  (m.choose (σ.slot m x : ℕ) : ℝ) * x ^ (σ.slot m x : ℕ) *
    (1 - x) ^ (m - (σ.slot m x : ℕ)) *
    winProb (σ.slot m x : ℕ) σ * winProb (m - (σ.slot m x : ℕ)) σ

private lemma winProb_fiber_lintegral_eq (m : ℕ) (σ : BlindStrategy) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    uniformPiMeasure m {rest : Fin m → ℝ | blindSequenceWin (m + 1) σ (Fin.cons x₀ rest)} =
      ENNReal.ofReal (winIntegrand m σ x₀) := by
  let k : Fin (m + 1) := σ.slot m x₀
  let P : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard (k : ℕ)
  have hdecomp : {rest : Fin m → ℝ | blindSequenceWin (m + 1) σ (Fin.cons x₀ rest)} =
      ⋃ S ∈ P.attach, winFiberPiece σ x₀ k S.1 (Finset.mem_powersetCard.1 S.2).2 := by
    ext rest; simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Finset.mem_attach, true_and,
      Subtype.exists, winFiberPiece, blindSequenceWin_succ_cons_iff]
    refine ⟨fun ⟨_, S, hS, _, _, hk', hL, hR, hwL, hwR⟩ ↦ by subst hk'; exact
        ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, hS⟩, hL, hR, hwL, hwR⟩,
      fun ⟨S, hSP, hL, hR, hwL, hwR⟩ ↦ ⟨k, S, (Finset.mem_powersetCard.1 hSP).2, by
        rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.1 hSP).2],
        hx₀, rfl, hL, hR, hwL, hwR⟩⟩
  have hdisj : (P.attach : Set {S : Finset (Fin m) // S ∈ P}).PairwiseDisjoint
      fun S ↦ winFiberPiece σ x₀ k S.1 (Finset.mem_powersetCard.1 S.2).2 := by
    intro S₁ _ S₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro rest h₁ h₂
    exact hne (Subtype.ext (Finset.ext fun i ↦
      ⟨fun hi ↦ by_contra fun hni ↦ lt_irrefl (rest i) ((h₁.1 i hi).2.trans (h₂.2.1 i hni).1),
       fun hi ↦ by_contra fun hni ↦ lt_irrefl (rest i) ((h₂.1 i hi).2.trans (h₁.2.1 i hni).1)⟩))
  rw [hdecomp, measure_biUnion_finset hdisj fun S _ ↦ measurableSet_winFiberPiece σ x₀ k S.1 _
    (measurableSet_blindSequenceWin (k : ℕ) σ) (measurableSet_blindSequenceWin (m - (k : ℕ)) σ)]
  have heach : ∀ S ∈ P.attach,
      uniformPiMeasure m (winFiberPiece σ x₀ k S.1 (Finset.mem_powersetCard.1 S.2).2) =
        ENNReal.ofReal (x₀ ^ (k : ℕ) * (1 - x₀) ^ (m - (k : ℕ))) *
          ENNReal.ofReal (winProb (k : ℕ) σ) * ENNReal.ofReal (winProb (m - (k : ℕ)) σ) := by
    intro S _; dsimp only [winFiberPiece]
    rw [uniformPiMeasure_split_Ioo hx₀ S.1 (Finset.mem_powersetCard.1 S.2).2
      (by rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.1 S.2).2])
      (measurableSet_blindSequenceWin (k : ℕ) σ) (measurableSet_blindSequenceWin (m - (k : ℕ)) σ),
      winProb_def, winProb_def, ofReal_measureReal, ofReal_measureReal]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_attach,
    show P.card = m.choose (k : ℕ) by simp [P, Finset.card_powersetCard], nsmul_eq_mul]
  have h1_nn : 0 ≤ (m.choose (k : ℕ) : ℝ) * (x₀ ^ (k : ℕ) * (1 - x₀) ^ (m - (k : ℕ))) :=
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (pow_nonneg hx₀.1.le _) (pow_nonneg (sub_nonneg.mpr hx₀.2.le) _))
  rw [← ENNReal.ofReal_natCast, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul h1_nn,
    ← ENNReal.ofReal_mul (mul_nonneg h1_nn (winProb_nonneg _ _))]
  congr 1; simp only [winIntegrand]; ring

private lemma integrable_winIntegrand (m : ℕ) (σ : BlindStrategy) :
    Measurable (winIntegrand m σ) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ winIntegrand m σ x ∧ winIntegrand m σ x ≤ (2 ^ m : ℝ) := by
  have hm : Measurable (winIntegrand m σ) := by
    rw [show winIntegrand m σ = fun x ↦ ∑ k : Fin (m + 1), if σ.slot m x = k then
        (m.choose (k : ℕ) : ℝ) * x ^ (k : ℕ) * (1 - x) ^ (m - (k : ℕ)) *
          winProb (k : ℕ) σ * winProb (m - (k : ℕ)) σ else 0 by funext x; simp [winIntegrand]]
    exact Finset.measurable_sum _ fun k _ ↦ Measurable.ite
      ((measurableSet_singleton k).preimage (σ.measurable_slot m)) (by fun_prop) measurable_const
  refine ⟨hm, fun x hx ↦ ⟨?_, ?_⟩⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _))
      (pow_nonneg (sub_nonneg.mpr hx.2) _)) (winProb_nonneg _ _)) (winProb_nonneg _ _)
  · have hch : (m.choose (σ.slot m x : ℕ) : ℝ) ≤ (2 ^ m : ℝ) := by
      exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.2 (σ.slot m x).isLt)).trans_eq (Nat.sum_range_choose m)
    have hmul : ∀ {a b : ℝ}, 0 ≤ a → a ≤ 1 → b ≤ 1 → a * b ≤ 1 :=
      fun ha ha1 hb1 ↦ (mul_le_of_le_one_right ha hb1).trans ha1
    have h12 : x ^ (σ.slot m x : ℕ) * (1 - x) ^ (m - (σ.slot m x : ℕ)) ≤ 1 :=
      hmul (pow_nonneg hx.1 _) (pow_le_one₀ hx.1 hx.2)
        (pow_le_one₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1]))
    have h34 : winProb (σ.slot m x : ℕ) σ * winProb (m - (σ.slot m x : ℕ)) σ ≤ 1 :=
      hmul (winProb_nonneg _ _) (winProb_le_one _ _) (winProb_le_one _ _)
    calc winIntegrand m σ x
      _ = (m.choose (σ.slot m x : ℕ) : ℝ) *
            (x ^ (σ.slot m x : ℕ) * (1 - x) ^ (m - (σ.slot m x : ℕ))) *
            (winProb (σ.slot m x : ℕ) σ * winProb (m - (σ.slot m x : ℕ)) σ) := by
          simp only [winIntegrand]; ring
      _ ≤ (2 ^ m : ℝ) * 1 * 1 := mul_le_mul (mul_le_mul hch h12 (mul_nonneg (pow_nonneg hx.1 _)
          (pow_nonneg (sub_nonneg.mpr hx.2) _)) (by positivity)) h34
          (mul_nonneg (winProb_nonneg _ _) (winProb_nonneg _ _)) (by positivity)
      _ = (2 ^ m : ℝ) := by ring

/-- Recursive integral convolution formula for `winProb (m + 1) σ` for any measurable
`BlindStrategy` `σ`. -/
theorem winProb_eq_integral (m : ℕ) (σ : BlindStrategy) :
    winProb (m + 1) σ =
      ∫ x in (0 : ℝ)..1,
        (m.choose (σ.slot m x : ℕ) : ℝ) * x ^ (σ.slot m x : ℕ) *
          (1 - x) ^ (m - (σ.slot m x : ℕ)) *
          winProb (σ.slot m x : ℕ) σ * winProb (m - (σ.slot m x : ℕ)) σ := by
  change winProb (m + 1) σ = ∫ x in (0 : ℝ)..1, winIntegrand m σ x
  have hg_props := integrable_winIntegrand m σ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e (uniformPiMeasure (m + 1))
      ((uniformMeasure 0 1).prod (uniformPiMeasure m)) := by
    rw [uniformPiMeasure_def, uniformPiMeasure_def]; exact measurePreserving_piFinSuccAbove _ 0
  let W : Set (Fin (m + 1) → ℝ) := {x | blindSequenceWin (m + 1) σ x}
  have hWm : MeasurableSet W := measurableSet_blindSequenceWin (m + 1) σ
  have hpre_eq : e.symm ⁻¹' W =
      {p : ℝ × (Fin m → ℝ) | blindSequenceWin (m + 1) σ (Fin.cons p.1 p.2)} := by
    ext p; simp only [Set.mem_preimage, mem_ofPred_eq, W]
    rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
  have hae_Ioo : ∀ᵐ x₀ ∂(uniformMeasure 0 1), x₀ ∈ Ioo (0 : ℝ) 1 := by
    have hne1 : ∀ᵐ x₀ ∂(uniformMeasure 0 1), x₀ ≠ 1 := by
      rw [ae_iff]; simp [uniformMeasure_apply]
    filter_upwards [ae_mem_Ioc_uniformMeasure, hne1] with x₀ hxIoc hne
    exact ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hne⟩
  rw [winProb_def, measureReal_def]
  change ENNReal.toReal (uniformPiMeasure (m + 1) W) = ∫ x in (0 : ℝ)..1, winIntegrand m σ x
  rw [← hmp.symm.measure_preimage hWm.nullMeasurableSet,
    show (e.symm : _ → _) ⁻¹' W = e.symm ⁻¹' W from rfl,
    Measure.prod_apply (hWm.preimage e.symm.measurable), hpre_eq]
  change ENNReal.toReal (∫⁻ x₀, uniformPiMeasure m
    {rest | blindSequenceWin (m + 1) σ (Fin.cons x₀ rest)} ∂(uniformMeasure 0 1)) = _
  rw [lintegral_congr_ae (hae_Ioo.mono fun x₀ hx₀ ↦ winProb_fiber_lintegral_eq m σ hx₀),
    ← integral_eq_lintegral_of_nonneg_ae
      (hae_Ioo.mono fun x₀ hx₀ ↦ (hg_props.2 x₀ (Ioo_subset_Icc_self hx₀)).1)
      hg_props.1.aestronglyMeasurable, integral_uniformMeasure zero_le_one]; norm_num

/-- Equation (1): piecewise integral formula for `winProb (m + 1) c.toBlindStrategy` for any
`CutoffStrategy` `c`. -/
theorem winProb_cutoff_eq_sum (m : ℕ) (c : CutoffStrategy) :
    winProb (m + 1) c.toBlindStrategy =
      ∑ k : Fin (m + 1),
        (m.choose (k : ℕ) : ℝ) * winProb (k : ℕ) c.toBlindStrategy *
          winProb (m - (k : ℕ)) c.toBlindStrategy *
          ∫ x in (c.cutoff m k.castSucc)..(c.cutoff m k.succ),
            x ^ (k : ℕ) * (1 - x) ^ (m - (k : ℕ)) := by
  let σ := c.toBlindStrategy; let α := c.cutoff m
  have hα : Order.IsIntervalSubdivision α 0 1 := c.isSubdivision m
  let f : Fin (m + 1) → ℝ → ℝ := fun k x ↦
    (m.choose (k : ℕ) : ℝ) * winProb (k : ℕ) σ * winProb (m - (k : ℕ)) σ *
      (x ^ (k : ℕ) * (1 - x) ^ (m - (k : ℕ)))
  have hpiece_ae : ∀ k : Fin (m + 1), ∀ᵐ x ∂volume,
      x ∈ Set.uIoc (α k.castSucc) (α k.succ) → winIntegrand m σ x = f k x := fun k ↦ by
    rw [uIoc_of_le (hα.apply_castSucc_le_succ k),
      ← ae_restrict_iff' (μ := volume) measurableSet_Ioc,
      ← Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Ioc,
      ae_restrict_iff' (μ := volume) measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    simp only [winIntegrand, f, show σ.slot m x = k by
      simpa only [σ, CutoffStrategy.toBlindStrategy_slot] using
        cutoffSlot_eq_of_mem_Ioo hα.monotone hx]; ring
  let a : ℕ → ℝ := fun i ↦ if hi : i ≤ m + 1 then α ⟨i, Nat.lt_succ_of_le hi⟩ else 1
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := m + 1)
    (f := winIntegrand m σ) (μ := volume) fun k hk ↦ by
      let j : Fin (m + 1) := ⟨k, hk⟩
      have hle := hα.apply_castSucc_le_succ j
      rw [show a k = α j.castSucc by simp [a, hk.le, j],
        show a (k + 1) = α j.succ by simp [a, Nat.succ_le_of_lt hk, j],
        intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      refine ((by fun_prop : Continuous (f j)).intervalIntegrable (μ := volume)
        (α j.castSucc) (α j.succ)).1.congr_fun_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' (μ := volume) measurableSet_Ioc]
      exact (hpiece_ae j).mono fun x hx hmem ↦ (hx (by rwa [uIoc_of_le hle])).symm
  rw [show a 0 = 0 by simp [a, hα.apply_zero], show a (m + 1) = 1 by
    simp only [a, le_rfl, ↓reduceDIte]; exact hα.apply_last, ← Fin.sum_univ_eq_sum_range] at hadj
  rw [winProb_eq_integral]
  change ∫ x in (0 : ℝ)..1, winIntegrand m σ x = _; rw [← hadj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show a (k : ℕ) = α k.castSucc by simp only [a, k.isLt.le, ↓reduceDIte]; rfl,
    show a ((k : ℕ) + 1) = α k.succ by simp only [a, Nat.succ_le_of_lt k.isLt, ↓reduceDIte]; rfl,
    intervalIntegral.integral_congr_ae (hpiece_ae k)]
  simp only [f, intervalIntegral.integral_const_mul, σ, α]

/-- Every measurable strategy wins any `n`-number game with strictly positive probability. -/
theorem winProb_pos (n : ℕ) (σ : BlindStrategy) : 0 < winProb n σ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp
    · rw [winProb_eq_integral]; change 0 < ∫ x in (0 : ℝ)..1, winIntegrand m σ x
      have hg_props := integrable_winIntegrand m σ
      have hg_int : IntervalIntegrable (winIntegrand m σ) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact Measure.integrableOn_of_bounded (M := (2 ^ m : ℝ)) measure_Ioc_lt_top.ne
          hg_props.1.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
            (Real.norm_of_nonneg (hg_props.2 x (Ioc_subset_Icc_self hx)).1).symm ▸
              (hg_props.2 x (Ioc_subset_Icc_self hx)).2)
      have hnn : 0 ≤ᵐ[volume.restrict (Set.uIoc (0 : ℝ) 1)] winIntegrand m σ := by
        rw [uIoc_of_le zero_le_one]
        exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
          (hg_props.2 x (Ioc_subset_Icc_self hx)).1
      rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn hg_int]
      refine ⟨zero_lt_one, (by rw [Real.volume_Ioo]; norm_num :
        (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) 1)).trans_le (measure_mono fun x hx ↦ ?_)⟩
      refine ⟨?_, Ioo_subset_Ioc_self hx⟩; simp only [Function.mem_support, ne_eq, winIntegrand]
      have hch : (0 : ℝ) < (m.choose (σ.slot m x : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 (σ.slot m x).isLt)
      exact (mul_pos (mul_pos (mul_pos (mul_pos hch (pow_pos hx.1 _))
        (pow_pos (sub_pos.mpr hx.2) _)) (ih _ (σ.slot m x).isLt))
        (ih _ (Nat.lt_succ_of_le (Nat.sub_le m _)))).ne'

end Papers.arxiv_2311_16084
