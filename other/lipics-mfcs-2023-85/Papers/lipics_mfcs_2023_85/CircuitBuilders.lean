module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Uchizawa and Haruki Abe, "Exponential
   Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy", lipics-mfcs-2023-85, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2023.85. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_85.Defs
import CslibFrontier.Computability.Circuit.Depth
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Sparse Threshold-Program Builders

Constructive infrastructure for assembling `Cslib.Circuits.Program WeightedThreshold.signature`
DAGs with exact evaluation equations, sharp depth bounds (upper and lower), and automatic
`HasIntWeightsLe` preservation. Used by `LowerBoundWitnesses`, `UpperBound`, and `Discretized`.

## Main definitions

* `mkSparseThresholdLine`: builds a single `Line WeightedThreshold.signature m g` wired strictly to
  the support of `(wx, wg)` (zero-weight wires are omitted, so gate depths match the true DAG).
* `buildSparseProgram`: builds a `g`-gate threshold program from a topologically ordered
  specification `(wx, wg, θ)` of input weights, strictly earlier gate weights, and thresholds.
-/

public section

namespace Papers.lipics_mfcs_2023_85

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Sparse Single-Gate Line Constructor -/

/-- Support of a combined `(wx, wg)` integer wire-weight assignment. -/
private def wireSupport {m g : ℕ} (wx : Fin m → ℤ) (wg : Fin g → ℤ) : Finset (Wire m g) :=
  Finset.univ.filter fun w ↦ Wire.elim wx wg w ≠ 0

/-- Build a weighted threshold `Line` reading exactly those input and prior-gate wires whose
assigned integer weight in `(wx, wg)` is nonzero, with firing threshold `θ`. -/
noncomputable def mkSparseThresholdLine {m g : ℕ} (wx : Fin m → ℤ) (wg : Fin g → ℤ) (θ : ℝ) :
    Line WeightedThreshold.signature m g :=
  let S := wireSupport wx wg
  let e : Fin S.card ≃ S := S.equivFin.symm
  ⟨⟨S.card, fun a ↦ ((Wire.elim wx wg (e a).1 : ℤ) : ℝ), θ⟩, fun a ↦ (e a).1⟩

/-- Evaluation of `mkSparseThresholdLine` matches the dense weighted sum over inputs and prior
gates. -/
theorem eval_mkSparseThresholdLine {m g : ℕ} (wx : Fin m → ℤ) (wg : Fin g → ℤ) (θ : ℝ)
    (x : Fin m → Bool) (z : Fin g → Bool) :
    (mkSparseThresholdLine wx wg θ).eval WeightedThreshold.interpretation x z =
      decide (θ ≤ (∑ i : Fin m, (wx i : ℝ) * (x i).toNat) +
        (∑ j : Fin g, (wg j : ℝ) * (z j).toNat)) := by
  classical
  unfold mkSparseThresholdLine Line.eval WeightedThreshold.interpretation
  dsimp only [Function.comp_apply]
  congr 1
  congr 1
  let S := wireSupport wx wg
  let f : Wire m g → ℝ := fun w ↦ ((Wire.elim wx wg w : ℤ) : ℝ) * ((Wire.elim x z w).toNat : ℝ)
  have h1 : (∑ a : Fin S.card, f (S.equivFin.symm a).1) = ∑ w ∈ S, f w := by
    rw [← Finset.sum_coe_sort S f]
    exact Fintype.sum_equiv S.equivFin.symm _ _ (fun _ ↦ rfl)
  have h2 : ∑ w ∈ S, f w = ∑ w : Wire m g, f w := by
    refine Finset.sum_subset (Finset.subset_univ S) fun w _ hw ↦ ?_
    have hz : Wire.elim wx wg w = 0 := by
      by_contra hne
      exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    simp [f, hz]
  have h3 : ∑ w : Wire m g, f w =
      (∑ i : Fin m, (wx i : ℝ) * (x i).toNat) + (∑ j : Fin g, (wg j : ℝ) * (z j).toNat) := by
    rw [← (Wire.equiv m g).symm.sum_comp, Fintype.sum_sum_type]
    rfl
  exact h1.trans (h2.trans h3)

/-- Upper bound on the depth of `mkSparseThresholdLine`: every nonzero-weight wire must have depth
at most `D`. -/
theorem depth_mkSparseThresholdLine_le_iff {m g D : ℕ} (wx : Fin m → ℤ) (wg : Fin g → ℤ)
    (θ : ℝ) (d : Wire m g → ℕ) :
    (mkSparseThresholdLine wx wg θ).depth d ≤ D + 1 ↔
      (∀ i : Fin m, wx i ≠ 0 → d (.input i) ≤ D) ∧
      (∀ j : Fin g, wg j ≠ 0 → d (.gate j) ≤ D) := by
  rw [Line.depth_le_add_one_iff]
  unfold mkSparseThresholdLine
  dsimp only
  let S := wireSupport wx wg
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · have hmem : Wire.input i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      simpa [S] using h (S.equivFin ⟨.input i, hmem⟩)
    · have hmem : Wire.gate j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      simpa [S] using h (S.equivFin ⟨.gate j, hmem⟩)
  · rintro ⟨hi, hj⟩ a
    have hmem : (S.equivFin.symm a).1 ∈ S := (S.equivFin.symm a).2
    have hne : Wire.elim wx wg (S.equivFin.symm a).1 ≠ 0 := (Finset.mem_filter.mp hmem).2
    change d (S.equivFin.symm a).1 ≤ D
    cases hw : (S.equivFin.symm a).1 with
    | input i => exact hi i (by simpa [hw] using hne)
    | gate j => exact hj j (by simpa [hw] using hne)

/-- Lower bound on the depth of `mkSparseThresholdLine`: any prior gate with nonzero weight has
strictly smaller depth than the line. -/
theorem lt_depth_mkSparseThresholdLine_of_gate_ne_zero {m g : ℕ} (wx : Fin m → ℤ)
    (wg : Fin g → ℤ) (θ : ℝ) (d : Wire m g → ℕ) {j : Fin g} (hj : wg j ≠ 0) :
    d (.gate j) < (mkSparseThresholdLine wx wg θ).depth d := by
  unfold mkSparseThresholdLine
  dsimp only
  let S := wireSupport wx wg
  have hmem : Wire.gate j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  let line : Line WeightedThreshold.signature m g :=
    ⟨⟨S.card, fun a ↦ ((Wire.elim wx wg (S.equivFin.symm a).1 : ℤ) : ℝ), θ⟩,
     fun a ↦ (S.equivFin.symm a).1⟩
  have hlt := line.wireDepth_lt_depth d (S.equivFin ⟨.gate j, hmem⟩)
  simpa [line, S] using hlt

/-- Exact wire weight of `mkSparseThresholdLine` on any wire `w`. -/
theorem lineWeight_mkSparseThresholdLine {m g : ℕ} (wx : Fin m → ℤ) (wg : Fin g → ℤ) (θ : ℝ)
    (w : Wire m g) :
    WeightedThreshold.lineWeight (mkSparseThresholdLine wx wg θ) w =
      ((Wire.elim wx wg w : ℤ) : ℝ) := by
  classical
  unfold WeightedThreshold.lineWeight mkSparseThresholdLine
  dsimp only
  let S := wireSupport wx wg
  by_cases hw : Wire.elim wx wg w = 0
  · rw [hw, Int.cast_zero]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have heq : (S.equivFin.symm a).1 = w := (Finset.mem_filter.mp ha).2
    rw [heq, hw, Int.cast_zero]
  · have hmem : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
    let a₀ : Fin S.card := S.equivFin ⟨w, hmem⟩
    have ha₀ : (S.equivFin.symm a₀).1 = w := by simp [a₀]
    rw [Finset.sum_eq_single a₀]
    · rw [ha₀]
    · intro a ha hne
      have heq : (S.equivFin.symm a).1 = w := (Finset.mem_filter.mp ha).2
      exact (hne (S.equivFin.symm.injective (Subtype.ext (heq.trans ha₀.symm)))).elim
    · intro hnot
      exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩)).elim

/-! ### Weight Preservation Under `Program.gate` -/

/-- Widening a line along `Wire.Renaming.castSucc` preserves input wire weights. -/
private theorem lineWeight_mapWires_castSucc_input {m g : ℕ}
    (line : Line WeightedThreshold.signature m g) (i : Fin m) :
    WeightedThreshold.lineWeight (line.mapWires Wire.Renaming.castSucc) (.input i) =
      WeightedThreshold.lineWeight line (.input i) := by
  classical
  cases line with
  | mk op wires =>
    dsimp only [Line.mapWires, WeightedThreshold.lineWeight]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Wire.Renaming.castSucc_apply]
    cases wires a with
    | input j => simp
    | gate j => simp

/-- Widening a line along `Wire.Renaming.castSucc` preserves prior-gate wire weights. -/
private theorem lineWeight_mapWires_castSucc_gate {m g : ℕ}
    (line : Line WeightedThreshold.signature m g) (j : Fin g) :
    WeightedThreshold.lineWeight (line.mapWires Wire.Renaming.castSucc) (.gate j.castSucc) =
      WeightedThreshold.lineWeight line (.gate j) := by
  classical
  cases line with
  | mk op wires =>
    dsimp only [Line.mapWires, WeightedThreshold.lineWeight]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Wire.Renaming.castSucc_apply]
    cases wires a with
    | input k => simp
    | gate k => simp [Fin.castSucc_inj]

/-- Appending a gate preserves `inputWeight` on all earlier gates. -/
theorem inputWeight_gate_castSucc {m g : ℕ} (p : Program WeightedThreshold.signature m g)
    (line : Line WeightedThreshold.signature m g) (j : Fin g) (i : Fin m) :
    WeightedThreshold.inputWeight (p.gate line) j.castSucc i =
      WeightedThreshold.inputWeight p j i := by
  unfold WeightedThreshold.inputWeight
  rw [Program.lines_gate_castSucc]
  exact lineWeight_mapWires_castSucc_input (p.lines j) i

/-- Appending a gate preserves `gateWeight` between earlier gates. -/
theorem gateWeight_gate_castSucc_castSucc {m g : ℕ} (p : Program WeightedThreshold.signature m g)
    (line : Line WeightedThreshold.signature m g) (j k : Fin g) :
    WeightedThreshold.gateWeight (p.gate line) j.castSucc k.castSucc =
      WeightedThreshold.gateWeight p j k := by
  unfold WeightedThreshold.gateWeight
  rw [Program.lines_gate_castSucc]
  exact lineWeight_mapWires_castSucc_gate (p.lines j) k

/-- Input weight of a newly appended `mkSparseThresholdLine`. -/
theorem inputWeight_gate_last_mkSparseThresholdLine {m g : ℕ}
    (p : Program WeightedThreshold.signature m g) (wx : Fin m → ℤ) (wg : Fin g → ℤ) (θ : ℝ)
    (i : Fin m) :
    WeightedThreshold.inputWeight (p.gate (mkSparseThresholdLine wx wg θ)) (Fin.last g) i =
      (wx i : ℝ) := by
  unfold WeightedThreshold.inputWeight
  rw [Program.lines_gate_last, lineWeight_mapWires_castSucc_input,
    lineWeight_mkSparseThresholdLine]
  rfl

/-- Gate weight of a newly appended `mkSparseThresholdLine` on an earlier gate `j`. -/
theorem gateWeight_gate_last_castSucc_mkSparseThresholdLine {m g : ℕ}
    (p : Program WeightedThreshold.signature m g) (wx : Fin m → ℤ) (wg : Fin g → ℤ) (θ : ℝ)
    (j : Fin g) :
    WeightedThreshold.gateWeight (p.gate (mkSparseThresholdLine wx wg θ)) (Fin.last g) j.castSucc =
      (wg j : ℝ) := by
  unfold WeightedThreshold.gateWeight
  rw [Program.lines_gate_last, lineWeight_mapWires_castSucc_gate,
    lineWeight_mkSparseThresholdLine]
  rfl

/-- The empty program trivially satisfies `HasIntWeightsLe` for any weight bound `w`. -/
theorem hasIntWeightsLe_empty {m w : ℕ} :
    HasIntWeightsLe (Program.empty : Program WeightedThreshold.signature m 0) w := by
  rw [hasIntWeightsLe_iff]
  exact ⟨fun g _ ↦ g.elim0, fun g _ ↦ g.elim0⟩

/-- Appending `mkSparseThresholdLine wx wg θ` preserves `HasIntWeightsLe _ w` whenever all entries
of `wx` and `wg` have absolute value at most `w`. -/
theorem hasIntWeightsLe_gate_mkSparseThresholdLine {m g w : ℕ}
    {p : Program WeightedThreshold.signature m g} (hp : HasIntWeightsLe p w)
    (wx : Fin m → ℤ) (wg : Fin g → ℤ) (θ : ℝ)
    (hwx : ∀ i, (wx i).natAbs ≤ w) (hwg : ∀ j, (wg j).natAbs ≤ w) :
    HasIntWeightsLe (p.gate (mkSparseThresholdLine wx wg θ)) w := by
  rw [hasIntWeightsLe_iff]
  refine ⟨fun gate i ↦ ?_, fun gate prior ↦ ?_⟩
  · induction gate using Fin.lastCases with
    | last =>
      exact ⟨wx i, hwx i, inputWeight_gate_last_mkSparseThresholdLine p wx wg θ i⟩
    | cast gate =>
      rw [inputWeight_gate_castSucc]
      exact hp.inputWeight_int gate i
  · induction gate using Fin.lastCases with
    | last =>
      induction prior using Fin.lastCases with
      | last =>
        refine ⟨0, Nat.zero_le w, ?_⟩
        simpa using WeightedThreshold.gateWeight_eq_zero_of_le
          (p.gate (mkSparseThresholdLine wx wg θ)) (Fin.last g) (Fin.last g) le_rfl
      | cast prior =>
        exact ⟨wg prior, hwg prior,
          gateWeight_gate_last_castSucc_mkSparseThresholdLine p wx wg θ prior⟩
    | cast gate =>
      induction prior using Fin.lastCases with
      | last =>
        refine ⟨0, Nat.zero_le w, ?_⟩
        simpa using WeightedThreshold.gateWeight_eq_zero_of_le
          (p.gate (mkSparseThresholdLine wx wg θ)) gate.castSucc (Fin.last g) (Fin.le_last _)
      | cast prior =>
        rw [gateWeight_gate_castSucc_castSucc]
        exact hp.gateWeight_int gate prior

/-! ### Topologically Ordered Sparse Program Builder -/

/-- Build a `g`-gate threshold program from topologically ordered integer input weights `wx`,
strictly earlier gate weights `wg`, and real thresholds `θ`. -/
noncomputable def buildSparseProgram (m : ℕ) : (g : ℕ) →
    (Fin g → Fin m → ℤ) → (∀ k : Fin g, Fin k.val → ℤ) → (Fin g → ℝ) →
    Program WeightedThreshold.signature m g
  | 0, _, _, _ => .empty
  | g + 1, wx, wg, θ =>
    (buildSparseProgram m g
      (fun k ↦ wx k.castSucc) (fun k ↦ wg k.castSucc) (fun k ↦ θ k.castSucc)).gate
      (mkSparseThresholdLine (wx (Fin.last g)) (wg (Fin.last g)) (θ (Fin.last g)))

/-- Gate evaluation equation for `buildSparseProgram`: gate `k` evaluates the threshold condition
on `wx k`, `wg k`, and the earlier gates `0, ..., k - 1`. -/
theorem eval_buildSparseProgram {m g : ℕ}
    (wx : Fin g → Fin m → ℤ) (wg : ∀ k : Fin g, Fin k.val → ℤ) (θ : Fin g → ℝ)
    (x : Fin m → Bool) (k : Fin g) :
    (buildSparseProgram m g wx wg θ).eval WeightedThreshold.interpretation x k =
      decide (θ k ≤ (∑ i : Fin m, (wx k i : ℝ) * (x i).toNat) +
        (∑ j : Fin k.val, (wg k j : ℝ) *
          ((buildSparseProgram m g wx wg θ).eval WeightedThreshold.interpretation x
            ⟨j.val, lt_trans j.isLt k.isLt⟩).toNat)) := by
  induction g with
  | zero => exact k.elim0
  | succ g ih =>
    let p := buildSparseProgram m g
      (fun k ↦ wx k.castSucc) (fun k ↦ wg k.castSucc) (fun k ↦ θ k.castSucc)
    let line := mkSparseThresholdLine (wx (Fin.last g)) (wg (Fin.last g)) (θ (Fin.last g))
    change (p.gate line).eval WeightedThreshold.interpretation x k =
      decide (θ k ≤ (∑ i : Fin m, (wx k i : ℝ) * (x i).toNat) +
        (∑ j : Fin k.val, (wg k j : ℝ) *
          ((p.gate line).eval WeightedThreshold.interpretation x
            ⟨j.val, lt_trans j.isLt k.isLt⟩).toNat))
    induction k using Fin.lastCases with
    | last =>
      rw [Program.eval_gate_last, eval_mkSparseThresholdLine]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      have hsum :
          (∑ j : Fin g, (wg (Fin.last g) j : ℝ) *
            ((p.eval WeightedThreshold.interpretation x j).toNat : ℝ)) =
          ∑ j : Fin (Fin.last g).val, (wg (Fin.last g) j : ℝ) *
            (((p.gate line).eval WeightedThreshold.interpretation x
              ⟨j.val, lt_trans j.isLt (Fin.last g).isLt⟩).toNat : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcast : (⟨j.val, lt_trans j.isLt (Fin.last g).isLt⟩ : Fin (g + 1)) = j.castSucc := rfl
        rw [hcast, Program.eval_gate_castSucc]
      rw [hsum]
    | cast k =>
      rw [Program.eval_gate_castSucc,
        ih (fun k ↦ wx k.castSucc) (fun k ↦ wg k.castSucc) (fun k ↦ θ k.castSucc) k]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      have hsum :
          (∑ j : Fin k.val, (wg k.castSucc j : ℝ) *
            ((p.eval WeightedThreshold.interpretation x
              ⟨j.val, lt_trans j.isLt k.isLt⟩).toNat : ℝ)) =
          ∑ j : Fin k.castSucc.val, (wg k.castSucc j : ℝ) *
            (((p.gate line).eval WeightedThreshold.interpretation x
              ⟨j.val, lt_trans j.isLt k.castSucc.isLt⟩).toNat : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcast : (⟨j.val, lt_trans j.isLt k.castSucc.isLt⟩ : Fin (g + 1)) =
            (⟨j.val, lt_trans j.isLt k.isLt⟩ : Fin g).castSucc := rfl
        rw [hcast, Program.eval_gate_castSucc]
      rw [hsum]

/-- Input weight of gate `k` in `buildSparseProgram`. -/
theorem inputWeight_buildSparseProgram {m g : ℕ}
    (wx : Fin g → Fin m → ℤ) (wg : ∀ k : Fin g, Fin k.val → ℤ) (θ : Fin g → ℝ)
    (k : Fin g) (i : Fin m) :
    WeightedThreshold.inputWeight (buildSparseProgram m g wx wg θ) k i = (wx k i : ℝ) := by
  induction g with
  | zero => exact k.elim0
  | succ g ih =>
    induction k using Fin.lastCases with
    | last =>
      exact inputWeight_gate_last_mkSparseThresholdLine _ _ _ _ i
    | cast k =>
      rw [buildSparseProgram, inputWeight_gate_castSucc]
      exact ih _ _ _ k

/-- Threshold of gate `k` in `buildSparseProgram`. -/
theorem threshold_buildSparseProgram {m g : ℕ}
    (wx : Fin g → Fin m → ℤ) (wg : ∀ k : Fin g, Fin k.val → ℤ) (θ : Fin g → ℝ)
    (k : Fin g) :
    ((buildSparseProgram m g wx wg θ).lines k).op.threshold = θ k := by
  induction g with
  | zero => exact k.elim0
  | succ g ih =>
    induction k using Fin.lastCases with
    | last =>
      rw [buildSparseProgram, Program.lines_gate_last]
      rfl
    | cast k =>
      rw [buildSparseProgram, Program.lines_gate_castSucc]
      exact ih _ _ _ k

/-- `buildSparseProgram` satisfies `HasIntWeightsLe _ w` whenever all specified integer weights
have absolute value at most `w`. -/
theorem hasIntWeightsLe_buildSparseProgram {m g w : ℕ}
    (wx : ∀ _k : Fin g, Fin m → ℤ) (wg : ∀ k : Fin g, Fin k.val → ℤ) (θ : Fin g → ℝ)
    (hwx : ∀ k i, (wx k i).natAbs ≤ w) (hwg : ∀ k j, (wg k j).natAbs ≤ w) :
    HasIntWeightsLe (buildSparseProgram m g wx wg θ) w := by
  induction g with
  | zero => exact hasIntWeightsLe_empty
  | succ g ih =>
    exact hasIntWeightsLe_gate_mkSparseThresholdLine
      (ih (fun k ↦ wx k.castSucc) (fun k ↦ wg k.castSucc) (fun k ↦ θ k.castSucc)
        (fun k i ↦ hwx k.castSucc i) (fun k j ↦ hwg k.castSucc j))
      (wx (Fin.last g)) (wg (Fin.last g)) (θ (Fin.last g))
      (hwx (Fin.last g)) (hwg (Fin.last g))

/-- Depth upper bound for `buildSparseProgram`: if `lvl : Fin g → ℕ` assigns positive levels
strictly increasing along every nonzero gate-to-gate edge, then `depths k ≤ lvl k` for all `k`. -/
theorem depths_buildSparseProgram_le {m g : ℕ}
    (wx : ∀ _k : Fin g, Fin m → ℤ) (wg : ∀ k : Fin g, Fin k.val → ℤ) (θ : Fin g → ℝ)
    (lvl : Fin g → ℕ) (hpos : ∀ k, 1 ≤ lvl k)
    (hedge : ∀ (k : Fin g) (j : Fin k.val),
      wg k j ≠ 0 → lvl ⟨j.val, lt_trans j.isLt k.isLt⟩ < lvl k) :
    ∀ k : Fin g, (buildSparseProgram m g wx wg θ).depths k ≤ lvl k := by
  induction g with
  | zero => intro k; exact k.elim0
  | succ g ih =>
    have ih' := ih (fun k ↦ wx k.castSucc) (fun k ↦ wg k.castSucc) (fun k ↦ θ k.castSucc)
      (fun k ↦ lvl k.castSucc) (fun k ↦ hpos k.castSucc) (fun k j hj ↦ hedge k.castSucc j hj)
    intro k
    induction k using Fin.lastCases with
    | last =>
      rw [buildSparseProgram, Program.depths_gate_last]
      have h1 : 1 ≤ lvl (Fin.last g) := hpos (Fin.last g)
      rw [← Nat.sub_add_cancel h1, depth_mkSparseThresholdLine_le_iff]
      refine ⟨fun i _ ↦ Nat.zero_le _, fun j hj ↦ ?_⟩
      rw [Program.wireDepths_gateWire]
      have hlt : lvl j.castSucc < lvl (Fin.last g) := hedge (Fin.last g) j hj
      have hj_le := ih' j
      omega
    | cast k =>
      rw [buildSparseProgram, Program.depths_gate_castSucc]
      exact ih' k

/-- Depth lower bound for `buildSparseProgram`: if every gate with `lvl k > 1` has at least one
nonzero incoming edge from a prior gate of level `lvl k - 1`, then `lvl k ≤ depths k`. -/
theorem le_depths_buildSparseProgram {m g : ℕ}
    (wx : ∀ _k : Fin g, Fin m → ℤ) (wg : ∀ k : Fin g, Fin k.val → ℤ) (θ : Fin g → ℝ)
    (lvl : Fin g → ℕ)
    (hstep : ∀ k : Fin g, lvl k ≤ 1 ∨
      ∃ j : Fin k.val, wg k j ≠ 0 ∧ lvl ⟨j.val, lt_trans j.isLt k.isLt⟩ + 1 = lvl k) :
    ∀ k : Fin g, lvl k ≤ (buildSparseProgram m g wx wg θ).depths k := by
  induction g with
  | zero => intro k; exact k.elim0
  | succ g ih =>
    let p := buildSparseProgram m g
      (fun k ↦ wx k.castSucc) (fun k ↦ wg k.castSucc) (fun k ↦ θ k.castSucc)
    have ih' : ∀ k : Fin g, lvl k.castSucc ≤ p.depths k :=
      ih (fun k ↦ wx k.castSucc) (fun k ↦ wg k.castSucc) (fun k ↦ θ k.castSucc)
        (fun k ↦ lvl k.castSucc) (fun k ↦ hstep k.castSucc)
    intro k
    induction k using Fin.lastCases with
    | last =>
      rcases hstep (Fin.last g) with hle1 | ⟨j, hjne, hjlvl⟩
      · exact hle1.trans ((buildSparseProgram m (g + 1) wx wg θ).depths_pos (Fin.last g))
      · rw [buildSparseProgram, Program.depths_gate_last]
        have hlt := lt_depth_mkSparseThresholdLine_of_gate_ne_zero
          (wx (Fin.last g)) (wg (Fin.last g)) (θ (Fin.last g))
          (buildSparseProgram m g
            (fun k ↦ wx k.castSucc) (fun k ↦ wg k.castSucc) (fun k ↦ θ k.castSucc)).wireDepths
          hjne
        rw [Program.wireDepths_gateWire] at hlt
        have hj_ge : lvl j.castSucc ≤ p.depths j := ih' j
        have hjlvl' : lvl j.castSucc + 1 = lvl (Fin.last g) := hjlvl
        change lvl (Fin.last g) ≤ _
        dsimp only [p] at hj_ge
        omega
    | cast k =>
      rw [buildSparseProgram, Program.depths_gate_castSucc]
      exact ih' k

/-- Extract the `x`-input weight `wx` on coordinate `i : Fin n` (left half) and `y`-input weight
`wy` on coordinate `i : Fin n` (right half) as a single `Fin (2 * n) → ℤ` weight vector. -/
def combineWeights {n : ℕ} (wx wy : Fin n → ℤ) : Fin (2 * n) → ℤ :=
  Sum.elim wx wy ∘ inputSplit n

@[simp]
theorem combineWeights_inl {n : ℕ} (wx wy : Fin n → ℤ) (i : Fin n) :
    combineWeights wx wy ((inputSplit n).symm (.inl i)) = wx i := by
  simp [combineWeights]

@[simp]
theorem combineWeights_inr {n : ℕ} (wx wy : Fin n → ℤ) (i : Fin n) :
    combineWeights wx wy ((inputSplit n).symm (.inr i)) = wy i := by
  simp [combineWeights]

/-- Evaluating the weighted sum of `combineWeights wx wy` on `combineInputs a b`. -/
theorem sum_combineWeights_combineInputs {n : ℕ} (wx wy : Fin n → ℤ) (a b : BitString n) :
    ∑ i : Fin (2 * n), (combineWeights wx wy i : ℝ) * (combineInputs a b i).toNat =
      (∑ i : Fin n, (wx i : ℝ) * (a i).toNat) + (∑ i : Fin n, (wy i : ℝ) * (b i).toNat) := by
  rw [sum_fin_two_mul]
  simp

/-- Weight bound on `combineWeights wx wy`. -/
theorem natAbs_combineWeights_le {n w : ℕ} {wx wy : Fin n → ℤ}
    (hwx : ∀ i, (wx i).natAbs ≤ w) (hwy : ∀ i, (wy i).natAbs ≤ w) (i : Fin (2 * n)) :
    (combineWeights wx wy i).natAbs ≤ w := by
  obtain ⟨s, rfl⟩ := (inputSplit n).symm.surjective i
  cases s with
  | inl j => simpa using hwx j
  | inr j => simpa using hwy j

end Papers.lipics_mfcs_2023_85
