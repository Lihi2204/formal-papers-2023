module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Axel Durbet, Kevin Thiry-Atighehchi, Dorine
   Chagnon, Paul-Marie Grollemund, "Exploit the Leak: Understanding Risks in Biometric
   Matchers", arXiv:2307.13717v1, https://arxiv.org/abs/2307.13717v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2307_13717.BothThresholdAttacks
public import Papers.arxiv_2307_13717.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passive Accumulation Attack and Weighted Coupon Collector (Section 3.2)

Formalizes Section 3.2 (`main.tex:398-437`) of `arXiv:2307.13717`:

- **Passive binary accumulator (`main.tex:401-405`)**: `accumulate` reconstructs bits of a hidden
  binary template `x : Fin n → Fin 2` from integer error observations `x_i - y_i ∈ {-1, 0, 1}`
  without knowing the client templates `y`, with soundness, completeness, and partial
  authentication (`≥ n - ε` known coordinates suffice to pass `minimalOracle x ε`).
- **Example 3.2.1 (`ExampleAccuAtt`, `main.tex:406-412`)**: concrete two-session trace on
  `x = (0, 0, 1, 1, 0, 1, 0)`, `ε = 3`.
- **Weighted Coupon Collector (`main.tex:413-421`, Equations (1)–(2))**: proved directly on the
  i.i.d. product probability space `Measure.infinitePi (fun _ ↦ μ.toMeasure)` (`1 / p₁ ≤ E ≤
  H(n) / p₁ ≤ (log n + 1) / p₁`, Berenbrink–Sauerwald Lemma 3.2) together with multi-coupon
  monotonicity.
- **Theorem 8 (`th-acc`, `main.tex:423-425`)**: expected number of passive authentication
  observations needed to recover `x : Fin n → Fin 2` when the rarest coordinate error has
  probability `p₁ = n ^ (-α)` (`α ≥ 1`), both non-asymptotically (`≤ n ^ α * (log n + 2)`) and
  asymptotically (`O(n ^ α * log n)`), plus an intended-domain witness distribution for every
  `n ≥ 1, ε ≥ 1, α ≥ 1`.
- **Controlled fault attack (`main.tex:432`)**: exact recovery in `⌈n / ε⌉` chosen-error sessions.
- **Remark 3.2.1 (`main.tex:434-436`)**: counterexample to the literal `2 * (q - 1)` condition and
  sharp iff characterization of unique recovery (`δ = -(q - 1)` or `δ = q - 1`) vs. ambiguity.
-/

public section

namespace Papers.arxiv_2307_13717

open Filter MeasureTheory
open scoped ENNReal NNReal

/-! ### Binary Error Recovery and Passive Accumulator -/

/-- In the binary case (`q = 2`), `errorDiff x y i = 1` forces `x i = 1` (`main.tex:404`). -/
theorem binary_errorDiff_eq_one {n : ℕ} {x y : Fin n → Fin 2} {i : Fin n}
    (h : errorDiff x y i = 1) : x i = 1 := by
  have hx : (x i).val < 2 := (x i).isLt
  have hy : (y i).val < 2 := (y i).isLt
  rw [errorDiff_apply] at h
  exact Fin.ext (by omega)

/-- In the binary case (`q = 2`), `errorDiff x y i = -1` forces `x i = 0` (`main.tex:404`). -/
theorem binary_errorDiff_eq_neg_one {n : ℕ} {x y : Fin n → Fin 2} {i : Fin n}
    (h : errorDiff x y i = -1) : x i = 0 := by
  have hx : (x i).val < 2 := (x i).isLt
  have hy : (y i).val < 2 := (y i).isLt
  rw [errorDiff_apply] at h
  exact Fin.ext (by omega)

/-- In the binary case (`q = 2`), every erroneous coordinate has integer difference `1` or `-1`. -/
theorem binary_errorDiff_cases {n : ℕ} {x y : Fin n → Fin 2} {i : Fin n} (hne : x i ≠ y i) :
    errorDiff x y i = 1 ∨ errorDiff x y i = -1 := by
  have hx : (x i).val < 2 := (x i).isLt
  have hy : (y i).val < 2 := (y i).isLt
  have hval : (x i).val ≠ (y i).val := fun h ↦ hne (Fin.ext h)
  rw [errorDiff_apply]
  omega

/-- Update a passive attacker's partial knowledge `state : Fin n → Option (Fin 2)` from one
leaked observation `obs : Option (Fin n → ℤ)` (`main.tex:404-411`). -/
def accumulateStep {n : ℕ} (state : Fin n → Option (Fin 2)) (obs : Option (Fin n → ℤ)) :
    Fin n → Option (Fin 2) :=
  match obs with
  | none => state
  | some d =>
      fun i ↦
        if d i = 1 then some 1
        else if d i = -1 then some 0
        else state i

/-- Accumulated partial knowledge of `x : Fin n → Fin 2` across a list of passive observations. -/
def accumulate {n : ℕ} (obsList : List (Option (Fin n → ℤ))) : Fin n → Option (Fin 2) :=
  obsList.foldl accumulateStep (fun _ ↦ none)

/-- Coordinates revealed in one passive binary session with client template `y`. -/
def belowErrorPos {n : ℕ} (x : Fin n → Fin 2) (ε : ℕ) (y : Fin n → Fin 2) : Finset (Fin n) :=
  if hammingDist x y ≤ ε then errorPositions x y else ∅

private lemma accumulateStep_sound {n ε : ℕ} {x y : Fin n → Fin 2}
    {state : Fin n → Option (Fin 2)} (hsound : ∀ i b, state i = some b → b = x i) :
    ∀ i b, accumulateStep state (belowPosValOracle x ε y) i = some b → b = x i := by
  intro i b hb
  unfold accumulateStep at hb
  by_cases hle : hammingDist x y ≤ ε
  · have hor : belowPosValOracle x ε y = some (errorDiff x y) :=
      belowPosValOracle_eq_some_iff.mpr ⟨hle, rfl⟩
    rw [hor] at hb
    dsimp only at hb
    split_ifs at hb with h1 h2
    · cases hb
      exact (binary_errorDiff_eq_one h1).symm
    · cases hb
      exact (binary_errorDiff_eq_neg_one h2).symm
    · exact hsound i b hb
  · have hor : belowPosValOracle x ε y = none :=
      belowPosValOracle_eq_none_iff.mpr (Nat.lt_of_not_ge hle)
    rw [hor] at hb
    exact hsound i b hb

private lemma accumulateStep_isSome_iff {n ε : ℕ} {x y : Fin n → Fin 2}
    {state : Fin n → Option (Fin 2)} {i : Fin n} :
    (accumulateStep state (belowPosValOracle x ε y) i).isSome ↔
      (state i).isSome ∨ i ∈ belowErrorPos x ε y := by
  unfold accumulateStep belowErrorPos
  by_cases hle : hammingDist x y ≤ ε
  · have hor : belowPosValOracle x ε y = some (errorDiff x y) :=
      belowPosValOracle_eq_some_iff.mpr ⟨hle, rfl⟩
    simp only [hor, hle, ↓reduceIte]
    by_cases hne : x i ≠ y i
    · rcases binary_errorDiff_cases hne with h1 | h2
      · rw [errorDiff_apply] at h1
        simp [h1, mem_errorPositions, hne]
      · rw [errorDiff_apply] at h2
        have hne1 : (-1 : ℤ) ≠ 1 := by omega
        simp [h2, hne1, mem_errorPositions, hne]
    · have h0 : errorDiff x y i = 0 := errorDiff_eq_zero_iff.mpr (not_not.mp hne)
      rw [errorDiff_apply] at h0
      simp [h0, mem_errorPositions, hne]
  · have hor : belowPosValOracle x ε y = none :=
      belowPosValOracle_eq_none_iff.mpr (Nat.lt_of_not_ge hle)
    simp only [hor, hle, ↓reduceIte, Finset.notMem_empty, or_false]

/-- Soundness of the passive accumulation attack: every inferred bit matches the hidden template
`x`. -/
theorem accumulate_sound {n ε : ℕ} (x : Fin n → Fin 2) (ys : List (Fin n → Fin 2)) :
    ∀ i b, accumulate (ys.map (belowPosValOracle x ε)) i = some b → b = x i := by
  suffices ∀ (state : Fin n → Option (Fin 2)),
      (∀ i b, state i = some b → b = x i) →
      ∀ i b, (ys.map (belowPosValOracle x ε)).foldl accumulateStep state i = some b → b = x i by
    exact this (fun _ ↦ none) (fun _ _ h ↦ by cases h)
  induction ys with
  | nil =>
    intro state hs i b hb
    exact hs i b hb
  | cons y ys ih =>
    intro state hs
    exact ih (accumulateStep state (belowPosValOracle x ε y)) (accumulateStep_sound hs)

/-- Exact characterization of which coordinates are recovered by `accumulate`. -/
theorem accumulate_isSome_iff {n ε : ℕ} (x : Fin n → Fin 2) (ys : List (Fin n → Fin 2))
    (i : Fin n) :
    (accumulate (ys.map (belowPosValOracle x ε)) i).isSome ↔
      ∃ y ∈ ys, i ∈ belowErrorPos x ε y := by
  suffices ∀ (state : Fin n → Option (Fin 2)),
      ((ys.map (belowPosValOracle x ε)).foldl accumulateStep state i).isSome ↔
        (state i).isSome ∨ ∃ y ∈ ys, i ∈ belowErrorPos x ε y by
    simpa [accumulate] using this (fun _ ↦ none)
  induction ys with
  | nil =>
    intro state
    simp
  | cons y ys ih =>
    intro state
    simp only [List.map_cons, List.foldl_cons, ih, accumulateStep_isSome_iff, List.mem_cons,
      exists_eq_or_imp, or_assoc]

/-- Completeness of passive accumulation: once every coordinate `i : Fin n` has experienced at least
one accepted error, `accumulate` recovers the entire hidden vector `x`. -/
theorem accumulate_eq_some_of_all_revealed {n ε : ℕ} (x : Fin n → Fin 2)
    (ys : List (Fin n → Fin 2)) (hall : ∀ i : Fin n, ∃ y ∈ ys, i ∈ belowErrorPos x ε y) :
    ∀ i : Fin n, accumulate (ys.map (belowPosValOracle x ε)) i = some (x i) := by
  intro i
  have hsome : (accumulate (ys.map (belowPosValOracle x ε)) i).isSome :=
    (accumulate_isSome_iff x ys i).mpr (hall i)
  cases h : accumulate (ys.map (belowPosValOracle x ε)) i with
  | none => simp [h] at hsome
  | some b =>
    have hb : b = x i := accumulate_sound x ys i b h
    rw [hb]

/-- Partial recovery authentication attack (`main.tex:411, 432`): whenever at least `n - ε`
coordinates are known truthfully, any completion agreeing on the known coordinates lies within
Hamming distance `ε` of `x` and is accepted by `minimalOracle x ε`. -/
theorem partial_recovery_authenticates {n ε : ℕ} {x z : Fin n → Fin 2}
    {state : Fin n → Option (Fin 2)}
    (hsound : ∀ i b, state i = some b → b = x i)
    (hagree : ∀ i b, state i = some b → z i = b)
    (hknown : n - ε ≤ (Finset.univ.filter fun i : Fin n ↦ (state i).isSome).card) :
    hammingDist x z ≤ ε ∧ minimalOracle x ε z = true := by
  have hsub : errorPositions x z ⊆ Finset.univ.filter fun i : Fin n ↦ !(state i).isSome := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true']
    cases hs : state i with
    | none => rfl
    | some b =>
      exfalso
      have hbx : b = x i := hsound i b hs
      have hzb : z i = b := hagree i b hs
      exact mem_errorPositions.mp hi (by rw [hzb, hbx])
  have hpart : (Finset.univ.filter fun i : Fin n ↦ (state i).isSome).card +
      (Finset.univ.filter fun i : Fin n ↦ !(state i).isSome).card = n := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin n,
        (if (state i).isSome then 1 else 0) + (if !(state i).isSome then 1 else 0) = 1 := by
      intro i
      cases (state i).isSome <;> rfl
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i]
    simp
  have hdist : hammingDist x z ≤ ε := by
    have hcard := Finset.card_le_card hsub
    rw [card_errorPositions] at hcard
    omega
  exact ⟨hdist, minimalOracle_eq_true_iff.mpr hdist⟩

/-! ### Example 3.2.1 (`ExampleAccuAtt`, `main.tex:406-412`) -/

/-- **Example 3.2.1 (`ExampleAccuAtt`, `main.tex:406-412`)**: concrete two-session accumulation
trace for `x = (0, 0, 1, 1, 0, 1, 0) ∈ Z_2^7` and `ε = 3`, showing the exact partial states after
Session 1 (`y₁ = (1, 1, 0, 1, 0, 1, 0)`) and Session 2 (`y₂ = (0, 0, 0, 0, 1, 1, 0)`), and that
every completion of the Session-2 state authenticates. -/
theorem example_accumulation_attack :
    let x : Fin 7 → Fin 2 := ![0, 0, 1, 1, 0, 1, 0]
    let y₁ : Fin 7 → Fin 2 := ![1, 1, 0, 1, 0, 1, 0]
    let y₂ : Fin 7 → Fin 2 := ![0, 0, 0, 0, 1, 1, 0]
    hammingDist x y₁ = 3 ∧
    hammingDist x y₂ = 3 ∧
    accumulate [belowPosValOracle x 3 y₁] =
      ![some 0, some 0, some 1, none, none, none, none] ∧
    accumulate [belowPosValOracle x 3 y₁, belowPosValOracle x 3 y₂] =
      ![some 0, some 0, some 1, some 1, some 0, none, none] ∧
    ∀ z : Fin 7 → Fin 2,
      (∀ i b, accumulate [belowPosValOracle x 3 y₁, belowPosValOracle x 3 y₂] i = some b →
        z i = b) →
      hammingDist x z ≤ 3 ∧ minimalOracle x 3 z = true := by
  let x : Fin 7 → Fin 2 := ![0, 0, 1, 1, 0, 1, 0]
  let y₁ : Fin 7 → Fin 2 := ![1, 1, 0, 1, 0, 1, 0]
  let y₂ : Fin 7 → Fin 2 := ![0, 0, 0, 0, 1, 1, 0]
  have hd1 : hammingDist x y₁ = 3 := by decide
  have hd2 : hammingDist x y₂ = 3 := by decide
  have ho1 : belowPosValOracle x 3 y₁ = some (errorDiff x y₁) :=
    belowPosValOracle_eq_some_iff.mpr ⟨by omega, rfl⟩
  have ho2 : belowPosValOracle x 3 y₂ = some (errorDiff x y₂) :=
    belowPosValOracle_eq_some_iff.mpr ⟨by omega, rfl⟩
  have hs1 : accumulate [belowPosValOracle x 3 y₁] =
      ![some 0, some 0, some 1, none, none, none, none] := by
    rw [ho1]
    funext i
    fin_cases i <;> simp [accumulate, accumulateStep, x, y₁]
  have hs2 : accumulate [belowPosValOracle x 3 y₁, belowPosValOracle x 3 y₂] =
      ![some 0, some 0, some 1, some 1, some 0, none, none] := by
    rw [ho1, ho2]
    funext i
    fin_cases i <;> simp [accumulate, accumulateStep, x, y₁, y₂]
  refine ⟨hd1, hd2, hs1, hs2, fun z hz ↦ ?_⟩
  have hknown : 7 - 3 ≤ (Finset.univ.filter fun i : Fin 7 ↦
      (accumulate ([y₁, y₂].map (belowPosValOracle x 3)) i).isSome).card := by
    have hcard : (Finset.univ.filter fun i : Fin 7 ↦
        (accumulate [belowPosValOracle x 3 y₁, belowPosValOracle x 3 y₂] i).isSome).card = 5 := by
      rw [hs2]
      decide
    simpa using (by omega : 7 - 3 ≤ 5).trans_eq hcard.symm
  exact partial_recovery_authenticates (accumulate_sound x [y₁, y₂]) hz hknown

/-! ### Genuine i.i.d. Collection-Time Model (`Measure.infinitePi`) -/

section CollectionTime

variable {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]

/-- Canonical i.i.d. product probability measure on `ℕ → α` induced by a single-round `PMF α`. -/
noncomputable def iidMeasure (μ : PMF α) : Measure (ℕ → α) :=
  Measure.infinitePi (fun _ : ℕ ↦ μ.toMeasure)

private instance instIsProbabilityMeasure_iidMeasure (μ : PMF α) :
    IsProbabilityMeasure (iidMeasure μ) := by
  unfold iidMeasure
  infer_instance

/-- Cumulative set of coordinates revealed during the first `t` rounds `0, 1, ..., t - 1`. -/
def collected {n : ℕ} (revealed : α → Finset (Fin n)) (ω : ℕ → α) (t : ℕ) : Finset (Fin n) :=
  (Finset.range t).biUnion fun s ↦ revealed (ω s)

/-- The event that at least one coordinate in `U` has not yet been revealed after `t` rounds. -/
def uncollectedEvent {n : ℕ} (revealed : α → Finset (Fin n)) (U : Finset (Fin n)) (t : ℕ) :
    Set (ℕ → α) :=
  {ω | ¬ U ⊆ collected revealed ω t}

/-- First round `t : ℕ` by which all coordinates of `U` have been revealed (`⊤` if never). -/
noncomputable def collectionTime {n : ℕ} (revealed : α → Finset (Fin n)) (U : Finset (Fin n))
    (ω : ℕ → α) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ t : ℕ, m = t ∧ U ⊆ collected revealed ω t}

/-- Coercion from `ℕ∞` to `ℝ≥0∞` sending `(t : ℕ) ↦ (t : ℝ≥0∞)` and `⊤ ↦ ⊤`. -/
def enatToENNReal : ℕ∞ → ℝ≥0∞ :=
  WithTop.map (Nat.cast : ℕ → ℝ≥0)

/-- Expected collection time `∫⁻ ω, collectionTime ω ∂(iidMeasure μ)` in `ℝ≥0∞`. -/
noncomputable def expectedCollectionTime {n : ℕ} (μ : PMF α) (revealed : α → Finset (Fin n))
    (U : Finset (Fin n)) : ℝ≥0∞ :=
  ∫⁻ ω, enatToENNReal (collectionTime revealed U ω) ∂(iidMeasure μ)

/-- Single-round probability that coordinate `i` is revealed. -/
noncomputable def hitProb {n : ℕ} (μ : PMF α) (revealed : α → Finset (Fin n)) (i : Fin n) :
    ℝ≥0∞ :=
  μ.toMeasure {a | i ∈ revealed a}

/-- Single-round probability that coordinate `i` is not revealed. -/
noncomputable def missProb {n : ℕ} (μ : PMF α) (revealed : α → Finset (Fin n)) (i : Fin n) :
    ℝ≥0∞ :=
  μ.toMeasure {a | i ∉ revealed a}

omit [MeasurableSpace α] [DiscreteMeasurableSpace α] in
private lemma collected_mono {n : ℕ} (revealed : α → Finset (Fin n)) (ω : ℕ → α) {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) : collected revealed ω t₁ ⊆ collected revealed ω t₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono h)

omit [MeasurableSpace α] [DiscreteMeasurableSpace α] in
private lemma lt_collectionTime_iff {n : ℕ} (revealed : α → Finset (Fin n)) (U : Finset (Fin n))
    (ω : ℕ → α) (t : ℕ) :
    (t : ℕ∞) < collectionTime revealed U ω ↔ ω ∈ uncollectedEvent revealed U t := by
  unfold collectionTime uncollectedEvent
  rw [Set.mem_ofPred_eq]
  constructor
  · intro hlt hsub
    have hle : sInf {m : ℕ∞ | ∃ s : ℕ, m = s ∧ U ⊆ collected revealed ω s} ≤ (t : ℕ∞) :=
      sInf_le ⟨t, rfl, hsub⟩
    exact not_lt_of_ge hle hlt
  · intro hnot
    have hsucc_le : ((t + 1 : ℕ) : ℕ∞) ≤
        sInf {m : ℕ∞ | ∃ s : ℕ, m = s ∧ U ⊆ collected revealed ω s} := by
      refine le_sInf ?_
      rintro m ⟨s, rfl, hs⟩
      have hts : t + 1 ≤ s := by
        by_contra hlt
        push Not at hlt
        exact hnot (hs.trans (collected_mono revealed ω (by omega)))
      exact_mod_cast hts
    have hlt : (t : ℕ∞) < ((t + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self t
    exact lt_of_lt_of_le hlt hsucc_le

private lemma enatToENNReal_eq_tsum_indicator (m : ℕ∞) :
    enatToENNReal m = ∑' t : ℕ, if (t : ℕ∞) < m then (1 : ℝ≥0∞) else 0 := by
  cases m with
  | top =>
    simp [enatToENNReal]
    rfl
  | coe k =>
    have hsupp : ∀ t : ℕ, (if (t : ℕ∞) < (k : ℕ∞) then (1 : ℝ≥0∞) else 0) =
        if t ∈ Finset.range k then (1 : ℝ≥0∞) else 0 := by
      intro t
      simp [Finset.mem_range]
    simp_rw [hsupp]
    rw [tsum_eq_sum (s := Finset.range k) fun t ht ↦ by simp [ht]]
    have hsum : (∑ t ∈ Finset.range k, if t ∈ Finset.range k then (1 : ℝ≥0∞) else 0) =
        (k : ℝ≥0∞) := by
      calc
        (∑ t ∈ Finset.range k, if t ∈ Finset.range k then (1 : ℝ≥0∞) else 0)
            = ∑ _t ∈ Finset.range k, (1 : ℝ≥0∞) :=
              Finset.sum_congr rfl fun t ht ↦ by simp [ht]
        _ = (k : ℝ≥0∞) := by simp
    rw [hsum]
    rfl

private lemma measurableSet_uncollectedEvent {n : ℕ} (revealed : α → Finset (Fin n))
    (U : Finset (Fin n)) (t : ℕ) :
    MeasurableSet (uncollectedEvent revealed U t) := by
  have heq : uncollectedEvent revealed U t =
      ⋃ i ∈ U, ⋂ s ∈ Finset.range t, (fun ω : ℕ → α ↦ ω s) ⁻¹' {a : α | i ∉ revealed a} := by
    ext ω
    simp only [uncollectedEvent, collected, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_preimage, exists_prop, Finset.subset_iff, not_forall, Finset.mem_biUnion,
      not_exists, not_and]
  rw [heq]
  refine Finset.measurableSet_biUnion U fun i _ ↦ ?_
  refine Finset.measurableSet_biInter (Finset.range t) fun s _ ↦ ?_
  exact (measurable_pi_apply s) MeasurableSet.of_discrete

/-- **Discrete layer-cake identity**: the expected collection time equals the sum of tail
probabilities `∑' t, P(T > t)`. -/
theorem expectedCollectionTime_eq_tsum {n : ℕ} (μ : PMF α) (revealed : α → Finset (Fin n))
    (U : Finset (Fin n)) :
    expectedCollectionTime μ revealed U =
      ∑' t : ℕ, iidMeasure μ (uncollectedEvent revealed U t) := by
  unfold expectedCollectionTime
  have hpt : ∀ ω : ℕ → α, enatToENNReal (collectionTime revealed U ω) =
      ∑' t : ℕ, (uncollectedEvent revealed U t).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    intro ω
    rw [enatToENNReal_eq_tsum_indicator]
    congr 1
    funext t
    by_cases h : ω ∈ uncollectedEvent revealed U t
    · have hlt : (t : ℕ∞) < collectionTime revealed U ω := (lt_collectionTime_iff ..).mpr h
      simp [Set.indicator, h, hlt]
    · have hnot : ¬ (t : ℕ∞) < collectionTime revealed U ω :=
        mt (lt_collectionTime_iff ..).mp h
      simp [Set.indicator, h, hnot]
  simp_rw [hpt]
  rw [lintegral_tsum fun t ↦
    (measurable_const.indicator (measurableSet_uncollectedEvent revealed U t)).aemeasurable]
  congr 1
  funext t
  rw [lintegral_indicator (measurableSet_uncollectedEvent revealed U t), lintegral_const, one_mul]
  simp

/-- Pointwise monotonicity: revealing more coordinates per round can only decrease expected
collection time (`main.tex:421`). -/
theorem expectedCollectionTime_mono_revealed {n : ℕ} (μ : PMF α)
    {revealed₁ revealed₂ : α → Finset (Fin n)} (hsub : ∀ a, revealed₁ a ⊆ revealed₂ a)
    (U : Finset (Fin n)) :
    expectedCollectionTime μ revealed₂ U ≤ expectedCollectionTime μ revealed₁ U := by
  rw [expectedCollectionTime_eq_tsum, expectedCollectionTime_eq_tsum]
  refine tsum_le_tsum fun t ↦ measure_mono fun ω hω ↦ ?_
  intro h1
  apply hω
  refine h1.trans ?_
  exact Finset.biUnion_subset.mpr fun s hs ↦
    (hsub (ω s)).trans (Finset.subset_biUnion_of_mem (fun r ↦ revealed₂ (ω r)) hs)

/-- `hitProb + missProb = 1` for every coordinate `i`. -/
theorem hitProb_add_missProb {n : ℕ} (μ : PMF α) (revealed : α → Finset (Fin n)) (i : Fin n) :
    hitProb μ revealed i + missProb μ revealed i = 1 := by
  unfold hitProb missProb
  have hcompl : {a : α | i ∉ revealed a} = {a : α | i ∈ revealed a}ᶜ := rfl
  rw [hcompl, prob_compl_eq_one_sub MeasurableSet.of_discrete]
  have hle : μ.toMeasure {a : α | i ∈ revealed a} ≤ 1 := by
    calc
      μ.toMeasure {a : α | i ∈ revealed a} ≤ μ.toMeasure Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  exact add_tsub_cancel_of_le hle

/-- Exact tail probability for a single coordinate: `P(i ∉ collected(t)) = (missProb i) ^ t`. -/
theorem iidMeasure_uncollectedEvent_singleton {n : ℕ} (μ : PMF α)
    (revealed : α → Finset (Fin n)) (i : Fin n) (t : ℕ) :
    iidMeasure μ (uncollectedEvent revealed {i} t) = (missProb μ revealed i) ^ t := by
  have hpi : uncollectedEvent revealed {i} t =
      Set.pi (Finset.range t : Set ℕ) (fun _ ↦ {a : α | i ∉ revealed a}) := by
    ext ω
    simp [uncollectedEvent, collected, Set.pi, Finset.mem_range]
  rw [hpi, iidMeasure,
    Measure.infinitePi_pi (μ := fun _ : ℕ ↦ μ.toMeasure) (s := Finset.range t)
      (fun _ _ ↦ MeasurableSet.of_discrete),
    Finset.prod_const, Finset.card_range]
  rfl

/-- Elementary cylinder set matching `v : Fin t → α` on the first `t` coordinates. -/
private def cylSet (t : ℕ) (v : Fin t → α) : Set (ℕ → α) :=
  Set.pi (Finset.range t : Set ℕ) (fun s ↦ if h : s < t then {v ⟨s, h⟩} else Set.univ)

private lemma iidMeasure_cylSet (μ : PMF α) (t : ℕ) (v : Fin t → α) :
    iidMeasure μ (cylSet t v) = ∏ s : Fin t, μ (v s) := by
  rw [cylSet, iidMeasure,
    Measure.infinitePi_pi (μ := fun _ : ℕ ↦ μ.toMeasure) (s := Finset.range t)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hprod : (∏ s ∈ Finset.range t,
      μ.toMeasure (if h : s < t then {v ⟨s, h⟩} else Set.univ)) =
      ∏ s : Fin t, μ.toMeasure {v s} := by
    rw [Finset.prod_range]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    simp [s.isLt]
  rw [hprod]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  exact μ.toMeasure_apply_singleton (v s) MeasurableSet.of_discrete

private lemma iidMeasure_uncollectedEvent_eq_sum [Fintype α] {n : ℕ} (μ : PMF α)
    (revealed : α → Finset (Fin n)) (U : Finset (Fin n)) (t : ℕ) :
    iidMeasure μ (uncollectedEvent revealed U t) =
      ∑ v : Fin t → α with ¬ U ⊆ (Finset.univ : Finset (Fin t)).biUnion (fun s ↦ revealed (v s)),
        ∏ s : Fin t, μ (v s) := by
  classical
  let good : Finset (Fin t → α) := Finset.univ.filter fun v ↦
    ¬ U ⊆ (Finset.univ : Finset (Fin t)).biUnion fun s ↦ revealed (v s)
  have hunion : uncollectedEvent revealed U t = ⋃ v ∈ good, cylSet t v := by
    ext ω
    simp only [uncollectedEvent, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, good,
      Finset.mem_filter, Finset.mem_univ, true_and, cylSet, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range]
    constructor
    · intro hnot
      refine ⟨fun s : Fin t ↦ ω s.val, ?_, fun s hs ↦ by simp [hs]⟩
      intro hsub
      apply hnot
      refine hsub.trans ?_
      intro i hi
      obtain ⟨s, -, his⟩ := Finset.mem_biUnion.mp hi
      exact Finset.mem_biUnion.mpr ⟨s.val, Finset.mem_range.mpr s.isLt, his⟩
    · rintro ⟨v, hv, hcyl⟩ hsub
      apply hv
      refine hsub.trans ?_
      intro i hi
      obtain ⟨s, hs, his⟩ := Finset.mem_biUnion.mp hi
      have hws : ω s = v ⟨s, Finset.mem_range.mp hs⟩ := by
        have := hcyl s (Finset.mem_range.mp hs)
        simpa [Finset.mem_range.mp hs] using this
      exact Finset.mem_biUnion.mpr ⟨⟨s, Finset.mem_range.mp hs⟩, Finset.mem_univ _, hws ▸ his⟩
  have hdisj : Set.PairwiseDisjoint (good : Set (Fin t → α)) (cylSet t) := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne
    funext s
    have hw1 : ω s.val = v₁ s := by
      simpa [cylSet, s.isLt] using h1 s.val (Finset.mem_range.mpr s.isLt)
    have hw2 : ω s.val = v₂ s := by
      simpa [cylSet, s.isLt] using h2 s.val (Finset.mem_range.mpr s.isLt)
    exact hw1.symm.trans hw2
  rw [hunion, measure_biUnion_finset hdisj fun v _ ↦ by
    exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete]
  refine Finset.sum_congr rfl fun v _ ↦ iidMeasure_cylSet μ t v

/-- One-step Markov recurrence for the uncollected tail probability. -/
theorem iidMeasure_uncollectedEvent_succ [Fintype α] {n : ℕ} (μ : PMF α)
    (revealed : α → Finset (Fin n)) (U : Finset (Fin n)) (t : ℕ) :
    iidMeasure μ (uncollectedEvent revealed U (t + 1)) =
      ∑ a : α, μ a * iidMeasure μ (uncollectedEvent revealed (U \ revealed a) t) := by
  classical
  rw [iidMeasure_uncollectedEvent_eq_sum]
  simp_rw [iidMeasure_uncollectedEvent_eq_sum, Finset.mul_sum]
  let S : Finset (Sigma fun _ : α ↦ Fin t → α) :=
    (Finset.univ : Finset α).sigma fun a ↦
      Finset.univ.filter fun v : Fin t → α ↦
        ¬ U \ revealed a ⊆ (Finset.univ : Finset (Fin t)).biUnion fun s ↦ revealed (v s)
  have hsigma :
      (∑ a : α, ∑ v ∈ Finset.univ.filter (fun v : Fin t → α ↦
          ¬ U \ revealed a ⊆ (Finset.univ : Finset (Fin t)).biUnion fun s ↦ revealed (v s)),
          μ a * ∏ s : Fin t, μ (v s)) =
        ∑ p ∈ S, μ p.1 * ∏ s : Fin t, μ (p.2 s) :=
    (Finset.sum_sigma (Finset.univ : Finset α)
      (fun a ↦ Finset.univ.filter fun v : Fin t → α ↦
        ¬ U \ revealed a ⊆ (Finset.univ : Finset (Fin t)).biUnion fun s ↦ revealed (v s))
      (fun p ↦ μ p.1 * ∏ s : Fin t, μ (p.2 s))).symm
  rw [hsigma]
  refine Finset.sum_bij (fun w _ ↦ ⟨w 0, Fin.tail w⟩) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
    intro hsub
    apply hw
    intro i hi
    by_cases h0 : i ∈ revealed (w 0)
    · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, h0⟩
    · have hi' : i ∈ U \ revealed (w 0) := Finset.mem_sdiff.mpr ⟨hi, h0⟩
      obtain ⟨s, -, his⟩ := Finset.mem_biUnion.mp (hsub hi')
      exact Finset.mem_biUnion.mpr ⟨s.succ, Finset.mem_univ _, his⟩
  · intro w₁ _ w₂ _ h
    have h0 : w₁ 0 = w₂ 0 := congrArg Sigma.fst h
    have ht : Fin.tail w₁ = Fin.tail w₂ := by
      have := congrArg Sigma.snd h
      simpa using this
    rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂, h0, ht]
  · rintro ⟨a, v⟩ hp
    simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    refine ⟨Fin.cons a v, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hsub
    apply hp
    intro i hi
    obtain ⟨hiU, hia⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨s, -, his⟩ := Finset.mem_biUnion.mp (hsub hiU)
    cases s using Fin.cases with
    | zero => exact absurd (by simpa using his) hia
    | succ s' => exact Finset.mem_biUnion.mpr ⟨s', Finset.mem_univ _, by simpa using his⟩
  · intro w _
    exact Fin.prod_univ_succ (fun s ↦ μ (w s))

/-! ### Weighted Coupon Collector (Equations (1)–(2), Berenbrink & Sauerwald Lemma 3.2) -/

private lemma tsum_ennreal_pow_eq_inv {p : ℝ≥0∞} (hp : p ≤ 1) :
    ∑' t : ℕ, (1 - p) ^ t = p⁻¹ := by
  rw [ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top hp]

private lemma tsum_ennreal_eq_zero_add (f : ℕ → ℝ≥0∞) :
    ∑' t : ℕ, f t = f 0 + ∑' t : ℕ, f (t + 1) := by
  classical
  rw [tsum_eq_add_tsum_ite 0]
  congr 1
  symm
  have h1 := Nat.succ_injective.tsum_eq
    (f := fun t : ℕ ↦ @ite ℝ≥0∞ (t = 0) (Classical.propDecidable _) 0 (f t)) (by
      intro t ht
      cases t with
      | zero => simp at ht
      | succ m => exact ⟨m, rfl⟩)
  refine Eq.trans ?_ h1
  exact tsum_congr fun m ↦ by simp

private lemma tsum_ennreal_eq_sum_add_nat_add (f : ℕ → ℝ≥0∞) (k : ℕ) :
    ∑' t : ℕ, f t = (∑ t ∈ Finset.range k, f t) + ∑' t : ℕ, f (t + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_assoc, ih]
    congr 1
    rw [tsum_ennreal_eq_zero_add (fun t ↦ f (t + k)), zero_add]
    congr 1
    exact tsum_congr fun t ↦ by congr 1; omega

private lemma tsum_ennreal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    ∑' t : ℕ, ∑ i ∈ s, f i t = ∑ i ∈ s, ∑' t : ℕ, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [tsum_add, ih]

/-- Lower bound for any collection process (`Equation (1)` LHS, `main.tex:415`): if coordinate `i₀`
is revealed with probability `p₁`, then `p₁⁻¹ ≤ expectedCollectionTime`. -/
theorem inv_hitProb_le_expectedCollectionTime {n : ℕ} (μ : PMF α)
    (revealed : α → Finset (Fin n)) (i₀ : Fin n) :
    (hitProb μ revealed i₀)⁻¹ ≤ expectedCollectionTime μ revealed Finset.univ := by
  have hle1 : hitProb μ revealed i₀ ≤ 1 := by
    calc
      hitProb μ revealed i₀ ≤ μ.toMeasure Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hmiss : missProb μ revealed i₀ = 1 - hitProb μ revealed i₀ :=
    ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top
      ((add_comm _ _).trans (hitProb_add_missProb μ revealed i₀))
  rw [← tsum_ennreal_pow_eq_inv hle1, expectedCollectionTime_eq_tsum]
  refine tsum_le_tsum fun t ↦ ?_
  rw [← hmiss, ← iidMeasure_uncollectedEvent_singleton]
  exact measure_mono fun ω hω hsub ↦ hω (by
    intro j hj
    exact hsub (Finset.mem_univ j))

/-- Single-coupon revelation map on `Fin (n + 1)`: `Fin.castSucc i` reveals `{i}`, while
`Fin.last n` reveals `∅` (allowing `∑_{i < n} p_i ≤ 1`). -/
def singleCouponRevealed {n : ℕ} (k : Fin (n + 1)) : Finset (Fin n) :=
  if h : k.val < n then {⟨k.val, h⟩} else ∅

private lemma singleCouponRevealed_castSucc {n : ℕ} (i : Fin n) :
    singleCouponRevealed (Fin.castSucc i) = {i} := by
  simp [singleCouponRevealed, i.isLt]

private lemma singleCouponRevealed_last {n : ℕ} :
    singleCouponRevealed (Fin.last n) = ∅ := by
  simp [singleCouponRevealed]

/-- **Weighted Coupon Collector upper bound (`Equation (1)` RHS, Berenbrink & Sauerwald Lemma 3.2,
`main.tex:413-416`)**: for a single-coupon distribution `μ : PMF (Fin (n + 1))` where every
coupon `i ∈ U` has probability at least `p₁ > 0`, `E(U) ≤ H(|U|) / p₁`. -/
theorem weighted_coupon_collector_upper_ennreal {n : ℕ} (μ : PMF (Fin (n + 1)))
    {p₁ : ℝ} (hp₁ : 0 < p₁) (hmin : ∀ i : Fin n, ENNReal.ofReal p₁ ≤ μ (Fin.castSucc i))
    (U : Finset (Fin n)) :
    expectedCollectionTime μ singleCouponRevealed U ≤
      ENNReal.ofReal ((harmonic U.card : ℝ) / p₁) := by
  classical
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | _ k ih =>
    cases k with
    | zero =>
      have hU : U = ∅ := Finset.card_eq_zero.mp hcard
      subst hU
      have hzero : expectedCollectionTime μ singleCouponRevealed ∅ = 0 := by
        rw [expectedCollectionTime_eq_tsum]
        simp [uncollectedEvent]
      rw [hzero]
      exact zero_le
    | succ m =>
      have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
      set S : ℝ≥0∞ := ∑ i ∈ U, μ (Fin.castSucc i)
      have hS_ge : ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * p₁) ≤ S := by
        calc
          ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * p₁)
              = ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal p₁ := by
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
          _ = ∑ _i ∈ U, ENNReal.ofReal p₁ := by
                rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ ≤ ∑ i ∈ U, μ (Fin.castSucc i) := Finset.sum_le_sum fun i _ ↦ hmin i
      have hS_pos : 0 < S :=
        lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hS_ge
      have hS_le_one : S ≤ 1 := by
        calc
          ∑ i ∈ U, μ (Fin.castSucc i) = ∑ o ∈ U.image Fin.castSucc, μ o :=
            (Finset.sum_image fun _ _ _ _ h ↦ Fin.castSucc_injective n h).symm
          _ ≤ ∑' o : Fin (n + 1), μ o := sum_le_tsum _
          _ = 1 := μ.tsum_coe
      have hS_ne_top : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hS_le_one
      have hE_ne_top : expectedCollectionTime μ singleCouponRevealed U ≠ ⊤ := by
        have hsum_ub : expectedCollectionTime μ singleCouponRevealed U ≤
            ∑ i ∈ U, expectedCollectionTime μ singleCouponRevealed {i} := by
          rw [expectedCollectionTime_eq_tsum]
          simp_rw [expectedCollectionTime_eq_tsum]
          rw [← tsum_ennreal_finset_sum]
          refine tsum_le_tsum fun t ↦ ?_
          have hun : uncollectedEvent singleCouponRevealed U t ⊆
              ⋃ i ∈ U, uncollectedEvent singleCouponRevealed {i} t := by
            intro ω hω
            have : ∃ i ∈ U, i ∉ collected singleCouponRevealed ω t := by
              by_contra hall
              push Not at hall
              exact hω fun i hi ↦ hall i hi
            obtain ⟨i, hiU, hinot⟩ := this
            exact Set.mem_biUnion hiU fun hsub ↦ hinot (hsub (Finset.mem_singleton_self i))
          exact (measure_mono hun).trans (measure_biUnion_finset_le U _)
        refine ne_top_of_le_ne_top ?_ hsum_ub
        refine ENNReal.sum_ne_top.mpr fun i _ ↦ ?_
        rw [expectedCollectionTime_eq_tsum]
        simp_rw [iidMeasure_uncollectedEvent_singleton]
        have hhit_eq : hitProb μ singleCouponRevealed i = μ (Fin.castSucc i) := by
          have hset : {a : Fin (n + 1) | i ∈ singleCouponRevealed a} = {Fin.castSucc i} := by
            ext a
            refine Fin.lastCases ?_ ?_ a
            · simp [singleCouponRevealed_last, (Fin.castSucc_ne_last i).symm]
            · intro j
              simp [singleCouponRevealed_castSucc, Fin.castSucc_inj, eq_comm]
          rw [hitProb, hset, μ.toMeasure_apply_singleton _ MeasurableSet.of_discrete]
        have hhit_pos : 0 < hitProb μ singleCouponRevealed i := by
          rw [hhit_eq]
          exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hp₁) (hmin i)
        have hhit_le : hitProb μ singleCouponRevealed i ≤ 1 := by
          calc
            hitProb μ singleCouponRevealed i ≤ μ.toMeasure Set.univ :=
              measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        have hmiss_eq : missProb μ singleCouponRevealed i = 1 - hitProb μ singleCouponRevealed i :=
          ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top
            ((add_comm _ _).trans (hitProb_add_missProb μ singleCouponRevealed i))
        rw [hmiss_eq, tsum_ennreal_pow_eq_inv hhit_le]
        exact ENNReal.inv_ne_top.mpr hhit_pos.ne'
      have hq0 : iidMeasure μ (uncollectedEvent singleCouponRevealed U 0) = 1 := by
        have huniv : uncollectedEvent singleCouponRevealed U 0 = Set.univ := by
          ext ω
          simp [uncollectedEvent, collected, Finset.nonempty_iff_ne_empty.mp hUne]
        rw [huniv, measure_univ]
      have hrec_step : ∀ t : ℕ,
          iidMeasure μ (uncollectedEvent singleCouponRevealed U (t + 1)) =
            (1 - S) * iidMeasure μ (uncollectedEvent singleCouponRevealed U t) +
              ∑ i ∈ U, μ (Fin.castSucc i) *
                iidMeasure μ (uncollectedEvent singleCouponRevealed (U.erase i) t) := by
        intro t
        rw [iidMeasure_uncollectedEvent_succ]
        let f : Fin (n + 1) → ℝ≥0∞ := fun a ↦
          μ a * iidMeasure μ (uncollectedEvent singleCouponRevealed (U \ singleCouponRevealed a) t)
        let miss : Finset (Fin (n + 1)) :=
          Finset.univ.filter (fun a ↦ a ∉ U.image Fin.castSucc)
        have hsplit : ∑ a : Fin (n + 1), f a =
            (∑ a ∈ miss, f a) + ∑ a ∈ U.image Fin.castSucc, f a := by
          have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n + 1)))
            (fun a ↦ a ∈ U.image Fin.castSucc) f).symm
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at hpart
          exact hpart.trans (add_comm _ _)
        change ∑ a : Fin (n + 1), f a = _
        rw [hsplit]
        have h1 : ∑ a ∈ miss, f a =
            (1 - S) * iidMeasure μ (uncollectedEvent singleCouponRevealed U t) := by
          have hconst : ∀ a ∈ miss, U \ singleCouponRevealed a = U := by
            intro a
            refine Fin.lastCases ?_ ?_ a
            · intro _
              simp [singleCouponRevealed_last]
            · intro j ha
              have hnot : Fin.castSucc j ∉ U.image Fin.castSucc := (Finset.mem_filter.mp ha).2
              have hjU : j ∉ U := fun h ↦ hnot (Finset.mem_image.mpr ⟨j, h, rfl⟩)
              ext r
              simp only [Finset.mem_sdiff, singleCouponRevealed_castSucc, Finset.mem_singleton]
              exact ⟨fun h ↦ h.1, fun hr ↦ ⟨hr, fun hEq ↦ hjU (hEq ▸ hr)⟩⟩
          calc
            ∑ a ∈ miss, f a
                = ∑ a ∈ miss, μ a * iidMeasure μ (uncollectedEvent singleCouponRevealed U t) := by
                  refine Finset.sum_congr rfl fun a ha ↦ by simp only [f, hconst a ha]
            _ = (∑ a ∈ miss, μ a) *
                  iidMeasure μ (uncollectedEvent singleCouponRevealed U t) :=
                  (Finset.sum_mul ..).symm
            _ = (1 - S) * iidMeasure μ (uncollectedEvent singleCouponRevealed U t) := by
                  congr 1
                  have htot : (∑ a ∈ U.image Fin.castSucc, μ a) + ∑ a ∈ miss, μ a = 1 := by
                    have hsum1 : ∑ a : Fin (n + 1), μ a = 1 := by
                      rw [← (hasSum_fintype μ).tsum_eq]
                      exact μ.tsum_coe
                    have hpart := Finset.sum_filter_add_sum_filter_not
                      (Finset.univ : Finset (Fin (n + 1))) (fun a ↦ a ∈ U.image Fin.castSucc) μ
                    rw [hsum1, Finset.filter_mem_eq_inter, Finset.univ_inter] at hpart
                    exact hpart
                  have hS_img : ∑ a ∈ U.image Fin.castSucc, μ a = S :=
                    Finset.sum_image fun _ _ _ _ h ↦ Fin.castSucc_injective n h
                  rw [hS_img] at htot
                  exact ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top ((add_comm _ _).trans htot)
        have h2 : ∑ a ∈ U.image Fin.castSucc, f a =
            ∑ i ∈ U, μ (Fin.castSucc i) *
              iidMeasure μ (uncollectedEvent singleCouponRevealed (U.erase i) t) := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castSucc_injective n h]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsdiff : U \ singleCouponRevealed (Fin.castSucc i) = U.erase i := by
            ext j
            simp [singleCouponRevealed_castSucc, Finset.mem_erase, and_comm]
          simp only [f, hsdiff]
        rw [h1, h2]
      have hrec_E : expectedCollectionTime μ singleCouponRevealed U =
          1 + (1 - S) * expectedCollectionTime μ singleCouponRevealed U +
            ∑ i ∈ U, μ (Fin.castSucc i) *
              expectedCollectionTime μ singleCouponRevealed (U.erase i) := by
        calc
          expectedCollectionTime μ singleCouponRevealed U
              = ∑' t : ℕ, iidMeasure μ (uncollectedEvent singleCouponRevealed U t) :=
                expectedCollectionTime_eq_tsum μ singleCouponRevealed U
          _ = 1 + ∑' t : ℕ,
                ((1 - S) * iidMeasure μ (uncollectedEvent singleCouponRevealed U t) +
                  ∑ i ∈ U, μ (Fin.castSucc i) *
                    iidMeasure μ (uncollectedEvent singleCouponRevealed (U.erase i) t)) := by
                rw [tsum_ennreal_eq_zero_add, hq0]
                congr 1
                exact tsum_congr hrec_step
          _ = 1 + ((1 - S) * expectedCollectionTime μ singleCouponRevealed U +
                ∑ i ∈ U, μ (Fin.castSucc i) *
                  expectedCollectionTime μ singleCouponRevealed (U.erase i)) := by
                rw [tsum_add, ENNReal.tsum_mul_left, tsum_ennreal_finset_sum]
                simp_rw [ENNReal.tsum_mul_left, ← expectedCollectionTime_eq_tsum]
          _ = 1 + (1 - S) * expectedCollectionTime μ singleCouponRevealed U +
                ∑ i ∈ U, μ (Fin.castSucc i) *
                  expectedCollectionTime μ singleCouponRevealed (U.erase i) := by
                rw [add_assoc]
      have hSE : S * expectedCollectionTime μ singleCouponRevealed U =
          1 + ∑ i ∈ U, μ (Fin.castSucc i) *
            expectedCollectionTime μ singleCouponRevealed (U.erase i) := by
        have hadd : (1 - S) * expectedCollectionTime μ singleCouponRevealed U +
            S * expectedCollectionTime μ singleCouponRevealed U =
            expectedCollectionTime μ singleCouponRevealed U := by
          rw [← add_mul, tsub_add_cancel_of_le hS_le_one, one_mul]
        have hfin_term : (1 - S) * expectedCollectionTime μ singleCouponRevealed U ≠ ⊤ :=
          ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) hE_ne_top
        have heq : (1 - S) * expectedCollectionTime μ singleCouponRevealed U +
            S * expectedCollectionTime μ singleCouponRevealed U =
            (1 - S) * expectedCollectionTime μ singleCouponRevealed U +
              (1 + ∑ i ∈ U, μ (Fin.castSucc i) *
                expectedCollectionTime μ singleCouponRevealed (U.erase i)) := by
          calc
            (1 - S) * expectedCollectionTime μ singleCouponRevealed U +
                S * expectedCollectionTime μ singleCouponRevealed U
                = expectedCollectionTime μ singleCouponRevealed U := hadd
            _ = 1 + (1 - S) * expectedCollectionTime μ singleCouponRevealed U +
                  ∑ i ∈ U, μ (Fin.castSucc i) *
                    expectedCollectionTime μ singleCouponRevealed (U.erase i) := hrec_E
            _ = (1 - S) * expectedCollectionTime μ singleCouponRevealed U +
                  (1 + ∑ i ∈ U, μ (Fin.castSucc i) *
                    expectedCollectionTime μ singleCouponRevealed (U.erase i)) := by ac_rfl
        exact (ENNReal.add_right_inj hfin_term).mp heq
      have hih_sum : ∑ i ∈ U, μ (Fin.castSucc i) *
            expectedCollectionTime μ singleCouponRevealed (U.erase i) ≤
          S * ENNReal.ofReal ((harmonic m : ℝ) / p₁) := by
        calc
          ∑ i ∈ U, μ (Fin.castSucc i) *
              expectedCollectionTime μ singleCouponRevealed (U.erase i)
              ≤ ∑ i ∈ U, μ (Fin.castSucc i) * ENNReal.ofReal ((harmonic m : ℝ) / p₁) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hcard' : (U.erase i).card = m := by
                  rw [Finset.card_erase_of_mem hi, hcard]
                  omega
                gcongr
                exact ih m (by omega) (U.erase i) hcard'
          _ = S * ENNReal.ofReal ((harmonic m : ℝ) / p₁) := (Finset.sum_mul ..).symm
      have hSE_le : S * expectedCollectionTime μ singleCouponRevealed U ≤
          S * ENNReal.ofReal ((harmonic (m + 1) : ℝ) / p₁) := by
        have h1_le : (1 : ℝ≥0∞) ≤ S * ENNReal.ofReal (1 / (((m + 1 : ℕ) : ℝ) * p₁)) := by
          have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * p₁ := by positivity
          calc
            (1 : ℝ≥0∞) = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * p₁) *
                ENNReal.ofReal (1 / (((m + 1 : ℕ) : ℝ) * p₁)) := by
              rw [← ENNReal.ofReal_mul hm1.le, mul_one_div_cancel hm1.ne', ENNReal.ofReal_one]
            _ ≤ S * ENNReal.ofReal (1 / (((m + 1 : ℕ) : ℝ) * p₁)) := by gcongr
        have hharm_succ : (harmonic (m + 1) : ℝ) / p₁ =
            1 / (((m + 1 : ℕ) : ℝ) * p₁) + (harmonic m : ℝ) / p₁ := by
          rw [harmonic_succ]
          push_cast
          field_simp [hp₁.ne']
          ring
        have hnonneg1 : 0 ≤ 1 / (((m + 1 : ℕ) : ℝ) * p₁) := by positivity
        have hnonneg2 : 0 ≤ (harmonic m : ℝ) / p₁ := by
          have hqnn : (0 : ℚ) ≤ harmonic m := by
            rw [harmonic]
            exact Finset.sum_nonneg fun i _ ↦ by positivity
          have : (0 : ℝ) ≤ (harmonic m : ℝ) := by exact_mod_cast hqnn
          positivity
        rw [hSE, hharm_succ, ENNReal.ofReal_add hnonneg1 hnonneg2, mul_add]
        exact add_le_add h1_le hih_sum
      exact (ENNReal.mul_le_mul_iff_right hS_pos.ne' hS_ne_top).mp hSE_le

/-- **Equations (1) and (2) (`main.tex:415-420`, Berenbrink & Sauerwald Lemma 3.2)**:
for a single-coupon distribution `μ : PMF (Fin (n + 1))` whose rarest coupon `i₀` has
probability `p₁ > 0` (`∀ i, p₁ ≤ μ (Fin.castSucc i)`), the expected number of rounds `E` satisfies
`1 / p₁ ≤ E ≤ H(n) / p₁ ≤ (log n + 1) / p₁`. -/
theorem weighted_coupon_collector_bounds {n : ℕ} (μ : PMF (Fin (n + 1)))
    {p₁ : ℝ} (hp₁ : 0 < p₁) (hmin : ∀ i : Fin n, ENNReal.ofReal p₁ ≤ μ (Fin.castSucc i))
    (i₀ : Fin n) (hi₀ : μ (Fin.castSucc i₀) = ENNReal.ofReal p₁) :
    let E := (expectedCollectionTime μ singleCouponRevealed Finset.univ).toReal
    1 / p₁ ≤ E ∧ E ≤ (harmonic n : ℝ) / p₁ ∧ E ≤ (Real.log n + 1) / p₁ := by
  have hub_enn : expectedCollectionTime μ singleCouponRevealed Finset.univ ≤
      ENNReal.ofReal ((harmonic n : ℝ) / p₁) := by
    simpa [Fintype.card_fin] using
      weighted_coupon_collector_upper_ennreal μ hp₁ hmin Finset.univ
  have hfin : expectedCollectionTime μ singleCouponRevealed Finset.univ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hub_enn
  have hharm_nn : (0 : ℝ) ≤ (harmonic n : ℝ) := by
    have : (0 : ℚ) ≤ harmonic n := by
      rw [harmonic]
      exact Finset.sum_nonneg fun i _ ↦ by positivity
    exact_mod_cast this
  have hub1 : (expectedCollectionTime μ singleCouponRevealed Finset.univ).toReal ≤
      (harmonic n : ℝ) / p₁ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hub_enn
    rwa [ENNReal.toReal_ofReal (div_nonneg hharm_nn hp₁.le)] at this
  have hub2 : (expectedCollectionTime μ singleCouponRevealed Finset.univ).toReal ≤
      (Real.log n + 1) / p₁ := by
    refine hub1.trans ?_
    have hlog := harmonic_le_one_add_log n
    exact div_le_div_of_nonneg_right (by linarith) hp₁.le
  have hlb : 1 / p₁ ≤ (expectedCollectionTime μ singleCouponRevealed Finset.univ).toReal := by
    have hhit_eq : hitProb μ singleCouponRevealed i₀ = ENNReal.ofReal p₁ := by
      have hset : {a : Fin (n + 1) | i₀ ∈ singleCouponRevealed a} = {Fin.castSucc i₀} := by
        ext a
        refine Fin.lastCases ?_ ?_ a
        · simp [singleCouponRevealed_last, (Fin.castSucc_ne_last i₀).symm]
        · intro j
          simp [singleCouponRevealed_castSucc, Fin.castSucc_inj, eq_comm]
      rw [hitProb, hset, μ.toMeasure_apply_singleton _ MeasurableSet.of_discrete, hi₀]
    have hinv := inv_hitProb_le_expectedCollectionTime μ singleCouponRevealed i₀
    rw [hhit_eq] at hinv
    have := ENNReal.toReal_mono hfin hinv
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp₁.le, ← one_div] at this
    exact this
  exact ⟨hlb, hub1, hub2⟩

/-! ### General Multi-Error Accumulation Bound and Theorem 8 (`th-acc`) -/

/-- General multi-coupon tail-sum upper bound: for ANY distribution `μ : PMF α` and arbitrary
subset-revelation map `revealed : α → Finset (Fin n)` (with arbitrary within-round correlations)
where every coordinate `i : Fin n` (`1 ≤ n`) is revealed with probability at least `p₁ > 0`,
`E ≤ (log n + 2) / p₁`. -/
theorem multi_coupon_expected_le {n : ℕ} (hn : 1 ≤ n) (μ : PMF α)
    (revealed : α → Finset (Fin n)) {p₁ : ℝ} (hp₁ : 0 < p₁)
    (hmin : ∀ i : Fin n, ENNReal.ofReal p₁ ≤ hitProb μ revealed i) :
    expectedCollectionTime μ revealed Finset.univ ≤
      ENNReal.ofReal ((Real.log n + 2) / p₁) := by
  have hp₁_le : p₁ ≤ 1 := by
    have h1 : ENNReal.ofReal p₁ ≤ 1 := by
      calc
        ENNReal.ofReal p₁ ≤ hitProb μ revealed ⟨0, hn⟩ := hmin ⟨0, hn⟩
        _ ≤ μ.toMeasure Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    exact ENNReal.ofReal_le_one.mp h1
  have htail_le : ∀ t : ℕ, iidMeasure μ (uncollectedEvent revealed Finset.univ t) ≤
      ENNReal.ofReal ((n : ℝ) * (1 - p₁) ^ t) := by
    intro t
    have hun : uncollectedEvent revealed Finset.univ t ⊆
        ⋃ i : Fin n, uncollectedEvent revealed {i} t := by
      intro ω hω
      have : ∃ i : Fin n, i ∉ collected revealed ω t := by
        by_contra hall
        push Not at hall
        exact hω fun i _ ↦ hall i
      obtain ⟨i, hi⟩ := this
      exact Set.mem_iUnion.mpr ⟨i, fun hsub ↦ hi (hsub (Finset.mem_singleton_self i))⟩
    calc
      iidMeasure μ (uncollectedEvent revealed Finset.univ t)
          ≤ ∑ i : Fin n, iidMeasure μ (uncollectedEvent revealed {i} t) :=
            (measure_mono hun).trans (measure_iUnion_fintype_le _ _)
      _ = ∑ i : Fin n, (missProb μ revealed i) ^ t :=
            Finset.sum_congr rfl fun i _ ↦ iidMeasure_uncollectedEvent_singleton μ revealed i t
      _ ≤ ∑ _i : Fin n, (ENNReal.ofReal (1 - p₁)) ^ t := by
            refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left' ?_ t
            have hle1 : hitProb μ revealed i ≤ 1 := by
              calc
                hitProb μ revealed i ≤ μ.toMeasure Set.univ := measure_mono (Set.subset_univ _)
                _ = 1 := measure_univ
            have hfin : hitProb μ revealed i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle1
            have hmiss : missProb μ revealed i = 1 - hitProb μ revealed i :=
              ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top
                ((add_comm _ _).trans (hitProb_add_missProb μ revealed i))
            rw [hmiss, ENNReal.ofReal_sub 1 hp₁.le, ENNReal.ofReal_one]
            exact tsub_le_tsub_left (hmin i) 1
      _ = ENNReal.ofReal ((n : ℝ) * (1 - p₁) ^ t) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_mul (by positivity)]
            simp
  -- Split the tail sum at t₀ = ⌈log n / p₁⌉₊.
  let t₀ : ℕ := ⌈Real.log n / p₁⌉₊
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have ht₀_ge : Real.log n / p₁ ≤ (t₀ : ℝ) := Nat.le_ceil _
  have ht₀_lt : (t₀ : ℝ) < Real.log n / p₁ + 1 := Nat.ceil_lt_add_one (div_nonneg hlog_nn hp₁.le)
  have hpow_le : (n : ℝ) * (1 - p₁) ^ t₀ ≤ 1 := by
    have h1e : 1 - p₁ ≤ Real.exp (-p₁) := by linarith [Real.add_one_le_exp (-p₁)]
    have hpow1 : (1 - p₁) ^ t₀ ≤ Real.exp (-(t₀ : ℝ) * p₁) := by
      calc
        (1 - p₁) ^ t₀ ≤ (Real.exp (-p₁)) ^ t₀ := pow_le_pow_left₀ (by linarith) h1e t₀
        _ = Real.exp ((t₀ : ℝ) * (-p₁)) := (Real.exp_nat_mul (-p₁) t₀).symm
        _ = Real.exp (-(t₀ : ℝ) * p₁) := by ring_nf
    have hexp : Real.exp (-(t₀ : ℝ) * p₁) ≤ (n : ℝ)⁻¹ := by
      have harg : -(t₀ : ℝ) * p₁ ≤ -Real.log n := by
        have := mul_le_mul_of_nonneg_right ht₀_ge hp₁.le
        rw [div_mul_cancel₀ _ hp₁.ne'] at this
        linarith
      calc
        Real.exp (-(t₀ : ℝ) * p₁) ≤ Real.exp (-Real.log n) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (Real.log n))⁻¹ := Real.exp_neg _
        _ = (n : ℝ)⁻¹ := by rw [Real.exp_log (by positivity)]
    calc
      (n : ℝ) * (1 - p₁) ^ t₀ ≤ (n : ℝ) * (n : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (hpow1.trans hexp) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  rw [expectedCollectionTime_eq_tsum, tsum_ennreal_eq_sum_add_nat_add _ t₀]
  have hhead : ∑ t ∈ Finset.range t₀, iidMeasure μ (uncollectedEvent revealed Finset.univ t) ≤
      (t₀ : ℝ≥0∞) := by
    calc
      ∑ t ∈ Finset.range t₀, iidMeasure μ (uncollectedEvent revealed Finset.univ t)
          ≤ ∑ _t ∈ Finset.range t₀, (1 : ℝ≥0∞) :=
            Finset.sum_le_sum fun t _ ↦ by
              calc
                iidMeasure μ (uncollectedEvent revealed Finset.univ t)
                    ≤ iidMeasure μ Set.univ := measure_mono (Set.subset_univ _)
                _ = 1 := measure_univ
      _ = (t₀ : ℝ≥0∞) := by simp
  have htail : ∑' k : ℕ, iidMeasure μ (uncollectedEvent revealed Finset.univ (k + t₀)) ≤
      ENNReal.ofReal (1 / p₁) := by
    calc
      ∑' k : ℕ, iidMeasure μ (uncollectedEvent revealed Finset.univ (k + t₀))
          ≤ ∑' k : ℕ, ENNReal.ofReal ((n : ℝ) * (1 - p₁) ^ t₀) *
              (ENNReal.ofReal (1 - p₁)) ^ k := by
            refine tsum_le_tsum fun k ↦ (htail_le (k + t₀)).trans_eq ?_
            rw [pow_add, mul_comm ((1 - p₁) ^ k), ← mul_assoc,
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by linarith)]
      _ ≤ ∑' k : ℕ, (1 : ℝ≥0∞) * (ENNReal.ofReal (1 - p₁)) ^ k := by
            refine tsum_le_tsum fun k ↦ ?_
            gcongr
            simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hpow_le
      _ = ∑' k : ℕ, (1 - ENNReal.ofReal p₁) ^ k := by
            simp [ENNReal.ofReal_sub 1 hp₁.le, ENNReal.ofReal_one]
      _ = (ENNReal.ofReal p₁)⁻¹ :=
            tsum_ennreal_pow_eq_inv (ENNReal.ofReal_le_one.mpr hp₁_le)
      _ = ENNReal.ofReal (1 / p₁) := by
            rw [one_div, ENNReal.ofReal_inv_of_pos hp₁]
  calc
    (∑ t ∈ Finset.range t₀, iidMeasure μ (uncollectedEvent revealed Finset.univ t)) +
        ∑' k : ℕ, iidMeasure μ (uncollectedEvent revealed Finset.univ (k + t₀))
        ≤ (t₀ : ℝ≥0∞) + ENNReal.ofReal (1 / p₁) := add_le_add hhead htail
    _ = ENNReal.ofReal ((t₀ : ℝ) + 1 / p₁) := by
          rw [ENNReal.ofReal_add (Nat.cast_nonneg t₀) (by positivity), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((Real.log n + 2) / p₁) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (t₀ : ℝ) + 1 / p₁ ≤ Real.log n / p₁ + 1 + 1 / p₁ := by linarith
          have h2 : Real.log n / p₁ + 1 + 1 / p₁ ≤ (Real.log n + 2) / p₁ := by
            have : (1 : ℝ) ≤ 1 / p₁ := (one_le_div hp₁).mpr hp₁_le
            linarith [show (Real.log n + 2) / p₁ = Real.log n / p₁ + 1 / p₁ + 1 / p₁ by ring]
          exact h1.trans h2

end CollectionTime

/-- Soundness and completeness bridge for Theorem 8: for any sample path `ω` of legitimate client
authentications, once the stochastic stopping time `collectionTime (belowErrorPos x ε) Finset.univ`
is at most `t`, running the passive `accumulate` algorithm on the first `t` observations from
`belowPosValOracle x ε` recovers every coordinate of `x` exactly. -/
theorem accumulate_eq_some_at_collectionTime {n ε : ℕ} (x : Fin n → Fin 2)
    (ω : ℕ → Fin n → Fin 2) {t : ℕ}
    (ht : collectionTime (belowErrorPos x ε) Finset.univ ω ≤ (t : ℕ∞)) :
    ∀ i : Fin n,
      accumulate ((List.ofFn fun k : Fin t ↦ ω k).map (belowPosValOracle x ε)) i = some (x i) := by
  have hsub : Finset.univ ⊆ collected (belowErrorPos x ε) ω t := by
    by_contra hnot
    have hlt : (t : ℕ∞) < collectionTime (belowErrorPos x ε) Finset.univ ω :=
      (lt_collectionTime_iff (belowErrorPos x ε) Finset.univ ω t).mpr hnot
    exact not_lt_of_ge ht hlt
  refine accumulate_eq_some_of_all_revealed x _ fun i ↦ ?_
  have hi : i ∈ collected (belowErrorPos x ε) ω t := hsub (Finset.mem_univ i)
  rcases Finset.mem_biUnion.mp hi with ⟨s, hs, his⟩
  exact ⟨ω s, List.mem_ofFn.mpr ⟨⟨s, Finset.mem_range.mp hs⟩, rfl⟩, his⟩

/-- **Theorem 8 (`th-acc`, `main.tex:423-425`) — non-asymptotic bound**:
for any `x : Fin n → Fin 2` (`1 ≤ n`), threshold `ε`, exponent `α : ℝ`, and client template
distribution `μ : PMF (Fin n → Fin 2)` whose coordinatewise accepted-error probabilities are all
at least `p₁ = n ^ (-α)`, the expected number of passive observations to recover `x` satisfies
`E ≤ n ^ α * (log n + 2)` (and `E ≤ 4 * n ^ α * log n` for `n ≥ 2`). -/
theorem theorem_accumulation_attack {n ε : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (x : Fin n → Fin 2) (μ : PMF (Fin n → Fin 2))
    (hmin : ∀ i : Fin n, ENNReal.ofReal ((n : ℝ) ^ (-α)) ≤ hitProb μ (belowErrorPos x ε) i) :
    let E := (expectedCollectionTime μ (belowErrorPos x ε) Finset.univ).toReal
    expectedCollectionTime μ (belowErrorPos x ε) Finset.univ ≠ ⊤ ∧
    E ≤ (n : ℝ) ^ α * (Real.log n + 2) ∧
    (2 ≤ n → E ≤ 4 * ((n : ℝ) ^ α * Real.log n)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hp₁ : 0 < (n : ℝ) ^ (-α) := Real.rpow_pos_of_pos hn0 (-α)
  have hub_enn := multi_coupon_expected_le hn μ (belowErrorPos x ε) hp₁ hmin
  have hfin : expectedCollectionTime μ (belowErrorPos x ε) Finset.univ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hub_enn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hdiv : (Real.log n + 2) / (n : ℝ) ^ (-α) = (n : ℝ) ^ α * (Real.log n + 2) := by
    rw [Real.rpow_neg hn0.le, div_inv_eq_mul, mul_comm]
  have hub : (expectedCollectionTime μ (belowErrorPos x ε) Finset.univ).toReal ≤
      (n : ℝ) ^ α * (Real.log n + 2) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hub_enn
    rwa [ENNReal.toReal_ofReal (by positivity), hdiv] at this
  refine ⟨hfin, hub, fun hn2 ↦ ?_⟩
  have hlog2 : (2 : ℝ) / 3 ≤ Real.log (n : ℝ) := by
    have hgt : (2 : ℝ) / 3 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hmono : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
    linarith
  have hmul : (n : ℝ) ^ α * (Real.log n + 2) ≤ 4 * ((n : ℝ) ^ α * Real.log n) := by
    have hpow_nn : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg hn0.le α
    nlinarith
  exact hub.trans hmul

/-- **Theorem 8 (`th-acc`, `main.tex:423-425`) — asymptotic Big-$\mathcal{O}$ form**:
for any `α : ℝ` and any family of targets `x n`, thresholds `ε n`, and client distributions `μ n`
with coordinatewise accepted-error probabilities `≥ n ^ (-α)`, the expected observation complexity
is `O(n ^ α * log n)` as `n → ∞`. -/
theorem theorem_accumulation_attack_bigO {α : ℝ}
    (x : ∀ n, Fin n → Fin 2) (ε : ℕ → ℕ) (μ : ∀ n, PMF (Fin n → Fin 2))
    (hmin : ∀ n, 1 ≤ n → ∀ i : Fin n,
      ENNReal.ofReal ((n : ℝ) ^ (-α)) ≤ hitProb (μ n) (belowErrorPos (x n) (ε n)) i) :
    (fun n : ℕ ↦ (expectedCollectionTime (μ n) (belowErrorPos (x n) (ε n)) Finset.univ).toReal)
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ α * Real.log n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  have hle := (theorem_accumulation_attack hn1 (x n) (μ n) (hmin n hn1)).2.2 hn
  have hnn : 0 ≤ (expectedCollectionTime (μ n) (belowErrorPos (x n) (ε n)) Finset.univ).toReal :=
    ENNReal.toReal_nonneg
  have hrhs_nn : 0 ≤ (n : ℝ) ^ α * Real.log n := by
    have hn0 : (0 : ℝ) < n := by positivity
    exact mul_nonneg (Real.rpow_nonneg hn0.le α) (Real.log_nonneg (by exact_mod_cast hn1))
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hrhs_nn]
  exact hle

/-- Intended-domain witness distribution for Theorem 8: uniformly flips one coordinate of `x`. -/
noncomputable def singleBitErrorPMF {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Fin 2) :
    PMF (Fin n → Fin 2) :=
  (PMF.ofFintype (fun _ : Fin n ↦ ((n : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top n))).map (flipCoord x)

/-- Joint non-vacuity witness for Theorem 8: for every `n ≥ 1`, `ε ≥ 1`, `α ≥ 1`, and
`x : Fin n → Fin 2`, `singleBitErrorPMF hn x` is supported on `hammingBall x ε` and achieves
coordinatewise accepted-error probability `1 / n ≥ n ^ (-α)` on every coordinate `i : Fin n`. -/
theorem theorem_accumulation_attack_nonvacuous {n ε : ℕ} (hn : 1 ≤ n) (hε : 1 ≤ ε) {α : ℝ}
    (hα : 1 ≤ α) (x : Fin n → Fin 2) :
    ∀ i : Fin n,
      ENNReal.ofReal ((n : ℝ) ^ (-α)) ≤
        hitProb (singleBitErrorPMF hn x) (belowErrorPos x ε) i := by
  intro i
  have hflip_dist : hammingDist x (flipCoord x i) = 1 := by
    simpa [hammingDist_self] using hammingDist_flipCoord_of_eq x x i rfl
  have hmem : flipCoord x i ∈ {a : Fin n → Fin 2 | i ∈ belowErrorPos x ε a} := by
    simp only [Set.mem_ofPred_eq, belowErrorPos, hflip_dist, hε, ↓reduceIte, mem_errorPositions,
      flipCoord_self]
    exact (flipBit_ne (x i)).symm
  have hge_single : singleBitErrorPMF hn x (flipCoord x i) ≤
      hitProb (singleBitErrorPMF hn x) (belowErrorPos x ε) i := by
    rw [hitProb, ← (singleBitErrorPMF hn x).toMeasure_apply_singleton (flipCoord x i)
      MeasurableSet.of_discrete]
    exact measure_mono (Set.singleton_subset_iff.mpr hmem)
  have hval : ((n : ℝ≥0∞))⁻¹ ≤ singleBitErrorPMF hn x (flipCoord x i) := by
    unfold singleBitErrorPMF
    rw [PMF.map_apply]
    refine le_trans ?_ (le_tsum _ i)
    simp [PMF.ofFintype_apply]
  have hpow : ENNReal.ofReal ((n : ℝ) ^ (-α)) ≤ ((n : ℝ≥0∞))⁻¹ := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hle_real : (n : ℝ) ^ (-α) ≤ (n : ℝ)⁻¹ := by
      calc
        (n : ℝ) ^ (-α) ≤ (n : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = (n : ℝ)⁻¹ := Real.rpow_neg_one (n : ℝ)
    calc
      ENNReal.ofReal ((n : ℝ) ^ (-α)) ≤ ENNReal.ofReal ((n : ℝ)⁻¹) :=
        ENNReal.ofReal_le_ofReal hle_real
      _ = ((n : ℝ≥0∞))⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  exact hpow.trans (hval.trans hge_single)

/-! ### Controlled Fault Attack (`main.tex:432`) -/

/-- **Controlled fault attack (`main.tex:432`)**: if an attacker can induce errors on chosen
blocks of at most `ε` coordinates (`1 ≤ ε`), then `⌈n / ε⌉ = (n + ε - 1) / ε` accepted sessions
suffice to recover every bit of `x : Fin n → Fin 2` via `accumulate`. -/
theorem controlled_fault_attack {n ε : ℕ} (hε : 1 ≤ ε) (x : Fin n → Fin 2) :
    ∃ ys : List (Fin n → Fin 2),
      ys.length = (n + ε - 1) / ε ∧
      (∀ y ∈ ys, hammingDist x y ≤ ε) ∧
      ∀ i : Fin n, accumulate (ys.map (belowPosValOracle x ε)) i = some (x i) := by
  let m : ℕ := (n + ε - 1) / ε
  let blockVec : Fin m → Fin n → Fin 2 := fun k i ↦
    if i.val / ε = k.val then flipBit (x i) else x i
  have hblock_dist : ∀ k : Fin m, hammingDist x (blockVec k) ≤ ε := by
    intro k
    have hsub : errorPositions x (blockVec k) ⊆
        Finset.univ.filter fun i : Fin n ↦ i.val / ε = k.val := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hne
      exact mem_errorPositions.mp hi (by simp [blockVec, hne])
    have hcard_le : (Finset.univ.filter fun i : Fin n ↦ i.val / ε = k.val).card ≤ ε := by
      let f : Fin n → ℕ := fun i ↦ i.val % ε
      have hinj : Set.InjOn f ↑(Finset.univ.filter fun i : Fin n ↦ i.val / ε = k.val) := by
        intro a ha b hb hfab
        have ha' : a.val / ε = k.val := (Finset.mem_filter.mp ha).2
        have hb' : b.val / ε = k.val := (Finset.mem_filter.mp hb).2
        apply Fin.ext
        have hda := Nat.div_add_mod a.val ε
        have hdb := Nat.div_add_mod b.val ε
        rw [ha'] at hda
        rw [hb'] at hdb
        dsimp [f] at hfab
        omega
      have himg : (Finset.univ.filter fun i : Fin n ↦ i.val / ε = k.val).image f ⊆
          Finset.range ε := by
        intro r hr
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
        exact Finset.mem_range.mpr (Nat.mod_lt i.val hε)
      calc
        (Finset.univ.filter fun i : Fin n ↦ i.val / ε = k.val).card
            = ((Finset.univ.filter fun i : Fin n ↦ i.val / ε = k.val).image f).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range ε).card := Finset.card_le_card himg
        _ = ε := Finset.card_range ε
    rw [← card_errorPositions]
    exact (Finset.card_le_card hsub).trans hcard_le
  refine ⟨(List.finRange m).map blockVec, ?_, ?_, ?_⟩
  · simp [m]
  · intro y hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
    exact hblock_dist k
  · apply accumulate_eq_some_of_all_revealed
    intro i
    have hklt : i.val / ε < m := by
      dsimp [m]
      rw [Nat.lt_div_iff_mul_lt hε]
      have hdiv_le : (i.val / ε) * ε ≤ i.val := Nat.div_mul_le_self i.val ε
      have hlt : i.val < n := i.isLt
      have h1 : (i.val / ε + 1) * ε = (i.val / ε) * ε + ε := by ring
      omega
    let k : Fin m := ⟨i.val / ε, hklt⟩
    refine ⟨blockVec k, List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩, ?_⟩
    simp only [belowErrorPos, hblock_dist k, ↓reduceIte, mem_errorPositions, blockVec, k]
    exact (flipBit_ne (x i)).symm

/-! ### Remark 3.2.1 (`main.tex:434-436`): Non-Binary Integer Difference Ambiguity -/

/-- Counterexample (a) to the literal Remark 3.2.1 (`main.tex:435`): for all `2 ≤ q` and
`a, b : Fin q`, `(a : ℤ) - (b : ℤ)` can never equal `2 * (q - 1)`. -/
theorem remark_nonbinary_two_mul_impossible {q : ℕ} (hq : 2 ≤ q) (a b : Fin q) :
    (a : ℤ) - (b : ℤ) ≠ 2 * ((q : ℤ) - 1) := by
  have ha := a.isLt
  have hb := b.isLt
  omega

/-- Counterexample (b) to the literal Remark 3.2.1 (`main.tex:435`): `δ = q - 1` satisfies
`δ ≠ -q + 1` and `δ ≠ 2 * (q - 1)`, yet leaves no ambiguity because it uniquely forces
`a = q - 1` (and `b = 0`). -/
theorem remark_nonbinary_upper_unique {q : ℕ} (hq : 2 ≤ q) :
    ((q : ℤ) - 1 ≠ -(q : ℤ) + 1) ∧
    ((q : ℤ) - 1 ≠ 2 * ((q : ℤ) - 1)) ∧
    ∀ a b : Fin q, (a : ℤ) - (b : ℤ) = (q : ℤ) - 1 → a = ⟨q - 1, by omega⟩ := by
  refine ⟨by omega, by omega, fun a b hab ↦ ?_⟩
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  change a.val = q - 1
  omega

/-- Sharp characterization of Remark 3.2.1 (`main.tex:434-436`): for `2 ≤ q` and any attainable
integer difference `δ ∈ [-(q - 1), q - 1]`, `a : Fin q` is uniquely determined by
`(a : ℤ) - (b : ℤ) = δ` iff `δ = -(q - 1)` (forcing `a = 0`) or `δ = q - 1` (forcing `a = q - 1`).
For all strictly interior values `-(q - 1) < δ < q - 1`, there exist at least two distinct
solutions `a₁ ≠ a₂`. -/
theorem remark_nonbinary_unique_iff {q : ℕ} (hq : 2 ≤ q) {δ : ℤ}
    (hlo : -((q : ℤ) - 1) ≤ δ) (hhi : δ ≤ (q : ℤ) - 1) :
    (∃! a : Fin q, ∃ b : Fin q, (a : ℤ) - (b : ℤ) = δ) ↔
      δ = -((q : ℤ) - 1) ∨ δ = (q : ℤ) - 1 := by
  constructor
  · intro ⟨a₀, _, huniq⟩
    by_contra hnot
    push Not at hnot
    have hgt : -((q : ℤ) - 1) < δ := lt_of_le_of_ne hlo (Ne.symm hnot.1)
    have hlt : δ < (q : ℤ) - 1 := lt_of_le_of_ne hhi hnot.2
    by_cases hδ : 0 ≤ δ
    · let a₁ : Fin q := ⟨δ.toNat, by omega⟩
      let b₁ : Fin q := ⟨0, by omega⟩
      let a₂ : Fin q := ⟨δ.toNat + 1, by omega⟩
      let b₂ : Fin q := ⟨1, by omega⟩
      have h1 : a₁ = a₀ := huniq a₁ ⟨b₁, by simp [a₁, b₁]; omega⟩
      have h2 : a₂ = a₀ := huniq a₂ ⟨b₂, by simp [a₂, b₂]; omega⟩
      have heq := congrArg Fin.val (h1.trans h2.symm)
      simp [a₁, a₂] at heq
    · let a₁ : Fin q := ⟨0, by omega⟩
      let b₁ : Fin q := ⟨(-δ).toNat, by omega⟩
      let a₂ : Fin q := ⟨1, by omega⟩
      let b₂ : Fin q := ⟨(-δ).toNat + 1, by omega⟩
      have h1 : a₁ = a₀ := huniq a₁ ⟨b₁, by simp [a₁, b₁]; omega⟩
      have h2 : a₂ = a₀ := huniq a₂ ⟨b₂, by simp [a₂, b₂]; omega⟩
      have heq := congrArg Fin.val (h1.trans h2.symm)
      simp [a₁, a₂] at heq
  · rintro (rfl | rfl)
    · refine ⟨⟨0, by omega⟩, ⟨⟨q - 1, by omega⟩, by simp; omega⟩, ?_⟩
      rintro a ⟨b, hab⟩
      have ha := a.isLt
      have hb := b.isLt
      apply Fin.ext
      change a.val = 0
      omega
    · refine ⟨⟨q - 1, by omega⟩, ⟨⟨0, by omega⟩, by simp; omega⟩, ?_⟩
      rintro a ⟨b, hab⟩
      have ha := a.isLt
      have hb := b.isLt
      apply Fin.ext
      change a.val = q - 1
      omega

end Papers.arxiv_2307_13717
