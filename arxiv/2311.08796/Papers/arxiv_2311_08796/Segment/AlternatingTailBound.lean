module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nina Gantert, Fabian Michel, Guilherme Reis, "Interacting Edge-Reinforced Random Walks",
arXiv:2311.08796 (v1), https://arxiv.org/abs/2311.08796. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2311_08796.Segment.CanonicalLaw

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary-Atom Combinatorial Tail Bound for Alternating LERRW on $P_3 = \{-1, 0, 1\}$

Outward center-departure times `outwardJumpTime` ($0, 1, 4, 5, \ldots$), outward left-edge
crossing count `outwardLeftCount` ($l_n$) satisfying $w(4n, -1) = 1 + 2 l_n$ almost surely, the
combinatorial double-factorial upper bound on $\mathbb{P}(l_n = j)$, product-ratio bounds via
elementary fourth-power and square telescoping, and the boundary tail estimate
$$\limsup_{n \to \infty}
  \mathbb{P}\!\left(M_n^{\mathrm{alt}} \le \frac{\varepsilon}{\sqrt{n}}\right)
  \le 9 \sqrt{\varepsilon}$$
used to rule out boundary atoms $\{0, 1\}$ of $M_\infty^{\mathrm{alt}}$ under standard Lean
axioms, formalized from Gantert--Michel--Reis (`arXiv:2311.08796v1`, §3.3).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2311_08796

/-! ### Outward Jump Times and Outward Left-Crossing Count $l_n$ -/

/-- Time step `t_k = 4 * (k / 2) + k % 2` of the `k`-th outward jump from the center node `0`
under alternating walker selection (`0, 1, 4, 5, 8, 9, …`). -/
def outwardJumpTime (k : ℕ) : ℕ := 4 * (k / 2) + k % 2
/-- Unfolding identity for `outwardJumpTime`. -/
theorem outwardJumpTime_def (k : ℕ) : outwardJumpTime k = 4 * (k / 2) + k % 2 := by rfl
/-- Even outward jump index `2 * i` occurs at step `4 * i`. -/
@[simp] theorem outwardJumpTime_two_mul (i : ℕ) : outwardJumpTime (2 * i) = 4 * i := by
  rw [outwardJumpTime_def]; omega
/-- Odd outward jump index `2 * i + 1` occurs at step `4 * i + 1`. -/
@[simp] theorem outwardJumpTime_two_mul_add_one (i : ℕ) :
    outwardJumpTime (2 * i + 1) = 4 * i + 1 := by rw [outwardJumpTime_def]; omega
/-- Step separation `outwardJumpTime k + 1 ≤ outwardJumpTime (k + 1)`. -/
theorem outwardJumpTime_succ_le (k : ℕ) :
    outwardJumpTime k + 1 ≤ outwardJumpTime (k + 1) := by simp only [outwardJumpTime_def]; omega
/-- Strict monotonicity of `outwardJumpTime`. -/
theorem outwardJumpTime_strictMono : StrictMono outwardJumpTime :=
  strictMono_nat_of_lt_succ fun k ↦ outwardJumpTime_succ_le k
/-- Active walker at `outwardJumpTime k` (`0` for even `k`, `1` for odd `k`). -/
theorem activeAlternatingWalker_outwardJumpTime (k : ℕ) :
    activeAlternatingWalker (outwardJumpTime k) = if k % 2 = 0 then 0 else 1 := by
  rw [activeAlternatingWalker_def, outwardJumpTime_def]; split_ifs <;> omega

private def outwardLeftPrefix {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (m : ℕ) (ω : Ω) : ℕ :=
  ((Finset.range m).filter fun k ↦
    X (activeAlternatingWalker (outwardJumpTime k)) (outwardJumpTime k + 1) ω = -1).card
private theorem outwardLeftPrefix_zero {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ω : Ω) :
    outwardLeftPrefix X 0 ω = 0 := by simp [outwardLeftPrefix]
private theorem outwardLeftPrefix_succ {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (m : ℕ) (ω : Ω) :
    outwardLeftPrefix X (m + 1) ω = outwardLeftPrefix X m ω +
      if X (activeAlternatingWalker (outwardJumpTime m)) (outwardJumpTime m + 1) ω = -1
      then 1 else 0 := by
  rw [outwardLeftPrefix, Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp), outwardLeftPrefix, add_comm]
  · rfl
private theorem outwardLeftPrefix_le {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (m : ℕ) (ω : Ω) :
    outwardLeftPrefix X m ω ≤ m := by
  simpa [outwardLeftPrefix] using Finset.card_filter_le (Finset.range m) _

/-- Number `l_n` of outward crossings of the left edge `{-1, 0}` during the first `4 * n` steps. -/
def outwardLeftCount {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℕ :=
  outwardLeftPrefix X (2 * n) ω
/-- Unfolding identity for `outwardLeftCount`. -/
theorem outwardLeftCount_def {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    outwardLeftCount X n ω =
      ((Finset.range (2 * n)).filter fun k ↦
        X (activeAlternatingWalker (outwardJumpTime k)) (outwardJumpTime k + 1) ω = -1).card := by
  rfl
/-- At `n = 0`, `outwardLeftCount` is `0`. -/
@[simp] theorem outwardLeftCount_zero {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ω : Ω) :
    outwardLeftCount X 0 ω = 0 := by simp [outwardLeftCount_def]
/-- Upper bound `outwardLeftCount X n ω ≤ 2 * n`. -/
theorem outwardLeftCount_le_two_mul {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    outwardLeftCount X n ω ≤ 2 * n := outwardLeftPrefix_le X (2 * n) ω

private theorem measurableSet_outwardLeftAt {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) {k t : ℕ}
    (hkt : outwardJumpTime k + 1 ≤ t) :
    MeasurableSet[segmentHistory X hX t]
      {ω | X (activeAlternatingWalker (outwardJumpTime k)) (outwardJumpTime k + 1) ω = -1} := by
  rw [segmentHistory_def]
  exact (measurable_coord_multiHistory hX _ hkt) (measurableSet_singleton (-1))

/-- Measurability of `outwardLeftCount X n` with respect to `segmentHistory X hX (4 * n)`. -/
theorem measurable_outwardLeftCount_history {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    Measurable[segmentHistory X hX (4 * n)] (outwardLeftCount X n) := by
  have hsum_eq : outwardLeftCount X n = fun ω ↦ ∑ k ∈ Finset.range (2 * n),
      if X (activeAlternatingWalker (outwardJumpTime k)) (outwardJumpTime k + 1) ω = -1
      then (1 : ℕ) else 0 := by ext ω; rw [outwardLeftCount_def, Finset.card_filter]
  rw [hsum_eq]
  refine Finset.measurable_sum _ fun k hk ↦ ?_
  have hle : outwardJumpTime k + 1 ≤ 4 * n :=
    (outwardJumpTime_succ_le k).trans <|
      (outwardJumpTime_strictMono.monotone (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans_eq
        (outwardJumpTime_two_mul n)
  exact Measurable.ite (measurableSet_outwardLeftAt hX hle) measurable_const measurable_const
/-- Ambient measurability of `outwardLeftCount X n`. -/
theorem measurable_outwardLeftCount {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    Measurable (outwardLeftCount X n) :=
  (measurable_outwardLeftCount_history hX n).mono ((segmentHistory X hX).le (4 * n)) le_rfl

/-! ### Pathwise Crossing Identity and Pre-Jump Weight Bounds -/

private def IsAltTrajectory {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ω : Ω) : Prop :=
  (∀ n : ℕ,
    (X 0 (4 * n) ω = 0 ∧ X 1 (4 * n) ω = 0) ∧
    (|X 0 (4 * n + 1) ω| = 1 ∧ X 1 (4 * n + 1) ω = 0) ∧
    (|X 0 (4 * n + 2) ω| = 1 ∧ |X 1 (4 * n + 2) ω| = 1) ∧
    (X 0 (4 * n + 3) ω = 0 ∧ |X 1 (4 * n + 3) ω| = 1)) ∧
  (∀ t : ℕ,
    let i := activeAlternatingWalker t
    X i (t + 1) ω ∈ ({-1, 0, 1} : Set ℤ) ∧
    (X i (t + 1) ω = X i t ω + 1 ∨ X i (t + 1) ω = X i t ω - 1) ∧
    X (1 - i) (t + 1) ω = X (1 - i) t ω)

private theorem activeAlternatingWalker_four_mul (q : ℕ) :
    activeAlternatingWalker (4 * q) = 0 := by
  rw [activeAlternatingWalker_def]; split_ifs <;> omega
private theorem activeAlternatingWalker_four_mul_add_one (q : ℕ) :
    activeAlternatingWalker (4 * q + 1) = 1 := by
  rw [activeAlternatingWalker_def]; split_ifs <;> omega
private theorem activeAlternatingWalker_four_mul_add_two (q : ℕ) :
    activeAlternatingWalker (4 * q + 2) = 0 := by
  rw [activeAlternatingWalker_def]; split_ifs <;> omega

private theorem isAltTrajectory_weights {Ω : Type*} {X : Fin 2 → ℕ → Ω → ℤ} {ω : Ω}
    (htraj : IsAltTrajectory X ω) (n : ℕ) :
    segmentNatWeight X (4 * n) (-1) ω = 1 + 2 * outwardLeftPrefix X (2 * n) ω ∧
    segmentNatWeight X (4 * n) 0 ω = 1 + 2 * (2 * n - outwardLeftPrefix X (2 * n) ω) := by
  have habs : ∀ z : ℤ, |z| = 1 ↔ z = 1 ∨ z = -1 := fun z ↦ abs_eq (by norm_num)
  rcases htraj with ⟨hpar, hstep⟩
  induction n with
  | zero => simp [outwardLeftPrefix_zero]
  | succ i ih =>
    rcases ih with ⟨ihL, ihR⟩
    rcases hpar i with ⟨⟨hx0_0, hx1_0⟩, ⟨hx0_1, hx1_1⟩, ⟨_, hx1_2⟩, ⟨hx0_3, _⟩⟩
    rcases hpar (i + 1) with ⟨⟨hx0_4, hx1_4⟩, _, _, _⟩
    have hst1 : X 0 (4 * i + 2) ω = X 0 (4 * i + 1) ω := by
      have hs := (hstep (4 * i + 1)).2.2; rwa [activeAlternatingWalker_four_mul_add_one] at hs
    have hst2 : X 1 (4 * i + 3) ω = X 1 (4 * i + 2) ω := by
      have hs := (hstep (4 * i + 2)).2.2; rwa [activeAlternatingWalker_four_mul_add_two] at hs
    rw [habs] at hx0_1 hx1_2
    have hpref : outwardLeftPrefix X (2 * (i + 1)) ω = outwardLeftPrefix X (2 * i) ω +
        (if X 0 (4 * i + 1) ω = -1 then 1 else 0) +
        (if X 1 (4 * i + 2) ω = -1 then 1 else 0) := by
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, outwardLeftPrefix_succ, outwardLeftPrefix_succ,
        outwardJumpTime_two_mul, outwardJumpTime_two_mul_add_one,
        activeAlternatingWalker_four_mul, activeAlternatingWalker_four_mul_add_one]
    have hle_pref : outwardLeftPrefix X (2 * i) ω ≤ 2 * i := outwardLeftPrefix_le X (2 * i) ω
    have hw_step (m : ℕ) (ℓ : ℤ) : segmentNatWeight X (m + 1) ℓ ω = segmentNatWeight X m ℓ ω +
        (if edgeTraversed (X 0 m ω) (X 0 (m + 1) ω) ℓ then 1 else 0) +
        (if edgeTraversed (X 1 m ω) (X 1 (m + 1) ω) ℓ then 1 else 0) := by
      simp only [segmentNatWeight_def, multiCrossingCount_succ, Fin.sum_univ_two]; omega
    rw [show 4 * (i + 1) = 4 * i + 3 + 1 by ring] at hx0_4 hx1_4 ⊢
    simp only [hw_step (4 * i + 3), hw_step (4 * i + 2), hw_step (4 * i + 1), hw_step (4 * i),
      ihL, ihR, hpref, hx0_0, hx1_0, hx1_1, hst1, hx0_3, hst2, hx0_4, hx1_4]
    rcases hx0_1 with h0 | h0 <;> rcases hx1_2 with h1 | h1 <;>
      (rw [h0, h1]; simp only [edgeTraversed_iff]; norm_num; omega)

private theorem isAltTrajectory_preJump_bounds {Ω : Type*} {X : Fin 2 → ℕ → Ω → ℤ} {ω : Ω}
    (htraj : IsAltTrajectory X ω) (k : ℕ) :
    let t := outwardJumpTime k
    let i := activeAlternatingWalker t
    let r := outwardLeftPrefix X k ω
    X i t ω = 0 ∧
    (|X i (t + 1) ω| = 1 ∧ X (1 - i) (t + 1) ω = X (1 - i) t ω) ∧
    segmentWeight X t (-1) ω + segmentWeight X t 0 ω = (t : ℝ) + 2 ∧
    segmentWeight X t (-1) ω ≤ 2 * ((r : ℝ) + 1) - 1 ∧
    segmentWeight X t 0 ω ≤ 2 * (((k - r : ℕ) : ℝ) + 1) - 1 := by
  have habs : ∀ z : ℤ, |z| = 1 ↔ z = 1 ∨ z = -1 := fun z ↦ abs_eq (by norm_num)
  obtain ⟨q, rfl | rfl⟩ : ∃ q, k = 2 * q ∨ k = 2 * q + 1 := ⟨k / 2, by omega⟩
  · obtain ⟨h4L, h4R⟩ := isAltTrajectory_weights htraj q
    rcases htraj with ⟨hpar, hstep⟩
    rcases hpar q with ⟨⟨hx0_0, _⟩, ⟨hx0_1, _⟩, _, _⟩
    have hle_r : outwardLeftPrefix X (2 * q) ω ≤ 2 * q := outwardLeftPrefix_le X (2 * q) ω
    dsimp only; rw [outwardJumpTime_two_mul, activeAlternatingWalker_four_mul]
    have hstay0 : X 1 (4 * q + 1) ω = X 1 (4 * q) ω := by
      have hs := (hstep (4 * q)).2.2; rwa [activeAlternatingWalker_four_mul] at hs
    have hwL : segmentWeight X (4 * q) (-1) ω = 1 + 2 * (outwardLeftPrefix X (2 * q) ω : ℝ) := by
      rw [← cast_segmentNatWeight, h4L]; push_cast; ring
    have hwR : segmentWeight X (4 * q) 0 ω =
        1 + 2 * ((2 * q - outwardLeftPrefix X (2 * q) ω : ℕ) : ℝ) := by
      rw [← cast_segmentNatWeight, h4R]; push_cast; ring
    refine ⟨hx0_0, ⟨hx0_1, hstay0⟩, ?_, by rw [hwL]; linarith, by rw [hwR]; linarith⟩
    rw [hwL, hwR, Nat.cast_sub hle_r]; push_cast; ring
  · obtain ⟨h4L, h4R⟩ := isAltTrajectory_weights htraj q
    rcases htraj with ⟨hpar, hstep⟩
    rcases hpar q with ⟨⟨hx0_0, hx1_0⟩, ⟨hx0_1, hx1_1⟩, ⟨_, hx1_2⟩, _⟩
    have hle_r : outwardLeftPrefix X (2 * q) ω ≤ 2 * q := outwardLeftPrefix_le X (2 * q) ω
    dsimp only; rw [outwardJumpTime_two_mul_add_one, activeAlternatingWalker_four_mul_add_one]
    have hstay1 : X 0 (4 * q + 2) ω = X 0 (4 * q + 1) ω := by
      have hs := (hstep (4 * q + 1)).2.2; rwa [activeAlternatingWalker_four_mul_add_one] at hs
    have hpref : outwardLeftPrefix X (2 * q + 1) ω = outwardLeftPrefix X (2 * q) ω +
        if X 0 (4 * q + 1) ω = -1 then 1 else 0 := by
      rw [outwardLeftPrefix_succ, outwardJumpTime_two_mul, activeAlternatingWalker_four_mul]
    have hw_step (ℓ : ℤ) : segmentNatWeight X (4 * q + 1) ℓ ω =
        segmentNatWeight X (4 * q) ℓ ω +
        (if edgeTraversed (X 0 (4 * q) ω) (X 0 (4 * q + 1) ω) ℓ then 1 else 0) +
        (if edgeTraversed (X 1 (4 * q) ω) (X 1 (4 * q + 1) ω) ℓ then 1 else 0) := by
      simp only [segmentNatWeight_def, multiCrossingCount_succ, Fin.sum_univ_two]; omega
    rw [habs] at hx0_1
    refine ⟨hx1_1, ⟨hx1_2, hstay1⟩, ?_⟩
    rw [← cast_segmentNatWeight X (4 * q + 1) (-1), ← cast_segmentNatWeight X (4 * q + 1) 0,
      hw_step (-1), hw_step 0, h4L, h4R, hpref, hx0_0, hx1_0, hx1_1]
    rcases hx0_1 with h0 | h0 <;> (rw [h0]; simp only [edgeTraversed_iff]; norm_num)
    · rw [show 2 * q + 1 - outwardLeftPrefix X (2 * q) ω =
          (2 * q - outwardLeftPrefix X (2 * q) ω) + 1 by omega]
      push_cast; rw [Nat.cast_sub hle_r]; push_cast; exact ⟨by ring, by linarith, by linarith⟩
    · rw [Nat.cast_sub hle_r]; push_cast; exact ⟨by ring, by linarith, by linarith⟩

/-! ### Deterministic Product Identities and Telescoping Inequalities -/

private def oddProd (j : ℕ) : ℝ := ∏ i ∈ Finset.range j, (2 * ((i : ℝ) + 1) - 1)
private theorem oddProd_succ (j : ℕ) : oddProd (j + 1) = oddProd j * (2 * ((j : ℝ) + 1) - 1) :=
  Finset.prod_range_succ _ j
private noncomputable def outwardDenomProd (m : ℕ) : ℝ :=
  ∏ k ∈ Finset.range m, ((outwardJumpTime k : ℝ) + 2)
private theorem outwardDenomProd_succ (m : ℕ) :
    outwardDenomProd (m + 1) = outwardDenomProd m * ((outwardJumpTime m : ℝ) + 2) :=
  Finset.prod_range_succ _ m
private theorem outwardDenomProd_pos (m : ℕ) : 0 < outwardDenomProd m :=
  Finset.prod_pos fun _ _ ↦ by positivity
private noncomputable def halfOddRatioProd (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, ((2 * ((i : ℝ) + 1) - 1) / (2 * ((i : ℝ) + 1)))
private theorem halfOddRatioProd_succ (j : ℕ) :
    halfOddRatioProd (j + 1) =
      halfOddRatioProd j * ((2 * ((j : ℝ) + 1) - 1) / (2 * ((j : ℝ) + 1))) :=
  Finset.prod_range_succ _ j
private theorem halfOddRatioProd_nonneg (j : ℕ) : 0 ≤ halfOddRatioProd j :=
  Finset.prod_nonneg fun i _ ↦ div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by positivity)
private noncomputable def quarterUpperRatioProd (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, ((4 * ((i : ℝ) + 1)) / (4 * ((i : ℝ) + 1) - 1))
private theorem quarterUpperRatioProd_succ (n : ℕ) :
    quarterUpperRatioProd (n + 1) =
      quarterUpperRatioProd n * ((4 * ((n : ℝ) + 1)) / (4 * ((n : ℝ) + 1) - 1)) :=
  Finset.prod_range_succ _ n
private theorem quarterUpperRatioProd_nonneg (n : ℕ) : 0 ≤ quarterUpperRatioProd n :=
  Finset.prod_nonneg fun i _ ↦ div_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i])

private theorem outwardDenomProd_two_mul (n : ℕ) :
    outwardDenomProd (2 * n) =
      ∏ i ∈ Finset.range n, (4 * ((i : ℝ) + 1) - 2) * (4 * ((i : ℝ) + 1) - 1) := by
  induction n with
  | zero => simp [outwardDenomProd]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, outwardDenomProd_succ, outwardDenomProd_succ, ih,
      Finset.prod_range_succ, outwardJumpTime_two_mul, outwardJumpTime_two_mul_add_one]
    push_cast; ring

private theorem oddProd_eq_pow_mul_factorial_mul_ratio (j : ℕ) :
    oddProd j = (2 : ℝ) ^ j * (j.factorial : ℝ) * halfOddRatioProd j := by
  induction j with
  | zero => simp [oddProd, halfOddRatioProd]
  | succ j ih =>
    rw [oddProd_succ, ih, halfOddRatioProd_succ, Nat.factorial_succ, pow_succ]
    have hden : 2 * ((j : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hden]

private theorem denomProd_mul_quarterUpperRatioProd (n : ℕ) :
    (∏ i ∈ Finset.range n, (4 * ((i : ℝ) + 1) - 2) * (4 * ((i : ℝ) + 1) - 1)) *
      quarterUpperRatioProd n = (4 : ℝ) ^ n * ((2 * n).factorial : ℝ) := by
  induction n with
  | zero => simp [quarterUpperRatioProd]
  | succ n ih =>
    rw [Finset.prod_range_succ, quarterUpperRatioProd_succ]
    have hden : 4 * ((n : ℝ) + 1) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hstep : ((4 * ((n : ℝ) + 1) - 2) * (4 * ((n : ℝ) + 1) - 1)) *
        (4 * ((n : ℝ) + 1) / (4 * ((n : ℝ) + 1) - 1)) =
        4 * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)) := by field_simp [hden]; ring
    have hfact : ((2 * (n + 1)).factorial : ℝ) =
        (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    calc ((∏ i ∈ Finset.range n, (4 * ((i : ℝ) + 1) - 2) * (4 * ((i : ℝ) + 1) - 1)) *
            ((4 * ((n : ℝ) + 1) - 2) * (4 * ((n : ℝ) + 1) - 1))) *
            (quarterUpperRatioProd n * (4 * ((n : ℝ) + 1) / (4 * ((n : ℝ) + 1) - 1)))
        = ((∏ i ∈ Finset.range n, (4 * ((i : ℝ) + 1) - 2) * (4 * ((i : ℝ) + 1) - 1)) *
            quarterUpperRatioProd n) *
          (((4 * ((n : ℝ) + 1) - 2) * (4 * ((n : ℝ) + 1) - 1)) *
            (4 * ((n : ℝ) + 1) / (4 * ((n : ℝ) + 1) - 1))) := by ring
      _ = ((4 : ℝ) ^ n * ((2 * n).factorial : ℝ)) *
          (4 * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2))) := by rw [ih, hstep]
      _ = (4 : ℝ) ^ (n + 1) * ((2 * (n + 1)).factorial : ℝ) := by rw [pow_succ, hfact]; ring

private theorem choose_oddProd_div_eq_ratio {n j : ℕ} (hj : j ≤ 2 * n) :
    (Nat.choose (2 * n) j : ℝ) *
      (oddProd j * oddProd (2 * n - j) /
        ∏ i ∈ Finset.range n, (4 * ((i : ℝ) + 1) - 2) * (4 * ((i : ℝ) + 1) - 1)) =
      quarterUpperRatioProd n * (halfOddRatioProd j * halfOddRatioProd (2 * n - j)) := by
  let D : ℝ := ∏ i ∈ Finset.range n, (4 * ((i : ℝ) + 1) - 2) * (4 * ((i : ℝ) + 1) - 1)
  have hD_pos : 0 < D := by
    dsimp [D]; rw [← outwardDenomProd_two_mul]; exact outwardDenomProd_pos (2 * n)
  have hchoose : (Nat.choose (2 * n) j : ℝ) * (j.factorial : ℝ) * ((2 * n - j).factorial : ℝ) =
      ((2 * n).factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ (2 * n - j) = (4 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hj, pow_mul]; norm_num
  rw [← mul_div_assoc]; refine (div_eq_iff hD_pos.ne').mpr ?_
  calc (Nat.choose (2 * n) j : ℝ) * (oddProd j * oddProd (2 * n - j))
      = ((Nat.choose (2 * n) j : ℝ) * (j.factorial : ℝ) * ((2 * n - j).factorial : ℝ)) *
          ((2 : ℝ) ^ j * (2 : ℝ) ^ (2 * n - j)) *
          (halfOddRatioProd j * halfOddRatioProd (2 * n - j)) := by
            rw [oddProd_eq_pow_mul_factorial_mul_ratio j,
              oddProd_eq_pow_mul_factorial_mul_ratio (2 * n - j)]; ring
    _ = ((4 : ℝ) ^ n * ((2 * n).factorial : ℝ)) *
          (halfOddRatioProd j * halfOddRatioProd (2 * n - j)) := by rw [hchoose, hpow]; ring
    _ = quarterUpperRatioProd n * (halfOddRatioProd j * halfOddRatioProd (2 * n - j)) * D := by
          rw [← denomProd_mul_quarterUpperRatioProd n]; ring

private theorem quarterUpperRatioProd_pow_four_le (k : ℕ) :
    quarterUpperRatioProd (k + 1) ^ 4 ≤ ((4 / 3 : ℝ) ^ 4) * ((k + 1 : ℕ) : ℝ) := by
  induction k with
  | zero => simp [quarterUpperRatioProd]; norm_num
  | succ k ih =>
    rw [quarterUpperRatioProd_succ, mul_pow]
    let m : ℝ := (k : ℝ) + 2
    have hm_pos : 0 < m := by positivity
    have h4m1_pos : 0 < 4 * m - 1 := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hstep : (m - 1) * (4 * m / (4 * m - 1)) ^ 4 ≤ m := by
      rw [div_pow, ← mul_div_assoc]; refine (div_le_iff₀ (pow_pos h4m1_pos 4)).mpr ?_
      have hid : m * (4 * m - 1) ^ 4 - (m - 1) * (4 * m) ^ 4 =
          m * ((8 * m - 1) ^ 2 + 32 * m ^ 2) := by ring
      linarith [show 0 ≤ m * ((8 * m - 1) ^ 2 + 32 * m ^ 2) by positivity]
    have hm1_eq : (((k + 1 : ℕ) : ℝ)) = m - 1 := by dsimp [m]; push_cast; ring
    have hm_eq : (((k + 1 + 1 : ℕ) : ℝ)) = m := by dsimp [m]; push_cast; ring
    rw [hm1_eq] at ih; rw [hm_eq]
    calc quarterUpperRatioProd (k + 1) ^ 4 * (4 * (↑(k + 1) + 1) / (4 * (↑(k + 1) + 1) - 1)) ^ 4
        = quarterUpperRatioProd (k + 1) ^ 4 * (4 * m / (4 * m - 1)) ^ 4 := by rw [hm1_eq]; ring_nf
      _ ≤ ((4 / 3 : ℝ) ^ 4 * (m - 1)) * (4 * m / (4 * m - 1)) ^ 4 :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ ≤ (4 / 3 : ℝ) ^ 4 * m := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hstep (by norm_num)

private theorem quarterUpperRatioProd_le {n : ℕ} (hn : 1 ≤ n) :
    quarterUpperRatioProd n ≤ 3 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
  rw [mul_pow, ← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) 4,
    ← Real.rpow_mul (Nat.cast_nonneg (k + 1)), show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num,
    Real.rpow_one]
  exact (quarterUpperRatioProd_pow_four_le k).trans <|
    mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

private theorem halfOddRatioProd_sq_mul_le_one (j : ℕ) :
    halfOddRatioProd j ^ 2 * ((j : ℝ) + 1) ≤ 1 := by
  induction j with
  | zero => simp [halfOddRatioProd]
  | succ j ih =>
    rw [halfOddRatioProd_succ, mul_pow]
    let m : ℝ := (j : ℝ) + 1
    have hstep : ((2 * m - 1) / (2 * m)) ^ 2 * (m + 1) ≤ m := by
      rw [div_pow, div_mul_eq_mul_div]; refine (div_le_iff₀ (by positivity)).mpr ?_
      have hid : (2 * m) ^ 2 * m - (2 * m - 1) ^ 2 * (m + 1) = 3 * (m - 1) + 2 := by ring
      linarith [show 1 ≤ m by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) j]]
    rw [show (((j + 1 : ℕ) : ℝ) + 1) = m + 1 by dsimp [m]; push_cast; ring]
    calc halfOddRatioProd j ^ 2 * ((2 * ((j : ℝ) + 1) - 1) / (2 * ((j : ℝ) + 1))) ^ 2 * (m + 1)
        = halfOddRatioProd j ^ 2 * (((2 * m - 1) / (2 * m)) ^ 2 * (m + 1)) := by dsimp [m]; ring
      _ ≤ halfOddRatioProd j ^ 2 * m := mul_le_mul_of_nonneg_left hstep (sq_nonneg _)
      _ ≤ 1 := ih

private theorem halfOddRatioProd_le {j : ℕ} (hj : 1 ≤ j) :
    halfOddRatioProd j ≤ 1 / Real.sqrt j := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
  rw [div_pow, one_pow, Real.sq_sqrt hj_pos.le]
  exact ((le_div_iff₀ (by positivity)).mpr (halfOddRatioProd_sq_mul_le_one j)).trans
    (one_div_le_one_div_of_le hj_pos (by linarith))

private theorem sum_inv_sqrt_le (K : ℕ) :
    ∑ i ∈ Finset.range K, (1 / Real.sqrt ((i : ℝ) + 1)) ≤ 2 * Real.sqrt K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hstep : 1 / Real.sqrt ((K : ℝ) + 1) ≤
        2 * Real.sqrt ((K + 1 : ℕ) : ℝ) - 2 * Real.sqrt K := by
      rw [show ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 by push_cast; ring]
      refine (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr ?_
      have hprod_le : 2 * (Real.sqrt K * Real.sqrt ((K : ℝ) + 1)) ≤ 2 * (K : ℝ) + 1 := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K), Real.sq_sqrt (by positivity)]
        nlinarith
      nlinarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1)]
    linarith

/-! ### Cylinder Pattern Events, Combinatorial Claim, and Boundary Tail Bound -/

private def outwardPatternEvent {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (S : Finset ℕ) :
    ℕ → Set Ω
  | 0 => Set.univ
  | m + 1 =>
      outwardPatternEvent X S m ∩
        if m ∈ S then
          {ω | X (activeAlternatingWalker (outwardJumpTime m)) (outwardJumpTime m + 1) ω = -1}
        else
          {ω | X (activeAlternatingWalker (outwardJumpTime m)) (outwardJumpTime m + 1) ω ≠ -1}

private theorem measurableSet_outwardPatternEvent {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (S : Finset ℕ) (m : ℕ) :
    MeasurableSet[segmentHistory X hX (outwardJumpTime m)] (outwardPatternEvent X S m) := by
  induction m with
  | zero => exact MeasurableSet.univ
  | succ m ih =>
    have ih' := ((segmentHistory X hX).mono (outwardJumpTime_strictMono.monotone (Nat.le_succ m)))
      _ ih
    have hm_left := measurableSet_outwardLeftAt hX (outwardJumpTime_succ_le m)
    simp only [outwardPatternEvent]; split_ifs
    · exact ih'.inter hm_left
    · exact ih'.inter hm_left.compl

private theorem filter_lt_succ_eq (S : Finset ℕ) (m : ℕ) :
    S.filter (· < m + 1) =
      if m ∈ S then insert m (S.filter (· < m)) else S.filter (· < m) := by
  ext k
  by_cases hmS : m ∈ S <;> simp only [hmS, ↓reduceIte, Finset.mem_insert, Finset.mem_filter]
  · refine ⟨fun ⟨hkS, hk⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkm
      · exact Or.inr ⟨hkS, hlt⟩
      · exact Or.inl hkm
    · rcases h with hkm | ⟨hkS, hlt⟩
      · exact ⟨hkm ▸ hmS, by omega⟩
      · exact ⟨hkS, Nat.lt_succ_of_lt hlt⟩
  · exact ⟨fun ⟨hkS, hk⟩ ↦ ⟨hkS, lt_of_le_of_ne (Nat.lt_succ_iff.mp hk)
        (fun hkm ↦ hmS (hkm ▸ hkS))⟩,
      fun ⟨hkS, hlt⟩ ↦ ⟨hkS, Nat.lt_succ_of_lt hlt⟩⟩

private theorem card_filter_lt_le (S : Finset ℕ) (m : ℕ) : (S.filter (· < m)).card ≤ m :=
  (Finset.card_le_card fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2).trans (by simp)

private theorem outwardLeftPrefix_of_mem_pattern {Ω : Type*} {X : Fin 2 → ℕ → Ω → ℤ}
    {S : Finset ℕ} {m : ℕ} {ω : Ω} (hω : ω ∈ outwardPatternEvent X S m) :
    outwardLeftPrefix X m ω = (S.filter (· < m)).card := by
  induction m with
  | zero => simp [outwardLeftPrefix_zero]
  | succ m ih =>
    rcases hω with ⟨hm_prev, hm_cur⟩
    rw [outwardLeftPrefix_succ, ih hm_prev, filter_lt_succ_eq]
    by_cases hmS : m ∈ S <;> simp only [hmS, ↓reduceIte, Set.mem_ofPred_eq] at hm_cur ⊢
    · simp [hm_cur, Finset.card_insert_of_notMem (by simp : m ∉ S.filter (· < m))]
    · simp [hm_cur]

private theorem mem_outwardPatternEvent_iff_forall {Ω : Type*} {X : Fin 2 → ℕ → Ω → ℤ}
    (S : Finset ℕ) (m : ℕ) (ω : Ω) :
    ω ∈ outwardPatternEvent X S m ↔
      ∀ k < m,
        (X (activeAlternatingWalker (outwardJumpTime k)) (outwardJumpTime k + 1) ω = -1 ↔
          k ∈ S) := by
  induction m with
  | zero => simp [outwardPatternEvent]
  | succ m ih =>
    simp only [outwardPatternEvent, Set.mem_inter_iff, ih]
    refine ⟨fun ⟨hp, hc⟩ k hk ↦ ?_, fun hall ↦ ⟨fun k hk ↦ hall k (Nat.lt_succ_of_lt hk), ?_⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkm
      · exact hp k hlt
      · rw [hkm]; by_cases hmS : m ∈ S <;> simpa [hmS] using hc
    · have hm := hall m (Nat.lt_succ_self m)
      by_cases hmS : m ∈ S <;> simpa [hmS] using hm

private theorem mem_outwardPatternEvent_iff_filter_eq {Ω : Type*} {X : Fin 2 → ℕ → Ω → ℤ}
    {S : Finset ℕ} {m : ℕ} (hS : S ⊆ Finset.range m) (ω : Ω) :
    ω ∈ outwardPatternEvent X S m ↔
      ((Finset.range m).filter fun k ↦
        X (activeAlternatingWalker (outwardJumpTime k)) (outwardJumpTime k + 1) ω = -1) = S := by
  rw [mem_outwardPatternEvent_iff_forall, Finset.ext_iff]
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h k ↦ ⟨fun ⟨hkm, heq⟩ ↦ (h k hkm).mp heq, fun hkS ↦ ?_⟩,
    fun h k hkm ↦ ⟨fun heq ↦ (h k).mp ⟨hkm, heq⟩, fun hkS ↦ ((h k).mpr hkS).2⟩⟩
  have hkm : k < m := Finset.mem_range.mp (hS hkS)
  exact ⟨hkm, (h k hkm).mpr hkS⟩

namespace IsAlternatingSegmentERRW

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {X : Fin 2 → ℕ → Ω → ℤ} {P : Measure Ω}
  [IsProbabilityMeasure P]

private theorem isAltTrajectory_ae (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P, IsAltTrajectory X ω := by
  filter_upwards [h.parity_positions_ae, ae_all_iff.mpr h.step_support] with ω hp hs
  exact ⟨hp, hs⟩

/-- Almost surely, `segmentNatWeight X (4 * n) (-1) ω = 1 + 2 * outwardLeftCount X n ω` for all
`n : ℕ`. -/
theorem segmentNatWeight_four_mul_eq_ae (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, segmentNatWeight X (4 * n) (-1) ω = 1 + 2 * outwardLeftCount X n ω := by
  filter_upwards [h.isAltTrajectory_ae] with ω htraj n; exact (isAltTrajectory_weights htraj n).1

/-- Almost surely, `segmentWeight X (4 * n) (-1) ω = 1 + 2 * outwardLeftCount X n ω` for all
`n : ℕ`. -/
theorem segmentWeight_four_mul_eq_ae (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, segmentWeight X (4 * n) (-1) ω = 1 + 2 * (outwardLeftCount X n ω : ℝ) := by
  filter_upwards [h.segmentNatWeight_four_mul_eq_ae] with ω hω n
  rw [← cast_segmentNatWeight, hω n]; push_cast; ring

private theorem prob_inter_branch_le_of_condProb (h : IsAlternatingSegmentERRW X P)
    {A E : Set Ω} {t : ℕ} {c : ℝ}
    (hA_hist : MeasurableSet[segmentHistory X h.measurable_X t] A) (hE_meas : MeasurableSet E)
    (hce : ∀ᵐ ω ∂P, ω ∈ A →
      P[E.indicator (1 : Ω → ℝ) | segmentHistory X h.measurable_X t] ω ≤ c) :
    P.real (A ∩ E) ≤ P.real A * c := by
  have hA_amb : MeasurableSet A := ((segmentHistory X h.measurable_X).le t) _ hA_hist
  have hind_eq : A.indicator (E.indicator (1 : Ω → ℝ)) = (A ∩ E).indicator (1 : Ω → ℝ) := by
    ext ω; by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ E <;> simp [h1, h2]
  have heq : P.real (A ∩ E) =
      ∫ ω, A.indicator (P[E.indicator (1 : Ω → ℝ) | segmentHistory X h.measurable_X t]) ω ∂P :=
    calc P.real (A ∩ E)
        = ∫ ω in A, E.indicator (1 : Ω → ℝ) ω ∂P := by
          rw [← integral_indicator hA_amb, hind_eq, integral_indicator_one (hA_amb.inter hE_meas)]
      _ = ∫ ω in A, P[E.indicator (1 : Ω → ℝ) | segmentHistory X h.measurable_X t] ω ∂P :=
          (setIntegral_condExp ((segmentHistory X h.measurable_X).le t)
            ((integrable_const (1 : ℝ)).indicator hE_meas) hA_hist).symm
      _ = ∫ ω, A.indicator
            (P[E.indicator (1 : Ω → ℝ) | segmentHistory X h.measurable_X t]) ω ∂P :=
          (integral_indicator hA_amb).symm
  rw [heq]
  have hmono : ∀ᵐ ω ∂P,
      A.indicator (P[E.indicator (1 : Ω → ℝ) | segmentHistory X h.measurable_X t]) ω ≤
      A.indicator (fun _ ↦ c) ω := by
    filter_upwards [hce] with ω hω
    by_cases hωA : ω ∈ A <;> simp [hωA, hω]
  refine (integral_mono_ae (integrable_condExp.indicator hA_amb)
    ((integrable_const c).indicator hA_amb) hmono).trans ?_
  rw [integral_indicator_const c hA_amb, smul_eq_mul]

private theorem prob_outwardPatternEvent_le (h : IsAlternatingSegmentERRW X P) (S : Finset ℕ)
    (m : ℕ) :
    P.real (outwardPatternEvent X S m) ≤
      oddProd (S.filter (· < m)).card * oddProd (m - (S.filter (· < m)).card) /
        outwardDenomProd m := by
  induction m with
  | zero => simp [outwardPatternEvent, oddProd, outwardDenomProd]
  | succ m ih =>
    let A := outwardPatternEvent X S m
    let t := outwardJumpTime m
    let i := activeAlternatingWalker t
    let r := (S.filter (· < m)).card
    have hr_le : r ≤ m := card_filter_lt_le S m
    have hA_hist := measurableSet_outwardPatternEvent h.measurable_X S m
    have ht2_pos : 0 < (t : ℝ) + 2 := by positivity
    have hdm : outwardDenomProd m ≠ 0 := (outwardDenomProd_pos m).ne'
    rw [filter_lt_succ_eq]
    by_cases hmS : m ∈ S
    · simp only [hmS, ↓reduceIte]
      rw [show (insert m (S.filter (· < m))).card = r + 1 from
        Finset.card_insert_of_notMem (by simp), show m + 1 - (r + 1) = m - r by omega]
      let eL : Set Ω := {ω | X i (t + 1) ω = X i t ω - 1 ∧ X (1 - i) (t + 1) ω = X (1 - i) t ω}
      have heL_meas : MeasurableSet eL :=
        (measurableSet_eq_fun (h.measurable_X i (t + 1))
          ((h.measurable_X i t).sub measurable_const)).inter
          (measurableSet_eq_fun (h.measurable_X (1 - i) (t + 1)) (h.measurable_X (1 - i) t))
      have hae_eq : (outwardPatternEvent X S (m + 1) : Set Ω) =ᵐ[P] A ∩ eL := by
        filter_upwards [h.isAltTrajectory_ae] with ω htraj
        rcases isAltTrajectory_preJump_bounds htraj m with ⟨h0, ⟨_, hstay⟩, _, _, _⟩
        simp only [outwardPatternEvent, hmS, ↓reduceIte, A, eL, t, i,
          Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hAω, h1⟩ ↦ ⟨hAω, by omega, hstay⟩, fun ⟨hAω, h1, _⟩ ↦ ⟨hAω, by omega⟩⟩
      let cL : ℝ := (2 * ((r : ℝ) + 1) - 1) / ((t : ℝ) + 2)
      have hcL_nn : 0 ≤ cL := div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r]) ht2_pos.le
      have hstep := h.prob_inter_branch_le_of_condProb hA_hist heL_meas (c := cL) <| by
        filter_upwards [h.condProb_left t, h.isAltTrajectory_ae] with ω hce htraj hωA
        rcases isAltTrajectory_preJump_bounds htraj m with ⟨h0, _, hsum, hwL, _⟩
        rw [outwardLeftPrefix_of_mem_pattern hωA] at hwL
        rw [hce, show activeAlternatingWalker t = i from rfl, h0, segmentDirProb_zero_false, hsum]
        exact div_le_div_of_nonneg_right hwL ht2_pos.le
      rw [Measure.real, measure_congr hae_eq, ← Measure.real]
      calc P.real (A ∩ eL) ≤ P.real A * cL := hstep
        _ ≤ (oddProd r * oddProd (m - r) / outwardDenomProd m) * cL :=
            mul_le_mul_of_nonneg_right ih hcL_nn
        _ = oddProd (r + 1) * oddProd (m - r) / outwardDenomProd (m + 1) := by
            rw [oddProd_succ, outwardDenomProd_succ]; dsimp only [cL, t]
            field_simp [hdm, ht2_pos.ne']
    · simp only [hmS, ↓reduceIte]
      change P.real (outwardPatternEvent X S (m + 1)) ≤
        oddProd r * oddProd (m + 1 - r) / outwardDenomProd (m + 1)
      rw [show m + 1 - r = (m - r) + 1 by omega]
      let eR : Set Ω := {ω | X i (t + 1) ω = X i t ω + 1 ∧ X (1 - i) (t + 1) ω = X (1 - i) t ω}
      have heR_meas : MeasurableSet eR :=
        (measurableSet_eq_fun (h.measurable_X i (t + 1))
          ((h.measurable_X i t).add measurable_const)).inter
          (measurableSet_eq_fun (h.measurable_X (1 - i) (t + 1)) (h.measurable_X (1 - i) t))
      have hae_eq : (outwardPatternEvent X S (m + 1) : Set Ω) =ᵐ[P] A ∩ eR := by
        have habs : ∀ z : ℤ, |z| = 1 ↔ z = 1 ∨ z = -1 := fun z ↦ abs_eq (by norm_num)
        filter_upwards [h.isAltTrajectory_ae] with ω htraj
        rcases isAltTrajectory_preJump_bounds htraj m with ⟨h0, ⟨h1abs, hstay⟩, _, _, _⟩
        rw [habs] at h1abs
        simp only [outwardPatternEvent, hmS, ↓reduceIte, A, eR, t, i,
          Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hAω, hne⟩ ↦ ⟨hAω, by omega, hstay⟩, fun ⟨hAω, h1, _⟩ ↦ ⟨hAω, by omega⟩⟩
      let cR : ℝ := (2 * (((m - r : ℕ) : ℝ) + 1) - 1) / ((t : ℝ) + 2)
      have hcR_nn : 0 ≤ cR :=
        div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (m - r)]) ht2_pos.le
      have hstep := h.prob_inter_branch_le_of_condProb hA_hist heR_meas (c := cR) <| by
        filter_upwards [h.condProb_right t, h.isAltTrajectory_ae] with ω hce htraj hωA
        rcases isAltTrajectory_preJump_bounds htraj m with ⟨h0, _, hsum, _, hwR⟩
        rw [outwardLeftPrefix_of_mem_pattern hωA] at hwR
        rw [hce, show activeAlternatingWalker t = i from rfl, h0, segmentDirProb_zero_true, hsum]
        exact div_le_div_of_nonneg_right hwR ht2_pos.le
      rw [Measure.real, measure_congr hae_eq, ← Measure.real]
      calc P.real (A ∩ eR) ≤ P.real A * cR := hstep
        _ ≤ (oddProd r * oddProd (m - r) / outwardDenomProd m) * cR :=
            mul_le_mul_of_nonneg_right ih hcR_nn
        _ = oddProd r * oddProd (m - r + 1) / outwardDenomProd (m + 1) := by
            rw [oddProd_succ, outwardDenomProd_succ]; dsimp only [cR, t]
            field_simp [hdm, ht2_pos.ne']

/-- Combinatorial double-factorial upper bound on `ℙ(outwardLeftCount X n = j)`. -/
theorem prob_outwardLeftCount_eq_le (h : IsAlternatingSegmentERRW X P) (n j : ℕ) :
    P.real {ω | outwardLeftCount X n ω = j} ≤
      (Nat.choose (2 * n) j : ℝ) *
        ((∏ i ∈ Finset.range j, (2 * ((i : ℝ) + 1) - 1)) *
          (∏ i ∈ Finset.range (2 * n - j), (2 * ((i : ℝ) + 1) - 1)) /
          ∏ i ∈ Finset.range n, (4 * ((i : ℝ) + 1) - 2) * (4 * ((i : ℝ) + 1) - 1)) := by
  by_cases hj : j ≤ 2 * n
  · let fam := (Finset.range (2 * n)).powersetCard j
    have hunion : {ω | outwardLeftCount X n ω = j} =
        ⋃ S ∈ fam, outwardPatternEvent X S (2 * n) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, fam, Finset.mem_powersetCard,
        outwardLeftCount_def]
      refine ⟨fun hcard ↦ ⟨(Finset.range (2 * n)).filter fun k ↦
          X (activeAlternatingWalker (outwardJumpTime k)) (outwardJumpTime k + 1) ω = -1,
          ⟨Finset.filter_subset _ _, hcard⟩,
          (mem_outwardPatternEvent_iff_filter_eq (Finset.filter_subset _ _) ω).mpr rfl⟩, ?_⟩
      rintro ⟨S, ⟨hS_sub, hS_card⟩, hωS⟩
      rw [(mem_outwardPatternEvent_iff_filter_eq hS_sub ω).mp hωS, hS_card]
    have hdisj : (fam : Set (Finset ℕ)).PairwiseDisjoint
        (fun S ↦ outwardPatternEvent X S (2 * n)) := fun _ hS₁ _ hS₂ hne ↦
      Set.disjoint_left.mpr fun ω hω1 hω2 ↦ hne <|
        ((mem_outwardPatternEvent_iff_filter_eq (Finset.mem_powersetCard.mp hS₁).1 ω).mp
          hω1).symm.trans
          ((mem_outwardPatternEvent_iff_filter_eq (Finset.mem_powersetCard.mp hS₂).1 ω).mp hω2)
    have hmeas : ∀ S ∈ fam, MeasurableSet (outwardPatternEvent X S (2 * n)) := fun S _ ↦
      ((segmentHistory X h.measurable_X).le (outwardJumpTime (2 * n))) _
        (measurableSet_outwardPatternEvent h.measurable_X S (2 * n))
    rw [hunion, measureReal_biUnion_finset hdisj hmeas]
    calc ∑ S ∈ fam, P.real (outwardPatternEvent X S (2 * n))
        ≤ ∑ _S ∈ fam, (oddProd j * oddProd (2 * n - j) /
            ∏ i ∈ Finset.range n, (4 * ((i : ℝ) + 1) - 2) * (4 * ((i : ℝ) + 1) - 1)) :=
          Finset.sum_le_sum fun S hS ↦ by
            rcases Finset.mem_powersetCard.mp hS with ⟨hS_sub, hS_card⟩
            have hfilt : S.filter (· < 2 * n) = S :=
              Finset.filter_true_of_mem fun _ hk ↦ Finset.mem_range.mp (hS_sub hk)
            simpa [hfilt, hS_card, outwardDenomProd_two_mul] using
              h.prob_outwardPatternEvent_le S (2 * n)
      _ = (Nat.choose (2 * n) j : ℝ) *
            ((∏ i ∈ Finset.range j, (2 * ((i : ℝ) + 1) - 1)) *
              (∏ i ∈ Finset.range (2 * n - j), (2 * ((i : ℝ) + 1) - 1)) /
              ∏ i ∈ Finset.range n, (4 * ((i : ℝ) + 1) - 2) * (4 * ((i : ℝ) + 1) - 1)) := by
          simp [fam, Finset.card_powersetCard, oddProd]
  · have hemp : {ω | outwardLeftCount X n ω = j} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hle := outwardLeftCount_le_two_mul X n ω; omega
    rw [hemp, measureReal_empty, Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- Explicit non-asymptotic left-tail bound: whenever `1 ≤ n`, `0 < ε`, and
`ε / Real.sqrt n ≤ 1 / 2`, `ℙ(M_n^{\mathrm{alt}} ≤ ε / √n) ≤ 3 n^{-1/4} + 9 √ε`. -/
theorem prob_altMartingale_le_div_sqrt_le (h : IsAlternatingSegmentERRW X P) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hε_half : ε / Real.sqrt n ≤ 1 / 2) :
    P.real {ω | altMartingale X n ω ≤ ε / Real.sqrt n} ≤
      3 * (n : ℝ) ^ (-(1 / 4 : ℝ)) + 9 * Real.sqrt ε := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let K : ℕ := Nat.floor (2 * ε * Real.sqrt n)
  have hK_le_real : (K : ℝ) ≤ 2 * ε * Real.sqrt n := Nat.floor_le (by positivity)
  have h2ε_le_n : 2 * ε * Real.sqrt n ≤ (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hε_half hsqn_pos.le
    rw [div_mul_cancel₀ _ hsqn_pos.ne'] at hmul
    calc 2 * ε * Real.sqrt n ≤ 2 * (Real.sqrt n / 2) * Real.sqrt n :=
          mul_le_mul_of_nonneg_right (by linarith) hsqn_pos.le
      _ = (n : ℝ) := by rw [show 2 * (Real.sqrt n / 2) * Real.sqrt n =
          Real.sqrt n * Real.sqrt n by ring, Real.mul_self_sqrt hn_pos.le]
  have hK_le_n : K ≤ n := Nat.cast_le.mp (hK_le_real.trans h2ε_le_n)
  have hsub_ae : ({ω | altMartingale X n ω ≤ ε / Real.sqrt n} : Set Ω) ≤ᵐ[P]
      ⋃ j ∈ Finset.range (K + 1), {ω | outwardLeftCount X n ω = j} := by
    filter_upwards [h.segmentWeight_four_mul_eq_ae, h.segmentWeight_sum_ae] with ω hwL hsum hle
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range] at hle ⊢
    rw [altMartingale_def, leftProportion_def, hsum (4 * n), hwL n, Nat.cast_mul] at hle
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ) + 2)).mp hle
    have hn_div : (n : ℝ) / Real.sqrt n = Real.sqrt n := by
      rw [div_eq_iff hsqn_pos.ne', Real.mul_self_sqrt hn_pos.le]
    have hrhs : ε / Real.sqrt n * (4 * (n : ℝ) + 2) ≤ 4 * ε * Real.sqrt n + 1 := by
      calc ε / Real.sqrt n * (4 * (n : ℝ) + 2)
          = 4 * ε * ((n : ℝ) / Real.sqrt n) + 2 * (ε / Real.sqrt n) := by ring
        _ = 4 * ε * Real.sqrt n + 2 * (ε / Real.sqrt n) := by rw [hn_div]
        _ ≤ 4 * ε * Real.sqrt n + 1 := by linarith
    exact ⟨outwardLeftCount X n ω, Nat.lt_succ_of_le (Nat.le_floor (by linarith)), rfl⟩
  have hdisj : (Finset.range (K + 1) : Set ℕ).PairwiseDisjoint
      (fun j ↦ ({ω | outwardLeftCount X n ω = j} : Set Ω)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hmeas_j : ∀ j ∈ Finset.range (K + 1),
      MeasurableSet ({ω | outwardLeftCount X n ω = j} : Set Ω) := fun j _ ↦
    measurable_outwardLeftCount h.measurable_X n (measurableSet_singleton j)
  have hpr_union : P.real {ω | altMartingale X n ω ≤ ε / Real.sqrt n} ≤
      ∑ j ∈ Finset.range (K + 1), P.real {ω | outwardLeftCount X n ω = j} := by
    rw [← measureReal_biUnion_finset hdisj hmeas_j]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
  have hsum_prod : ∑ j ∈ Finset.range (K + 1), P.real {ω | outwardLeftCount X n ω = j} ≤
      quarterUpperRatioProd n * (1 / Real.sqrt n) * (1 + 2 * Real.sqrt (2 * ε * Real.sqrt n)) := by
    have hterm : ∀ j ∈ Finset.range (K + 1), P.real {ω | outwardLeftCount X n ω = j} ≤
        quarterUpperRatioProd n * (1 / Real.sqrt n) * halfOddRatioProd j := fun j hj_mem ↦ by
      have hj_le_K : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
      have hj_le_2n : j ≤ 2 * n := by omega
      have h2nj_ge_n : n ≤ 2 * n - j := by omega
      have h2nj_le : halfOddRatioProd (2 * n - j) ≤ 1 / Real.sqrt n :=
        (halfOddRatioProd_le (hn.trans h2nj_ge_n)).trans
          (one_div_le_one_div_of_le hsqn_pos (Real.sqrt_le_sqrt (by exact_mod_cast h2nj_ge_n)))
      calc P.real {ω | outwardLeftCount X n ω = j}
          ≤ quarterUpperRatioProd n * (halfOddRatioProd j * halfOddRatioProd (2 * n - j)) :=
            (h.prob_outwardLeftCount_eq_le n j).trans_eq (choose_oddProd_div_eq_ratio hj_le_2n)
        _ ≤ quarterUpperRatioProd n * (halfOddRatioProd j * (1 / Real.sqrt n)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h2nj_le (halfOddRatioProd_nonneg j))
              (quarterUpperRatioProd_nonneg n)
        _ = quarterUpperRatioProd n * (1 / Real.sqrt n) * halfOddRatioProd j := by ring
    have hsum_j : ∑ j ∈ Finset.range (K + 1), halfOddRatioProd j ≤
        1 + 2 * Real.sqrt (2 * ε * Real.sqrt n) := by
      rw [Finset.sum_range_succ', show halfOddRatioProd 0 = 1 by simp [halfOddRatioProd], add_comm]
      have hsum_i : ∑ i ∈ Finset.range K, halfOddRatioProd (i + 1) ≤ 2 * Real.sqrt K :=
        (Finset.sum_le_sum fun i _ ↦ by
          simpa [Nat.cast_add, Nat.cast_one] using halfOddRatioProd_le (Nat.succ_pos i)).trans
          (sum_inv_sqrt_le K)
      linarith [Real.sqrt_le_sqrt hK_le_real]
    exact (Finset.sum_le_sum hterm).trans <| by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum_j
        (mul_nonneg (quarterUpperRatioProd_nonneg n) (by positivity))
  let q : ℝ := Real.sqrt (Real.sqrt n)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hsqn_pos
  have hq_eq : (n : ℝ) ^ (1 / 4 : ℝ) = q := by
    dsimp [q]; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num
  have hq_inv : (n : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / q := by
    rw [Real.rpow_neg hn_pos.le, hq_eq, one_div]
  have hq_sq : q ^ 2 = Real.sqrt n := Real.sq_sqrt hsqn_pos.le
  have hsqrt_split : Real.sqrt (2 * ε * Real.sqrt n) = Real.sqrt 2 * Real.sqrt ε * q := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * ε), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h6sqrt2_le : 6 * Real.sqrt 2 ≤ 9 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine hpr_union.trans (hsum_prod.trans ?_)
  have hq_prod : quarterUpperRatioProd n * (1 / Real.sqrt n) *
      (1 + 2 * Real.sqrt (2 * ε * Real.sqrt n)) ≤
      3 * q * (1 / q ^ 2) * (1 + 2 * (Real.sqrt 2 * Real.sqrt ε * q)) := by
    rw [← hsqrt_split, ← hq_sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hq_eq ▸ quarterUpperRatioProd_le hn) (by positivity))
      (by positivity)
  refine hq_prod.trans ?_
  rw [show 3 * q * (1 / q ^ 2) * (1 + 2 * (Real.sqrt 2 * Real.sqrt ε * q)) =
    3 * (1 / q) + 6 * Real.sqrt 2 * Real.sqrt ε from by field_simp [hq_pos.ne']; ring, ← hq_inv]
  linarith [mul_le_mul_of_nonneg_right h6sqrt2_le (Real.sqrt_nonneg ε)]

/-- `ℝ≥0∞` measure version of `prob_altMartingale_le_div_sqrt_le`. -/
theorem measure_altMartingale_le_div_sqrt_le (h : IsAlternatingSegmentERRW X P) {n : ℕ}
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε_half : ε / Real.sqrt n ≤ 1 / 2) :
    P {ω | altMartingale X n ω ≤ ε / Real.sqrt n} ≤
      ENNReal.ofReal (3 * (n : ℝ) ^ (-(1 / 4 : ℝ)) + 9 * Real.sqrt ε) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal (h.prob_altMartingale_le_div_sqrt_le hn hε hε_half)

private theorem eventually_tail_upper (ε : ℝ) :
    (∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ ε / Real.sqrt n ≤ 1 / 2) ∧
    Tendsto (fun n : ℕ ↦ 3 * (n : ℝ) ^ (-(1 / 4 : ℝ)) + 9 * Real.sqrt ε)
      atTop (𝓝 (9 * Real.sqrt ε)) := by
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).congr
      fun n ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm
  have hev_half : ∀ᶠ n : ℕ in atTop, ε / Real.sqrt n ≤ 1 / 2 :=
    ((tendsto_const_nhds.div_atTop hsqrt_top).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hlt ↦ hlt.le
  have hrpow0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ 3 * (n : ℝ) ^ (-(1 / 4 : ℝ)) + 9 * Real.sqrt ε)
      atTop (𝓝 (9 * Real.sqrt ε)) := by
    simpa using (hrpow0.const_mul 3).add (tendsto_const_nhds (x := 9 * Real.sqrt ε))
  exact ⟨(eventually_ge_atTop 1).and hev_half, hlim⟩

/-- Eventual boundary left-tail inequality: for all `ε > 0` and `δ > 0`, eventually
`ℙ(M_n^{\mathrm{alt}} ≤ ε / √n) ≤ 9 √ε + δ`. -/
theorem eventually_prob_altMartingale_le_div_sqrt_le (h : IsAlternatingSegmentERRW X P)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      P.real {ω | altMartingale X n ω ≤ ε / Real.sqrt n} ≤ 9 * Real.sqrt ε + δ := by
  rcases eventually_tail_upper ε with ⟨hev, hlim⟩
  filter_upwards [hev,
    hlim.eventually (gt_mem_nhds (by linarith : 9 * Real.sqrt ε < 9 * Real.sqrt ε + δ))]
    with n ⟨hn1, hhalf⟩ hlt
  exact (h.prob_altMartingale_le_div_sqrt_le hn1 hε hhalf).trans hlt.le

/-- Asymptotic boundary left-tail bound in `ℝ≥0∞`:
`limsup_{n → ∞} P(M_n^{\mathrm{alt}} ≤ ε / √n) ≤ ENNReal.ofReal (9 √ε)`. -/
theorem limsup_measure_altMartingale_le_div_sqrt_le (h : IsAlternatingSegmentERRW X P)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.limsup (fun n : ℕ ↦ P {ω | altMartingale X n ω ≤ ε / Real.sqrt n}) atTop ≤
      ENNReal.ofReal (9 * Real.sqrt ε) := by
  rcases eventually_tail_upper ε with ⟨hev, hlim⟩
  rw [← ((ENNReal.continuous_ofReal.tendsto _).comp hlim).limsup_eq]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [hev] with n ⟨hn1, hhalf⟩
  exact h.measure_altMartingale_le_div_sqrt_le hn1 hε hhalf

/-- Asymptotic boundary left-tail bound in `ℝ`:
`limsup_{n → ∞} ℙ(M_n^{\mathrm{alt}} ≤ ε / √n) ≤ 9 √ε`. -/
theorem limsup_prob_altMartingale_le_div_sqrt_le (h : IsAlternatingSegmentERRW X P)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.limsup (fun n : ℕ ↦ P.real {ω | altMartingale X n ω ≤ ε / Real.sqrt n}) atTop ≤
      9 * Real.sqrt ε := by
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ P.real {ω | altMartingale X n ω ≤ ε / Real.sqrt n}) :=
    isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ measureReal_nonneg)
  exact le_of_forall_pos_le_add fun _ hδ ↦
    Filter.limsup_le_of_le hcobdd (h.eventually_prob_altMartingale_le_div_sqrt_le hε hδ)

/-- Symmetric asymptotic boundary right-tail bound in `ℝ`:
`limsup_{n → ∞} ℙ(1 - ε / √n ≤ M_n^{\mathrm{alt}}) ≤ 9 √ε`. -/
theorem limsup_prob_one_sub_div_sqrt_le_altMartingale (h : IsAlternatingSegmentERRW X P)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.limsup (fun n : ℕ ↦ P.real {ω | 1 - ε / Real.sqrt n ≤ altMartingale X n ω}) atTop ≤
      9 * Real.sqrt ε := by
  have heq : (fun n : ℕ ↦ P.real {ω | 1 - ε / Real.sqrt n ≤ altMartingale X n ω}) =
      fun n : ℕ ↦ P.real {ω | altMartingale (fun i m ω' ↦ -X i m ω') n ω ≤ ε / Real.sqrt n} := by
    ext n; congr 1; ext ω; simp only [Set.mem_ofPred_eq, altMartingale_neg]
    exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩
  rw [heq]
  exact h.neg.limsup_prob_altMartingale_le_div_sqrt_le hε

end IsAlternatingSegmentERRW

/-! ### Unconditional Canonical Specializations on `(multiCoord, alternatingSegmentMeasure)` -/

/-- Unconditional combinatorial upper bound on `ℙ(outwardLeftCount multiCoord n = j)` under
`alternatingSegmentMeasure`. -/
theorem prob_outwardLeftCount_eq_le_canonical (n j : ℕ) :
    alternatingSegmentMeasure.real {ω | outwardLeftCount multiCoord n ω = j} ≤
      (Nat.choose (2 * n) j : ℝ) *
        ((∏ i ∈ Finset.range j, (2 * ((i : ℝ) + 1) - 1)) *
          (∏ i ∈ Finset.range (2 * n - j), (2 * ((i : ℝ) + 1) - 1)) /
          ∏ i ∈ Finset.range n, (4 * ((i : ℝ) + 1) - 2) * (4 * ((i : ℝ) + 1) - 1)) :=
  isAlternatingSegmentERRW_canonical.prob_outwardLeftCount_eq_le n j

/-- Unconditional asymptotic left-tail bound `limsup_{n → ∞} ℙ(M_n^{\mathrm{alt}} ≤ ε / √n) ≤ 9 √ε`
under `alternatingSegmentMeasure`. -/
theorem limsup_prob_altMartingale_le_div_sqrt_le_canonical {ε : ℝ} (hε : 0 < ε) :
    Filter.limsup
        (fun n : ℕ ↦ alternatingSegmentMeasure.real
          {ω | altMartingale multiCoord n ω ≤ ε / Real.sqrt n})
        atTop ≤
      9 * Real.sqrt ε :=
  isAlternatingSegmentERRW_canonical.limsup_prob_altMartingale_le_div_sqrt_le hε

end Papers.arxiv_2311_08796

end
