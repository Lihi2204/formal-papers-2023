module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nina Gantert, Fabian Michel, Guilherme Reis, "Interacting Edge-Reinforced Random Walks",
arXiv:2311.08796 (v1), https://arxiv.org/abs/2311.08796. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2311_08796.MultiWalker.RecurrenceDichotomy

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Papers.arxiv_2311_08796.MultiWalker.LawInvariance

/-!
# Interacting Edge-Reinforced Random Walks on $\mathbb{Z}$: Sequence-Type Reinforcement

Phase transition for $K$-walker interacting edge-reinforced random walks of sequence type on
$\mathbb{Z}$ from Gantert--Michel--Reis (`arXiv:2311.08796v1`, §4.1 and §4.3, Theorem 18 /
`\label{thm:seqtypefinrange}`): for nonnegative increments $a : \mathbb{N} \to \mathbb{R}$, all $K$
walkers are recurrent almost surely iff $\phi(\mathbf{a}) = \infty$, and all $K$ walkers have finite
range almost surely iff $\phi(\mathbf{a}) < \infty$. All results hold under standard Lean axioms.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2311_08796

/-! ### Sequence-Type Reinforcement Scheme and Series Functional -/

/-- Edge weight `1 + ∑ l < k, a l` after `k` traversals under 0-indexed increments `a : ℕ → ℝ`. -/
def sequenceWeight (a : ℕ → ℝ) (k : ℕ) : ℝ := 1 + ∑ l ∈ Finset.range k, a l
/-- Unfolding identity for `sequenceWeight`. -/
theorem sequenceWeight_def (a : ℕ → ℝ) :
    sequenceWeight a = fun k ↦ 1 + ∑ l ∈ Finset.range k, a l := by rfl
/-- Evaluation of `sequenceWeight` at crossing count `k`. -/
@[simp] theorem sequenceWeight_apply (a : ℕ → ℝ) (k : ℕ) :
    sequenceWeight a k = 1 + ∑ l ∈ Finset.range k, a l := by rfl
/-- Initial `sequenceWeight` at zero crossings equals `1`. -/
theorem sequenceWeight_zero (a : ℕ → ℝ) : sequenceWeight a 0 = 1 := by simp
/-- One-step recursion for `sequenceWeight`. -/
theorem sequenceWeight_succ (a : ℕ → ℝ) (k : ℕ) :
    sequenceWeight a (k + 1) = sequenceWeight a k + a k := by
  simp only [sequenceWeight_apply, Finset.sum_range_succ, add_assoc]
/-- For nonnegative increments, `sequenceWeight a k` is at least `1`. -/
theorem one_le_sequenceWeight {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) (k : ℕ) : 1 ≤ sequenceWeight a k :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun l _ ↦ ha l)
/-- For nonnegative increments, `sequenceWeight a k` is strictly positive. -/
theorem sequenceWeight_pos {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) (k : ℕ) : 0 < sequenceWeight a k :=
  lt_of_lt_of_le zero_lt_one (one_le_sequenceWeight ha k)
/-- For nonnegative increments, `sequenceWeight a` is non-decreasing in the crossing count. -/
theorem monotone_sequenceWeight {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) : Monotone (sequenceWeight a) :=
  monotone_nat_of_le_succ fun k ↦ by rw [sequenceWeight_succ]; exact le_add_of_nonneg_right (ha k)
/-- Edge-independent reinforcement scheme `W z k = 1 + ∑ l < k, a l` of sequence type. -/
def sequenceReinforcement (a : ℕ → ℝ) (_z : ℤ) (k : ℕ) : ℝ := sequenceWeight a k
/-- Unfolding identity for `sequenceReinforcement`. -/
theorem sequenceReinforcement_def (a : ℕ → ℝ) :
    sequenceReinforcement a = fun _z k ↦ sequenceWeight a k := by rfl
/-- Evaluation of `sequenceReinforcement` at edge `z` and crossing count `k`. -/
@[simp] theorem sequenceReinforcement_apply (a : ℕ → ℝ) (z : ℤ) (k : ℕ) :
    sequenceReinforcement a z k = sequenceWeight a k := by rfl
/-- Sequence-type reinforcement with nonnegative increments is a valid reinforcement scheme. -/
theorem isReinforcementScheme_sequenceReinforcement {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) :
    IsReinforcementScheme (sequenceReinforcement a) :=
  ⟨fun _ k ↦ sequenceWeight_pos ha k, fun _ ↦ monotone_sequenceWeight ha⟩
/-- Every edge has initial weight `1` under `sequenceReinforcement`. -/
theorem setOf_sequenceReinforcement_zero_ne_one (a : ℕ → ℝ) :
    {z : ℤ | sequenceReinforcement a z 0 ≠ 1} = ∅ := by ext z; simp
/-- Finiteness of `{z | sequenceReinforcement a z 0 ≠ 1}`. -/
theorem finite_sequenceReinforcement_zero_ne_one (a : ℕ → ℝ) :
    {z : ℤ | sequenceReinforcement a z 0 ≠ 1}.Finite := by simp
/-- Constant unit increments `fun _ ↦ 1` yield `linearReinforcement`. -/
@[simp] theorem sequenceReinforcement_const_one :
    sequenceReinforcement (fun _ ↦ (1 : ℝ)) = linearReinforcement := by
  ext z k; simp [linearReinforcement_apply]
/-- Series functional `φ(a) = ∑' k : ℕ, ENNReal.ofReal ((1 + ∑ l < k + 1, a l)⁻¹)`. -/
noncomputable def sequencePhi (a : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal ((1 + ∑ l ∈ Finset.range (k + 1), a l)⁻¹)
/-- Unfolding identity for `sequencePhi`. -/
theorem sequencePhi_def (a : ℕ → ℝ) :
    sequencePhi a = ∑' k : ℕ, ENNReal.ofReal ((1 + ∑ l ∈ Finset.range (k + 1), a l)⁻¹) := by rfl
/-- Expression of `sequencePhi` in terms of `sequenceWeight`. -/
theorem sequencePhi_eq_tsum_sequenceWeight_succ (a : ℕ → ℝ) :
    sequencePhi a = ∑' k : ℕ, ENNReal.ofReal ((sequenceWeight a (k + 1))⁻¹) := by rfl
/-- `sequencePhi a < ⊤` iff `fun k ↦ (sequenceWeight a k)⁻¹` is summable in `ℝ`. -/
@[simp] theorem sequencePhi_lt_top_iff_summable {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) :
    sequencePhi a < ⊤ ↔ Summable (fun k : ℕ ↦ (sequenceWeight a k)⁻¹) := by
  rw [sequencePhi_eq_tsum_sequenceWeight_succ, ← _root_.summable_nat_add_iff 1]
  have hnn (k : ℕ) : 0 ≤ (sequenceWeight a (k + 1))⁻¹ :=
    inv_nonneg.mpr (sequenceWeight_pos ha (k + 1)).le
  refine ⟨fun hlt ↦ summable_of_sum_le (c := (∑' k : ℕ, ENNReal.ofReal
      ((sequenceWeight a (k + 1))⁻¹)).toReal) hnn fun s ↦ ?_, fun hsum ↦ ?_⟩
  · have htr := ENNReal.toReal_mono hlt.ne
      ((ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hnn k).trans_le (sum_le_tsum s))
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ hnn k)] at htr
  · rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]; exact ENNReal.ofReal_lt_top
/-- `sequencePhi a = ⊤` iff `fun k ↦ (sequenceWeight a k)⁻¹` is not summable in `ℝ`. -/
theorem sequencePhi_eq_top_iff_not_summable {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) :
    sequencePhi a = ⊤ ↔ ¬ Summable (fun k : ℕ ↦ (sequenceWeight a k)⁻¹) := by
  rw [← not_lt_top_iff, sequencePhi_lt_top_iff_summable ha]

/-! ### Prefix Telescoping and Deterministic Combinatorial Helpers -/

section PureHelpers
variable {K : ℕ} {Ω : Type*}
private def nextPrefix (Y : Fin K → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) (i : Fin K) (v : ℤ) :
    Fin (n + 2) → Fin K → ℤ := Fin.snoc (multiPrefix Y n ω) (Function.update (fun j ↦ Y j n ω) i v)
private noncomputable def branchAvg (W' : ℤ → ℕ → ℝ) (Y : Fin K → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω)
    (i : Fin K) (u v : ℝ) : ℝ :=
  multiEdgeWeight W' Y n (Y i n ω) ω /
    (multiEdgeWeight W' Y n (Y i n ω - 1) ω + multiEdgeWeight W' Y n (Y i n ω) ω) * u +
  multiEdgeWeight W' Y n (Y i n ω - 1) ω /
    (multiEdgeWeight W' Y n (Y i n ω - 1) ω + multiEdgeWeight W' Y n (Y i n ω) ω) * v
private theorem branchAvg_const {W' : ℤ → ℕ → ℝ} (hW : IsReinforcementScheme W')
    (Y : Fin K → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) (i : Fin K) (x : ℝ) : branchAvg W' Y n ω i x x = x := by
  have hs := add_pos (multiEdgeWeight_pos hW Y n (Y i n ω - 1) ω)
    (multiEdgeWeight_pos hW Y n (Y i n ω) ω)
  rw [branchAvg, ← add_mul, ← add_div, add_comm, div_self hs.ne', one_mul]
private theorem branchAvg_mono {W' : ℤ → ℕ → ℝ} (hW : IsReinforcementScheme W')
    (Y : Fin K → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) (i : Fin K) {u₁ u₂ v₁ v₂ : ℝ}
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) : branchAvg W' Y n ω i u₁ v₁ ≤ branchAvg W' Y n ω i u₂ v₂ := by
  have hwL := multiEdgeWeight_pos hW Y n (Y i n ω - 1) ω
  have hwR := multiEdgeWeight_pos hW Y n (Y i n ω) ω
  exact add_le_add (mul_le_mul_of_nonneg_left hu (div_nonneg hwR.le (add_pos hwL hwR).le))
    (mul_le_mul_of_nonneg_left hv (div_nonneg hwL.le (add_pos hwL hwR).le))
private theorem branchAvg_le {W' : ℤ → ℕ → ℝ} (hW : IsReinforcementScheme W')
    (Y : Fin K → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) (i : Fin K) {u v B : ℝ} (hu : u ≤ B) (hv : v ≤ B) :
    branchAvg W' Y n ω i u v ≤ B :=
  (branchAvg_mono hW Y n ω i hu hv).trans_eq (branchAvg_const hW Y n ω i B)
private theorem branchAvg_nonneg {W' : ℤ → ℕ → ℝ} (hW : IsReinforcementScheme W')
    (Y : Fin K → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) (i : Fin K) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ branchAvg W' Y n ω i u v :=
  (branchAvg_const hW Y n ω i 0).symm.trans_le (branchAvg_mono hW Y n ω i hu hv)
private theorem multiPrefix_succ_snoc (Y : Fin K → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    multiPrefix Y (n + 1) ω = Fin.snoc (multiPrefix Y n ω) (fun j ↦ Y j (n + 1) ω) := by
  ext r j; exact Fin.lastCases (by simp) (fun s ↦ by simp [Fin.snoc_castSucc]) r
private theorem sum_fin_snoc {n : ℕ} (P : ℤ → ℤ → Prop) [DecidableRel P]
    (δ : Fin (n + 1) → Fin K → ℤ) (y : Fin K → ℤ) :
    (∑ j : Fin K, ∑ r : Fin (n + 1), if P ((Fin.snoc (α := fun _ ↦ Fin K → ℤ) δ y) r.castSucc j)
        ((Fin.snoc (α := fun _ ↦ Fin K → ℤ) δ y) r.succ j) then 1 else 0) =
      (∑ j : Fin K, ∑ r : Fin n, if P (δ r.castSucc j) (δ r.succ j) then 1 else 0) +
        ∑ j : Fin K, if P (δ (Fin.last n) j) (y j) then 1 else 0 := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_castSucc]; simp only [
    show ∀ r : Fin n, r.castSucc.succ = r.succ.castSucc from fun _ ↦ Fin.ext rfl, Fin.snoc_castSucc,
    show (Fin.last n : Fin (n + 1)).succ = Fin.last (n + 1) from rfl, Fin.snoc_last]
private theorem sum_nextPrefix {n : ℕ} (P : ℤ → ℤ → Prop) [DecidableRel P] (hP : ∀ x, ¬ P x x)
    (Y : Fin K → ℕ → Ω → ℤ) (ω : Ω) (i : Fin K) (v : ℤ) :
    (∑ j : Fin K, ∑ r : Fin (n + 1),
      if P ((nextPrefix Y n ω i v) r.castSucc j) ((nextPrefix Y n ω i v) r.succ j) then 1 else 0) =
    (∑ j : Fin K, ∑ r : Fin n,
      if P ((multiPrefix Y n ω) r.castSucc j) ((multiPrefix Y n ω) r.succ j) then 1 else 0) +
      if P (Y i n ω) v then 1 else 0 := by
  rw [nextPrefix, sum_fin_snoc]; refine congrArg (_ + ·) ((Finset.sum_eq_single i
    (fun j _ hji ↦ by simp [Function.update_of_ne hji, hP])
    fun hm ↦ (hm (Finset.mem_univ _)).elim).trans (by simp))
private theorem prefixCrossingCount_nextPrefix {n : ℕ} (Y : Fin K → ℕ → Ω → ℤ) (ω : Ω)
    (i : Fin K) (v z : ℤ) : prefixCrossingCount (nextPrefix Y n ω i v) z =
      prefixCrossingCount (multiPrefix Y n ω) z + if edgeTraversed (Y i n ω) v z then 1 else 0 := by
  simpa only [prefixCrossingCount_def] using sum_nextPrefix (n := n)
    (fun u w ↦ edgeTraversed u w z) (fun x ↦ not_edgeTraversed_self x z) Y ω i v
private def prefixLeftMoves {n : ℕ} (z : ℤ) (δ : Fin (n + 1) → Fin K → ℤ) : ℕ :=
  ∑ j : Fin K, ∑ r : Fin n, if δ r.castSucc j = z ∧ δ r.succ j = z - 1 then 1 else 0
private theorem prefixLeftMoves_nextPrefix {n : ℕ} (z : ℤ) (Y : Fin K → ℕ → Ω → ℤ) (ω : Ω)
    (i : Fin K) (v : ℤ) : prefixLeftMoves z (nextPrefix Y n ω i v) =
      prefixLeftMoves z (multiPrefix Y n ω) + if Y i n ω = z ∧ v = z - 1 then 1 else 0 :=
  sum_nextPrefix (n := n) (fun u w ↦ u = z ∧ w = z - 1) (by omega) Y ω i v
private theorem prefixLeftMoves_multiPrefix_mono (Y : Fin K → ℕ → Ω → ℤ) (z : ℤ) (ω : Ω) :
    Monotone (fun n ↦ prefixLeftMoves z (multiPrefix Y n ω)) := monotone_nat_of_le_succ fun k ↦ by
  conv_rhs => rw [multiPrefix_succ_snoc Y k ω, prefixLeftMoves,
    sum_fin_snoc (fun u v ↦ u = z ∧ v = z - 1)]
  exact Nat.le_add_right _ _
private theorem sum_fin_le_sub {n : ℕ} (f : Fin n → ℤ) (g : Fin (n + 1) → ℤ)
    (hstep : ∀ r : Fin n, f r ≤ g r.succ - g r.castSucc) :
    (∑ r : Fin n, f r) ≤ g (Fin.last n) - g 0 := by
  induction n with | zero => simp | succ n ih => ?_
  rw [Fin.sum_univ_castSucc]
  have h1 := ih (fun r ↦ f r.castSucc) (fun r ↦ g r.castSucc) fun r ↦ by
    simpa only [show r.castSucc.succ = r.succ.castSucc from Fin.ext rfl] using hstep r.castSucc
  have h2 := hstep (Fin.last n); simp only [Fin.castSucc_zero] at h1
  rw [show (Fin.last n : Fin (n + 1)).succ = Fin.last (n + 1) from rfl] at h2; linarith
private theorem one_div_card_fin_mul_sum_const [NeZero K] (x : ℝ) :
    (1 / (K : ℝ)) * ∑ _i : Fin K, x = x := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne K)), one_mul]
private def stepTrap (z u v : ℤ) : Prop :=
  (u < z ∧ v ≤ z) ∨ ((u = z ∨ u = z + 1) ∧ (v = z ∨ v = z + 1))
private instance instDecidableStepTrap (z u v : ℤ) : Decidable (stepTrap z u v) := by
  unfold stepTrap; infer_instance
private def prefixTrapped {n : ℕ} (z : ℤ) (y₀ : Fin K → ℤ) (δ : Fin (n + 1) → Fin K → ℤ) : Prop :=
  δ 0 = y₀ ∧ ∀ r : Fin n, ∀ j : Fin K, stepTrap z (δ r.castSucc j) (δ r.succ j)
private instance instDecidablePrefixTrapped {n : ℕ} (z : ℤ) (y₀ : Fin K → ℤ)
    (δ : Fin (n + 1) → Fin K → ℤ) : Decidable (prefixTrapped z y₀ δ) := by
  unfold prefixTrapped; infer_instance
private theorem prefixTrapped_le_add_one {n : ℕ} {z : ℤ} {y₀ : Fin K → ℤ} (hy₀ : ∀ j, y₀ j ≤ z)
    {δ : Fin (n + 1) → Fin K → ℤ} (hδ : prefixTrapped z y₀ δ) (r : Fin (n + 1)) (j : Fin K) :
    δ r j ≤ z + 1 := Fin.cases (by rw [hδ.1]; have := hy₀ j; omega)
  (fun s ↦ by rcases hδ.2 s j with ⟨_, h⟩ | ⟨_, h | h⟩ <;> omega) r
private theorem prefixTrapped_nextPrefix {n : ℕ} {z : ℤ} {x₀ : Fin K → ℤ} (hz : ∀ j, x₀ j < z)
    {X : Fin K → ℕ → Ω → ℤ} {ω : Ω} (htr : prefixTrapped z x₀ (multiPrefix X n ω)) (i : Fin K)
    {v : ℤ} (hv : stepTrap z (X i n ω) v) : prefixTrapped z x₀ (nextPrefix X n ω i v) := by
  have h0 : (nextPrefix X n ω i v) 0 = x₀ := by
    rw [nextPrefix, show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl,
      Fin.snoc_castSucc, htr.1]
  refine ⟨h0, fun r j ↦ Fin.lastCases ?_ (fun s ↦ by
    simpa only [nextPrefix, show s.castSucc.succ = s.succ.castSucc from Fin.ext rfl,
      Fin.snoc_castSucc] using htr.2 s j) r⟩
  simp only [nextPrefix, Fin.snoc_castSucc,
    show (Fin.last n : Fin (n + 1)).succ = Fin.last (n + 1) from rfl, Fin.snoc_last,
    multiPrefix_apply, Fin.val_last]
  rcases eq_or_ne j i with rfl | hji; · simpa using hv
  have hj_le : X j n ω ≤ z + 1 := by
    simpa using prefixTrapped_le_add_one (fun l ↦ (hz l).le) htr (Fin.last n) j
  simp only [Function.update_of_ne hji, stepTrap]; omega
private theorem prefixTrapped_crossing_bounds {n : ℕ} {z : ℤ} {x₀ : Fin K → ℤ}
    (hz : ∀ j, x₀ j < z) {δ : Fin (n + 1) → Fin K → ℤ} (hδ : prefixTrapped z x₀ δ) :
    prefixCrossingCount δ (z + 1) = 0 ∧ prefixCrossingCount δ (z - 1) ≤ K := by
  refine ⟨by rw [prefixCrossingCount_def]
             refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
             rw [ite_eq_right_iff]; intro hed; rw [edgeTraversed_iff] at hed
             have := prefixTrapped_le_add_one (fun i ↦ (hz i).le) hδ r.castSucc j
             have := prefixTrapped_le_add_one (fun i ↦ (hz i).le) hδ r.succ j; omega, ?_⟩
  rw [prefixCrossingCount_def]; refine (Finset.sum_le_sum fun j _ ↦ (?_ : _ ≤ 1)).trans_eq (by simp)
  have hsum := sum_fin_le_sub
    (fun r : Fin n ↦ if edgeTraversed (δ r.castSucc j) (δ r.succ j) (z - 1) then (1 : ℤ) else 0)
    (fun r : Fin (n + 1) ↦ if δ r j < z then (0 : ℤ) else 1) fun r ↦ by
      simp only [edgeTraversed_iff]; rcases hδ.2 r j with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> omega
  rw [hδ.1, ite_eq_left (hz j)] at hsum
  split_ifs at hsum <;> exact Nat.cast_le.mp (show ((_ : ℕ) : ℤ) ≤ 1 by push_cast; omega)
private noncomputable def trapRemWeight (a : ℕ → ℝ) (K k : ℕ) : ℝ :=
  Real.exp (- sequenceWeight a K * ∑' r : ℕ, (sequenceWeight a (r + k))⁻¹)
private theorem trapRemWeight_pos (a : ℕ → ℝ) (K k : ℕ) : 0 < trapRemWeight a K k := Real.exp_pos _
private theorem trapRemWeight_le_one {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) (K k : ℕ) :
    trapRemWeight a K k ≤ 1 := by
  rw [trapRemWeight, Real.exp_le_one_iff]; nlinarith [(sequenceWeight_pos ha K).le,
    (tsum_nonneg fun r ↦ inv_nonneg.mpr (sequenceWeight_pos ha (r + k)).le :
      0 ≤ ∑' r : ℕ, (sequenceWeight a (r + k))⁻¹)]
private theorem trapRemWeight_le_branch {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l)
    (hsum : Summable (fun k : ℕ ↦ (sequenceWeight a k)⁻¹)) {k : ℕ} {w v : ℝ}
    (hw0 : 0 ≤ w) (hwK : w ≤ sequenceWeight a K) (hv : 0 ≤ v) :
    trapRemWeight a K k ≤ sequenceWeight a k / (w + sequenceWeight a k) * trapRemWeight a K (k + 1)
      + w / (w + sequenceWeight a k) * v := by
  have hα := sequenceWeight_pos ha k; have hM : 0 ≤ sequenceWeight a K := hw0.trans hwK
  have hsplit : (∑' r : ℕ, (sequenceWeight a (r + k))⁻¹) =
      (sequenceWeight a k)⁻¹ + ∑' r : ℕ, (sequenceWeight a (r + (k + 1)))⁻¹ := by
    rw [((_root_.summable_nat_add_iff k).mpr hsum).tsum_eq_zero_add, Nat.zero_add]
    exact congrArg (_ + ·) (tsum_congr fun r ↦ by rw [Nat.add_assoc r 1 k, Nat.add_comm 1 k])
  have hbr : Real.exp (- (sequenceWeight a K * (sequenceWeight a k)⁻¹)) ≤
      sequenceWeight a k / (w + sequenceWeight a k) :=
    (Real.exp_neg _).trans_le ((inv_anti₀ (by positivity) (Real.add_one_le_exp _)).trans
      ((by have := hα.ne'; field_simp : _ =
          sequenceWeight a k / (sequenceWeight a K + sequenceWeight a k)).trans_le
        (div_le_div_of_nonneg_left hα.le (by linarith) (by linarith))))
  rw [show trapRemWeight a K k = Real.exp (- (sequenceWeight a K * (sequenceWeight a k)⁻¹)) *
    trapRemWeight a K (k + 1) by
      rw [trapRemWeight, trapRemWeight, ← Real.exp_add, hsplit]; congr 1; ring]
  exact (mul_le_mul_of_nonneg_right hbr (trapRemWeight_pos a K _).le).trans
    (le_add_of_nonneg_right (mul_nonneg (div_nonneg hw0 (by linarith)) hv))
private noncomputable def trapPotential (a : ℕ → ℝ) (K : ℕ) (z : ℤ) (x₀ : Fin K → ℤ)
    {n : ℕ} (δ : Fin (n + 1) → Fin K → ℤ) : ℝ :=
  if prefixTrapped z x₀ δ then trapRemWeight a K (prefixCrossingCount δ z) else 0
private theorem trapPotential_nonneg (a : ℕ → ℝ) (K : ℕ) (z : ℤ) (x₀ : Fin K → ℤ)
    {n : ℕ} (δ : Fin (n + 1) → Fin K → ℤ) : 0 ≤ trapPotential a K z x₀ δ := by
  dsimp only [trapPotential]; split_ifs; exacts [(trapRemWeight_pos a K _).le, le_rfl]
private theorem trapPotential_le_one {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) (K : ℕ) (z : ℤ)
    (x₀ : Fin K → ℤ) {n : ℕ} (δ : Fin (n + 1) → Fin K → ℤ) : trapPotential a K z x₀ δ ≤ 1 := by
  dsimp only [trapPotential]; split_ifs; exacts [trapRemWeight_le_one ha K _, zero_le_one]
private theorem exists_hit_le_of_step_le_one {u : ℕ → ℤ} (hu : ∀ k, |u (k + 1) - u k| ≤ 1)
    {z : ℤ} (h0 : u 0 < z) {n : ℕ} (hn : z ≤ u n) : ∃ s ≤ n, u s = z := by
  obtain ⟨s, hs, heq⟩ := exists_eq_between_of_step_le_one (f := fun k ↦ u k - z)
    (fun k ↦ by have := abs_le.mp (hu k); exact abs_le.mpr ⟨by omega, by omega⟩)
    (Nat.zero_le n) (Or.inl ⟨by omega, by omega⟩); exact ⟨s, hs.2, sub_eq_zero.mp heq⟩
private def prefixStayUnit {n : ℕ} (z : ℤ) (δ : Fin (n + 1) → Fin K → ℤ) : Prop :=
  prefixCrossingCount δ z = 0 ∧ ∀ r : Fin n, ∀ j : Fin K, |δ r.succ j - δ r.castSucc j| ≤ 1
private instance instDecidablePrefixStayUnit {n : ℕ} (z : ℤ) (δ : Fin (n + 1) → Fin K → ℤ) :
    Decidable (prefixStayUnit z δ) := by unfold prefixStayUnit; infer_instance
private theorem prefixStayUnit_crossing_bound {n : ℕ} {z : ℤ}
    {δ : Fin (n + 1) → Fin K → ℤ} (hδ : prefixStayUnit z δ) :
    prefixCrossingCount δ (z - 1) ≤ 2 * prefixLeftMoves z δ + K := by
  have hno (r : Fin n) (j : Fin K) : ¬ edgeTraversed (δ r.castSucc j) (δ r.succ j) z := fun hed ↦ by
    have h0 := hδ.1; rw [prefixCrossingCount_def, Finset.sum_eq_zero_iff] at h0
    exact absurd (Finset.sum_eq_zero_iff.mp (h0 j (Finset.mem_univ j)) r (Finset.mem_univ r))
      (by simp [hed])
  have hwalker (j : Fin K) :
      (∑ r : Fin n, if edgeTraversed (δ r.castSucc j) (δ r.succ j) (z - 1) then 1 else 0) ≤
        2 * (∑ r : Fin n, if δ r.castSucc j = z ∧ δ r.succ j = z - 1 then 1 else 0) + 1 := by
    have hsum := sum_fin_le_sub (fun r : Fin n ↦
        (if edgeTraversed (δ r.castSucc j) (δ r.succ j) (z - 1) then (1 : ℤ) else 0) -
          2 * (if δ r.castSucc j = z ∧ δ r.succ j = z - 1 then (1 : ℤ) else 0))
      (fun r : Fin (n + 1) ↦ if δ r j = z then (1 : ℤ) else 0) fun r ↦ by
        have := abs_le.mp (hδ.2 r j); have h2 := hno r j
        simp only [edgeTraversed_iff] at h2 ⊢; split_ifs <;> omega
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    split_ifs at hsum <;> exact Nat.cast_le.mp (show ((_ : ℕ) : ℤ) ≤ ((_ : ℕ) : ℤ) by
      push_cast; omega)
  rw [prefixCrossingCount_def, prefixLeftMoves]
  exact (Finset.sum_le_sum fun j _ ↦ hwalker j).trans_eq (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp)
private noncomputable def stayFactor (a : ℕ → ℝ) (w₀ : ℝ) (L m : ℕ) : ℝ :=
  ∏ r ∈ Finset.range m, ((sequenceWeight a (L + 2 * r) + w₀) / sequenceWeight a (L + 2 * r))
private theorem stayFactor_succ (a : ℕ → ℝ) (w₀ : ℝ) (L m : ℕ) : stayFactor a w₀ L (m + 1) =
    stayFactor a w₀ L m * ((sequenceWeight a (L + 2 * m) + w₀) / sequenceWeight a (L + 2 * m)) :=
  by simp only [stayFactor, Finset.prod_range_succ]
private theorem stayFactor_ge_one_add_sum {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) {w₀ : ℝ}
    (hw₀ : 0 ≤ w₀) (L m : ℕ) :
    1 + ∑ r ∈ Finset.range m, (w₀ / sequenceWeight a (L + 2 * r)) ≤ stayFactor a w₀ L m := by
  induction m with | zero => simp [stayFactor] | succ m ih => ?_
  have hpos := sequenceWeight_pos ha (L + 2 * m); rw [Finset.sum_range_succ, stayFactor_succ,
    show (sequenceWeight a (L + 2 * m) + w₀) / sequenceWeight a (L + 2 * m) =
      1 + w₀ / sequenceWeight a (L + 2 * m) by rw [add_div, div_self hpos.ne']]
  nlinarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.range m) ↦
    div_nonneg hw₀ (sequenceWeight_pos ha (L + 2 * r)).le, div_nonneg hw₀ hpos.le]
private theorem one_le_stayFactor {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (L m : ℕ) : 1 ≤ stayFactor a w₀ L m :=
  (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
    div_nonneg hw₀ (sequenceWeight_pos ha _).le)).trans (stayFactor_ge_one_add_sum ha hw₀ L m)
private theorem monotone_stayFactor {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (L : ℕ) : Monotone (stayFactor a w₀ L) := monotone_nat_of_le_succ fun m ↦ by
  rw [stayFactor_succ]; exact le_mul_of_one_le_right (zero_le_one.trans
    (one_le_stayFactor ha hw₀ L m)) ((one_le_div (sequenceWeight_pos ha (L + 2 * m))).mpr
      (by linarith))
private theorem stayFactor_unbounded_of_not_summable {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l)
    (hnot_sum : ¬ Summable (fun k : ℕ ↦ (sequenceWeight a k)⁻¹)) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (L : ℕ) (B : ℝ) : ∃ m : ℕ, B ≤ stayFactor a w₀ L m := by
  have hnot_shift : ¬ Summable (fun s : ℕ ↦ (sequenceWeight a (s + L))⁻¹) :=
    fun hs ↦ hnot_sum ((_root_.summable_nat_add_iff L).mp hs)
  have hnn (s : ℕ) : 0 ≤ (sequenceWeight a (s + L))⁻¹ := inv_nonneg.mpr (sequenceWeight_pos ha _).le
  have h2M (M : ℕ) : ∑ s ∈ Finset.range (2 * M), (sequenceWeight a (s + L))⁻¹ ≤
      2 * ∑ r ∈ Finset.range M, (sequenceWeight a (L + 2 * r))⁻¹ := by
    induction M with | zero => simp | succ k ih => ?_
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      mul_add, show 2 * k + L = L + 2 * k by omega]
    linarith [inv_anti₀ (sequenceWeight_pos ha _) (monotone_sequenceWeight ha
      (show L + 2 * k ≤ 2 * k + 1 + L by omega))]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (2 * max 0 B) / w₀ ≤ ∑ s ∈ Finset.range N, (sequenceWeight a (s + L))⁻¹
    := by by_contra hbdd; push Not at hbdd
          exact hnot_shift (summable_of_sum_range_le hnn fun N ↦ (hbdd N).le)
  have hmul : w₀ * ∑ r ∈ Finset.range N, (sequenceWeight a (L + 2 * r))⁻¹ =
      ∑ r ∈ Finset.range N, (w₀ / sequenceWeight a (L + 2 * r)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ div_eq_mul_inv w₀ _
  exact ⟨N, by nlinarith [stayFactor_ge_one_add_sum ha hw₀.le L N, le_max_right 0 B,
    (div_le_iff₀ hw₀).mp ((hN.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega : N ≤ 2 * N)) fun s _ _ ↦ hnn s)).trans (h2M N))]⟩
private noncomputable def stayPotential (a : ℕ → ℝ) (w₀ : ℝ) (L : ℕ) (z : ℤ) {n : ℕ}
    (δ : Fin (n + 1) → Fin K → ℤ) : ℝ :=
  if prefixStayUnit z δ then stayFactor a w₀ L (prefixLeftMoves z δ) else 0
private theorem stayPotential_nonneg {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (L : ℕ) (z : ℤ) {n : ℕ} (δ : Fin (n + 1) → Fin K → ℤ) : 0 ≤ stayPotential a w₀ L z δ := by
  dsimp only [stayPotential]; split_ifs
  exacts [zero_le_one.trans (one_le_stayFactor ha hw₀ L _), le_rfl]
private theorem stayPotential_le_bound {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (L : ℕ) (z : ℤ) {n : ℕ} (δ : Fin (n + 1) → Fin K → ℤ) :
    stayPotential a w₀ L z δ ≤ stayFactor a w₀ L (K * n) := by
  dsimp only [stayPotential]; split_ifs
  · refine monotone_stayFactor ha hw₀ L ?_; rw [prefixLeftMoves]
    exact (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by
      split_ifs <;> [exact le_rfl; exact Nat.zero_le 1]).trans_eq (by simp)
  · exact zero_le_one.trans (one_le_stayFactor ha hw₀ L _)
private def stayAndInfMovesEvent (Y : Fin K → ℕ → Ω → ℤ) (z : ℤ) : Set Ω :=
  (⋂ n : ℕ, (multiPrefix Y n) ⁻¹' {δ | prefixStayUnit z δ}) ∩
    ⋂ R : ℕ, ⋃ n : ℕ, (multiPrefix Y n) ⁻¹' {δ | R ≤ prefixLeftMoves z δ}
end PureHelpers

/-! ### Martingale/Expectation Estimates for Both Regimes -/

section MeasureHelpers
variable {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
private theorem integrable_multiPrefix {n : ℕ} {Y : Fin K → ℕ → Ω → ℤ}
    (hY : ∀ i m, Measurable (Y i m)) {Q : Measure Ω} [IsProbabilityMeasure Q]
    {f : (Fin (n + 1) → Fin K → ℤ) → ℝ} {B : ℝ} (hf : ∀ δ, |f δ| ≤ B) :
    Integrable (fun ω ↦ f (multiPrefix Y n ω)) Q :=
  Integrable.of_bound (((measurable_of_countable (f := f)).comp
    (measurable_multiPrefix hY n)).aestronglyMeasurable) B
    (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using hf _)
private theorem integral_multiPrefix_succ_le {n : ℕ} [NeZero K] {W' : ℤ → ℕ → ℝ}
    {y₀ : Fin K → ℤ} {Y : Fin K → ℕ → Ω → ℤ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hY : IsMultiWalkerERRW W' y₀ Y Q) {f : (Fin (n + 1) → Fin K → ℤ) → ℝ}
    {g : (Fin (n + 2) → Fin K → ℤ) → ℝ} {Bf Bg : ℝ} (hf : ∀ δ, |f δ| ≤ Bf) (hg : ∀ δ, |g δ| ≤ Bg)
    (hbranch : ∀ ω (i : Fin K), branchAvg W' Y n ω i (g (nextPrefix Y n ω i (Y i n ω + 1)))
        (g (nextPrefix Y n ω i (Y i n ω - 1))) ≤ f (multiPrefix Y n ω)) :
    ∫ ω, g (multiPrefix Y (n + 1) ω) ∂Q ≤ ∫ ω, f (multiPrefix Y n ω) ∂Q := by
  rw [← integral_condExp ((multiHistory Y hY.measurable_X).le n)]
  refine integral_mono_ae integrable_condExp (integrable_multiPrefix hY.measurable_X hf) ?_
  filter_upwards [hY.condExp_next_step_of_bounded hg] with ω hω
  rw [hω, ← one_div_card_fin_mul_sum_const (K := K) (f (multiPrefix Y n ω))]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hbranch ω i) (by positivity)
private theorem integral_multiPrefix_le_succ {n : ℕ} [NeZero K] {W' : ℤ → ℕ → ℝ}
    {y₀ : Fin K → ℤ} {Y : Fin K → ℕ → Ω → ℤ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hY : IsMultiWalkerERRW W' y₀ Y Q) {f : (Fin (n + 1) → Fin K → ℤ) → ℝ}
    {g : (Fin (n + 2) → Fin K → ℤ) → ℝ} {Bf Bg : ℝ} (hf : ∀ δ, |f δ| ≤ Bf) (hg : ∀ δ, |g δ| ≤ Bg)
    (hbranch : ∀ ω (i : Fin K), f (multiPrefix Y n ω) ≤
      branchAvg W' Y n ω i (g (nextPrefix Y n ω i (Y i n ω + 1)))
        (g (nextPrefix Y n ω i (Y i n ω - 1)))) :
    ∫ ω, f (multiPrefix Y n ω) ∂Q ≤ ∫ ω, g (multiPrefix Y (n + 1) ω) ∂Q := by
  have hneg := integral_multiPrefix_succ_le hY (f := fun δ ↦ -f δ) (g := fun δ ↦ -g δ)
    (fun δ ↦ by simpa only [abs_neg] using hf δ) (fun δ ↦ by simpa only [abs_neg] using hg δ)
    fun ω i ↦ by simpa only [branchAvg, mul_neg, ← neg_add, neg_le_neg_iff] using hbranch ω i
  simpa only [integral_neg, neg_le_neg_iff] using hneg
private theorem measurableSet_stayAndInfMovesEvent {Y : Fin K → ℕ → Ω → ℤ}
    (hY : ∀ i m, Measurable (Y i m)) (z : ℤ) : MeasurableSet (stayAndInfMovesEvent Y z) :=
  (MeasurableSet.iInter fun n ↦ (measurable_multiPrefix hY n) MeasurableSet.of_discrete).inter
    (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
      (measurable_multiPrefix hY n) MeasurableSet.of_discrete)
private theorem measure_hit_add_two_le [NeZero K] {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l)
    (hsum : Summable (fun k : ℕ ↦ (sequenceWeight a k)⁻¹)) {x₀ : Fin K → ℤ}
    {X : Fin K → ℕ → Ω → ℤ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsMultiWalkerERRW (sequenceReinforcement a) x₀ X P) {z : ℤ} (hz : ∀ i, x₀ i < z) :
    P {ω | ∃ n : ℕ, ∃ i : Fin K, X i n ω = z + 2} ≤
      ENNReal.ofReal (1 - trapRemWeight a K 0) * P {ω | ∃ n : ℕ, ∃ i : Fin K, X i n ω = z} := by
  let c := trapRemWeight a K 0
  have hbd {k : ℕ} (δ : Fin (k + 1) → Fin K → ℤ) : |trapPotential a K z x₀ δ| ≤ 1 := by
    rw [abs_of_nonneg (trapPotential_nonneg a K z x₀ δ)]; exact trapPotential_le_one ha K z x₀ δ
  have hstep_int (n : ℕ) : ∫ ω, trapPotential a K z x₀ (multiPrefix X n ω) ∂P ≤
      ∫ ω, trapPotential a K z x₀ (multiPrefix X (n + 1) ω) ∂P := by
    refine integral_multiPrefix_le_succ h hbd hbd fun ω i ↦ ?_
    by_cases htr : prefixTrapped z x₀ (multiPrefix X n ω)
    · rw [trapPotential, ite_eq_left htr]; let k := prefixCrossingCount (multiPrefix X n ω) z
      obtain ⟨hc1, hc_sub⟩ := prefixTrapped_crossing_bounds hz htr
      have hw_z : multiEdgeWeight (sequenceReinforcement a) X n z ω = sequenceWeight a k := by
        simp [multiEdgeWeight_def, ← prefixCrossingCount_multiPrefix, k]
      have hw_z1 : multiEdgeWeight (sequenceReinforcement a) X n (z + 1) ω = 1 := by
        simp [multiEdgeWeight_def, ← prefixCrossingCount_multiPrefix, hc1]
      have hw_sub1 : multiEdgeWeight (sequenceReinforcement a) X n (z - 1) ω ≤ sequenceWeight a K :=
        by simpa [multiEdgeWeight_def, ← prefixCrossingCount_multiPrefix] using
             monotone_sequenceWeight ha hc_sub
      have hle_z1 : X i n ω ≤ z + 1 := by
        simpa using prefixTrapped_le_add_one (fun l ↦ (hz l).le) htr (Fin.last n) i
      by_cases hlt : X i n ω < z
      · have hpR := prefixTrapped_nextPrefix hz htr i (v := X i n ω + 1) (Or.inl ⟨hlt, by omega⟩)
        have hpL := prefixTrapped_nextPrefix hz htr i (v := X i n ω - 1) (Or.inl ⟨hlt, by omega⟩)
        rw [trapPotential, ite_eq_left hpR, prefixCrossingCount_nextPrefix,
          ite_eq_right (by rw [edgeTraversed_iff]; omega), Nat.add_zero, trapPotential,
          ite_eq_left hpL, prefixCrossingCount_nextPrefix,
          ite_eq_right (by rw [edgeTraversed_iff]; omega), Nat.add_zero, branchAvg_const h.scheme]
      · by_cases heq_z : X i n ω = z
        · have hpR := prefixTrapped_nextPrefix hz htr i (v := X i n ω + 1)
            (Or.inr ⟨Or.inl heq_z, Or.inr (by omega)⟩)
          rw [branchAvg, trapPotential, ite_eq_left hpR, prefixCrossingCount_nextPrefix,
            ite_eq_left (by rw [heq_z, edgeTraversed_iff]; omega), heq_z, hw_z]
          exact trapRemWeight_le_branch ha hsum (multiEdgeWeight_pos h.scheme X n _ ω).le hw_sub1
            (trapPotential_nonneg a K z x₀ _)
        · have heq_z1 : X i n ω = z + 1 := by omega
          have hpL := prefixTrapped_nextPrefix hz htr i (v := X i n ω - 1)
            (Or.inr ⟨Or.inr heq_z1, Or.inl (by omega)⟩)
          rw [branchAvg, add_comm, trapPotential, ite_eq_left hpL, prefixCrossingCount_nextPrefix,
            ite_eq_left (by rw [edgeTraversed_iff]; omega), heq_z1, show z + 1 - 1 = z by omega,
            hw_z, hw_z1, add_comm (sequenceWeight a k) 1]; exact trapRemWeight_le_branch ha hsum
            zero_le_one (one_le_sequenceWeight ha K) (trapPotential_nonneg a K z x₀ _)
    · rw [trapPotential, ite_eq_right htr]; exact branchAvg_nonneg h.scheme X n ω i
        (trapPotential_nonneg a K z x₀ _) (trapPotential_nonneg a K z x₀ _)
  have hc_le_int (n : ℕ) : c ≤ ∫ ω, trapPotential a K z x₀ (multiPrefix X n ω) ∂P := by
    have hae : (fun ω ↦ trapPotential a K z x₀ (multiPrefix X 0 ω)) =ᵐ[P] fun _ ↦ c := by
      filter_upwards [h.init_pos] with ω hinit; simp [trapPotential, c,
        show prefixTrapped z x₀ (multiPrefix X 0 ω) from
          ⟨funext fun j ↦ by simpa using hinit j, fun r ↦ Fin.elim0 r⟩]
    rw [← show ∫ ω, trapPotential a K z x₀ (multiPrefix X 0 ω) ∂P = c by
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]]
    exact Nat.rec le_rfl (fun k ih ↦ ih.trans (hstep_int k)) n
  let HitBy (w : ℤ) (n : ℕ) : Set Ω := (multiPrefix X n) ⁻¹' {δ | ∃ r j, δ r j = w}
  have hHB_m (w : ℤ) (n : ℕ) : MeasurableSet (HitBy w n) :=
    (measurable_multiPrefix h.measurable_X n) MeasurableSet.of_discrete
  have hHB_mono (w : ℤ) : Monotone (HitBy w) := fun n₁ n₂ hn ω ⟨r, j, hrj⟩ ↦
    ⟨⟨r.1, by omega⟩, j, by simpa [multiPrefix_apply] using hrj⟩
  have hHB_union (w : ℤ) : (⋃ n : ℕ, HitBy w n) = {ω | ∃ m : ℕ, ∃ i : Fin K, X i m ω = w} := by
    ext ω; simp only [HitBy, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, multiPrefix_apply]
    exact ⟨fun ⟨_, r, i, hri⟩ ↦ ⟨r.1, i, hri⟩, fun ⟨m, i, hmi⟩ ↦ ⟨m, Fin.last m, i, hmi⟩⟩
  have hstep_n (n : ℕ) : P (HitBy (z + 2) n) ≤ ENNReal.ofReal (1 - c) * P (HitBy z n) := by
    let H₁ := HitBy z n; let H₂ := HitBy (z + 2) n
    have hH₁ : MeasurableSet H₁ := hHB_m z n; have hH₂ : MeasurableSet H₂ := hHB_m (z + 2) n
    let g₁ : Ω → ℝ := fun ω ↦ c + (1 - c) * H₁.indicator (fun _ ↦ (1 : ℝ)) ω
    let g₂ : Ω → ℝ := H₂.indicator (fun _ ↦ (1 : ℝ)); have hg₁ : Integrable g₁ P :=
      (integrable_const c).add (((integrable_const (1 : ℝ)).indicator hH₁).const_mul (1 - c))
    have hg₂ : Integrable g₂ P := (integrable_const (1 : ℝ)).indicator hH₂
    have hae_pt : (fun ω ↦ trapPotential a K z x₀ (multiPrefix X n ω)) ≤ᵐ[P] g₁ - g₂ := by
      filter_upwards [h.init_pos, ae_all_iff.mpr h.ae_abs_step_le_one] with ω hinit hunit
      have hhit (r : Fin (n + 1)) (j : Fin K) (hge : z ≤ multiPrefix X n ω r j) : ω ∈ H₁ := by
        obtain ⟨s, hs, heq⟩ := exists_hit_le_of_step_le_one (u := fun k ↦ X j k ω) (n := r.1)
          (hunit j) (by rw [hinit j]; exact hz j) (by simpa [multiPrefix_apply] using hge)
        exact ⟨⟨s, lt_of_le_of_lt hs r.isLt⟩, j, by simpa [multiPrefix_apply]⟩
      dsimp only [Pi.sub_apply, g₁, g₂]; by_cases h2 : ω ∈ H₂
      · have ⟨r, j, hrj⟩ := h2
        have hnot_tr : ¬ prefixTrapped z x₀ (multiPrefix X n ω) := fun htr ↦ by
          have := prefixTrapped_le_add_one (fun i ↦ (hz i).le) htr r j; omega
        rw [Set.indicator_of_mem (hhit r j (by omega)), Set.indicator_of_mem h2, trapPotential,
          ite_eq_right hnot_tr]; linarith
      · rw [Set.indicator_of_notMem h2, sub_zero]; by_cases h1 : ω ∈ H₁
        · rw [Set.indicator_of_mem h1]
          linarith [trapPotential_le_one ha K z x₀ (multiPrefix X n ω)]
        · rw [Set.indicator_of_notMem h1, mul_zero, add_zero]
          by_cases htr : prefixTrapped z x₀ (multiPrefix X n ω)
          · have hlt_all (r : Fin (n + 1)) (j : Fin K) : multiPrefix X n ω r j < z :=
              lt_of_not_ge fun hge ↦ h1 (hhit r j hge)
            have hc0 : prefixCrossingCount (multiPrefix X n ω) z = 0 := by
              rw [prefixCrossingCount_def]; refine Finset.sum_eq_zero fun j _ ↦
                Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun hed ↦ ?_
              rw [edgeTraversed_iff] at hed; have := hlt_all r.castSucc j
              have := hlt_all r.succ j; omega
            rw [trapPotential, ite_eq_left htr, hc0]
          · rw [trapPotential, ite_eq_right htr]; exact (trapRemWeight_pos a K 0).le
    have hle : c ≤ c + (1 - c) * P.real H₁ - P.real H₂ := (hc_le_int n).trans
      ((integral_mono_ae (integrable_multiPrefix h.measurable_X hbd) (hg₁.sub hg₂) hae_pt).trans_eq
        (by rw [Pi.sub_def, integral_sub hg₁ hg₂, integral_add (integrable_const c)
              (((integrable_const (1 : ℝ)).indicator hH₁).const_mul (1 - c)), integral_const,
              probReal_univ, one_smul, integral_const_mul, integral_indicator_const _ hH₁,
              integral_indicator_const _ hH₂, smul_eq_mul, mul_one, smul_eq_mul, mul_one]))
    have hreal_bd : P.real H₂ ≤ (1 - c) * P.real H₁ := by linarith
    dsimp only [Measure.real, c] at hreal_bd; rw [← ENNReal.ofReal_toReal (measure_ne_top P H₂),
      ← ENNReal.ofReal_toReal (measure_ne_top P H₁),
      ← ENNReal.ofReal_mul (sub_nonneg.mpr (trapRemWeight_le_one ha K 0))]
    exact ENNReal.ofReal_le_ofReal hreal_bd
  rw [← hHB_union (z + 2), ← hHB_union z, (hHB_mono (z + 2)).measure_iUnion,
    (hHB_mono z).measure_iUnion, ENNReal.mul_iSup]; exact iSup_mono hstep_n
private theorem measure_stay_and_inf_moves_eq_zero [NeZero K] {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l)
    (hnot_sum : ¬ Summable (fun k : ℕ ↦ (sequenceWeight a k)⁻¹))
    {k₀ : ℕ} {w₀ : ℝ} (hw₀ : 0 < w₀) {z : ℤ} {W' : ℤ → ℕ → ℝ} {y₀ : Fin K → ℤ}
    (hW'_left : ∀ c : ℕ, W' (z - 1) c = sequenceWeight a (k₀ + c))
    (hW'_right : ∀ c : ℕ, w₀ ≤ W' z c) {Y : Fin K → ℕ → Ω → ℤ} {Q : Measure Ω}
    [IsProbabilityMeasure Q] (hY : IsMultiWalkerERRW W' y₀ Y Q) :
    Q (stayAndInfMovesEvent Y z) = 0 := by
  let L : ℕ := k₀ + K; have hbd {k : ℕ} (δ : Fin (k + 1) → Fin K → ℤ) :
      |stayPotential a w₀ L z δ| ≤ stayFactor a w₀ L (K * k) := by
    rw [abs_of_nonneg (stayPotential_nonneg ha hw₀.le L z δ)]
    exact stayPotential_le_bound ha hw₀.le L z δ
  have hstep_int (n : ℕ) : ∫ ω, stayPotential a w₀ L z (multiPrefix Y (n + 1) ω) ∂Q ≤
      ∫ ω, stayPotential a w₀ L z (multiPrefix Y n ω) ∂Q := by
    refine integral_multiPrefix_succ_le hY hbd hbd fun ω i ↦ ?_
    by_cases hst : prefixStayUnit z (multiPrefix Y n ω)
    · let m := prefixLeftMoves z (multiPrefix Y n ω)
      conv_rhs => rw [stayPotential, ite_eq_left hst]
      have hv_le (v : ℤ) : stayPotential a w₀ L z (nextPrefix Y n ω i v) ≤
          stayFactor a w₀ L (m + if Y i n ω = z ∧ v = z - 1 then 1 else 0) := by
        by_cases h1 : prefixStayUnit z (nextPrefix Y n ω i v) <;>
          [rw [stayPotential, ite_eq_left h1, prefixLeftMoves_nextPrefix];
           (rw [stayPotential, ite_eq_right h1];
            exact zero_le_one.trans (one_le_stayFactor ha hw₀.le L _))]
      by_cases heq_z : Y i n ω = z
      · have hnotR : ¬ prefixStayUnit z (nextPrefix Y n ω i (Y i n ω + 1)) := fun hR ↦ by
          have h0 := hR.1; rw [prefixCrossingCount_nextPrefix, heq_z] at h0; simp at h0
        have hwL_le : multiEdgeWeight W' Y n (z - 1) ω ≤ sequenceWeight a (L + 2 * m) := by
          have hc_le := prefixStayUnit_crossing_bound hst
          rw [prefixCrossingCount_multiPrefix] at hc_le; rw [multiEdgeWeight_def, hW'_left]
          exact monotone_sequenceWeight ha (by dsimp only [L]; omega)
        have hwR_ge : w₀ ≤ multiEdgeWeight W' Y n z ω := multiEdgeWeight_def .. ▸ hW'_right _
        have hvL := hv_le (Y i n ω - 1); simp only [heq_z, true_and, ↓reduceIte] at hvL
        rw [branchAvg, stayPotential, ite_eq_right hnotR, mul_zero, zero_add, heq_z]
        have hwL_pos := multiEdgeWeight_pos hY.scheme Y n (z - 1) ω
        have hwR_pos := multiEdgeWeight_pos hY.scheme Y n z ω
        let α := sequenceWeight a (L + 2 * m); have hα_pos := sequenceWeight_pos ha (L + 2 * m)
        have hfrac_le : multiEdgeWeight W' Y n (z - 1) ω /
            (multiEdgeWeight W' Y n (z - 1) ω + multiEdgeWeight W' Y n z ω) ≤ α / (α + w₀) := by
          rw [div_le_div_iff₀ (add_pos hwL_pos hwR_pos) (add_pos hα_pos hw₀)]; nlinarith
        refine (mul_le_mul hfrac_le hvL (stayPotential_nonneg ha hw₀.le L z _)
          (div_nonneg hα_pos.le (add_pos hα_pos hw₀).le)).trans_eq ?_
        rw [stayFactor_succ]; have h1 := (add_pos hα_pos hw₀).ne'; have h2 := hα_pos.ne'
        dsimp only [α] at h1 h2 ⊢; field_simp; rfl
      · have hvR := hv_le (Y i n ω + 1); have hvL := hv_le (Y i n ω - 1)
        simp only [heq_z, false_and, ↓reduceIte, Nat.add_zero] at hvR hvL
        exact branchAvg_le hY.scheme Y n ω i hvR hvL
    · conv_rhs => rw [stayPotential, ite_eq_right hst]
      have hall0 (y : Fin K → ℤ) : stayPotential a w₀ L z (Fin.snoc (multiPrefix Y n ω) y) = 0 :=
        ite_eq_right fun hy ↦ hst ⟨by
          have h0 := hy.1; rw [prefixCrossingCount_def,
            sum_fin_snoc (fun u v ↦ edgeTraversed u v z), ← prefixCrossingCount_def] at h0
          exact Nat.eq_zero_of_add_eq_zero_right h0, fun r j ↦ by
          simpa only [show r.castSucc.succ = r.succ.castSucc from Fin.ext rfl,
            Fin.snoc_castSucc] using hy.2 r.castSucc j⟩
      simp [branchAvg, nextPrefix, hall0]
  have hint_le_one (n : ℕ) : ∫ ω, stayPotential a w₀ L z (multiPrefix Y n ω) ∂Q ≤ 1 :=
    (Nat.rec (motive := fun k ↦ ∫ ω, stayPotential a w₀ L z (multiPrefix Y k ω) ∂Q ≤ _) le_rfl
      (fun k ih ↦ (hstep_int k).trans ih) n).trans ((integral_mono
        (integrable_multiPrefix hY.measurable_X hbd) (integrable_const _ : Integrable _ Q)
        fun _ ↦ stayPotential_le_bound ha hw₀.le L z _).trans_eq (by simp [stayFactor]))
  have hS_m := measurableSet_stayAndInfMovesEvent hY.measurable_X z
  have hle_inv (R : ℕ) :
      Q (stayAndInfMovesEvent Y z) ≤ ENNReal.ofReal ((stayFactor a w₀ L R)⁻¹) := by
    let F (n : ℕ) := stayAndInfMovesEvent Y z ∩ (multiPrefix Y n) ⁻¹' {δ | R ≤ prefixLeftMoves z δ}
    have hF_mono : Monotone F := fun n₁ n₂ hn ω ⟨h1, h2⟩ ↦
      ⟨h1, le_trans h2 (prefixLeftMoves_multiPrefix_mono Y z ω hn)⟩
    refine (measure_mono (fun ω ⟨hall, hR⟩ ↦ by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hR R)
      exact Set.mem_iUnion.mpr ⟨n, ⟨hall, hR⟩, hn⟩ : stayAndInfMovesEvent Y z ⊆ ⋃ n, F n)).trans
      (hF_mono.measure_iUnion.trans_le (iSup_le fun n ↦ ?_))
    have hF_m : MeasurableSet (F n) :=
      hS_m.inter ((measurable_multiPrefix hY.measurable_X n) MeasurableSet.of_discrete)
    have hpt (ω : Ω) : stayFactor a w₀ L R * (F n).indicator (fun _ ↦ (1 : ℝ)) ω ≤
        stayPotential a w₀ L z (multiPrefix Y n ω) := by
      by_cases hω : ω ∈ F n
      · have hp : prefixStayUnit z (multiPrefix Y n ω) := Set.mem_iInter.mp hω.1.1 n
        rw [Set.indicator_of_mem hω, mul_one, stayPotential, ite_eq_left hp]
        exact monotone_stayFactor ha hw₀.le L hω.2
      · rw [Set.indicator_of_notMem hω, mul_zero]; exact stayPotential_nonneg ha hw₀.le L z _
    have hprod_le : stayFactor a w₀ L R * Q.real (F n) ≤ 1 :=
      (by rw [integral_const_mul, integral_indicator_const _ hF_m, smul_eq_mul, mul_one] :
        stayFactor a w₀ L R * Q.real (F n) = _).trans_le
        ((integral_mono (((integrable_const (1 : ℝ)).indicator hF_m).const_mul _)
          (integrable_multiPrefix hY.measurable_X hbd) hpt).trans (hint_le_one n))
    have hsf_pos : 0 < stayFactor a w₀ L R := zero_lt_one.trans_le (one_le_stayFactor ha hw₀.le L R)
    exact (ENNReal.ofReal_toReal (measure_ne_top Q (F n))).symm.trans_le
      (ENNReal.ofReal_le_ofReal (by rw [← one_div]; exact (le_div_iff₀' hsf_pos).mpr hprod_le))
  by_contra hne_zero; have hpos_real : 0 < (Q (stayAndInfMovesEvent Y z)).toReal :=
    ENNReal.toReal_pos hne_zero (measure_ne_top Q _)
  obtain ⟨R, hR⟩ := stayFactor_unbounded_of_not_summable ha hnot_sum hw₀ L
    (2 / (Q (stayAndInfMovesEvent Y z)).toReal)
  have hsf_pos : 0 < stayFactor a w₀ L R := zero_lt_one.trans_le (one_le_stayFactor ha hw₀.le L R)
  have hinv_le : (stayFactor a w₀ L R)⁻¹ ≤ (Q (stayAndInfMovesEvent Y z)).toReal / 2 := by
    rw [← one_div]; exact (div_le_iff₀ hsf_pos).mpr (by linarith [(div_le_iff₀ hpos_real).mp hR])
  have hle_tr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle_inv R)
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hsf_pos.le)] at hle_tr; linarith
end MeasureHelpers

/-! ### Sequence-Type Phase Transition and Canonical Path-Space Corollaries -/
namespace IsMultiWalkerERRW
variable {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
  {x₀ : Fin K → ℤ} {X : Fin K → ℕ → Ω → ℤ} {P : Measure Ω} [IsProbabilityMeasure P]
/-- For a `K`-walker ERRW of sequence type with nonnegative increments `a` and
`sequencePhi a < ⊤`, almost surely all `K` walkers have finite range. -/
theorem ae_hasFiniteRangeWalker_of_sequencePhi_lt_top {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l)
    (hphi : sequencePhi a < ⊤) (h : IsMultiWalkerERRW (sequenceReinforcement a) x₀ X P) :
    ∀ᵐ ω ∂P, ∀ i : Fin K, ω ∈ HasFiniteRangeWalker X i := by
  have hsum := (sequencePhi_lt_top_iff_summable ha).mp hphi
  let z₀ : ℤ := Finset.univ.sup' Finset.univ_nonempty x₀ + 1
  have hz₀ (m : ℕ) (i : Fin K) : x₀ i < z₀ + 2 * (m : ℤ) := by
    have := Finset.le_sup' x₀ (Finset.mem_univ i); dsimp only [z₀]; omega
  let q : ℝ≥0∞ := ENNReal.ofReal (1 - trapRemWeight a K 0)
  have hpow (m : ℕ) : P {ω | ∃ n : ℕ, ∃ i : Fin K, X i n ω = z₀ + 2 * (m : ℤ)} ≤ q ^ m := by
    induction m with | zero => simpa [pow_zero] using prob_le_one | succ m ih => ?_
    have hstep := measure_hit_add_two_le ha hsum h (hz₀ m)
    rw [show z₀ + 2 * (m : ℤ) + 2 = z₀ + 2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring] at hstep
    exact hstep.trans ((by gcongr : q * _ ≤ q * q ^ m).trans_eq (pow_succ' q m).symm)
  have hq_lt : q < 1 := ENNReal.ofReal_lt_one.mpr (by linarith [trapRemWeight_pos a K 0])
  have hrec_zero : P {ω | ∀ i : Fin K, ω ∈ IsRecurrentWalker X i} = 0 := by
    have hle (m : ℕ) : P {ω | ∀ i : Fin K, ω ∈ IsRecurrentWalker X i} ≤ q ^ m :=
      (measure_mono fun ω hω ↦ by
        obtain ⟨n, hn⟩ := ((mem_isRecurrentWalker_iff X 0 ω).mp (hω 0) (z₀ + 2 * (m : ℤ))).nonempty
        exact ⟨n, 0, hn⟩).trans (hpow m)
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt) hle) bot_le
  have hae_not_rec : ∀ᵐ ω ∂P, ¬ (∀ i : Fin K, ω ∈ IsRecurrentWalker X i) := by
    rw [ae_iff]; convert hrec_zero using 2; ext ω; simp
  filter_upwards [h.ae_all_recurrent_or_all_finiteRange (finite_sequenceReinforcement_zero_ne_one
    a), hae_not_rec] with ω hω hnot_rec; exact hω.resolve_left hnot_rec
/-- Probability-`1` form of `IsMultiWalkerERRW.ae_hasFiniteRangeWalker_of_sequencePhi_lt_top`. -/
theorem prob_allFiniteRange_eq_one_of_sequencePhi_lt_top {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l)
    (hphi : sequencePhi a < ⊤) (h : IsMultiWalkerERRW (sequenceReinforcement a) x₀ X P) :
    P {ω | ∀ i : Fin K, ω ∈ HasFiniteRangeWalker X i} = 1 := by
  rw [← measure_univ (μ := P)]; exact measure_congr (ae_eq_univ.mpr
    (h.ae_hasFiniteRangeWalker_of_sequencePhi_lt_top ha hphi))
/-- Real probability-`1` form of `ae_hasFiniteRangeWalker_of_sequencePhi_lt_top`. -/
theorem probReal_allFiniteRange_eq_one_of_sequencePhi_lt_top {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l)
    (hphi : sequencePhi a < ⊤) (h : IsMultiWalkerERRW (sequenceReinforcement a) x₀ X P) :
    P.real {ω | ∀ i : Fin K, ω ∈ HasFiniteRangeWalker X i} = 1 := by
  simp [Measure.real, h.prob_allFiniteRange_eq_one_of_sequencePhi_lt_top ha hphi]
/-- For a `K`-walker ERRW of sequence type with nonnegative increments `a` and
`sequencePhi a = ⊤`, almost surely all `K` walkers are recurrent. -/
theorem ae_isRecurrentWalker_of_sequencePhi_eq_top {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l)
    (hphi : sequencePhi a = ⊤) (h : IsMultiWalkerERRW (sequenceReinforcement a) x₀ X P) :
    ∀ᵐ ω ∂P, ∀ i : Fin K, ω ∈ IsRecurrentWalker X i := by
  classical
  have hnot_sum := (sequencePhi_eq_top_iff_not_summable ha).mp hphi
  have hae_no_stay : ∀ᵐ ω ∂P, ∀ (z : ℤ) (n₀ : ℕ),
      ω ∉ stayAndInfMovesEvent (fun j k ω ↦ X j (n₀ + k) ω) z :=
    ae_all_iff.mpr fun z ↦ ae_all_iff.mpr fun n₀ ↦ ae_iff.mpr <| by
      have hm := measurableSet_stayAndInfMovesEvent (fun j k ↦ h.measurable_X j (n₀ + k)) z
      have h1 := h.ae_of_forall_cond_prefix n₀ hm.compl fun γ hpos ↦ by
        have := ProbabilityTheory.cond_isProbabilityMeasure hpos.ne'
        exact (prob_compl_eq_one_iff hm).mpr (measure_stay_and_inf_moves_eq_zero ha hnot_sum
          (sequenceWeight_pos ha _) (fun _ ↦ rfl)
          (fun c ↦ monotone_sequenceWeight ha (Nat.le_add_right _ c)) (h.cond_shift n₀ γ hpos))
      simpa using (prob_compl_eq_one_iff hm).mp h1
  filter_upwards [h.ae_all_recurrent_or_all_finiteRange (finite_sequenceReinforcement_zero_ne_one
    a), ae_all_iff.mpr h.step_support, ae_all_iff.mpr h.ae_abs_step_le_one, hae_no_stay]
    with ω hω hsupp hunit hno_stay
  rcases hω with hrec | hfin; · exact hrec
  exfalso; let U : Set ℤ := ⋃ i : Fin K, Set.range (fun n ↦ X i n ω)
  have hU_fin : U.Finite := (forall_hasFiniteRangeWalker_iff_iUnion_finite X ω).mp hfin
  let stepSet (w : ℤ) : Set ℕ := {m : ℕ | ∃ j : Fin K, edgeTraversed (X j m ω) (X j (m + 1) ω) w}
  have hsub_U {w : ℤ} (hw : (stepSet w).Nonempty) : w ∈ hU_fin.toFinset := by
    obtain ⟨m, j, hmj⟩ := hw; rw [hU_fin.mem_toFinset]
    rcases (edgeTraversed_iff _ _ _).mp hmj with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;>
      [exact Set.mem_iUnion.mpr ⟨j, m, rfl⟩; exact Set.mem_iUnion.mpr ⟨j, m + 1, rfl⟩]
  let F : Finset ℤ := hU_fin.toFinset.filter fun w ↦ (stepSet w).Infinite
  have hF_ne : F.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hfin_union : (⋃ w ∈ U, stepSet w).Finite := hU_fin.biUnion fun w hwU ↦ by
      by_contra hinf; exact Finset.notMem_empty w (hne ▸ Finset.mem_filter.mpr
        ⟨hU_fin.mem_toFinset.mpr hwU, hinf⟩)
    refine Set.infinite_univ (hfin_union.subset fun m _ ↦ ?_); obtain ⟨j, hj | hj, _⟩ := hsupp m
    · exact Set.mem_biUnion (Set.mem_iUnion.mpr ⟨j, m, rfl⟩)
        ⟨j, (edgeTraversed_iff _ _ _).mpr (Or.inl ⟨rfl, hj⟩)⟩
    · exact Set.mem_biUnion (Set.mem_iUnion.mpr ⟨j, m + 1, rfl⟩)
        ⟨j, (edgeTraversed_iff _ _ _).mpr (Or.inr ⟨by dsimp only; omega, rfl⟩)⟩
  let z₁ := F.max' hF_ne; let z := z₁ + 1
  have hz₁_inf : (stepSet z₁).Infinite := (Finset.mem_filter.mp (F.max'_mem hF_ne)).2
  have hz_fin : (stepSet z).Finite := by
    by_contra hinf_z; rw [Set.not_finite] at hinf_z
    have := F.le_max' z (Finset.mem_filter.mpr ⟨hsub_U hinf_z.nonempty, hinf_z⟩); omega
  obtain ⟨N, hN⟩ := hz_fin.bddAbove; let n₀ := N + 1; let Y j k ω := X j (n₀ + k) ω
  have hstay (n : ℕ) : prefixStayUnit z (multiPrefix Y n ω) := ⟨by
    rw [prefixCrossingCount_def]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun hed ↦
      absurd (hN ⟨j, by simpa [Y, ← Nat.add_assoc] using hed⟩) (by omega),
    fun r j ↦ by simpa [Y, Nat.add_assoc] using hunit j (n₀ + r.1)⟩
  have hunbdd_cross (M : ℕ) : ∃ n : ℕ, M ≤ multiCrossingCount Y n z₁ ω := by
    induction M with | zero => exact ⟨0, Nat.zero_le _⟩ | succ M ih => ?_
    obtain ⟨n₁, hn₁⟩ := ih; obtain ⟨m, ⟨j₀, hmj₀⟩, hm_gt⟩ := hz₁_inf.exists_gt (n₀ + n₁)
    let k := m - n₀; have hk_eq : n₀ + k = m := Nat.add_sub_cancel' (by omega)
    refine ⟨k + 1, ?_⟩; have hmono := multiCrossingCount_mono Y z₁ ω (show n₁ ≤ k by omega)
    dsimp only at hmono; rw [multiCrossingCount_succ]
    have hed : edgeTraversed (Y j₀ k ω) (Y j₀ (k + 1) ω) z₁ := by
      dsimp only [Y]; rwa [hk_eq, show n₀ + (k + 1) = m + 1 by omega]
    have hpos := (by simp [hed] : 1 ≤ _).trans (Finset.single_le_sum (f := fun j : Fin K ↦
      if edgeTraversed (Y j k ω) (Y j (k + 1) ω) z₁ then 1 else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)); omega
  refine hno_stay z n₀ ⟨Set.mem_iInter.mpr hstay, Set.mem_iInter.mpr fun R ↦ Set.mem_iUnion.mpr ?_⟩
  obtain ⟨n, hn⟩ := hunbdd_cross (2 * R + K)
  rw [← prefixCrossingCount_multiPrefix, show z₁ = z - 1 by omega] at hn
  refine ⟨n, ?_⟩; change R ≤ prefixLeftMoves z (multiPrefix Y n ω)
  have := prefixStayUnit_crossing_bound (hstay n); omega
/-- Probability-`1` form of `IsMultiWalkerERRW.ae_isRecurrentWalker_of_sequencePhi_eq_top`. -/
theorem prob_allRecurrent_eq_one_of_sequencePhi_eq_top {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l)
    (hphi : sequencePhi a = ⊤) (h : IsMultiWalkerERRW (sequenceReinforcement a) x₀ X P) :
    P {ω | ∀ i : Fin K, ω ∈ IsRecurrentWalker X i} = 1 := by
  rw [← measure_univ (μ := P)]; exact measure_congr (ae_eq_univ.mpr
    (h.ae_isRecurrentWalker_of_sequencePhi_eq_top ha hphi))
/-- Real probability-`1` form of `ae_isRecurrentWalker_of_sequencePhi_eq_top`. -/
theorem probReal_allRecurrent_eq_one_of_sequencePhi_eq_top {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l)
    (hphi : sequencePhi a = ⊤) (h : IsMultiWalkerERRW (sequenceReinforcement a) x₀ X P) :
    P.real {ω | ∀ i : Fin K, ω ∈ IsRecurrentWalker X i} = 1 := by
  simp [Measure.real, h.prob_allRecurrent_eq_one_of_sequencePhi_eq_top ha hphi]
/-- Complete sequence-type phase-transition theorem: for nonnegative increments `a`, all `K`
walkers are recurrent almost surely iff `sequencePhi a = ⊤`, and all `K` walkers have finite range
almost surely iff `sequencePhi a < ⊤`. -/
theorem sequenceType_dichotomy {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l)
    (h : IsMultiWalkerERRW (sequenceReinforcement a) x₀ X P) :
    (P {ω | ∀ i : Fin K, ω ∈ IsRecurrentWalker X i} = 1 ↔ sequencePhi a = ⊤) ∧
      (P {ω | ∀ i : Fin K, ω ∈ HasFiniteRangeWalker X i} = 1 ↔ sequencePhi a < ⊤) := by
  have hsum := h.prob_allRecurrent_add_prob_allFiniteRange_eq_one
    (finite_sequenceReinforcement_zero_ne_one a)
  refine ⟨⟨fun hrec ↦ ?_, fun htop ↦ h.prob_allRecurrent_eq_one_of_sequencePhi_eq_top ha htop⟩,
    ⟨fun hfin ↦ ?_, fun hlt ↦ h.prob_allFiniteRange_eq_one_of_sequencePhi_lt_top ha hlt⟩⟩
  · by_contra hne; rw [hrec, h.prob_allFiniteRange_eq_one_of_sequencePhi_lt_top ha
      (lt_top_iff_ne_top.mpr hne)] at hsum; norm_num at hsum
  · rw [lt_top_iff_ne_top]; intro htop; rw [h.prob_allRecurrent_eq_one_of_sequencePhi_eq_top ha
      htop, hfin] at hsum; norm_num at hsum
end IsMultiWalkerERRW

/-! ### Concrete Non-Vacuity Corollaries: Linear and Geometric Reinforcement -/

/-- Under constant unit increments `fun _ ↦ 1` (linear reinforcement), `sequencePhi` equals `⊤`. -/
@[simp] theorem sequencePhi_const_one : sequencePhi (fun _ ↦ (1 : ℝ)) = ⊤ := by
  rw [sequencePhi_eq_top_iff_not_summable fun _ ↦ zero_le_one]
  exact fun hsum ↦ Real.not_summable_natCast_inv ((_root_.summable_nat_add_iff 1).mp
    (hsum.congr fun k ↦ by simp [sequenceWeight_apply, add_comm]))
/-- For any `K`-walker interacting ERRW with linear reinforcement, all `K` walkers are recurrent
almost surely. -/
theorem IsMultiWalkerERRW.ae_isRecurrentWalker_linear {K : ℕ} [NeZero K] {Ω : Type*}
    [MeasurableSpace Ω] {x₀ : Fin K → ℤ} {X : Fin K → ℕ → Ω → ℤ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : IsMultiWalkerERRW linearReinforcement x₀ X P) :
    ∀ᵐ ω ∂P, ∀ i : Fin K, ω ∈ IsRecurrentWalker X i := by
  rw [← sequenceReinforcement_const_one] at h
  exact h.ae_isRecurrentWalker_of_sequencePhi_eq_top (fun _ ↦ zero_le_one) sequencePhi_const_one
/-- Under the canonical path-space measure `multiWalkerERRWMeasure` with linear reinforcement, all
`K` walkers are recurrent almost surely for every `K ≥ 1` and initial configuration `x₀`. -/
theorem ae_isRecurrentWalker_linear_canonical (K : ℕ) [NeZero K] (x₀ : Fin K → ℤ) :
    ∀ᵐ ω ∂(multiWalkerERRWMeasure K linearReinforcement isReinforcementScheme_linear x₀),
      ∀ i : Fin K, ω ∈ IsRecurrentWalker multiCoord i :=
  (isMultiWalkerERRW_canonical K linearReinforcement isReinforcementScheme_linear
    x₀).ae_isRecurrentWalker_linear
/-- Under exponential increments `fun l ↦ (2 : ℝ) ^ (l + 1)`, `sequencePhi` is strictly `< ⊤`. -/
theorem sequencePhi_two_pow_succ_lt_top : sequencePhi (fun l : ℕ ↦ (2 : ℝ) ^ (l + 1)) < ⊤ := by
  rw [sequencePhi_lt_top_iff_summable fun _ ↦ by positivity]
  refine Summable.of_nonneg_of_le (fun k ↦ inv_nonneg.mpr
    (sequenceWeight_pos (fun _ ↦ by positivity) k).le) (fun k ↦ (?_ : _ ≤ ((2⁻¹ : ℝ)) ^ k))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  rw [inv_pow]; refine inv_anti₀ (by positivity) ?_; cases k with | zero => simp | succ k => ?_
  have hle := Finset.single_le_sum (f := fun l : ℕ ↦ (2 : ℝ) ^ (l + 1))
    (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  simp only [sequenceWeight_apply]; linarith
/-- Under the canonical path-space measure `multiWalkerERRWMeasure` with geometric sequence-type
reinforcement `fun l ↦ (2 : ℝ) ^ (l + 1)`, all `K` walkers have finite range almost surely. -/
theorem ae_hasFiniteRangeWalker_two_pow_succ_canonical (K : ℕ) [NeZero K] (x₀ : Fin K → ℤ) :
    let hW := isReinforcementScheme_sequenceReinforcement (a := fun l : ℕ ↦ (2 : ℝ) ^ (l + 1))
      (fun _ ↦ by positivity)
    ∀ᵐ ω ∂(multiWalkerERRWMeasure K (sequenceReinforcement (fun l : ℕ ↦ (2 : ℝ) ^ (l + 1))) hW x₀),
      ∀ i : Fin K, ω ∈ HasFiniteRangeWalker multiCoord i := by
  intro hW; exact (isMultiWalkerERRW_canonical K _ hW
    x₀).ae_hasFiniteRangeWalker_of_sequencePhi_lt_top (fun _ ↦ by positivity)
    sequencePhi_two_pow_succ_lt_top

end Papers.arxiv_2311_08796

end
