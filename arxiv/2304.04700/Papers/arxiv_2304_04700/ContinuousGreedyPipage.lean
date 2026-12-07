module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, Jing Yuan, Twumasi
   Mensah-Boateng, "Achieving Long-term Fairness in Submodular Maximization through
   Randomization", arXiv:2304.04700v1, https://arxiv.org/abs/2304.04700. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2304_04700.Defs
public import Papers.arxiv_2304_04700.Multilinear
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences

/-!
# Continuous Greedy, 3-Phase Pipage Rounding, Theorem 1, and Remark 1 (`arXiv:2304.04700v1`)

This module formalizes Section 3.1 and Section 3.2 of `arXiv:2304.04700v1`:
- **Algorithm 1** (`main.tex:197-256`): Continuous Greedy over
  polytope `B`, with a compiling witness (`alg1_unscaled_leaves_polytope`) documenting the
  missing `1 / δ` step-size factor in literal line 223 (`y^{l+1} = y^l + z`), together with
  both the repaired discrete `δ`-step algorithm (`y^{l+1} = y^l + (1/δ) z`) and the exact
  continuous-time / `δ → ∞` limit analysis.
- **3-Phase Deterministic Pipage Rounding** (`main.tex:257-262`): Phase 1 (within each group
  `V_t`), Phase 2 (across remaining fractional coordinates), and Phase 3 (rounding the final
  fractional coordinate up to `1`).
- **Theorem 1** (`main.tex:268-280`) and **Remark 1** (`main.tex:282`).

## Main definitions

- `continuousGreedyAlg`: repaired `δ`-step continuous greedy over `polytopeB`.
- `pipagePairStep`, `pipagePhase1`, `pipagePhase2`, `pipagePhase3`, `pipageRound`: the three
  phases of deterministic pipage rounding (`main.tex:257-262`).

## Main results

- `alg1_unscaled_leaves_polytope`: literal `y^{l+1} = y^l + z` exits `[0, 1]^n` and `B`.
- `continuousGreedyAlg_mem_polytopeB`, `continuousGreedyAlg_approx`: feasibility and
  `(1 - exp(-(1 - min(b, n)/δ))) F(y*)` approximation guarantee for `δ`-step continuous greedy.
- `continuousGreedyODE_approx`, `continuousGreedy_limit_exists`: exact `(1 - 1/e) F(y*)`
  guarantee for the continuous-time trajectory and for a subsequential limit of Algorithm 1.
- `pipageRound_val_ge`, `pipageRound_card_le`, `pipageRound_fairness`: pipage rounding
  guarantees `f(A) ≥ F(y')`, `|A| ≤ b`, and `⌊α_t⌋ ≤ |A ∩ V_t| ≤ ⌈β_t⌉`.
- `theorem_1_discrete`, `theorem_1`, `theorem_1_of_ode`: **Theorem 1**.
- `remark_1`: strict fairness feasibility when all `α_t, β_t` are integers (`main.tex:282`).
-/

public section

namespace Papers.arxiv_2304_04700

open scoped BigOperators
open Cslib.Algorithms.Lean.Submodular

/-! ## Discrepancy Witness for Literal Algorithm 1 (`main.tex:223,255`) -/

section UnscaledWitness

/-- Literal unscaled iteration `y^{l+1} = y^l + z` printed in Algorithm 1 (`main.tex:223,255`). -/
def alg1UnscaledIter {V : Type*} (step : (V → ℝ) → (V → ℝ)) : ℕ → (V → ℝ)
  | 0 => 0
  | l + 1 => fun i ↦ alg1UnscaledIter step l i + step (alg1UnscaledIter step l) i

/-- **Formalization note witness (`main.tex:223,255`)**: under literal `y^{l+1} = y^l + z`
without the `1 / δ` scaling factor, on the 1-item instance `V = {0}`, `V_0 = {0}`,
`α_0 = β_0 = 1`, `b = 1`, `δ = 9 * 1^2 = 9`, every feasible `z ∈ B` satisfies `z 0 = 1`, so
`y^9 0 = 9 > 1` and `y^9 ∉ polytopeB`. -/
theorem alg1_unscaled_leaves_polytope :
    let groups : Fin 1 → Finset (Fin 1) := fun _ ↦ Finset.univ
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let β : Fin 1 → ℝ := fun _ ↦ 1
    ∀ step : (Fin 1 → ℝ) → (Fin 1 → ℝ),
      (∀ y, step y ∈ polytopeB groups α β 1) →
      let y' := alg1UnscaledIter step (9 * (Fintype.card (Fin 1)) ^ 2)
      y' 0 = 9 ∧ y' ∉ polytopeB groups α β 1 := by
  intro groups α β step hstep
  have hstep1 : ∀ y, step y 0 = 1 := by
    intro y
    have hmem := (mem_polytopeB_iff.mp (hstep y)).2.1 0
    simp only [groups, α, β, Fin.sum_univ_one] at hmem
    linarith
  have hval : ∀ l : ℕ, alg1UnscaledIter step l 0 = (l : ℝ) := by
    intro l
    induction l with
    | zero => simp [alg1UnscaledIter]
    | succ l ih =>
      simp only [alg1UnscaledIter, ih, hstep1, Nat.cast_add, Nat.cast_one]
  have hy9 : alg1UnscaledIter step (9 * (Fintype.card (Fin 1)) ^ 2) 0 = 9 := by
    simpa using hval 9
  refine ⟨hy9, fun hmem ↦ ?_⟩
  have hle : alg1UnscaledIter step (9 * (Fintype.card (Fin 1)) ^ 2) 0 ≤ 1 :=
    ((mem_polytopeB_iff.mp hmem).1 0).2
  linarith

end UnscaledWitness

/-! ## Repaired Continuous Greedy Algorithm (Section 3.1) -/

section ContinuousGreedy

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- Optimal solution `z ∈ B` to the linear program **P.A**: `max_{z ∈ B} ∑ i, z_i F(i | y)`
(`main.tex:216-218`). -/
noncomputable def lpMaximizerB (f : Finset V → ℝ) (groups : ι → Finset V) (α β : ι → ℝ) (b : ℕ)
    (hne : (polytopeB groups α β b).Nonempty) (y : V → ℝ) : V → ℝ :=
  Classical.choose ((isCompact_polytopeB groups α β b).exists_isMaxOn hne
    (show Continuous (fun z : V → ℝ ↦ ∑ i : V, z i * multilinearMarginal f y i) by
      fun_prop).continuousOn)

theorem lpMaximizerB_mem (f : Finset V → ℝ) (groups : ι → Finset V) (α β : ι → ℝ) (b : ℕ)
    (hne : (polytopeB groups α β b).Nonempty) (y : V → ℝ) :
    lpMaximizerB f groups α β b hne y ∈ polytopeB groups α β b :=
  (Classical.choose_spec ((isCompact_polytopeB groups α β b).exists_isMaxOn hne
    (show Continuous (fun z : V → ℝ ↦ ∑ i : V, z i * multilinearMarginal f y i) by
      fun_prop).continuousOn)).1

theorem lpMaximizerB_ge (f : Finset V → ℝ) (groups : ι → Finset V) (α β : ι → ℝ) (b : ℕ)
    (hne : (polytopeB groups α β b).Nonempty) (y : V → ℝ)
    {z : V → ℝ} (hz : z ∈ polytopeB groups α β b) :
    ∑ i : V, z i * multilinearMarginal f y i ≤
      ∑ i : V, lpMaximizerB f groups α β b hne y i * multilinearMarginal f y i :=
  (Classical.choose_spec ((isCompact_polytopeB groups α β b).exists_isMaxOn hne
    (show Continuous (fun z : V → ℝ ↦ ∑ i : V, z i * multilinearMarginal f y i) by
      fun_prop).continuousOn)).2 hz

/-- Repaired `l`-th iterate of Algorithm 1 (`y^{l+1} = y^l + (1/δ) z^l`, `y^0 = 0`). -/
noncomputable def continuousGreedyIter (f : Finset V → ℝ) (groups : ι → Finset V)
    (α β : ι → ℝ) (b : ℕ) (hne : (polytopeB groups α β b).Nonempty) (δ : ℕ) : ℕ → (V → ℝ)
  | 0 => 0
  | l + 1 =>
    let y := continuousGreedyIter f groups α β b hne δ l
    let z := lpMaximizerB f groups α β b hne y
    fun i ↦ y i + (1 / (δ : ℝ)) * z i

/-- The output `y' = y^δ` of repaired `δ`-step Continuous Greedy (`main.tex:197-228`). -/
noncomputable def continuousGreedyAlg (f : Finset V → ℝ) (groups : ι → Finset V)
    (α β : ι → ℝ) (b : ℕ) (hne : (polytopeB groups α β b).Nonempty) (δ : ℕ) : V → ℝ :=
  continuousGreedyIter f groups α β b hne δ δ

/-- The `l`-th iterate of repaired Continuous Greedy equals `(1/δ) ∑_{r < l} z^r`, hence lies in
`[0, l/δ]^V ⊆ [0, 1]^V` for `l ≤ δ`. -/
theorem continuousGreedyIter_bounds (f : Finset V → ℝ) (groups : ι → Finset V)
    (α β : ι → ℝ) (b : ℕ) (hne : (polytopeB groups α β b).Nonempty) {δ : ℕ} (hδ : 0 < δ) :
    ∀ l ≤ δ, ∀ i : V,
      0 ≤ continuousGreedyIter f groups α β b hne δ l i ∧
      continuousGreedyIter f groups α β b hne δ l i ≤ (l : ℝ) / (δ : ℝ) := by
  intro l
  induction l with
  | zero =>
    intro _ i
    simp [continuousGreedyIter]
  | succ l ih =>
    intro hl i
    have hprev := ih (Nat.le_of_succ_le hl) i
    have hz := (mem_polytopeB_iff.mp (lpMaximizerB_mem f groups α β b hne
      (continuousGreedyIter f groups α β b hne δ l))).1 i
    have hδpos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr hδ
    simp only [continuousGreedyIter]
    constructor
    · exact add_nonneg hprev.1 (mul_nonneg (by positivity) hz.1)
    · calc continuousGreedyIter f groups α β b hne δ l i +
            1 / (δ : ℝ) * lpMaximizerB f groups α β b hne
              (continuousGreedyIter f groups α β b hne δ l) i
          ≤ (l : ℝ) / (δ : ℝ) + 1 / (δ : ℝ) * 1 :=
            add_le_add hprev.2 (mul_le_mul_of_nonneg_left hz.2 (by positivity))
        _ = ((l + 1 : ℕ) : ℝ) / (δ : ℝ) := by push_cast; ring

theorem continuousGreedyIter_mem_unitCube (f : Finset V → ℝ) (groups : ι → Finset V)
    (α β : ι → ℝ) (b : ℕ) (hne : (polytopeB groups α β b).Nonempty) {δ : ℕ} (hδ : 0 < δ)
    {l : ℕ} (hl : l ≤ δ) (i : V) :
    0 ≤ continuousGreedyIter f groups α β b hne δ l i ∧
      continuousGreedyIter f groups α β b hne δ l i ≤ 1 := by
  have hb := continuousGreedyIter_bounds f groups α β b hne hδ l hl i
  refine ⟨hb.1, hb.2.trans ?_⟩
  rw [div_le_one (Nat.cast_pos.mpr hδ)]
  exact Nat.cast_le.mpr hl

private theorem continuousGreedyIter_eq_avg (f : Finset V → ℝ) (groups : ι → Finset V)
    (α β : ι → ℝ) (b : ℕ) (hne : (polytopeB groups α β b).Nonempty) (δ : ℕ) :
    ∀ l (i : V), continuousGreedyIter f groups α β b hne δ l i =
      (1 / (δ : ℝ)) * ∑ r ∈ Finset.range l,
        lpMaximizerB f groups α β b hne (continuousGreedyIter f groups α β b hne δ r) i := by
  intro l
  induction l with
  | zero => intro i; simp [continuousGreedyIter]
  | succ l ih =>
    intro i
    simp only [continuousGreedyIter, Finset.sum_range_succ, mul_add, ih]

/-- For `δ ≥ 1`, the output `y' = y^δ` of repaired Continuous Greedy lies in `polytopeB`
(`main.tex:276`). -/
theorem continuousGreedyAlg_mem_polytopeB (f : Finset V → ℝ) (groups : ι → Finset V)
    (α β : ι → ℝ) (b : ℕ) (hne : (polytopeB groups α β b).Nonempty) {δ : ℕ} (hδ : 0 < δ) :
    continuousGreedyAlg f groups α β b hne δ ∈ polytopeB groups α β b := by
  have hδpos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr hδ
  rw [mem_polytopeB_iff]
  refine ⟨fun i ↦ continuousGreedyIter_mem_unitCube f groups α β b hne hδ le_rfl i,
    fun t ↦ ?_, ?_⟩
  · have hsum : ∑ i ∈ groups t, continuousGreedyAlg f groups α β b hne δ i =
        (1 / (δ : ℝ)) * ∑ r ∈ Finset.range δ,
          ∑ i ∈ groups t, lpMaximizerB f groups α β b hne
            (continuousGreedyIter f groups α β b hne δ r) i := by
      unfold continuousGreedyAlg
      simp_rw [continuousGreedyIter_eq_avg]
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hsum]
    constructor
    · calc α t = (1 / (δ : ℝ)) * ∑ _r ∈ Finset.range δ, α t := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
        _ ≤ (1 / (δ : ℝ)) * ∑ r ∈ Finset.range δ,
              ∑ i ∈ groups t, lpMaximizerB f groups α β b hne
                (continuousGreedyIter f groups α β b hne δ r) i := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity)
          exact ((mem_polytopeB_iff.mp (lpMaximizerB_mem f groups α β b hne _)).2.1 t).1
    · calc (1 / (δ : ℝ)) * ∑ r ∈ Finset.range δ,
              ∑ i ∈ groups t, lpMaximizerB f groups α β b hne
                (continuousGreedyIter f groups α β b hne δ r) i
          ≤ (1 / (δ : ℝ)) * ∑ _r ∈ Finset.range δ, β t := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity)
            exact ((mem_polytopeB_iff.mp (lpMaximizerB_mem f groups α β b hne _)).2.1 t).2
        _ = β t := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  · have hsum : ∑ t : ι, ∑ i ∈ groups t, continuousGreedyAlg f groups α β b hne δ i =
        (1 / (δ : ℝ)) * ∑ r ∈ Finset.range δ,
          ∑ t : ι, ∑ i ∈ groups t, lpMaximizerB f groups α β b hne
            (continuousGreedyIter f groups α β b hne δ r) i := by
      unfold continuousGreedyAlg
      simp_rw [continuousGreedyIter_eq_avg, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm)
    rw [hsum]
    calc (1 / (δ : ℝ)) * ∑ r ∈ Finset.range δ,
            ∑ t : ι, ∑ i ∈ groups t, lpMaximizerB f groups α β b hne
              (continuousGreedyIter f groups α β b hne δ r) i
        ≤ (1 / (δ : ℝ)) * ∑ _r ∈ Finset.range δ, (b : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity)
          exact (mem_polytopeB_iff.mp (lpMaximizerB_mem f groups α β b hne _)).2.2
      _ = (b : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

/-- Under a partition of `V`, every `z ∈ polytopeB` has `∑ i : V, z i ≤ min b |V|`. -/
theorem sum_le_min_card_of_mem_polytopeB {groups : ι → Finset V}
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    (hcover : Finset.univ.biUnion groups = Finset.univ)
    {α β : ι → ℝ} {b : ℕ} {z : V → ℝ} (hz : z ∈ polytopeB groups α β b) :
    ∑ i : V, z i ≤ ((min b (Fintype.card V) : ℕ) : ℝ) := by
  have hz' := mem_polytopeB_iff.mp hz
  have h1 : ∑ i : V, z i ≤ (b : ℝ) := by
    have hbi : ∑ t : ι, ∑ i ∈ groups t, z i = ∑ i : V, z i := by
      rw [← Finset.sum_biUnion fun t₁ _ t₂ _ hne ↦ hdisj hne, hcover]
    rw [← hbi]
    exact hz'.2.2
  have h2 : ∑ i : V, z i ≤ (Fintype.card V : ℝ) := by
    calc ∑ i : V, z i ≤ ∑ _i : V, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hz'.1 i).2
      _ = (Fintype.card V : ℝ) := by simp
  rw [Nat.cast_min]
  exact le_min h1 h2

/-- **Discrete Continuous Greedy approximation guarantee** for any step count `δ ≥ 1` with
`min(b, |V|) ≤ δ`:
`F(y^δ) ≥ (1 - exp(-(1 - min(b, |V|) / δ))) F(y*)`. -/
theorem continuousGreedyAlg_approx {f : Finset V → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    (hf0 : 0 ≤ f ∅) {groups : ι → Finset V}
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    (hcover : Finset.univ.biUnion groups = Finset.univ) {α β : ι → ℝ} {b : ℕ}
    (hne : (polytopeB groups α β b).Nonempty) {yStar : V → ℝ}
    (hyStar : IsOptimalP1 f groups α β b yStar) {δ : ℕ} (hδ : 0 < δ)
    (hsδ : min b (Fintype.card V) ≤ δ) :
    (1 - Real.exp (-(1 - ((min b (Fintype.card V) : ℕ) : ℝ) / (δ : ℝ)))) *
        multilinearExt f yStar ≤
      multilinearExt f (continuousGreedyAlg f groups α β b hne δ) := by
  set s : ℕ := min b (Fintype.card V)
  set Δ : ℝ := 1 / (δ : ℝ)
  set η : ℝ := Δ * (1 - Δ * (s : ℝ))
  have hδpos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr hδ
  have hΔ0 : 0 ≤ Δ := by positivity
  have hΔ1 : Δ ≤ 1 := by
    dsimp [Δ]
    rw [div_le_one hδpos]
    exact_mod_cast hδ
  have hΔs1 : Δ * (s : ℝ) ≤ 1 := by
    dsimp [Δ]
    rw [one_div_mul_eq_div, div_le_one hδpos]
    exact_mod_cast hsδ
  have hη0 : 0 ≤ η := mul_nonneg hΔ0 (sub_nonneg.mpr hΔs1)
  have hη1 : η ≤ 1 := by
    have h1 : 1 - Δ * (s : ℝ) ≤ 1 := by linarith [mul_nonneg hΔ0 (Nat.cast_nonneg (α := ℝ) s)]
    calc η = Δ * (1 - Δ * (s : ℝ)) := rfl
      _ ≤ 1 * 1 := mul_le_mul hΔ1 h1 (sub_nonneg.mpr hΔs1) zero_le_one
      _ = 1 := one_mul 1
  have hstep : ∀ l < δ,
      multilinearExt f yStar -
          multilinearExt f (continuousGreedyIter f groups α β b hne δ (l + 1)) ≤
        (1 - η) * (multilinearExt f yStar -
          multilinearExt f (continuousGreedyIter f groups α β b hne δ l)) := by
    intro l hl
    set y := continuousGreedyIter f groups α β b hne δ l
    set z := lpMaximizerB f groups α β b hne y
    have hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1 :=
      continuousGreedyIter_mem_unitCube f groups α β b hne hδ hl.le
    have hzB : z ∈ polytopeB groups α β b := lpMaximizerB_mem f groups α β b hne y
    have hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1 := (mem_polytopeB_iff.mp hzB).1
    have hyz : ∀ i, y i + Δ * z i ≤ 1 := fun i ↦
      (continuousGreedyIter_mem_unitCube f groups α β b hne hδ hl i).2
    have hsum_z : ∑ i : V, z i ≤ (s : ℝ) :=
      sum_le_min_card_of_mem_polytopeB hdisj hcover hzB
    have hmarg_nonneg : 0 ≤ ∑ i : V, z i * multilinearMarginal f y i :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hz i).1 (multilinearMarginal_nonneg hmono hy i)
    have hprog := multilinearExt_step_lower_bound hmono hy hz hΔ0 hΔ1 hyz
    have h1 : η * (∑ i : V, z i * multilinearMarginal f y i) ≤
        Δ * (1 - Δ * ∑ i : V, z i) * (∑ i : V, z i * multilinearMarginal f y i) := by
      refine mul_le_mul_of_nonneg_right ?_ hmarg_nonneg
      exact mul_le_mul_of_nonneg_left (by nlinarith) hΔ0
    have h2 : ∑ i : V, yStar i * multilinearMarginal f y i ≤
        ∑ i : V, z i * multilinearMarginal f y i :=
      lpMaximizerB_ge f groups α β b hne y hyStar.mem_B
    have h3 : multilinearExt f yStar - multilinearExt f y ≤
        ∑ i : V, yStar i * multilinearMarginal f y i :=
      multilinearExt_submod_upper hf hmono hy (mem_polytopeB_iff.mp hyStar.mem_B).1
    have h4 : η * (multilinearExt f yStar - multilinearExt f y) ≤
        multilinearExt f (fun i ↦ y i + Δ * z i) - multilinearExt f y := by
      calc η * (multilinearExt f yStar - multilinearExt f y)
          ≤ η * (∑ i : V, z i * multilinearMarginal f y i) :=
            mul_le_mul_of_nonneg_left (h3.trans h2) hη0
        _ ≤ multilinearExt f (fun i ↦ y i + Δ * z i) - multilinearExt f y := h1.trans hprog
    change multilinearExt f yStar - multilinearExt f (fun i ↦ y i + Δ * z i) ≤
      (1 - η) * (multilinearExt f yStar - multilinearExt f y)
    linarith
  have hind : ∀ l ≤ δ,
      multilinearExt f yStar -
          multilinearExt f (continuousGreedyIter f groups α β b hne δ l) ≤
        (1 - η) ^ l * (multilinearExt f yStar - f ∅) := by
    intro l
    induction l with
    | zero =>
      intro _
      simp [continuousGreedyIter, multilinearExt_zero]
    | succ l ih =>
      intro hl
      have hprev := ih (Nat.le_of_succ_le hl)
      have hcur := hstep l hl
      calc multilinearExt f yStar -
              multilinearExt f (continuousGreedyIter f groups α β b hne δ (l + 1))
          ≤ (1 - η) * (multilinearExt f yStar -
              multilinearExt f (continuousGreedyIter f groups α β b hne δ l)) := hcur
        _ ≤ (1 - η) * ((1 - η) ^ l * (multilinearExt f yStar - f ∅)) :=
            mul_le_mul_of_nonneg_left hprev (sub_nonneg.mpr hη1)
        _ = (1 - η) ^ (l + 1) * (multilinearExt f yStar - f ∅) := by rw [pow_succ']; ring
  have hfinal := hind δ le_rfl
  have hexp_le : (1 - η) ^ δ ≤ Real.exp (-(1 - (s : ℝ) / (δ : ℝ))) := by
    have h1 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
    have hpow : (1 - η) ^ δ ≤ (Real.exp (-η)) ^ δ :=
      pow_le_pow_left₀ (sub_nonneg.mpr hη1) h1 δ
    rw [← Real.exp_nat_mul] at hpow
    have harg : (δ : ℝ) * (-η) = -(1 - (s : ℝ) / (δ : ℝ)) := by
      dsimp [η, Δ]
      field_simp
    rwa [harg] at hpow
  have hFyStar_nonneg : 0 ≤ multilinearExt f yStar :=
    multilinearExt_nonneg (nonneg_of_empty_nonneg_of_monotone hf0 hmono)
      (mem_polytopeB_iff.mp hyStar.mem_B).1
  have hF0_le : f ∅ ≤ multilinearExt f yStar := by
    rw [← multilinearExt_zero f]
    exact multilinearExt_monotone hmono (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
      (mem_polytopeB_iff.mp hyStar.mem_B).1 (fun i ↦ ((mem_polytopeB_iff.mp hyStar.mem_B).1 i).1)
  have hgap : (1 - η) ^ δ * (multilinearExt f yStar - f ∅) ≤
      Real.exp (-(1 - (s : ℝ) / (δ : ℝ))) * multilinearExt f yStar := by
    calc (1 - η) ^ δ * (multilinearExt f yStar - f ∅)
        ≤ Real.exp (-(1 - (s : ℝ) / (δ : ℝ))) * (multilinearExt f yStar - f ∅) :=
          mul_le_mul_of_nonneg_right hexp_le (sub_nonneg.mpr hF0_le)
      _ ≤ Real.exp (-(1 - (s : ℝ) / (δ : ℝ))) * multilinearExt f yStar :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  unfold continuousGreedyAlg
  linarith

/-- Specialization of `continuousGreedyAlg_approx` to Algorithm 1's parameter `δ = 9 n^2`
(`n = |V| ≥ 1`): `F(y') ≥ (1 - exp(-(1 - 1 / (9 n)))) F(y*)`. -/
theorem continuousGreedyAlg_nineSq_approx {f : Finset V → ℝ} (hf : IsSubmodular f)
    (hmono : Monotone f) (hf0 : 0 ≤ f ∅) {groups : ι → Finset V}
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    (hcover : Finset.univ.biUnion groups = Finset.univ) {α β : ι → ℝ} {b : ℕ}
    (hne : (polytopeB groups α β b).Nonempty) {yStar : V → ℝ}
    (hyStar : IsOptimalP1 f groups α β b yStar) (hn : 0 < Fintype.card V) :
    (1 - Real.exp (-(1 - 1 / (9 * (Fintype.card V : ℝ))))) * multilinearExt f yStar ≤
      multilinearExt f (continuousGreedyAlg f groups α β b hne (9 * (Fintype.card V) ^ 2)) := by
  have hδ : 0 < 9 * (Fintype.card V) ^ 2 := by positivity
  have hsδ : min b (Fintype.card V) ≤ 9 * (Fintype.card V) ^ 2 := by
    have h1 : min b (Fintype.card V) ≤ Fintype.card V := Nat.min_le_right _ _
    have h2 : Fintype.card V ≤ 9 * (Fintype.card V) ^ 2 := by nlinarith
    exact h1.trans h2
  have hbase := continuousGreedyAlg_approx hf hmono hf0 hdisj hcover hne hyStar hδ hsδ
  have hFyStar : 0 ≤ multilinearExt f yStar :=
    multilinearExt_nonneg (nonneg_of_empty_nonneg_of_monotone hf0 hmono)
      (mem_polytopeB_iff.mp hyStar.mem_B).1
  have hfrac : ((min b (Fintype.card V) : ℕ) : ℝ) / ((9 * (Fintype.card V) ^ 2 : ℕ) : ℝ) ≤
      1 / (9 * (Fintype.card V : ℝ)) := by
    have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn
    have hle : ((min b (Fintype.card V) : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) :=
      Nat.cast_le.mpr (Nat.min_le_right _ _)
    push_cast at hle ⊢
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hexp : Real.exp (-(1 - ((min b (Fintype.card V) : ℕ) : ℝ) /
      ((9 * (Fintype.card V) ^ 2 : ℕ) : ℝ))) ≤
      Real.exp (-(1 - 1 / (9 * (Fintype.card V : ℝ)))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hcoef : 1 - Real.exp (-(1 - 1 / (9 * (Fintype.card V : ℝ)))) ≤
      1 - Real.exp (-(1 - ((min b (Fintype.card V) : ℕ) : ℝ) /
        ((9 * (Fintype.card V) ^ 2 : ℕ) : ℝ))) := by linarith
  exact (mul_le_mul_of_nonneg_right hcoef hFyStar).trans hbase

/-- **Exact continuous-time Continuous Greedy** ([Calinescu et al. 2007]): any differentiable
trajectory `y : [0, 1] → [0, 1]^V` starting at `y(0) = 0` whose velocity `z(t) ∈ B` solves
**P.A** at every `t ∈ [0, 1]` achieves `F(y(1)) ≥ (1 - 1/e) F(y*)`. -/
theorem continuousGreedyODE_approx {f : Finset V → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    (hf0 : 0 ≤ f ∅) {groups : ι → Finset V} {α β : ι → ℝ} {b : ℕ}
    {yStar : V → ℝ} (hyStar : IsOptimalP1 f groups α β b yStar)
    {y z : ℝ → V → ℝ}
    (hy0 : y 0 = 0)
    (hy_cube : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 ≤ y t i ∧ y t i ≤ 1)
    (hzB : ∀ t ∈ Set.Icc (0 : ℝ) 1, z t ∈ polytopeB groups α β b)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, HasDerivAt (fun s ↦ y s i) (z t i) t)
    (hz_opt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ polytopeB groups α β b,
      ∑ i : V, w i * multilinearMarginal f (y t) i ≤
        ∑ i : V, z t i * multilinearMarginal f (y t) i) :
    (1 - Real.exp (-1)) * multilinearExt f yStar ≤ multilinearExt f (y 1) := by
  set M : ℝ := multilinearExt f yStar
  let Φ (t : ℝ) : ℝ := Real.exp t * (M - multilinearExt f (y t))
  have hΦ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt Φ (Real.exp t * (M - multilinearExt f (y t) -
        ∑ i : V, z t i * multilinearPartial f (y t) i)) t := by
    intro t ht
    have hF := hasDerivAt_multilinearExt_comp f (fun i s ↦ y s i) (fun i s ↦ z s i) t
      (fun i ↦ hderiv t ht i)
    have hmul := (Real.hasDerivAt_exp t).mul (hF.const_sub M)
    convert hmul using 1
    ring
  have hΦ_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.exp t * (M - multilinearExt f (y t) -
        ∑ i : V, z t i * multilinearPartial f (y t) i) ≤ 0 := by
    intro t ht
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le ?_
    have h1 : ∑ i : V, z t i * multilinearMarginal f (y t) i ≤
        ∑ i : V, z t i * multilinearPartial f (y t) i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hzi := ((mem_polytopeB_iff.mp (hzB t ht)).1 i).1
      rw [multilinearMarginal_eq_mul_partial]
      have hp := multilinearPartial_nonneg hmono (hy_cube t ht) i
      have hyi := (hy_cube t ht i).1
      have hprod : 0 ≤ z t i * y t i * multilinearPartial f (y t) i :=
        mul_nonneg (mul_nonneg hzi hyi) hp
      linarith
    have h2 := hz_opt t ht yStar hyStar.mem_B
    have h3 := multilinearExt_submod_upper hf hmono (hy_cube t ht)
      (mem_polytopeB_iff.mp hyStar.mem_B).1
    linarith
  have hΦ_anti : AntitoneOn Φ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun t ht ↦ (hΦ_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hΦ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hΦ_deriv t ht').deriv]
      exact hΦ_nonpos t ht'
  have h10 : Φ 1 ≤ Φ 0 := hΦ_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hΦ0 : Φ 0 = M - f ∅ := by simp [Φ, hy0, multilinearExt_zero]
  have hexp : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h1 : Real.exp 1 * (M - multilinearExt f (y 1)) ≤ M := by
    dsimp [Φ] at h10; linarith [hΦ0, hf0]
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-1)).le
  rw [← mul_assoc, hexp, one_mul] at h2
  linarith

/-- **Subsequential limit of Algorithm 1 as `δ → ∞`**: by compactness of `polytopeB`, the
repaired discrete Continuous Greedy iterates admit a convergent subsequence with limit point
`y' ∈ B` achieving the exact `(1 - 1/e) F(y*)` bound without discretization loss. -/
theorem continuousGreedy_limit_exists {f : Finset V → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    (hf0 : 0 ≤ f ∅) {groups : ι → Finset V}
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    (hcover : Finset.univ.biUnion groups = Finset.univ) {α β : ι → ℝ} {b : ℕ}
    (hne : (polytopeB groups α β b).Nonempty) {yStar : V → ℝ}
    (hyStar : IsOptimalP1 f groups α β b yStar) :
    ∃ (y' : V → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Filter.Tendsto (fun k ↦ continuousGreedyAlg f groups α β b hne (φ k))
        Filter.atTop (nhds y') ∧
      y' ∈ polytopeB groups α β b ∧
      (1 - Real.exp (-1)) * multilinearExt f yStar ≤ multilinearExt f y' := by
  set s : ℕ := min b (Fintype.card V)
  let seq : ℕ → (V → ℝ) := fun k ↦
    continuousGreedyAlg f groups α β b hne (k + s + 1)
  have hseq_mem : ∀ k, seq k ∈ polytopeB groups α β b := fun k ↦
    continuousGreedyAlg_mem_polytopeB f groups α β b hne (Nat.succ_pos _)
  obtain ⟨y', hy'B, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_polytopeB groups α β b).tendsto_subseq hseq_mem
  let ψ : ℕ → ℕ := fun k ↦ φ k + s + 1
  have hψ_mono : StrictMono ψ := fun i j hij ↦ by
    have := hφ_mono hij
    dsimp only [ψ]
    omega
  have hψ_tendsto : Filter.Tendsto (fun k ↦ continuousGreedyAlg f groups α β b hne (ψ k))
      Filter.atTop (nhds y') := hφ_tendsto
  refine ⟨y', ψ, hψ_mono, hψ_tendsto, hy'B, ?_⟩
  have hF_tendsto : Filter.Tendsto (fun k ↦ multilinearExt f (seq (φ k))) Filter.atTop
      (nhds (multilinearExt f y')) :=
    ((continuous_multilinearExt f).tendsto y').comp hφ_tendsto
  have hbound : ∀ k,
      (1 - Real.exp (-(1 - (s : ℝ) / ((φ k + s + 1 : ℕ) : ℝ)))) * multilinearExt f yStar ≤
        multilinearExt f (seq (φ k)) := fun k ↦
    continuousGreedyAlg_approx hf hmono hf0 hdisj hcover hne hyStar
      (δ := φ k + s + 1) (Nat.succ_pos _) (by omega)
  have hdiv_tendsto : Filter.Tendsto (fun k ↦ (s : ℝ) / ((φ k + s + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have hdenom : Filter.Tendsto (fun k ↦ ((φ k + s + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun k ↦ (φ k : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
      refine Filter.tendsto_atTop_mono (fun k ↦ ?_) h1
      exact_mod_cast (show φ k ≤ φ k + s + 1 by omega)
    exact tendsto_const_nhds.div_atTop hdenom
  have hLHS_tendsto : Filter.Tendsto
      (fun k ↦ (1 - Real.exp (-(1 - (s : ℝ) / ((φ k + s + 1 : ℕ) : ℝ)))) *
        multilinearExt f yStar)
      Filter.atTop (nhds ((1 - Real.exp (-1)) * multilinearExt f yStar)) := by
    have h1 : Filter.Tendsto (fun k ↦ -(1 - (s : ℝ) / ((φ k + s + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds (-1)) := by
      simpa using (tendsto_const_nhds.sub hdiv_tendsto).neg
    exact (tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp h1)).mul_const _
  exact le_of_tendsto_of_tendsto hLHS_tendsto hF_tendsto (Filter.Eventually.of_forall hbound)

end ContinuousGreedy

/-! ## 3-Phase Deterministic Pipage Rounding (`main.tex:257-262`) -/

section PipageRounding

variable {V ι : Type*} [Fintype V] [DecidableEq V]

/-- The set of strictly fractional coordinates `{i ∈ V | 0 < y_i < 1}` of `y`. -/
noncomputable def fracSet (y : V → ℝ) : Finset V :=
  by classical exact Finset.univ.filter fun i ↦ 0 < y i ∧ y i < 1

omit [DecidableEq V] in
theorem mem_fracSet {y : V → ℝ} {i : V} : i ∈ fracSet y ↔ 0 < y i ∧ y i < 1 := by
  classical
  simp [fracSet]

/-- One deterministic pipage rounding step on coordinates `(i, j)` (`main.tex:259`):
computes `θ₁ = min(1 - y_i, y_j)`, `θ₂ = min(y_i, 1 - y_j)`,
`yᵃ = y + θ₁(e_i - e_j)`, `yᵇ = y + θ₂(e_j - e_i)`, and returns `yᵃ` if `F(yᵃ) ≥ F(yᵇ)` else
`yᵇ`. -/
noncomputable def pipagePairStep (f : Finset V → ℝ) (y : V → ℝ) (i j : V) : V → ℝ :=
  let θ₁ := min (1 - y i) (y j)
  let θ₂ := min (y i) (1 - y j)
  let ya := Function.update (Function.update y i (y i + θ₁)) j (y j - θ₁)
  let yb := Function.update (Function.update y i (y i - θ₂)) j (y j + θ₂)
  by classical exact if multilinearExt f yb ≤ multilinearExt f ya then ya else yb

theorem pipagePairStep_mem_unitCube (f : Finset V → ℝ) {y : V → ℝ}
    (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1) {i j : V} (hij : i ≠ j) :
    ∀ k, 0 ≤ pipagePairStep f y i j k ∧ pipagePairStep f y i j k ≤ 1 := by
  classical
  unfold pipagePairStep
  set θ₁ := min (1 - y i) (y j)
  set θ₂ := min (y i) (1 - y j)
  have hθ₁_0 : 0 ≤ θ₁ := le_min (sub_nonneg.mpr (hy i).2) (hy j).1
  have hθ₂_0 : 0 ≤ θ₂ := le_min (hy i).1 (sub_nonneg.mpr (hy j).2)
  split_ifs <;> intro k
  · by_cases hkj : k = j
    · rw [hkj]; simp only [Function.update_self]; constructor <;>
        linarith [min_le_right (1 - y i) (y j), (hy j).2]
    · by_cases hki : k = i
      · rw [hki]; simp only [Function.update_of_ne hij, Function.update_self]; constructor <;>
          linarith [min_le_left (1 - y i) (y j), (hy i).1]
      · simp only [Function.update_of_ne hkj, Function.update_of_ne hki]; exact hy k
  · by_cases hkj : k = j
    · rw [hkj]; simp only [Function.update_self]; constructor <;>
        linarith [min_le_right (y i) (1 - y j), (hy j).1]
    · by_cases hki : k = i
      · rw [hki]; simp only [Function.update_of_ne hij, Function.update_self]; constructor <;>
          linarith [min_le_left (y i) (1 - y j), (hy i).2]
      · simp only [Function.update_of_ne hkj, Function.update_of_ne hki]; exact hy k

theorem pipagePairStep_eq_of_ne (f : Finset V → ℝ) (y : V → ℝ) {i j k : V}
    (hki : k ≠ i) (hkj : k ≠ j) :
    pipagePairStep f y i j k = y k := by
  classical
  unfold pipagePairStep
  split_ifs <;> simp [Function.update_of_ne hkj, Function.update_of_ne hki]

theorem pipagePairStep_sum_pair (f : Finset V → ℝ) (y : V → ℝ) {i j : V} (hij : i ≠ j) :
    pipagePairStep f y i j i + pipagePairStep f y i j j = y i + y j := by
  classical
  unfold pipagePairStep
  split_ifs <;> simp only [Function.update_self, Function.update_of_ne hij] <;> ring

theorem pipagePairStep_sum_subset (f : Finset V → ℝ) (y : V → ℝ) {S : Finset V} {i j : V}
    (hij : i ≠ j) (hi : i ∈ S) (hj : j ∈ S) :
    ∑ k ∈ S, pipagePairStep f y i j k = ∑ k ∈ S, y k := by
  have hsub : ({i, j} : Finset V) ⊆ S := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hnot : k ∉ ({i, j} : Finset V) := (Finset.mem_sdiff.mp hk).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact pipagePairStep_eq_of_ne f y hnot.1 hnot.2
  · rw [Finset.sum_pair hij, Finset.sum_pair hij, pipagePairStep_sum_pair f y hij]

theorem pipagePairStep_val_ge {f : Finset V → ℝ} (hf : IsSubmodular f)
    {y : V → ℝ} (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1) {i j : V} (hij : i ≠ j) :
    multilinearExt f y ≤ multilinearExt f (pipagePairStep f y i j) := by
  classical
  have hθ₁ : 0 ≤ min (1 - y i) (y j) := le_min (sub_nonneg.mpr (hy i).2) (hy j).1
  have hθ₂ : 0 ≤ min (y i) (1 - y j) := le_min (hy i).1 (sub_nonneg.mpr (hy j).2)
  have hmax := multilinearExt_pipage_le_max hf hy hij hθ₁ hθ₂
  unfold pipagePairStep
  dsimp only
  split_ifs with h
  · exact hmax.trans (max_le le_rfl h)
  · exact hmax.trans (max_le (le_of_not_ge h) le_rfl)

/-- One pipage step on two fractional coordinates `(i, j)` strictly shrinks `fracSet y` (never
turns an integral coordinate fractional and makes at least one of `i, j` integral). -/
theorem pipagePairStep_fracSet_ssubset (f : Finset V → ℝ) {y : V → ℝ}
    {i j : V} (hij : i ≠ j) (hi : i ∈ fracSet y) (hj : j ∈ fracSet y) :
    fracSet (pipagePairStep f y i j) ⊂ fracSet y := by
  classical
  rw [Finset.ssubset_iff_subset_ne]
  have hsub : fracSet (pipagePairStep f y i j) ⊆ fracSet y := by
    intro k hk
    by_cases hki : k = i
    · exact hki ▸ hi
    · by_cases hkj : k = j
      · exact hkj ▸ hj
      · rw [mem_fracSet, pipagePairStep_eq_of_ne f y hki hkj] at hk
        exact mem_fracSet.mpr hk
  refine ⟨hsub, fun hEq ↦ ?_⟩
  have hi' : i ∈ fracSet (pipagePairStep f y i j) := hEq.symm ▸ hi
  have hj' : j ∈ fracSet (pipagePairStep f y i j) := hEq.symm ▸ hj
  rw [mem_fracSet] at hi' hj'
  unfold pipagePairStep at hi' hj'
  split_ifs at hi' hj'
  · simp only [Function.update_of_ne hij, Function.update_self] at hi' hj'
    rcases le_total (1 - y i) (y j) with hle | hle
    · rw [min_eq_left hle] at hi'; linarith
    · rw [min_eq_right hle] at hj'; linarith
  · simp only [Function.update_of_ne hij, Function.update_self] at hi' hj'
    rcases le_total (y i) (1 - y j) with hle | hle
    · rw [min_eq_left hle] at hi'; linarith
    · rw [min_eq_right hle] at hj'; linarith

/-- Repeatedly apply `pipagePairStep` to pairs of distinct fractional coordinates inside `S` for
at most `fuel` steps, stopping as soon as `(S ∩ fracSet y).card ≤ 1`. -/
noncomputable def pipageReduceInSet (f : Finset V → ℝ) (S : Finset V) :
    ℕ → (V → ℝ) → (V → ℝ)
  | 0, y => y
  | fuel + 1, y =>
    by
      classical
      exact if h : ∃ p : V × V, p.1 ∈ S ∩ fracSet y ∧ p.2 ∈ S ∩ fracSet y ∧ p.1 ≠ p.2 then
        let p := Classical.choose h
        pipageReduceInSet f S fuel (pipagePairStep f y p.1 p.2)
      else y

private theorem pipageReduceInSet_invariants {f : Finset V → ℝ} (hf : IsSubmodular f)
    (S : Finset V) :
    ∀ (fuel : ℕ) (y : V → ℝ), (∀ k, 0 ≤ y k ∧ y k ≤ 1) →
      let y' := pipageReduceInSet f S fuel y
      (∀ k, 0 ≤ y' k ∧ y' k ≤ 1) ∧
      multilinearExt f y ≤ multilinearExt f y' ∧
      fracSet y' ⊆ fracSet y ∧
      (∀ k, k ∉ S ∩ fracSet y → y' k = y k) ∧
      ∑ k ∈ S, y' k = ∑ k ∈ S, y k ∧
      ((fracSet y).card ≤ fuel → (S ∩ fracSet y').card ≤ 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro y hy
    dsimp only [pipageReduceInSet]
    refine ⟨hy, le_rfl, Finset.Subset.rfl, fun _ _ ↦ rfl, rfl, fun hcard ↦ ?_⟩
    have h0 : (fracSet y).card = 0 := Nat.eq_zero_of_le_zero hcard
    have hle : (S ∩ fracSet y).card ≤ (fracSet y).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  | succ fuel ih =>
    intro y hy
    classical
    simp only [pipageReduceInSet]
    split_ifs with h
    · set p := Classical.choose h
      have hp : p.1 ∈ S ∩ fracSet y ∧ p.2 ∈ S ∩ fracSet y ∧ p.1 ≠ p.2 := Classical.choose_spec h
      have hp1S : p.1 ∈ S := (Finset.mem_inter.mp hp.1).1
      have hp1f : p.1 ∈ fracSet y := (Finset.mem_inter.mp hp.1).2
      have hp2S : p.2 ∈ S := (Finset.mem_inter.mp hp.2.1).1
      have hp2f : p.2 ∈ fracSet y := (Finset.mem_inter.mp hp.2.1).2
      have hne : p.1 ≠ p.2 := hp.2.2
      set y1 := pipagePairStep f y p.1 p.2
      have hy1 : ∀ k, 0 ≤ y1 k ∧ y1 k ≤ 1 := pipagePairStep_mem_unitCube f hy hne
      have hval1 : multilinearExt f y ≤ multilinearExt f y1 :=
        pipagePairStep_val_ge hf hy hne
      have hssub : fracSet y1 ⊂ fracSet y :=
        pipagePairStep_fracSet_ssubset f hne hp1f hp2f
      have hsum1 : ∑ k ∈ S, y1 k = ∑ k ∈ S, y k :=
        pipagePairStep_sum_subset f y hne hp1S hp2S
      obtain ⟨hcube, hval2, hfrac2, hfix2, hsum2, hcard2⟩ := ih y1 hy1
      refine ⟨hcube, hval1.trans hval2, hfrac2.trans hssub.subset, fun k hk ↦ ?_,
        hsum2.trans hsum1, fun hfuel ↦ ?_⟩
      · have hk1 : k ∉ S ∩ fracSet y1 := fun hmem ↦
          hk (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hmem).1,
            hssub.subset (Finset.mem_inter.mp hmem).2⟩)
        rw [hfix2 k hk1]
        have hkp1 : k ≠ p.1 := fun hEq ↦ hk (hEq ▸ hp.1)
        have hkp2 : k ≠ p.2 := fun hEq ↦ hk (hEq ▸ hp.2.1)
        exact pipagePairStep_eq_of_ne f y hkp1 hkp2
      · have hlt : (fracSet y1).card < (fracSet y).card := Finset.card_lt_card hssub
        exact hcard2 (by omega)
    · refine ⟨hy, le_rfl, Finset.Subset.rfl, fun _ _ ↦ rfl, rfl, fun _ ↦ ?_⟩
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      exact h ⟨(a, b), ha, hb, hab⟩

/-- **Pipage Rounding Phase 1** (`main.tex:259`): for each group `V_t`, repeatedly round pairs of
fractional coordinates in `V_t` until each group has at most one fractional coordinate. -/
noncomputable def pipagePhase1 [Fintype ι] (f : Finset V → ℝ) (groups : ι → Finset V)
    (y : V → ℝ) : V → ℝ :=
  (Finset.univ : Finset ι).toList.foldl
    (fun acc t ↦ pipageReduceInSet f (groups t) (Fintype.card V) acc) y

private theorem pipagePhase1_foldl_invariants {f : Finset V → ℝ} (hf : IsSubmodular f)
    {groups : ι → Finset V} (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂)) :
    ∀ (l : List ι) (y : V → ℝ), (∀ k, 0 ≤ y k ∧ y k ≤ 1) →
      let y' := l.foldl (fun acc t ↦ pipageReduceInSet f (groups t) (Fintype.card V) acc) y
      (∀ k, 0 ≤ y' k ∧ y' k ≤ 1) ∧
      multilinearExt f y ≤ multilinearExt f y' ∧
      fracSet y' ⊆ fracSet y ∧
      (∀ t, ∑ k ∈ groups t, y' k = ∑ k ∈ groups t, y k) ∧
      (∀ t ∈ l, (groups t ∩ fracSet y').card ≤ 1) := by
  intro l
  induction l with
  | nil =>
    intro y hy
    exact ⟨hy, le_rfl, Finset.Subset.rfl, fun _ ↦ rfl, fun _ h ↦ absurd h (List.not_mem_nil)⟩
  | cons t₀ ts ih =>
    intro y hy
    simp only [List.foldl_cons]
    set y1 := pipageReduceInSet f (groups t₀) (Fintype.card V) y
    obtain ⟨hy1, hval1, hfrac1, hfix1, hsum1, hcard1⟩ :=
      pipageReduceInSet_invariants hf (groups t₀) (Fintype.card V) y hy
    obtain ⟨hy2, hval2, hfrac2, hsum2, hcard2⟩ := ih y1 hy1
    refine ⟨hy2, hval1.trans hval2, hfrac2.trans hfrac1, fun t ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hsum2 t]
      by_cases htt : t = t₀
      · subst htt; exact hsum1
      · refine Finset.sum_congr rfl fun k hk ↦ hfix1 k fun hmem ↦ ?_
        exact Finset.disjoint_left.mp (hdisj htt) hk (Finset.mem_inter.mp hmem).1
    · rcases List.mem_cons.mp ht with rfl | hts
      · refine (Finset.card_le_card (Finset.inter_subset_inter_left hfrac2)).trans ?_
        exact hcard1 (Finset.card_le_univ _)
      · exact hcard2 t hts

/-- **Pipage Rounding Phase 2** (`main.tex:260`): round pairs of remaining fractional coordinates
across all of `V` until at most one fractional coordinate remains. -/
noncomputable def pipagePhase2 (f : Finset V → ℝ) (y : V → ℝ) : V → ℝ :=
  pipageReduceInSet f Finset.univ (Fintype.card V) y

/-- **Pipage Rounding Phase 3** (`main.tex:261`): round the final remaining fractional coordinate
(if any) up to `1`, outputting `A = {i ∈ V | y_i > 0}`. -/
noncomputable def pipagePhase3 (y : V → ℝ) : Finset V :=
  by classical exact Finset.univ.filter fun i ↦ 0 < y i

/-- Complete 3-phase deterministic Pipage Rounding algorithm (`main.tex:257-262`). -/
noncomputable def pipageRound [Fintype ι] (f : Finset V → ℝ) (groups : ι → Finset V)
    (y : V → ℝ) : Finset V :=
  pipagePhase3 (pipagePhase2 f (pipagePhase1 f groups y))

/-- **Pipage rounding preserves or increases expected utility** (`main.tex:280`):
for monotone submodular `f` and `y ∈ [0, 1]^V`, `F(y) ≤ f(pipageRound f groups y)`. -/
theorem pipageRound_val_ge [Fintype ι] {f : Finset V → ℝ} (hf : IsSubmodular f)
    (hmono : Monotone f) {groups : ι → Finset V}
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    {y : V → ℝ} (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1) :
    multilinearExt f y ≤ f (pipageRound f groups y) := by
  classical
  set y1 := pipagePhase1 f groups y
  obtain ⟨hy1, hval1, _, _, _⟩ :=
    pipagePhase1_foldl_invariants hf hdisj (Finset.univ : Finset ι).toList y hy
  have hy1' : ∀ k, 0 ≤ y1 k ∧ y1 k ≤ 1 := hy1
  have hval1' : multilinearExt f y ≤ multilinearExt f y1 := hval1
  set y2 := pipagePhase2 f y1
  obtain ⟨hy2, hval2, _, _, _, _⟩ :=
    pipageReduceInSet_invariants hf Finset.univ (Fintype.card V) y1 hy1'
  have hy2' : ∀ k, 0 ≤ y2 k ∧ y2 k ≤ 1 := hy2
  have hval2' : multilinearExt f y1 ≤ multilinearExt f y2 := hval2
  set A := pipagePhase3 y2
  have hle_ind : ∀ i, y2 i ≤ indicatorVec A i := by
    intro i
    rw [indicatorVec_apply]
    simp only [A, pipagePhase3, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hpos
    · exact (hy2' i).2
    · linarith [(hy2' i).1]
  have hval3 : multilinearExt f y2 ≤ f A := by
    rw [← multilinearExt_indicatorVec f A]
    exact multilinearExt_monotone hmono hy2' (indicatorVec_mem_unitCube A) hle_ind
  exact (hval1'.trans hval2').trans hval3

/-- **Pipage rounding satisfies the hard cardinality constraint** (`main.tex:276`):
for `y ∈ polytopeB` under a partition of `V`, `|pipageRound f groups y| ≤ b`. -/
theorem pipageRound_card_le [Fintype ι] {f : Finset V → ℝ} (hf : IsSubmodular f)
    {groups : ι → Finset V} (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    (hcover : Finset.univ.biUnion groups = Finset.univ)
    {α β : ι → ℝ} {b : ℕ} {y : V → ℝ} (hyB : y ∈ polytopeB groups α β b) :
    (pipageRound f groups y).card ≤ b := by
  classical
  have hy := (mem_polytopeB_iff.mp hyB).1
  set y1 := pipagePhase1 f groups y
  obtain ⟨hy1, _, _, hsum1, _⟩ :=
    pipagePhase1_foldl_invariants hf hdisj (Finset.univ : Finset ι).toList y hy
  have hy1' : ∀ k, 0 ≤ y1 k ∧ y1 k ≤ 1 := hy1
  have hsum1' : ∀ t, ∑ k ∈ groups t, y1 k = ∑ k ∈ groups t, y k := hsum1
  set y2 := pipagePhase2 f y1
  obtain ⟨hy2, _, _, _, hsum2, hcard2⟩ :=
    pipageReduceInSet_invariants hf Finset.univ (Fintype.card V) y1 hy1'
  have hy2' : ∀ k, 0 ≤ y2 k ∧ y2 k ≤ 1 := hy2
  have hsum2' : ∑ k : V, y2 k = ∑ k : V, y1 k := hsum2
  have hcard2' : (fracSet y1).card ≤ Fintype.card V → (Finset.univ ∩ fracSet y2).card ≤ 1 := hcard2
  set A := pipagePhase3 y2
  change A.card ≤ b
  have htot : ∑ i : V, y2 i ≤ (b : ℝ) := by
    have h1 : ∑ i : V, y1 i = ∑ i : V, y i := by
      have hbi : ∀ v : V → ℝ, ∑ i : V, v i = ∑ t : ι, ∑ i ∈ groups t, v i := fun v ↦ by
        rw [← Finset.sum_biUnion fun t₁ _ t₂ _ hne ↦ hdisj hne, hcover]
      rw [hbi y1, hbi y]
      exact Finset.sum_congr rfl fun t _ ↦ hsum1' t
    have h2 : ∑ i : V, y i ≤ (b : ℝ) := by
      have hbi : ∑ i : V, y i = ∑ t : ι, ∑ i ∈ groups t, y i := by
        rw [← Finset.sum_biUnion fun t₁ _ t₂ _ hne ↦ hdisj hne, hcover]
      rw [hbi]
      exact (mem_polytopeB_iff.mp hyB).2.2
    linarith [hsum2', h1, h2]
  have hfrac_card : (fracSet y2).card ≤ 1 := by
    have h := hcard2' (Finset.card_le_univ _)
    simpa only [Finset.univ_inter] using h
  let ones : Finset V := Finset.univ.filter fun i ↦ y2 i = 1
  have hA_eq : A = ones ∪ fracSet y2 := by
    ext i
    simp only [A, pipagePhase3, ones, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_fracSet]
    have h := hy2' i
    constructor
    · intro hpos
      rcases eq_or_lt_of_le h.2 with h1 | hlt
      · exact Or.inl h1
      · exact Or.inr ⟨hpos, hlt⟩
    · rintro (h1 | ⟨hpos, _⟩)
      · linarith
      · exact hpos
  have hdisj_of : Disjoint ones (fracSet y2) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 : y2 i = 1 := (Finset.mem_filter.mp hi1).2
    have h2 : y2 i < 1 := (mem_fracSet.mp hi2).2
    linarith
  have hsum_split : ∑ i : V, y2 i = (ones.card : ℝ) + ∑ i ∈ fracSet y2, y2 i := by
    have hsupp : ∑ i : V, y2 i = ∑ i ∈ ones ∪ fracSet y2, y2 i := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      rw [← hA_eq] at hi
      have hnot : ¬ (0 < y2 i) := by simpa [A, pipagePhase3] using hi
      linarith [(hy2' i).1]
    rw [hsupp, Finset.sum_union hdisj_of]
    congr 1
    calc ∑ i ∈ ones, y2 i = ∑ _i ∈ ones, (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = (ones.card : ℝ) := by simp
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfrac_card with h0 | h1
  · have hemp : fracSet y2 = ∅ := Finset.card_eq_zero.mp h0
    rw [hemp, Finset.sum_empty, add_zero] at hsum_split
    rw [hA_eq, hemp, Finset.union_empty]
    exact_mod_cast (hsum_split ▸ htot)
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    rw [hi₀, Finset.sum_singleton] at hsum_split
    have hpos : 0 < y2 i₀ := (mem_fracSet.mp (by rw [hi₀]; simp)).1
    have hlt : (ones.card : ℝ) < (b : ℝ) := by linarith
    have hlt_nat : ones.card < b := by exact_mod_cast hlt
    rw [hA_eq, Finset.card_union_of_disjoint hdisj_of, hi₀, Finset.card_singleton]
    omega

/-- **Pipage rounding nearly satisfies all group fairness constraints** (`main.tex:278`):
for `y ∈ polytopeB` under pairwise disjoint groups,
`⌊α_t⌋ ≤ |pipageRound f groups y ∩ V_t| ≤ ⌈β_t⌉` for every `t`. -/
theorem pipageRound_fairness [Fintype ι] {f : Finset V → ℝ} (hf : IsSubmodular f)
    {groups : ι → Finset V} (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    {α β : ι → ℝ} {b : ℕ} {y : V → ℝ} (hyB : y ∈ polytopeB groups α β b) (t : ι) :
    ⌊α t⌋₊ ≤ (pipageRound f groups y ∩ groups t).card ∧
      ((pipageRound f groups y ∩ groups t).card : ℤ) ≤ ⌈β t⌉ := by
  classical
  have hy := (mem_polytopeB_iff.mp hyB).1
  set y1 := pipagePhase1 f groups y
  obtain ⟨hy1, _, _, hsum1, hcard1⟩ :=
    pipagePhase1_foldl_invariants hf hdisj (Finset.univ : Finset ι).toList y hy
  have hy1' : ∀ k, 0 ≤ y1 k ∧ y1 k ≤ 1 := hy1
  have hsum1' : ∀ t, ∑ k ∈ groups t, y1 k = ∑ k ∈ groups t, y k := hsum1
  have hcard1' : ∀ t ∈ (Finset.univ : Finset ι).toList, (groups t ∩ fracSet y1).card ≤ 1 := hcard1
  set y2 := pipagePhase2 f y1
  obtain ⟨hy2, _, _, hfix2, _, _⟩ :=
    pipageReduceInSet_invariants hf Finset.univ (Fintype.card V) y1 hy1'
  have hfix2' : ∀ k, k ∉ Finset.univ ∩ fracSet y1 → y2 k = y1 k := hfix2
  set A := pipagePhase3 y2
  change ⌊α t⌋₊ ≤ (A ∩ groups t).card ∧ ((A ∩ groups t).card : ℤ) ≤ ⌈β t⌉
  have hgroup_sum : α t ≤ ∑ i ∈ groups t, y1 i ∧ ∑ i ∈ groups t, y1 i ≤ β t := by
    rw [hsum1' t]
    exact (mem_polytopeB_iff.mp hyB).2.1 t
  have hgroup_frac : (groups t ∩ fracSet y1).card ≤ 1 :=
    hcard1' t (Finset.mem_toList.mpr (Finset.mem_univ t))
  -- Coordinates in `groups t` that are already integral (`0` or `1`) after Phase 1 are never
  -- changed by Phase 2 or Phase 3.
  let ones : Finset V := (groups t).filter fun i ↦ y1 i = 1
  have hones_sub : ones ⊆ A ∩ groups t := by
    intro i hi
    obtain ⟨hiG, hy1i⟩ := Finset.mem_filter.mp hi
    have hnotf : i ∉ Finset.univ ∩ fracSet y1 := fun hmem ↦ by
      have hlt := (mem_fracSet.mp (Finset.mem_inter.mp hmem).2).2
      linarith
    have hy2i : y2 i = 1 := by rw [hfix2' i hnotf, hy1i]
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, by linarith⟩, hiG⟩
  have hA_sub : A ∩ groups t ⊆ ones ∪ (groups t ∩ fracSet y1) := by
    intro i hi
    obtain ⟨hiA, hiG⟩ := Finset.mem_inter.mp hi
    have hy2pos : 0 < y2 i := (Finset.mem_filter.mp hiA).2
    by_cases hf1 : i ∈ fracSet y1
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hiG, hf1⟩)
    · have hy2eq : y2 i = y1 i := hfix2' i (by simp [hf1])
      have hy1_pos : 0 < y1 i := hy2eq ▸ hy2pos
      have hy1_eq1 : y1 i = 1 := by
        rcases eq_or_lt_of_le (hy1' i).2 with h1 | hlt
        · exact h1
        · exact absurd (mem_fracSet.mpr ⟨hy1_pos, hlt⟩) hf1
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiG, hy1_eq1⟩)
  have hdisj_of : Disjoint ones (groups t ∩ fracSet y1) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 : y1 i = 1 := (Finset.mem_filter.mp hi1).2
    have h2 : y1 i < 1 := (mem_fracSet.mp (Finset.mem_inter.mp hi2).2).2
    linarith
  have hsum_eq : ∑ i ∈ groups t, y1 i =
      (ones.card : ℝ) + ∑ i ∈ groups t ∩ fracSet y1, y1 i := by
    have hsub : ones ∪ (groups t ∩ fracSet y1) ⊆ groups t :=
      Finset.union_subset (Finset.filter_subset _ _) Finset.inter_subset_left
    have hzero : ∀ i ∈ groups t, i ∉ ones ∪ (groups t ∩ fracSet y1) → y1 i = 0 := by
      intro i hiG hnot
      rw [Finset.mem_union, not_or] at hnot
      have hne1 : y1 i ≠ 1 := fun h1 ↦ hnot.1 (Finset.mem_filter.mpr ⟨hiG, h1⟩)
      have hnotf : i ∉ fracSet y1 := fun hf1 ↦ hnot.2 (Finset.mem_inter.mpr ⟨hiG, hf1⟩)
      have hlt1 : y1 i < 1 := lt_of_le_of_ne (hy1' i).2 hne1
      have hle0 : y1 i ≤ 0 := by
        by_contra hpos
        exact hnotf (mem_fracSet.mpr ⟨lt_of_not_ge hpos, hlt1⟩)
      linarith [(hy1' i).1]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj_of]
    congr 1
    calc ∑ i ∈ ones, y1 i = ∑ _i ∈ ones, (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = (ones.card : ℝ) := by simp
  have hcard_ge : ones.card ≤ (A ∩ groups t).card := Finset.card_le_card hones_sub
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hgroup_frac with h0 | h1
  · have hemp : groups t ∩ fracSet y1 = ∅ := Finset.card_eq_zero.mp h0
    rw [hemp, Finset.sum_empty, add_zero] at hsum_eq
    have hA_eq : A ∩ groups t = ones :=
      Finset.Subset.antisymm (by simpa [hemp] using hA_sub) hones_sub
    rw [hA_eq]
    constructor
    · exact Nat.floor_le_of_le (by linarith)
    · exact_mod_cast (by linarith [Int.le_ceil (β t)] : (ones.card : ℝ) ≤ (⌈β t⌉ : ℝ))
  · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
    rw [hj₀, Finset.sum_singleton] at hsum_eq
    have hj₀f : 0 < y1 j₀ ∧ y1 j₀ < 1 :=
      mem_fracSet.mp (Finset.mem_inter.mp (by rw [hj₀]; simp)).2
    have hcard_le : (A ∩ groups t).card ≤ ones.card + 1 := by
      calc (A ∩ groups t).card ≤ (ones ∪ (groups t ∩ fracSet y1)).card :=
            Finset.card_le_card hA_sub
        _ = ones.card + (groups t ∩ fracSet y1).card := Finset.card_union_of_disjoint hdisj_of
        _ = ones.card + 1 := by rw [hj₀, Finset.card_singleton]
    constructor
    · have hfloor : ⌊α t⌋₊ ≤ ones.card := by
        by_cases hα : 0 ≤ α t
        · exact Nat.lt_succ_iff.mp (Nat.floor_lt hα |>.mpr (by push_cast; linarith))
        · simp [Nat.floor_of_nonpos (le_of_not_ge hα)]
      exact hfloor.trans hcard_ge
    · have hlt : ((ones.card : ℤ) : ℝ) < β t := by
        simpa using (by linarith : (ones.card : ℝ) < β t)
      have hlt_ceil : (ones.card : ℤ) < ⌈β t⌉ := Int.lt_ceil.mpr hlt
      omega

end PipageRounding

/-! ## Theorem 1 (`main.tex:268-280`) and Remark 1 (`main.tex:282`) -/

section Theorem1AndRemark1

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- **Theorem 1 (Discrete `δ`-step Algorithm 1 + Pipage Rounding, `main.tex:268-280`)**:
with the repaired `1/δ` update (`δ = 9 |V|^2` for `|V| ≥ 1`), the returned set
`A = pipageRound (continuousGreedyAlg ... δ)` satisfies `|A| ≤ b`,
`⌊α_t⌋ ≤ |A ∩ V_t| ≤ ⌈β_t⌉` for all `t`, and
`f(A) ≥ (1 - exp(-(1 - 1 / (9|V|)))) (1 - 1/e) OPT`. -/
theorem theorem_1_discrete {f : Finset V → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    (hf0 : 0 ≤ f ∅) {groups : ι → Finset V}
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    (hcover : Finset.univ.biUnion groups = Finset.univ) {α β : ι → ℝ} {b : ℕ}
    {xStar : Finset V → ℝ} (hx : IsOptimalP0 f groups α β b xStar)
    (hn : 0 < Fintype.card V) :
    let hne : (polytopeB groups α β b).Nonempty :=
      ⟨marginalVec b xStar, marginalVec_mem_polytopeB hdisj hx.feasible⟩
    let A := pipageRound f groups
      (continuousGreedyAlg f groups α β b hne (9 * (Fintype.card V) ^ 2))
    (1 - Real.exp (-(1 - 1 / (9 * (Fintype.card V : ℝ))))) * (1 - Real.exp (-1)) *
        p0Objective f b xStar ≤ f A ∧
      IsFeasibleP2 groups α β b A := by
  intro hne A
  obtain ⟨yStar, hyStar⟩ := exists_optimal_p1 f groups α β b hne
  have hy'B := continuousGreedyAlg_mem_polytopeB f groups α β b hne
    (by positivity : 0 < 9 * (Fintype.card V) ^ 2)
  have h1 := lemma_1 hf hmono hf0 hdisj hx hyStar
  have h2 := continuousGreedyAlg_nineSq_approx hf hmono hf0 hdisj hcover hne hyStar hn
  have h3 := pipageRound_val_ge hf hmono hdisj (mem_polytopeB_iff.mp hy'B).1
  have hcoef : 0 ≤ 1 - Real.exp (-(1 - 1 / (9 * (Fintype.card V : ℝ)))) := by
    have hnR : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    have hneg : -(1 - 1 / (9 * (Fintype.card V : ℝ))) ≤ 0 := by
      have : 1 / (9 * (Fintype.card V : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    linarith [Real.exp_le_one_iff.mpr hneg]
  refine ⟨?_, ⟨pipageRound_card_le hf hdisj hcover hy'B,
    fun t ↦ (pipageRound_fairness hf hdisj hy'B t).1,
    fun t ↦ (pipageRound_fairness hf hdisj hy'B t).2⟩⟩
  calc (1 - Real.exp (-(1 - 1 / (9 * (Fintype.card V : ℝ))))) * (1 - Real.exp (-1)) *
          p0Objective f b xStar
      = (1 - Real.exp (-(1 - 1 / (9 * (Fintype.card V : ℝ))))) *
          ((1 - Real.exp (-1)) * p0Objective f b xStar) := by ring
    _ ≤ (1 - Real.exp (-(1 - 1 / (9 * (Fintype.card V : ℝ))))) * multilinearExt f yStar :=
        mul_le_mul_of_nonneg_left h1 hcoef
    _ ≤ multilinearExt f (continuousGreedyAlg f groups α β b hne (9 * (Fintype.card V) ^ 2)) := h2
    _ ≤ f A := h3

/-- **Theorem 1 (Exact `δ → ∞` Limit Form, `main.tex:268-280`)**:
pipage rounding applied to a subsequential limit `y' ∈ B` of repaired Algorithm 1
(`continuousGreedyAlg ... (φ k) → y'`) produces a deterministic set `A` with
`f(A) ≥ (1 - 1/e)^2 OPT`, `|A| ≤ b`, and `⌊α_t⌋ ≤ |A ∩ V_t| ≤ ⌈β_t⌉`
for all `t`. -/
theorem theorem_1 {f : Finset V → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    (hf0 : 0 ≤ f ∅) {groups : ι → Finset V}
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    (hcover : Finset.univ.biUnion groups = Finset.univ) {α β : ι → ℝ} {b : ℕ}
    {xStar : Finset V → ℝ} (hx : IsOptimalP0 f groups α β b xStar) :
    let hne : (polytopeB groups α β b).Nonempty :=
      ⟨marginalVec b xStar, marginalVec_mem_polytopeB hdisj hx.feasible⟩
    ∃ (y' : V → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Filter.Tendsto (fun k ↦ continuousGreedyAlg f groups α β b hne (φ k))
        Filter.atTop (nhds y') ∧
      y' ∈ polytopeB groups α β b ∧
      let A := pipageRound f groups y'
      (1 - Real.exp (-1)) ^ 2 * p0Objective f b xStar ≤ f A ∧
        IsFeasibleP2 groups α β b A := by
  intro hne
  obtain ⟨yStar, hyStar⟩ := exists_optimal_p1 f groups α β b hne
  obtain ⟨y', φ, hφ_mono, hφ_tendsto, hy'B, hCG⟩ :=
    continuousGreedy_limit_exists hf hmono hf0 hdisj hcover hne hyStar
  refine ⟨y', φ, hφ_mono, hφ_tendsto, hy'B, ?_, ⟨pipageRound_card_le hf hdisj hcover hy'B,
    fun t ↦ (pipageRound_fairness hf hdisj hy'B t).1,
    fun t ↦ (pipageRound_fairness hf hdisj hy'B t).2⟩⟩
  have h1 := lemma_1 hf hmono hf0 hdisj hx hyStar
  have h3 := pipageRound_val_ge hf hmono hdisj (mem_polytopeB_iff.mp hy'B).1
  have h1e : 0 ≤ 1 - Real.exp (-1) := by
    linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
  calc (1 - Real.exp (-1)) ^ 2 * p0Objective f b xStar
      = (1 - Real.exp (-1)) * ((1 - Real.exp (-1)) * p0Objective f b xStar) := by ring
    _ ≤ (1 - Real.exp (-1)) * multilinearExt f yStar := mul_le_mul_of_nonneg_left h1 h1e
    _ ≤ multilinearExt f y' := hCG
    _ ≤ f (pipageRound f groups y') := h3

/-- **Theorem 1 from any continuous-time ODE trajectory (`main.tex:268-280`)**:
pipage rounding of `y(1) ∈ B` gives exact `f(A) ≥ (1 - 1/e)^2 OPT` and **P.2** feasibility. -/
theorem theorem_1_of_ode {f : Finset V → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    (hf0 : 0 ≤ f ∅) {groups : ι → Finset V}
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    (hcover : Finset.univ.biUnion groups = Finset.univ) {α β : ι → ℝ} {b : ℕ}
    {xStar : Finset V → ℝ} (hx : IsOptimalP0 f groups α β b xStar)
    {y z : ℝ → V → ℝ}
    (hy0 : y 0 = 0)
    (hy1B : y 1 ∈ polytopeB groups α β b)
    (hy_cube : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 ≤ y t i ∧ y t i ≤ 1)
    (hzB : ∀ t ∈ Set.Icc (0 : ℝ) 1, z t ∈ polytopeB groups α β b)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, HasDerivAt (fun s ↦ y s i) (z t i) t)
    (hz_opt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ polytopeB groups α β b,
      ∑ i : V, w i * multilinearMarginal f (y t) i ≤
        ∑ i : V, z t i * multilinearMarginal f (y t) i) :
    let A := pipageRound f groups (y 1)
    (1 - Real.exp (-1)) ^ 2 * p0Objective f b xStar ≤ f A ∧
      IsFeasibleP2 groups α β b A := by
  have hne : (polytopeB groups α β b).Nonempty := ⟨y 1, hy1B⟩
  obtain ⟨yStar, hyStar⟩ := exists_optimal_p1 f groups α β b hne
  have h1 := lemma_1 hf hmono hf0 hdisj hx hyStar
  have h2 := continuousGreedyODE_approx hf hmono hf0 hyStar hy0 hy_cube hzB hderiv hz_opt
  have h3 := pipageRound_val_ge hf hmono hdisj (mem_polytopeB_iff.mp hy1B).1
  have h1e : 0 ≤ 1 - Real.exp (-1) := by
    linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
  refine ⟨?_, ⟨pipageRound_card_le hf hdisj hcover hy1B,
    fun t ↦ (pipageRound_fairness hf hdisj hy1B t).1,
    fun t ↦ (pipageRound_fairness hf hdisj hy1B t).2⟩⟩
  calc (1 - Real.exp (-1)) ^ 2 * p0Objective f b xStar
      = (1 - Real.exp (-1)) * ((1 - Real.exp (-1)) * p0Objective f b xStar) := by ring
    _ ≤ (1 - Real.exp (-1)) * multilinearExt f yStar := mul_le_mul_of_nonneg_left h1 h1e
    _ ≤ multilinearExt f (y 1) := h2
    _ ≤ f (pipageRound f groups (y 1)) := h3

omit [Fintype ι] in
/-- **Remark 1 (`main.tex:282`)**: if `\alpha_t` and `\beta_t` are both non-negative integers for
all `t`, then any **P.2**-feasible set `A` (in particular, the deterministic solution returned by
Theorem 1) strictly satisfies all fairness constraints of **P.0** via `diracDist A`. -/
theorem remark_1 {groups : ι → Finset V} {α β : ι → ℝ} {b : ℕ} {A : Finset V}
    (hA : IsFeasibleP2 groups α β b A)
    (hα_int : ∀ t, ∃ k : ℕ, α t = (k : ℝ)) (hβ_int : ∀ t, ∃ k : ℕ, β t = (k : ℝ)) :
    IsFeasibleP0 groups α β b (diracDist A) := by
  have hmem : A ∈ feasibleSets V b := mem_feasibleSets.mpr hA.card_le
  refine ⟨fun S _ ↦ diracDist_nonneg A S, fun S _ ↦ diracDist_le_one A S,
    fun S hS ↦ diracDist_of_ne fun hEq ↦ hS (hEq ▸ hmem),
    by rw [sum_diracDist_feasibleSets hA.card_le], fun t ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hα_int t
    rw [expectedGroupCount_diracDist hA.card_le, hk]
    have hlo := hA.group_lower t
    rw [hk, Nat.floor_natCast] at hlo
    exact_mod_cast hlo
  · obtain ⟨k, hk⟩ := hβ_int t
    rw [expectedGroupCount_diracDist hA.card_le, hk]
    have hhi := hA.group_upper t
    rw [hk, Int.ceil_natCast] at hhi
    exact_mod_cast hhi

/-- Unconditional non-degenerate joint-hypothesis witness for Lemma 2 and Theorem 1 on `V = Fin 4`
partitioned into two disjoint groups `{0, 1}` and `{2, 3}` with fractional fairness bounds
`α = (1/2, 1/2)`, `β = (3/2, 3/2)`, budget `b = 2`, and a non-linear monotone submodular coverage
function. -/
theorem section3_nonvacuity_witness :
    let V0 : Finset (Fin 4) := {0, 1}
    let V1 : Finset (Fin 4) := {2, 3}
    let groups : Fin 2 → Finset (Fin 4) := ![V0, V1]
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let β : Fin 2 → ℝ := ![3 / 2, 3 / 2]
    let cover : Fin 4 → Finset (Fin 3) := ![{0, 1}, {1}, {1, 2}, {2}]
    let f : Finset (Fin 4) → ℝ := weightedCoverage cover (fun _ ↦ (1 : ℝ))
    IsSubmodular f ∧ Monotone f ∧ 0 ≤ f ∅ ∧
      (Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂)) ∧
      Finset.univ.biUnion groups = Finset.univ ∧
      ∃ xStar, IsOptimalP0 f groups α β 2 xStar ∧ 0 < p0Objective f 2 xStar := by
  intro V0 V1 groups α β cover f
  have hsub : IsSubmodular f := isSubmodular_weightedCoverage cover fun _ ↦ zero_le_one
  have hmono : Monotone f := monotone_weightedCoverage cover fun _ ↦ zero_le_one
  have hf0 : 0 ≤ f ∅ := by simp [f]
  have hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [groups, V0, V1]
  have hcover : Finset.univ.biUnion groups = Finset.univ := by decide
  have hS_feas : IsFeasibleP0 groups α β 2 (diracDist ({0, 2} : Finset (Fin 4))) := by
    have hcard : ({0, 2} : Finset (Fin 4)).card ≤ 2 := by decide
    have hmem : ({0, 2} : Finset (Fin 4)) ∈ feasibleSets (Fin 4) 2 := mem_feasibleSets.mpr hcard
    refine ⟨fun S _ ↦ diracDist_nonneg _ S, fun S _ ↦ diracDist_le_one _ S,
      fun S hS ↦ diracDist_of_ne fun hEq ↦ hS (hEq ▸ hmem),
      by rw [sum_diracDist_feasibleSets hcard], fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [expectedGroupCount_diracDist hcard]
      fin_cases t <;> simp [groups, V0, V1, α] <;> norm_num
    · rw [expectedGroupCount_diracDist hcard]
      fin_cases t <;> simp [groups, V0, V1, β] <;> norm_num
  obtain ⟨xStar, hxStar⟩ := exists_optimal_p0 f groups α β 2 ⟨_, hS_feas⟩
  have hpos : 0 < p0Objective f 2 xStar := by
    have h1 := hxStar.ge_of_feasible _ hS_feas
    rw [p0Objective_diracDist (by decide : ({0, 2} : Finset (Fin 4)).card ≤ 2)] at h1
    have hfval : f ({0, 2} : Finset (Fin 4)) = 3 := by
      have hcard : (cover 0 ∪ cover 2).card = 3 := by decide
      simp [f, weightedCoverage, hcard]
    linarith
  exact ⟨hsub, hmono, hf0, hdisj, hcover, xStar, hxStar, hpos⟩

end Theorem1AndRemark1

end Papers.arxiv_2304_04700
