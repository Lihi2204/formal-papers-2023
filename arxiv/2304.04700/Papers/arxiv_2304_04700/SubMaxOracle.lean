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
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2304_04700.Defs
public import Papers.arxiv_2304_04700.Multilinear
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SubMax Approximation Algorithm and LP Duality for Section 4 (`arXiv:2304.04700v1`)

This module formalizes the algorithmic and linear-programming foundations of Section 4
(`main.tex:370-495`):
1. An unconditional, deterministic `(1 - 1/e)`-approximation algorithm (`subMaxApprox`) for the
   **SubMax** problem (**Definition 2**, `main.tex:395-407`) of maximizing a non-negative monotone
   submodular function plus an arbitrary signed modular function under a cardinality constraint
   `|S| ≤ b`, proved via distorted continuous greedy and pipage rounding without external axioms.
2. Weak and strong LP duality between **P.0** and **Dual of P.0** (`main.tex:378-381`), and
   between **Poly-sized P.0** and **Poly-sized Dual of P.0** (`main.tex:460-489`), proved via
   `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming` and `Farkas`.
3. The dual-scaling bound (`dual_scaling_of_subMax_oracle`, corresponding to Eq. (9), Eq. (10),
   Eq. (11), and Eq. (12) at `main.tex:432-449`, with the corrected `(z^*_t - u^*_t)` sign in
   Eq. (11)).

## Main definitions

- `subMaxWeights`: modular weights `c_i = \sum_{t : i ∈ V_t} (z_t - u_t)` for `SubMax`.
- `distortedCG`: `T`-step distorted continuous greedy over `{y ∈ [0, 1]^V | ∑ y_i ≤ b}`.
- `pipageRoundLinear`: deterministic pipage rounding preserving `F(y) + ∑ c_i y_i`.
- `subMaxApprox`: complete `T`-step approximation algorithm for `SubMax(z, u, b)`.

## Main results

- `subMaxApprox_mem_feasibleSets`, `subMaxApprox_guarantee`: `subMaxApprox` returns a
  cardinality-feasible set `A ∈ \mathcal{F}` satisfying
  `(1 - 1/e) f(S) + ℓ(S) - b^2 M / T ≤ f(A) + ℓ(A)` for all `S ∈ \mathcal{F}`.
- `weak_duality_p0`, `strong_duality_p0`: LP duality for **P.0** and **Dual of P.0**.
- `dual_scaling_of_subMax_oracle`: `(1 - 1/e) p0Objective f b x ≤ L + δ₀` from an approximate
  separation certificate.
- `polyP0_feasible_and_ge_of_polyDual_lb`: lower-boundedness of **Poly-sized Dual of P.0** by `L`
  implies feasibility and objective `≥ L` for **Poly-sized P.0**.
-/

public section

namespace Papers.arxiv_2304_04700

open scoped BigOperators Matrix
open Cslib.Algorithms.Lean.Submodular

/-! ## Distorted Continuous Greedy and Pipage Rounding for SubMax -/

/-- The cardinality polytope `\{y \in [0, 1]^V \mid \sum_i y_i \le b\}`. -/
def cardPolytope (V : Type*) [Fintype V] (b : ℕ) : Set (V → ℝ) :=
  {y | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∑ i : V, y i ≤ (b : ℝ)}

theorem zero_mem_cardPolytope (V : Type*) [Fintype V] (b : ℕ) :
    (0 : V → ℝ) ∈ cardPolytope V b := by
  refine ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
  simp

theorem isCompact_cardPolytope (V : Type*) [Fintype V] (b : ℕ) :
    IsCompact (cardPolytope V b) := by
  let box : Set (V → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset ?_ (fun y hy i _ ↦ hy.1 i)
  have h1 : IsClosed {y : V → ℝ | ∀ i, 0 ≤ y i ∧ y i ≤ 1} := by
    simpa only [Set.ofPred_forall, Set.ofPred_and] using
      isClosed_iInter fun i ↦
        (isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_le (continuous_apply i) continuous_const)
  have h2 : IsClosed {y : V → ℝ | ∑ i : V, y i ≤ (b : ℝ)} :=
    isClosed_le (by fun_prop) continuous_const
  simpa only [cardPolytope, Set.ofPred_and] using h1.inter h2

section SubMaxAlgorithm

variable {V ι : Type*} [Fintype V] [DecidableEq V]

/-- The modular weight vector `c_i = \sum_{t : i ∈ V_t} (z_t - u_t)` induced by dual variables
`(z, u)` (`main.tex:399`). Works for arbitrary (possibly overlapping) groups `V_t`. -/
def subMaxWeights [Fintype ι] (groups : ι → Finset V) (z u : ι → ℝ) (i : V) : ℝ :=
  ∑ t : ι, if i ∈ groups t then z t - u t else 0

omit [Fintype V] in
/-- `subMaxObjective f groups z u S = f(S) + \sum_{i ∈ S} subMaxWeights groups z u i`. -/
theorem subMaxObjective_eq_add_modular [Fintype ι] (f : Finset V → ℝ) (groups : ι → Finset V)
    (z u : ι → ℝ) (S : Finset V) :
    subMaxObjective f groups z u S = f S + ∑ i ∈ S, subMaxWeights groups z u i := by
  rw [subMaxObjective_eq]
  congr 1
  unfold subMaxWeights
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 2

theorem indicatorVec_mem_cardPolytope {b : ℕ} {S : Finset V} (hS : S.card ≤ b) :
    indicatorVec S ∈ cardPolytope V b := by
  refine ⟨indicatorVec_mem_unitCube S, ?_⟩
  have hsum : ∑ i : V, indicatorVec S i = (S.card : ℝ) := by
    simp_rw [indicatorVec_apply]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext i
    simp
  rw [hsum]
  exact_mod_cast hS

/-- Sum of nonnegative singleton marginal gains `\sum_{i \in V} max 0 (f {i} - f ∅)`. -/
def maxSingletonGain (f : Finset V → ℝ) : ℝ :=
  ∑ i : V, max 0 (f {i} - f ∅)

omit [DecidableEq V] in
theorem maxSingletonGain_eq (f : Finset V → ℝ) :
    maxSingletonGain f = ∑ i : V, max 0 (f {i} - f ∅) := by rfl

omit [DecidableEq V] in
theorem maxSingletonGain_nonneg (f : Finset V → ℝ) : 0 ≤ maxSingletonGain f :=
  Finset.sum_nonneg fun _ _ ↦ le_max_left _ _

omit [DecidableEq V] in
theorem le_maxSingletonGain (f : Finset V → ℝ) (i : V) :
    max 0 (f {i} - f ∅) ≤ maxSingletonGain f :=
  Finset.single_le_sum (fun j _ ↦ le_max_left 0 (f {j} - f ∅)) (Finset.mem_univ i)

theorem multilinearMarginal_le_maxSingletonGain {f : Finset V → ℝ} (hf : IsSubmodular f)
    (hmono : Monotone f) {y : V → ℝ} (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1) (i : V) :
    multilinearMarginal f y i ≤ maxSingletonGain f := by
  have hle_i : multilinearMarginal f y i ≤ max 0 (f {i} - f ∅) := by
    rw [multilinearMarginal_eq_sum]
    have hterm : ∀ S : Finset V, (f (insert i S) - f S) ≤ max 0 (f {i} - f ∅) := fun S ↦ by
      have hm := hf.marginalGain_le_of_monotone hmono i (Finset.empty_subset S)
      have hins : insert i (∅ : Finset V) = {i} := rfl
      simp only [marginalGain, hins] at hm
      exact hm.trans (le_max_right _ _)
    calc ∑ S : Finset V, (f (insert i S) - f S) * bernoulliWeight y S
        ≤ ∑ S : Finset V, max 0 (f {i} - f ∅) * bernoulliWeight y S :=
          Finset.sum_le_sum fun S _ ↦
            mul_le_mul_of_nonneg_right (hterm S) (bernoulliWeight_nonneg hy S)
      _ = max 0 (f {i} - f ∅) := by
          rw [← Finset.mul_sum, sum_bernoulliWeight, mul_one]
  exact hle_i.trans (Finset.single_le_sum (fun j _ ↦ le_max_left 0 (f {j} - f ∅))
    (Finset.mem_univ i))

/-- Optimal distorted linear step `z ∈ cardPolytope V b` maximizing
`\sum_i z_i (γ F(i | y) + c_i)`. -/
noncomputable def distortedStepMaximizer (f : Finset V → ℝ) (c : V → ℝ) (b : ℕ)
    (y : V → ℝ) (γ : ℝ) : V → ℝ :=
  Classical.choose ((isCompact_cardPolytope V b).exists_isMaxOn ⟨0, zero_mem_cardPolytope V b⟩
    (show Continuous (fun z : V → ℝ ↦ ∑ i : V, z i * (γ * multilinearMarginal f y i + c i)) by
      fun_prop).continuousOn)

private theorem distortedStepMaximizer_mem (f : Finset V → ℝ) (c : V → ℝ) (b : ℕ)
    (y : V → ℝ) (γ : ℝ) :
    distortedStepMaximizer f c b y γ ∈ cardPolytope V b :=
  (Classical.choose_spec ((isCompact_cardPolytope V b).exists_isMaxOn
    ⟨0, zero_mem_cardPolytope V b⟩
    (show Continuous (fun z : V → ℝ ↦ ∑ i : V, z i * (γ * multilinearMarginal f y i + c i)) by
      fun_prop).continuousOn)).1

private theorem distortedStepMaximizer_ge (f : Finset V → ℝ) (c : V → ℝ) (b : ℕ)
    (y : V → ℝ) (γ : ℝ) {z : V → ℝ} (hz : z ∈ cardPolytope V b) :
    ∑ i : V, z i * (γ * multilinearMarginal f y i + c i) ≤
      ∑ i : V, distortedStepMaximizer f c b y γ i * (γ * multilinearMarginal f y i + c i) :=
  (Classical.choose_spec ((isCompact_cardPolytope V b).exists_isMaxOn
    ⟨0, zero_mem_cardPolytope V b⟩
    (show Continuous (fun z : V → ℝ ↦ ∑ i : V, z i * (γ * multilinearMarginal f y i + c i)) by
      fun_prop).continuousOn)).2 hz

/-- `k`-th iterate of `T`-step Distorted Continuous Greedy over `cardPolytope V b`. -/
noncomputable def distortedCGIter (f : Finset V → ℝ) (c : V → ℝ) (b T : ℕ) : ℕ → (V → ℝ)
  | 0 => 0
  | k + 1 =>
    let y := distortedCGIter f c b T k
    let γ := (1 - 1 / (T : ℝ)) ^ (T - 1 - k)
    let z := distortedStepMaximizer f c b y γ
    fun i ↦ y i + (1 / (T : ℝ)) * z i

/-- Final fractional vector `y^T` of `T`-step Distorted Continuous Greedy. -/
noncomputable def distortedCG (f : Finset V → ℝ) (c : V → ℝ) (b T : ℕ) : V → ℝ :=
  distortedCGIter f c b T T

private theorem distortedCGIter_bounds (f : Finset V → ℝ) (c : V → ℝ) (b : ℕ)
    {T : ℕ} (hT : 0 < T) :
    ∀ k ≤ T, (∀ i, 0 ≤ distortedCGIter f c b T k i ∧
      distortedCGIter f c b T k i ≤ (k : ℝ) / (T : ℝ)) ∧
      ∑ i : V, distortedCGIter f c b T k i ≤ ((k : ℝ) / (T : ℝ)) * (b : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [distortedCGIter]
  | succ k ih =>
    intro hk
    obtain ⟨hprev, hsum_prev⟩ := ih (Nat.le_of_succ_le hk)
    set y := distortedCGIter f c b T k
    set γ := (1 - 1 / (T : ℝ)) ^ (T - 1 - k)
    set z := distortedStepMaximizer f c b y γ
    have hz : z ∈ cardPolytope V b := distortedStepMaximizer_mem f c b y γ
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [distortedCGIter]
      constructor
      · exact add_nonneg (hprev i).1 (mul_nonneg (by positivity) (hz.1 i).1)
      · calc y i + 1 / (T : ℝ) * z i ≤ (k : ℝ) / (T : ℝ) + 1 / (T : ℝ) * 1 :=
              add_le_add (hprev i).2 (mul_le_mul_of_nonneg_left (hz.1 i).2 (by positivity))
          _ = ((k + 1 : ℕ) : ℝ) / (T : ℝ) := by push_cast; ring
    · simp only [distortedCGIter, Finset.sum_add_distrib, ← Finset.mul_sum]
      calc ∑ i : V, y i + 1 / (T : ℝ) * ∑ i : V, z i
          ≤ (k : ℝ) / (T : ℝ) * (b : ℝ) + 1 / (T : ℝ) * (b : ℝ) :=
            add_le_add hsum_prev (mul_le_mul_of_nonneg_left hz.2 (by positivity))
        _ = ((k + 1 : ℕ) : ℝ) / (T : ℝ) * (b : ℝ) := by push_cast; ring

theorem distortedCG_mem_cardPolytope (f : Finset V → ℝ) (c : V → ℝ) (b : ℕ)
    {T : ℕ} (hT : 0 < T) :
    distortedCG f c b T ∈ cardPolytope V b := by
  unfold distortedCG
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  obtain ⟨hb, hs⟩ := distortedCGIter_bounds f c b hT T le_rfl
  refine ⟨fun i ↦ ⟨(hb i).1, by simpa [div_self hTne] using (hb i).2⟩, ?_⟩
  simpa [div_self hTne] using hs

/-- **Distorted Continuous Greedy fractional guarantee**: for `T ≥ 1` and every `O ∈ \mathcal{F}`,
`(1 - 1/e) f(O) + ∑_{i ∈ O} c_i - b^2 M / T ≤ F(y^T) + ∑_i c_i y^T_i`. -/
theorem distortedCG_approx {f : Finset V → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    (hf0 : 0 ≤ f ∅) (c : V → ℝ) {b T : ℕ} (hT : 0 < T) {O : Finset V} (hO : O.card ≤ b) :
    (1 - Real.exp (-1)) * f O + (∑ i ∈ O, c i) -
      (b : ℝ) ^ 2 * maxSingletonGain f / (T : ℝ) ≤
      multilinearExt f (distortedCG f c b T) + ∑ i : V, c i * distortedCG f c b T i := by
  set Δ : ℝ := 1 / (T : ℝ)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hΔ0 : 0 ≤ Δ := by positivity
  have hΔ1 : Δ ≤ 1 := by
    dsimp [Δ]
    rw [div_le_one hTpos]
    exact_mod_cast hT
  let Φ (k : ℕ) : ℝ :=
    (1 - Δ) ^ (T - k) * multilinearExt f (distortedCGIter f c b T k) +
      ∑ i : V, c i * distortedCGIter f c b T k i
  have hstep : ∀ k < T,
      Δ * (1 - Δ) ^ (T - 1 - k) * f O + Δ * (∑ i ∈ O, c i) -
        Δ ^ 2 * (b : ℝ) ^ 2 * maxSingletonGain f ≤ Φ (k + 1) - Φ k := by
    intro k hk
    set y := distortedCGIter f c b T k
    set γ : ℝ := (1 - Δ) ^ (T - 1 - k)
    set z := distortedStepMaximizer f c b y γ
    have hγ0 : 0 ≤ γ := pow_nonneg (sub_nonneg.mpr hΔ1) _
    have hγ1 : γ ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hΔ1) (by linarith)
    have hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1 := fun i ↦ by
      have hb := (distortedCGIter_bounds f c b hT k hk.le).1 i
      refine ⟨hb.1, hb.2.trans ?_⟩
      rw [div_le_one hTpos]
      exact_mod_cast hk.le
    have hzB : z ∈ cardPolytope V b := distortedStepMaximizer_mem f c b y γ
    have hyz : ∀ i, y i + Δ * z i ≤ 1 := fun i ↦ by
      have hb := (distortedCGIter_bounds f c b hT (k + 1) hk).1 i
      have hle : ((k + 1 : ℕ) : ℝ) / (T : ℝ) ≤ 1 := by
        rw [div_le_one hTpos]
        exact_mod_cast hk
      exact hb.2.trans hle
    have hprog := multilinearExt_step_lower_bound hmono hy hzB.1 hΔ0 hΔ1 hyz
    have hmarg_sum_le : ∑ i : V, z i * multilinearMarginal f y i ≤
        (b : ℝ) * maxSingletonGain f := by
      calc ∑ i : V, z i * multilinearMarginal f y i
          ≤ ∑ i : V, z i * maxSingletonGain f := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (multilinearMarginal_le_maxSingletonGain hf hmono hy i)
              (hzB.1 i).1
        _ = (∑ i : V, z i) * maxSingletonGain f := (Finset.sum_mul _ _ _).symm
        _ ≤ (b : ℝ) * maxSingletonGain f :=
            mul_le_mul_of_nonneg_right hzB.2 (maxSingletonGain_nonneg f)
    have hmarg_nonneg : 0 ≤ ∑ i : V, z i * multilinearMarginal f y i :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hzB.1 i).1 (multilinearMarginal_nonneg hmono hy i)
    have hsum_z_nonneg : 0 ≤ ∑ i : V, z i := Finset.sum_nonneg fun i _ ↦ (hzB.1 i).1
    have hquad_loss : (∑ i : V, z i) * (∑ i : V, z i * multilinearMarginal f y i) ≤
        (b : ℝ) ^ 2 * maxSingletonGain f := by
      calc (∑ i : V, z i) * (∑ i : V, z i * multilinearMarginal f y i)
          ≤ (b : ℝ) * ((b : ℝ) * maxSingletonGain f) :=
            mul_le_mul hzB.2 hmarg_sum_le hmarg_nonneg (Nat.cast_nonneg b)
        _ = (b : ℝ) ^ 2 * maxSingletonGain f := by ring
    have hFstep : Δ * (∑ i : V, z i * multilinearMarginal f y i) -
        Δ ^ 2 * (b : ℝ) ^ 2 * maxSingletonGain f ≤
        multilinearExt f (fun i ↦ y i + Δ * z i) - multilinearExt f y := by
      have h1 : Δ * (1 - Δ * ∑ i : V, z i) * (∑ i : V, z i * multilinearMarginal f y i) =
          Δ * (∑ i : V, z i * multilinearMarginal f y i) -
            Δ ^ 2 * ((∑ i : V, z i) * (∑ i : V, z i * multilinearMarginal f y i)) := by ring
      have h2 : Δ ^ 2 * ((∑ i : V, z i) * (∑ i : V, z i * multilinearMarginal f y i)) ≤
          Δ ^ 2 * ((b : ℝ) ^ 2 * maxSingletonGain f) :=
        mul_le_mul_of_nonneg_left hquad_loss (sq_nonneg Δ)
      linarith
    have hγFstep : γ * (multilinearExt f (fun i ↦ y i + Δ * z i) - multilinearExt f y) ≥
        Δ * γ * (∑ i : V, z i * multilinearMarginal f y i) -
          Δ ^ 2 * (b : ℝ) ^ 2 * maxSingletonGain f := by
      have hmul := mul_le_mul_of_nonneg_left hFstep hγ0
      have hloss : γ * (Δ ^ 2 * (b : ℝ) ^ 2 * maxSingletonGain f) ≤
          Δ ^ 2 * (b : ℝ) ^ 2 * maxSingletonGain f := by
        refine mul_le_of_le_one_left ?_ hγ1
        exact mul_nonneg (mul_nonneg (sq_nonneg Δ) (sq_nonneg _)) (maxSingletonGain_nonneg f)
      linarith
    have hpow_eq : (1 - Δ) ^ (T - k) = (1 - Δ) * γ := by
      have hsub : T - k = (T - 1 - k) + 1 := by omega
      rw [hsub, pow_succ']
    have hpow_next : (1 - Δ) ^ (T - (k + 1)) = γ := by
      have hsub : T - (k + 1) = T - 1 - k := by omega
      rw [hsub]
    have hLdiff : (∑ i : V, c i * (y i + Δ * z i)) - (∑ i : V, c i * y i) =
        Δ * ∑ i : V, c i * z i := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hΦdiff : Φ (k + 1) - Φ k =
        Δ * γ * multilinearExt f y +
          γ * (multilinearExt f (fun i ↦ y i + Δ * z i) - multilinearExt f y) +
          Δ * ∑ i : V, c i * z i := by
      have hnext : distortedCGIter f c b T (k + 1) = fun i ↦ y i + Δ * z i := by
        simp only [distortedCGIter, y, z, γ, Δ]
      dsimp only [Φ]
      rw [hpow_next, hpow_eq, hnext]
      linarith [hLdiff]
    have hopt : ∑ i : V, indicatorVec O i * (γ * multilinearMarginal f y i + c i) ≤
        ∑ i : V, z i * (γ * multilinearMarginal f y i + c i) :=
      distortedStepMaximizer_ge f c b y γ (indicatorVec_mem_cardPolytope hO)
    have hind_sum : ∑ i : V, indicatorVec O i * (γ * multilinearMarginal f y i + c i) =
        γ * (∑ i ∈ O, multilinearMarginal f y i) + ∑ i ∈ O, c i := by
      have h1 : ∀ g : V → ℝ, ∑ i : V, indicatorVec O i * g i = ∑ i ∈ O, g i := fun g ↦ by
        have hite : ∑ i : V, indicatorVec O i * g i = ∑ i : V, if i ∈ O then g i else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [indicatorVec_apply]; split_ifs <;> ring
        rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsubmod : f O - multilinearExt f y ≤ ∑ i ∈ O, multilinearMarginal f y i :=
      multilinearExt_submod_upper_finset hf hmono hy O
    have hz_split : ∑ i : V, z i * (γ * multilinearMarginal f y i + c i) =
        γ * (∑ i : V, z i * multilinearMarginal f y i) + ∑ i : V, c i * z i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hcomb : γ * (f O - multilinearExt f y) + ∑ i ∈ O, c i ≤
        γ * (∑ i : V, z i * multilinearMarginal f y i) + ∑ i : V, c i * z i := by
      have h1 : γ * (f O - multilinearExt f y) ≤ γ * (∑ i ∈ O, multilinearMarginal f y i) :=
        mul_le_mul_of_nonneg_left hsubmod hγ0
      linarith [hopt, hind_sum, hz_split]
    have hcombΔ := mul_le_mul_of_nonneg_left hcomb hΔ0
    linarith [hΦdiff, hγFstep, hcombΔ]
  have htel : ∑ k ∈ Finset.range T, (Φ (k + 1) - Φ k) = Φ T - Φ 0 :=
    Finset.sum_range_sub Φ T
  have hsum_step := Finset.sum_le_sum fun k (hk : k ∈ Finset.range T) ↦
    hstep k (Finset.mem_range.mp hk)
  rw [htel] at hsum_step
  have hgeom : ∑ k ∈ Finset.range T, Δ * (1 - Δ) ^ (T - 1 - k) = 1 - (1 - Δ) ^ T := by
    have hrev : ∑ k ∈ Finset.range T, (1 - Δ) ^ (T - 1 - k) =
        ∑ k ∈ Finset.range T, (1 - Δ) ^ k :=
      Finset.sum_range_reflect (fun k ↦ (1 - Δ) ^ k) T
    rw [← Finset.mul_sum, hrev]
    have hgs := geom_sum_mul (1 - Δ) T
    have h1 : (1 - Δ) - 1 = -Δ := by ring
    rw [h1] at hgs
    linarith
  have hgeom_ge : 1 - Real.exp (-1) ≤ 1 - (1 - Δ) ^ T := by
    have h1 : 1 - Δ ≤ Real.exp (-Δ) := by linarith [Real.add_one_le_exp (-Δ)]
    have h2 : (1 - Δ) ^ T ≤ (Real.exp (-Δ)) ^ T := pow_le_pow_left₀ (sub_nonneg.mpr hΔ1) h1 T
    rw [← Real.exp_nat_mul] at h2
    have h3 : (T : ℝ) * (-Δ) = -1 := by dsimp [Δ]; field_simp
    rw [h3] at h2
    linarith
  have hfO_nonneg : 0 ≤ f O := nonneg_of_empty_nonneg_of_monotone hf0 hmono O
  have hLHS : ∑ k ∈ Finset.range T,
      (Δ * (1 - Δ) ^ (T - 1 - k) * f O + Δ * (∑ i ∈ O, c i) -
        Δ ^ 2 * (b : ℝ) ^ 2 * maxSingletonGain f) =
      (1 - (1 - Δ) ^ T) * f O + (∑ i ∈ O, c i) -
        (b : ℝ) ^ 2 * maxSingletonGain f / (T : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hgeom,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp [Δ]
    field_simp
  have hΦ0 : 0 ≤ Φ 0 := by
    simp only [Φ, distortedCGIter, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      multilinearExt_zero]
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hΔ1) _) hf0
  have hΦT : Φ T = multilinearExt f (distortedCG f c b T) +
      ∑ i : V, c i * distortedCG f c b T i := by
    simp [Φ, distortedCG]
  rw [hLHS, hΦT] at hsum_step
  have hmul_ge : (1 - Real.exp (-1)) * f O ≤ (1 - (1 - Δ) ^ T) * f O :=
    mul_le_mul_of_nonneg_right hgeom_ge hfO_nonneg
  linarith

/-- One pipage step maximizing `F(y) + ∑ c_k y_k` on fractional pair `(i, j)`. -/
noncomputable def pipagePairStepLinear (f : Finset V → ℝ) (c : V → ℝ) (y : V → ℝ)
    (i j : V) : V → ℝ :=
  let θ₁ := min (1 - y i) (y j)
  let θ₂ := min (y i) (1 - y j)
  let ya := Function.update (Function.update y i (y i + θ₁)) j (y j - θ₁)
  let yb := Function.update (Function.update y i (y i - θ₂)) j (y j + θ₂)
  by
    classical
    exact if multilinearExt f yb + ∑ k : V, c k * yb k ≤
        multilinearExt f ya + ∑ k : V, c k * ya k then ya else yb

private noncomputable def fracSetSM (y : V → ℝ) : Finset V :=
  by classical exact Finset.univ.filter fun i ↦ 0 < y i ∧ y i < 1

omit [DecidableEq V] in
private theorem mem_fracSetSM {y : V → ℝ} {i : V} : i ∈ fracSetSM y ↔ 0 < y i ∧ y i < 1 := by
  classical simp [fracSetSM]

private noncomputable def pipageReduceLinear (f : Finset V → ℝ) (c : V → ℝ) :
    ℕ → (V → ℝ) → (V → ℝ)
  | 0, y => y
  | fuel + 1, y =>
    by
      classical
      exact if h : ∃ p : V × V, p.1 ∈ fracSetSM y ∧ p.2 ∈ fracSetSM y ∧ p.1 ≠ p.2 then
        let p := Classical.choose h
        pipageReduceLinear f c fuel (pipagePairStepLinear f c y p.1 p.2)
      else y

private theorem pipagePairStepLinear_invariants {f : Finset V → ℝ} (hf : IsSubmodular f)
    (c : V → ℝ) {y : V → ℝ} (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1) {i j : V} (hij : i ≠ j)
    (hi : i ∈ fracSetSM y) (hj : j ∈ fracSetSM y) :
    let y' := pipagePairStepLinear f c y i j
    (∀ k, 0 ≤ y' k ∧ y' k ≤ 1) ∧
    ∑ k : V, y' k = ∑ k : V, y k ∧
    multilinearExt f y + ∑ k : V, c k * y k ≤ multilinearExt f y' + ∑ k : V, c k * y' k ∧
    fracSetSM y' ⊂ fracSetSM y := by
  classical
  dsimp only [pipagePairStepLinear]
  set θ₁ := min (1 - y i) (y j)
  set θ₂ := min (y i) (1 - y j)
  have hθ₁ : 0 ≤ θ₁ := le_min (sub_nonneg.mpr (hy i).2) (hy j).1
  have hθ₂ : 0 ≤ θ₂ := le_min (hy i).1 (sub_nonneg.mpr (hy j).2)
  have hmax := multilinearExt_add_linear_pipage_le_max hf c hy hij hθ₁ hθ₂
  set ya := Function.update (Function.update y i (y i + θ₁)) j (y j - θ₁)
  set yb := Function.update (Function.update y i (y i - θ₂)) j (y j + θ₂)
  have hya_cube : ∀ k, 0 ≤ ya k ∧ ya k ≤ 1 := fun k ↦ by
    by_cases hkj : k = j
    · rw [hkj]; simp only [ya, Function.update_self]; constructor <;>
        linarith [min_le_right (1 - y i) (y j), (hy j).2]
    · by_cases hki : k = i
      · rw [hki]; simp only [ya, Function.update_of_ne hij, Function.update_self]; constructor <;>
          linarith [min_le_left (1 - y i) (y j), (hy i).1]
      · simp only [ya, Function.update_of_ne hkj, Function.update_of_ne hki]; exact hy k
  have hyb_cube : ∀ k, 0 ≤ yb k ∧ yb k ≤ 1 := fun k ↦ by
    by_cases hkj : k = j
    · rw [hkj]; simp only [yb, Function.update_self]; constructor <;>
        linarith [min_le_right (y i) (1 - y j), (hy j).1]
    · by_cases hki : k = i
      · rw [hki]; simp only [yb, Function.update_of_ne hij, Function.update_self]; constructor <;>
          linarith [min_le_left (y i) (1 - y j), (hy i).2]
      · simp only [yb, Function.update_of_ne hkj, Function.update_of_ne hki]; exact hy k
  have hsum_upd : ∀ t : ℝ,
      ∑ k : V, Function.update (Function.update y i (y i + t)) j (y j - t) k = ∑ k : V, y k := by
    intro t
    have hsub : ({i, j} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hnot := (Finset.mem_sdiff.mp hk).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [Function.update_of_ne hnot.2, Function.update_of_ne hnot.1]
    · rw [Finset.sum_pair hij, Finset.sum_pair hij]
      simp only [Function.update_self, Function.update_of_ne hij]
      ring
  split_ifs with h
  · refine ⟨hya_cube, hsum_upd θ₁, hmax.trans (max_le le_rfl h), ?_⟩
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun k hk ↦ ?_, fun hEq ↦ ?_⟩
    · by_cases hki : k = i
      · exact hki ▸ hi
      · by_cases hkj : k = j
        · exact hkj ▸ hj
        · rw [mem_fracSetSM] at hk ⊢
          simpa [ya, Function.update_of_ne hkj, Function.update_of_ne hki] using hk
    · have hi' := mem_fracSetSM.mp (hEq.symm ▸ hi)
      have hj' := mem_fracSetSM.mp (hEq.symm ▸ hj)
      simp only [ya, Function.update_of_ne hij, Function.update_self] at hi' hj'
      rcases le_total (1 - y i) (y j) with hle | hle
      · have hθ : θ₁ = 1 - y i := min_eq_left hle; linarith
      · have hθ : θ₁ = y j := min_eq_right hle; linarith
  · refine ⟨hyb_cube, by simpa [yb, sub_neg_eq_add, ← sub_eq_add_neg] using hsum_upd (-θ₂),
      hmax.trans (max_le (le_of_not_ge h) le_rfl), ?_⟩
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun k hk ↦ ?_, fun hEq ↦ ?_⟩
    · by_cases hki : k = i
      · exact hki ▸ hi
      · by_cases hkj : k = j
        · exact hkj ▸ hj
        · rw [mem_fracSetSM] at hk ⊢
          simpa [yb, Function.update_of_ne hkj, Function.update_of_ne hki] using hk
    · have hi' := mem_fracSetSM.mp (hEq.symm ▸ hi)
      have hj' := mem_fracSetSM.mp (hEq.symm ▸ hj)
      simp only [yb, Function.update_of_ne hij, Function.update_self] at hi' hj'
      rcases le_total (y i) (1 - y j) with hle | hle
      · have hθ : θ₂ = y i := min_eq_left hle; linarith
      · have hθ : θ₂ = 1 - y j := min_eq_right hle; linarith

private theorem pipageReduceLinear_invariants {f : Finset V → ℝ} (hf : IsSubmodular f)
    (c : V → ℝ) :
    ∀ (fuel : ℕ) (y : V → ℝ), (∀ k, 0 ≤ y k ∧ y k ≤ 1) →
      let y' := pipageReduceLinear f c fuel y
      (∀ k, 0 ≤ y' k ∧ y' k ≤ 1) ∧
      ∑ k : V, y' k = ∑ k : V, y k ∧
      multilinearExt f y + ∑ k : V, c k * y k ≤ multilinearExt f y' + ∑ k : V, c k * y' k ∧
      ((fracSetSM y).card ≤ fuel → (fracSetSM y').card ≤ 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro y hy
    dsimp only [pipageReduceLinear]
    exact ⟨hy, rfl, le_rfl, fun hcard ↦ by omega⟩
  | succ fuel ih =>
    intro y hy
    classical
    simp only [pipageReduceLinear]
    split_ifs with h
    · set p := Classical.choose h
      have hp := Classical.choose_spec h
      obtain ⟨hy1, hsum1, hval1, hssub⟩ :=
        pipagePairStepLinear_invariants hf c hy hp.2.2 hp.1 hp.2.1
      obtain ⟨hy2, hsum2, hval2, hcard2⟩ := ih (pipagePairStepLinear f c y p.1 p.2) hy1
      refine ⟨hy2, hsum2.trans hsum1, hval1.trans hval2, fun hfuel ↦ ?_⟩
      have hlt : (fracSetSM (pipagePairStepLinear f c y p.1 p.2)).card < (fracSetSM y).card :=
        Finset.card_lt_card hssub
      exact hcard2 (by omega)
    · refine ⟨hy, rfl, le_rfl, fun _ ↦ ?_⟩
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      exact h ⟨(a, b), ha, hb, hab⟩

/-- Deterministic pipage rounding for `F(y) + ∑ c_k y_k` over the cardinality polytope:
reduces to at most one fractional coordinate and rounds it to `0` or `1` maximizing `f + ℓ`. -/
noncomputable def pipageRoundLinear (f : Finset V → ℝ) (c : V → ℝ) (y : V → ℝ) : Finset V :=
  let y1 := pipageReduceLinear f c (Fintype.card V) y
  let A0 : Finset V := by classical exact Finset.univ.filter fun i ↦ y1 i = 1
  let A1 : Finset V := by classical exact Finset.univ.filter fun i ↦ 0 < y1 i
  by classical exact if f A0 + ∑ i ∈ A0, c i ≤ f A1 + ∑ i ∈ A1, c i then A1 else A0

theorem pipageRoundLinear_spec {f : Finset V → ℝ} (hf : IsSubmodular f) (c : V → ℝ) {b : ℕ}
    {y : V → ℝ} (hyB : y ∈ cardPolytope V b) :
    let A := pipageRoundLinear f c y
    A ∈ feasibleSets V b ∧
      multilinearExt f y + ∑ k : V, c k * y k ≤ f A + ∑ k ∈ A, c k := by
  classical
  obtain ⟨hy1, hsum1, hval1, hcard1⟩ :=
    pipageReduceLinear_invariants hf c (Fintype.card V) y hyB.1
  set y1 := pipageReduceLinear f c (Fintype.card V) y
  set A0 : Finset V := Finset.univ.filter fun i ↦ y1 i = 1
  set A1 : Finset V := Finset.univ.filter fun i ↦ 0 < y1 i
  have htot : ∑ i : V, y1 i ≤ (b : ℝ) := hsum1.le.trans hyB.2
  have hfrac : (fracSetSM y1).card ≤ 1 := hcard1 (Finset.card_le_univ _)
  have hA1_eq : A1 = A0 ∪ fracSetSM y1 := by
    ext i
    simp only [A1, A0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_fracSetSM]
    constructor
    · intro hpos
      rcases eq_or_lt_of_le (hy1 i).2 with h1 | hlt
      · exact Or.inl h1
      · exact Or.inr ⟨hpos, hlt⟩
    · rintro (h1 | ⟨hpos, _⟩) <;> linarith
  have hdisj : Disjoint A0 (fracSetSM y1) := by
    rw [Finset.disjoint_left]
    intro i hi0 hif
    have h1 := (Finset.mem_filter.mp hi0).2
    have h2 := (mem_fracSetSM.mp hif).2
    linarith
  have hsum_split : ∑ i : V, y1 i = (A0.card : ℝ) + ∑ i ∈ fracSetSM y1, y1 i := by
    have hsupp : ∑ i : V, y1 i = ∑ i ∈ A0 ∪ fracSetSM y1, y1 i := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      rw [← hA1_eq] at hi
      have hnot : ¬ (0 < y1 i) := by simpa [A1] using hi
      linarith [(hy1 i).1]
    rw [hsupp, Finset.sum_union hdisj]
    congr 1
    calc ∑ i ∈ A0, y1 i = ∑ _i ∈ A0, (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = (A0.card : ℝ) := by simp
  have hA0_card : A0.card ≤ b := by
    have hfn : 0 ≤ ∑ i ∈ fracSetSM y1, y1 i := Finset.sum_nonneg fun i _ ↦ (hy1 i).1
    have hle : (A0.card : ℝ) ≤ (b : ℝ) := by linarith
    exact_mod_cast hle
  have hA1_card : A1.card ≤ b := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfrac with h0 | h1
    · have hemp : fracSetSM y1 = ∅ := Finset.card_eq_zero.mp h0
      rw [hA1_eq, hemp, Finset.union_empty]
      exact hA0_card
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      rw [hi₀, Finset.sum_singleton] at hsum_split
      have hpos : 0 < y1 i₀ := (mem_fracSetSM.mp (by rw [hi₀]; simp)).1
      have hlt : (A0.card : ℝ) < (b : ℝ) := by linarith
      have hlt_nat : A0.card < b := by exact_mod_cast hlt
      rw [hA1_eq, Finset.card_union_of_disjoint hdisj, hi₀, Finset.card_singleton]
      omega
  have hval_max : multilinearExt f y1 + ∑ k : V, c k * y1 k ≤
      max (f A0 + ∑ k ∈ A0, c k) (f A1 + ∑ k ∈ A1, c k) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfrac with h0 | h1
    · have hemp : fracSetSM y1 = ∅ := Finset.card_eq_zero.mp h0
      have hy1_ind : y1 = indicatorVec A0 := by
        ext i
        rw [indicatorVec_apply]
        by_cases h1i : y1 i = 1
        · simp [A0, h1i]
        · have hnot0 : i ∉ A0 := by simp [A0, h1i]
          have hnotf : i ∉ fracSetSM y1 := by simp [hemp]
          have hlt1 : y1 i < 1 := lt_of_le_of_ne (hy1 i).2 h1i
          have hle0 : y1 i ≤ 0 := by
            by_contra hpos
            exact hnotf (mem_fracSetSM.mpr ⟨lt_of_not_ge hpos, hlt1⟩)
          simp only [hnot0, ↓reduceIte]
          linarith [(hy1 i).1]
      rw [hy1_ind, multilinearExt_indicatorVec]
      have hlin : ∑ k : V, c k * indicatorVec A0 k = ∑ k ∈ A0, c k := by
        have hite : ∑ k : V, c k * indicatorVec A0 k = ∑ k : V, if k ∈ A0 then c k else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [indicatorVec_apply]; split_ifs <;> ring
        rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hlin]
      exact le_max_left _ _
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      have hi₀f : 0 < y1 i₀ ∧ y1 i₀ < 1 := mem_fracSetSM.mp (by rw [hi₀]; simp)
      have hupd0 : Function.update y1 i₀ 0 = indicatorVec A0 := by
        ext i
        by_cases hi : i = i₀
        · subst hi
          have hnot : i ∉ A0 := by simp [A0]; linarith [hi₀f.2]
          simp [indicatorVec_apply, hnot]
        · simp only [Function.update_of_ne hi]
          rw [indicatorVec_apply]
          by_cases h1i : y1 i = 1
          · simp [A0, h1i]
          · have hnot0 : i ∉ A0 := by simp [A0, h1i]
            have hnotf : i ∉ fracSetSM y1 := by rw [hi₀]; simp [hi]
            have hlt1 : y1 i < 1 := lt_of_le_of_ne (hy1 i).2 h1i
            have hle0 : y1 i ≤ 0 := by
              by_contra hpos
              exact hnotf (mem_fracSetSM.mpr ⟨lt_of_not_ge hpos, hlt1⟩)
            simp only [hnot0, ↓reduceIte]
            linarith [(hy1 i).1]
      have hupd1 : Function.update y1 i₀ 1 = indicatorVec A1 := by
        ext i
        by_cases hi : i = i₀
        · subst hi
          have hmem : i ∈ A1 := by simp [A1, hi₀f.1]
          simp [indicatorVec_apply, hmem]
        · simp only [Function.update_of_ne hi]
          rw [indicatorVec_apply]
          by_cases h1i : y1 i = 1
          · have hmem : i ∈ A1 := by simp [A1, h1i]
            simp [hmem, h1i]
          · have hnotf : i ∉ fracSetSM y1 := by rw [hi₀]; simp [hi]
            have hlt1 : y1 i < 1 := lt_of_le_of_ne (hy1 i).2 h1i
            have hle0 : y1 i ≤ 0 := by
              by_contra hpos
              exact hnotf (mem_fracSetSM.mpr ⟨lt_of_not_ge hpos, hlt1⟩)
            have h0i : y1 i = 0 := by linarith [(hy1 i).1]
            have hnot1 : i ∉ A1 := by simp [A1, h0i]
            simp [hnot1, h0i]
      have hFaff := multilinearExt_eq_affine_coord f y1 i₀
      rw [hupd1, hupd0, multilinearExt_indicatorVec, multilinearExt_indicatorVec] at hFaff
      have hLaff : ∑ k : V, c k * y1 k =
          y1 i₀ * (∑ k ∈ A1, c k) + (1 - y1 i₀) * (∑ k ∈ A0, c k) := by
        have hlin : ∀ (S : Finset V), ∑ k : V, c k * indicatorVec S k = ∑ k ∈ S, c k := fun S ↦ by
          have hite : ∑ k : V, c k * indicatorVec S k = ∑ k : V, if k ∈ S then c k else 0 :=
            Finset.sum_congr rfl fun k _ ↦ by rw [indicatorVec_apply]; split_ifs <;> ring
          rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
        rw [← hlin A1, ← hlin A0, ← hupd1, ← hupd0, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = i₀
        · subst hk; simp only [Function.update_self]; ring
        · simp only [Function.update_of_ne hk]; ring
      rw [hFaff, hLaff]
      have h1 := mul_le_mul_of_nonneg_left (le_max_right (f A0 + ∑ k ∈ A0, c k)
        (f A1 + ∑ k ∈ A1, c k)) hi₀f.1.le
      have h2 := mul_le_mul_of_nonneg_left (le_max_left (f A0 + ∑ k ∈ A0, c k)
        (f A1 + ∑ k ∈ A1, c k)) (sub_nonneg.mpr hi₀f.2.le)
      linarith
  dsimp only [pipageRoundLinear]
  split_ifs with h
  · exact ⟨mem_feasibleSets.mpr hA1_card, hval1.trans (hval_max.trans (max_le h le_rfl))⟩
  · exact ⟨mem_feasibleSets.mpr hA0_card,
      hval1.trans (hval_max.trans (max_le le_rfl (le_of_not_ge h)))⟩

/-- **Explicit `T`-step `(1 - 1/e)`-approximation algorithm for `SubMax(z, u, b)`**
(**Definition 2**, `main.tex:395-407`): runs `T` steps of Distorted Continuous Greedy followed
by deterministic Pipage Rounding. -/
noncomputable def subMaxApprox [Fintype ι] (f : Finset V → ℝ) (groups : ι → Finset V)
    (z u : ι → ℝ) (b T : ℕ) : Finset V :=
  pipageRoundLinear f (subMaxWeights groups z u) (distortedCG f (subMaxWeights groups z u) b T)

theorem subMaxApprox_mem_feasibleSets [Fintype ι] {f : Finset V → ℝ} (hf : IsSubmodular f)
    (groups : ι → Finset V) (z u : ι → ℝ) {b T : ℕ} (hT : 0 < T) :
    subMaxApprox f groups z u b T ∈ feasibleSets V b :=
  (pipageRoundLinear_spec hf (subMaxWeights groups z u)
    (distortedCG_mem_cardPolytope f _ b hT)).1

/-- **Approximation guarantee for `subMaxApprox`** (`main.tex:406`): for every `S ∈ \mathcal{F}`
and every `T ≥ 1`,
`(1 - 1/e) f(S) + ∑_t |S ∩ V_t| (z_t - u_t) - b^2 M / T ≤ f(A) + ∑_t |A ∩ V_t| (z_t - u_t)`. -/
theorem subMaxApprox_guarantee [Fintype ι] {f : Finset V → ℝ} (hf : IsSubmodular f)
    (hmono : Monotone f) (hf0 : 0 ≤ f ∅) (groups : ι → Finset V) (z u : ι → ℝ)
    {b T : ℕ} (hT : 0 < T) {S : Finset V} (hS : S ∈ feasibleSets V b) :
    (1 - Real.exp (-1)) * f S + ∑ t : ι, ((S ∩ groups t).card : ℝ) * (z t - u t) -
      (b : ℝ) ^ 2 * maxSingletonGain f / (T : ℝ) ≤
      subMaxObjective f groups z u (subMaxApprox f groups z u b T) := by
  let c := subMaxWeights groups z u
  have h1 := distortedCG_approx hf hmono hf0 c hT (mem_feasibleSets.mp hS)
  have h2 := (pipageRoundLinear_spec hf c (distortedCG_mem_cardPolytope f c b hT)).2
  have hmodS : ∑ t : ι, ((S ∩ groups t).card : ℝ) * (z t - u t) = ∑ i ∈ S, c i := by
    have h := subMaxObjective_eq_add_modular f groups z u S
    rw [subMaxObjective_eq] at h
    linarith
  rw [hmodS, subMaxObjective_eq_add_modular]
  exact h1.trans h2

end SubMaxAlgorithm

/-! ## Weak Duality, Dual Scaling, and Strong LP Duality (Section 4) -/

section LPDuality

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- **Weak LP duality between P.0 and Dual of P.0** (`main.tex:378-381`):
every primal-feasible `x` and dual-feasible `(z, u, w)` satisfy
`\sum_{S ∈ \mathcal{F}} x_S f(S) ≤ \sum_t (\beta_t u_t - \alpha_t z_t) + w`. -/
theorem weak_duality_p0 {f : Finset V → ℝ} {groups : ι → Finset V} {α β : ι → ℝ} {b : ℕ}
    {x : Finset V → ℝ} (hx : IsFeasibleP0 groups α β b x)
    {z u : ι → ℝ} {w : ℝ} (hd : IsFeasibleDualP0 f groups b z u w) :
    p0Objective f b x ≤ dualP0Objective α β z u w := by
  rw [p0Objective_eq_sum, dualP0Objective_eq]
  have hstep1 : ∑ S ∈ feasibleSets V b, x S * f S ≤
      ∑ S ∈ feasibleSets V b, x S * (w - ∑ t : ι, ((S ∩ groups t).card : ℝ) * (z t - u t)) := by
    refine Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left ?_ (hx.nonneg S hS)
    have h := hd.dual_ineq S hS
    rw [subMaxObjective_eq] at h
    linarith
  have hrearr :
      ∑ S ∈ feasibleSets V b, x S * (w - ∑ t : ι, ((S ∩ groups t).card : ℝ) * (z t - u t)) =
        (∑ S ∈ feasibleSets V b, x S) * w +
        ∑ t : ι, (expectedGroupCount (groups t) b x * u t -
          expectedGroupCount (groups t) b x * z t) := by
    have hsplit : ∑ S ∈ feasibleSets V b,
        x S * (w - ∑ t : ι, ((S ∩ groups t).card : ℝ) * (z t - u t)) =
        (∑ S ∈ feasibleSets V b, x S) * w -
        ∑ t : ι, ∑ S ∈ feasibleSets V b,
          x S * (((S ∩ groups t).card : ℝ) * (z t - u t)) := by
      have hstep : ∑ S ∈ feasibleSets V b,
          x S * (w - ∑ t : ι, ((S ∩ groups t).card : ℝ) * (z t - u t)) =
          ∑ S ∈ feasibleSets V b,
            (x S * w - x S * ∑ t : ι, ((S ∩ groups t).card : ℝ) * (z t - u t)) :=
        Finset.sum_congr rfl fun S _ ↦ mul_sub (x S) w _
      rw [hstep, Finset.sum_sub_distrib, ← Finset.sum_mul]
      congr 1
      have hmul : ∀ S ∈ feasibleSets V b,
          x S * ∑ t : ι, ((S ∩ groups t).card : ℝ) * (z t - u t) =
            ∑ t : ι, x S * (((S ∩ groups t).card : ℝ) * (z t - u t)) :=
        fun S _ ↦ Finset.mul_sum _ _ _
      rw [Finset.sum_congr rfl hmul, Finset.sum_comm]
    rw [hsplit]
    have hneg : -(∑ t : ι, ∑ S ∈ feasibleSets V b,
        x S * (((S ∩ groups t).card : ℝ) * (z t - u t))) =
        ∑ t : ι, (expectedGroupCount (groups t) b x * u t -
          expectedGroupCount (groups t) b x * z t) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [expectedGroupCount_eq_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S _ ↦ by ring
    linarith
  have hsum_t : ∑ t : ι, (expectedGroupCount (groups t) b x * u t -
      expectedGroupCount (groups t) b x * z t) ≤ ∑ t : ι, (β t * u t - α t * z t) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_right (hx.group_upper t) (hd.u_nonneg t)
    have h2 := mul_le_mul_of_nonneg_right (hx.group_lower t) (hd.z_nonneg t)
    linarith
  have hw : (∑ S ∈ feasibleSets V b, x S) * w ≤ w := by
    simpa using mul_le_mul_of_nonneg_right hx.sum_le_one hd.w_nonneg
  linarith

/-- **Dual scaling bound (`main.tex:432-450`)**: if `(z, u, w) ≥ 0` satisfies
`\sum_t (\beta_t u_t - \alpha_t z_t) + w ≤ L` (Eq. (9)), `SubMax(z, u, A) ≤ w` (Eq. (10)),
and `A` is a `(1 - 1/e)`-approximate solution of `SubMax` up to additive error `δ₀ ≥ 0`, then
`(z/μ, u/μ, (w + δ₀)/μ)` is dual-feasible and `(1 - 1/e) * p0Objective f b x ≤ L + δ₀` for every
feasible `x` of **P.0**. -/
theorem dual_scaling_of_subMax_oracle {f : Finset V → ℝ} {groups : ι → Finset V} {α β : ι → ℝ}
    {b : ℕ} {z u : ι → ℝ} {w L δ₀ : ℝ} {A : Finset V}
    (hz : ∀ t, 0 ≤ z t) (hu : ∀ t, 0 ≤ u t) (hw : 0 ≤ w) (hδ₀ : 0 ≤ δ₀)
    (hobj : dualP0Objective α β z u w ≤ L)
    (hsep : subMaxObjective f groups z u A ≤ w)
    (horacle : ∀ S ∈ feasibleSets V b,
      (1 - Real.exp (-1)) * f S + ∑ t : ι, ((S ∩ groups t).card : ℝ) * (z t - u t) - δ₀ ≤
        subMaxObjective f groups z u A) :
    let μ : ℝ := 1 - Real.exp (-1)
    IsFeasibleDualP0 f groups b (fun t ↦ z t / μ) (fun t ↦ u t / μ) ((w + δ₀) / μ) ∧
      ∀ x, IsFeasibleP0 groups α β b x → μ * p0Objective f b x ≤ L + δ₀ := by
  set μ : ℝ := 1 - Real.exp (-1)
  have hμ_pos : 0 < μ := by
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hdual : IsFeasibleDualP0 f groups b (fun t ↦ z t / μ) (fun t ↦ u t / μ) ((w + δ₀) / μ) := by
    refine ⟨fun t ↦ div_nonneg (hz t) hμ_pos.le, fun t ↦ div_nonneg (hu t) hμ_pos.le,
      div_nonneg (add_nonneg hw hδ₀) hμ_pos.le, fun S hS ↦ ?_⟩
    rw [subMaxObjective_eq]
    have h1 := (horacle S hS).trans hsep
    have h2 : μ * f S + ∑ t : ι, ((S ∩ groups t).card : ℝ) * (z t - u t) ≤ w + δ₀ := by linarith
    have hdiv := div_le_div_of_nonneg_right h2 hμ_pos.le
    have hlhs : (μ * f S + ∑ t : ι, ((S ∩ groups t).card : ℝ) * (z t - u t)) / μ =
        f S + ∑ t : ι, ((S ∩ groups t).card : ℝ) * (z t / μ - u t / μ) := by
      rw [add_div, mul_div_cancel_left₀ _ hμ_pos.ne', div_eq_mul_inv, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rwa [hlhs] at hdiv
  refine ⟨hdual, fun x hx ↦ ?_⟩
  have hwd := weak_duality_p0 hx hdual
  have hobj_scaled : dualP0Objective α β (fun t ↦ z t / μ) (fun t ↦ u t / μ) ((w + δ₀) / μ) =
      (dualP0Objective α β z u w + δ₀) / μ := by
    rw [dualP0Objective_eq, dualP0Objective_eq]
    have hsum : ∑ t : ι, (β t * (u t / μ) - α t * (z t / μ)) =
        (∑ t : ι, (β t * u t - α t * z t)) / μ := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hsum]
    ring
  rw [hobj_scaled] at hwd
  have hmul := mul_le_mul_of_nonneg_left hwd hμ_pos.le
  rw [mul_div_cancel₀ _ hμ_pos.ne'] at hmul
  linarith

/-- Constraint-index type `Fin m ⊕ Fin m ⊕ Unit` for the `2|ι| + 1` rows of **P.0** / variables
of **Dual of P.0**. -/
abbrev DualIdx (ι : Type*) := ι ⊕ ι ⊕ Unit

omit [Fintype V] [DecidableEq V] in
theorem card_dualIdx : Fintype.card (DualIdx ι) = 2 * Fintype.card ι + 1 := by
  simp only [DualIdx, Fintype.card_sum, Fintype.card_unique]
  omega

/-- The constraint matrix `A` of **Poly-sized P.0** restricted to a finite subfamily `F'`. -/
def polyP0Matrix (groups : ι → Finset V) (F' : Finset (Finset V)) :
    Matrix (DualIdx ι) F' ℝ :=
  Matrix.of fun r S ↦ match r with
    | Sum.inl t => -(((S.1 ∩ groups t).card : ℝ))
    | Sum.inr (Sum.inl t) => ((S.1 ∩ groups t).card : ℝ)
    | Sum.inr (Sum.inr ()) => 1

/-- The right-hand side vector `b_rhs` of **Poly-sized P.0**. -/
def polyP0Rhs (α β : ι → ℝ) : DualIdx ι → ℝ := fun r ↦
  match r with
  | Sum.inl t => -α t
  | Sum.inr (Sum.inl t) => β t
  | Sum.inr (Sum.inr ()) => 1

omit [Fintype V] [DecidableEq V] [Fintype ι] in
theorem polyP0Rhs_inl (α β : ι → ℝ) (t : ι) : polyP0Rhs α β (Sum.inl t) = -α t := by rfl

omit [Fintype V] [DecidableEq V] [Fintype ι] in
theorem polyP0Rhs_inr_inl (α β : ι → ℝ) (t : ι) :
    polyP0Rhs α β (Sum.inr (Sum.inl t)) = β t := by rfl

omit [Fintype V] [DecidableEq V] [Fintype ι] in
theorem polyP0Rhs_inr_inr (α β : ι → ℝ) : polyP0Rhs α β (Sum.inr (Sum.inr ())) = 1 := by rfl

/-- Objective vector `c_S = f(S)` on `S ∈ F'`. -/
def polyP0ObjVec (f : Finset V → ℝ) (F' : Finset (Finset V)) : F' → ℝ :=
  fun S ↦ f S.1

private theorem dualVec_dot_rhs (α β : ι → ℝ) (y : DualIdx ι → ℝ) :
    y ⬝ᵥ polyP0Rhs α β =
      dualP0Objective α β (fun t ↦ y (Sum.inl t)) (fun t ↦ y (Sum.inr (Sum.inl t)))
        (y (Sum.inr (Sum.inr ()))) := by
  rw [dualP0Objective_eq, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_unique, polyP0Rhs, mul_one, mul_neg, Finset.sum_sub_distrib]
  have h1 : ∑ t : ι, -(y (Sum.inl t) * α t) = -∑ t : ι, α t * y (Sum.inl t) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  have h2 : ∑ t : ι, y (Sum.inr (Sum.inl t)) * β t = ∑ t : ι, β t * y (Sum.inr (Sum.inl t)) :=
    Finset.sum_congr rfl fun t _ ↦ by ring
  rw [h1, h2]
  ring

omit [Fintype V] in
private theorem dualVec_vecMul_le_iff (f : Finset V → ℝ) (groups : ι → Finset V)
    (F' : Finset (Finset V)) (y : DualIdx ι → ℝ) :
    polyP0ObjVec f F' ≤ y ᵥ* polyP0Matrix groups F' ↔
      ∀ S ∈ F', subMaxObjective f groups
        (fun t ↦ y (Sum.inl t)) (fun t ↦ y (Sum.inr (Sum.inl t))) S ≤
        y (Sum.inr (Sum.inr ())) := by
  constructor
  · intro h S hS
    have hS' := h ⟨S, hS⟩
    rw [subMaxObjective_eq]
    simp only [polyP0ObjVec, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_unique, polyP0Matrix, Matrix.of_apply, mul_one] at hS'
    have hsum : ∑ t : ι, ((S ∩ groups t).card : ℝ) *
        (y (Sum.inl t) - y (Sum.inr (Sum.inl t))) =
        -(∑ t : ι, y (Sum.inl t) * -((S ∩ groups t).card : ℝ) +
          ∑ t : ι, y (Sum.inr (Sum.inl t)) * ((S ∩ groups t).card : ℝ)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    linarith
  · intro h ⟨S, hS⟩
    have hS' := h S hS
    rw [subMaxObjective_eq] at hS'
    simp only [polyP0ObjVec, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_unique, polyP0Matrix, Matrix.of_apply, mul_one]
    have hsum : ∑ t : ι, ((S ∩ groups t).card : ℝ) *
        (y (Sum.inl t) - y (Sum.inr (Sum.inl t))) =
        -(∑ t : ι, y (Sum.inl t) * -((S ∩ groups t).card : ℝ) +
          ∑ t : ι, y (Sum.inr (Sum.inl t)) * ((S ∩ groups t).card : ℝ)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    linarith

omit [Fintype ι] in
private theorem nonneg_dualVec_iff (y : DualIdx ι → ℝ) :
    0 ≤ y ↔ (∀ t, 0 ≤ y (Sum.inl t)) ∧ (∀ t, 0 ≤ y (Sum.inr (Sum.inl t))) ∧
      0 ≤ y (Sum.inr (Sum.inr ())) := by
  constructor
  · intro hy
    exact ⟨fun t ↦ hy (Sum.inl t), fun t ↦ hy (Sum.inr (Sum.inl t)), hy (Sum.inr (Sum.inr ()))⟩
  · rintro ⟨h1, h2, h3⟩ (t | t | ⟨⟩)
    · exact h1 t
    · exact h2 t
    · exact h3

omit [Fintype V] [Fintype ι] in
private theorem primal_feasible_of_mulVec_le {groups : ι → Finset V} {α β : ι → ℝ}
    {F' : Finset (Finset V)} {x : F' → ℝ}
    (hx0 : 0 ≤ x) (hAx : polyP0Matrix groups F' *ᵥ x ≤ polyP0Rhs α β) :
    IsFeasiblePolyP0 groups α β F' (fun S ↦ if h : S ∈ F' then x ⟨S, h⟩ else 0) := by
  have hsum_eq : ∀ g : Finset V → ℝ,
      ∑ S ∈ F', (if h : S ∈ F' then x ⟨S, h⟩ else 0) * g S =
        ∑ S : F', x S * g S.1 := fun g ↦ by
    rw [← Finset.sum_attach F']
    refine Finset.sum_congr rfl fun S _ ↦ by simp
  have hsum_x : ∑ S ∈ F', (if h : S ∈ F' then x ⟨S, h⟩ else 0) = ∑ S : F', x S := by
    rw [← Finset.sum_attach F']
    refine Finset.sum_congr rfl fun S _ ↦ by simp
  have hrow1 : ∑ S : F', x S ≤ 1 := by
    have h := hAx (Sum.inr (Sum.inr ()))
    simpa [polyP0Matrix, polyP0Rhs, Matrix.mulVec, dotProduct] using h
  refine ⟨fun S hS ↦ by simp only [hS, ↓reduceDIte]; exact hx0 ⟨S, hS⟩, fun S hS ↦ ?_,
    fun S hS ↦ by simp [hS], by rwa [hsum_x], fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [hS, ↓reduceDIte]
    have hle : x ⟨S, hS⟩ ≤ ∑ T : F', x T :=
      Finset.single_le_sum (fun T _ ↦ hx0 T) (Finset.mem_univ (⟨S, hS⟩ : F'))
    exact hle.trans hrow1
  · rw [hsum_eq]
    have h := hAx (Sum.inl t)
    simp only [polyP0Matrix, polyP0Rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
      Finset.sum_neg_distrib, neg_le_neg_iff] at h
    simpa [mul_comm] using h
  · rw [hsum_eq]
    have h := hAx (Sum.inr (Sum.inl t))
    simp only [polyP0Matrix, polyP0Rhs, Matrix.mulVec, dotProduct, Matrix.of_apply] at h
    simpa [mul_comm] using h

omit [Fintype V] in
/-- **Strong LP Duality for Poly-sized Dual/Primal of P.0 (`main.tex:473-490`)**:
if `f ≥ 0` and every feasible solution of **Poly-sized Dual of P.0** on `F'` has objective value
at least `L`, then **Poly-sized P.0** on `F'` is feasible and attains an objective value `≥ L`. -/
theorem polyP0_feasible_and_ge_of_polyDual_lb {f : Finset V → ℝ} (hf0 : ∀ S, 0 ≤ f S)
    {groups : ι → Finset V} {α β : ι → ℝ} (F' : Finset (Finset V)) {L : ℝ}
    (hdual_lb : ∀ z u : ι → ℝ, ∀ w : ℝ,
      IsFeasiblePolyDualP0 f groups F' z u w → L ≤ dualP0Objective α β z u w) :
    ∃ x : Finset V → ℝ, IsFeasiblePolyP0 groups α β F' x ∧ L ≤ ∑ S ∈ F', x S * f S := by
  let A := polyP0Matrix groups F'
  let bRhs := polyP0Rhs α β
  let cVec := polyP0ObjVec f F'
  -- Step 1: Dual is always feasible via `(0, 0, ∑_{S ∈ F'} f S)`.
  let w0 : ℝ := ∑ S ∈ F', f S
  have hw0 : 0 ≤ w0 := Finset.sum_nonneg fun S _ ↦ hf0 S
  let y0 : DualIdx ι → ℝ := fun r ↦ match r with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr ()) => w0
  have hy0_feas : 0 ≤ y0 ∧ cVec ≤ y0 ᵥ* A := by
    refine ⟨(nonneg_dualVec_iff y0).mpr ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, hw0⟩,
      (dualVec_vecMul_le_iff f groups F' y0).mpr fun S hS ↦ ?_⟩
    rw [subMaxObjective_eq]
    simp only [y0, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
    exact Finset.single_le_sum (fun T _ ↦ hf0 T) hS
  -- Step 2: Dual is bounded below by `L`, so Farkas' lemma implies the primal is feasible.
  have hD_lb : ∀ y : DualIdx ι → ℝ, 0 ≤ y → cVec ≤ y ᵥ* A → L ≤ y ⬝ᵥ bRhs := by
    intro y hy hcy
    rw [dualVec_dot_rhs]
    obtain ⟨hz, hu, hw⟩ := (nonneg_dualVec_iff y).mp hy
    exact hdual_lb _ _ _ ⟨hz, hu, hw, (dualVec_vecMul_le_iff f groups F' y).mp hcy⟩
  have hP_feas : ∃ x : F' → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ bRhs := by
    by_contra hno
    -- Stack `[-I; A] *ᵥ x ≤ [0; bRhs]` and apply `Matrix.not_exists_mulVec_le_iff`.
    let M : Matrix (F' ⊕ DualIdx ι) F' ℝ := Matrix.of fun r j ↦ match r with
      | Sum.inl i => -(1 : Matrix F' F' ℝ) i j
      | Sum.inr r' => A r' j
    let rhs : F' ⊕ DualIdx ι → ℝ := Sum.elim (0 : F' → ℝ) bRhs
    have hnoM : ¬ ∃ x : F' → ℝ, M *ᵥ x ≤ rhs := by
      rintro ⟨x, hx⟩
      refine hno ⟨x, fun i ↦ ?_, fun r ↦ ?_⟩
      · have hi := hx (Sum.inl i)
        simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl,
          Pi.zero_apply, Matrix.one_apply, neg_mul, Finset.sum_neg_distrib,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
        change 0 ≤ x i
        linarith
      · have hr := hx (Sum.inr r)
        simpa only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr] using hr
    obtain ⟨q, hq0, hqM, hq_neg⟩ := (Matrix.not_exists_mulVec_le_iff M rhs).mp hnoM
    let yDir : DualIdx ι → ℝ := fun r ↦ q (Sum.inr r)
    have hyDir0 : 0 ≤ yDir := fun r ↦ hq0 (Sum.inr r)
    have hyDirA : 0 ≤ yDir ᵥ* A := by
      intro j
      have hj := congrFun hqM j
      rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type] at hj
      simp only [M, Matrix.of_apply, Matrix.one_apply, mul_neg, mul_ite, mul_one, mul_zero,
        Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Pi.zero_apply] at hj
      have hqj : 0 ≤ q (Sum.inl j) := hq0 (Sum.inl j)
      change 0 ≤ ∑ r : DualIdx ι, q (Sum.inr r) * A r j
      linarith
    have hyDir_neg : yDir ⬝ᵥ bRhs < 0 := by
      rw [dotProduct, Fintype.sum_sum_type] at hq_neg
      simp only [rhs, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_add] at hq_neg
      exact hq_neg
    -- Ray `y0 + t • yDir` drives the dual objective below `L`, contradiction.
    let t : ℝ := max 0 ((y0 ⬝ᵥ bRhs - L + 1) / (-(yDir ⬝ᵥ bRhs)))
    have ht0 : 0 ≤ t := le_max_left _ _
    let yRay : DualIdx ι → ℝ := y0 + t • yDir
    have hyRay0 : 0 ≤ yRay := fun r ↦ add_nonneg (hy0_feas.1 r) (mul_nonneg ht0 (hyDir0 r))
    have hyRayA : cVec ≤ yRay ᵥ* A := by
      intro j
      have hlin : (yRay ᵥ* A) j = (y0 ᵥ* A) j + t * (yDir ᵥ* A) j := by
        simp only [yRay, Matrix.vecMul, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin]
      linarith [hy0_feas.2 j, mul_nonneg ht0 (hyDirA j)]
    have hray_val : yRay ⬝ᵥ bRhs = y0 ⬝ᵥ bRhs + t * (yDir ⬝ᵥ bRhs) := by
      simp only [yRay, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlt_L : yRay ⬝ᵥ bRhs < L := by
      rw [hray_val]
      have hpos : 0 < -(yDir ⬝ᵥ bRhs) := by linarith
      have ht_ge : (y0 ⬝ᵥ bRhs - L + 1) / (-(yDir ⬝ᵥ bRhs)) ≤ t := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_right ht_ge hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at hmul
      linarith
    linarith [hD_lb yRay hyRay0 hyRayA]
  -- Step 3: Strong LP duality via `CslibFrontier` gives primal optimality equal to dual optimum.
  obtain ⟨v, ⟨⟨x, ⟨hx0, hAx⟩, hxv⟩, _⟩, ⟨⟨yOpt, ⟨hyOpt0, hyOptA⟩, hyv⟩, _⟩⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A bRhs cVec hP_feas ⟨y0, hy0_feas⟩
  dsimp only at hxv hyv
  have hLv : L ≤ v := hyv ▸ hD_lb yOpt hyOpt0 hyOptA
  refine ⟨fun S ↦ if h : S ∈ F' then x ⟨S, h⟩ else 0,
    primal_feasible_of_mulVec_le hx0 hAx, ?_⟩
  have hobj_eq : ∑ S ∈ F', (if h : S ∈ F' then x ⟨S, h⟩ else 0) * f S = cVec ⬝ᵥ x := by
    rw [← Finset.sum_attach F', dotProduct]
    refine Finset.sum_congr rfl fun S _ ↦ by simp [cVec, polyP0ObjVec, mul_comm]
  rw [hobj_eq, hxv]
  exact hLv

/-- **Strong LP duality between P.0 and Dual of P.0** (`main.tex:451`):
whenever `f ≥ 0` and **P.0** is feasible with optimal solution `x*`, there exists a dual-feasible
`(z*, u*, w*)` achieving `dualP0Objective α β z* u* w* = p0Objective f b x*`. -/
theorem strong_duality_p0 {f : Finset V → ℝ} (hf0 : ∀ S, 0 ≤ f S) {groups : ι → Finset V}
    {α β : ι → ℝ} {b : ℕ} {xStar : Finset V → ℝ} (hx : IsOptimalP0 f groups α β b xStar) :
    ∃ z u : ι → ℝ, ∃ w : ℝ,
      IsFeasibleDualP0 f groups b z u w ∧
        dualP0Objective α β z u w = p0Objective f b xStar := by
  let F := feasibleSets V b
  let A := polyP0Matrix groups F
  let bRhs := polyP0Rhs α β
  let cVec := polyP0ObjVec f F
  let xF : F → ℝ := fun S ↦ xStar S.1
  have hxF_feas : 0 ≤ xF ∧ A *ᵥ xF ≤ bRhs := by
    refine ⟨fun S ↦ hx.feasible.nonneg S.1 S.2, fun r ↦ ?_⟩
    cases r with
    | inl t =>
      have h := hx.feasible.group_lower t
      rw [expectedGroupCount_eq_sum, ← Finset.sum_attach F] at h
      simp only [A, bRhs, polyP0Matrix, polyP0Rhs, Matrix.mulVec, dotProduct, Matrix.of_apply,
        neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      simpa [xF, mul_comm] using h
    | inr r' =>
      cases r' with
      | inl t =>
        have h := hx.feasible.group_upper t
        rw [expectedGroupCount_eq_sum, ← Finset.sum_attach F] at h
        simp only [A, bRhs, polyP0Matrix, polyP0Rhs, Matrix.mulVec, dotProduct, Matrix.of_apply]
        simpa [xF, mul_comm] using h
      | inr u =>
        cases u
        have h := hx.feasible.sum_le_one
        rw [← Finset.sum_attach F] at h
        simpa [A, bRhs, polyP0Matrix, polyP0Rhs, Matrix.mulVec, dotProduct, xF] using h
  let w0 : ℝ := ∑ S ∈ F, f S
  let y0 : DualIdx ι → ℝ := fun r ↦ match r with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr ()) => w0
  have hy0_feas : 0 ≤ y0 ∧ cVec ≤ y0 ᵥ* A := by
    refine ⟨(nonneg_dualVec_iff y0).mpr ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl,
        Finset.sum_nonneg fun S _ ↦ hf0 S⟩,
      (dualVec_vecMul_le_iff f groups F y0).mpr fun S hS ↦ ?_⟩
    rw [subMaxObjective_eq]
    simp only [y0, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
    exact Finset.single_le_sum (fun T _ ↦ hf0 T) hS
  obtain ⟨v, ⟨⟨xOpt, ⟨hxOpt0, hAxOpt⟩, hxOptv⟩, hPmax⟩,
      ⟨⟨yOpt, ⟨hyOpt0, hyOptA⟩, hyOptv⟩, _⟩⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A bRhs cVec ⟨xF, hxF_feas⟩ ⟨y0, hy0_feas⟩
  dsimp only at hxOptv hyOptv
  obtain ⟨hz, hu, hw⟩ := (nonneg_dualVec_iff yOpt).mp hyOpt0
  have hdOpt : IsFeasibleDualP0 f groups b
      (fun t ↦ yOpt (Sum.inl t)) (fun t ↦ yOpt (Sum.inr (Sum.inl t)))
      (yOpt (Sum.inr (Sum.inr ()))) :=
    ⟨hz, hu, hw, (dualVec_vecMul_le_iff f groups F yOpt).mp hyOptA⟩
  refine ⟨_, _, _, hdOpt, ?_⟩
  have hle : p0Objective f b xStar ≤ dualP0Objective α β (fun t ↦ yOpt (Sum.inl t))
      (fun t ↦ yOpt (Sum.inr (Sum.inl t))) (yOpt (Sum.inr (Sum.inr ()))) :=
    weak_duality_p0 hx.feasible hdOpt
  have hge : dualP0Objective α β (fun t ↦ yOpt (Sum.inl t))
      (fun t ↦ yOpt (Sum.inr (Sum.inl t))) (yOpt (Sum.inr (Sum.inr ()))) ≤
      p0Objective f b xStar := by
    rw [← dualVec_dot_rhs, hyOptv, ← hxOptv]
    have hfeas_ext := (primal_feasible_of_mulVec_le hxOpt0 hAxOpt).toFeasibleP0 Finset.Subset.rfl
    have hobj_ext : p0Objective f b (fun S ↦ if h : S ∈ F then xOpt ⟨S, h⟩ else 0) =
        cVec ⬝ᵥ xOpt := by
      rw [p0Objective_eq_sum, ← Finset.sum_attach F, dotProduct]
      refine Finset.sum_congr rfl fun S _ ↦ by simp [cVec, polyP0ObjVec, mul_comm]
    rw [← hobj_ext]
    exact hx.ge_of_feasible _ hfeas_ext
  exact le_antisymm hge hle

end LPDuality

end Papers.arxiv_2304_04700
