module

/- Source paper attribution (adapted work):
   Adapted from: Anas Mifrani, "A Counterexample and a Corrective to the Vector Extension of the
   Bellman Equations of a Markov Decision Process", arXiv:2306.16937 (2023-06-29),
   https://arxiv.org/abs/2306.16937. Copyright © 2023 Anas Mifrani, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied.
-/

public import Papers.arxiv_2306_16937.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact

/-!
# Sufficiency of Property `(P)`, Short Horizons, Scalar Reduction, and Determinism

This module formalizes sufficiency criteria for White's vector Bellman equations from Sections 1,
2 (scalar `m = 1` reduction), 3, and 4 of Mifrani (arXiv:2306.16937):

- **Compactness and existence of Pareto-efficient returns (Lemma 1)**: continuity of
  `π ↦ M.markovExpectedReward π t s` on the compact Markovian policy space `M.MarkovPolicy`,
  compactness of `M.markovReturnSet t s`, and domination by elements of
  `Order.maximalElements (M.markovReturnSet t s)`.
- **Vector inequality monotonicity (Lemma 2)**: componentwise preservation under nonnegative
  weighted finite sums and vector translation.
- **Sufficiency of Property `(P)` (Proposition 1)**: if `M.HasPropertyP`, then
  `M.whiteSet t s = Order.maximalElements (M.markovReturnSet t s)` for all epochs `t` and states
  `s`.
- **Short horizons `N = 2, 3` (Proposition 2 and Corollary 1)**: unconditional validity of `(P)` and
  White's equations when `N = 2` or `N = 3`, together with a concrete counterexample showing why the
  literal transposed equality `e(U_t(s)) = V_t(s)` written in Corollary 1 of the preprint fails
  when `V_t(s)` contains dominated returns.
- **Scalar reduction `m = 1` (Eqs. (11)–(15))**: classical scalar Bellman value function `uScalar`,
  existence of maximizing Markovian policy `scalarOptimalPolicy` and one-step deviating policy
  `scalarPolicyAt`, singleton characterization `M.whiteSet t s = {fun _ ↦ M.uScalar t s}`, and
  validity of `(P)` and White's equations when `m = 1`.
- **Deterministic dynamics (Theorem 1 and Corollary 2)**: validity of `(P)` and White's equations
  for every deterministic finite-horizon MDP (`M.IsDeterministic`) and arbitrary `N ≥ 2`.

## Main declarations

- `ProbabilityTheory.VectorMDP.continuous_markovExpectedReward`,
  `ProbabilityTheory.VectorMDP.markovReturnSet_isCompact`,
  `ProbabilityTheory.VectorMDP.exists_le_mem_maximalElements_markovReturnSet`.
- `ProbabilityTheory.VectorMDP.sum_smul_le_sum_smul`,
  `ProbabilityTheory.VectorMDP.vec_add_le_add_left`.
- `ProbabilityTheory.VectorMDP.whiteSet_eq_maximalElements_markovReturnSet_of_hasPropertyP`,
  `ProbabilityTheory.VectorMDP.isWhiteSolution_maximalElements_markovReturnSet_of_hasPropertyP`.
- `ProbabilityTheory.VectorMDP.hasPropertyP_of_horizon_le_three`,
  `ProbabilityTheory.VectorMDP.whiteSet_eq_maximalElements_markovReturnSet_of_horizon_le_three`,
  `ProbabilityTheory.VectorMDP.corollary1MDP`,
  `ProbabilityTheory.VectorMDP.corollary1_literal_counterexample`.
- `ProbabilityTheory.VectorMDP.uScalar`, `ProbabilityTheory.VectorMDP.scalarOptimalPolicy`,
  `ProbabilityTheory.VectorMDP.scalarPolicyAt`,
  `ProbabilityTheory.VectorMDP.whiteSet_eq_singleton_uScalar`,
  `ProbabilityTheory.VectorMDP.hasPropertyP_of_dim_one`,
  `ProbabilityTheory.VectorMDP.whiteSet_eq_maximalElements_markovReturnSet_of_dim_one`.
- `ProbabilityTheory.VectorMDP.IsDeterministic.hasPropertyP`,
  `ProbabilityTheory.VectorMDP.IsDeterministic.whiteSet_eq_maximalElements_markovReturnSet`.

## Source correspondence

- `main.tex` (Sections 1, 2, 3, and 4):
  - Lemma 1: `VectorMDP.exists_le_mem_maximalElements_markovReturnSet`.
  - Lemma 2: `VectorMDP.sum_smul_le_sum_smul`, `VectorMDP.vec_add_le_add_left`.
  - Proposition 1: `VectorMDP.whiteSet_eq_maximalElements_markovReturnSet_of_hasPropertyP`,
    `VectorMDP.isWhiteSolution_maximalElements_markovReturnSet_of_hasPropertyP`.
  - Proposition 2: `VectorMDP.hasPropertyP_of_horizon_le_three`.
  - Corollary 1 (repaired and literal disproof):
    `VectorMDP.whiteSet_eq_maximalElements_markovReturnSet_of_horizon_le_three`,
    `VectorMDP.corollary1MDP`, `VectorMDP.corollary1_literal_counterexample`.
  - Section 1 & Section 2 Eqs. (11)–(15) (`m = 1`): `VectorMDP.uScalar`,
    `VectorMDP.scalarOptimalPolicy`, `VectorMDP.markovExpectedReward_scalarOptimalPolicy`,
    `VectorMDP.scalarPolicyAt`, `VectorMDP.markovExpectedReward_scalarPolicyAt`,
    `VectorMDP.whiteSet_eq_singleton_uScalar`, `VectorMDP.hasPropertyP_of_dim_one`,
    `VectorMDP.whiteSet_eq_maximalElements_markovReturnSet_of_dim_one`.
  - Theorem 1: `VectorMDP.IsDeterministic.hasPropertyP`.
  - Corollary 2: `VectorMDP.IsDeterministic.whiteSet_eq_maximalElements_markovReturnSet`.

## Formalization Notes

- Corollary 1 (`main.tex` line 205) writes `e(U_t(s)) = V_t(s)` rather than `U_t(s) = e(V_t(s))`;
  we prove the corrected equality `whiteSet_eq_maximalElements_markovReturnSet_of_horizon_le_three`
  and construct `corollary1_literal_counterexample` refuting the literal equation.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Topology

namespace ProbabilityTheory

namespace VectorMDP

section SectionThree

variable {S A : Type*} {m N : ℕ} [Fintype S] [TopologicalSpace A]
variable (M : VectorMDP S A m N)

private lemma continuous_markovExpectedReward_aux :
    ∀ (r t₀ : ℕ) (ht₀ : t₀ < N), N - 1 - t₀ = r → ∀ s : S,
      Continuous (fun π : M.MarkovPolicy ↦ M.markovExpectedReward π ⟨t₀, ht₀⟩ s)
  | 0, t₀, ht₀, htr, s => by
    have hteq : t₀ = N - 1 := by omega
    subst hteq
    have heq : (⟨N - 1, ht₀⟩ : Fin N) = M.lastEpoch := rfl
    simp_rw [heq, M.markovExpectedReward_lastEpoch]
    exact continuous_const
  | r + 1, t₀, ht₀, htr, s => by
    have ht1 : t₀ < N - 1 := by omega
    let t' : Fin (N - 1) := ⟨t₀, ht1⟩
    have heq : (⟨t₀, ht₀⟩ : Fin N) = M.epochCast t' := rfl
    simp_rw [heq, M.markovExpectedReward_step _ t' s]
    have hact : Continuous (fun π : M.MarkovPolicy ↦ π t' s) :=
      (continuous_apply s).comp (continuous_apply t')
    have hrew : Continuous (fun a : M.availAction s ↦ M.reward t' s a.1) :=
      (M.reward_continuous t' s).domRestrict
    have htr_cont : ∀ j : S, Continuous (fun a : M.availAction s ↦ M.transition t' s a.1 j) :=
      fun j ↦ (M.transition_continuous t' s j).domRestrict
    have hrec : ∀ j : S,
        Continuous (fun π : M.MarkovPolicy ↦ M.markovExpectedReward π (M.succEpoch t') j) :=
      fun j ↦ continuous_markovExpectedReward_aux r (t₀ + 1) (by omega) (by omega) j
    exact (hrew.comp hact).add
      (continuous_finsetSum _ fun j _ ↦ ((htr_cont j).comp hact).smul (hrec j))

/-- Continuity of the Markovian expected total reward `π ↦ M.markovExpectedReward π t s` in the
product topology on `M.MarkovPolicy`. -/
theorem continuous_markovExpectedReward (t : Fin N) (s : S) :
    Continuous (fun π : M.MarkovPolicy ↦ M.markovExpectedReward π t s) :=
  M.continuous_markovExpectedReward_aux (N - 1 - t.val) t.val t.isLt rfl s

/-- Compactness of the set `V_t(s)` of Markovian policy returns. -/
theorem markovReturnSet_isCompact (t : Fin N) (s : S) :
    IsCompact (M.markovReturnSet t s) := by
  rw [M.markovReturnSet_def t s]
  exact isCompact_range (M.continuous_markovExpectedReward t s)

/-- Every Markovian policy return `u ∈ M.markovReturnSet t s` is dominated by a Pareto-efficient
element `v ∈ Order.maximalElements (M.markovReturnSet t s)`. -/
theorem exists_le_mem_maximalElements_markovReturnSet {t : Fin N} {s : S} {u : Fin m → ℝ}
    (hu : u ∈ M.markovReturnSet t s) :
    ∃ v ∈ Order.maximalElements (M.markovReturnSet t s), u ≤ v :=
  Order.exists_mem_maximalElements_of_isCompact_orderClosed (M.markovReturnSet_isCompact t s) u hu

/-- Nonnegative weighted sums preserve componentwise vector inequalities in `ℝ^m`. -/
theorem sum_smul_le_sum_smul {ι : Type*} (s : Finset ι) {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    {x y : ι → Fin m → ℝ} (hxy : ∀ i ∈ s, y i ≤ x i) :
    ∑ i ∈ s, p i • y i ≤ ∑ i ∈ s, p i • x i :=
  Finset.sum_le_sum fun i hi ↦ smul_le_smul_of_nonneg_left (hxy i hi) (hp i hi)

/-- Left vector addition preserves componentwise inequalities in `ℝ^m`. -/
theorem vec_add_le_add_left (z : Fin m → ℝ) {x y : Fin m → ℝ} (hxy : y ≤ x) :
    z + y ≤ z + x :=
  add_le_add_right hxy z

private lemma markovReturnSet_lastEpoch_eq (s : S) :
    M.markovReturnSet M.lastEpoch s = {M.terminalReward s} := by
  ext v
  rw [M.mem_markovReturnSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨π, rfl⟩
    exact M.markovExpectedReward_lastEpoch π s
  · rintro rfl
    let π₀ : M.MarkovPolicy := fun _ j ↦ Classical.arbitrary (M.availAction j)
    exact ⟨π₀, M.markovExpectedReward_lastEpoch π₀ s⟩

private lemma whiteSet_eq_maximalElements_markovReturnSet_aux (hP : M.HasPropertyP) :
    ∀ (r t₀ : ℕ) (ht₀ : t₀ < N), N - 1 - t₀ = r → ∀ s : S,
      M.whiteSet ⟨t₀, ht₀⟩ s = Order.maximalElements (M.markovReturnSet ⟨t₀, ht₀⟩ s)
  | 0, t₀, ht₀, htr, s => by
    have hteq : t₀ = N - 1 := by omega
    subst hteq
    have heq : (⟨N - 1, ht₀⟩ : Fin N) = M.lastEpoch := rfl
    rw [heq, M.whiteSet_lastEpoch s, M.markovReturnSet_lastEpoch_eq s]
    ext v
    simp only [Set.mem_singleton_iff, Order.mem_maximalElements_iff]
    exact ⟨fun h ↦ ⟨h, fun _ hy _ ↦ hy.trans h.symm⟩, fun h ↦ h.1⟩
  | r + 1, t₀, ht₀, htr, s => by
    have ht1 : t₀ < N - 1 := by omega
    let t' : Fin (N - 1) := ⟨t₀, ht1⟩
    have heq : (⟨t₀, ht₀⟩ : Fin N) = M.epochCast t' := rfl
    have hIH : ∀ j : S, M.whiteSet (M.succEpoch t') j =
        Order.maximalElements (M.markovReturnSet (M.succEpoch t') j) :=
      fun j ↦ whiteSet_eq_maximalElements_markovReturnSet_aux hP r (t₀ + 1)
        (by omega) (by omega) j
    have hP_t : M.whitePreSet t' s ⊆ M.markovReturnSet (M.epochCast t') s :=
      M.hasPropertyP_iff.mp hP t' s
    have hsub₁ : Order.maximalElements (M.markovReturnSet (M.epochCast t') s) ⊆
        M.whiteSet (M.epochCast t') s := by
      intro v hv
      obtain ⟨hvV, hvMax⟩ := Order.mem_maximalElements_iff.mp hv
      obtain ⟨π, rfl⟩ := M.mem_markovReturnSet_iff.mp hvV
      have hdom : ∀ j : S, ∃ wj ∈ Order.maximalElements (M.markovReturnSet (M.succEpoch t') j),
          M.markovExpectedReward π (M.succEpoch t') j ≤ wj :=
        fun j ↦ M.exists_le_mem_maximalElements_markovReturnSet ⟨π, rfl⟩
      choose w hw_mem hw_le using hdom
      let wTot : Fin m → ℝ :=
        M.reward t' s (π t' s).1 + ∑ j : S, M.transition t' s (π t' s).1 j • w j
      have hw_white : ∀ j : S, w j ∈ M.whiteSet (M.succEpoch t') j := fun j ↦ by
        rw [hIH j]; exact hw_mem j
      have hwTot_pre : wTot ∈ M.whitePreSet t' s :=
        M.mem_whitePreSet_iff.mpr ⟨π t' s, w, hw_white, rfl⟩
      have hle : M.markovExpectedReward π (M.epochCast t') s ≤ wTot := by
        rw [M.markovExpectedReward_step π t' s]
        exact vec_add_le_add_left _ (sum_smul_le_sum_smul Finset.univ
          (fun j _ ↦ M.transition_nonneg t' s (π t' s).1 j (π t' s).2) fun j _ ↦ hw_le j)
      have hwTot_eq : wTot = M.markovExpectedReward π (M.epochCast t') s :=
        hvMax wTot (hP_t hwTot_pre) hle
      have hv_pre : M.markovExpectedReward π (M.epochCast t') s ∈ M.whitePreSet t' s := by
        rw [← hwTot_eq]; exact hwTot_pre
      rw [M.whiteSet_epochCast t' s, Order.mem_maximalElements_iff]
      exact ⟨hv_pre, fun y hy hle_y ↦ hvMax y (hP_t hy) hle_y⟩
    have hsub₂ : M.whiteSet (M.epochCast t') s ⊆
        Order.maximalElements (M.markovReturnSet (M.epochCast t') s) := by
      intro u hu
      rw [M.whiteSet_epochCast t' s, Order.mem_maximalElements_iff] at hu
      rw [Order.mem_maximalElements_iff]
      refine ⟨hP_t hu.1, fun y hy huy ↦ ?_⟩
      obtain ⟨v, hv_max, hyv⟩ := M.exists_le_mem_maximalElements_markovReturnSet hy
      have hv_pre : v ∈ M.whitePreSet t' s :=
        M.whiteSet_subset_whitePreSet t' s (hsub₁ hv_max)
      have hvu : v = u := hu.2 v hv_pre (huy.trans hyv)
      exact le_antisymm (hyv.trans hvu.le) huy
    rw [heq]
    exact Set.Subset.antisymm hsub₂ hsub₁

/-- Under backup feasibility `M.HasPropertyP`, `M.whiteSet t s` equals the Pareto-efficient set
`Order.maximalElements (M.markovReturnSet t s)` for all epochs `t` and states `s`. -/
theorem whiteSet_eq_maximalElements_markovReturnSet_of_hasPropertyP (hP : M.HasPropertyP)
    (t : Fin N) (s : S) :
    M.whiteSet t s = Order.maximalElements (M.markovReturnSet t s) :=
  M.whiteSet_eq_maximalElements_markovReturnSet_aux hP (N - 1 - t.val) t.val t.isLt rfl s

/-- Under `M.HasPropertyP`, the Pareto-efficient sets `(t, s) ↦ e(V_t(s))` solve White's
equations. -/
theorem isWhiteSolution_maximalElements_markovReturnSet_of_hasPropertyP (hP : M.HasPropertyP) :
    M.IsWhiteSolution (fun t s ↦ Order.maximalElements (M.markovReturnSet t s)) := by
  have heq : (fun t s ↦ Order.maximalElements (M.markovReturnSet t s)) = M.whiteSet := by
    funext t s
    exact (M.whiteSet_eq_maximalElements_markovReturnSet_of_hasPropertyP hP t s).symm
  rw [heq]
  exact M.isWhiteSolution_whiteSet

/-- Ambient action underlying single-pair policy modification `replaceActionAt`. -/
def replaceActionAtVal (πBase : M.MarkovPolicy) (t : Fin (N - 1)) (s : S)
    (a : M.availAction s) (k : Fin (N - 1)) (j : S) : A := by
  classical exact if k = t ∧ j = s then a.1 else (πBase k j).1

/-- Definitional unfolding of `VectorMDP.replaceActionAtVal`. -/
lemma replaceActionAtVal_def (πBase : M.MarkovPolicy) (t : Fin (N - 1)) (s : S)
    (a : M.availAction s) (k : Fin (N - 1)) (j : S) :
    M.replaceActionAtVal πBase t s a k j =
      (by classical exact if k = t ∧ j = s then a.1 else (πBase k j).1) := rfl

/-- Proof that `replaceActionAtVal` remains inside `M.avail j`. -/
lemma replaceActionAtVal_mem (πBase : M.MarkovPolicy) (t : Fin (N - 1)) (s : S)
    (a : M.availAction s) (k : Fin (N - 1)) (j : S) :
    M.replaceActionAtVal πBase t s a k j ∈ M.avail j := by
  classical
  dsimp only [replaceActionAtVal]
  split_ifs with h
  · exact h.2 ▸ a.2
  · exact (πBase k j).2

/-- Markovian policy agreeing with `πBase` everywhere except prescribing `a` at `(t, s)`. -/
def replaceActionAt (πBase : M.MarkovPolicy) (t : Fin (N - 1)) (s : S)
    (a : M.availAction s) : M.MarkovPolicy :=
  fun k j ↦ ⟨M.replaceActionAtVal πBase t s a k j, M.replaceActionAtVal_mem πBase t s a k j⟩

/-- Definitional unfolding of `VectorMDP.replaceActionAt`. -/
lemma replaceActionAt_def (πBase : M.MarkovPolicy) (t : Fin (N - 1)) (s : S)
    (a : M.availAction s) :
    M.replaceActionAt πBase t s a =
      fun k j ↦ ⟨M.replaceActionAtVal πBase t s a k j,
        M.replaceActionAtVal_mem πBase t s a k j⟩ := rfl

/-- At `(t, s)`, `M.replaceActionAt πBase t s a` selects `a`. -/
@[simp]
lemma replaceActionAt_self (πBase : M.MarkovPolicy) (t : Fin (N - 1)) (s : S)
    (a : M.availAction s) :
    M.replaceActionAt πBase t s a t s = a := by
  classical
  apply Subtype.ext
  change M.replaceActionAtVal πBase t s a t s = a.1
  simp [replaceActionAtVal]

/-- At any epoch `k ≥ t + 1`, `M.replaceActionAt πBase t s a` agrees with `πBase`. -/
lemma replaceActionAt_of_gt (πBase : M.MarkovPolicy) (t : Fin (N - 1)) (s : S)
    (a : M.availAction s) {k : Fin (N - 1)} (hk : t.val + 1 ≤ k.val) (j : S) :
    M.replaceActionAt πBase t s a k j = πBase k j := by
  classical
  apply Subtype.ext
  change M.replaceActionAtVal πBase t s a k j = (πBase k j).1
  have hne : k ≠ t := fun h ↦ by
    have hv := congrArg Fin.val h
    omega
  simp [replaceActionAtVal, hne]

private lemma whitePreSet_subset_markovReturnSet_of_succ_eq_lastEpoch
    {t : Fin (N - 1)} (ht : M.succEpoch t = M.lastEpoch) (s : S) :
    M.whitePreSet t s ⊆ M.markovReturnSet (M.epochCast t) s := by
  intro w hw
  obtain ⟨a, v, hv, rfl⟩ := M.mem_whitePreSet_iff.mp hw
  let π₀ : M.MarkovPolicy := fun _ j ↦ Classical.arbitrary (M.availAction j)
  let π : M.MarkovPolicy := M.replaceActionAt π₀ t s a
  refine M.mem_markovReturnSet_iff.mpr ⟨π, ?_⟩
  rw [M.markovExpectedReward_step π t s,
    show π t s = a from M.replaceActionAt_self π₀ t s a]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hvj : v j = M.terminalReward j := by
    have hmem := hv j
    rw [ht, M.whiteSet_lastEpoch j, Set.mem_singleton_iff] at hmem
    exact hmem
  rw [hvj, ht, M.markovExpectedReward_lastEpoch π j]

/-- Markovian backup feasibility (`M.HasPropertyP`) holds unconditionally when `N = 2` or
`N = 3`. -/
theorem hasPropertyP_of_horizon_le_three (hN : N = 2 ∨ N = 3) : M.HasPropertyP := by
  rw [M.hasPropertyP_iff]
  intro t s
  rcases hN with rfl | rfl
  · have ht : M.succEpoch t = M.lastEpoch := by
      apply Fin.ext
      have ht_lt := t.isLt
      change t.val + 1 = 2 - 1
      omega
    exact M.whitePreSet_subset_markovReturnSet_of_succ_eq_lastEpoch ht s
  · have ht_lt := t.isLt
    by_cases h1 : t.val = 1
    · have ht : M.succEpoch t = M.lastEpoch := by
        apply Fin.ext
        change t.val + 1 = 3 - 1
        omega
      exact M.whitePreSet_subset_markovReturnSet_of_succ_eq_lastEpoch ht s
    · have ht0 : t.val = 0 := by omega
      let t1 : Fin (3 - 1) := ⟨1, by omega⟩
      have hsucc : M.succEpoch t = M.epochCast t1 := by
        apply Fin.ext
        change t.val + 1 = 1
        omega
      intro w hw
      obtain ⟨a, v, hv, rfl⟩ := M.mem_whitePreSet_iff.mp hw
      have ht1_last : M.succEpoch t1 = M.lastEpoch := rfl
      have hv_ret : ∀ j : S, ∃ πj : M.MarkovPolicy,
          M.markovExpectedReward πj (M.epochCast t1) j = v j := fun j ↦ by
        have hvj := hv j
        rw [hsucc] at hvj
        exact M.mem_markovReturnSet_iff.mp
          (M.whitePreSet_subset_markovReturnSet_of_succ_eq_lastEpoch ht1_last j
            (M.whiteSet_subset_whitePreSet t1 j hvj))
      choose πs hπs using hv_ret
      let πBase : M.MarkovPolicy := fun k j ↦ (πs j) k j
      let π : M.MarkovPolicy := M.replaceActionAt πBase t s a
      refine M.mem_markovReturnSet_iff.mpr ⟨π, ?_⟩
      rw [M.markovExpectedReward_step π t s,
        show π t s = a from M.replaceActionAt_self πBase t s a]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsucc_val : M.markovExpectedReward π (M.succEpoch t) j = v j := by
        rw [hsucc, M.markovExpectedReward_step π t1 j, ← hπs j,
          M.markovExpectedReward_step (πs j) t1 j]
        have hπ1 : π t1 j = (πs j) t1 j := by
          have hk : t.val + 1 ≤ t1.val := by change t.val + 1 ≤ 1; omega
          exact M.replaceActionAt_of_gt πBase t s a hk j
        rw [hπ1]
        simp_rw [ht1_last, M.markovExpectedReward_lastEpoch]
      rw [hsucc_val]

/-- When `N = 2` or `N = 3`, White's equations yield `M.whiteSet t s = e(M.markovReturnSet t s)`
for all epochs `t` and states `s`. -/
theorem whiteSet_eq_maximalElements_markovReturnSet_of_horizon_le_three (hN : N = 2 ∨ N = 3)
    (t : Fin N) (s : S) :
    M.whiteSet t s = Order.maximalElements (M.markovReturnSet t s) :=
  M.whiteSet_eq_maximalElements_markovReturnSet_of_hasPropertyP
    (M.hasPropertyP_of_horizon_le_three hN) t s

end SectionThree

section CorollaryOneErratum

/-- Concrete 1-state, 2-action, horizon-`2`, scalar (`m = 1`) MDP witnessing that the transposed
equality `e(M.whiteSet t s) = M.markovReturnSet t s` fails when dominated returns are present. -/
def corollary1MDP : VectorMDP Unit (Fin 2) 1 2 where
  horizon_ge := le_rfl
  state_nonempty := ⟨()⟩
  avail _ := Set.univ
  avail_compact _ := isCompact_univ
  avail_nonempty _ := Set.univ_nonempty
  reward _ _ a := if a = 0 then ![0] else ![1]
  reward_continuous _ _ := continuous_of_discreteTopology.continuousOn
  terminalReward _ := ![0]
  transition _ _ _ _ := 1
  transition_nonneg _ _ _ _ _ := zero_le_one
  transition_sum_one _ _ _ _ := by simp
  transition_continuous _ _ _ := continuous_of_discreteTopology.continuousOn

/-- Separation witness for `corollary1MDP`: `![0] ∈ M.markovReturnSet 0 ()`, whereas
`Order.maximalElements (M.whiteSet 0 ()) = {![1]}`. -/
theorem corollary1_literal_counterexample :
    Order.maximalElements (corollary1MDP.whiteSet 0 ()) ≠
      corollary1MDP.markovReturnSet 0 () := by
  intro heq
  let π₀ : corollary1MDP.MarkovPolicy := fun _ _ ↦ ⟨0, Set.mem_univ _⟩
  have hmem0 : (![(0 : ℝ)] : Fin 1 → ℝ) ∈ corollary1MDP.markovReturnSet 0 () := by
    refine corollary1MDP.mem_markovReturnSet_iff.mpr ⟨π₀, ?_⟩
    have h0 : (0 : Fin 2) = corollary1MDP.epochCast ⟨0, by omega⟩ := rfl
    have hsucc : corollary1MDP.succEpoch ⟨0, by omega⟩ = corollary1MDP.lastEpoch := rfl
    rw [h0, corollary1MDP.markovExpectedReward_step π₀ ⟨0, by omega⟩ (), hsucc]
    simp_rw [corollary1MDP.markovExpectedReward_lastEpoch π₀]
    ext i
    rw [Fin.eq_zero i]
    simp [corollary1MDP, π₀]
  rw [← heq] at hmem0
  have hwhite0 : (![(0 : ℝ)] : Fin 1 → ℝ) ∈ corollary1MDP.whiteSet 0 () := hmem0.1
  have h0 : (0 : Fin 2) = corollary1MDP.epochCast ⟨0, by omega⟩ := rfl
  rw [h0, corollary1MDP.whiteSet_epochCast ⟨0, by omega⟩ (),
    Order.mem_maximalElements_iff] at hwhite0
  have hmem1 : (![(1 : ℝ)] : Fin 1 → ℝ) ∈ corollary1MDP.whitePreSet ⟨0, by omega⟩ () := by
    rw [corollary1MDP.mem_whitePreSet_iff]
    refine ⟨⟨1, Set.mem_univ _⟩, fun _ ↦ ![0], fun j ↦ ?_, ?_⟩
    · rw [corollary1MDP.whiteSet_lastEpoch j]
      simp [corollary1MDP]
    · ext i
      fin_cases i
      dsimp only
      simp [corollary1MDP]
  have hle : (![(0 : ℝ)] : Fin 1 → ℝ) ≤ ![1] := fun i ↦ by
    fin_cases i
    norm_num
  have h01 := hwhite0.2 ![1] hmem1 hle
  have hval := congrFun h01 0
  norm_num at hval

end CorollaryOneErratum

section ScalarReduction

variable {S A : Type*} {N : ℕ} [Fintype S] [TopologicalSpace A]
variable (M : VectorMDP S A 1 N)

/-- Auxiliary backward-recursive solver for the scalar (`m = 1`) Bellman equations in remaining
steps `r`. -/
def uScalarAux : ℕ → ℕ → S → ℝ
  | 0, _, s => M.terminalReward s 0
  | r + 1, t, s =>
    if ht : t < N - 1 then
      sSup (Set.range fun a : M.availAction s ↦
        M.reward ⟨t, ht⟩ s a.1 0 + ∑ j : S, M.transition ⟨t, ht⟩ s a.1 j * uScalarAux r (t + 1) j)
    else M.terminalReward s 0

/-- Scalar Bellman optimal value function `u_t(s)` when `m = 1`. -/
def uScalar (t : Fin N) (s : S) : ℝ :=
  M.uScalarAux (N - 1 - t.val) t.val s

/-- Definitional unfolding of `VectorMDP.uScalar`. -/
lemma uScalar_def (t : Fin N) (s : S) :
    M.uScalar t s = M.uScalarAux (N - 1 - t.val) t.val s := rfl

/-- Terminal boundary condition for `VectorMDP.uScalar` at `M.lastEpoch`. -/
@[simp]
lemma uScalar_lastEpoch (s : S) :
    M.uScalar M.lastEpoch s = M.terminalReward s 0 := by
  simp [uScalar, uScalarAux]

/-- Bellman optimality recursion for `VectorMDP.uScalar` at decision epoch `t`. -/
lemma uScalar_epochCast (t : Fin (N - 1)) (s : S) :
    M.uScalar (M.epochCast t) s = sSup (Set.range fun a : M.availAction s ↦
      M.reward t s a.1 0 + ∑ j : S, M.transition t s a.1 j * M.uScalar (M.succEpoch t) j) := by
  have htr : N - 1 - t.val = (N - 1 - (t.val + 1)) + 1 := by have := t.isLt; omega
  change M.uScalarAux (N - 1 - t.val) t.val s = _
  rw [htr, uScalarAux]
  simp only [t.isLt, ↓reduceDIte]
  rfl

/-- Existence of a maximizing available action for the scalar Bellman operator at `(t, s)`. -/
theorem exists_isMax_scalarBellman (t : Fin (N - 1)) (s : S) :
    ∃ aStar : M.availAction s, ∀ a : M.availAction s,
      M.reward t s a.1 0 + ∑ j : S, M.transition t s a.1 j * M.uScalar (M.succEpoch t) j ≤
        M.reward t s aStar.1 0 +
          ∑ j : S, M.transition t s aStar.1 j * M.uScalar (M.succEpoch t) j := by
  let f : M.availAction s → ℝ := fun a ↦
    M.reward t s a.1 0 + ∑ j : S, M.transition t s a.1 j * M.uScalar (M.succEpoch t) j
  have hrew : Continuous (fun a : M.availAction s ↦ M.reward t s a.1 0) :=
    (continuous_apply 0).comp (M.reward_continuous t s).domRestrict
  have htr : ∀ j : S, Continuous (fun a : M.availAction s ↦ M.transition t s a.1 j) :=
    fun j ↦ (M.transition_continuous t s j).domRestrict
  have hf : Continuous f := hrew.add
    (continuous_finsetSum _ fun j _ ↦ (htr j).mul continuous_const)
  obtain ⟨aStar, _, haStar⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  exact ⟨aStar, fun a ↦ haStar (Set.mem_univ a)⟩

/-- Chosen maximizing action `d_t^*(s)` for the scalar Bellman equation. -/
def scalarOptimalAction (t : Fin (N - 1)) (s : S) : M.availAction s :=
  Classical.choose (M.exists_isMax_scalarBellman t s)

/-- Definitional unfolding of `VectorMDP.scalarOptimalAction`. -/
lemma scalarOptimalAction_def (t : Fin (N - 1)) (s : S) :
    M.scalarOptimalAction t s = Classical.choose (M.exists_isMax_scalarBellman t s) := rfl

/-- Defining optimality inequality for `VectorMDP.scalarOptimalAction`. -/
lemma scalarOptimalAction_spec (t : Fin (N - 1)) (s : S) (a : M.availAction s) :
    M.reward t s a.1 0 + ∑ j : S, M.transition t s a.1 j * M.uScalar (M.succEpoch t) j ≤
      M.reward t s (M.scalarOptimalAction t s).1 0 +
        ∑ j : S, M.transition t s (M.scalarOptimalAction t s).1 j *
          M.uScalar (M.succEpoch t) j :=
  Classical.choose_spec (M.exists_isMax_scalarBellman t s) a

/-- Evaluation of `VectorMDP.uScalar` via `VectorMDP.scalarOptimalAction`. -/
lemma uScalar_epochCast_eq_action (t : Fin (N - 1)) (s : S) :
    M.uScalar (M.epochCast t) s =
      M.reward t s (M.scalarOptimalAction t s).1 0 +
        ∑ j : S, M.transition t s (M.scalarOptimalAction t s).1 j *
          M.uScalar (M.succEpoch t) j := by
  rw [M.uScalar_epochCast t s]
  let f : M.availAction s → ℝ := fun a ↦
    M.reward t s a.1 0 + ∑ j : S, M.transition t s a.1 j * M.uScalar (M.succEpoch t) j
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty f) ?_
    rintro _ ⟨a, rfl⟩
    exact M.scalarOptimalAction_spec t s a
  · refine le_csSup ⟨f (M.scalarOptimalAction t s), ?_⟩ ⟨M.scalarOptimalAction t s, rfl⟩
    rintro _ ⟨a, rfl⟩
    exact M.scalarOptimalAction_spec t s a

/-- Optimal Markovian policy `π^*` constructed from `scalarOptimalAction`. -/
def scalarOptimalPolicy : M.MarkovPolicy :=
  fun t s ↦ M.scalarOptimalAction t s

/-- Definitional unfolding of `VectorMDP.scalarOptimalPolicy`. -/
lemma scalarOptimalPolicy_def :
    M.scalarOptimalPolicy = fun t s ↦ M.scalarOptimalAction t s := rfl

private lemma markovExpectedReward_scalarOptimalPolicy_aux :
    ∀ (r t₀ : ℕ) (ht₀ : t₀ < N), N - 1 - t₀ = r → ∀ s : S,
      M.markovExpectedReward M.scalarOptimalPolicy ⟨t₀, ht₀⟩ s 0 = M.uScalar ⟨t₀, ht₀⟩ s
  | 0, t₀, ht₀, htr, s => by
    have hteq : t₀ = N - 1 := by omega
    subst hteq
    have heq : (⟨N - 1, ht₀⟩ : Fin N) = M.lastEpoch := rfl
    rw [heq, M.markovExpectedReward_lastEpoch, M.uScalar_lastEpoch]
  | r + 1, t₀, ht₀, htr, s => by
    have ht1 : t₀ < N - 1 := by omega
    let t' : Fin (N - 1) := ⟨t₀, ht1⟩
    have heq : (⟨t₀, ht₀⟩ : Fin N) = M.epochCast t' := rfl
    have hsucc : M.succEpoch t' = ⟨t₀ + 1, by omega⟩ := rfl
    rw [heq, M.markovExpectedReward_step M.scalarOptimalPolicy t' s, Pi.add_apply,
      Finset.sum_apply]
    simp_rw [Pi.smul_apply, smul_eq_mul, hsucc,
      markovExpectedReward_scalarOptimalPolicy_aux r (t₀ + 1) (by omega) (by omega)]
    change M.reward t' s (M.scalarOptimalAction t' s).1 0 +
        ∑ j : S, M.transition t' s (M.scalarOptimalAction t' s).1 j *
          M.uScalar (M.succEpoch t') j = _
    exact (M.uScalar_epochCast_eq_action t' s).symm

/-- For `m = 1`, `M.scalarOptimalPolicy` achieves the scalar Bellman value `M.uScalar t s`. -/
theorem markovExpectedReward_scalarOptimalPolicy (t : Fin N) (s : S) :
    M.markovExpectedReward M.scalarOptimalPolicy t s 0 = M.uScalar t s :=
  M.markovExpectedReward_scalarOptimalPolicy_aux (N - 1 - t.val) t.val t.isLt rfl s

/-- One-step deviating policy `π(s, a, t)`: takes action `a` in state `s` at epoch `t` and follows
`scalarOptimalPolicy` at all other state-epoch pairs. -/
def scalarPolicyAt (s : S) (a : M.availAction s) (t : Fin (N - 1)) : M.MarkovPolicy :=
  M.replaceActionAt M.scalarOptimalPolicy t s a

/-- Definitional unfolding of `VectorMDP.scalarPolicyAt`. -/
lemma scalarPolicyAt_def (s : S) (a : M.availAction s) (t : Fin (N - 1)) :
    M.scalarPolicyAt s a t = M.replaceActionAt M.scalarOptimalPolicy t s a := rfl

/-- Expected return of `M.scalarPolicyAt s a t` equals the one-step scalar Bellman backup of
`M.uScalar` at `(t, s, a)`. -/
theorem markovExpectedReward_scalarPolicyAt (s : S) (a : M.availAction s) (t : Fin (N - 1)) :
    M.markovExpectedReward (M.scalarPolicyAt s a t) (M.epochCast t) s 0 =
      M.reward t s a.1 0 + ∑ j : S, M.transition t s a.1 j * M.uScalar (M.succEpoch t) j := by
  rw [scalarPolicyAt_def, M.markovExpectedReward_step _ t s,
    M.replaceActionAt_self M.scalarOptimalPolicy t s a, Pi.add_apply, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul]
  congr 1
  have htail :
      M.markovExpectedReward (M.replaceActionAt M.scalarOptimalPolicy t s a) (M.succEpoch t) j =
        M.markovExpectedReward M.scalarOptimalPolicy (M.succEpoch t) j :=
    M.markovExpectedReward_congr_tail (M.succEpoch t) j fun k hk j' ↦
      M.replaceActionAt_of_gt M.scalarOptimalPolicy t s a hk j'
  rw [htail, M.markovExpectedReward_scalarOptimalPolicy]

private lemma whiteSet_eq_singleton_uScalar_aux :
    ∀ (r t₀ : ℕ) (ht₀ : t₀ < N), N - 1 - t₀ = r → ∀ s : S,
      M.whiteSet ⟨t₀, ht₀⟩ s = {fun _ ↦ M.uScalar ⟨t₀, ht₀⟩ s}
  | 0, t₀, ht₀, htr, s => by
    have hteq : t₀ = N - 1 := by omega
    subst hteq
    have heq : (⟨N - 1, ht₀⟩ : Fin N) = M.lastEpoch := rfl
    rw [heq, M.whiteSet_lastEpoch s, M.uScalar_lastEpoch s]
    ext v
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro rfl
      ext i
      fin_cases i
      rfl
    · intro hv
      ext i
      fin_cases i
      exact congrFun hv 0
  | r + 1, t₀, ht₀, htr, s => by
    have ht1 : t₀ < N - 1 := by omega
    let t' : Fin (N - 1) := ⟨t₀, ht1⟩
    have heq : (⟨t₀, ht₀⟩ : Fin N) = M.epochCast t' := rfl
    have hIH : ∀ j : S, M.whiteSet (M.succEpoch t') j = {fun _ ↦ M.uScalar (M.succEpoch t') j} :=
      fun j ↦ whiteSet_eq_singleton_uScalar_aux r (t₀ + 1) (by omega) (by omega) j
    let uVec : Fin 1 → ℝ := fun _ ↦ M.uScalar (M.epochCast t') s
    have huVec_pre : uVec ∈ M.whitePreSet t' s := by
      rw [M.mem_whitePreSet_iff]
      refine ⟨M.scalarOptimalAction t' s, fun j _ ↦ M.uScalar (M.succEpoch t') j,
        fun j ↦ by rw [hIH j, Set.mem_singleton_iff], ?_⟩
      ext i
      rw [Fin.eq_zero i]
      simp only [uVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact M.uScalar_epochCast_eq_action t' s
    have hle_uVec : ∀ w ∈ M.whitePreSet t' s, w ≤ uVec := by
      intro w hw i
      rw [Fin.eq_zero i]
      dsimp only [uVec]
      obtain ⟨a, v, hv, rfl⟩ := M.mem_whitePreSet_iff.mp hw
      have hvj : ∀ j : S, v j 0 = M.uScalar (M.succEpoch t') j := fun j ↦ by
        have hmem := hv j
        rw [hIH j, Set.mem_singleton_iff] at hmem
        exact congrFun hmem 0
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [hvj]
      rw [M.uScalar_epochCast_eq_action t' s]
      exact M.scalarOptimalAction_spec t' s a
    rw [heq, M.whiteSet_epochCast t' s]
    ext v
    simp only [Order.mem_maximalElements_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hv_pre, hv_max⟩
      exact (hv_max uVec huVec_pre (hle_uVec v hv_pre)).symm
    · rintro rfl
      exact ⟨huVec_pre, fun y hy hle ↦ le_antisymm (hle_uVec y hy) hle⟩

/-- When `m = 1`, `M.whiteSet t s` is the singleton `{fun _ ↦ M.uScalar t s}`. -/
theorem whiteSet_eq_singleton_uScalar (t : Fin N) (s : S) :
    M.whiteSet t s = {fun _ ↦ M.uScalar t s} :=
  M.whiteSet_eq_singleton_uScalar_aux (N - 1 - t.val) t.val t.isLt rfl s

/-- For scalar objective dimension (`m = 1`), Markovian backup feasibility `M.HasPropertyP`
holds unconditionally. -/
theorem hasPropertyP_of_dim_one : M.HasPropertyP := by
  rw [M.hasPropertyP_iff]
  intro t s w hw
  obtain ⟨a, v, hv, rfl⟩ := M.mem_whitePreSet_iff.mp hw
  refine M.mem_markovReturnSet_iff.mpr ⟨M.scalarPolicyAt s a t, ?_⟩
  ext i
  rw [Fin.eq_zero i]
  rw [M.markovExpectedReward_scalarPolicyAt s a t]
  have hvj : ∀ j : S, v j 0 = M.uScalar (M.succEpoch t) j := fun j ↦ by
    have hmem := hv j
    rw [M.whiteSet_eq_singleton_uScalar (M.succEpoch t) j, Set.mem_singleton_iff] at hmem
    exact congrFun hmem 0
  simp [hvj]

/-- For scalar objective dimension (`m = 1`), `M.whiteSet t s` coincides with the singleton set of
maximum expected returns `Order.maximalElements (M.markovReturnSet t s)`. -/
theorem whiteSet_eq_maximalElements_markovReturnSet_of_dim_one (t : Fin N) (s : S) :
    M.whiteSet t s = Order.maximalElements (M.markovReturnSet t s) :=
  M.whiteSet_eq_maximalElements_markovReturnSet_of_hasPropertyP M.hasPropertyP_of_dim_one t s

end ScalarReduction

section DeterministicDynamics

variable {S A : Type*} {m N : ℕ} [Fintype S] [TopologicalSpace A]
variable {M : VectorMDP S A m N}

private lemma hasPropertyP_of_isDeterministic_aux (M : VectorMDP S A m N)
    (hdet : M.IsDeterministic) :
    ∀ (r t₀ : ℕ) (ht₀ : t₀ < N - 1), N - 2 - t₀ = r → ∀ s : S,
      M.whitePreSet ⟨t₀, ht₀⟩ s ⊆ M.markovReturnSet (M.epochCast ⟨t₀, ht₀⟩) s
  | 0, t₀, ht₀, htr, s => by
    have htlast : M.succEpoch ⟨t₀, ht₀⟩ = M.lastEpoch := by
      apply Fin.ext
      change t₀ + 1 = N - 1
      omega
    exact M.whitePreSet_subset_markovReturnSet_of_succ_eq_lastEpoch htlast s
  | r + 1, t₀, ht₀, htr, s => by
    have ht1 : t₀ + 1 < N - 1 := by omega
    let t' : Fin (N - 1) := ⟨t₀, ht₀⟩
    let t1 : Fin (N - 1) := ⟨t₀ + 1, ht1⟩
    have hsucc : M.succEpoch t' = M.epochCast t1 := rfl
    intro f hf
    obtain ⟨a, v, hv, rfl⟩ := M.mem_whitePreSet_iff.mp hf
    obtain ⟨sPlus, hsPlus⟩ := hdet t' s a
    have hsum_v : ∑ j : S, M.transition t' s a.1 j • v j = v sPlus := by
      rw [Finset.sum_eq_single sPlus]
      · rw [hsPlus, one_smul]
      · intro j _ hne
        rw [M.transition_eq_zero_of_eq_one hsPlus hne, zero_smul]
      · intro hnot
        exact absurd (Finset.mem_univ sPlus) hnot
    have hv_pre : v sPlus ∈ M.whitePreSet t1 sPlus := by
      have hv_white := hv sPlus
      rw [hsucc] at hv_white
      exact M.whiteSet_subset_whitePreSet t1 sPlus hv_white
    have hv_ret : v sPlus ∈ M.markovReturnSet (M.epochCast t1) sPlus :=
      hasPropertyP_of_isDeterministic_aux M hdet r (t₀ + 1) ht1 (by omega) sPlus hv_pre
    obtain ⟨π₁, hπ₁⟩ := M.mem_markovReturnSet_iff.mp hv_ret
    let π : M.MarkovPolicy := M.replaceActionAt π₁ t' s a
    refine M.mem_markovReturnSet_iff.mpr ⟨π, ?_⟩
    rw [M.markovExpectedReward_step π t' s,
      show π t' s = a from M.replaceActionAt_self π₁ t' s a, hsum_v]
    congr 1
    rw [Finset.sum_eq_single sPlus]
    · rw [hsPlus, one_smul, hsucc]
      have htail :
          M.markovExpectedReward π (M.epochCast t1) sPlus =
            M.markovExpectedReward π₁ (M.epochCast t1) sPlus :=
        M.markovExpectedReward_congr_tail (M.epochCast t1) sPlus fun k hk j ↦
          M.replaceActionAt_of_gt π₁ t' s a hk j
      exact htail.trans hπ₁
    · intro j _ hne
      rw [M.transition_eq_zero_of_eq_one hsPlus hne, zero_smul]
    · intro hnot
      exact absurd (Finset.mem_univ sPlus) hnot

/-- Deterministic transition dynamics (`M.IsDeterministic`) imply Markovian backup feasibility
`M.HasPropertyP` for all horizons `N ≥ 2`. -/
theorem IsDeterministic.hasPropertyP (hdet : M.IsDeterministic) : M.HasPropertyP := by
  rw [M.hasPropertyP_iff]
  intro t s
  exact hasPropertyP_of_isDeterministic_aux M hdet (N - 2 - t.val) t.val t.isLt rfl s

/-- Under deterministic transition dynamics (`M.IsDeterministic`), White's equations yield
`M.whiteSet t s = Order.maximalElements (M.markovReturnSet t s)` for all epochs `t` and states
`s`. -/
theorem IsDeterministic.whiteSet_eq_maximalElements_markovReturnSet (hdet : M.IsDeterministic)
    (t : Fin N) (s : S) :
    M.whiteSet t s = Order.maximalElements (M.markovReturnSet t s) :=
  M.whiteSet_eq_maximalElements_markovReturnSet_of_hasPropertyP hdet.hasPropertyP t s

end DeterministicDynamics

end VectorMDP

end ProbabilityTheory
