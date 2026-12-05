module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Stachurski, Thomas J. Sargent,
   "Dynamic Programs on Partially Ordered Sets", arXiv:2308.02148,
   https://arxiv.org/abs/2308.02148, DOI: https://doi.org/10.1137/24m1696159. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02148.Basic

import Mathlib.Dynamics.FixedPoints.Basic

/-!
# Dynamic Programming Algorithms, Operator Rankings, and Convergence Transfer

This module formalizes the iterative dynamic-programming algorithms (value function iteration,
Howard policy iteration, and optimistic policy iteration), their order-theoretic step rankings on
the Bellman post-fixed set $V_U$, convergence transfer from VFI to OPI and HPI, and nontrivial
benchmark witnesses on $\mathbb{R}$ from John Stachurski and Thomas J. Sargent, *Dynamic Programs
on Partially Ordered Sets* (`arXiv:2308.02148`, `adps_3.tex`,
Sections 4.3 and 6.1), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_02148.IsGreedySelector`, `Papers.arxiv_2308_02148.greedySelector`,
  `Papers.arxiv_2308_02148.howardOp`, `Papers.arxiv_2308_02148.optimisticOp`,
  `Papers.arxiv_2308_02148.VFIConverges`, `Papers.arxiv_2308_02148.HPIConverges`,
  `Papers.arxiv_2308_02148.HPIConvergesFinitely`, `Papers.arxiv_2308_02148.OPIConverges`:
  greedy selectors, Howard and optimistic policy operators, and algorithmic convergence predicates.
- `Papers.arxiv_2308_02148.satisfiesBellman_of_howardOp_fixed`,
  `Papers.arxiv_2308_02148.mapsTo_bellmanOp_bellmanSubsol`,
  `Papers.arxiv_2308_02148.mapsTo_optimisticOp_bellmanSubsol`,
  `Papers.arxiv_2308_02148.mapsTo_howardOp_bellmanSubsol`,
  `Papers.arxiv_2308_02148.bellmanOp_le_optimisticOp_and_le_iterate`: Howard fixed-point
  optimality, invariance of `bellmanSubsol T` under $T, W_m, H$, and two-sided step bounds
  $T v \le W_m v \le T^m v$ for $1 \le m$.
- `Papers.arxiv_2308_02148.le_bellmanOp_le_optimisticOp_le_howardOp`,
  `Papers.arxiv_2308_02148.bellmanOp_le_optimisticOp_and_le_howardOp_of_le`,
  `Papers.arxiv_2308_02148.iterate_bellmanOp_le_and_monotone_of_upwardStable`,
  `Papers.arxiv_2308_02148.opiConverges_and_hpiConverges_of_vfiConverges`:
  upward-stability operator rankings, iterate dominance, monotonicity of VFI/HPI/OPI sequences, and
  convergence transfer from VFI to OPI and HPI.
- `Papers.arxiv_2308_02148.contractionADP`, `Papers.arxiv_2308_02148.unboundedShiftADP`,
  `Papers.arxiv_2308_02148.shiftOneADP`, `Papers.arxiv_2308_02148.expandingADP`: positive and
  negative benchmark witnesses on $\mathbb{R}$.

## Source correspondence

Corresponds to `adps_3.tex` (`arXiv:2308.02148`):

- Section 4.3 (Algorithms, lines 1048–1072):
  - `IsGreedySelector`, `greedySelector`, `howardOp`, `optimisticOp`, `VFIConverges`,
    `HPIConverges`, `HPIConvergesFinitely`, `HPIConvergesFinitely.hpiConverges`, `OPIConverges`.
- Section 6.1 (Preliminaries, lines 1148–1250):
  - Lemma 6.1:
    - `(L1)`: `satisfiesBellman_of_howardOp_fixed`, `bellmanOp_eq_of_howardOp_fixed`.
    - `(L2)`: `mapsTo_bellmanOp_bellmanSubsol`, `mapsTo_optimisticOp_bellmanSubsol`,
      `howardOp_mem_bellmanSubsol`, `mapsTo_howardOp_bellmanSubsol`.
    - `(L3)`: `le_optimisticOp_of_mem_bellmanSubsol`, `bellmanOp_le_optimisticOp`,
      `optimisticOp_le_iterate_bellmanOp`, `bellmanOp_le_optimisticOp_and_le_iterate`, and
      sharpness check `not_bellmanOp_le_optimisticOp_zero_witness` (confirming $1 \le m$, matching
      the source convention $\mathbb{N} = \{1, 2, \dots\}$).
  - Lemma 6.2, Eqs. (13)–(15):
    `optimisticOp_le_howardOp`, `bellmanOp_le_howardOp`, `le_howardOp_of_mem_bellmanSubsol`,
    `le_bellmanOp_le_optimisticOp_le_howardOp`, `bellmanOp_le_optimisticOp_of_le`,
    `bellmanOp_le_howardOp_of_le`, `bellmanOp_le_optimisticOp_and_le_howardOp_of_le`,
    `monotone_iterate_bellmanOp`, `monotone_iterate_optimisticOp`, `monotone_iterate_howardOp`,
    `iterate_bellmanOp_le_iterate_optimisticOp`, `iterate_bellmanOp_le_iterate_howardOp`,
    `iterate_bellmanOp_le_and_monotone_of_upwardStable`.
  - Corollary 6.3: `hpiConverges_of_vfiConverges`, `opiConverges_of_vfiConverges`,
    `opiConverges_and_hpiConverges_of_vfiConverges`,
    `opiConverges_and_hpiConverges_of_exists_isOptimalPolicy_of_vfiConverges`.
-/

@[expose] public section

namespace Papers.arxiv_2308_02148

/-! ### 1. Iterative Dynamic Programming Algorithms (VFI, HPI, OPI) -/

section Algorithms
variable {σ V : Type*} [PartialOrder V]

/-- A policy selector `g : V → σ` is a *greedy selector* if `g v` is `$v$-greedy` for all `v`. -/
def IsGreedySelector (T : σ → V →o V) (g : V → σ) : Prop := ∀ v : V, IsGreedy T v (g v)
theorem isGreedySelector_def (T : σ → V →o V) (g : V → σ) :
    IsGreedySelector T g = (∀ v : V, IsGreedy T v (g v)) := rfl
@[simp, grind =] theorem isGreedySelector_iff {T : σ → V →o V} {g : V → σ} :
    IsGreedySelector T g ↔ ∀ v : V, IsGreedy T v (g v) := Iff.rfl

/-- Existence of a greedy selector produces regularity of `T`. -/
theorem IsGreedySelector.isRegular {T : σ → V →o V} {g : V → σ} (hg : IsGreedySelector T g) :
    IsRegular T := fun v ↦ ⟨g v, hg v⟩

/-- Evaluating `T (g v) v` along a greedy selector `g` recovers `bellmanOp T hSup v`. -/
theorem IsGreedySelector.apply_eq_bellmanOp {T : σ → V →o V} {g : V → σ}
    (hg : IsGreedySelector T g) (hSup : HasBellmanSup T) (v : V) :
    T (g v) v = bellmanOp T hSup v :=
  (apply_eq_bellmanOp_iff_isGreedy hSup v (g v)).mpr (hg v)

/-- Canonical choice of greedy policy selector for a regular abstract dynamic program. -/
noncomputable def greedySelector (T : σ → V →o V) (hReg : IsRegular T) (v : V) : σ :=
  (hReg v).choose
theorem greedySelector_def (T : σ → V →o V) (hReg : IsRegular T) (v : V) :
    greedySelector T hReg v = (hReg v).choose := rfl

/-- `greedySelector T hReg` is a greedy selector for `T`. -/
theorem isGreedySelector_greedySelector {T : σ → V →o V} (hReg : IsRegular T) :
    IsGreedySelector T (greedySelector T hReg) := fun v ↦ (hReg v).choose_spec

/-- A greedy selector exists if and only if `T` is regular. -/
theorem exists_isGreedySelector_iff_isRegular {T : σ → V →o V} :
    (∃ g : V → σ, IsGreedySelector T g) ↔ IsRegular T :=
  ⟨fun ⟨_, hg⟩ ↦ hg.isRegular,
    fun hReg ↦ ⟨greedySelector T hReg, isGreedySelector_greedySelector hReg⟩⟩

/-- The *Howard policy operator* $H : V \to V$ sending `v` to `policyValue T hWP (g v)`. -/
noncomputable def howardOp (T : σ → V →o V) (hWP : IsWellPosed T) (g : V → σ) (v : V) : V :=
  policyValue T hWP (g v)
theorem howardOp_def (T : σ → V →o V) (hWP : IsWellPosed T) (g : V → σ) :
    howardOp T hWP g = fun v ↦ policyValue T hWP (g v) := rfl
@[simp, grind =] theorem howardOp_apply (T : σ → V →o V) (hWP : IsWellPosed T) (g : V → σ)
    (v : V) : howardOp T hWP g v = policyValue T hWP (g v) := rfl

/-- Every value produced by `howardOp` belongs to `lifetimeValues T`. -/
theorem howardOp_mem_lifetimeValues {T : σ → V →o V} (hWP : IsWellPosed T) (g : V → σ) (v : V) :
    howardOp T hWP g v ∈ lifetimeValues T := policyValue_mem_lifetimeValues hWP (g v)

/-- The `m`-step *optimistic policy operator* $W_m : V \to V$ applying `T (g v)` `m` times to
`v`. -/
def optimisticOp (T : σ → V →o V) (g : V → σ) (m : ℕ) (v : V) : V := (T (g v) : V → V)^[m] v
theorem optimisticOp_def (T : σ → V →o V) (g : V → σ) (m : ℕ) :
    optimisticOp T g m = fun v ↦ (T (g v) : V → V)^[m] v := rfl
@[simp, grind =] theorem optimisticOp_apply (T : σ → V →o V) (g : V → σ) (m : ℕ) (v : V) :
    optimisticOp T g m v = (T (g v) : V → V)^[m] v := rfl

/-- *Value function iteration (VFI) converges* to `vStar` if `(bellmanOp T hSup)^[n] v ↑ vStar` for
every `v ∈ bellmanSubsol T`. -/
def VFIConverges (T : σ → V →o V) (hSup : HasBellmanSup T) (vStar : V) : Prop :=
  ∀ v ∈ bellmanSubsol T, Order.MonotoneTendsto (fun n ↦ (bellmanOp T hSup : V → V)^[n] v) vStar
theorem vfiConverges_def (T : σ → V →o V) (hSup : HasBellmanSup T) (vStar : V) :
    VFIConverges T hSup vStar = (∀ v ∈ bellmanSubsol T,
      Order.MonotoneTendsto (fun n ↦ (bellmanOp T hSup : V → V)^[n] v) vStar) := rfl
@[simp, grind =] theorem vfiConverges_iff {T : σ → V →o V} {hSup : HasBellmanSup T} {vStar : V} :
    VFIConverges T hSup vStar ↔ ∀ v ∈ bellmanSubsol T,
      Order.MonotoneTendsto (fun n ↦ (bellmanOp T hSup : V → V)^[n] v) vStar := Iff.rfl

/-- *Howard policy iteration (HPI) converges* to `vStar` along `g` if `(howardOp T hWP g)^[n] v ↑
vStar` for every `v ∈ bellmanSubsol T`. -/
def HPIConverges (T : σ → V →o V) (hWP : IsWellPosed T) (g : V → σ) (vStar : V) : Prop :=
  ∀ v ∈ bellmanSubsol T, Order.MonotoneTendsto (fun n ↦ (howardOp T hWP g)^[n] v) vStar
theorem hpiConverges_def (T : σ → V →o V) (hWP : IsWellPosed T) (g : V → σ) (vStar : V) :
    HPIConverges T hWP g vStar = (∀ v ∈ bellmanSubsol T,
      Order.MonotoneTendsto (fun n ↦ (howardOp T hWP g)^[n] v) vStar) := rfl
@[simp, grind =] theorem hpiConverges_iff {T : σ → V →o V} {hWP : IsWellPosed T} {g : V → σ}
    {vStar : V} : HPIConverges T hWP g vStar ↔ ∀ v ∈ bellmanSubsol T,
      Order.MonotoneTendsto (fun n ↦ (howardOp T hWP g)^[n] v) vStar := Iff.rfl

/-- *Howard policy iteration converges in finitely many steps* to `vStar` along `g` if for every
`v ∈ bellmanSubsol T`, the Howard iterates are monotone and stabilize at `vStar`. -/
def HPIConvergesFinitely (T : σ → V →o V) (hWP : IsWellPosed T) (g : V → σ) (vStar : V) : Prop :=
  ∀ v ∈ bellmanSubsol T, Monotone (fun n ↦ (howardOp T hWP g)^[n] v) ∧
    ∃ N : ℕ, ∀ n ≥ N, (howardOp T hWP g)^[n] v = vStar
theorem hpiConvergesFinitely_def (T : σ → V →o V) (hWP : IsWellPosed T) (g : V → σ) (vStar : V) :
    HPIConvergesFinitely T hWP g vStar =
      (∀ v ∈ bellmanSubsol T, Monotone (fun n ↦ (howardOp T hWP g)^[n] v) ∧
        ∃ N : ℕ, ∀ n ≥ N, (howardOp T hWP g)^[n] v = vStar) := rfl
@[simp, grind =] theorem hpiConvergesFinitely_iff {T : σ → V →o V} {hWP : IsWellPosed T} {g : V → σ}
    {vStar : V} : HPIConvergesFinitely T hWP g vStar ↔
      ∀ v ∈ bellmanSubsol T, Monotone (fun n ↦ (howardOp T hWP g)^[n] v) ∧
        ∃ N : ℕ, ∀ n ≥ N, (howardOp T hWP g)^[n] v = vStar := Iff.rfl

/-- Finite-step HPI convergence implies order-theoretic HPI convergence `HPIConverges`. -/
theorem HPIConvergesFinitely.hpiConverges {T : σ → V →o V} {hWP : IsWellPosed T} {g : V → σ}
    {vStar : V} (h : HPIConvergesFinitely T hWP g vStar) : HPIConverges T hWP g vStar := by
  intro v hv
  obtain ⟨hmono, N, hN⟩ := h v hv
  refine Order.monotoneTendsto_iff.mpr ⟨hmono, IsGreatest.isLUB ⟨⟨N, hN N le_rfl⟩, ?_⟩⟩
  refine Set.forall_mem_range.mpr fun n ↦ ?_
  rcases le_total n N with hnN | hNn
  · exact (hmono hnN).trans_eq (hN N le_rfl)
  · exact (hN n hNn).le

/-- *Optimistic policy iteration (OPI) converges* to `vStar` with step parameter `m` along `g` if
`(optimisticOp T g m)^[n] v ↑ vStar` for every `v ∈ bellmanSubsol T`. -/
def OPIConverges (T : σ → V →o V) (g : V → σ) (m : ℕ) (vStar : V) : Prop :=
  ∀ v ∈ bellmanSubsol T, Order.MonotoneTendsto (fun n ↦ (optimisticOp T g m)^[n] v) vStar
theorem opiConverges_def (T : σ → V →o V) (g : V → σ) (m : ℕ) (vStar : V) :
    OPIConverges T g m vStar = (∀ v ∈ bellmanSubsol T,
      Order.MonotoneTendsto (fun n ↦ (optimisticOp T g m)^[n] v) vStar) := rfl
@[simp, grind =] theorem opiConverges_iff {T : σ → V →o V} {g : V → σ} {m : ℕ} {vStar : V} :
    OPIConverges T g m vStar ↔ ∀ v ∈ bellmanSubsol T,
      Order.MonotoneTendsto (fun n ↦ (optimisticOp T g m)^[n] v) vStar := Iff.rfl

end Algorithms

/-! ### 2. Operator Preliminaries on `bellmanSubsol` -/

section AlgorithmicPreliminaries
variable {σ V : Type*} [PartialOrder V]

/-- Every fixed point of the Howard policy operator along a greedy selector satisfies the Bellman
equation. -/
theorem satisfiesBellman_of_howardOp_fixed {T : σ → V →o V} (hWP : IsWellPosed T)
    {g : V → σ} (hg : IsGreedySelector T g) {v : V} (hfix : howardOp T hWP g v = v) :
    SatisfiesBellman T v := by
  have hpv : policyValue T hWP (g v) = v := by rwa [howardOp_apply] at hfix
  have hgv_fix : T (g v) v = v := by
    calc
      T (g v) v = T (g v) (policyValue T hWP (g v)) := by rw [hpv]
      _ = policyValue T hWP (g v) := apply_policyValue hWP (g v)
      _ = v := hpv
  have hlub := (isGreedySelector_iff.mp hg v).isLUB
  rw [hgv_fix] at hlub
  exact satisfiesBellman_iff.mpr hlub

/-- Every fixed point of the Howard policy operator along a greedy selector is a fixed point of the
Bellman operator. -/
theorem bellmanOp_eq_of_howardOp_fixed {T : σ → V →o V} (hWP : IsWellPosed T)
    {g : V → σ} (hg : IsGreedySelector T g) {v : V} (hfix : howardOp T hWP g v = v) :
    bellmanOp T hg.isRegular.hasBellmanSup v = v :=
  (satisfiesBellman_iff_bellmanOp_eq hg.isRegular.hasBellmanSup).mp
    (satisfiesBellman_of_howardOp_fixed hWP hg hfix)

/-- The Bellman operator maps `bellmanSubsol T` into itself. -/
theorem mapsTo_bellmanOp_bellmanSubsol {T : σ → V →o V} (hSup : HasBellmanSup T) :
    Set.MapsTo (bellmanOp T hSup) (bellmanSubsol T) (bellmanSubsol T) := by
  intro v hv
  have hv_le : v ≤ bellmanOp T hSup v := (mem_bellmanSubsol_iff_le_bellmanOp hSup).mp hv
  exact (mem_bellmanSubsol_iff_le_bellmanOp hSup).mpr ((bellmanOp T hSup).monotone hv_le)

/-- For any `v ∈ bellmanSubsol T` and greedy selector `g`, iterating `T (g v)` produces an
increasing sequence. -/
private lemma monotone_iterate_greedy_apply {T : σ → V →o V} {g : V → σ}
    (hg : IsGreedySelector T g) {v : V} (hv : v ∈ bellmanSubsol T) :
    Monotone (fun k : ℕ ↦ (T (g v) : V → V)^[k] v) := by
  have hv_le : v ≤ T (g v) v := by
    rw [hg.apply_eq_bellmanOp hg.isRegular.hasBellmanSup v]
    exact (mem_bellmanSubsol_iff_le_bellmanOp hg.isRegular.hasBellmanSup).mp hv
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [Function.iterate_succ_apply]
  exact ((T (g v)).monotone.iterate k) hv_le

/-- For every `m : ℕ` and greedy selector `g`, the `m`-step optimistic policy operator maps
`bellmanSubsol T` into itself. -/
theorem mapsTo_optimisticOp_bellmanSubsol {T : σ → V →o V} {g : V → σ}
    (hg : IsGreedySelector T g) (m : ℕ) :
    Set.MapsTo (optimisticOp T g m) (bellmanSubsol T) (bellmanSubsol T) := by
  intro v hv
  cases m with
  | zero => simpa only [optimisticOp_apply, Function.iterate_zero_apply] using hv
  | succ k =>
    let hSup := hg.isRegular.hasBellmanSup
    have hv_le : v ≤ T (g v) v := by
      rw [hg.apply_eq_bellmanOp hSup v]
      exact (mem_bellmanSubsol_iff_le_bellmanOp hSup).mp hv
    have hstep : (T (g v) : V → V)^[k] v ≤ (T (g v) : V → V)^[k + 1] v := by
      rw [Function.iterate_succ_apply]
      exact ((T (g v)).monotone.iterate k) hv_le
    refine (mem_bellmanSubsol_iff_le_bellmanOp hSup).mpr ?_
    calc
      optimisticOp T g (k + 1) v = T (g v) ((T (g v) : V → V)^[k] v) := by
        rw [optimisticOp_apply, Function.iterate_succ_apply']
      _ ≤ bellmanOp T hSup ((T (g v) : V → V)^[k] v) := le_bellmanOp T hSup _ (g v)
      _ ≤ bellmanOp T hSup ((T (g v) : V → V)^[k + 1] v) := (bellmanOp T hSup).monotone hstep
      _ = bellmanOp T hSup (optimisticOp T g (k + 1) v) := by rw [optimisticOp_apply]

/-- Every value produced by `howardOp` along a greedy selector belongs to `bellmanSubsol T`. -/
theorem howardOp_mem_bellmanSubsol {T : σ → V →o V} (hWP : IsWellPosed T)
    {g : V → σ} (hg : IsGreedySelector T g) (v : V) :
    howardOp T hWP g v ∈ bellmanSubsol T :=
  lifetimeValues_subset_bellmanSubsol hg.isRegular (howardOp_mem_lifetimeValues hWP g v)

/-- The Howard policy operator along a greedy selector maps `bellmanSubsol T` into itself. -/
theorem mapsTo_howardOp_bellmanSubsol {T : σ → V →o V} (hWP : IsWellPosed T)
    {g : V → σ} (hg : IsGreedySelector T g) :
    Set.MapsTo (howardOp T hWP g) (bellmanSubsol T) (bellmanSubsol T) :=
  fun v _ ↦ howardOp_mem_bellmanSubsol hWP hg v

/-- Every `v ∈ bellmanSubsol T` lies below `optimisticOp T g m v` for all `m : ℕ`. -/
theorem le_optimisticOp_of_mem_bellmanSubsol {T : σ → V →o V} {g : V → σ}
    (hg : IsGreedySelector T g) (m : ℕ) {v : V} (hv : v ∈ bellmanSubsol T) :
    v ≤ optimisticOp T g m v := by
  simpa only [Function.iterate_zero_apply, optimisticOp_apply] using
    monotone_iterate_greedy_apply hg hv (Nat.zero_le m)

/-- For `1 ≤ m` and `v ∈ bellmanSubsol T`, the one-step Bellman value lies below the `m`-step
optimistic value `optimisticOp T g m v`. -/
theorem bellmanOp_le_optimisticOp {T : σ → V →o V} {g : V → σ}
    (hg : IsGreedySelector T g) {m : ℕ} (hm : 1 ≤ m) {v : V} (hv : v ∈ bellmanSubsol T) :
    bellmanOp T hg.isRegular.hasBellmanSup v ≤ optimisticOp T g m v := by
  calc
    bellmanOp T hg.isRegular.hasBellmanSup v = T (g v) v :=
      (hg.apply_eq_bellmanOp hg.isRegular.hasBellmanSup v).symm
    _ = (T (g v) : V → V)^[1] v := rfl
    _ ≤ (T (g v) : V → V)^[m] v := monotone_iterate_greedy_apply hg hv hm
    _ = optimisticOp T g m v := (optimisticOp_apply T g m v).symm

/-- For every `m : ℕ` and `v : V`, `optimisticOp T g m v` is bounded above by the `m`-th Bellman
iterate `(bellmanOp T hSup)^[m] v`. -/
theorem optimisticOp_le_iterate_bellmanOp {T : σ → V →o V} (hSup : HasBellmanSup T)
    (g : V → σ) (m : ℕ) (v : V) :
    optimisticOp T g m v ≤ (bellmanOp T hSup : V → V)^[m] v := by
  rw [optimisticOp_apply]
  induction m with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (le_bellmanOp T hSup _ (g v)).trans ((bellmanOp T hSup).monotone ih)

/-- Two-sided sandwich for the `m`-step optimistic operator on `bellmanSubsol T` when `1 ≤ m`:
`bellmanOp T _ v ≤ optimisticOp T g m v ≤ (bellmanOp T _)^[m] v`. -/
theorem bellmanOp_le_optimisticOp_and_le_iterate {T : σ → V →o V} {g : V → σ}
    (hg : IsGreedySelector T g) {m : ℕ} (hm : 1 ≤ m) {v : V} (hv : v ∈ bellmanSubsol T) :
    bellmanOp T hg.isRegular.hasBellmanSup v ≤ optimisticOp T g m v ∧
      optimisticOp T g m v ≤ (bellmanOp T hg.isRegular.hasBellmanSup : V → V)^[m] v :=
  ⟨bellmanOp_le_optimisticOp hg hm hv,
    optimisticOp_le_iterate_bellmanOp hg.isRegular.hasBellmanSup g m v⟩

end AlgorithmicPreliminaries

/-! ### 3. Upward Stability, Operator Rankings, and Monotonicity of Iterates -/

section UpwardStabilityComparison
variable {σ V : Type*} [PartialOrder V]

/-- Under upward stability, `optimisticOp T g m v ≤ howardOp T hUp.isWellPosed g v` holds for every
`m : ℕ` and `v ∈ bellmanSubsol T`. -/
theorem optimisticOp_le_howardOp {T : σ → V →o V} (hUp : IsADPUpwardStable T)
    {g : V → σ} (hg : IsGreedySelector T g) (m : ℕ) {v : V} (hv : v ∈ bellmanSubsol T) :
    optimisticOp T g m v ≤ howardOp T hUp.isWellPosed g v := by
  have hv_le : v ≤ T (g v) v := by
    rw [hg.apply_eq_bellmanOp hg.isRegular.hasBellmanSup v]
    exact (mem_bellmanSubsol_iff_le_bellmanOp hg.isRegular.hasBellmanSup).mp hv
  have hv_pv : v ≤ policyValue T hUp.isWellPosed (g v) :=
    hUp.le_policyValue hUp.isWellPosed hv_le
  have hfix : Function.IsFixedPt (T (g v) : V → V) (policyValue T hUp.isWellPosed (g v)) :=
    apply_policyValue hUp.isWellPosed (g v)
  rw [optimisticOp_apply, howardOp_apply]
  exact (((T (g v)).monotone.iterate m) hv_pv).trans_eq (hfix.iterate m)

/-- Under upward stability, `bellmanOp T _ v ≤ howardOp T hUp.isWellPosed g v` for every
`v ∈ bellmanSubsol T`. -/
theorem bellmanOp_le_howardOp {T : σ → V →o V} (hUp : IsADPUpwardStable T)
    {g : V → σ} (hg : IsGreedySelector T g) {v : V} (hv : v ∈ bellmanSubsol T) :
    bellmanOp T hg.isRegular.hasBellmanSup v ≤ howardOp T hUp.isWellPosed g v := by
  calc
    bellmanOp T hg.isRegular.hasBellmanSup v = T (g v) v :=
      (hg.apply_eq_bellmanOp hg.isRegular.hasBellmanSup v).symm
    _ = optimisticOp T g 1 v := by rw [optimisticOp_apply, Function.iterate_one]
    _ ≤ howardOp T hUp.isWellPosed g v := optimisticOp_le_howardOp hUp hg 1 hv

/-- Under upward stability, every `v ∈ bellmanSubsol T` lies below
`howardOp T hUp.isWellPosed g v`. -/
theorem le_howardOp_of_mem_bellmanSubsol {T : σ → V →o V} (hUp : IsADPUpwardStable T)
    {g : V → σ} (hg : IsGreedySelector T g) {v : V} (hv : v ∈ bellmanSubsol T) :
    v ≤ howardOp T hUp.isWellPosed g v := by
  simpa only [optimisticOp_apply, Function.iterate_zero_apply] using
    optimisticOp_le_howardOp hUp hg 0 hv

/-- Full one-step comparison chain `v ≤ bellmanOp T _ v ≤ optimisticOp T g m v ≤ howardOp T _ g v`
on `bellmanSubsol T` under upward stability and `1 ≤ m`. -/
theorem le_bellmanOp_le_optimisticOp_le_howardOp {T : σ → V →o V} (hUp : IsADPUpwardStable T)
    {g : V → σ} (hg : IsGreedySelector T g) {m : ℕ} (hm : 1 ≤ m)
    {v : V} (hv : v ∈ bellmanSubsol T) :
    v ≤ bellmanOp T hg.isRegular.hasBellmanSup v ∧
      bellmanOp T hg.isRegular.hasBellmanSup v ≤ optimisticOp T g m v ∧
      optimisticOp T g m v ≤ howardOp T hUp.isWellPosed g v :=
  ⟨(mem_bellmanSubsol_iff_le_bellmanOp hg.isRegular.hasBellmanSup).mp hv,
    bellmanOp_le_optimisticOp hg hm hv,
    optimisticOp_le_howardOp hUp hg m hv⟩

/-- If `u ≤ v` with `v ∈ bellmanSubsol T` and `1 ≤ m`, then `bellmanOp T _ u ≤ optimisticOp T g m v`
(note `u` itself need not belong to `bellmanSubsol T`). -/
theorem bellmanOp_le_optimisticOp_of_le {T : σ → V →o V} {g : V → σ}
    (hg : IsGreedySelector T g) {m : ℕ} (hm : 1 ≤ m) {u v : V}
    (hv : v ∈ bellmanSubsol T) (huv : u ≤ v) :
    bellmanOp T hg.isRegular.hasBellmanSup u ≤ optimisticOp T g m v :=
  ((bellmanOp T hg.isRegular.hasBellmanSup).monotone huv).trans
    (bellmanOp_le_optimisticOp hg hm hv)

/-- Under upward stability, if `u ≤ v` with `v ∈ bellmanSubsol T`, then
`bellmanOp T _ u ≤ howardOp T hUp.isWellPosed g v` (without requiring `u ∈ bellmanSubsol T`). -/
theorem bellmanOp_le_howardOp_of_le {T : σ → V →o V} (hUp : IsADPUpwardStable T)
    {g : V → σ} (hg : IsGreedySelector T g) {u v : V}
    (hv : v ∈ bellmanSubsol T) (huv : u ≤ v) :
    bellmanOp T hg.isRegular.hasBellmanSup u ≤ howardOp T hUp.isWellPosed g v :=
  ((bellmanOp T hg.isRegular.hasBellmanSup).monotone huv).trans
    (bellmanOp_le_howardOp hUp hg hv)

/-- Combined two-point comparison: under upward stability and `1 ≤ m`, `u ≤ v` with
`v ∈ bellmanSubsol T` implies both `bellmanOp T _ u ≤ optimisticOp T g m v` and
`bellmanOp T _ u ≤ howardOp T hUp.isWellPosed g v`. -/
theorem bellmanOp_le_optimisticOp_and_le_howardOp_of_le {T : σ → V →o V}
    (hUp : IsADPUpwardStable T) {g : V → σ} (hg : IsGreedySelector T g) {m : ℕ} (hm : 1 ≤ m)
    {u v : V} (hv : v ∈ bellmanSubsol T) (huv : u ≤ v) :
    bellmanOp T hg.isRegular.hasBellmanSup u ≤ optimisticOp T g m v ∧
      bellmanOp T hg.isRegular.hasBellmanSup u ≤ howardOp T hUp.isWellPosed g v :=
  ⟨bellmanOp_le_optimisticOp_of_le hg hm hv huv, bellmanOp_le_howardOp_of_le hUp hg hv huv⟩

/-- From any `v ∈ bellmanSubsol T`, the VFI sequence `n ↦ (bellmanOp T hSup)^[n] v` is monotone. -/
theorem monotone_iterate_bellmanOp {T : σ → V →o V} (hSup : HasBellmanSup T)
    {v : V} (hv : v ∈ bellmanSubsol T) :
    Monotone (fun n : ℕ ↦ (bellmanOp T hSup : V → V)^[n] v) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [Function.iterate_succ_apply']
  exact (mem_bellmanSubsol_iff_le_bellmanOp hSup).mp
    (((mapsTo_bellmanOp_bellmanSubsol hSup).iterate n) hv)

/-- From any `v ∈ bellmanSubsol T` and `m : ℕ`, the OPI sequence `n ↦ (optimisticOp T g m)^[n] v`
is monotone along any greedy selector `g`. -/
theorem monotone_iterate_optimisticOp {T : σ → V →o V} {g : V → σ}
    (hg : IsGreedySelector T g) (m : ℕ) {v : V} (hv : v ∈ bellmanSubsol T) :
    Monotone (fun n : ℕ ↦ (optimisticOp T g m)^[n] v) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [Function.iterate_succ_apply']
  exact le_optimisticOp_of_mem_bellmanSubsol hg m
    (((mapsTo_optimisticOp_bellmanSubsol hg m).iterate n) hv)

/-- Under upward stability, from any `v ∈ bellmanSubsol T`, the HPI sequence
`n ↦ (howardOp T hUp.isWellPosed g)^[n] v` is monotone along any greedy selector `g`. -/
theorem monotone_iterate_howardOp {T : σ → V →o V} (hUp : IsADPUpwardStable T)
    {g : V → σ} (hg : IsGreedySelector T g) {v : V} (hv : v ∈ bellmanSubsol T) :
    Monotone (fun n : ℕ ↦ (howardOp T hUp.isWellPosed g)^[n] v) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [Function.iterate_succ_apply']
  exact le_howardOp_of_mem_bellmanSubsol hUp hg
    (((mapsTo_howardOp_bellmanSubsol hUp.isWellPosed hg).iterate n) hv)

/-- For `1 ≤ m` and `v ∈ bellmanSubsol T`, every VFI iterate lies below the corresponding `m`-step
OPI iterate: `(bellmanOp T _)^[n] v ≤ (optimisticOp T g m)^[n] v`. -/
theorem iterate_bellmanOp_le_iterate_optimisticOp {T : σ → V →o V} {g : V → σ}
    (hg : IsGreedySelector T g) {m : ℕ} (hm : 1 ≤ m) {v : V} (hv : v ∈ bellmanSubsol T)
    (n : ℕ) :
    (bellmanOp T hg.isRegular.hasBellmanSup : V → V)^[n] v ≤ (optimisticOp T g m)^[n] v := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact bellmanOp_le_optimisticOp_of_le hg hm
      (((mapsTo_optimisticOp_bellmanSubsol hg m).iterate k) hv) ih

/-- Under upward stability, for `v ∈ bellmanSubsol T`, every VFI iterate lies below the
corresponding HPI iterate: `(bellmanOp T _)^[n] v ≤ (howardOp T hUp.isWellPosed g)^[n] v`. -/
theorem iterate_bellmanOp_le_iterate_howardOp {T : σ → V →o V} (hUp : IsADPUpwardStable T)
    {g : V → σ} (hg : IsGreedySelector T g) {v : V} (hv : v ∈ bellmanSubsol T) (n : ℕ) :
    (bellmanOp T hg.isRegular.hasBellmanSup : V → V)^[n] v ≤
      (howardOp T hUp.isWellPosed g)^[n] v := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact bellmanOp_le_howardOp_of_le hUp hg
      (((mapsTo_howardOp_bellmanSubsol hUp.isWellPosed hg).iterate k) hv) ih

/-- Under upward stability and `1 ≤ m`, for every `v ∈ bellmanSubsol T`, VFI iterates are dominated
by both OPI and HPI iterates, and the VFI, HPI, and OPI sequences are all monotone. -/
theorem iterate_bellmanOp_le_and_monotone_of_upwardStable {T : σ → V →o V}
    (hUp : IsADPUpwardStable T) {g : V → σ} (hg : IsGreedySelector T g) {m : ℕ} (hm : 1 ≤ m)
    {v : V} (hv : v ∈ bellmanSubsol T) :
    (∀ n : ℕ, (bellmanOp T hg.isRegular.hasBellmanSup : V → V)^[n] v ≤
        (optimisticOp T g m)^[n] v) ∧
      (∀ n : ℕ, (bellmanOp T hg.isRegular.hasBellmanSup : V → V)^[n] v ≤
        (howardOp T hUp.isWellPosed g)^[n] v) ∧
      Monotone (fun n ↦ (bellmanOp T hg.isRegular.hasBellmanSup : V → V)^[n] v) ∧
      Monotone (fun n ↦ (howardOp T hUp.isWellPosed g)^[n] v) ∧
      Monotone (fun n ↦ (optimisticOp T g m)^[n] v) :=
  ⟨iterate_bellmanOp_le_iterate_optimisticOp hg hm hv,
    iterate_bellmanOp_le_iterate_howardOp hUp hg hv,
    monotone_iterate_bellmanOp hg.isRegular.hasBellmanSup hv,
    monotone_iterate_howardOp hUp hg hv,
    monotone_iterate_optimisticOp hg m hv⟩

end UpwardStabilityComparison

/-! ### 4. Convergence Transfer from VFI to OPI and HPI -/

section ConvergenceTransfer
variable {σ V : Type*} [PartialOrder V]

/-- Squeeze lemma for `Order.MonotoneTendsto`: if `a` converges monotonically in order to `vStar`
and `b` is a monotone sequence satisfying `a n ≤ b n ≤ vStar`, then `b` also converges
monotonically in order to `vStar`. -/
private lemma monotoneTendsto_of_le_of_le {a b : ℕ → V} {vStar : V}
    (ha : Order.MonotoneTendsto a vStar) (hb_mono : Monotone b)
    (hab : ∀ n : ℕ, a n ≤ b n) (hb_ub : ∀ n : ℕ, b n ≤ vStar) :
    Order.MonotoneTendsto b vStar :=
  Order.monotoneTendsto_iff.mpr ⟨hb_mono, Set.forall_mem_range.mpr hb_ub,
    fun _ hw ↦ ha.isLUB.2 (Set.forall_mem_range.mpr fun n ↦ (hab n).trans (hw ⟨n, rfl⟩))⟩

/-- Under upward stability, if `vStar` is the greatest element of `lifetimeValues T`, then every
`v ∈ bellmanSubsol T` lies below `vStar`. -/
private lemma le_of_mem_bellmanSubsol_of_isGreatest {T : σ → V →o V}
    (hUp : IsADPUpwardStable T) {g : V → σ} (hg : IsGreedySelector T g)
    {vStar : V} (hvStar : IsGreatest (lifetimeValues T) vStar)
    {v : V} (hv : v ∈ bellmanSubsol T) : v ≤ vStar :=
  (le_howardOp_of_mem_bellmanSubsol hUp hg hv).trans
    (hvStar.2 (howardOp_mem_lifetimeValues hUp.isWellPosed g v))

/-- Under upward stability and existence of a greatest lifetime value `vStar`, convergence of value
function iteration to `vStar` implies convergence of Howard policy iteration to `vStar`. -/
theorem hpiConverges_of_vfiConverges {T : σ → V →o V} (hUp : IsADPUpwardStable T)
    {g : V → σ} (hg : IsGreedySelector T g) {vStar : V}
    (hvStar : IsGreatest (lifetimeValues T) vStar)
    (hVFI : VFIConverges T hg.isRegular.hasBellmanSup vStar) :
    HPIConverges T hUp.isWellPosed g vStar := by
  refine hpiConverges_iff.mpr fun v hv ↦ ?_
  refine monotoneTendsto_of_le_of_le (vfiConverges_iff.mp hVFI v hv)
    (monotone_iterate_howardOp hUp hg hv)
    (iterate_bellmanOp_le_iterate_howardOp hUp hg hv) fun n ↦ ?_
  exact le_of_mem_bellmanSubsol_of_isGreatest hUp hg hvStar
    (((mapsTo_howardOp_bellmanSubsol hUp.isWellPosed hg).iterate n) hv)

/-- Under upward stability, `1 ≤ m`, and existence of a greatest lifetime value `vStar`,
convergence of value function iteration to `vStar` implies convergence of `m`-step optimistic
policy iteration to `vStar`. -/
theorem opiConverges_of_vfiConverges {T : σ → V →o V} (hUp : IsADPUpwardStable T)
    {g : V → σ} (hg : IsGreedySelector T g) {m : ℕ} (hm : 1 ≤ m) {vStar : V}
    (hvStar : IsGreatest (lifetimeValues T) vStar)
    (hVFI : VFIConverges T hg.isRegular.hasBellmanSup vStar) :
    OPIConverges T g m vStar := by
  refine opiConverges_iff.mpr fun v hv ↦ ?_
  refine monotoneTendsto_of_le_of_le (vfiConverges_iff.mp hVFI v hv)
    (monotone_iterate_optimisticOp hg m hv)
    (iterate_bellmanOp_le_iterate_optimisticOp hg hm hv) fun n ↦ ?_
  exact le_of_mem_bellmanSubsol_of_isGreatest hUp hg hvStar
    (((mapsTo_optimisticOp_bellmanSubsol hg m).iterate n) hv)

/-- Combined VFI-to-OPI/HPI convergence transfer under upward stability, `1 ≤ m`, and a greatest
lifetime value `vStar`. -/
theorem opiConverges_and_hpiConverges_of_vfiConverges {T : σ → V →o V}
    (hUp : IsADPUpwardStable T) {g : V → σ} (hg : IsGreedySelector T g) {m : ℕ} (hm : 1 ≤ m)
    {vStar : V} (hvStar : IsGreatest (lifetimeValues T) vStar)
    (hVFI : VFIConverges T hg.isRegular.hasBellmanSup vStar) :
    OPIConverges T g m vStar ∧ HPIConverges T hUp.isWellPosed g vStar :=
  ⟨opiConverges_of_vfiConverges hUp hg hm hvStar hVFI,
    hpiConverges_of_vfiConverges hUp hg hvStar hVFI⟩

/-- If `T` is upward stable, an optimal policy exists, and VFI converges to `vStar`, then `vStar`
is necessarily the greatest lifetime value, and both `m`-step OPI (`1 ≤ m`) and HPI converge to
`vStar`. -/
theorem opiConverges_and_hpiConverges_of_exists_isOptimalPolicy_of_vfiConverges
    {T : σ → V →o V} (hUp : IsADPUpwardStable T) {g : V → σ} (hg : IsGreedySelector T g)
    {m : ℕ} (hm : 1 ≤ m) (hOpt : ∃ s : σ, IsOptimalPolicy T hUp.isWellPosed s)
    {vStar : V} (hVFI : VFIConverges T hg.isRegular.hasBellmanSup vStar) :
    OPIConverges T g m vStar ∧ HPIConverges T hUp.isWellPosed g vStar := by
  obtain ⟨wStar, hwStar⟩ := (exists_isOptimalPolicy_iff_exists_isGreatest hUp.isWellPosed).mp hOpt
  have hw_sub : wStar ∈ bellmanSubsol T :=
    lifetimeValues_subset_bellmanSubsol hg.isRegular hwStar.1
  have hmt := vfiConverges_iff.mp hVFI wStar hw_sub
  have hw_le : wStar ≤ vStar := by simpa only [Function.iterate_zero_apply] using hmt.le 0
  have hv_le : vStar ≤ wStar := hmt.isLUB.2 <| Set.forall_mem_range.mpr fun n ↦
    le_of_mem_bellmanSubsol_of_isGreatest hUp hg hwStar
      (((mapsTo_bellmanOp_bellmanSubsol hg.isRegular.hasBellmanSup).iterate n) hw_sub)
  obtain rfl : vStar = wStar := le_antisymm hv_le hw_le
  exact opiConverges_and_hpiConverges_of_vfiConverges hUp hg hm hwStar hVFI

end ConvergenceTransfer

/-! ### 5. Nontrivial Positive and Negative Witnesses on `ℝ` -/

section Witnesses

/-- Concrete two-policy contraction ADP on `ℝ`: `false` maps `x ↦ x / 2` (lifetime value `0`) and
`true` maps `x ↦ (x + 1) / 2` (lifetime value `1`). -/
noncomputable def contractionADP : Bool → ℝ →o ℝ
  | false => ⟨fun x ↦ x / 2, fun _ _ h ↦ by linarith⟩
  | true => ⟨fun x ↦ (x + 1) / 2, fun _ _ h ↦ by linarith⟩
@[simp, grind =] theorem contractionADP_false_apply (x : ℝ) : contractionADP false x = x / 2 := rfl
@[simp, grind =] theorem contractionADP_true_apply (x : ℝ) :
    contractionADP true x = (x + 1) / 2 := rfl

/-- Positive `[Nontrivial]` witness for `IsGreedy` on `ℝ`. -/
theorem isGreedy_contractionADP_true (x : ℝ) : IsGreedy contractionADP x true := by
  rintro (_ | _) <;> simp only [contractionADP_false_apply, contractionADP_true_apply] <;> linarith

/-- Negative `[Nontrivial]` witness for `IsGreedy` on `ℝ`. -/
theorem not_isGreedy_contractionADP_false (x : ℝ) : ¬ IsGreedy contractionADP x false := by
  intro h; have hle := h true
  simp only [contractionADP_true_apply, contractionADP_false_apply] at hle; linarith

/-- Positive `[Nontrivial]` witness for `IsRegular` on `ℝ`. -/
theorem isRegular_contractionADP : IsRegular contractionADP :=
  fun x ↦ ⟨true, isGreedy_contractionADP_true x⟩

/-- Sharpness witness on `contractionADP` confirming that `1 ≤ m` is necessary for
`bellmanOp T _ v ≤ optimisticOp T g m v`: at `m = 0` and `v = 0 ∈ bellmanSubsol contractionADP`,
`bellmanOp` evaluates to `1 / 2` whereas `optimisticOp` with `m = 0` evaluates to `0`. -/
theorem not_bellmanOp_le_optimisticOp_zero_witness :
    IsGreedySelector contractionADP (fun _ ↦ true) ∧
      (0 : ℝ) ∈ bellmanSubsol contractionADP ∧
      ¬ bellmanOp contractionADP isRegular_contractionADP.hasBellmanSup 0 ≤
          optimisticOp contractionADP (fun _ ↦ true) 0 0 := by
  have hg : IsGreedySelector contractionADP (fun _ ↦ true) :=
    isGreedySelector_iff.mpr fun x ↦ isGreedy_contractionADP_true x
  have hbell0 : bellmanOp contractionADP isRegular_contractionADP.hasBellmanSup 0 = 1 / 2 := by
    have heq := (apply_eq_bellmanOp_iff_isGreedy
      isRegular_contractionADP.hasBellmanSup 0 true).mpr (isGreedy_contractionADP_true 0)
    rw [contractionADP_true_apply] at heq
    linarith
  have h0_mem : (0 : ℝ) ∈ bellmanSubsol contractionADP := by
    refine (mem_bellmanSubsol_iff_le_bellmanOp isRegular_contractionADP.hasBellmanSup).mpr ?_
    linarith
  refine ⟨hg, h0_mem, fun hle ↦ ?_⟩
  rw [hbell0, optimisticOp_apply, Function.iterate_zero_apply] at hle
  linarith

/-- Positive `[Nontrivial]` witness for `IsADPOrderStable` on `ℝ`. -/
theorem isADPOrderStable_contractionADP : IsADPOrderStable contractionADP := by
  refine isADPOrderStable_iff.mpr ?_
  rintro (_ | _)
  · exact Order.isOrderStable_iff_exists.mpr ⟨0,
      fun y ↦ ⟨fun hy ↦ by simp only [contractionADP_false_apply] at hy; linarith,
        fun hy ↦ by simp [hy]⟩,
      fun v hv ↦ by simp only [contractionADP_false_apply] at hv; linarith,
      fun v hv ↦ by simp only [contractionADP_false_apply] at hv; linarith⟩
  · exact Order.isOrderStable_iff_exists.mpr ⟨1,
      fun y ↦ ⟨fun hy ↦ by simp only [contractionADP_true_apply] at hy; linarith,
        fun hy ↦ by simp [hy]⟩,
      fun v hv ↦ by simp only [contractionADP_true_apply] at hv; linarith,
      fun v hv ↦ by simp only [contractionADP_true_apply] at hv; linarith⟩

/-- Positive `[Nontrivial]` witness for `IsWellPosed` on `ℝ`. -/
theorem isWellPosed_contractionADP : IsWellPosed contractionADP :=
  isADPOrderStable_contractionADP.isWellPosed

/-- Positive `[Nontrivial]` witness for `IsADPOmegaContinuous` on `ℝ`. -/
theorem isADPOmegaContinuous_contractionADP : IsADPOmegaContinuous contractionADP := by
  have hlin (c : ℝ) : Order.IsOmegaContinuous (fun x : ℝ ↦ (x + c) / 2) :=
    Order.isOmegaContinuous_iff_isLUB.mpr fun u x _ hx ↦
      ⟨Set.forall_mem_range.mpr fun n ↦ by
        dsimp only [Function.comp_apply]; linarith [hx.1 ⟨n, rfl⟩],
       fun w hw ↦ by
        have hx_le : x ≤ 2 * w - c := hx.2 <| Set.forall_mem_range.mpr fun n ↦ by
          have hn : (u n + c) / 2 ≤ w := hw ⟨n, rfl⟩; linarith
        linarith⟩
  refine isADPOmegaContinuous_iff.mpr ?_
  rintro (_ | _)
  · simpa only [Order.isOmegaContinuous_iff, Function.comp_def, contractionADP_false_apply,
      add_zero] using hlin 0
  · exact hlin 1

/-- Positive `[Nontrivial]` witness for `IsADPBoundedAbove` on `ℝ`. -/
theorem isADPBoundedAbove_contractionADP : IsADPBoundedAbove contractionADP :=
  isADPBoundedAbove_iff.mpr ⟨1, by rintro (_ | _) <;>
    simp only [contractionADP_false_apply, contractionADP_true_apply] <;> norm_num⟩

/-- Positive `[Nontrivial]` witness for `FundamentalOptimalityHolds` (optimal value `1`) on `ℝ`. -/
theorem fundamentalOptimalityHolds_contractionADP :
    FundamentalOptimalityHolds contractionADP isWellPosed_contractionADP := by
  have hvStar : IsGreatest (lifetimeValues contractionADP) 1 :=
    ⟨mem_lifetimeValues_iff.mpr ⟨true, by simp⟩, fun v hv ↦ by
      rcases mem_lifetimeValues_iff.mp hv with ⟨_ | _, hfix⟩ <;>
        (simp only [contractionADP_false_apply, contractionADP_true_apply] at hfix; linarith)⟩
  refine fundamentalOptimalityHolds_of_isGreatest_of_satisfiesBellman_iff
    isWellPosed_contractionADP hvStar fun v ↦ ?_
  have hlub := (isGreedy_contractionADP_true v).isLUB
  refine ⟨fun hv ↦ by
    have heq : (v + 1) / 2 = v := hlub.unique (satisfiesBellman_iff.mp hv)
    linarith, fun hv ↦ hv ▸ satisfiesBellman_iff.mpr ?_⟩
  simpa [contractionADP_true_apply] using (isGreedy_contractionADP_true (1 : ℝ)).isLUB

/-- Positive `[Nontrivial]` witness for `HPIConvergesFinitely` (and `HPIConverges`) on `ℝ`. -/
theorem hpiConvergesFinitely_contractionADP :
    HPIConvergesFinitely contractionADP isWellPosed_contractionADP (fun _ ↦ true) 1 := by
  have hv_true : policyValue contractionADP isWellPosed_contractionADP true = 1 :=
    (eq_policyValue_of_fixed isWellPosed_contractionADP (s := true) (v := 1) (by simp)).symm
  have hiter : ∀ (v : ℝ) (n : ℕ), n ≥ 1 →
      (howardOp contractionADP isWellPosed_contractionADP (fun _ ↦ true))^[n] v = 1 := by
    rintro v (_ | k) hn
    · omega
    · induction k with
      | zero => simp [howardOp_apply, hv_true]
      | succ m ih => rw [Function.iterate_succ_apply', ih (Nat.succ_pos m), howardOp_apply, hv_true]
  refine hpiConvergesFinitely_iff.mpr fun v hv ↦ ?_
  have hv_le : v ≤ 1 := by
    have hsub : v ≤ (v + 1) / 2 :=
      (mem_bellmanSubsol_iff_of_isLUB (isGreedy_contractionADP_true v).isLUB).mp hv
    linarith
  refine ⟨fun m n hmn ↦ ?_, 1, hiter v⟩
  dsimp only
  cases m with
  | zero =>
    cases n with
    | zero => exact le_rfl
    | succ k =>
      simpa only [Function.iterate_zero_apply, hiter v (k + 1) (Nat.succ_pos k)] using hv_le
  | succ k => rw [hiter v (k + 1) (Nat.succ_pos k), hiter v n (le_trans (Nat.succ_pos k) hmn)]

/-- Countable unbounded-shift ADP `n ↦ (x ↦ x / 2 + n)` on `ℝ`. -/
noncomputable def unboundedShiftADP : ℕ → ℝ →o ℝ :=
  fun n ↦ ⟨fun x ↦ x / 2 + (n : ℝ), fun _ _ h ↦ by linarith⟩
@[simp, grind =] theorem unboundedShiftADP_apply (n : ℕ) (x : ℝ) :
    unboundedShiftADP n x = x / 2 + (n : ℝ) := rfl
theorem isWellPosed_unboundedShiftADP : IsWellPosed unboundedShiftADP :=
  isWellPosed_iff.mpr fun n ↦ ⟨2 * (n : ℝ), by simp only [unboundedShiftADP_apply]; ring,
    fun y hy ↦ by simp only [unboundedShiftADP_apply] at hy; linarith⟩

/-- Negative `[Nontrivial]` witness for `IsRegular` on `ℝ`. -/
theorem not_isRegular_unboundedShiftADP : ¬ IsRegular unboundedShiftADP := fun hReg ↦ by
  obtain ⟨s, hs⟩ := isRegular_iff.mp hReg 0
  have hle := isGreedy_iff.mp hs (s + 1)
  simp only [unboundedShiftADP_apply, Nat.cast_add, Nat.cast_one] at hle; linarith

/-- Negative `[Nontrivial]` witness for `HasBellmanSup` on `ℝ`. -/
theorem not_hasBellmanSup_unboundedShiftADP : ¬ HasBellmanSup unboundedShiftADP := fun hSup ↦ by
  obtain ⟨w, hw⟩ := hasBellmanSup_iff.mp hSup 0
  obtain ⟨n, hn⟩ := exists_nat_gt w
  have hle : unboundedShiftADP n 0 ≤ w := hw.1 ⟨n, rfl⟩
  simp only [unboundedShiftADP_apply] at hle; linarith

/-- Negative `[Nontrivial]` witness for `IsADPBoundedAbove` on `ℝ`. -/
theorem not_isADPBoundedAbove_unboundedShiftADP : ¬ IsADPBoundedAbove unboundedShiftADP := by
  intro hBdd; obtain ⟨u, hu⟩ := isADPBoundedAbove_iff.mp hBdd
  obtain ⟨n, hn⟩ := exists_nat_gt (u / 2)
  have hle := hu n; simp only [unboundedShiftADP_apply] at hle; linarith

/-- Negative `[Nontrivial]` witness: translation `x ↦ x + 1` on `ℝ` is regular but not
well-posed. -/
def shiftOneADP : Unit → ℝ →o ℝ := fun _ ↦ ⟨fun x ↦ x + 1, fun _ _ h ↦ by linarith⟩
@[simp, grind =] theorem shiftOneADP_apply (u : Unit) (x : ℝ) : shiftOneADP u x = x + 1 := rfl

/-- Negative `[Nontrivial]` witness for `IsWellPosed` on `ℝ`. -/
theorem not_isWellPosed_shiftOneADP : ¬ IsWellPosed shiftOneADP := by
  intro hWP; obtain ⟨v, hv, _⟩ := isWellPosed_iff.mp hWP (); simp at hv

/-- Finite regular well-posed two-policy ADP on `ℝ` (`false ↦ 0` with fixed point `0`, and
expanding `true ↦ 2 * x + 1` with fixed point `-1`) lacking downward stability. -/
noncomputable def expandingADP : Bool → ℝ →o ℝ
  | false => ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
  | true => ⟨fun x ↦ 2 * x + 1, fun _ _ h ↦ by linarith⟩
@[simp, grind =] theorem expandingADP_false_apply (x : ℝ) : expandingADP false x = 0 := rfl
@[simp, grind =] theorem expandingADP_true_apply (x : ℝ) : expandingADP true x = 2 * x + 1 := rfl
theorem isRegular_expandingADP : IsRegular expandingADP := isRegular_iff.mpr fun x ↦
  (le_total (2 * x + 1) 0).elim
    (fun hle ↦ ⟨false, isGreedy_iff.mpr (by rintro (_ | _) <;> simp [hle])⟩)
    (fun hge ↦ ⟨true, isGreedy_iff.mpr (by rintro (_ | _) <;> simp [hge])⟩)
theorem isWellPosed_expandingADP : IsWellPosed expandingADP := by
  refine isWellPosed_iff.mpr ?_
  rintro (_ | _)
  · exact ⟨0, rfl, fun _ hy ↦ hy.symm⟩
  · exact ⟨-1, by simp only [expandingADP_true_apply]; ring,
      fun y hy ↦ by simp only [expandingADP_true_apply] at hy; linarith⟩

/-- Negative `[Nontrivial]` witness for `BellmanOptimalityPrinciple` on a finite regular well-posed
ADP on `ℝ` lacking downward stability. -/
theorem not_bellmanOptimalityPrinciple_expandingADP :
    ¬ BellmanOptimalityPrinciple expandingADP isWellPosed_expandingADP := by
  have hvStar : IsGreatest (lifetimeValues expandingADP) 0 :=
    ⟨mem_lifetimeValues_iff.mpr ⟨false, rfl⟩, fun v hv ↦ by
      rcases mem_lifetimeValues_iff.mp hv with ⟨_ | _, hfix⟩ <;>
        (simp only [expandingADP_false_apply, expandingADP_true_apply] at hfix; linarith)⟩
  rw [← satisfiesBellman_iff_bellmanOptimalityPrinciple isWellPosed_expandingADP hvStar]
  intro hBell
  have htrue_greedy : IsGreedy expandingADP 0 true :=
    isGreedy_iff.mpr (by rintro (_ | _) <;> simp)
  have heq : (1 : ℝ) = 0 := by
    simpa only [expandingADP_true_apply, mul_zero, zero_add] using
      htrue_greedy.isLUB.unique (satisfiesBellman_iff.mp hBell)
  norm_num at heq

/-- Negative `[Nontrivial]` witness for `FundamentalOptimalityHolds` on a finite regular well-posed
ADP on `ℝ` lacking downward stability. -/
theorem not_fundamentalOptimalityHolds_expandingADP :
    ¬ FundamentalOptimalityHolds expandingADP isWellPosed_expandingADP :=
  fun hFO ↦ not_bellmanOptimalityPrinciple_expandingADP hFO.bellmanOptimalityPrinciple

end Witnesses

end Papers.arxiv_2308_02148
