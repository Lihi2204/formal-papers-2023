module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roldan Pozo, "Approximation algorithms for
   k-median problems on complex networks: theory and practice", arXiv:2312.07644,
   https://arxiv.org/abs/2312.07644. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2312_07644.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3: SI Epidemic Propagation and Integration-by-Parts Equivalence

This module formalizes the deterministic Susceptible-Infected (SI) epidemic model equivalence for
the $k$-median problem from Section 3 (`main.tex:182-207`) of Roldan Pozo, *"Approximation
algorithms for k-median problems on complex networks: theory and practice"* (`arXiv:2312.07644`),
under standard Lean axioms.

## Main definitions

- `siStep`, `siInfected`, `siCount`: unit-transmission deterministic SI contagion starting from a
  seed set `S`, with `siCount G S t = I(t)` counting infected vertices at discrete time `t`.

## Main results

- `siInfected_eq_filter_dist_le`: at discrete step `t`, the infected set is exactly
  `{v ∈ V | d(v, S) ≤ t}`.
- `card_setShell_eq_siCount_sub`: `|N^{(t)}(S)| = I(t) - I(t - 1)` for `t ≥ 1` (`main.tex:187`).
- `farness_add_sum_siCount`, `farness_cast_eq_card_mul_diam_sub_sum_siCount`: exact discrete
  summation-by-parts identity `F(S) = |V| · D - ∑_{t=0}^{D-1} I_S(t)` (discrete counterpart of
  `eqn:FSV1`–`eqn:FSV2`).
- `isKMedianSolution_iff_maximizes_sum_siCount`: a `k`-element set `S` solves the $k$-median
  problem iff it maximizes `∑_{t=0}^{D-1} I_S(t)` (`main.tex:202-207`).
- `continuous_farness_integration_by_parts`, `continuous_farness_eq_card_mul_diam_sub_integral`,
  `continuous_farness_le_iff_integral_ge`: continuous integration-by-parts identities
  (`eqn:FSV1`, `eqn:FSV2`, `eqn:FSV3`, `main.tex:196-206`).
-/

public section

open Finset MeasureTheory SimpleGraph

namespace Papers.arxiv_2312_07644

/-! ### Discrete SI contagion and summation by parts -/

section DiscreteSI

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One discrete step of unit-probability SI propagation: every currently infected vertex remains
infected and transmits to all of its neighbors (`main.tex:185`). -/
def siStep (A : Finset V) : Finset V :=
  A ∪ A.biUnion (fun u ↦ G.neighborFinset u)

/-- Set of infected vertices at discrete time `t` starting from seed set `S`. -/
def siInfected (S : Finset V) (t : ℕ) : Finset V :=
  (siStep G)^[t] S

/-- Number of infected vertices `I(t)` at discrete time `t` starting from seed set `S`
(`main.tex:182, 187`). -/
def siCount (S : Finset V) (t : ℕ) : ℕ :=
  (siInfected G S t).card

/-- At time `0`, the infected set is the initial seed set `S`. -/
@[simp]
theorem siInfected_zero (S : Finset V) : siInfected G S 0 = S := by rfl

/-- At time `0`, `I(0) = |S|` (`main.tex:182`). -/
@[simp]
theorem siCount_zero (S : Finset V) : siCount G S 0 = S.card := by rfl

/-- Step recurrence for `siInfected`. -/
theorem siInfected_succ (S : Finset V) (t : ℕ) :
    siInfected G S (t + 1) = siStep G (siInfected G S t) :=
  Function.iterate_succ_apply' (siStep G) t S

end DiscreteSI

section DiscreteSIConnected

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In a connected graph, the infected set at time `t` from nonempty seed `S` is exactly the
closed distance-`t` ball `{v ∈ V | d(v, S) ≤ t}`. -/
theorem siInfected_eq_filter_dist_le (hG : G.Connected)
    {S : Finset V} (hS : S.Nonempty) (t : ℕ) :
    siInfected G S t = Finset.univ.filter (fun v ↦ vertexSetDist G v S ≤ t) := by
  induction t with
  | zero =>
    ext v
    simp only [siInfected_zero, Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero,
      vertexSetDist_eq_zero_iff hG hS]
  | succ t ih =>
    rw [siInfected_succ, ih]
    ext v
    simp only [siStep, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro (hvt | ⟨w, hwt, hadj⟩)
      · exact Nat.le_succ_of_le hvt
      · exact (vertexSetDist_le_add_one_of_adj hG hadj.symm hS).trans (Nat.add_le_add_right hwt 1)
    · intro hv
      by_cases hle : vertexSetDist G v S ≤ t
      · exact Or.inl hle
      · right
        have heq : vertexSetDist G v S = t + 1 := by omega
        obtain ⟨w, hadj, hw⟩ := exists_adj_vertexSetDist_eq hG hS heq
        exact ⟨w, hw.le, hadj.symm⟩

/-- At time `t = diam(G)`, every vertex of a connected graph is infected: `I(D) = |V|`. -/
theorem siCount_diam (hG : G.Connected) {S : Finset V}
    (hS : S.Nonempty) : siCount G S G.diam = Fintype.card V := by
  unfold siCount
  rw [siInfected_eq_filter_dist_le hG hS]
  have hEq : Finset.univ.filter (fun v ↦ vertexSetDist G v S ≤ G.diam) = Finset.univ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact vertexSetDist_le_diam hG v hS
  rw [hEq, Finset.card_univ]

/-- Disjoint decomposition `I_{≤ t+1} = I_{≤ t} ∪ N^{(t+1)}(S)` in a connected graph. -/
theorem siInfected_succ_eq_union_setShell
    (hG : G.Connected) {S : Finset V} (hS : S.Nonempty) (t : ℕ) :
    siInfected G S (t + 1) = siInfected G S t ∪ setShell G (t + 1) S := by
  rw [siInfected_eq_filter_dist_le hG hS (t + 1), siInfected_eq_filter_dist_le hG hS t]
  ext v
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_setShell_iff]
  omega

/-- `siInfected G S t` and `setShell G (t + 1) S` are disjoint. -/
theorem disjoint_siInfected_setShell (hG : G.Connected)
    {S : Finset V} (hS : S.Nonempty) (t : ℕ) :
    Disjoint (siInfected G S t) (setShell G (t + 1) S) := by
  rw [siInfected_eq_filter_dist_le hG hS t, Finset.disjoint_left]
  intro v hv1 hv2
  have h1 : vertexSetDist G v S ≤ t := (Finset.mem_filter.mp hv1).2
  have h2 : vertexSetDist G v S = t + 1 := (mem_setShell_iff G).mp hv2
  omega

/-- Additive form of Eq. (`main.tex:187`): `I(t) + |N^{(t+1)}(S)| = I(t + 1)`. -/
theorem siCount_add_card_setShell (hG : G.Connected)
    {S : Finset V} (hS : S.Nonempty) (t : ℕ) :
    siCount G S t + (setShell G (t + 1) S).card = siCount G S (t + 1) := by
  unfold siCount
  rw [siInfected_succ_eq_union_setShell hG hS t,
    Finset.card_union_of_disjoint (disjoint_siInfected_setShell hG hS t)]

/-- Monotonicity of `I(t)` in time `t`. -/
theorem siCount_mono (hG : G.Connected) {S : Finset V}
    (hS : S.Nonempty) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) : siCount G S t₁ ≤ siCount G S t₂ := by
  unfold siCount
  rw [siInfected_eq_filter_dist_le hG hS t₁, siInfected_eq_filter_dist_le hG hS t₂]
  refine Finset.card_le_card fun v hv ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact hv.trans hle

/-- Equation `main.tex:187`: for every discrete step `t ≥ 1`,
`|N^{(t)}(S)| = I(t) - I(t - 1)`. -/
theorem card_setShell_eq_siCount_sub (hG : G.Connected)
    {S : Finset V} (hS : S.Nonempty) {t : ℕ} (ht : 1 ≤ t) :
    (setShell G t S).card = siCount G S t - siCount G S (t - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Nat.add_sub_cancel]
  have h := siCount_add_card_setShell hG hS m
  omega

private theorem sum_weighted_setShell_add_sum_siCount
    (hG : G.Connected) {S : Finset V} (hS : S.Nonempty) (m : ℕ) :
    (∑ p ∈ Finset.range (m + 1), p * (setShell G p S).card) +
      (∑ t ∈ Finset.range m, siCount G S t) = m * siCount G S m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ (fun p ↦ p * (setShell G p S).card) (m + 1),
      Finset.sum_range_succ (fun t ↦ siCount G S t) m]
    have hstep := siCount_add_card_setShell hG hS m
    have hlin :
        ((∑ p ∈ Finset.range (m + 1), p * (setShell G p S).card) +
          (m + 1) * (setShell G (m + 1) S).card) +
        ((∑ t ∈ Finset.range m, siCount G S t) + siCount G S m) =
        ((∑ p ∈ Finset.range (m + 1), p * (setShell G p S).card) +
          (∑ t ∈ Finset.range m, siCount G S t)) +
        (m + 1) * (setShell G (m + 1) S).card + siCount G S m := by ring
    rw [hlin, ih, ← hstep]
    ring

/-- Exact discrete summation-by-parts identity relating farness to cumulative SI infection counts
(discrete analogue of `eqn:FSV1`–`eqn:FSV2`, `main.tex:196-201`):
`F(S) + ∑_{t=0}^{D-1} I_S(t) = |V| · D`. -/
theorem farness_add_sum_siCount (hG : G.Connected)
    {S : Finset V} (hS : S.Nonempty) :
    farness G S + ∑ t ∈ Finset.range G.diam, siCount G S t = Fintype.card V * G.diam := by
  rw [farness_eq_sum_card_setShell hG hS, sum_weighted_setShell_add_sum_siCount hG hS G.diam,
    siCount_diam hG hS, Nat.mul_comm]

/-- Real-valued discrete summation-by-parts identity (`main.tex:200`):
`F(S) = |V| · D - ∑_{t=0}^{D-1} I_S(t)`. -/
theorem farness_cast_eq_card_mul_diam_sub_sum_siCount
    (hG : G.Connected) {S : Finset V} (hS : S.Nonempty) :
    (farness G S : ℝ) =
      (Fintype.card V : ℝ) * (G.diam : ℝ) -
        ∑ t ∈ Finset.range G.diam, (siCount G S t : ℝ) := by
  have hnat : (farness G S : ℝ) + ∑ t ∈ Finset.range G.diam, (siCount G S t : ℝ) =
      (Fintype.card V : ℝ) * (G.diam : ℝ) := by
    exact_mod_cast farness_add_sum_siCount hG hS
  linarith

/-- Discrete SI–$k$-median equivalence (`main.tex:202-207`): for a connected graph and `1 ≤ k`,
a `k`-element set `S` is a $k$-median solution iff it maximizes the cumulative infected count
`∑_{t=0}^{D-1} I_S(t)` over all `k`-element subsets. -/
theorem isKMedianSolution_iff_maximizes_sum_siCount
    (hG : G.Connected) {k : ℕ} (hk : 1 ≤ k) {S : Finset V} :
    IsKMedianSolution G k S ↔
      S.card = k ∧
        ∀ T : Finset V, T.card = k →
          ∑ t ∈ Finset.range G.diam, siCount G T t ≤ ∑ t ∈ Finset.range G.diam, siCount G S t := by
  rw [isKMedianSolution_iff]
  constructor
  · rintro ⟨hS, hmin⟩
    refine ⟨hS, fun T hT ↦ ?_⟩
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hFS := farness_add_sum_siCount hG hSne
    have hFT := farness_add_sum_siCount hG hTne
    have hle := hmin T hT
    omega
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, fun T hT ↦ ?_⟩
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hFS := farness_add_sum_siCount hG hSne
    have hFT := farness_add_sum_siCount hG hTne
    have hle := hmax T hT
    omega

end DiscreteSIConnected

/-! ### Continuous integration-by-parts formulation (`eqn:FSV1`–`eqn:FSV3`) -/

section ContinuousSI

/-- Equation `eqn:FSV1` (`main.tex:198`): integration by parts for a differentiable infection
trajectory `I` with integrable derivative `I'` on `[0, D]`:
`∫_0^D t · I'(t) dt = D · I(D) - ∫_0^D I(t) dt`. -/
theorem continuous_farness_integration_by_parts {D : ℝ} {I I' : ℝ → ℝ}
    (hI : ∀ t ∈ Set.uIcc 0 D, HasDerivAt I (I' t) t)
    (hI' : IntervalIntegrable I' volume 0 D) :
    ∫ t in (0 : ℝ)..D, t * I' t = D * I D - ∫ t in (0 : ℝ)..D, I t := by
  have hu : ∀ t ∈ Set.uIcc (0 : ℝ) D, HasDerivAt (fun x : ℝ ↦ x) 1 t :=
    fun t _ ↦ hasDerivAt_id t
  have hu' : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 D :=
    intervalIntegrable_const
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hI hu' hI'
  simpa only [zero_mul, sub_zero, one_mul] using hibp

/-- Equation `eqn:FSV2` (`main.tex:200`): when the infection saturates the network at time `D`
(`I(D) = |V|`), `∫_0^D t · I'(t) dt = |V| · D - ∫_0^D I(t) dt`. -/
theorem continuous_farness_eq_card_mul_diam_sub_integral {D n : ℝ} {I I' : ℝ → ℝ}
    (hI : ∀ t ∈ Set.uIcc 0 D, HasDerivAt I (I' t) t)
    (hI' : IntervalIntegrable I' volume 0 D) (hD : I D = n) :
    ∫ t in (0 : ℝ)..D, t * I' t = n * D - ∫ t in (0 : ℝ)..D, I t := by
  rw [continuous_farness_integration_by_parts hI hI', hD, mul_comm]

/-- Equation `eqn:FSV3` (`main.tex:202-207`): among smooth infection trajectories saturating the
same network (`I₁(D) = I₂(D) = n`), minimizing `∫_0^D t · I'(t) dt` is equivalent to maximizing
`∫_0^D I(t) dt`. -/
theorem continuous_farness_le_iff_integral_ge {D n : ℝ} {I₁ I₁' I₂ I₂' : ℝ → ℝ}
    (hI₁ : ∀ t ∈ Set.uIcc 0 D, HasDerivAt I₁ (I₁' t) t)
    (hI₁' : IntervalIntegrable I₁' volume 0 D) (hD₁ : I₁ D = n)
    (hI₂ : ∀ t ∈ Set.uIcc 0 D, HasDerivAt I₂ (I₂' t) t)
    (hI₂' : IntervalIntegrable I₂' volume 0 D) (hD₂ : I₂ D = n) :
    (∫ t in (0 : ℝ)..D, t * I₁' t) ≤ (∫ t in (0 : ℝ)..D, t * I₂' t) ↔
      (∫ t in (0 : ℝ)..D, I₂ t) ≤ (∫ t in (0 : ℝ)..D, I₁ t) := by
  rw [continuous_farness_eq_card_mul_diam_sub_integral hI₁ hI₁' hD₁,
    continuous_farness_eq_card_mul_diam_sub_integral hI₂ hI₂' hD₂]
  constructor <;> intro h <;> linarith

end ContinuousSI

end Papers.arxiv_2312_07644
