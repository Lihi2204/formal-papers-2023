module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhou Cai, "Local weighted topological
   pressure", arXiv:2307.08021, https://arxiv.org/abs/2307.08021, DOI:
   https://doi.org/10.1063/5.0195440. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ErgodicDisintegration
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.RomagnoliCoverEntropy
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.WeightedEquipartition
public import PaperLib.Dynamics.TopologicalEntropy.OpenCover
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import PaperLib.Dynamics.BirkhoffSum.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Definitions of Weighted and Local Weighted Topological Pressure

Foundational definitions, canonical factor-tower predicates, Carathéodory–Pesin premeasures, and
critical-exponent jump identities for weighted and local weighted topological pressure under
standard Lean axioms, following Section 2 of Fangzhou Cai, *Local weighted topological pressure*,
`arXiv:2307.08021` (J. Math. Phys. 2024).

## Main declarations

- `Papers.arxiv_2307_08021.IsFactorTower`, `Papers.arxiv_2307_08021.IsValidWeights`,
  `Papers.arxiv_2307_08021.weightPrefixSum`, `Papers.arxiv_2307_08021.weightedHorizon`
- `Papers.arxiv_2307_08021.weightedBowenBall`: $\mathbf{a}$-weighted Bowen ball
  $B_n^{\mathbf{a}}(x, \varepsilon)$
- `Papers.arxiv_2307_08021.weightedPressurePremeasure`,
  `Papers.arxiv_2307_08021.weightedPressureMeasure`,
  `Papers.arxiv_2307_08021.weightedScalePressure`,
  `Papers.arxiv_2307_08021.weightedPressure`: $\Lambda_{N,\varepsilon}^{\mathbf{a},s}(Z, f)$,
  $\Lambda_\varepsilon^{\mathbf{a},s}(Z, f)$, $P^{\mathbf{a}}(T_1, Z, \varepsilon, f)$, and
  $P^{\mathbf{a}}(T_1, Z, f)$
- `Papers.arxiv_2307_08021.avgWeightedPressureFnPremeasure`,
  `Papers.arxiv_2307_08021.avgWeightedPressurePremeasure`,
  `Papers.arxiv_2307_08021.avgWeightedPressureMeasure`,
  `Papers.arxiv_2307_08021.avgWeightedScalePressure`,
  `Papers.arxiv_2307_08021.avgWeightedPressure`: $W_{N,\varepsilon}^{\mathbf{a},s}(g)$,
  $W_{N,\varepsilon}^{\mathbf{a},s}(Z, f)$, $W_\varepsilon^{\mathbf{a},s}(Z, f)$,
  $P_W^{\mathbf{a}}(T_1, Z, \varepsilon, f)$, and $P_W^{\mathbf{a}}(T_1, Z, f)$
- `Papers.arxiv_2307_08021.tailCoverJoin`, `Papers.arxiv_2307_08021.weightedCoverJoin`,
  `Papers.arxiv_2307_08021.localWeightedPressurePremeasure`,
  `Papers.arxiv_2307_08021.localWeightedPressureMeasure`,
  `Papers.arxiv_2307_08021.localWeightedPressure`,
  `Papers.arxiv_2307_08021.avgLocalWeightedPressureFnPremeasure`,
  `Papers.arxiv_2307_08021.avgLocalWeightedPressurePremeasure`,
  `Papers.arxiv_2307_08021.avgLocalWeightedPressureMeasure`,
  `Papers.arxiv_2307_08021.avgLocalWeightedPressure`,
  `Papers.arxiv_2307_08021.coverOscillation`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.08021`):
- Lines 175–180 (standing tower setup and Definition 2.1): `IsFactorTower`, `IsValidWeights`,
  `weightedHorizon`, `weightedBowenBall`.
- Lines 184–212 (Definition 2.2): `weightedPressurePremeasure`, `weightedPressureMeasure`,
  `weightedScalePressure`, `weightedScalePressure_eq_sSup`, `weightedPressure`,
  `avgWeightedPressureFnPremeasure`, `avgWeightedPressurePremeasure`,
  `avgWeightedPressureMeasure`, `avgWeightedScalePressure`, `avgWeightedScalePressure_eq_sSup`,
  `avgWeightedPressure`.
- Lines 225–249 (Definition 2.4): `weightedCoverJoin`, `localWeightedPressurePremeasure`,
  `localWeightedPressureMeasure`, `localWeightedPressure`, `localWeightedPressure_eq_sSup`,
  `avgLocalWeightedPressureFnPremeasure`, `avgLocalWeightedPressurePremeasure`,
  `avgLocalWeightedPressureMeasure`, `avgLocalWeightedPressure`,
  `avgLocalWeightedPressure_eq_sSup`.
- Line 514 (cover oscillation $w_f$): `tailCoverJoin`, `coverOscillation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_08021

open Dynamics Filter Finset Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### Standing Factor-Tower and Weight Conventions -/

/-- A sequence of topological dynamical systems `(X i, T i)` indexed by `Fin (m + 1)` together
with composite maps `τ i : X 0 → X i` forms a *factor tower* if `τ 0 = id`, each `T i` is
continuous, each `τ i` is a continuous surjective factor map from `(X 0, T 0)` to `(X i, T i)`,
and for every `i ≤ j` there is a continuous surjective factor map `π : (X i, T i) → (X j, T j)`
with `τ j = π ∘ τ i`. -/
def IsFactorTower {m : ℕ} {X : Fin (m + 1) → Type*} [∀ i, TopologicalSpace (X i)]
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) : Prop :=
  τ 0 = id ∧
    (∀ i : Fin (m + 1), Continuous (T i)) ∧
    (∀ i : Fin (m + 1),
      Continuous (τ i) ∧ Function.Surjective (τ i) ∧ Function.Semiconj (τ i) (T 0) (T i)) ∧
    ∀ ⦃i j : Fin (m + 1)⦄, i ≤ j → ∃ π : X i → X j,
      Continuous π ∧ Function.Surjective π ∧ Function.Semiconj π (T i) (T j) ∧ τ j = π ∘ τ i

lemma isFactorTower_def {m : ℕ} {X : Fin (m + 1) → Type*} [∀ i, TopologicalSpace (X i)]
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) :
    IsFactorTower T τ = (τ 0 = id ∧
      (∀ i : Fin (m + 1), Continuous (T i)) ∧
      (∀ i : Fin (m + 1),
        Continuous (τ i) ∧ Function.Surjective (τ i) ∧ Function.Semiconj (τ i) (T 0) (T i)) ∧
      ∀ ⦃i j : Fin (m + 1)⦄, i ≤ j → ∃ π : X i → X j,
        Continuous π ∧ Function.Surjective π ∧ Function.Semiconj π (T i) (T j) ∧ τ j = π ∘ τ i) :=
  by rfl

@[simp, grind =]
lemma isFactorTower_iff {m : ℕ} {X : Fin (m + 1) → Type*} [∀ i, TopologicalSpace (X i)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} :
    IsFactorTower T τ ↔ τ 0 = id ∧
      (∀ i : Fin (m + 1), Continuous (T i)) ∧
      (∀ i : Fin (m + 1),
        Continuous (τ i) ∧ Function.Surjective (τ i) ∧ Function.Semiconj (τ i) (T 0) (T i)) ∧
      ∀ ⦃i j : Fin (m + 1)⦄, i ≤ j → ∃ π : X i → X j,
        Continuous π ∧ Function.Surjective π ∧ Function.Semiconj π (T i) (T j) ∧ τ j = π ∘ τ i :=
  by rfl

/-- The top factor map in a factor tower is the identity on `X 0`. -/
lemma IsFactorTower.tau_zero {m : ℕ} {X : Fin (m + 1) → Type*} [∀ i, TopologicalSpace (X i)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (h : IsFactorTower T τ) : τ 0 = id := h.1

/-- Every self-map `T i` in a factor tower is continuous. -/
lemma IsFactorTower.continuous_map {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i}
    (h : IsFactorTower T τ) (i : Fin (m + 1)) : Continuous (T i) := h.2.1 i

/-- Every composite factor map `τ i` in a factor tower is continuous. -/
lemma IsFactorTower.continuous_tau {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i}
    (h : IsFactorTower T τ) (i : Fin (m + 1)) : Continuous (τ i) := (h.2.2.1 i).1

/-- Every composite factor map `τ i` in a factor tower is surjective. -/
lemma IsFactorTower.surjective_tau {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i}
    (h : IsFactorTower T τ) (i : Fin (m + 1)) : Function.Surjective (τ i) := (h.2.2.1 i).2.1

/-- Every composite factor map `τ i` intertwines `T 0` and `T i`. -/
lemma IsFactorTower.semiconj_tau {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i}
    (h : IsFactorTower T τ) (i : Fin (m + 1)) : Function.Semiconj (τ i) (T 0) (T i) :=
  (h.2.2.1 i).2.2

/-- Stepwise factor maps `π r : (X r, T r) → (X (r + 1), T (r + 1))` induce a factor tower when
`τ 0 = id` and `τ (r + 1) = π r ∘ τ r`. -/
theorem IsFactorTower.of_stepFactors {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] {T : ∀ i, X i → X i} (hT : ∀ i, Continuous (T i))
    (π : ∀ (r : ℕ) (hr : r + 1 < m + 1), X ⟨r, Nat.lt_of_succ_lt hr⟩ → X ⟨r + 1, hr⟩)
    (hπ_cont : ∀ r hr, Continuous (π r hr))
    (hπ_surj : ∀ r hr, Function.Surjective (π r hr))
    (hπ_conj : ∀ r hr,
      Function.Semiconj (π r hr) (T ⟨r, Nat.lt_of_succ_lt hr⟩) (T ⟨r + 1, hr⟩))
    {τ : ∀ i, X 0 → X i} (hτ₀ : τ 0 = id)
    (hτ_step : ∀ (r : ℕ) (hr : r + 1 < m + 1),
      τ ⟨r + 1, hr⟩ = π r hr ∘ τ ⟨r, Nat.lt_of_succ_lt hr⟩) :
    IsFactorTower T τ := by
  have hfactor_nat : ∀ (k : ℕ) (hk : k < m + 1) (i : Fin (m + 1)), (i : ℕ) ≤ k →
      ∃ p : X i → X ⟨k, hk⟩,
        Continuous p ∧ Function.Surjective p ∧ Function.Semiconj p (T i) (T ⟨k, hk⟩) ∧
          τ ⟨k, hk⟩ = p ∘ τ i := by
    intro k
    induction k with
    | zero =>
      intro hk i hi
      have hi0 : i = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
      subst hi0
      exact ⟨id, continuous_id, surjective_id, fun _ ↦ rfl, rfl⟩
    | succ r ih =>
      intro hr i hi
      rcases eq_or_lt_of_le hi with h_eq | h_lt
      · have hi_eq : i = ⟨r + 1, hr⟩ := by ext; exact h_eq
        subst hi_eq
        exact ⟨id, continuous_id, surjective_id, fun _ ↦ rfl, rfl⟩
      · have hr' : r < m + 1 := Nat.lt_of_succ_lt hr
        obtain ⟨p, hp_c, hp_s, hp_conj, hp_τ⟩ := ih hr' i (Nat.le_of_lt_succ h_lt)
        refine ⟨π r hr ∘ p, (hπ_cont r hr).comp hp_c, (hπ_surj r hr).comp hp_s,
          (hπ_conj r hr).comp_left hp_conj, ?_⟩
        rw [hτ_step r hr, hp_τ, Function.comp_assoc]
  have hfactor : ∀ ⦃i j : Fin (m + 1)⦄, i ≤ j → ∃ p : X i → X j,
      Continuous p ∧ Function.Surjective p ∧ Function.Semiconj p (T i) (T j) ∧ τ j = p ∘ τ i :=
    fun i j hij ↦ hfactor_nat j.1 j.2 i hij
  refine ⟨hτ₀, hT, fun i ↦ ?_, hfactor⟩
  obtain ⟨p, hp_c, hp_s, hp_conj, hp_τ⟩ := hfactor (Fin.zero_le i)
  rw [hτ₀, Function.comp_id] at hp_τ
  exact hp_τ ▸ ⟨hp_c, hp_s, hp_conj⟩

/-- A weight vector `a : Fin (m + 1) → ℝ` is valid if `a 0 > 0` and `a i ≥ 0` for all `i`. -/
def IsValidWeights {m : ℕ} (a : Fin (m + 1) → ℝ) : Prop :=
  0 < a 0 ∧ ∀ i : Fin (m + 1), 0 ≤ a i

lemma isValidWeights_def {m : ℕ} (a : Fin (m + 1) → ℝ) :
    IsValidWeights a = (0 < a 0 ∧ ∀ i : Fin (m + 1), 0 ≤ a i) := by rfl

@[simp, grind =]
lemma isValidWeights_iff {m : ℕ} {a : Fin (m + 1) → ℝ} :
    IsValidWeights a ↔ 0 < a 0 ∧ ∀ i : Fin (m + 1), 0 ≤ a i := by rfl

/-- Prefix weight sum $a_0 + \dots + a_i$. -/
def weightPrefixSum {k : ℕ} (a : Fin k → ℝ) (i : Fin k) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· ≤ i), a j

lemma weightPrefixSum_def {k : ℕ} (a : Fin k → ℝ) (i : Fin k) :
    weightPrefixSum a i = ∑ j ∈ Finset.univ.filter (· ≤ i), a j := by rfl

@[grind =]
lemma weightPrefixSum_apply {k : ℕ} (a : Fin k → ℝ) (i : Fin k) :
    weightPrefixSum a i = ∑ j ∈ Finset.univ.filter (· ≤ i), a j := by rfl

@[simp]
lemma weightPrefixSum_zero {m : ℕ} (a : Fin (m + 1) → ℝ) :
    weightPrefixSum a 0 = a 0 := by
  rw [weightPrefixSum_apply]
  have h : Finset.univ.filter (· ≤ (0 : Fin (m + 1))) = {0} := by
    ext j; simp
  rw [h, Finset.sum_singleton]

lemma IsValidWeights.weightPrefixSum_pos {m : ℕ} {a : Fin (m + 1) → ℝ}
    (ha : IsValidWeights a) (i : Fin (m + 1)) : 0 < weightPrefixSum a i := by
  rw [weightPrefixSum_apply]
  have h0 : (0 : Fin (m + 1)) ∈ Finset.univ.filter (· ≤ i) := by simp
  exact lt_of_lt_of_le ha.1 (Finset.single_le_sum (fun j _ ↦ ha.2 j) h0)

/-- Weighted horizon $t_i(n) = \lceil (a_0 + \dots + a_i) n \rceil_+$. -/
noncomputable def weightedHorizon {k : ℕ} (a : Fin k → ℝ) (i : Fin k) (n : ℕ) : ℕ :=
  ⌈weightPrefixSum a i * (n : ℝ)⌉₊

lemma weightedHorizon_def {k : ℕ} (a : Fin k → ℝ) (i : Fin k) (n : ℕ) :
    weightedHorizon a i n = ⌈weightPrefixSum a i * (n : ℝ)⌉₊ := by rfl

@[grind =]
lemma weightedHorizon_apply {k : ℕ} (a : Fin k → ℝ) (i : Fin k) (n : ℕ) :
    weightedHorizon a i n = ⌈(∑ j ∈ Finset.univ.filter (· ≤ i), a j) * (n : ℝ)⌉₊ := by rfl

@[simp]
lemma weightedHorizon_zero_right {k : ℕ} (a : Fin k → ℝ) (i : Fin k) :
    weightedHorizon a i 0 = 0 := by
  simp [weightedHorizon_apply]

@[simp]
lemma weightedHorizon_zero_left {m : ℕ} (a : Fin (m + 1) → ℝ) (n : ℕ) :
    weightedHorizon a 0 n = ⌈a 0 * (n : ℝ)⌉₊ := by
  rw [weightedHorizon_def, weightPrefixSum_zero]

/-! ### Definition 2.1: Weighted Bowen Balls -/

/-- $\mathbf{a}$-weighted Bowen ball $B_n^{\mathbf{a}}(x, \varepsilon) := \{y \in X_0 :
\forall i,\, \forall j < \lceil (a_0 + \dots + a_i) n \rceil_+,\;
\mathrm{dist}(T_i^j(\tau_i x), T_i^j(\tau_i y)) < \varepsilon\}$. -/
def weightedBowenBall {m : ℕ} {X : Fin (m + 1) → Type*} [∀ i, PseudoMetricSpace (X i)]
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (n : ℕ) (x : X 0) (ε : ℝ) : Set (X 0) :=
  {y : X 0 | ∀ (i : Fin (m + 1)) (j : ℕ), j < weightedHorizon a i n →
    dist ((T i)^[j] (τ i x)) ((T i)^[j] (τ i y)) < ε}

lemma weightedBowenBall_def {m : ℕ} {X : Fin (m + 1) → Type*} [∀ i, PseudoMetricSpace (X i)]
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (n : ℕ) (x : X 0) (ε : ℝ) :
    weightedBowenBall T τ a n x ε =
      {y : X 0 | ∀ (i : Fin (m + 1)) (j : ℕ), j < weightedHorizon a i n →
        dist ((T i)^[j] (τ i x)) ((T i)^[j] (τ i y)) < ε} := by rfl

@[simp, grind =]
lemma mem_weightedBowenBall_iff {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i}
    {a : Fin (m + 1) → ℝ} {n : ℕ} {x y : X 0} {ε : ℝ} :
    y ∈ weightedBowenBall T τ a n x ε ↔
      ∀ (i : Fin (m + 1)) (j : ℕ), j < weightedHorizon a i n →
        dist ((T i)^[j] (τ i x)) ((T i)^[j] (τ i y)) < ε := by rfl

/-- Every center `x` belongs to its own weighted Bowen ball when `ε > 0`. -/
lemma self_mem_weightedBowenBall {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i)
    (a : Fin (m + 1) → ℝ) (n : ℕ) (x : X 0) {ε : ℝ} (hε : 0 < ε) :
    x ∈ weightedBowenBall T τ a n x ε := by
  simp [hε]

/-- Weighted Bowen balls are open whenever each `T i` and `τ i` is continuous. -/
theorem isOpen_weightedBowenBall {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i}
    (hT : ∀ i, Continuous (T i)) (hτ : ∀ i, Continuous (τ i))
    (a : Fin (m + 1) → ℝ) (n : ℕ) (x : X 0) (ε : ℝ) :
    IsOpen (weightedBowenBall T τ a n x ε) := by
  have heq : weightedBowenBall T τ a n x ε =
      ⋂ i : Fin (m + 1), ⋂ j ∈ Finset.range (weightedHorizon a i n),
        {y : X 0 | dist ((T i)^[j] (τ i x)) ((T i)^[j] (τ i y)) < ε} := by
    ext y; simp [mem_weightedBowenBall_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ (Finset.finite_toSet _).isOpen_biInter fun j _ ↦ ?_
  exact isOpen_lt (continuous_const.dist (((hT i).iterate j).comp (hτ i))) continuous_const

/-- Weighted Bowen balls expand monotonically with the radius `ε`. -/
lemma weightedBowenBall_mono_radius {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i)
    (a : Fin (m + 1) → ℝ) (n : ℕ) (x : X 0) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    weightedBowenBall T τ a n x ε₁ ⊆ weightedBowenBall T τ a n x ε₂ := by
  rw [weightedBowenBall_def, weightedBowenBall_def]
  exact fun _ hy i j hj ↦ (hy i j hj).trans_le hε

/-- Weighted Bowen balls shrink monotonically with the horizon `n` when weights are nonnegative. -/
lemma weightedBowenBall_anti_horizon {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i)
    {a : Fin (m + 1) → ℝ} (ha : ∀ i, 0 ≤ a i) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    (x : X 0) (ε : ℝ) :
    weightedBowenBall T τ a n₂ x ε ⊆ weightedBowenBall T τ a n₁ x ε := by
  rw [weightedBowenBall_def, weightedBowenBall_def]
  intro y hy i j hj
  have hsum : 0 ≤ weightPrefixSum a i := by
    rw [weightPrefixSum_def]; exact Finset.sum_nonneg fun k _ ↦ ha k
  have hle : weightedHorizon a i n₁ ≤ weightedHorizon a i n₂ := by
    rw [weightedHorizon_def, weightedHorizon_def]
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hsum)
  exact hy i j (hj.trans_le hle)

/-! ### Definition 2.2: Weighted and Average Weighted Topological Pressure -/

/-- Carathéodory–Pesin summand weight
$\exp\bigl(-s n + \frac{1}{a_0} \sup_{x \in A} S_{\lceil a_0 n \rceil_+} f(x)\bigr)$. -/
noncomputable def weightedTermCost {X₀ : Type*} (T₀ : X₀ → X₀) (a₀ s : ℝ) (f : X₀ → ℝ)
    (n : ℕ) (A : Set X₀) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-s * (n : ℝ) +
    (1 / a₀) * sSup ((birkhoffSum T₀ f ⌈a₀ * (n : ℝ)⌉₊) '' A)))

lemma weightedTermCost_def {X₀ : Type*} (T₀ : X₀ → X₀) (a₀ s : ℝ) (f : X₀ → ℝ)
    (n : ℕ) (A : Set X₀) :
    weightedTermCost T₀ a₀ s f n A =
      ENNReal.ofReal (Real.exp (-s * (n : ℝ) +
        (1 / a₀) * sSup ((birkhoffSum T₀ f ⌈a₀ * (n : ℝ)⌉₊) '' A))) := by rfl

@[simp, grind =]
lemma weightedTermCost_apply {X₀ : Type*} (T₀ : X₀ → X₀) (a₀ s : ℝ) (f : X₀ → ℝ)
    (n : ℕ) (A : Set X₀) :
    weightedTermCost T₀ a₀ s f n A =
      ENNReal.ofReal (Real.exp (-s * (n : ℝ) +
        (1 / a₀) * sSup ((birkhoffSum T₀ f ⌈a₀ * (n : ℝ)⌉₊) '' A))) := by rfl

lemma weightedTermCost_anti_exp {X₀ : Type*} (T₀ : X₀ → X₀) (a₀ : ℝ) {s₁ s₂ : ℝ}
    (hs : s₁ ≤ s₂) (f : X₀ → ℝ) (n : ℕ) (A : Set X₀) :
    weightedTermCost T₀ a₀ s₂ f n A ≤ weightedTermCost T₀ a₀ s₁ f n A := by
  simp only [weightedTermCost_apply]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

lemma weightedTermCost_shift_exp {X₀ : Type*} (T₀ : X₀ → X₀) (a₀ s₁ s₂ : ℝ) (f : X₀ → ℝ)
    {N n : ℕ} (hn : N ≤ n) (hs : s₁ ≤ s₂) (A : Set X₀) :
    weightedTermCost T₀ a₀ s₂ f n A ≤
      ENNReal.ofReal (Real.exp (-(s₂ - s₁) * (N : ℝ))) * weightedTermCost T₀ a₀ s₁ f n A := by
  simp only [weightedTermCost_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  nlinarith

lemma weightedTermCost_mul_shift_le {X₀ : Type*} (T₀ : X₀ → X₀) (a₀ s₁ s₂ : ℝ) (f : X₀ → ℝ)
    {N n : ℕ} (hn : N ≤ n) (hs : s₁ ≤ s₂) (A : Set X₀) :
    ENNReal.ofReal (Real.exp ((s₂ - s₁) * (N : ℝ))) * weightedTermCost T₀ a₀ s₂ f n A ≤
      weightedTermCost T₀ a₀ s₁ f n A := by
  simp only [weightedTermCost_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  nlinarith

/-- Countable Borel cover of `Z` by nonempty subsets of weighted Bowen balls of horizon `≥ N`
and radius `ε`. Empty slots are represented by `none`. -/
def IsBowenSubcover {m : ℕ} {X : Fin (m + 1) → Type*} [∀ i, PseudoMetricSpace (X i)]
    [MeasurableSpace (X 0)] (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (Z : Set (X 0)) (N : ℕ) (ε : ℝ) (c : ℕ → Option (ℕ × Set (X 0))) : Prop :=
  (∀ j n A, c j = some (n, A) → N ≤ n ∧ A.Nonempty ∧ MeasurableSet A ∧
    ∃ x : X 0, A ⊆ weightedBowenBall T τ a n x ε) ∧
  Z ⊆ ⋃ j : ℕ, Option.elim (c j) ∅ Prod.snd

lemma isBowenSubcover_def {m : ℕ} {X : Fin (m + 1) → Type*} [∀ i, PseudoMetricSpace (X i)]
    [MeasurableSpace (X 0)] (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (Z : Set (X 0)) (N : ℕ) (ε : ℝ) (c : ℕ → Option (ℕ × Set (X 0))) :
    IsBowenSubcover T τ a Z N ε c =
      ((∀ j n A, c j = some (n, A) → N ≤ n ∧ A.Nonempty ∧ MeasurableSet A ∧
        ∃ x : X 0, A ⊆ weightedBowenBall T τ a n x ε) ∧
      Z ⊆ ⋃ j : ℕ, Option.elim (c j) ∅ Prod.snd) := by rfl

@[simp, grind =]
lemma isBowenSubcover_iff {m : ℕ} {X : Fin (m + 1) → Type*} [∀ i, PseudoMetricSpace (X i)]
    [MeasurableSpace (X 0)] {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} {a : Fin (m + 1) → ℝ}
    {Z : Set (X 0)} {N : ℕ} {ε : ℝ} {c : ℕ → Option (ℕ × Set (X 0))} :
    IsBowenSubcover T τ a Z N ε c ↔
      (∀ j n A, c j = some (n, A) → N ≤ n ∧ A.Nonempty ∧ MeasurableSet A ∧
        ∃ x : X 0, A ⊆ weightedBowenBall T τ a n x ε) ∧
      Z ⊆ ⋃ j : ℕ, Option.elim (c j) ∅ Prod.snd := by rfl

/-- Fixed-horizon weighted pressure premeasure $\Lambda_{N,\varepsilon}^{\mathbf{a},s}(Z, f)$. -/
noncomputable def weightedPressurePremeasure {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (s : ℝ) (N : ℕ) (ε : ℝ)
    (f : X 0 → ℝ) : ℝ≥0∞ :=
  ⨅ (c : ℕ → Option (ℕ × Set (X 0))) (_ : IsBowenSubcover T τ a Z N ε c),
    ∑' j : ℕ, Option.elim (c j) 0 (fun p ↦ weightedTermCost (T 0) (a 0) s f p.1 p.2)

lemma weightedPressurePremeasure_def {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (s : ℝ) (N : ℕ) (ε : ℝ)
    (f : X 0 → ℝ) :
    weightedPressurePremeasure T τ a Z s N ε f =
      ⨅ (c : ℕ → Option (ℕ × Set (X 0))) (_ : IsBowenSubcover T τ a Z N ε c),
        ∑' j : ℕ, Option.elim (c j) 0 (fun p ↦ weightedTermCost (T 0) (a 0) s f p.1 p.2) := by
  rfl

lemma weightedPressurePremeasure_mono_horizon {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (s : ℝ) {N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) (ε : ℝ) (f : X 0 → ℝ) :
    weightedPressurePremeasure T τ a Z s N₁ ε f ≤
      weightedPressurePremeasure T τ a Z s N₂ ε f := by
  rw [weightedPressurePremeasure_def, weightedPressurePremeasure_def]
  exact iInf_mono fun c ↦ iInf_mono' fun hc ↦
    ⟨⟨fun j n A h ↦ ⟨hN.trans (hc.1 j n A h).1, (hc.1 j n A h).2⟩, hc.2⟩, le_rfl⟩

/-- Limiting weighted pressure Carathéodory content
$\Lambda_\varepsilon^{\mathbf{a},s}(Z, f) = \lim_{N \to \infty}
\Lambda_{N,\varepsilon}^{\mathbf{a},s}(Z, f)$. -/
noncomputable def weightedPressureMeasure {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (s : ℝ) (ε : ℝ)
    (f : X 0 → ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, weightedPressurePremeasure T τ a Z s (N + 1) ε f

lemma weightedPressureMeasure_def {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (s : ℝ) (ε : ℝ)
    (f : X 0 → ℝ) :
    weightedPressureMeasure T τ a Z s ε f =
      ⨆ N : ℕ, weightedPressurePremeasure T τ a Z s (N + 1) ε f := by rfl

/-- Monotone horizon limit $\lim_{N \to \infty} \Lambda_{N,\varepsilon}^{\mathbf{a},s}(Z, f) =
\Lambda_\varepsilon^{\mathbf{a},s}(Z, f)$. -/
theorem tendsto_weightedPressurePremeasure {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (s : ℝ) (ε : ℝ)
    (f : X 0 → ℝ) :
    Tendsto (fun N : ℕ ↦ weightedPressurePremeasure T τ a Z s N ε f)
      atTop (𝓝 (weightedPressureMeasure T τ a Z s ε f)) := by
  have hmono : Monotone (fun N : ℕ ↦ weightedPressurePremeasure T τ a Z s N ε f) :=
    fun _ _ h ↦ weightedPressurePremeasure_mono_horizon T τ a Z s h ε f
  have heq : (⨆ N : ℕ, weightedPressurePremeasure T τ a Z s N ε f) =
      weightedPressureMeasure T τ a Z s ε f := by
    rw [weightedPressureMeasure_def]
    refine le_antisymm (iSup_le fun N ↦ ?_) (iSup_le fun N ↦ le_iSup_of_le (N + 1) le_rfl)
    exact (hmono (Nat.le_add_right N 1)).trans
      (le_iSup (fun M : ℕ ↦ weightedPressurePremeasure T τ a Z s (M + 1) ε f) N)
  exact heq ▸ tendsto_atTop_iSup hmono

/-- Scale-$\varepsilon$ weighted topological pressure $P^{\mathbf{a}}(T_1, Z, \varepsilon, f)$,
valued in `EReal` so empty subsets (`⊥`) and infinite-entropy systems (`⊤`) carry no totalization
artifacts. -/
noncomputable def weightedScalePressure {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (ε : ℝ)
    (f : X 0 → ℝ) : EReal :=
  sInf {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ weightedPressureMeasure T τ a Z s ε f = 0}

lemma weightedScalePressure_def {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (ε : ℝ)
    (f : X 0 → ℝ) :
    weightedScalePressure T τ a Z ε f =
      sInf {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ weightedPressureMeasure T τ a Z s ε f = 0} :=
  by rfl

/-- $\mathbf{a}$-weighted topological pressure $P^{\mathbf{a}}(T_1, Z, f) =
\lim_{\varepsilon \to 0^+} P^{\mathbf{a}}(T_1, Z, \varepsilon, f)$. -/
noncomputable def weightedPressure {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (f : X 0 → ℝ) : EReal :=
  ⨆ (ε : ℝ) (_ : 0 < ε), weightedScalePressure T τ a Z ε f

lemma weightedPressure_def {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (f : X 0 → ℝ) :
    weightedPressure T τ a Z f = ⨆ (ε : ℝ) (_ : 0 < ε), weightedScalePressure T τ a Z ε f := by
  rfl

/-- Countable weighted Bowen cover $\{(n_j, A_j, c_j)\}_j$ dominating a function `g : X 0 → ℝ`
via $\sum_j c_j \mathbf{1}_{A_j} \ge g$. -/
def IsWeightedBowenCover {m : ℕ} {X : Fin (m + 1) → Type*} [∀ i, PseudoMetricSpace (X i)]
    [MeasurableSpace (X 0)] (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (g : X 0 → ℝ) (N : ℕ) (ε : ℝ) (c : ℕ → Option (ℕ × Set (X 0) × ℝ)) : Prop :=
  (∀ j n A w, c j = some (n, A, w) → N ≤ n ∧ 0 < w ∧ A.Nonempty ∧ MeasurableSet A ∧
    ∃ x : X 0, A ⊆ weightedBowenBall T τ a n x ε) ∧
  ∀ x : X 0, ENNReal.ofReal (g x) ≤
    ∑' j : ℕ, Option.elim (c j) 0
      (fun p ↦ p.2.1.indicator (fun _ ↦ ENNReal.ofReal p.2.2) x)

lemma isWeightedBowenCover_def {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (g : X 0 → ℝ) (N : ℕ) (ε : ℝ)
    (c : ℕ → Option (ℕ × Set (X 0) × ℝ)) :
    IsWeightedBowenCover T τ a g N ε c =
      ((∀ j n A w, c j = some (n, A, w) → N ≤ n ∧ 0 < w ∧ A.Nonempty ∧ MeasurableSet A ∧
        ∃ x : X 0, A ⊆ weightedBowenBall T τ a n x ε) ∧
      ∀ x : X 0, ENNReal.ofReal (g x) ≤
        ∑' j : ℕ, Option.elim (c j) 0
          (fun p ↦ p.2.1.indicator (fun _ ↦ ENNReal.ofReal p.2.2) x)) := by rfl

@[simp, grind =]
lemma isWeightedBowenCover_iff {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] {T : ∀ i, X i → X i}
    {τ : ∀ i, X 0 → X i} {a : Fin (m + 1) → ℝ} {g : X 0 → ℝ} {N : ℕ} {ε : ℝ}
    {c : ℕ → Option (ℕ × Set (X 0) × ℝ)} :
    IsWeightedBowenCover T τ a g N ε c ↔
      (∀ j n A w, c j = some (n, A, w) → N ≤ n ∧ 0 < w ∧ A.Nonempty ∧ MeasurableSet A ∧
        ∃ x : X 0, A ⊆ weightedBowenBall T τ a n x ε) ∧
      ∀ x : X 0, ENNReal.ofReal (g x) ≤
        ∑' j : ℕ, Option.elim (c j) 0
          (fun p ↦ p.2.1.indicator (fun _ ↦ ENNReal.ofReal p.2.2) x) := by rfl

/-- Functional average weighted pressure premeasure $W_{N,\varepsilon}^{\mathbf{a},s}(g)$. -/
noncomputable def avgWeightedPressureFnPremeasure {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (g : X 0 → ℝ) (s : ℝ) (N : ℕ) (ε : ℝ)
    (f : X 0 → ℝ) : ℝ≥0∞ :=
  ⨅ (c : ℕ → Option (ℕ × Set (X 0) × ℝ)) (_ : IsWeightedBowenCover T τ a g N ε c),
    ∑' j : ℕ, Option.elim (c j) 0
      (fun p ↦ ENNReal.ofReal p.2.2 * weightedTermCost (T 0) (a 0) s f p.1 p.2.1)

lemma avgWeightedPressureFnPremeasure_def {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (g : X 0 → ℝ) (s : ℝ) (N : ℕ) (ε : ℝ)
    (f : X 0 → ℝ) :
    avgWeightedPressureFnPremeasure T τ a g s N ε f =
      ⨅ (c : ℕ → Option (ℕ × Set (X 0) × ℝ)) (_ : IsWeightedBowenCover T τ a g N ε c),
        ∑' j : ℕ, Option.elim (c j) 0
          (fun p ↦ ENNReal.ofReal p.2.2 * weightedTermCost (T 0) (a 0) s f p.1 p.2.1) := by rfl

/-- Subset average weighted pressure premeasure
$W_{N,\varepsilon}^{\mathbf{a},s}(Z, f) := W_{N,\varepsilon}^{\mathbf{a},s}(\chi_Z)$. -/
noncomputable def avgWeightedPressurePremeasure {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (s : ℝ) (N : ℕ) (ε : ℝ)
    (f : X 0 → ℝ) : ℝ≥0∞ :=
  avgWeightedPressureFnPremeasure T τ a (Z.indicator fun _ ↦ (1 : ℝ)) s N ε f

lemma avgWeightedPressurePremeasure_def {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (s : ℝ) (N : ℕ) (ε : ℝ)
    (f : X 0 → ℝ) :
    avgWeightedPressurePremeasure T τ a Z s N ε f =
      avgWeightedPressureFnPremeasure T τ a (Z.indicator fun _ ↦ (1 : ℝ)) s N ε f := by rfl

lemma avgWeightedPressureFnPremeasure_mono_horizon {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (g : X 0 → ℝ) (s : ℝ) {N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) (ε : ℝ) (f : X 0 → ℝ) :
    avgWeightedPressureFnPremeasure T τ a g s N₁ ε f ≤
      avgWeightedPressureFnPremeasure T τ a g s N₂ ε f := by
  rw [avgWeightedPressureFnPremeasure_def, avgWeightedPressureFnPremeasure_def]
  exact iInf_mono fun c ↦ iInf_mono' fun hc ↦
    ⟨⟨fun j n A w h ↦ ⟨hN.trans (hc.1 j n A w h).1, (hc.1 j n A w h).2⟩, hc.2⟩, le_rfl⟩

/-- Limiting average weighted pressure content
$W_\varepsilon^{\mathbf{a},s}(Z, f) =
\lim_{N \to \infty} W_{N,\varepsilon}^{\mathbf{a},s}(Z, f)$. -/
noncomputable def avgWeightedPressureMeasure {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (s : ℝ) (ε : ℝ)
    (f : X 0 → ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, avgWeightedPressurePremeasure T τ a Z s (N + 1) ε f

lemma avgWeightedPressureMeasure_def {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (s : ℝ) (ε : ℝ)
    (f : X 0 → ℝ) :
    avgWeightedPressureMeasure T τ a Z s ε f =
      ⨆ N : ℕ, avgWeightedPressurePremeasure T τ a Z s (N + 1) ε f := by rfl

/-- Scale-$\varepsilon$ average weighted topological pressure
$P_W^{\mathbf{a}}(T_1, Z, \varepsilon, f)$. -/
noncomputable def avgWeightedScalePressure {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (ε : ℝ)
    (f : X 0 → ℝ) : EReal :=
  sInf {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ avgWeightedPressureMeasure T τ a Z s ε f = 0}

lemma avgWeightedScalePressure_def {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (ε : ℝ)
    (f : X 0 → ℝ) :
    avgWeightedScalePressure T τ a Z ε f =
      sInf {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧
        avgWeightedPressureMeasure T τ a Z s ε f = 0} := by rfl

/-- Average $\mathbf{a}$-weighted topological pressure
$P_W^{\mathbf{a}}(T_1, Z, f) = \lim_{\varepsilon \to 0^+} P_W^{\mathbf{a}}(T_1, Z, \varepsilon, f)$.
-/
noncomputable def avgWeightedPressure {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (f : X 0 → ℝ) : EReal :=
  ⨆ (ε : ℝ) (_ : 0 < ε), avgWeightedScalePressure T τ a Z ε f

lemma avgWeightedPressure_def {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (f : X 0 → ℝ) :
    avgWeightedPressure T τ a Z f =
      ⨆ (ε : ℝ) (_ : 0 < ε), avgWeightedScalePressure T τ a Z ε f := by rfl

/-! ### Definition 2.4: Local Weighted Topological Pressure for Open Covers -/

/-- Tail open-cover join $\bigvee_{j \ge i} \tau_j^{-1} \mathcal{U}_j$ on `X 0`. -/
def tailCoverJoin {m : ℕ} {X : Fin (m + 1) → Type*} (τ : ∀ i, X 0 → X i)
    (𝒰 : ∀ i, Set (Set (X i))) (i : Fin (m + 1)) : Set (Set (X 0)) :=
  {E : Set (X 0) | ∃ U : {j : Fin (m + 1) // i ≤ j} → Set (X 0),
    (∀ j, U j ∈ Dynamics.coverPreimage (τ j.1) (𝒰 j.1)) ∧
    E = ⋂ j : {j : Fin (m + 1) // i ≤ j}, U j}

lemma tailCoverJoin_def {m : ℕ} {X : Fin (m + 1) → Type*} (τ : ∀ i, X 0 → X i)
    (𝒰 : ∀ i, Set (Set (X i))) (i : Fin (m + 1)) :
    tailCoverJoin τ 𝒰 i =
      {E : Set (X 0) | ∃ U : {j : Fin (m + 1) // i ≤ j} → Set (X 0),
        (∀ j, U j ∈ Dynamics.coverPreimage (τ j.1) (𝒰 j.1)) ∧
        E = ⋂ j : {j : Fin (m + 1) // i ≤ j}, U j} := by rfl

@[simp, grind =]
lemma mem_tailCoverJoin_iff {m : ℕ} {X : Fin (m + 1) → Type*} {τ : ∀ i, X 0 → X i}
    {𝒰 : ∀ i, Set (Set (X i))} {i : Fin (m + 1)} {E : Set (X 0)} :
    E ∈ tailCoverJoin τ 𝒰 i ↔
      ∃ U : {j : Fin (m + 1) // i ≤ j} → Set (X 0),
        (∀ j, U j ∈ Dynamics.coverPreimage (τ j.1) (𝒰 j.1)) ∧
        E = ⋂ j : {j : Fin (m + 1) // i ≤ j}, U j := by rfl

/-- Weighted dynamical cover join
$\bigvee_{i=0}^{m} (\tau_i^{-1} \mathcal{U}_i)_0^{\lceil (a_0 + \dots + a_i) n \rceil_+ - 1}$. -/
def weightedCoverJoin {m : ℕ} {X : Fin (m + 1) → Type*} (T₀ : X 0 → X 0)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (𝒰 : ∀ i, Set (Set (X i))) (n : ℕ) :
    Set (Set (X 0)) :=
  {E : Set (X 0) | ∃ U : Fin (m + 1) → Set (X 0),
    (∀ i, U i ∈ Dynamics.dynSetCover T₀ (Dynamics.coverPreimage (τ i) (𝒰 i))
      (weightedHorizon a i n)) ∧
    E = ⋂ i : Fin (m + 1), U i}

lemma weightedCoverJoin_def {m : ℕ} {X : Fin (m + 1) → Type*} (T₀ : X 0 → X 0)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (𝒰 : ∀ i, Set (Set (X i))) (n : ℕ) :
    weightedCoverJoin T₀ τ a 𝒰 n =
      {E : Set (X 0) | ∃ U : Fin (m + 1) → Set (X 0),
        (∀ i, U i ∈ Dynamics.dynSetCover T₀ (Dynamics.coverPreimage (τ i) (𝒰 i))
          (weightedHorizon a i n)) ∧
        E = ⋂ i : Fin (m + 1), U i} := by rfl

@[simp, grind =]
lemma mem_weightedCoverJoin_iff {m : ℕ} {X : Fin (m + 1) → Type*} {T₀ : X 0 → X 0}
    {τ : ∀ i, X 0 → X i} {a : Fin (m + 1) → ℝ} {𝒰 : ∀ i, Set (Set (X i))} {n : ℕ}
    {E : Set (X 0)} :
    E ∈ weightedCoverJoin T₀ τ a 𝒰 n ↔
      ∃ U : Fin (m + 1) → Set (X 0),
        (∀ i, U i ∈ Dynamics.dynSetCover T₀ (Dynamics.coverPreimage (τ i) (𝒰 i))
          (weightedHorizon a i n)) ∧
        E = ⋂ i : Fin (m + 1), U i := by rfl

/-- Countable Borel cover of `Z` by nonempty subsets of atoms of `weightedCoverJoin` at horizons
`≥ N`. -/
def IsLocalCoverSubcover {m : ℕ} {X : Fin (m + 1) → Type*} [MeasurableSpace (X 0)]
    (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (𝒰 : ∀ i, Set (Set (X i)))
    (Z : Set (X 0)) (N : ℕ) (c : ℕ → Option (ℕ × Set (X 0))) : Prop :=
  (∀ j n A, c j = some (n, A) → N ≤ n ∧ A.Nonempty ∧ MeasurableSet A ∧
    ∃ E ∈ weightedCoverJoin T₀ τ a 𝒰 n, A ⊆ E) ∧
  Z ⊆ ⋃ j : ℕ, Option.elim (c j) ∅ Prod.snd

lemma isLocalCoverSubcover_def {m : ℕ} {X : Fin (m + 1) → Type*} [MeasurableSpace (X 0)]
    (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (𝒰 : ∀ i, Set (Set (X i)))
    (Z : Set (X 0)) (N : ℕ) (c : ℕ → Option (ℕ × Set (X 0))) :
    IsLocalCoverSubcover T₀ τ a 𝒰 Z N c =
      ((∀ j n A, c j = some (n, A) → N ≤ n ∧ A.Nonempty ∧ MeasurableSet A ∧
        ∃ E ∈ weightedCoverJoin T₀ τ a 𝒰 n, A ⊆ E) ∧
      Z ⊆ ⋃ j : ℕ, Option.elim (c j) ∅ Prod.snd) := by rfl

@[simp, grind =]
lemma isLocalCoverSubcover_iff {m : ℕ} {X : Fin (m + 1) → Type*} [MeasurableSpace (X 0)]
    {T₀ : X 0 → X 0} {τ : ∀ i, X 0 → X i} {a : Fin (m + 1) → ℝ} {𝒰 : ∀ i, Set (Set (X i))}
    {Z : Set (X 0)} {N : ℕ} {c : ℕ → Option (ℕ × Set (X 0))} :
    IsLocalCoverSubcover T₀ τ a 𝒰 Z N c ↔
      (∀ j n A, c j = some (n, A) → N ≤ n ∧ A.Nonempty ∧ MeasurableSet A ∧
        ∃ E ∈ weightedCoverJoin T₀ τ a 𝒰 n, A ⊆ E) ∧
      Z ⊆ ⋃ j : ℕ, Option.elim (c j) ∅ Prod.snd := by rfl

/-- Fixed-horizon local weighted pressure premeasure
$\Lambda_{N,\{\mathcal{U}_i\}}^{\mathbf{a},s}(Z, f)$ for open covers. -/
noncomputable def localWeightedPressurePremeasure {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (Z : Set (X 0)) (s : ℝ) (N : ℕ) (f : X 0 → ℝ) : ℝ≥0∞ :=
  ⨅ (c : ℕ → Option (ℕ × Set (X 0))) (_ : IsLocalCoverSubcover T₀ τ a 𝒰 Z N c),
    ∑' j : ℕ, Option.elim (c j) 0 (fun p ↦ weightedTermCost T₀ (a 0) s f p.1 p.2)

lemma localWeightedPressurePremeasure_def {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (Z : Set (X 0)) (s : ℝ) (N : ℕ) (f : X 0 → ℝ) :
    localWeightedPressurePremeasure T₀ τ a 𝒰 Z s N f =
      ⨅ (c : ℕ → Option (ℕ × Set (X 0))) (_ : IsLocalCoverSubcover T₀ τ a 𝒰 Z N c),
        ∑' j : ℕ, Option.elim (c j) 0 (fun p ↦ weightedTermCost T₀ (a 0) s f p.1 p.2) := by rfl

lemma localWeightedPressurePremeasure_mono_horizon {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (Z : Set (X 0)) (s : ℝ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (f : X 0 → ℝ) :
    localWeightedPressurePremeasure T₀ τ a 𝒰 Z s N₁ f ≤
      localWeightedPressurePremeasure T₀ τ a 𝒰 Z s N₂ f := by
  rw [localWeightedPressurePremeasure_def, localWeightedPressurePremeasure_def]
  exact iInf_mono fun d ↦ iInf_mono' fun hd ↦
    ⟨⟨fun j n A h ↦ ⟨hN.trans (hd.1 j n A h).1, (hd.1 j n A h).2⟩, hd.2⟩, le_rfl⟩

/-- Limiting local weighted pressure content
$\Lambda_{\{\mathcal{U}_i\}}^{\mathbf{a},s}(Z, f) =
\lim_{N \to \infty} \Lambda_{N,\{\mathcal{U}_i\}}^{\mathbf{a},s}(Z, f)$. -/
noncomputable def localWeightedPressureMeasure {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (Z : Set (X 0)) (s : ℝ) (f : X 0 → ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, localWeightedPressurePremeasure T₀ τ a 𝒰 Z s (N + 1) f

lemma localWeightedPressureMeasure_def {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (Z : Set (X 0)) (s : ℝ) (f : X 0 → ℝ) :
    localWeightedPressureMeasure T₀ τ a 𝒰 Z s f =
      ⨆ N : ℕ, localWeightedPressurePremeasure T₀ τ a 𝒰 Z s (N + 1) f := by rfl

/-- Local weighted topological pressure $P^{\mathbf{a}}(T_1, Z, \{\mathcal{U}_i\}, f)$ with
respect to open covers `𝒰`. -/
noncomputable def localWeightedPressure {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (Z : Set (X 0)) (f : X 0 → ℝ) : EReal :=
  sInf {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ localWeightedPressureMeasure T₀ τ a 𝒰 Z s f = 0}

lemma localWeightedPressure_def {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (Z : Set (X 0)) (f : X 0 → ℝ) :
    localWeightedPressure T₀ τ a 𝒰 Z f =
      sInf {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧
        localWeightedPressureMeasure T₀ τ a 𝒰 Z s f = 0} := by rfl

/-- Countable weighted cover $\{(n_j, A_j, c_j)\}_j$ refining `weightedCoverJoin` and dominating
`g : X 0 → ℝ`. -/
def IsWeightedLocalCover {m : ℕ} {X : Fin (m + 1) → Type*} [MeasurableSpace (X 0)]
    (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (𝒰 : ∀ i, Set (Set (X i)))
    (g : X 0 → ℝ) (N : ℕ) (c : ℕ → Option (ℕ × Set (X 0) × ℝ)) : Prop :=
  (∀ j n A w, c j = some (n, A, w) → N ≤ n ∧ 0 < w ∧ A.Nonempty ∧ MeasurableSet A ∧
    ∃ E ∈ weightedCoverJoin T₀ τ a 𝒰 n, A ⊆ E) ∧
  ∀ x : X 0, ENNReal.ofReal (g x) ≤
    ∑' j : ℕ, Option.elim (c j) 0
      (fun p ↦ p.2.1.indicator (fun _ ↦ ENNReal.ofReal p.2.2) x)

lemma isWeightedLocalCover_def {m : ℕ} {X : Fin (m + 1) → Type*} [MeasurableSpace (X 0)]
    (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (𝒰 : ∀ i, Set (Set (X i)))
    (g : X 0 → ℝ) (N : ℕ) (c : ℕ → Option (ℕ × Set (X 0) × ℝ)) :
    IsWeightedLocalCover T₀ τ a 𝒰 g N c =
      ((∀ j n A w, c j = some (n, A, w) → N ≤ n ∧ 0 < w ∧ A.Nonempty ∧ MeasurableSet A ∧
        ∃ E ∈ weightedCoverJoin T₀ τ a 𝒰 n, A ⊆ E) ∧
      ∀ x : X 0, ENNReal.ofReal (g x) ≤
        ∑' j : ℕ, Option.elim (c j) 0
          (fun p ↦ p.2.1.indicator (fun _ ↦ ENNReal.ofReal p.2.2) x)) := by rfl

@[simp, grind =]
lemma isWeightedLocalCover_iff {m : ℕ} {X : Fin (m + 1) → Type*} [MeasurableSpace (X 0)]
    {T₀ : X 0 → X 0} {τ : ∀ i, X 0 → X i} {a : Fin (m + 1) → ℝ} {𝒰 : ∀ i, Set (Set (X i))}
    {g : X 0 → ℝ} {N : ℕ} {c : ℕ → Option (ℕ × Set (X 0) × ℝ)} :
    IsWeightedLocalCover T₀ τ a 𝒰 g N c ↔
      (∀ j n A w, c j = some (n, A, w) → N ≤ n ∧ 0 < w ∧ A.Nonempty ∧ MeasurableSet A ∧
        ∃ E ∈ weightedCoverJoin T₀ τ a 𝒰 n, A ⊆ E) ∧
      ∀ x : X 0, ENNReal.ofReal (g x) ≤
        ∑' j : ℕ, Option.elim (c j) 0
          (fun p ↦ p.2.1.indicator (fun _ ↦ ENNReal.ofReal p.2.2) x) := by rfl

/-- Functional average local weighted pressure premeasure
$W_{N,\{\mathcal{U}_i\}}^{\mathbf{a},s}(g)$. -/
noncomputable def avgLocalWeightedPressureFnPremeasure {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (g : X 0 → ℝ) (s : ℝ) (N : ℕ) (f : X 0 → ℝ) : ℝ≥0∞ :=
  ⨅ (c : ℕ → Option (ℕ × Set (X 0) × ℝ)) (_ : IsWeightedLocalCover T₀ τ a 𝒰 g N c),
    ∑' j : ℕ, Option.elim (c j) 0
      (fun p ↦ ENNReal.ofReal p.2.2 * weightedTermCost T₀ (a 0) s f p.1 p.2.1)

lemma avgLocalWeightedPressureFnPremeasure_def {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (g : X 0 → ℝ) (s : ℝ) (N : ℕ) (f : X 0 → ℝ) :
    avgLocalWeightedPressureFnPremeasure T₀ τ a 𝒰 g s N f =
      ⨅ (c : ℕ → Option (ℕ × Set (X 0) × ℝ)) (_ : IsWeightedLocalCover T₀ τ a 𝒰 g N c),
        ∑' j : ℕ, Option.elim (c j) 0
          (fun p ↦ ENNReal.ofReal p.2.2 * weightedTermCost T₀ (a 0) s f p.1 p.2.1) := by rfl

/-- Subset average local weighted pressure premeasure
$W_{N,\{\mathcal{U}_i\}}^{\mathbf{a},s}(Z, f) :=
W_{N,\{\mathcal{U}_i\}}^{\mathbf{a},s}(\chi_Z)$. -/
noncomputable def avgLocalWeightedPressurePremeasure {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (Z : Set (X 0)) (s : ℝ) (N : ℕ) (f : X 0 → ℝ) : ℝ≥0∞ :=
  avgLocalWeightedPressureFnPremeasure T₀ τ a 𝒰 (Z.indicator fun _ ↦ (1 : ℝ)) s N f

lemma avgLocalWeightedPressurePremeasure_def {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (Z : Set (X 0)) (s : ℝ) (N : ℕ) (f : X 0 → ℝ) :
    avgLocalWeightedPressurePremeasure T₀ τ a 𝒰 Z s N f =
      avgLocalWeightedPressureFnPremeasure T₀ τ a 𝒰 (Z.indicator fun _ ↦ (1 : ℝ)) s N f := by rfl

lemma avgLocalWeightedPressureFnPremeasure_mono_horizon {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (g : X 0 → ℝ) (s : ℝ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (f : X 0 → ℝ) :
    avgLocalWeightedPressureFnPremeasure T₀ τ a 𝒰 g s N₁ f ≤
      avgLocalWeightedPressureFnPremeasure T₀ τ a 𝒰 g s N₂ f := by
  rw [avgLocalWeightedPressureFnPremeasure_def, avgLocalWeightedPressureFnPremeasure_def]
  exact iInf_mono fun d ↦ iInf_mono' fun hd ↦
    ⟨⟨fun j n A w h ↦ ⟨hN.trans (hd.1 j n A w h).1, (hd.1 j n A w h).2⟩, hd.2⟩, le_rfl⟩

/-- Limiting average local weighted pressure content
$W_{\{\mathcal{U}_i\}}^{\mathbf{a},s}(Z, f) =
\lim_{N \to \infty} W_{N,\{\mathcal{U}_i\}}^{\mathbf{a},s}(Z, f)$. -/
noncomputable def avgLocalWeightedPressureMeasure {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (Z : Set (X 0)) (s : ℝ) (f : X 0 → ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, avgLocalWeightedPressurePremeasure T₀ τ a 𝒰 Z s (N + 1) f

lemma avgLocalWeightedPressureMeasure_def {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (Z : Set (X 0)) (s : ℝ) (f : X 0 → ℝ) :
    avgLocalWeightedPressureMeasure T₀ τ a 𝒰 Z s f =
      ⨆ N : ℕ, avgLocalWeightedPressurePremeasure T₀ τ a 𝒰 Z s (N + 1) f := by rfl

/-- Average local weighted topological pressure
$P_W^{\mathbf{a}}(T_1, Z, \{\mathcal{U}_i\}, f)$ with respect to open covers `𝒰`. -/
noncomputable def avgLocalWeightedPressure {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (Z : Set (X 0)) (f : X 0 → ℝ) : EReal :=
  sInf {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ avgLocalWeightedPressureMeasure T₀ τ a 𝒰 Z s f = 0}

lemma avgLocalWeightedPressure_def {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (Z : Set (X 0)) (f : X 0 → ℝ) :
    avgLocalWeightedPressure T₀ τ a 𝒰 Z f =
      sInf {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧
        avgLocalWeightedPressureMeasure T₀ τ a 𝒰 Z s f = 0} := by rfl

/-! ### Critical-Exponent Jump Equivalences ($\inf \{s : M^s = 0\} = \sup \{s : M^s = \infty\}$) -/

private lemma sInf_eq_zero_eq_sSup_eq_top {M : ℝ → ℝ≥0∞}
    (hjump : ∀ ⦃s₁ s₂ : ℝ⦄, s₁ < s₂ → M s₁ < ⊤ → M s₂ = 0) :
    sInf {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ M s = 0} =
      sSup {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ M s = ⊤} := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt fun b hb ↦ ?_
    induction b using EReal.rec with
    | bot =>
      by_cases hex : ∃ s : ℝ, M s = ⊤
      · obtain ⟨s, hs⟩ := hex
        exact (EReal.bot_lt_coe s).trans_le (le_sSup ⟨s, rfl, hs⟩)
      · push Not at hex
        have hall : ∀ s : ℝ,
            sInf {x : EReal | ∃ t : ℝ, x = (t : EReal) ∧ M t = 0} ≤ s := fun s ↦
          sInf_le ⟨s, rfl, hjump (by linarith : s - 1 < s)
            (lt_top_iff_ne_top.mpr (hex (s - 1)))⟩
        have hle_bot : sInf {x : EReal | ∃ t : ℝ, x = (t : EReal) ∧ M t = 0} ≤ ⊥ := by
          generalize hu : sInf {x : EReal | ∃ t : ℝ, x = (t : EReal) ∧ M t = 0} = u at hall
          induction u using EReal.rec with
          | bot => exact le_rfl
          | coe r =>
            have hr := EReal.coe_le_coe_iff.mp (hall (r - 1))
            linarith
          | top =>
            exact absurd (hall 0) (not_le_of_gt (lt_top_iff_ne_top.mpr (EReal.coe_ne_top 0)))
        exact absurd (hb.trans_le hle_bot) (lt_irrefl ⊥)
    | coe r =>
      obtain ⟨s₀, hlt_er, hs₀⟩ := EReal.exists_between_coe_real hb
      have hrs₀ : r < s₀ := EReal.coe_lt_coe_iff.mp hlt_er
      let r' : ℝ := (r + s₀) / 2
      have hrr' : r < r' := by dsimp [r']; linarith
      have hr's₀ : r' < s₀ := by dsimp [r']; linarith
      have htop : M r' = ⊤ := by
        by_contra hne
        have hs₀_zero : M s₀ = 0 := hjump hr's₀ (lt_top_iff_ne_top.mpr hne)
        exact not_le_of_gt hs₀ (sInf_le ⟨s₀, rfl, hs₀_zero⟩)
      exact (EReal.coe_lt_coe_iff.mpr hrr').trans_le (le_sSup ⟨r', rfl, htop⟩)
    | top => exact absurd hb (not_lt_of_ge le_top)
  · refine sSup_le ?_
    rintro _ ⟨s₁, rfl, hs₁⟩
    refine le_sInf ?_
    rintro _ ⟨s₂, rfl, hs₂⟩
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    have h0 : M s₁ = 0 := hjump hlt (by rw [hs₂]; exact ENNReal.zero_lt_top)
    rw [hs₁] at h0
    exact ENNReal.top_ne_zero h0

private lemma jump_of_exp_decay (F : ℝ → ℕ → ℝ≥0∞)
    (hF_mono : ∀ s : ℝ, Monotone (F s))
    (hshift : ∀ (s₁ s₂ : ℝ) (N : ℕ), s₁ ≤ s₂ →
      ENNReal.ofReal (Real.exp ((s₂ - s₁) * (N : ℝ))) * F s₂ N ≤ F s₁ N)
    {s₁ s₂ : ℝ} (hlt : s₁ < s₂) (hfin : (⨆ N : ℕ, F s₁ (N + 1)) < ⊤) :
    (⨆ N : ℕ, F s₂ (N + 1)) = 0 := by
  have hshift_inv : ∀ N : ℕ, F s₂ N ≤
      ENNReal.ofReal (Real.exp (-(s₂ - s₁) * (N : ℝ))) * F s₁ N := fun N ↦ by
    have hinv : ENNReal.ofReal (Real.exp (-(s₂ - s₁) * (N : ℝ))) *
        ENNReal.ofReal (Real.exp ((s₂ - s₁) * (N : ℝ))) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      have hzero : -(s₂ - s₁) * (N : ℝ) + (s₂ - s₁) * (N : ℝ) = 0 := by ring
      rw [hzero, Real.exp_zero, ENNReal.ofReal_one]
    calc F s₂ N
        = (ENNReal.ofReal (Real.exp (-(s₂ - s₁) * (N : ℝ))) *
            ENNReal.ofReal (Real.exp ((s₂ - s₁) * (N : ℝ)))) * F s₂ N := by
          rw [hinv, one_mul]
      _ = ENNReal.ofReal (Real.exp (-(s₂ - s₁) * (N : ℝ))) *
            (ENNReal.ofReal (Real.exp ((s₂ - s₁) * (N : ℝ))) * F s₂ N) := mul_assoc _ _ _
      _ ≤ ENNReal.ofReal (Real.exp (-(s₂ - s₁) * (N : ℝ))) * F s₁ N :=
          mul_le_mul_right (hshift s₁ s₂ N hlt.le) _
  have hmono : ∀ N : ℕ, F s₂ (N + 1) ≤
      ENNReal.ofReal (Real.exp (-(s₂ - s₁) * ((N + 1 : ℕ) : ℝ))) *
        (⨆ M : ℕ, F s₁ (M + 1)) := fun N ↦
    (hshift_inv (N + 1)).trans (mul_le_mul_right (le_iSup (fun M ↦ F s₁ (M + 1)) N) _)
  have htend : Tendsto (fun N : ℕ ↦
      ENNReal.ofReal (Real.exp (-(s₂ - s₁) * ((N + 1 : ℕ) : ℝ))) *
        (⨆ M : ℕ, F s₁ (M + 1))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun N : ℕ ↦
        ENNReal.ofReal (Real.exp (-(s₂ - s₁) * ((N + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine (ENNReal.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp ?_)
      exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (sub_pos.mpr hlt))
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [zero_mul] using ENNReal.Tendsto.mul_const hexp (Or.inr hfin.ne)
  refine nonpos_iff_eq_zero.mp (le_of_forall_gt fun ε hε ↦ ?_)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 ε hε)
  refine lt_of_le_of_lt (iSup_le fun N ↦ ?_) (hN₀ N₀ le_rfl)
  by_cases hle : N ≤ N₀
  · exact (hF_mono s₂ (Nat.succ_le_succ hle)).trans (hmono N₀)
  · have hge : N₀ ≤ N := le_of_not_ge hle
    refine (hmono N).trans (mul_le_mul_left ?_ _)
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hcast : ((N₀ + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hge
    nlinarith

/-- Critical-exponent jump identity $\inf \{s : \Lambda_\varepsilon^{\mathbf{a},s}(Z, f) = 0\} =
\sup \{s : \Lambda_\varepsilon^{\mathbf{a},s}(Z, f) = +\infty\}$. -/
theorem weightedScalePressure_eq_sSup {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (ε : ℝ)
    (f : X 0 → ℝ) :
    weightedScalePressure T τ a Z ε f =
      sSup {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ weightedPressureMeasure T τ a Z s ε f = ⊤} := by
  rw [weightedScalePressure_def]
  refine sInf_eq_zero_eq_sSup_eq_top fun s₁ s₂ hlt hfin ↦ by
    rw [weightedPressureMeasure_def] at hfin ⊢
    refine jump_of_exp_decay (fun s N ↦ weightedPressurePremeasure T τ a Z s N ε f)
      (fun s _ _ hN ↦ weightedPressurePremeasure_mono_horizon T τ a Z s hN ε f)
      (fun t₁ t₂ N hs ↦ ?_) hlt hfin
    rw [weightedPressurePremeasure_def, weightedPressurePremeasure_def]
    refine le_iInf₂ fun c hc ↦ (mul_le_mul_right (iInf₂_le_of_le c hc le_rfl) _).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun j ↦ ?_
    cases hj : c j with
    | none => simp
    | some p =>
      exact weightedTermCost_mul_shift_le (T 0) (a 0) t₁ t₂ f (hc.1 j p.1 p.2 hj).1 hs p.2

/-- Critical-exponent jump identity $\inf \{s : W_\varepsilon^{\mathbf{a},s}(Z, f) = 0\} =
\sup \{s : W_\varepsilon^{\mathbf{a},s}(Z, f) = +\infty\}$. -/
theorem avgWeightedScalePressure_eq_sSup {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (ε : ℝ)
    (f : X 0 → ℝ) :
    avgWeightedScalePressure T τ a Z ε f =
      sSup {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧
        avgWeightedPressureMeasure T τ a Z s ε f = ⊤} := by
  rw [avgWeightedScalePressure_def]
  refine sInf_eq_zero_eq_sSup_eq_top fun s₁ s₂ hlt hfin ↦ by
    rw [avgWeightedPressureMeasure_def] at hfin ⊢
    refine jump_of_exp_decay (fun s N ↦ avgWeightedPressurePremeasure T τ a Z s N ε f)
      (fun s N₁ N₂ hN ↦ by
        dsimp only
        rw [avgWeightedPressurePremeasure_def, avgWeightedPressurePremeasure_def]
        exact avgWeightedPressureFnPremeasure_mono_horizon T τ a _ s hN ε f)
      (fun t₁ t₂ N hs ↦ ?_) hlt hfin
    rw [avgWeightedPressurePremeasure_def, avgWeightedPressurePremeasure_def,
      avgWeightedPressureFnPremeasure_def, avgWeightedPressureFnPremeasure_def]
    refine le_iInf₂ fun c hc ↦ (mul_le_mul_right (iInf₂_le_of_le c hc le_rfl) _).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun j ↦ ?_
    cases hj : c j with
    | none => simp
    | some p =>
      simp only [Option.elim]
      calc ENNReal.ofReal (Real.exp ((t₂ - t₁) * (N : ℝ))) *
              (ENNReal.ofReal p.2.2 * weightedTermCost (T 0) (a 0) t₂ f p.1 p.2.1)
          = ENNReal.ofReal p.2.2 *
              (ENNReal.ofReal (Real.exp ((t₂ - t₁) * (N : ℝ))) *
                weightedTermCost (T 0) (a 0) t₂ f p.1 p.2.1) := by ac_rfl
        _ ≤ ENNReal.ofReal p.2.2 * weightedTermCost (T 0) (a 0) t₁ f p.1 p.2.1 :=
            mul_le_mul_right (weightedTermCost_mul_shift_le (T 0) (a 0) t₁ t₂ f
              (hc.1 j p.1 p.2.1 p.2.2 hj).1 hs p.2.1) _

/-- Critical-exponent jump identity $\inf \{s : \Lambda_{\{\mathcal{U}_i\}}^{\mathbf{a},s}(Z, f)
= 0\} = \sup \{s : \Lambda_{\{\mathcal{U}_i\}}^{\mathbf{a},s}(Z, f) = +\infty\}$. -/
theorem localWeightedPressure_eq_sSup {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (Z : Set (X 0)) (f : X 0 → ℝ) :
    localWeightedPressure T₀ τ a 𝒰 Z f =
      sSup {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧
        localWeightedPressureMeasure T₀ τ a 𝒰 Z s f = ⊤} := by
  rw [localWeightedPressure_def]
  refine sInf_eq_zero_eq_sSup_eq_top fun s₁ s₂ hlt hfin ↦ by
    rw [localWeightedPressureMeasure_def] at hfin ⊢
    refine jump_of_exp_decay (fun s N ↦ localWeightedPressurePremeasure T₀ τ a 𝒰 Z s N f)
      (fun s _ _ hN ↦ localWeightedPressurePremeasure_mono_horizon T₀ τ a 𝒰 Z s hN f)
      (fun t₁ t₂ N hs ↦ ?_) hlt hfin
    rw [localWeightedPressurePremeasure_def, localWeightedPressurePremeasure_def]
    refine le_iInf₂ fun c hc ↦ (mul_le_mul_right (iInf₂_le_of_le c hc le_rfl) _).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun j ↦ ?_
    cases hj : c j with
    | none => simp
    | some p =>
      exact weightedTermCost_mul_shift_le T₀ (a 0) t₁ t₂ f (hc.1 j p.1 p.2 hj).1 hs p.2

/-- Critical-exponent jump identity $\inf \{s : W_{\{\mathcal{U}_i\}}^{\mathbf{a},s}(Z, f) = 0\} =
\sup \{s : W_{\{\mathcal{U}_i\}}^{\mathbf{a},s}(Z, f) = +\infty\}$. -/
theorem avgLocalWeightedPressure_eq_sSup {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (Z : Set (X 0)) (f : X 0 → ℝ) :
    avgLocalWeightedPressure T₀ τ a 𝒰 Z f =
      sSup {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧
        avgLocalWeightedPressureMeasure T₀ τ a 𝒰 Z s f = ⊤} := by
  rw [avgLocalWeightedPressure_def]
  refine sInf_eq_zero_eq_sSup_eq_top fun s₁ s₂ hlt hfin ↦ by
    rw [avgLocalWeightedPressureMeasure_def] at hfin ⊢
    refine jump_of_exp_decay (fun s N ↦ avgLocalWeightedPressurePremeasure T₀ τ a 𝒰 Z s N f)
      (fun s N₁ N₂ hN ↦ by
        dsimp only
        rw [avgLocalWeightedPressurePremeasure_def, avgLocalWeightedPressurePremeasure_def]
        exact avgLocalWeightedPressureFnPremeasure_mono_horizon T₀ τ a 𝒰 _ s hN f)
      (fun t₁ t₂ N hs ↦ ?_) hlt hfin
    rw [avgLocalWeightedPressurePremeasure_def, avgLocalWeightedPressurePremeasure_def,
      avgLocalWeightedPressureFnPremeasure_def, avgLocalWeightedPressureFnPremeasure_def]
    refine le_iInf₂ fun c hc ↦ (mul_le_mul_right (iInf₂_le_of_le c hc le_rfl) _).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun j ↦ ?_
    cases hj : c j with
    | none => simp
    | some p =>
      simp only [Option.elim]
      calc ENNReal.ofReal (Real.exp ((t₂ - t₁) * (N : ℝ))) *
              (ENNReal.ofReal p.2.2 * weightedTermCost T₀ (a 0) t₂ f p.1 p.2.1)
          = ENNReal.ofReal p.2.2 *
              (ENNReal.ofReal (Real.exp ((t₂ - t₁) * (N : ℝ))) *
                weightedTermCost T₀ (a 0) t₂ f p.1 p.2.1) := by ac_rfl
        _ ≤ ENNReal.ofReal p.2.2 * weightedTermCost T₀ (a 0) t₁ f p.1 p.2.1 :=
            mul_le_mul_right (weightedTermCost_mul_shift_le T₀ (a 0) t₁ t₂ f
              (hc.1 j p.1 p.2.1 p.2.2 hj).1 hs p.2.1) _

/-- Oscillation $w_f(\mathcal{V}) = \sup_{U \in \mathcal{V}} \sup_{x, y \in U} |f(x) - f(y)|$ of a
real-valued function `f` over a set family `𝒱`. -/
noncomputable def coverOscillation {α : Type*} (𝒱 : Set (Set α)) (f : α → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ U ∈ 𝒱, ∃ x ∈ U, ∃ y ∈ U, r = |f x - f y|}

lemma coverOscillation_def {α : Type*} (𝒱 : Set (Set α)) (f : α → ℝ) :
    coverOscillation 𝒱 f = sSup {r : ℝ | ∃ U ∈ 𝒱, ∃ x ∈ U, ∃ y ∈ U, r = |f x - f y|} := by rfl

lemma coverOscillation_nonneg {α : Type*} (𝒱 : Set (Set α)) (f : α → ℝ) :
    0 ≤ coverOscillation 𝒱 f := by
  rw [coverOscillation_def]
  by_cases hne : {r : ℝ | ∃ U ∈ 𝒱, ∃ x ∈ U, ∃ y ∈ U, r = |f x - f y|}.Nonempty
  · obtain ⟨_, U, hU, x, hx, _, _, rfl⟩ := hne
    by_cases hbdd : BddAbove {r : ℝ | ∃ U ∈ 𝒱, ∃ x ∈ U, ∃ y ∈ U, r = |f x - f y|}
    · exact le_csSup hbdd ⟨U, hU, x, hx, x, hx, by simp⟩
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

end Papers.arxiv_2307_08021
