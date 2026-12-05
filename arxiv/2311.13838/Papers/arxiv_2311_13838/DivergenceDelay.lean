module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Primal subgradient methods
   with predefined stepsizes", arXiv:2311.13838 (v1), https://arxiv.org/abs/2311.13838v1. Original
   paper copyright (c) 2023 Yurii Nesterov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import TauCeti.Analysis.Convex.Subdifferential
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.PSeries

/-!
# Convex Subgradients on Domains and Second-Order Divergence Delay

Shared domain-restricted convex subgradient predicates and the Section 5 second-order divergence
condition, divergence delay `a(k)`, active window start `k(N)`, and Example 3 scaling sequences
for `arXiv:2311.13838v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_13838.IsSubgradOn`: convex subgradient inequality
  `∀ y ∈ s, f x + g (y - x) ≤ f y` on `s : Set E`, bridged to `TauCeti.subdifferential` and
  `ConvexOn` Fréchet derivatives.
- `Papers.arxiv_2311_13838.IsSecondOrderDivergent`: condition `τ_k ≥ τ_{k+1} > 0` and
  `¬ Summable (fun k ↦ (τ k) ^ 2)`, implying first-order divergence `¬ Summable τ`.
- `Papers.arxiv_2311_13838.divDelay`, `Papers.arxiv_2311_13838.windowStart`: divergence delay
  `a(k)` and active window start `k(N) = max {k : k + a(k) ≤ N - 1}` with monotonicity and unit
  tail-energy bounds.
- `Papers.arxiv_2311_13838.constTauSeq`, `Papers.arxiv_2311_13838.harmonicSqrtTauSeq`:
  Example 3 scaling sequences `τ_k = 1 / √(N + 1)` and `τ_k = √(2 / (k + 1))` together with exact
  delay bounds and rate `(5.14)`.

## Source correspondence

- `main.tex`, Section 5 (lines 830–889, 976–988):
  - `\label{eq-TGrow}` `(5.6)`: `IsSecondOrderDivergent`,
    `IsSecondOrderDivergent.not_summable`.
  - `\label{def-DDelay}`, `\label{def-DD}` (Definition 1, `(5.7)`): `divDelay`,
    `one_le_sum_sq_divDelay`, `sum_sq_lt_one_of_lt_divDelay`, `divDelay_mono`.
  - `\label{def-KN}` `(5.11)`: `windowStart`, `windowStart_add_divDelay_le`,
    `one_le_sum_sq_Ico_windowStart`, `le_sum_half_step_sq_Ico_windowStart`.
  - `\label{eq-T2}`, `\label{def-T0}` `(5.8)`, `\label{def-T1}` `(5.9)` (Example 3, lines 857–882)
    and `\label{eq-HRate}` `(5.14)`: `constTauSeq`, `isSecondOrderDivergent_constTauSeq`,
    `divDelay_constTauSeq`, `harmonicSqrtTauSeq`, `isSecondOrderDivergent_harmonicSqrtTauSeq`,
    `harmonicSqrtPartialSum_one`, `harmonicSqrtPartialSum_two`,
    `strictMonoOn_harmonicSqrtDyadicDiff`, `divDelay_harmonicSqrtTauSeq_le`,
    `le_windowStart_harmonicSqrtTauSeq_two_mul`, `harmonicSqrt_step_windowStart_two_mul_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_13838

open Filter Finset Set
open scoped Topology

/-! ### Domain-restricted convex subgradients -/

section Subgradient

/-- Canonical bilinear pairing `(x, g) ↦ g x` between `E` and `StrongDual ℝ E`. -/
def strongDualPairing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →ₗ[ℝ] StrongDual ℝ E →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.coeLM ℝ).flip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp, grind =]
theorem strongDualPairing_apply (x : E) (g : StrongDual ℝ E) :
    strongDualPairing E x g = g x := by rfl

/-- `g : StrongDual ℝ E` is a convex subgradient of `f : E → ℝ` on `s : Set E` at `x` when
`f x + g (y - x) ≤ f y` for all `y ∈ s`. -/
def IsSubgradOn (s : Set E) (f : E → ℝ) (g : StrongDual ℝ E) (x : E) : Prop :=
  ∀ y ∈ s, f x + g (y - x) ≤ f y

/-- Definitional unfolding of `IsSubgradOn`. -/
theorem isSubgradOn_def (s : Set E) (f : E → ℝ) (g : StrongDual ℝ E) (x : E) :
    IsSubgradOn s f g x = (∀ y ∈ s, f x + g (y - x) ≤ f y) := by rfl

@[simp, grind =]
theorem isSubgradOn_iff {s : Set E} {f : E → ℝ} {g : StrongDual ℝ E} {x : E} :
    IsSubgradOn s f g x ↔ ∀ y ∈ s, f x + g (y - x) ≤ f y := by rfl

/-- Equivalence between `IsSubgradOn s f g x` (`x ∈ s`) and membership in `TauCeti.subdifferential`
of the indicator-extended function `z ↦ if z ∈ s then (f z : EReal) else ⊤`. -/
theorem isSubgradOn_iff_mem_subdifferential_ite {s : Set E} [DecidablePred (· ∈ s)] {f : E → ℝ}
    {g : StrongDual ℝ E} {x : E} (hx : x ∈ s) :
    IsSubgradOn s f g x ↔
      g ∈ TauCeti.subdifferential (strongDualPairing E)
        (fun z ↦ if z ∈ s then (f z : EReal) else ⊤) x := by
  have htau := TauCeti.mem_subdifferential_ite_iff (B := strongDualPairing E)
    (Ω := s) (u := f) (y := g) hx
  rw [htau, isSubgradOn_iff]
  simp only [strongDualPairing_apply]

/-- Any Fréchet derivative within a convex set `s` of a convex function `f` on `s` yields a
subgradient in `IsSubgradOn s f`. -/
theorem isSubgradOn_of_convexOn_hasFDerivWithinAt {s : Set E} {f : E → ℝ} {g : StrongDual ℝ E}
    {x : E} (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hg : HasFDerivWithinAt f g s x) :
    IsSubgradOn s f g x := by
  rw [isSubgradOn_iff]
  intro y hy
  by_cases hxy : y = x
  · simp [hxy]
  · have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [hasFDerivWithinAt_iff_isLittleO] at hg
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hc : 0 < ε / (2 * ‖y - x‖) := div_pos hε (by positivity)
    have hev := hg.bound hc
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    let t : ℝ := min (1 / 2) (δ / (2 * ‖y - x‖))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
    have ht_le : t ≤ 1 / 2 := min_le_left _ _
    have ht1 : 0 ≤ 1 - t := by linarith
    let z : E := (1 - t) • x + t • y
    have hz_mem : z ∈ s := hf.1 hx hy ht1 ht_pos.le (by ring)
    have hzx : z - x = t • (y - x) := by dsimp only [z]; module
    have hz_dist : dist z x < δ := by
      rw [dist_eq_norm, hzx, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      have htle : t ≤ δ / (2 * ‖y - x‖) := min_le_right _ _
      calc
        t * ‖y - x‖ ≤ δ / (2 * ‖y - x‖) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right htle hnorm_pos.le
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ
    have hb := hball hz_dist hz_mem
    rw [hzx, map_smul, smul_eq_mul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos] at hb
    have hconv := hf.2 hx hy ht1 ht_pos.le (by ring)
    simp only [smul_eq_mul] at hconv
    have hlow : -(ε / (2 * ‖y - x‖) * (t * ‖y - x‖)) ≤ f z - f x - t * g (y - x) :=
      neg_le_of_abs_le hb
    have hcancel : ε / (2 * ‖y - x‖) * (t * ‖y - x‖) = t * (ε / 2) := by field_simp
    rw [hcancel] at hlow
    have hmul : t * (f x + g (y - x)) ≤ t * (f y + ε / 2) := by
      change f z ≤ (1 - t) * f x + t * f y at hconv
      linarith
    have hle := le_of_mul_le_mul_left hmul ht_pos
    linarith

end Subgradient

/-! ### Second-order divergence condition, divergence delay `a(k)`, and window start `k(N)` -/

/-- Second-order divergence condition: `τ` is positive and antitone (`τ_k ≥ τ_{k+1} > 0`)
and `∑ τ_k^2 = +∞`. -/
def IsSecondOrderDivergent (τ : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < τ (k + 1) ∧ τ (k + 1) ≤ τ k) ∧ ¬ Summable (fun k : ℕ ↦ (τ k) ^ 2)

/-- Definitional unfolding of `IsSecondOrderDivergent`. -/
theorem isSecondOrderDivergent_def (τ : ℕ → ℝ) :
    IsSecondOrderDivergent τ =
      ((∀ k : ℕ, 0 < τ (k + 1) ∧ τ (k + 1) ≤ τ k) ∧ ¬ Summable (fun k : ℕ ↦ (τ k) ^ 2)) := by rfl

@[simp, grind =]
theorem isSecondOrderDivergent_iff {τ : ℕ → ℝ} :
    IsSecondOrderDivergent τ ↔
      (∀ k : ℕ, 0 < τ (k + 1) ∧ τ (k + 1) ≤ τ k) ∧ ¬ Summable (fun k : ℕ ↦ (τ k) ^ 2) := by rfl

/-- Strict positivity `0 < τ k` for all `k : ℕ` under `IsSecondOrderDivergent τ`. -/
theorem IsSecondOrderDivergent.pos {τ : ℕ → ℝ} (hτ : IsSecondOrderDivergent τ) (k : ℕ) :
    0 < τ k := by
  rw [isSecondOrderDivergent_iff] at hτ
  cases k with
  | zero => exact (hτ.1 0).1.trans_le (hτ.1 0).2
  | succ n => exact (hτ.1 n).1

/-- Antitonicity `Antitone τ` under `IsSecondOrderDivergent τ`. -/
theorem IsSecondOrderDivergent.antitone {τ : ℕ → ℝ} (hτ : IsSecondOrderDivergent τ) :
    Antitone τ := by
  rw [isSecondOrderDivergent_iff] at hτ
  exact antitone_nat_of_succ_le fun k ↦ (hτ.1 k).2

/-- Second-order divergence implies first-order divergence `¬ Summable τ`. -/
theorem IsSecondOrderDivergent.not_summable {τ : ℕ → ℝ} (hτ : IsSecondOrderDivergent τ) :
    ¬ Summable τ := by
  intro hsum
  apply (isSecondOrderDivergent_iff.mp hτ).2
  refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg (τ k)) (fun k ↦ ?_) (hsum.mul_left (τ 0))
  have hle : τ k ≤ τ 0 := hτ.antitone (Nat.zero_le k)
  have hpos : 0 ≤ τ k := (hτ.pos k).le
  simpa [sq] using mul_le_mul_of_nonneg_right hle hpos

private lemma exists_sum_Icc_sq_ge_one {τ : ℕ → ℝ} (hτ : IsSecondOrderDivergent τ) (k : ℕ) :
    ∃ a : ℕ, 1 ≤ ∑ i ∈ Finset.Icc k (k + a), (τ i) ^ 2 := by
  by_contra! hlt
  apply (isSecondOrderDivergent_iff.mp hτ).2
  refine summable_of_sum_range_le (c := (∑ i ∈ Finset.range k, (τ i) ^ 2) + 1)
    (fun i ↦ sq_nonneg (τ i)) fun n ↦ ?_
  by_cases hnk : n ≤ k
  · have hsub : ∑ i ∈ Finset.range n, (τ i) ^ 2 ≤ ∑ i ∈ Finset.range k, (τ i) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnk) fun _ _ _ ↦ sq_nonneg _
    linarith
  · push Not at hnk
    have hsplit : Finset.range n = Finset.range k ∪ Finset.Ico k n := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega)]
    have hIco : Finset.Ico k n = Finset.Icc k (k + (n - 1 - k)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco]
    linarith [hlt (n - 1 - k)]

/-- Divergence delay `a(k)` of degree two: the minimal nonnegative integer `a` such
that `∑_{i=k}^{k+a} τ_i^2 ≥ 1`, returning `0` if no such integer exists. -/
noncomputable def divDelay (τ : ℕ → ℝ) (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ a : ℕ, 1 ≤ ∑ i ∈ Finset.Icc k (k + a), (τ i) ^ 2 then Nat.find h else 0

/-- Defining threshold inequality `1 ≤ ∑_{i=k}^{k + a(k)} τ_i^2` for `divDelay`. -/
theorem one_le_sum_sq_divDelay {τ : ℕ → ℝ} (hτ : IsSecondOrderDivergent τ) (k : ℕ) :
    1 ≤ ∑ i ∈ Finset.Icc k (k + divDelay τ k), (τ i) ^ 2 := by
  classical
  have hex := exists_sum_Icc_sq_ge_one hτ k
  have hdef : divDelay τ k = Nat.find hex := by simp [divDelay, hex]
  rw [hdef]
  exact Nat.find_spec hex

/-- Minimality of `divDelay τ k`: for every `a < divDelay τ k`, `∑_{i=k}^{k+a} τ_i^2 < 1`. -/
theorem sum_sq_lt_one_of_lt_divDelay {τ : ℕ → ℝ} (hτ : IsSecondOrderDivergent τ) {k a : ℕ}
    (ha : a < divDelay τ k) :
    ∑ i ∈ Finset.Icc k (k + a), (τ i) ^ 2 < 1 := by
  classical
  have hex := exists_sum_Icc_sq_ge_one hτ k
  have hdef : divDelay τ k = Nat.find hex := by simp [divDelay, hex]
  rw [hdef] at ha
  exact not_le.mp (Nat.find_min hex ha)

/-- Upper bound criterion `divDelay τ k ≤ a` from `1 ≤ ∑_{i=k}^{k+a} τ_i^2`. -/
theorem divDelay_le_of_one_le_sum_sq {τ : ℕ → ℝ} (hτ : IsSecondOrderDivergent τ) {k a : ℕ}
    (hsum : 1 ≤ ∑ i ∈ Finset.Icc k (k + a), (τ i) ^ 2) :
    divDelay τ k ≤ a := by
  by_contra! hlt
  exact (sum_sq_lt_one_of_lt_divDelay hτ hlt).not_ge hsum

/-- Exact characterization `divDelay τ k = a` by threshold attainment and strict minimality. -/
theorem divDelay_eq_iff {τ : ℕ → ℝ} (hτ : IsSecondOrderDivergent τ) {k a : ℕ} :
    divDelay τ k = a ↔
      1 ≤ ∑ i ∈ Finset.Icc k (k + a), (τ i) ^ 2 ∧
        ∀ b < a, ∑ i ∈ Finset.Icc k (k + b), (τ i) ^ 2 < 1 := by
  constructor
  · rintro rfl
    exact ⟨one_le_sum_sq_divDelay hτ k, fun b hb ↦ sum_sq_lt_one_of_lt_divDelay hτ hb⟩
  · rintro ⟨hge, hlt⟩
    refine le_antisymm (divDelay_le_of_one_le_sum_sq hτ hge) ?_
    by_contra! hgt
    exact (hlt _ hgt).not_ge (one_le_sum_sq_divDelay hτ k)

private lemma sum_Icc_eq_sum_range (f : ℕ → ℝ) (k m : ℕ) :
    ∑ i ∈ Finset.Icc k (k + m), f i = ∑ j ∈ Finset.range (m + 1), f (k + j) := by
  induction m with
  | zero => simp
  | succ n ih =>
      have hIcc : Finset.Icc k (k + (n + 1)) = insert (k + (n + 1)) (Finset.Icc k (k + n)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      conv_rhs => rw [Finset.sum_range_succ]
      ring

/-- Monotonicity `a(k₁) ≤ a(k₂)` for `k₁ ≤ k₂` under `IsSecondOrderDivergent τ`. -/
theorem divDelay_mono {τ : ℕ → ℝ} (hτ : IsSecondOrderDivergent τ) :
    Monotone (divDelay τ) := by
  intro k₁ k₂ hk
  refine divDelay_le_of_one_le_sum_sq hτ ((one_le_sum_sq_divDelay hτ k₂).trans ?_)
  rw [sum_Icc_eq_sum_range _ k₁, sum_Icc_eq_sum_range _ k₂]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hle : τ (k₂ + j) ≤ τ (k₁ + j) := hτ.antitone (by omega)
  have hnn : 0 ≤ τ (k₂ + j) := (hτ.pos _).le
  exact pow_le_pow_left₀ hnn hle 2

/-- Active window start `k(N) = max {k ≥ 0 : k + a(k) ≤ N - 1}`, returning `0` when
`N < 1 + a(0)`. -/
noncomputable def windowStart (τ : ℕ → ℝ) (N : ℕ) : ℕ := by
  classical
  let S := (Finset.range N).filter fun k ↦ k + divDelay τ k ≤ N - 1
  exact if hS : S.Nonempty then S.max' hS else 0

private lemma windowStart_filter_nonempty (τ : ℕ → ℝ) {N : ℕ} (hN : 1 + divDelay τ 0 ≤ N) :
    ((Finset.range N).filter fun k ↦ k + divDelay τ k ≤ N - 1).Nonempty := by
  classical
  exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩

/-- Well-definedness bound `k(N) + a(k(N)) ≤ N - 1` whenever `N ≥ 1 + a(0)`. -/
theorem windowStart_add_divDelay_le (τ : ℕ → ℝ) {N : ℕ} (hN : 1 + divDelay τ 0 ≤ N) :
    windowStart τ N + divDelay τ (windowStart τ N) ≤ N - 1 := by
  classical
  have hne := windowStart_filter_nonempty τ hN
  have hdef : windowStart τ N =
      ((Finset.range N).filter fun k ↦ k + divDelay τ k ≤ N - 1).max' hne := by
    simp [windowStart, hne]
  have hmem := Finset.max'_mem _ hne
  rw [← hdef, Finset.mem_filter] at hmem
  exact hmem.2

/-- Strict upper bound `windowStart τ N < N` whenever `N ≥ 1 + a(0)`. -/
theorem windowStart_lt (τ : ℕ → ℝ) {N : ℕ} (hN : 1 + divDelay τ 0 ≤ N) :
    windowStart τ N < N := by
  have := windowStart_add_divDelay_le τ hN
  omega

/-- Maximality of `windowStart τ N`: any `k` with `k + a(k) ≤ N - 1` satisfies
`k ≤ windowStart τ N` whenever `N ≥ 1 + a(0)`. -/
theorem le_windowStart_of_add_divDelay_le (τ : ℕ → ℝ) {N k : ℕ} (hN : 1 + divDelay τ 0 ≤ N)
    (hk : k + divDelay τ k ≤ N - 1) :
    k ≤ windowStart τ N := by
  classical
  have hne := windowStart_filter_nonempty τ hN
  have hdef : windowStart τ N =
      ((Finset.range N).filter fun j ↦ j + divDelay τ j ≤ N - 1).max' hne := by
    simp [windowStart, hne]
  rw [hdef]
  exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩)

/-- Exact order characterization `k ≤ k(N) ↔ k + a(k) ≤ N - 1` under `IsSecondOrderDivergent τ`
and `N ≥ 1 + a(0)`. -/
theorem le_windowStart_iff {τ : ℕ → ℝ} (hτ : IsSecondOrderDivergent τ) {N k : ℕ}
    (hN : 1 + divDelay τ 0 ≤ N) :
    k ≤ windowStart τ N ↔ k + divDelay τ k ≤ N - 1 := by
  refine ⟨fun hle ↦ ?_, le_windowStart_of_add_divDelay_le τ hN⟩
  have hmono : divDelay τ k ≤ divDelay τ (windowStart τ N) := divDelay_mono hτ hle
  have hbound := windowStart_add_divDelay_le τ hN
  omega

/-- Unit tail-energy inequality `1 ≤ ∑_{k = k(N)}^{N - 1} τ_k^2` for `N ≥ 1 + a(0)`. -/
theorem one_le_sum_sq_Ico_windowStart {τ : ℕ → ℝ} (hτ : IsSecondOrderDivergent τ) {N : ℕ}
    (hN : 1 + divDelay τ 0 ≤ N) :
    1 ≤ ∑ k ∈ Finset.Ico (windowStart τ N) N, (τ k) ^ 2 := by
  refine (one_le_sum_sq_divDelay hτ (windowStart τ N)).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun _ _ _ ↦ sq_nonneg _
  simp only [Finset.mem_Icc] at hk
  simp only [Finset.mem_Ico]
  have hbound := windowStart_add_divDelay_le τ hN
  omega

/-- Scaled step-energy inequality `D ≤ (1 / 2) * ∑_{k = k(N)}^{N - 1} (√(2 D) * τ_k)^2` for
`0 ≤ D` and `N ≥ 1 + a(0)`. -/
theorem le_sum_half_step_sq_Ico_windowStart {τ : ℕ → ℝ} (hτ : IsSecondOrderDivergent τ) {D : ℝ}
    (hD : 0 ≤ D) {N : ℕ} (hN : 1 + divDelay τ 0 ≤ N) :
    D ≤ (1 / 2 : ℝ) * ∑ k ∈ Finset.Ico (windowStart τ N) N, (Real.sqrt (2 * D) * τ k) ^ 2 := by
  have h1 := one_le_sum_sq_Ico_windowStart hτ hN
  have hrew : (1 / 2 : ℝ) *
      ∑ k ∈ Finset.Ico (windowStart τ N) N, (Real.sqrt (2 * D) * τ k) ^ 2 =
      D * ∑ k ∈ Finset.Ico (windowStart τ N) N, (τ k) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hrew]
  nlinarith

/-! ### Example 3: constant and inverse-square-root scaling sequences -/

/-- Constant scaling sequence `τ_k = 1 / √(N + 1)`. -/
noncomputable def constTauSeq (N : ℕ) (_ : ℕ) : ℝ := 1 / Real.sqrt ((N : ℝ) + 1)

/-- Pointwise evaluation of `constTauSeq`. -/
theorem constTauSeq_apply (N k : ℕ) : constTauSeq N k = 1 / Real.sqrt ((N : ℝ) + 1) := by rfl

/-- `constTauSeq N` satisfies the second-order divergence condition. -/
theorem isSecondOrderDivergent_constTauSeq (N : ℕ) :
    IsSecondOrderDivergent (constTauSeq N) := by
  rw [isSecondOrderDivergent_iff]
  refine ⟨fun k ↦ ⟨by rw [constTauSeq_apply]; positivity, le_rfl⟩, ?_⟩
  intro hsum
  have hpos : (0 : ℝ) < (1 / Real.sqrt ((N : ℝ) + 1)) ^ 2 := by positivity
  have htend := hsum.tendsto_atTop_zero
  simp only [constTauSeq_apply] at htend
  exact hpos.ne' (tendsto_const_nhds_iff.mp htend)

/-- Exact divergence delay `divDelay (constTauSeq N) k = N`. -/
@[simp, grind =]
theorem divDelay_constTauSeq (N k : ℕ) : divDelay (constTauSeq N) k = N := by
  rw [divDelay_eq_iff (isSecondOrderDivergent_constTauSeq N)]
  have hsq : ∀ i : ℕ, (constTauSeq N i) ^ 2 = 1 / ((N : ℝ) + 1) := fun i ↦ by
    rw [constTauSeq_apply, div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hsum_eq : ∀ a : ℕ,
      ∑ i ∈ Finset.Icc k (k + a), (constTauSeq N i) ^ 2 = ((a : ℝ) + 1) / ((N : ℝ) + 1) := by
    intro a
    simp only [hsq, Finset.sum_const, Nat.card_Icc, show k + a + 1 - k = a + 1 by omega,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one_div]
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rw [hsum_eq N, div_self (by positivity)]
  · rw [hsum_eq b, div_lt_one (by positivity)]
    exact_mod_cast Nat.add_lt_add_right hb 1

/-- Harmonic square-root scaling sequence `τ_k = √(2 / (k + 1))`. -/
noncomputable def harmonicSqrtTauSeq (k : ℕ) : ℝ := Real.sqrt (2 / ((k : ℝ) + 1))

/-- Pointwise evaluation of `harmonicSqrtTauSeq`. -/
theorem harmonicSqrtTauSeq_apply (k : ℕ) :
    harmonicSqrtTauSeq k = Real.sqrt (2 / ((k : ℝ) + 1)) := by rfl

@[simp, grind =]
theorem harmonicSqrtTauSeq_sq (k : ℕ) : (harmonicSqrtTauSeq k) ^ 2 = 2 / ((k : ℝ) + 1) := by
  rw [harmonicSqrtTauSeq_apply]
  exact Real.sq_sqrt (by positivity)

/-- `harmonicSqrtTauSeq` satisfies the second-order divergence condition. -/
theorem isSecondOrderDivergent_harmonicSqrtTauSeq :
    IsSecondOrderDivergent harmonicSqrtTauSeq := by
  rw [isSecondOrderDivergent_iff]
  refine ⟨fun k ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [harmonicSqrtTauSeq_apply]
    positivity
  · rw [harmonicSqrtTauSeq_apply, harmonicSqrtTauSeq_apply]
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left zero_le_two (by positivity) ?_)
    exact_mod_cast Nat.le_add_right (k + 1) 1
  · intro hsum
    have h1 : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * (harmonicSqrtTauSeq k) ^ 2) :=
      hsum.mul_left (1 / 2 : ℝ)
    have h2 : (fun k : ℕ ↦ (1 / 2 : ℝ) * (harmonicSqrtTauSeq k) ^ 2) =
        fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ := by
      ext k; rw [harmonicSqrtTauSeq_sq]; ring
    rw [h2] at h1
    have h3 : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
      (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using h1)
    exact Real.not_summable_natCast_inv h3

/-- Partial sum `S_k = ∑_{i=0}^{k-1} τ_i^2` of `harmonicSqrtTauSeq`. -/
noncomputable def harmonicSqrtPartialSum (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, (harmonicSqrtTauSeq i) ^ 2

/-- Pointwise evaluation of `harmonicSqrtPartialSum`. -/
theorem harmonicSqrtPartialSum_def (k : ℕ) :
    harmonicSqrtPartialSum k = ∑ i ∈ Finset.range k, (harmonicSqrtTauSeq i) ^ 2 := by rfl

@[simp, grind =]
theorem harmonicSqrtPartialSum_one : harmonicSqrtPartialSum 1 = 2 := by
  rw [harmonicSqrtPartialSum_def, Finset.sum_range_one, harmonicSqrtTauSeq_sq]; norm_num

@[simp, grind =]
theorem harmonicSqrtPartialSum_two : harmonicSqrtPartialSum 2 = 3 := by
  rw [harmonicSqrtPartialSum_def, Finset.sum_range_succ, Finset.sum_range_one,
    harmonicSqrtTauSeq_sq, harmonicSqrtTauSeq_sq]
  norm_num

/-- Dyadic block identity `S_{2k} - S_k = ∑_{i=k}^{2k-1} τ_i^2`. -/
theorem harmonicSqrtPartialSum_two_mul_sub (k : ℕ) :
    harmonicSqrtPartialSum (2 * k) - harmonicSqrtPartialSum k =
      ∑ i ∈ Finset.Ico k (2 * k), (harmonicSqrtTauSeq i) ^ 2 := by
  rw [harmonicSqrtPartialSum_def, harmonicSqrtPartialSum_def,
    ← Finset.sum_Ico_eq_sub _ (by omega)]

/-- Strict monotonicity of the dyadic block `k ↦ S_{2k} - S_k` on `{k : ℕ | 1 ≤ k}`. -/
theorem strictMonoOn_harmonicSqrtDyadicDiff :
    StrictMonoOn (fun k : ℕ ↦ harmonicSqrtPartialSum (2 * k) - harmonicSqrtPartialSum k)
      (Set.Ici 1) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      harmonicSqrtPartialSum (2 * k) - harmonicSqrtPartialSum k <
        harmonicSqrtPartialSum (2 * (k + 1)) - harmonicSqrtPartialSum (k + 1) := by
    intro k _
    rw [harmonicSqrtPartialSum_two_mul_sub, harmonicSqrtPartialSum_two_mul_sub]
    have hsplit1 : Finset.Ico k (2 * k) = insert k (Finset.Ico (k + 1) (2 * k)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hsplit2 : Finset.Ico (k + 1) (2 * (k + 1)) =
        Finset.Ico (k + 1) (2 * k) ∪ {2 * k, 2 * k + 1} := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]; omega
    rw [hsplit1, Finset.sum_insert (by simp), hsplit2,
      Finset.sum_union (Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hi1 hi2; omega),
      Finset.sum_pair (by omega), harmonicSqrtTauSeq_sq, harmonicSqrtTauSeq_sq,
      harmonicSqrtTauSeq_sq]
    push_cast
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hdiff_pos : 0 < 2 / (2 * (k : ℝ) + 1) + 2 / (2 * (k : ℝ) + 1 + 1) - 2 / ((k : ℝ) + 1) := by
      have heq : 2 / (2 * (k : ℝ) + 1) + 2 / (2 * (k : ℝ) + 1 + 1) - 2 / ((k : ℝ) + 1) =
          1 / ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1)) := by
        field_simp; ring
      rw [heq]; positivity
    linarith
  intro a ha b _ hab
  induction b, hab using Nat.le_induction with
  | base => exact hstep a ha
  | succ m hm ih =>
      have hm1 : 1 ≤ m := le_trans ha (Nat.le_of_lt hm)
      exact (ih (Set.mem_Ici.mpr hm1)).trans (hstep m hm1)

@[simp, grind =]
theorem divDelay_harmonicSqrtTauSeq_zero : divDelay harmonicSqrtTauSeq 0 = 0 := by
  refine Nat.eq_zero_of_le_zero (divDelay_le_of_one_le_sum_sq
    isSecondOrderDivergent_harmonicSqrtTauSeq ?_)
  simp [harmonicSqrtTauSeq_sq]

/-- Delay upper bound `divDelay harmonicSqrtTauSeq k ≤ k - 1` for all `k ≥ 1`. -/
theorem divDelay_harmonicSqrtTauSeq_le {k : ℕ} (hk : 1 ≤ k) :
    divDelay harmonicSqrtTauSeq k ≤ k - 1 := by
  refine divDelay_le_of_one_le_sum_sq isSecondOrderDivergent_harmonicSqrtTauSeq ?_
  have hIcc : Finset.Icc k (k + (k - 1)) = Finset.Ico k (2 * k) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc, ← harmonicSqrtPartialSum_two_mul_sub]
  rcases eq_or_lt_of_le hk with rfl | hgt
  · rw [Nat.mul_one, harmonicSqrtPartialSum_two, harmonicSqrtPartialSum_one]; norm_num
  · have hmono := strictMonoOn_harmonicSqrtDyadicDiff (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hk) hgt
    simp only [Nat.mul_one, harmonicSqrtPartialSum_two, harmonicSqrtPartialSum_one] at hmono
    linarith

/-- Even-horizon window lower bound `M ≤ windowStart harmonicSqrtTauSeq (2 * M)` for `1 ≤ M`. -/
theorem le_windowStart_harmonicSqrtTauSeq_two_mul {M : ℕ} (hM : 1 ≤ M) :
    M ≤ windowStart harmonicSqrtTauSeq (2 * M) := by
  refine le_windowStart_of_add_divDelay_le harmonicSqrtTauSeq ?_ ?_
  · simp [divDelay_harmonicSqrtTauSeq_zero]; omega
  · have hd := divDelay_harmonicSqrtTauSeq_le hM
    omega

/-- Explicit step-size rate for `harmonicSqrtTauSeq` at even horizon `N = 2 * M` (`1 ≤ M`):
`√(2 D) * τ_{k(2M)} ≤ 2 * √D / √(M + 1)`. -/
theorem harmonicSqrt_step_windowStart_two_mul_le (D : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    Real.sqrt (2 * D) * harmonicSqrtTauSeq (windowStart harmonicSqrtTauSeq (2 * M)) ≤
      2 * Real.sqrt D / Real.sqrt ((M : ℝ) + 1) := by
  have hanti := isSecondOrderDivergent_harmonicSqrtTauSeq.antitone
    (le_windowStart_harmonicSqrtTauSeq_two_mul hM)
  have hmul := mul_le_mul_of_nonneg_left hanti (Real.sqrt_nonneg (2 * D))
  refine hmul.trans_eq ?_
  rw [harmonicSqrtTauSeq_apply, Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two,
    mul_comm (Real.sqrt 2) (Real.sqrt D)]
  calc
    Real.sqrt D * Real.sqrt 2 * (Real.sqrt 2 / Real.sqrt ((M : ℝ) + 1)) =
        (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt D / Real.sqrt ((M : ℝ) + 1) := by ring
    _ = 2 * Real.sqrt D / Real.sqrt ((M : ℝ) + 1) := by
        rw [Real.mul_self_sqrt zero_le_two]

end Papers.arxiv_2311_13838
