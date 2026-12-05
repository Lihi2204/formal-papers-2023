module
/- Source paper attribution (adapted work): Authors: K. G. Bakshi, S. Sinha.
Title: "On Zero-Sum Two Person Perfect Information Stochastic Games", arXiv:2302.07151 (v1),
https://arxiv.org/abs/2302.07151v1. Copyright © 2023 K. G. Bakshi, S. Sinha. License: Creative
Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode; Section 5 disclaimer of
warranties, provided "as is" without warranties of any kind). Adaptation notice: AI-generated
Lean 4 formalization adapted and modified from the source preprint; no endorsement is implied. -/

public import Papers.arxiv_2302_07151.MainResult

/-!
# Numerical Examples & Counterexample Witnesses for Undiscounted PISGs

Formalization of Section 5 (Examples 1 and 2, including the misprinted strategies noted in
`README.md` under `## Formalization Notes`), the Section 3 Lemma 3.1 diagonal-stitching
counterexample and strict disproof, and the Section 3 2×2 submatrix saddle-point counterexample for
K. G. Bakshi and S. Sinha, *"On Zero-Sum Two Person Perfect Information Stochastic Games"*,
`arXiv:2302.07151v1`:

1. **Section 5, Example 1** (`pisgEx1Q`, `pisgEx1R`, `pisgEx1FStar`, `pisgEx1GStar`, `pisgEx1F1`):
   A three-state non-stopping PISG where Player I controls states `0, 1` (states `1, 2` in the
   paper) and Player II controls state `2` (state `3` in the paper). We verify that
   `(f*, g*) = ((0, 0, 0), (0, 0, 0))` induces stationary distribution `(2/9, 1/3, 4/9)` and is an
   optimal pure stationary strategy pair over all behavioral strategies with exact game value
   `φ = (25/9, 25/9, 25/9)` (`2.778` in the paper), while the misprinted strategy
   `f₁ = (0, 1, unit)` (`{(1,0), (0,1), 1}` at `PISG.tex:477`) against `g*` yields constant payoff
   `13/6 < 25/9`.
2. **Section 5, Example 2** (`pisgEx2Q`, `pisgEx2R`, `pisgEx2F0`, `pisgEx2G0`, `pisgEx2GStar`,
   `pisgEx2G1`):
   A four-state non-stopping PISG where Player I controls states `0, 1` and Player II controls
   states `2, 3`. We verify that `(f₀, g₀)` yields long-run average payoff `91/16 = 5.6875`, the
   misprinted strategy `g₁ = (unit, unit, 0, 1)` (`{1, 1, (1,0), (0,1)}` at `PISG.tex:643`)
   against `f₀` yields constant payoff `51/10 > 0`, and the true optimal pure stationary saddle
   point is `(f₀, g*)` with `g* = (0, 0, 1, 0)` and exact game value `φ = (0, 0, 0, 0)`.
3. **Section 3, Lemma 3.1 counterexample and strict disproof**
   (`lemma31_diagonal_stitch_counterexample`, `lemma31_hypotheses_nonvacuous`, `lemma31_disproof`):
   A three-state PISG showing that combining per-initial-state optimal strategies `(f_t, g_t)`
   satisfying only the one-sided inequality `φ(t, f_t, g_t) ≤ φ(t, f_t, g)` into the diagonal
   pair `(f*(t), g*(t)) = (f_t(t), g_t(t))` can yield a strictly suboptimal strategy (`φ = 10 > 0`),
   together with a four-state PISG satisfying all Section 3 standing hypotheses (`S₁ = {3}` and
   `S₂ = {0, 1, 2}` both nonempty, uniform non-dummy action cardinality `d = 2`) that strictly
   refutes Lemma 3.1's conclusion Eq. (3.13).
4. **Section 3, 2×2 submatrix pure saddle-point counterexample**
   (`submatrix_twoByTwo_saddle_counterexample`):
   A three-state PISG with `S₁ = {0}` and `S₂ = {1, 2}` exhibiting pure stationary strategies
   `f₁, f₂` and `g₁, g₂` whose `2 × 2` payoff submatrix at initial state `0` is `[[1, 0], [0, 1]]`,
   refuting the claim (`PISG.tex:216-304`) that every `2 × 2` submatrix of the pure-stationary
   payoff matrix has a pure saddle point.

## Main declarations

* `Papers.arxiv_2302_07151.pisgEx1A`, `Papers.arxiv_2302_07151.pisgEx1B`,
  `Papers.arxiv_2302_07151.pisgEx1Q`, `Papers.arxiv_2302_07151.pisgEx1R`,
  `Papers.arxiv_2302_07151.pisgEx1FStar`, `Papers.arxiv_2302_07151.pisgEx1GStar`,
  `Papers.arxiv_2302_07151.pisgEx1F1`,
  `Papers.arxiv_2302_07151.isSGTransitionLaw_pisgEx1Q`,
  `Papers.arxiv_2302_07151.isPerfectInfoSG_pisgEx1`,
  `Papers.arxiv_2302_07151.pisgEx1_optimal_and_value`,
  `Papers.arxiv_2302_07151.pisgEx1_printed_f1_payoff`.
* `Papers.arxiv_2302_07151.pisgEx2A`, `Papers.arxiv_2302_07151.pisgEx2B`,
  `Papers.arxiv_2302_07151.pisgEx2Q`, `Papers.arxiv_2302_07151.pisgEx2R`,
  `Papers.arxiv_2302_07151.pisgEx2F0`, `Papers.arxiv_2302_07151.pisgEx2G0`,
  `Papers.arxiv_2302_07151.pisgEx2GStar`, `Papers.arxiv_2302_07151.pisgEx2G1`,
  `Papers.arxiv_2302_07151.isSGTransitionLaw_pisgEx2Q`,
  `Papers.arxiv_2302_07151.isPerfectInfoSG_pisgEx2`,
  `Papers.arxiv_2302_07151.pisgEx2_initial_pair_payoff`,
  `Papers.arxiv_2302_07151.pisgEx2_printed_g1_payoff`,
  `Papers.arxiv_2302_07151.pisgEx2_optimal_and_value`.
* `Papers.arxiv_2302_07151.pisgLemma31B`,
  `Papers.arxiv_2302_07151.lemma31_diagonal_stitch_counterexample`,
  `Papers.arxiv_2302_07151.pisgLemma31DisproofA`,
  `Papers.arxiv_2302_07151.pisgLemma31DisproofB`,
  `Papers.arxiv_2302_07151.lemma31_hypotheses_nonvacuous`,
  `Papers.arxiv_2302_07151.lemma31_disproof`.
* `Papers.arxiv_2302_07151.pisgSubmatrixA`, `Papers.arxiv_2302_07151.pisgSubmatrixB`,
  `Papers.arxiv_2302_07151.submatrix_twoByTwo_saddle_counterexample`.
* `Papers.arxiv_2302_07151.pisg_standing_hypotheses_nonvacuous`.

## Source correspondence

* Section 5, Example 1 of `arXiv:2302.07151v1`: `pisgEx1Q`, `pisgEx1R`, `pisgEx1F1`,
  `isSGTransitionLaw_pisgEx1Q`, `isPerfectInfoSG_pisgEx1`, `pisgEx1_optimal_and_value`,
  `pisgEx1_printed_f1_payoff`.
* Section 5, Example 2 of `arXiv:2302.07151v1`: `pisgEx2Q`, `pisgEx2R`, `pisgEx2G1`,
  `isSGTransitionLaw_pisgEx2Q`, `isPerfectInfoSG_pisgEx2`, `pisgEx2_initial_pair_payoff`,
  `pisgEx2_printed_g1_payoff`, `pisgEx2_optimal_and_value`.
* Section 3, Lemma 3.1 of `arXiv:2302.07151v1` (`PISG.tex:306-327`):
  `lemma31_diagonal_stitch_counterexample`, `lemma31_hypotheses_nonvacuous`, `lemma31_disproof`.
* Section 3, `2 × 2` submatrix saddle-point claim of `arXiv:2302.07151v1` (`PISG.tex:216-304`):
  `submatrix_twoByTwo_saddle_counterexample`.

## Formalization notes

See `Papers/arxiv_2302_07151/README.md` (`## Formalization Notes`) for the exact rational values
and strategy labels in Examples 1 and 2, the missing saddle-point hypothesis in Lemma 3.1, and the
non-separability of stationary distributions across `2 × 2` strategy submatrices.
-/

public section

namespace Papers.arxiv_2302_07151

open Finset Matrix ProbabilityTheory

section PoissonHelper

universe u

private lemma sgLimitingAvgPayoff_pureStationary_eq_of_poisson {S : Type u} [Fintype S]
    {A B : S → Type u} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    {q : ∀ s, A s → B s → S → ℝ} (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ)
    (f : ∀ s, A s) (g : ∀ s, B s) (φ h : S → ℝ)
    (hinv : ∀ u : S, (∑ s' : S, q u (f u) (g u) s' * φ s') = φ u)
    (hpoisson : ∀ u : S, r u (f u) (g u) + (∑ s' : S, q u (f u) (g u) s' * h s') - h u = φ u)
    (s : S) :
    sgLimitingAvgPayoff hq r s (isSGBehavioral₁_pure f) (isSGBehavioral₂_pure g) = φ s := by
  classical
  rw [sgLimitingAvgPayoff_pureStationary_eq_cesaro]
  let Q := sgPolicyMatrix q (sgPureStationary f) (sgPureStationary g)
  let rVec := sgPolicyReward r (sgPureStationary f) (sgPureStationary g)
  have hQ := isStochasticMatrix_sgPolicyMatrix hq (isSGStationary_pure f) (isSGStationary₂_pure g)
  have hp_q : ∀ u s' : S, Q u s' = q u (f u) (g u) s' := fun u s' ↦ by
    simp only [Q, sgPolicyMatrix_apply]
    have hb : ∀ a : A u,
        (∑ b : B u, sgPureStationary f u a * sgPureStationary g u b * q u a b s') =
          sgPureStationary f u a * q u a (g u) s' := fun a ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum, sum_sgPureStationary_mul]
    simp_rw [hb, sum_sgPureStationary_mul]
  have hp_r : ∀ u : S, rVec u = r u (f u) (g u) := fun u ↦ by
    simp only [rVec, sgPolicyReward_apply]
    have hb : ∀ a : A u,
        (∑ b : B u, sgPureStationary f u a * sgPureStationary g u b * r u a b) =
          sgPureStationary f u a * r u a (g u) := fun a ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum, sum_sgPureStationary_mul]
    simp_rw [hb, sum_sgPureStationary_mul]
  have hQφ : Q *ᵥ φ = φ := funext fun u ↦ by
    simp only [mulVec, dotProduct, hp_q]; exact hinv u
  have hQ_eq : rVec + Q *ᵥ h - h = φ := funext fun u ↦ by
    simp only [Pi.sub_apply, Pi.add_apply, mulVec, dotProduct, hp_q, hp_r]; exact hpoisson u
  have hmul := congr_arg (fun v ↦ (cesaroLimitMatrix Q *ᵥ v) s) hQ_eq
  have hzero : (cesaroLimitMatrix Q *ᵥ (Q *ᵥ h)) s = (cesaroLimitMatrix Q *ᵥ h) s := by
    rw [mulVec_mulVec, cesaroLimitMatrix_mul hQ]
  have hconst : (cesaroLimitMatrix Q *ᵥ φ) s = φ s :=
    congr_fun (cesaroLimitMatrix_mulVec_of_mulVec_eq hQ hQφ) s
  rw [mulVec_sub, mulVec_add, Pi.sub_apply, Pi.add_apply, hzero, hconst] at hmul
  linarith

end PoissonHelper

/-! ### 1. Section 5, Example 1: Three-state PISG with value 25/9 -/

section Example1

/-- Player-I action spaces in Example 1 (`Fin 2` in states `0, 1`, `PUnit` in state `2`). -/
abbrev pisgEx1A : Fin 3 → Type
  | 0 => Fin 2
  | 1 => Fin 2
  | 2 => PUnit

/-- Player-II action spaces in Example 1 (`PUnit` in states `0, 1`, `Fin 3` in state `2`). -/
abbrev pisgEx1B : Fin 3 → Type
  | 0 => PUnit
  | 1 => PUnit
  | 2 => Fin 3

/-- `Fintype` instance for Example 1 Player-I action spaces. -/
local instance instFintypePisgEx1A : ∀ s, Fintype (pisgEx1A s)
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | 1 => inferInstanceAs (Fintype (Fin 2))
  | 2 => inferInstanceAs (Fintype PUnit)

/-- `Fintype` instance for Example 1 Player-II action spaces. -/
local instance instFintypePisgEx1B : ∀ s, Fintype (pisgEx1B s)
  | 0 => inferInstanceAs (Fintype PUnit)
  | 1 => inferInstanceAs (Fintype PUnit)
  | 2 => inferInstanceAs (Fintype (Fin 3))

/-- `Nonempty` instance for Example 1 Player-I action spaces. -/
local instance instNonemptyPisgEx1A : ∀ s, Nonempty (pisgEx1A s)
  | 0 => ⟨0⟩
  | 1 => ⟨0⟩
  | 2 => ⟨PUnit.unit⟩

/-- `Nonempty` instance for Example 1 Player-II action spaces. -/
local instance instNonemptyPisgEx1B : ∀ s, Nonempty (pisgEx1B s)
  | 0 => ⟨PUnit.unit⟩
  | 1 => ⟨PUnit.unit⟩
  | 2 => ⟨0⟩

/-- Transition kernel `q` of Example 1 (indexed `0, 1, 2` for paper states `1, 2, 3`). -/
noncomputable def pisgEx1Q : ∀ s : Fin 3, pisgEx1A s → pisgEx1B s → Fin 3 → ℝ
  | 0, 0, _, s' => if s' = 0 then 1 / 2 else if s' = 1 then 1 / 2 else 0
  | 0, 1, _, s' => if s' = 1 then 1 else 0
  | 1, 0, _, s' => if s' = 0 then 1 / 3 else if s' = 2 then 2 / 3 else 0
  | 1, 1, _, s' => if s' = 2 then 1 else 0
  | 2, _, 0, s' => if s' = 1 then 1 / 2 else if s' = 2 then 1 / 2 else 0
  | 2, _, 1, s' => if s' = 0 then 1 else 0
  | 2, _, 2, s' => if s' = 0 then 1 / 2 else if s' = 1 then 1 / 4 else 1 / 4

/-- Immediate reward function `r` of Example 1. -/
noncomputable def pisgEx1R : ∀ s : Fin 3, pisgEx1A s → pisgEx1B s → ℝ
  | 0, 0, _ => 5
  | 0, 1, _ => 7
  | 1, 0, _ => 1
  | 1, 1, _ => 1 / 2
  | 2, _, 0 => 3
  | 2, _, 1 => 4
  | 2, _, 2 => 2

/-- Optimal pure stationary strategy `f* = (0, 0, 0)` of Player I in Example 1. -/
def pisgEx1FStar : ∀ s : Fin 3, pisgEx1A s
  | 0 => 0
  | 1 => 0
  | 2 => PUnit.unit

/-- Optimal pure stationary strategy `g* = (0, 0, 0)` of Player II in Example 1. -/
def pisgEx1GStar : ∀ s : Fin 3, pisgEx1B s
  | 0 => PUnit.unit
  | 1 => PUnit.unit
  | 2 => 0

/-- `pisgEx1Q` is a valid non-stopping stochastic game transition law. -/
theorem isSGTransitionLaw_pisgEx1Q : IsSGTransitionLaw pisgEx1Q := by
  intro s a b
  fin_cases s
  · fin_cases a <;> cases b <;>
      refine ⟨fun s' ↦ by fin_cases s' <;> norm_num [pisgEx1Q],
        by norm_num [Fin.sum_univ_three, pisgEx1Q]⟩
  · fin_cases a <;> cases b <;>
      refine ⟨fun s' ↦ by fin_cases s' <;> norm_num [pisgEx1Q],
        by norm_num [Fin.sum_univ_three, pisgEx1Q]⟩
  · cases a; fin_cases b <;>
      refine ⟨fun s' ↦ by fin_cases s' <;> norm_num [pisgEx1Q],
        by norm_num [Fin.sum_univ_three, pisgEx1Q]⟩

/-- Example 1 satisfies the perfect-information condition (`IsPerfectInfoSG`). -/
theorem isPerfectInfoSG_pisgEx1 : IsPerfectInfoSG pisgEx1A pisgEx1B := by
  rw [isPerfectInfoSG_iff_subsingleton]
  intro s; fin_cases s
  · exact Or.inl inferInstance
  · exact Or.inl inferInstance
  · exact Or.inr inferInstance

/-- Exact verification of Example 1: `(pisgEx1FStar, pisgEx1GStar)` is an optimal pure stationary
strategy pair over all behavioral strategies, with constant value vector
`φ = (25/9, 25/9, 25/9)`. -/
theorem pisgEx1_optimal_and_value :
    let φ : Fin 3 → ℝ := fun _ ↦ 25 / 9
    IsSGOptimalStrategyPair isSGTransitionLaw_pisgEx1Q pisgEx1R
        (isSGBehavioral₁_pure pisgEx1FStar) (isSGBehavioral₂_pure pisgEx1GStar) φ ∧
      HasSGValueVector isSGTransitionLaw_pisgEx1Q pisgEx1R φ ∧
      ∀ s : Fin 3, sgLimitingAvgPayoff isSGTransitionLaw_pisgEx1Q pisgEx1R s
        (isSGBehavioral₁_pure pisgEx1FStar) (isSGBehavioral₂_pure pisgEx1GStar) = 25 / 9 := by
  intro φ
  let h : Fin 3 → ℝ
    | 0 => 0
    | 1 => -40 / 9
    | 2 => -4
  have hopt : IsSGOptimalStrategyPair isSGTransitionLaw_pisgEx1Q pisgEx1R
      (isSGBehavioral₁_pure pisgEx1FStar) (isSGBehavioral₂_pure pisgEx1GStar) φ := by
    intro s; refine ⟨fun π₁ hπ₁ ↦ ?_, fun π₂ hπ₂ ↦ ?_⟩
    · refine sgLimitingAvgPayoff_le_of_modified_bias isSGTransitionLaw_pisgEx1Q pisgEx1R
        (isSGStationary₂_pure pisgEx1GStar) (φ := φ) (w := h)
        (fun t a ↦ ?_) (fun t a ↦ ?_) hπ₁ s
      · rw [sum_sgPureStationary_mul]
        fin_cases t <;> fin_cases a <;>
          norm_num [Fin.sum_univ_three, pisgEx1Q, pisgEx1GStar, φ]
      · rw [sum_sgPureStationary_mul]
        fin_cases t <;> fin_cases a <;>
          norm_num [Fin.sum_univ_three, pisgEx1Q, pisgEx1R, pisgEx1GStar, φ, h]
    · refine sgLimitingAvgPayoff_ge_of_modified_bias isSGTransitionLaw_pisgEx1Q pisgEx1R
        (isSGStationary_pure pisgEx1FStar) (φ := φ) (w := h)
        (fun t b ↦ ?_) (fun t b ↦ ?_) hπ₂ s
      · rw [sum_sgPureStationary_mul]
        fin_cases t <;> fin_cases b <;>
          norm_num [Fin.sum_univ_three, pisgEx1Q, pisgEx1FStar, φ]
      · rw [sum_sgPureStationary_mul]
        fin_cases t <;> fin_cases b <;>
          norm_num [Fin.sum_univ_three, pisgEx1Q, pisgEx1R, pisgEx1FStar, φ, h]
  have hval := hasSGValueVector_of_isSGOptimalStrategyPair isSGTransitionLaw_pisgEx1Q pisgEx1R hopt
  refine ⟨hopt, hval, fun s ↦ le_antisymm
    ((hopt s).1 _ (isSGBehavioral₁_pure pisgEx1FStar))
    ((hopt s).2 _ (isSGBehavioral₂_pure pisgEx1GStar))⟩

/-- Misprinted pure stationary strategy `f₁ = (0, 1, unit)` (`{(1,0), (0,1), 1}` at
`PISG.tex:477`) of Player I in Example 1. -/
def pisgEx1F1 : ∀ s : Fin 3, pisgEx1A s
  | 0 => 0 | 1 => 1 | 2 => PUnit.unit

/-- Exact verification of the misprinted Player-I strategy `f₁ = (0, 1, unit)`
(`{(1,0), (0,1), 1}` at `PISG.tex:477`) against `pisgEx1GStar`: it induces stationary
distribution `(0, 1/3, 2/3)` and constant limiting average payoff `13/6` for all `s : Fin 3`
(strictly below the optimal value `25/9`). -/
theorem pisgEx1_printed_f1_payoff (s : Fin 3) :
    sgLimitingAvgPayoff isSGTransitionLaw_pisgEx1Q pisgEx1R s
      (isSGBehavioral₁_pure pisgEx1F1) (isSGBehavioral₂_pure pisgEx1GStar) = 13 / 6 := by
  let h : Fin 3 → ℝ
    | 0 => 17 / 3 | 1 => 0 | 2 => 5 / 3
  refine sgLimitingAvgPayoff_pureStationary_eq_of_poisson isSGTransitionLaw_pisgEx1Q pisgEx1R
    pisgEx1F1 pisgEx1GStar (fun _ ↦ 13 / 6) h (fun u ↦ ?_) (fun u ↦ ?_) s <;>
    fin_cases u <;>
    norm_num [Fin.sum_univ_three, pisgEx1Q, pisgEx1R, pisgEx1F1, pisgEx1GStar, h]

/-- Joint non-vacuity witness showing that all standing hypotheses of Theorem 2
and the Section 4 policy-improvement algorithm are simultaneously satisfied on a nontrivial
non-stopping PISG with nonempty player-controlled state sets `S₁ = {0, 1}` and `S₂ = {2}` and
optimal pure stationary saddle point `(pisgEx1FStar, pisgEx1GStar)` of value `25/9`. -/
theorem pisg_standing_hypotheses_nonvacuous :
    ∃ (S₁ S₂ : Set (Fin 3))
      (q : ∀ s : Fin 3, pisgEx1A s → pisgEx1B s → Fin 3 → ℝ)
      (r : ∀ s : Fin 3, pisgEx1A s → pisgEx1B s → ℝ)
      (hq : IsSGTransitionLaw q)
      (fStar : ∀ s : Fin 3, pisgEx1A s)
      (gStar : ∀ s : Fin 3, pisgEx1B s)
      (φ : Fin 3 → ℝ),
      IsPerfectInfoSGDecomp (A := pisgEx1A) (B := pisgEx1B) S₁ S₂ ∧
      S₁.Nonempty ∧ S₂.Nonempty ∧
      IsSGOptimalStrategyPair hq r (isSGBehavioral₁_pure fStar) (isSGBehavioral₂_pure gStar) φ ∧
      HasSGValueVector hq r φ := by
  have hdecomp : IsPerfectInfoSGDecomp (A := pisgEx1A) (B := pisgEx1B)
      ({0, 1} : Set (Fin 3)) ({2} : Set (Fin 3)) := by
    rw [isPerfectInfoSGDecomp_iff, Set.eq_univ_iff_forall, Set.disjoint_left]
    simp [Fin.forall_iff_succ, Fin.isValue]
  obtain ⟨hopt, hval, _⟩ := pisgEx1_optimal_and_value
  exact ⟨{0, 1}, {2}, pisgEx1Q, pisgEx1R, isSGTransitionLaw_pisgEx1Q,
    pisgEx1FStar, pisgEx1GStar, fun _ ↦ 25 / 9,
    hdecomp, ⟨0, by simp⟩, ⟨2, Set.mem_singleton 2⟩, hopt, hval⟩

end Example1

/-! ### 2. Section 5, Example 2: Four-state PISG with value 0 -/

section Example2

/-- Player-I action spaces in Example 2 (`Fin 2` in states `0, 1`, `PUnit` in states `2, 3`). -/
abbrev pisgEx2A : Fin 4 → Type
  | 0 => Fin 2
  | 1 => Fin 2
  | 2 => PUnit
  | 3 => PUnit

/-- Player-II action spaces in Example 2 (`PUnit` in states `0, 1`, `Fin 2` in states `2, 3`). -/
abbrev pisgEx2B : Fin 4 → Type
  | 0 => PUnit
  | 1 => PUnit
  | 2 => Fin 2
  | 3 => Fin 2

/-- `Fintype` instance for Example 2 Player-I action spaces. -/
local instance instFintypePisgEx2A : ∀ s, Fintype (pisgEx2A s)
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | 1 => inferInstanceAs (Fintype (Fin 2))
  | 2 => inferInstanceAs (Fintype PUnit)
  | 3 => inferInstanceAs (Fintype PUnit)

/-- `Fintype` instance for Example 2 Player-II action spaces. -/
local instance instFintypePisgEx2B : ∀ s, Fintype (pisgEx2B s)
  | 0 => inferInstanceAs (Fintype PUnit)
  | 1 => inferInstanceAs (Fintype PUnit)
  | 2 => inferInstanceAs (Fintype (Fin 2))
  | 3 => inferInstanceAs (Fintype (Fin 2))

/-- `Nonempty` instance for Example 2 Player-I action spaces. -/
local instance instNonemptyPisgEx2A : ∀ s, Nonempty (pisgEx2A s)
  | 0 => ⟨0⟩
  | 1 => ⟨0⟩
  | 2 => ⟨PUnit.unit⟩
  | 3 => ⟨PUnit.unit⟩

/-- `Nonempty` instance for Example 2 Player-II action spaces. -/
local instance instNonemptyPisgEx2B : ∀ s, Nonempty (pisgEx2B s)
  | 0 => ⟨PUnit.unit⟩
  | 1 => ⟨PUnit.unit⟩
  | 2 => ⟨0⟩
  | 3 => ⟨0⟩

/-- Transition kernel `q` of Example 2 (indexed `0, 1, 2, 3` for paper states `1, 2, 3, 4`). -/
noncomputable def pisgEx2Q : ∀ s : Fin 4, pisgEx2A s → pisgEx2B s → Fin 4 → ℝ
  | 0, 0, _, s' => if s' = 0 then 1 / 2 else if s' = 1 then 1 / 2 else 0
  | 0, 1, _, s' => if s' = 1 then 1 else 0
  | 1, 0, _, s' => if s' = 0 then 1 / 3 else if s' = 2 then 2 / 3 else 0
  | 1, 1, _, s' => if s' = 2 then 1 else 0
  | 2, _, 0, s' => if s' = 2 then 1 / 2 else if s' = 3 then 1 / 2 else 0
  | 2, _, 1, s' => if s' = 2 then 1 else 0
  | 3, _, 0, s' => if s' = 0 then 1 / 2 else if s' = 2 then 1 / 2 else 0
  | 3, _, 1, s' => if s' = 0 then 1 else 0

/-- Immediate reward function `r` of Example 2. -/
noncomputable def pisgEx2R : ∀ s : Fin 4, pisgEx2A s → pisgEx2B s → ℝ
  | 0, 0, _ => 2
  | 0, 1, _ => 3
  | 1, 0, _ => 1
  | 1, 1, _ => 1 / 2
  | 2, _, 0 => 5
  | 2, _, 1 => 0
  | 3, _, 0 => 11
  | 3, _, 1 => 12

/-- Pure strategy `f₀ = ((0,1), (0,1), 1, 1)` of Player I in Example 2. -/
def pisgEx2F0 : ∀ s : Fin 4, pisgEx2A s
  | 0 => 1
  | 1 => 1
  | 2 => PUnit.unit
  | 3 => PUnit.unit

/-- Initial pure strategy `g₀ = (1, 1, (1,0), (1,0))` of Player II in Example 2. -/
def pisgEx2G0 : ∀ s : Fin 4, pisgEx2B s
  | 0 => PUnit.unit
  | 1 => PUnit.unit
  | 2 => 0
  | 3 => 0

/-- True optimal pure strategy `g* = (1, 1, (0,1), (1,0))` of Player II in Example 2. -/
def pisgEx2GStar : ∀ s : Fin 4, pisgEx2B s
  | 0 => PUnit.unit
  | 1 => PUnit.unit
  | 2 => 1
  | 3 => 0

/-- `pisgEx2Q` is a valid non-stopping stochastic game transition law. -/
theorem isSGTransitionLaw_pisgEx2Q : IsSGTransitionLaw pisgEx2Q := by
  intro s a b
  fin_cases s
  · fin_cases a <;> cases b <;>
      refine ⟨fun s' ↦ by fin_cases s' <;> norm_num [pisgEx2Q],
        by norm_num [Fin.sum_univ_four, pisgEx2Q]⟩
  · fin_cases a <;> cases b <;>
      refine ⟨fun s' ↦ by fin_cases s' <;> norm_num [pisgEx2Q],
        by norm_num [Fin.sum_univ_four, pisgEx2Q]⟩
  · cases a; fin_cases b <;>
      refine ⟨fun s' ↦ by fin_cases s' <;> norm_num [pisgEx2Q],
        by norm_num [Fin.sum_univ_four, pisgEx2Q]⟩
  · cases a; fin_cases b <;>
      refine ⟨fun s' ↦ by fin_cases s' <;> norm_num [pisgEx2Q],
        by norm_num [Fin.sum_univ_four, pisgEx2Q]⟩

/-- Example 2 satisfies the perfect-information condition (`IsPerfectInfoSG`). -/
theorem isPerfectInfoSG_pisgEx2 : IsPerfectInfoSG pisgEx2A pisgEx2B := by
  rw [isPerfectInfoSG_iff_subsingleton]
  intro s; fin_cases s
  · exact Or.inl inferInstance
  · exact Or.inl inferInstance
  · exact Or.inr inferInstance
  · exact Or.inr inferInstance

/-- Exact verification of the first iteration `(pisgEx2F0, pisgEx2G0)` in Example 2: its
stationary distribution `(1/8, 1/8, 1/2, 1/4)` yields constant payoff `91/16 = 5.6875`. -/
theorem pisgEx2_initial_pair_payoff (s : Fin 4) :
    sgLimitingAvgPayoff isSGTransitionLaw_pisgEx2Q pisgEx2R s
      (isSGBehavioral₁_pure pisgEx2F0) (isSGBehavioral₂_pure pisgEx2G0) = 91 / 16 := by
  rw [sgLimitingAvgPayoff_pureStationary_eq_cesaro]
  let Q := sgPolicyMatrix pisgEx2Q (sgPureStationary pisgEx2F0) (sgPureStationary pisgEx2G0)
  let rVec := sgPolicyReward pisgEx2R (sgPureStationary pisgEx2F0) (sgPureStationary pisgEx2G0)
  have hQ := isStochasticMatrix_sgPolicyMatrix isSGTransitionLaw_pisgEx2Q
    (isSGStationary_pure pisgEx2F0) (isSGStationary₂_pure pisgEx2G0)
  let h : Fin 4 → ℝ
    | 0 => 0
    | 1 => 43 / 16
    | 2 => 63 / 8
    | 3 => 37 / 4
  have hpoisson : rVec + Q *ᵥ h - h = fun _ ↦ 91 / 16 := funext fun u ↦ by
    simp only [Pi.sub_apply, Pi.add_apply, mulVec, dotProduct, Q, rVec,
      sgPolicyMatrix_apply, sgPolicyReward_apply]
    have hp0 : (∑ a : pisgEx2A u, ∑ b : pisgEx2B u,
        sgPureStationary pisgEx2F0 u a * sgPureStationary pisgEx2G0 u b * pisgEx2R u a b) =
        pisgEx2R u (pisgEx2F0 u) (pisgEx2G0 u) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, sum_sgPureStationary_mul]
    have hp1 : ∀ s' : Fin 4, (∑ a : pisgEx2A u, ∑ b : pisgEx2B u,
        sgPureStationary pisgEx2F0 u a * sgPureStationary pisgEx2G0 u b * pisgEx2Q u a b s') =
        pisgEx2Q u (pisgEx2F0 u) (pisgEx2G0 u) s' := fun s' ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum, sum_sgPureStationary_mul]
    simp_rw [hp0, hp1]
    fin_cases u <;> norm_num [Fin.sum_univ_four, pisgEx2Q, pisgEx2R, pisgEx2F0, pisgEx2G0, h]
  have hinv := congr_arg (fun v ↦ (cesaroLimitMatrix Q *ᵥ v) s) hpoisson
  have hzero : (cesaroLimitMatrix Q *ᵥ (Q *ᵥ h)) s = (cesaroLimitMatrix Q *ᵥ h) s := by
    rw [mulVec_mulVec, cesaroLimitMatrix_mul hQ]
  have hconst : (cesaroLimitMatrix Q *ᵥ fun _ : Fin 4 ↦ (91 / 16 : ℝ)) s = 91 / 16 := by
    have hrow := (isStochasticMatrix_cesaroLimitMatrix hQ).row_sum s
    simp only [mulVec, dotProduct, ← Finset.sum_mul]
    rw [hrow, one_mul]
  rw [mulVec_sub, mulVec_add, Pi.sub_apply, Pi.add_apply, hzero, hconst] at hinv
  linarith

/-- Exact verification of Example 2: `(pisgEx2F0, pisgEx2GStar)` is an optimal pure stationary
strategy pair over all behavioral strategies, with constant value vector `φ = (0, 0, 0, 0)`. -/
theorem pisgEx2_optimal_and_value :
    let φ : Fin 4 → ℝ := fun _ ↦ 0
    IsSGOptimalStrategyPair isSGTransitionLaw_pisgEx2Q pisgEx2R
        (isSGBehavioral₁_pure pisgEx2F0) (isSGBehavioral₂_pure pisgEx2GStar) φ ∧
      HasSGValueVector isSGTransitionLaw_pisgEx2Q pisgEx2R φ ∧
      ∀ s : Fin 4, sgLimitingAvgPayoff isSGTransitionLaw_pisgEx2Q pisgEx2R s
        (isSGBehavioral₁_pure pisgEx2F0) (isSGBehavioral₂_pure pisgEx2GStar) = 0 := by
  intro φ
  let w₁ : Fin 4 → ℝ := fun _ ↦ 0
  let w₂ : Fin 4 → ℝ
    | 0 => 8
    | 1 => 4
    | 2 => 0
    | 3 => 15
  have hopt : IsSGOptimalStrategyPair isSGTransitionLaw_pisgEx2Q pisgEx2R
      (isSGBehavioral₁_pure pisgEx2F0) (isSGBehavioral₂_pure pisgEx2GStar) φ := by
    intro s; refine ⟨fun π₁ hπ₁ ↦ ?_, fun π₂ hπ₂ ↦ ?_⟩
    · refine sgLimitingAvgPayoff_le_of_modified_bias isSGTransitionLaw_pisgEx2Q pisgEx2R
        (isSGStationary₂_pure pisgEx2GStar) (φ := φ) (w := w₂)
        (fun t a ↦ ?_) (fun t a ↦ ?_) hπ₁ s
      · rw [sum_sgPureStationary_mul]
        fin_cases t <;> fin_cases a <;>
          simp [pisgEx2Q, pisgEx2GStar, φ]
      · rw [sum_sgPureStationary_mul]
        fin_cases t <;> fin_cases a <;>
          norm_num [Fin.sum_univ_four, pisgEx2Q, pisgEx2R, pisgEx2GStar, φ, w₂]
    · refine sgLimitingAvgPayoff_ge_of_modified_bias isSGTransitionLaw_pisgEx2Q pisgEx2R
        (isSGStationary_pure pisgEx2F0) (φ := φ) (w := w₁)
        (fun t b ↦ ?_) (fun t b ↦ ?_) hπ₂ s
      · rw [sum_sgPureStationary_mul]
        fin_cases t <;> fin_cases b <;>
          simp [pisgEx2Q, pisgEx2F0, φ]
      · rw [sum_sgPureStationary_mul]
        fin_cases t <;> fin_cases b <;>
          norm_num [pisgEx2Q, pisgEx2R, pisgEx2F0, φ, w₁]
  have hval := hasSGValueVector_of_isSGOptimalStrategyPair isSGTransitionLaw_pisgEx2Q pisgEx2R hopt
  refine ⟨hopt, hval, fun s ↦ le_antisymm
    ((hopt s).1 _ (isSGBehavioral₁_pure pisgEx2F0))
    ((hopt s).2 _ (isSGBehavioral₂_pure pisgEx2GStar))⟩

/-- Misprinted pure stationary strategy `g₁ = (unit, unit, 0, 1)` (`{1, 1, (1,0), (0,1)}` at
`PISG.tex:643`) of Player II in Example 2. -/
def pisgEx2G1 : ∀ s : Fin 4, pisgEx2B s
  | 0 => PUnit.unit | 1 => PUnit.unit | 2 => 0 | 3 => 1

/-- Exact verification of the misprinted Player-II strategy `g₁ = (unit, unit, 0, 1)`
(`{1, 1, (1,0), (0,1)}` at `PISG.tex:643`) against `pisgEx2F0`: it induces stationary
distribution `(1/10, 1/10, 2/5, 2/5)` and constant limiting average payoff `51/10` for all
`s : Fin 4` (strictly above the optimal value `0`). -/
theorem pisgEx2_printed_g1_payoff (s : Fin 4) :
    sgLimitingAvgPayoff isSGTransitionLaw_pisgEx2Q pisgEx2R s
      (isSGBehavioral₁_pure pisgEx2F0) (isSGBehavioral₂_pure pisgEx2G1) = 51 / 10 := by
  let h : Fin 4 → ℝ
    | 0 => 0 | 1 => 21 / 10 | 2 => 67 / 10 | 3 => 69 / 10
  refine sgLimitingAvgPayoff_pureStationary_eq_of_poisson isSGTransitionLaw_pisgEx2Q pisgEx2R
    pisgEx2F0 pisgEx2G1 (fun _ ↦ 51 / 10) h (fun u ↦ ?_) (fun u ↦ ?_) s <;>
    fin_cases u <;>
    norm_num [Fin.sum_univ_four, pisgEx2Q, pisgEx2R, pisgEx2F0, pisgEx2G1, h]

end Example2

/-! ### 3. Counterexample to Lemma 3.1 without tie-breaking consistency -/

section Lemma31Counterexample

/-- Player-II action spaces in the three-state Lemma 3.1 counterexample (`Fin 2` at `0, 1` and
`PUnit` at `2`). -/
abbrev pisgLemma31B : Fin 3 → Type
  | 0 => Fin 2
  | 1 => Fin 2
  | 2 => PUnit

/-- `Fintype` instance for `pisgLemma31B`. -/
local instance instFintypePisgLemma31B : ∀ s, Fintype (pisgLemma31B s)
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | 1 => inferInstanceAs (Fintype (Fin 2))
  | 2 => inferInstanceAs (Fintype PUnit)

/-- `Nonempty` instance for `pisgLemma31B`. -/
local instance instNonemptyPisgLemma31B : ∀ s, Nonempty (pisgLemma31B s)
  | 0 => ⟨0⟩
  | 1 => ⟨0⟩
  | 2 => ⟨PUnit.unit⟩

private noncomputable def pisgLemma31Q : ∀ s : Fin 3, PUnit.{1} → pisgLemma31B s → Fin 3 → ℝ
  | 0, _, (0 : Fin 2), s' => if s' = 2 then 1 else 0
  | 0, _, (1 : Fin 2), s' => if s' = 1 then 1 else 0
  | 1, _, (0 : Fin 2), s' => if s' = 2 then 1 else 0
  | 1, _, (1 : Fin 2), s' => if s' = 0 then 1 else 0
  | 2, _, PUnit.unit, s' => if s' = 2 then 1 else 0

private noncomputable def pisgLemma31R : ∀ s : Fin 3, PUnit.{1} → pisgLemma31B s → ℝ
  | 0, _, (0 : Fin 2) => 0
  | 0, _, (1 : Fin 2) => 10
  | 1, _, (0 : Fin 2) => 0
  | 1, _, (1 : Fin 2) => 10
  | 2, _, PUnit.unit => 0

private def pisgLemma31G0 : ∀ s : Fin 3, pisgLemma31B s
  | 0 => (1 : Fin 2)
  | 1 => (0 : Fin 2)
  | 2 => PUnit.unit

private def pisgLemma31G1 : ∀ s : Fin 3, pisgLemma31B s
  | 0 => (0 : Fin 2)
  | 1 => (1 : Fin 2)
  | 2 => PUnit.unit

private def pisgLemma31G2 : ∀ s : Fin 3, pisgLemma31B s
  | 0 => (0 : Fin 2)
  | 1 => (0 : Fin 2)
  | 2 => PUnit.unit

private def pisgLemma31GFam : Fin 3 → ∀ s : Fin 3, pisgLemma31B s
  | 0 => pisgLemma31G0
  | 1 => pisgLemma31G1
  | 2 => pisgLemma31G2

private def pisgLemma31GStar : ∀ s : Fin 3, pisgLemma31B s
  | 0 => (1 : Fin 2)
  | 1 => (1 : Fin 2)
  | 2 => PUnit.unit

private def pisgLemma31F0 : ∀ _ : Fin 3, PUnit.{1} := fun _ ↦ PUnit.unit

private lemma isSGTransitionLaw_pisgLemma31Q : IsSGTransitionLaw pisgLemma31Q := by
  intro s _ b
  fin_cases s
  · fin_cases b <;>
      refine ⟨fun s' ↦ by fin_cases s' <;> norm_num [pisgLemma31Q],
        by norm_num [Fin.sum_univ_three, pisgLemma31Q]⟩
  · fin_cases b <;>
      refine ⟨fun s' ↦ by fin_cases s' <;> norm_num [pisgLemma31Q],
        by norm_num [Fin.sum_univ_three, pisgLemma31Q]⟩
  · cases b
    refine ⟨fun s' ↦ by fin_cases s' <;> norm_num [pisgLemma31Q],
      by norm_num [Fin.sum_univ_three, pisgLemma31Q]⟩

private lemma isSGOptimalStrategyPair_pisgLemma31_of_bias (gPol : ∀ s : Fin 3, pisgLemma31B s)
    (h : Fin 3 → ℝ)
    (hh : ∀ u : Fin 3, pisgLemma31R u PUnit.unit (gPol u) +
      (∑ s' : Fin 3, pisgLemma31Q u PUnit.unit (gPol u) s' * h s') - h u ≤ 0) :
    IsSGOptimalStrategyPair isSGTransitionLaw_pisgLemma31Q pisgLemma31R
      (isSGBehavioral₁_pure pisgLemma31F0) (isSGBehavioral₂_pure gPol) (fun _ ↦ 0) := by
  have hr_nonneg : ∀ s a b, (0 : ℝ) ≤ pisgLemma31R s a b := by
    intro s _ b; fin_cases s
    · fin_cases b <;> norm_num [pisgLemma31R]
    · fin_cases b <;> norm_num [pisgLemma31R]
    · cases b; norm_num [pisgLemma31R]
  intro s
  refine ⟨fun π₁ hπ₁ ↦ ?_, fun π₂ hπ₂ ↦ ?_⟩
  · refine sgLimitingAvgPayoff_le_of_modified_bias isSGTransitionLaw_pisgLemma31Q pisgLemma31R
      (isSGStationary₂_pure gPol) (φ := fun _ ↦ 0) (w := h)
      (fun _ _ ↦ by simp)
      (fun u a ↦ by
        cases a
        have heq : (∑ b : pisgLemma31B u,
            sgPureStationary gPol u b *
              (pisgLemma31R u PUnit.unit b +
                (∑ s' : Fin 3, pisgLemma31Q u PUnit.unit b s' * h s') - h u)) =
            pisgLemma31R u PUnit.unit (gPol u) +
              (∑ s' : Fin 3, pisgLemma31Q u PUnit.unit (gPol u) s' * h s') - h u :=
          sum_sgPureStationary_mul gPol u (fun b ↦
            pisgLemma31R u PUnit.unit b +
              (∑ s' : Fin 3, pisgLemma31Q u PUnit.unit b s' * h s') - h u)
        rw [heq]
        exact hh u)
      hπ₁ s
  · refine sgLimitingAvgPayoff_ge_of_modified_bias isSGTransitionLaw_pisgLemma31Q pisgLemma31R
      (isSGStationary_pure pisgLemma31F0) (φ := fun _ ↦ 0) (w := fun _ ↦ 0)
      (fun _ _ ↦ by simp)
      (fun u b ↦ by
        simp_rw [mul_zero, Finset.sum_const_zero, add_zero, sub_zero]
        have heq : (∑ a : PUnit.{1},
            sgPureStationary pisgLemma31F0 u a * pisgLemma31R u a b) =
            pisgLemma31R u (pisgLemma31F0 u) b :=
          sum_sgPureStationary_mul pisgLemma31F0 u (fun a ↦ pisgLemma31R u a b)
        rw [heq]
        exact hr_nonneg u (pisgLemma31F0 u) b)
      hπ₂ s

private lemma isSGOptimalStrategyPair_pisgLemma31G0 :
    IsSGOptimalStrategyPair isSGTransitionLaw_pisgLemma31Q pisgLemma31R
      (isSGBehavioral₁_pure pisgLemma31F0) (isSGBehavioral₂_pure pisgLemma31G0) (fun _ ↦ 0) :=
  isSGOptimalStrategyPair_pisgLemma31_of_bias pisgLemma31G0
    (fun | 0 => 10 | 1 => 0 | 2 => 0) fun u ↦ by
      fin_cases u <;> norm_num [Fin.sum_univ_three, pisgLemma31G0, pisgLemma31Q, pisgLemma31R]

private lemma isSGOptimalStrategyPair_pisgLemma31G1 :
    IsSGOptimalStrategyPair isSGTransitionLaw_pisgLemma31Q pisgLemma31R
      (isSGBehavioral₁_pure pisgLemma31F0) (isSGBehavioral₂_pure pisgLemma31G1) (fun _ ↦ 0) :=
  isSGOptimalStrategyPair_pisgLemma31_of_bias pisgLemma31G1
    (fun | 0 => 0 | 1 => 10 | 2 => 0) fun u ↦ by
      fin_cases u <;> norm_num [Fin.sum_univ_three, pisgLemma31G1, pisgLemma31Q, pisgLemma31R]

private lemma isSGOptimalStrategyPair_pisgLemma31G2 :
    IsSGOptimalStrategyPair isSGTransitionLaw_pisgLemma31Q pisgLemma31R
      (isSGBehavioral₁_pure pisgLemma31F0) (isSGBehavioral₂_pure pisgLemma31G2) (fun _ ↦ 0) :=
  isSGOptimalStrategyPair_pisgLemma31_of_bias pisgLemma31G2 (fun _ ↦ 0) fun u ↦ by
    fin_cases u <;> norm_num [Fin.sum_univ_three, pisgLemma31G2, pisgLemma31Q, pisgLemma31R]

private lemma pisgLemma31_pure_q_eq (u s' : Fin 3) :
    (∑ a : PUnit.{1}, ∑ b : pisgLemma31B u,
      sgPureStationary pisgLemma31F0 u a * sgPureStationary pisgLemma31GStar u b *
        pisgLemma31Q u a b s') =
      pisgLemma31Q u PUnit.unit (pisgLemma31GStar u) s' := by
  have hb : ∀ a : PUnit.{1},
      (∑ b : pisgLemma31B u,
        sgPureStationary pisgLemma31F0 u a * sgPureStationary pisgLemma31GStar u b *
          pisgLemma31Q u a b s') =
        sgPureStationary pisgLemma31F0 u a * pisgLemma31Q u a (pisgLemma31GStar u) s' := fun a ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact congrArg (sgPureStationary pisgLemma31F0 u a * ·)
      (sum_sgPureStationary_mul pisgLemma31GStar u (fun b ↦ pisgLemma31Q u a b s'))
  simp_rw [hb]
  exact sum_sgPureStationary_mul pisgLemma31F0 u (fun a ↦ pisgLemma31Q u a (pisgLemma31GStar u) s')

private lemma pisgLemma31_pure_r_eq (u : Fin 3) :
    (∑ a : PUnit.{1}, ∑ b : pisgLemma31B u,
      sgPureStationary pisgLemma31F0 u a * sgPureStationary pisgLemma31GStar u b *
        pisgLemma31R u a b) =
      pisgLemma31R u PUnit.unit (pisgLemma31GStar u) := by
  have hb : ∀ a : PUnit.{1},
      (∑ b : pisgLemma31B u,
        sgPureStationary pisgLemma31F0 u a * sgPureStationary pisgLemma31GStar u b *
          pisgLemma31R u a b) =
        sgPureStationary pisgLemma31F0 u a * pisgLemma31R u a (pisgLemma31GStar u) := fun a ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact congrArg (sgPureStationary pisgLemma31F0 u a * ·)
      (sum_sgPureStationary_mul pisgLemma31GStar u (fun b ↦ pisgLemma31R u a b))
  simp_rw [hb]
  exact sum_sgPureStationary_mul pisgLemma31F0 u (fun a ↦ pisgLemma31R u a (pisgLemma31GStar u))

private lemma pisgLemma31_diagonal_payoff :
    sgLimitingAvgPayoff isSGTransitionLaw_pisgLemma31Q pisgLemma31R 0
        (isSGBehavioral₁_pure pisgLemma31F0) (isSGBehavioral₂_pure pisgLemma31GStar) = 10 ∧
      sgLimitingAvgPayoff isSGTransitionLaw_pisgLemma31Q pisgLemma31R 1
        (isSGBehavioral₁_pure pisgLemma31F0) (isSGBehavioral₂_pure pisgLemma31GStar) = 10 := by
  let Q := sgPolicyMatrix pisgLemma31Q (sgPureStationary pisgLemma31F0)
    (sgPureStationary pisgLemma31GStar)
  let rVec := sgPolicyReward pisgLemma31R (sgPureStationary pisgLemma31F0)
    (sgPureStationary pisgLemma31GStar)
  have hQ := isStochasticMatrix_sgPolicyMatrix isSGTransitionLaw_pisgLemma31Q
    (isSGStationary_pure pisgLemma31F0) (isSGStationary₂_pure pisgLemma31GStar)
  have hr_inv : Q *ᵥ rVec = rVec := funext fun s ↦ by
    simp only [mulVec, dotProduct, Q, rVec, sgPolicyMatrix_apply, sgPolicyReward_apply,
      pisgLemma31_pure_q_eq, pisgLemma31_pure_r_eq]
    fin_cases s <;>
      norm_num [Fin.sum_univ_three, pisgLemma31GStar, pisgLemma31Q, pisgLemma31R]
  have hpay_eq : ∀ t : Fin 3,
      sgLimitingAvgPayoff isSGTransitionLaw_pisgLemma31Q pisgLemma31R t
        (isSGBehavioral₁_pure pisgLemma31F0) (isSGBehavioral₂_pure pisgLemma31GStar) =
        rVec t := fun t ↦ by
    rw [sgLimitingAvgPayoff_pureStationary_eq_cesaro]
    exact congr_fun (cesaroLimitMatrix_mulVec_of_mulVec_eq hQ hr_inv) t
  refine ⟨(hpay_eq 0).trans ?_, (hpay_eq 1).trans ?_⟩
  · simp only [rVec, sgPolicyReward_apply, pisgLemma31_pure_r_eq]
    norm_num [pisgLemma31GStar, pisgLemma31R]
  · simp only [rVec, sgPolicyReward_apply, pisgLemma31_pure_r_eq]
    norm_num [pisgLemma31GStar, pisgLemma31R]

/-- Concrete three-state PISG counterexample showing that combining per-initial-state optimal
pure stationary saddle-point pairs `(f_t, g_t)` into the diagonal pair
`(f*(t), g*(t)) = (f_t(t), g_t(t))` can create a suboptimal cycle (`φ = 10 > 0` from states
`0, 1`). -/
theorem lemma31_diagonal_stitch_counterexample :
    ∃ (q : ∀ s : Fin 3, PUnit.{1} → pisgLemma31B s → Fin 3 → ℝ)
      (r : ∀ s : Fin 3, PUnit.{1} → pisgLemma31B s → ℝ)
      (hq : IsSGTransitionLaw q)
      (f : Fin 3 → Fin 3 → PUnit.{1})
      (g : Fin 3 → ∀ s : Fin 3, pisgLemma31B s),
      IsPerfectInfoSG (fun _ : Fin 3 ↦ PUnit.{1}) pisgLemma31B ∧
      (∀ t : Fin 3,
        IsSGOptimalStrategyPair hq r (isSGBehavioral₁_pure (f t))
          (isSGBehavioral₂_pure (g t)) (fun _ ↦ 0)) ∧
      let fStar : Fin 3 → PUnit.{1} := fun t ↦ f t t
      let gStar : ∀ s : Fin 3, pisgLemma31B s := fun t ↦ g t t
      sgLimitingAvgPayoff hq r 0 (isSGBehavioral₁_pure fStar) (isSGBehavioral₂_pure gStar) = 10 ∧
      sgLimitingAvgPayoff hq r 1
        (isSGBehavioral₁_pure fStar) (isSGBehavioral₂_pure gStar) = 10 := by
  have hdiagG : (fun t : Fin 3 ↦ pisgLemma31GFam t t) = pisgLemma31GStar := by
    ext t; fin_cases t <;> rfl
  refine ⟨pisgLemma31Q, pisgLemma31R, isSGTransitionLaw_pisgLemma31Q,
    fun _ ↦ pisgLemma31F0, pisgLemma31GFam,
    isPerfectInfoSG_iff_subsingleton.mpr fun _ ↦ Or.inr inferInstance,
    fun t ↦ ?_, ?_⟩
  · fin_cases t
    · exact isSGOptimalStrategyPair_pisgLemma31G0
    · exact isSGOptimalStrategyPair_pisgLemma31G1
    · exact isSGOptimalStrategyPair_pisgLemma31G2
  · change sgLimitingAvgPayoff isSGTransitionLaw_pisgLemma31Q pisgLemma31R 0
        (isSGBehavioral₁_pure pisgLemma31F0)
        (isSGBehavioral₂_pure (fun t ↦ pisgLemma31GFam t t)) = 10 ∧
      sgLimitingAvgPayoff isSGTransitionLaw_pisgLemma31Q pisgLemma31R 1
        (isSGBehavioral₁_pure pisgLemma31F0)
        (isSGBehavioral₂_pure (fun t ↦ pisgLemma31GFam t t)) = 10
    rw [hdiagG]
    exact pisgLemma31_diagonal_payoff

end Lemma31Counterexample

/-! ### 4. Strict disproof of Lemma 3.1 under all Section 3 standing hypotheses -/

section Lemma31StrictDisproof

/-- Player-I action spaces in the four-state Lemma 3.1 disproof (`PUnit` at `0, 1, 2` and
`Fin 2` at `3`). -/
abbrev pisgLemma31DisproofA : Fin 4 → Type
  | 0 => PUnit | 1 => PUnit | 2 => PUnit | 3 => Fin 2

/-- Player-II action spaces in the four-state Lemma 3.1 disproof (`Fin 2` at `0, 1, 2` and
`PUnit` at `3`). -/
abbrev pisgLemma31DisproofB : Fin 4 → Type
  | 0 => Fin 2 | 1 => Fin 2 | 2 => Fin 2 | 3 => PUnit

/-- `Fintype` instance for `pisgLemma31DisproofA`. -/
local instance instFintypePisgLemma31DisproofA : ∀ s, Fintype (pisgLemma31DisproofA s)
  | 0 => inferInstanceAs (Fintype PUnit) | 1 => inferInstanceAs (Fintype PUnit)
  | 2 => inferInstanceAs (Fintype PUnit) | 3 => inferInstanceAs (Fintype (Fin 2))

/-- `Fintype` instance for `pisgLemma31DisproofB`. -/
local instance instFintypePisgLemma31DisproofB : ∀ s, Fintype (pisgLemma31DisproofB s)
  | 0 => inferInstanceAs (Fintype (Fin 2)) | 1 => inferInstanceAs (Fintype (Fin 2))
  | 2 => inferInstanceAs (Fintype (Fin 2)) | 3 => inferInstanceAs (Fintype PUnit)

/-- `Nonempty` instance for `pisgLemma31DisproofA`. -/
local instance instNonemptyPisgLemma31DisproofA : ∀ s, Nonempty (pisgLemma31DisproofA s)
  | 0 => ⟨PUnit.unit⟩ | 1 => ⟨PUnit.unit⟩ | 2 => ⟨PUnit.unit⟩ | 3 => ⟨0⟩

/-- `Nonempty` instance for `pisgLemma31DisproofB`. -/
local instance instNonemptyPisgLemma31DisproofB : ∀ s, Nonempty (pisgLemma31DisproofB s)
  | 0 => ⟨0⟩ | 1 => ⟨0⟩ | 2 => ⟨0⟩ | 3 => ⟨PUnit.unit⟩

private noncomputable def pisgLemma31DisproofQ :
    ∀ s : Fin 4, pisgLemma31DisproofA s → pisgLemma31DisproofB s → Fin 4 → ℝ
  | 0, _, (0 : Fin 2), s' => if s' = 2 then 1 else 0
  | 0, _, (1 : Fin 2), s' => if s' = 1 then 1 else 0
  | 1, _, (0 : Fin 2), s' => if s' = 2 then 1 else 0
  | 1, _, (1 : Fin 2), s' => if s' = 0 then 1 else 0
  | 2, _, (0 : Fin 2), s' => if s' = 2 then 1 else 0
  | 2, _, (1 : Fin 2), s' => if s' = 2 then 1 else 0
  | 3, (0 : Fin 2), _, s' => if s' = 2 then 1 else 0
  | 3, (1 : Fin 2), _, s' => if s' = 2 then 1 else 0

private noncomputable def pisgLemma31DisproofR :
    ∀ s : Fin 4, pisgLemma31DisproofA s → pisgLemma31DisproofB s → ℝ
  | 0, _, (0 : Fin 2) => 0 | 0, _, (1 : Fin 2) => 10
  | 1, _, (0 : Fin 2) => 0 | 1, _, (1 : Fin 2) => 10
  | 2, _, (0 : Fin 2) => 0 | 2, _, (1 : Fin 2) => 0
  | 3, (0 : Fin 2), _ => 0 | 3, (1 : Fin 2), _ => 0

private def pisgLemma31DisproofF0 : ∀ s : Fin 4, pisgLemma31DisproofA s
  | 0 => PUnit.unit | 1 => PUnit.unit | 2 => PUnit.unit | 3 => (0 : Fin 2)

private def pisgLemma31DisproofGFam : Fin 4 → ∀ s : Fin 4, pisgLemma31DisproofB s
  | 0, 0 => (1 : Fin 2) | 0, 1 => (0 : Fin 2) | 0, 2 => (0 : Fin 2) | 0, 3 => PUnit.unit
  | 1, 0 => (0 : Fin 2) | 1, 1 => (1 : Fin 2) | 1, 2 => (0 : Fin 2) | 1, 3 => PUnit.unit
  | 2, 0 => (0 : Fin 2) | 2, 1 => (0 : Fin 2) | 2, 2 => (0 : Fin 2) | 2, 3 => PUnit.unit
  | 3, 0 => (0 : Fin 2) | 3, 1 => (0 : Fin 2) | 3, 2 => (0 : Fin 2) | 3, 3 => PUnit.unit

private def pisgLemma31DisproofGStar : ∀ s : Fin 4, pisgLemma31DisproofB s
  | 0 => (1 : Fin 2) | 1 => (1 : Fin 2) | 2 => (0 : Fin 2) | 3 => PUnit.unit

private lemma isSGTransitionLaw_pisgLemma31DisproofQ :
    IsSGTransitionLaw pisgLemma31DisproofQ := by
  intro s a b; fin_cases s
  · cases a; fin_cases b <;> refine ⟨fun s' ↦ by fin_cases s' <;>
      norm_num [pisgLemma31DisproofQ], by norm_num [Fin.sum_univ_four, pisgLemma31DisproofQ]⟩
  · cases a; fin_cases b <;> refine ⟨fun s' ↦ by fin_cases s' <;>
      norm_num [pisgLemma31DisproofQ], by norm_num [Fin.sum_univ_four, pisgLemma31DisproofQ]⟩
  · cases a; fin_cases b <;> refine ⟨fun s' ↦ by fin_cases s' <;>
      norm_num [pisgLemma31DisproofQ], by norm_num [Fin.sum_univ_four, pisgLemma31DisproofQ]⟩
  · cases b; fin_cases a <;> refine ⟨fun s' ↦ by fin_cases s' <;>
      norm_num [pisgLemma31DisproofQ], by norm_num [Fin.sum_univ_four, pisgLemma31DisproofQ]⟩

private lemma isSGOptimalStrategyPair_pisgLemma31Disproof_fam :
    ∀ t : Fin 4, IsSGOptimalStrategyPair isSGTransitionLaw_pisgLemma31DisproofQ
      pisgLemma31DisproofR (isSGBehavioral₁_pure pisgLemma31DisproofF0)
      (isSGBehavioral₂_pure (pisgLemma31DisproofGFam t)) (fun _ ↦ 0) := by
  have hr_nonneg : ∀ s a b, (0 : ℝ) ≤ pisgLemma31DisproofR s a b := by
    intro s a b; fin_cases s
    · cases a; fin_cases b <;> norm_num [pisgLemma31DisproofR]
    · cases a; fin_cases b <;> norm_num [pisgLemma31DisproofR]
    · cases a; fin_cases b <;> norm_num [pisgLemma31DisproofR]
    · cases b; fin_cases a <;> norm_num [pisgLemma31DisproofR]
  let hFam : Fin 4 → Fin 4 → ℝ
    | 0, 0 => 10 | 1, 1 => 10 | _, _ => 0
  intro t s
  refine ⟨fun π₁ hπ₁ ↦ ?_, fun π₂ hπ₂ ↦ ?_⟩
  · refine sgLimitingAvgPayoff_le_of_modified_bias isSGTransitionLaw_pisgLemma31DisproofQ
      pisgLemma31DisproofR (isSGStationary₂_pure (pisgLemma31DisproofGFam t))
      (φ := fun _ ↦ 0) (w := hFam t) (fun _ _ ↦ by simp) (fun u a ↦ ?_) hπ₁ s
    rw [sum_sgPureStationary_mul (pisgLemma31DisproofGFam t) u (fun b ↦
      pisgLemma31DisproofR u a b +
        (∑ s' : Fin 4, pisgLemma31DisproofQ u a b s' * hFam t s') - hFam t u)]
    fin_cases u
    · cases a; fin_cases t <;> norm_num [Fin.sum_univ_four, pisgLemma31DisproofGFam,
        pisgLemma31DisproofQ, pisgLemma31DisproofR, hFam]
    · cases a; fin_cases t <;> norm_num [Fin.sum_univ_four, pisgLemma31DisproofGFam,
        pisgLemma31DisproofQ, pisgLemma31DisproofR, hFam]
    · cases a; fin_cases t <;> norm_num [Fin.sum_univ_four, pisgLemma31DisproofGFam,
        pisgLemma31DisproofQ, pisgLemma31DisproofR, hFam]
    · fin_cases a <;> fin_cases t <;> norm_num [Fin.sum_univ_four, pisgLemma31DisproofGFam,
        pisgLemma31DisproofQ, pisgLemma31DisproofR, hFam]
  · refine sgLimitingAvgPayoff_ge_of_modified_bias isSGTransitionLaw_pisgLemma31DisproofQ
      pisgLemma31DisproofR (isSGStationary_pure pisgLemma31DisproofF0)
      (φ := fun _ ↦ 0) (w := fun _ ↦ 0) (fun _ _ ↦ by simp) (fun u b ↦ ?_) hπ₂ s
    simp_rw [mul_zero, Finset.sum_const_zero, add_zero, sub_zero]
    rw [sum_sgPureStationary_mul pisgLemma31DisproofF0 u (fun a ↦ pisgLemma31DisproofR u a b)]
    exact hr_nonneg u (pisgLemma31DisproofF0 u) b

/-- Strict disproof of Section 3, Lemma 3.1 (`PISG.tex:306-327`, Eq. (3.13)) under **all**
standing hypotheses (`S₁ = {3}` and `S₂ = {0, 1, 2}` both nonempty, uniform non-dummy action
cardinality `d = 2`, and two-sided per-initial-state optimal pairs `(f_t, g_t)`): the diagonal
strategy pair `(f*, g*)` yields limiting average payoff `10` from initial state `0`, whereas
Player II's strategy `g₂ = (0, 0, 0, unit)` achieves payoff `0`, directly refuting Eq. (3.13). -/
theorem lemma31_disproof :
    ∃ (S₁ S₂ : Set (Fin 4))
      (q : ∀ s : Fin 4, pisgLemma31DisproofA s → pisgLemma31DisproofB s → Fin 4 → ℝ)
      (r : ∀ s : Fin 4, pisgLemma31DisproofA s → pisgLemma31DisproofB s → ℝ)
      (hq : IsSGTransitionLaw q)
      (f : Fin 4 → ∀ s : Fin 4, pisgLemma31DisproofA s)
      (g : Fin 4 → ∀ s : Fin 4, pisgLemma31DisproofB s),
      IsPerfectInfoSGDecomp (A := pisgLemma31DisproofA) (B := pisgLemma31DisproofB) S₁ S₂ ∧
      S₁.Nonempty ∧ S₂.Nonempty ∧
      (∀ s ∈ S₁, Fintype.card (pisgLemma31DisproofA s) = 2) ∧
      (∀ s ∈ S₂, Fintype.card (pisgLemma31DisproofB s) = 2) ∧
      (∀ t : Fin 4, IsSGOptimalStrategyPair hq r (isSGBehavioral₁_pure (f t))
        (isSGBehavioral₂_pure (g t)) (fun _ ↦ 0)) ∧
      let fStar : ∀ s : Fin 4, pisgLemma31DisproofA s := fun t ↦ f t t
      let gStar : ∀ s : Fin 4, pisgLemma31DisproofB s := fun t ↦ g t t
      let g₂ : ∀ s : Fin 4, pisgLemma31DisproofB s := g 2
      sgLimitingAvgPayoff hq r 0 (isSGBehavioral₁_pure fStar) (isSGBehavioral₂_pure gStar) = 10 ∧
      sgLimitingAvgPayoff hq r 0 (isSGBehavioral₁_pure fStar) (isSGBehavioral₂_pure g₂) = 0 ∧
      ¬ (∀ (t : Fin 4) (g' : ∀ s : Fin 4, pisgLemma31DisproofB s),
        sgLimitingAvgPayoff hq r t (isSGBehavioral₁_pure fStar) (isSGBehavioral₂_pure gStar) ≤
          sgLimitingAvgPayoff hq r t
            (isSGBehavioral₁_pure fStar) (isSGBehavioral₂_pure g')) := by
  have hdiagG : (fun t : Fin 4 ↦ pisgLemma31DisproofGFam t t) = pisgLemma31DisproofGStar := by
    ext t; fin_cases t <;> rfl
  have hdecomp : IsPerfectInfoSGDecomp (A := pisgLemma31DisproofA) (B := pisgLemma31DisproofB)
      ({3} : Set (Fin 4)) ({0, 1, 2} : Set (Fin 4)) := by
    rw [isPerfectInfoSGDecomp_iff, Set.eq_univ_iff_forall, Set.disjoint_left]
    simp [Fin.forall_iff_succ, Fin.isValue]
  have hpayStar : sgLimitingAvgPayoff isSGTransitionLaw_pisgLemma31DisproofQ
      pisgLemma31DisproofR 0 (isSGBehavioral₁_pure pisgLemma31DisproofF0)
      (isSGBehavioral₂_pure pisgLemma31DisproofGStar) = 10 := by
    refine sgLimitingAvgPayoff_pureStationary_eq_of_poisson isSGTransitionLaw_pisgLemma31DisproofQ
      pisgLemma31DisproofR pisgLemma31DisproofF0 pisgLemma31DisproofGStar
      (fun | 0 => 10 | 1 => 10 | 2 => 0 | 3 => 0) (fun _ ↦ 0) (fun u ↦ ?_) (fun u ↦ ?_) 0 <;>
      fin_cases u <;>
      norm_num [Fin.sum_univ_four, pisgLemma31DisproofQ, pisgLemma31DisproofR,
        pisgLemma31DisproofF0, pisgLemma31DisproofGStar]
  have hpayG2 : sgLimitingAvgPayoff isSGTransitionLaw_pisgLemma31DisproofQ
      pisgLemma31DisproofR 0 (isSGBehavioral₁_pure pisgLemma31DisproofF0)
      (isSGBehavioral₂_pure (pisgLemma31DisproofGFam 2)) = 0 := by
    refine sgLimitingAvgPayoff_pureStationary_eq_of_poisson isSGTransitionLaw_pisgLemma31DisproofQ
      pisgLemma31DisproofR pisgLemma31DisproofF0 (pisgLemma31DisproofGFam 2)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun u ↦ ?_) (fun u ↦ ?_) 0 <;>
      fin_cases u <;>
      norm_num [Fin.sum_univ_four, pisgLemma31DisproofQ, pisgLemma31DisproofR,
        pisgLemma31DisproofF0, pisgLemma31DisproofGFam]
  refine ⟨{3}, {0, 1, 2}, pisgLemma31DisproofQ, pisgLemma31DisproofR,
    isSGTransitionLaw_pisgLemma31DisproofQ, fun _ ↦ pisgLemma31DisproofF0,
    pisgLemma31DisproofGFam, hdecomp, ⟨3, Set.mem_singleton 3⟩, ⟨0, by simp⟩,
    by simp, by simp, isSGOptimalStrategyPair_pisgLemma31Disproof_fam, ?_⟩
  dsimp only; rw [hdiagG]
  refine ⟨hpayStar, hpayG2, fun hle ↦ ?_⟩
  have hcontra := hle 0 (pisgLemma31DisproofGFam 2)
  rw [hpayStar, hpayG2] at hcontra; norm_num at hcontra

/-- Non-vacuity witness showing that all standing hypotheses of Section 3, Lemma 3.1
(`PISG.tex:207, 306-327`)—including nonempty `S₁ = {3}` and `S₂ = {0, 1, 2}`, uniform non-dummy
action cardinality `d = 2`, and two-sided optimal pairs `(f_t, g_t)` at every initial state `t`—are
jointly satisfiable on a four-state PISG. -/
theorem lemma31_hypotheses_nonvacuous :
    ∃ (S₁ S₂ : Set (Fin 4))
      (q : ∀ s : Fin 4, pisgLemma31DisproofA s → pisgLemma31DisproofB s → Fin 4 → ℝ)
      (r : ∀ s : Fin 4, pisgLemma31DisproofA s → pisgLemma31DisproofB s → ℝ)
      (hq : IsSGTransitionLaw q)
      (f : Fin 4 → ∀ s : Fin 4, pisgLemma31DisproofA s)
      (g : Fin 4 → ∀ s : Fin 4, pisgLemma31DisproofB s),
      IsPerfectInfoSGDecomp (A := pisgLemma31DisproofA) (B := pisgLemma31DisproofB) S₁ S₂ ∧
      S₁.Nonempty ∧ S₂.Nonempty ∧
      (∀ s ∈ S₁, Fintype.card (pisgLemma31DisproofA s) = 2) ∧
      (∀ s ∈ S₂, Fintype.card (pisgLemma31DisproofB s) = 2) ∧
      (∀ t : Fin 4, IsSGOptimalStrategyPair hq r (isSGBehavioral₁_pure (f t))
        (isSGBehavioral₂_pure (g t)) (fun _ ↦ 0)) := by
  obtain ⟨S₁, S₂, q, r, hq, f, g, hde, hs1, hs2, hc1, hc2, hopt, _⟩ := lemma31_disproof
  exact ⟨S₁, S₂, q, r, hq, f, g, hde, hs1, hs2, hc1, hc2, hopt⟩

end Lemma31StrictDisproof

/-! ### 5. Counterexample to Section 3's 2×2 submatrix pure saddle-point claim -/

section SubmatrixSaddleCounterexample

/-- Player-I action spaces in the 2×2 submatrix saddle-point counterexample (`Fin 2` at `0` and
`PUnit` at `1, 2`). -/
abbrev pisgSubmatrixA : Fin 3 → Type
  | 0 => Fin 2 | 1 => PUnit | 2 => PUnit

/-- Player-II action spaces in the 2×2 submatrix saddle-point counterexample (`PUnit` at `0` and
`Fin 2` at `1, 2`). -/
abbrev pisgSubmatrixB : Fin 3 → Type
  | 0 => PUnit | 1 => Fin 2 | 2 => Fin 2

/-- `Fintype` instance for `pisgSubmatrixA`. -/
local instance instFintypePisgSubmatrixA : ∀ s, Fintype (pisgSubmatrixA s)
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | 1 => inferInstanceAs (Fintype PUnit) | 2 => inferInstanceAs (Fintype PUnit)

/-- `Fintype` instance for `pisgSubmatrixB`. -/
local instance instFintypePisgSubmatrixB : ∀ s, Fintype (pisgSubmatrixB s)
  | 0 => inferInstanceAs (Fintype PUnit)
  | 1 => inferInstanceAs (Fintype (Fin 2)) | 2 => inferInstanceAs (Fintype (Fin 2))

/-- `Nonempty` instance for `pisgSubmatrixA`. -/
local instance instNonemptyPisgSubmatrixA : ∀ s, Nonempty (pisgSubmatrixA s)
  | 0 => ⟨0⟩ | 1 => ⟨PUnit.unit⟩ | 2 => ⟨PUnit.unit⟩

/-- `Nonempty` instance for `pisgSubmatrixB`. -/
local instance instNonemptyPisgSubmatrixB : ∀ s, Nonempty (pisgSubmatrixB s)
  | 0 => ⟨PUnit.unit⟩ | 1 => ⟨0⟩ | 2 => ⟨0⟩

private noncomputable def pisgSubmatrixQ :
    ∀ s : Fin 3, pisgSubmatrixA s → pisgSubmatrixB s → Fin 3 → ℝ
  | 0, (0 : Fin 2), _, s' => if s' = 1 then 1 else 0
  | 0, (1 : Fin 2), _, s' => if s' = 2 then 1 else 0
  | 1, _, (0 : Fin 2), s' => if s' = 1 then 1 else 0
  | 1, _, (1 : Fin 2), s' => if s' = 1 then 1 else 0
  | 2, _, (0 : Fin 2), s' => if s' = 2 then 1 else 0
  | 2, _, (1 : Fin 2), s' => if s' = 2 then 1 else 0

private noncomputable def pisgSubmatrixR :
    ∀ s : Fin 3, pisgSubmatrixA s → pisgSubmatrixB s → ℝ
  | 0, (0 : Fin 2), _ => 0 | 0, (1 : Fin 2), _ => 0
  | 1, _, (0 : Fin 2) => 1 | 1, _, (1 : Fin 2) => 0
  | 2, _, (0 : Fin 2) => 0 | 2, _, (1 : Fin 2) => 1

private def pisgSubmatrixF1 : ∀ s : Fin 3, pisgSubmatrixA s
  | 0 => (0 : Fin 2) | 1 => PUnit.unit | 2 => PUnit.unit

private def pisgSubmatrixF2 : ∀ s : Fin 3, pisgSubmatrixA s
  | 0 => (1 : Fin 2) | 1 => PUnit.unit | 2 => PUnit.unit

private def pisgSubmatrixG1 : ∀ s : Fin 3, pisgSubmatrixB s
  | 0 => PUnit.unit | 1 => (0 : Fin 2) | 2 => (0 : Fin 2)

private def pisgSubmatrixG2 : ∀ s : Fin 3, pisgSubmatrixB s
  | 0 => PUnit.unit | 1 => (1 : Fin 2) | 2 => (1 : Fin 2)

private lemma isSGTransitionLaw_pisgSubmatrixQ : IsSGTransitionLaw pisgSubmatrixQ := by
  intro s a b; fin_cases s
  · cases b; fin_cases a <;> refine ⟨fun s' ↦ by fin_cases s' <;>
      norm_num [pisgSubmatrixQ], by norm_num [Fin.sum_univ_three, pisgSubmatrixQ]⟩
  · cases a; fin_cases b <;> refine ⟨fun s' ↦ by fin_cases s' <;>
      norm_num [pisgSubmatrixQ], by norm_num [Fin.sum_univ_three, pisgSubmatrixQ]⟩
  · cases a; fin_cases b <;> refine ⟨fun s' ↦ by fin_cases s' <;>
      norm_num [pisgSubmatrixQ], by norm_num [Fin.sum_univ_three, pisgSubmatrixQ]⟩

/-- Counterexample to Section 3's `2 × 2` submatrix pure saddle-point claim (`PISG.tex:216-304`):
on a three-state PISG with `S₁ = {0}` and `S₂ = {1, 2}`, Player I's choice at state `0` selects
which recurrent class (`{1}` vs `{2}`) in `S₂` is entered, so the `2 × 2` submatrix of
`(f₁, f₂) × (g₁, g₂)` at initial state `0` equals `[[1, 0], [0, 1]]` and has no pure saddle
point. -/
theorem submatrix_twoByTwo_saddle_counterexample :
    ∃ (q : ∀ s : Fin 3, pisgSubmatrixA s → pisgSubmatrixB s → Fin 3 → ℝ)
      (r : ∀ s : Fin 3, pisgSubmatrixA s → pisgSubmatrixB s → ℝ)
      (hq : IsSGTransitionLaw q)
      (f₁ f₂ : ∀ s : Fin 3, pisgSubmatrixA s)
      (g₁ g₂ : ∀ s : Fin 3, pisgSubmatrixB s),
      IsPerfectInfoSGDecomp (A := pisgSubmatrixA) (B := pisgSubmatrixB) {0} {1, 2} ∧
      ({0} : Set (Fin 3)).Nonempty ∧ ({1, 2} : Set (Fin 3)).Nonempty ∧
      sgLimitingAvgPayoff hq r 0 (isSGBehavioral₁_pure f₁) (isSGBehavioral₂_pure g₁) = 1 ∧
      sgLimitingAvgPayoff hq r 0 (isSGBehavioral₁_pure f₁) (isSGBehavioral₂_pure g₂) = 0 ∧
      sgLimitingAvgPayoff hq r 0 (isSGBehavioral₁_pure f₂) (isSGBehavioral₂_pure g₁) = 0 ∧
      sgLimitingAvgPayoff hq r 0 (isSGBehavioral₁_pure f₂) (isSGBehavioral₂_pure g₂) = 1 ∧
      let M : Fin 2 → Fin 2 → ℝ := fun i j ↦
        sgLimitingAvgPayoff hq r 0
          (isSGBehavioral₁_pure (if i = 0 then f₁ else f₂))
          (isSGBehavioral₂_pure (if j = 0 then g₁ else g₂))
      ¬ ∃ i j : Fin 2, (∀ i' : Fin 2, M i' j ≤ M i j) ∧ (∀ j' : Fin 2, M i j ≤ M i j') := by
  have hdecomp : IsPerfectInfoSGDecomp (A := pisgSubmatrixA) (B := pisgSubmatrixB) {0} {1, 2} := by
    rw [isPerfectInfoSGDecomp_iff, Set.eq_univ_iff_forall, Set.disjoint_left]
    simp [Fin.forall_iff_succ, Fin.isValue]
  have h11 : sgLimitingAvgPayoff isSGTransitionLaw_pisgSubmatrixQ pisgSubmatrixR 0
      (isSGBehavioral₁_pure pisgSubmatrixF1) (isSGBehavioral₂_pure pisgSubmatrixG1) = 1 := by
    refine sgLimitingAvgPayoff_pureStationary_eq_of_poisson isSGTransitionLaw_pisgSubmatrixQ
      pisgSubmatrixR pisgSubmatrixF1 pisgSubmatrixG1
      (fun | 0 => 1 | 1 => 1 | 2 => 0) (fun | 0 => -1 | 1 => 0 | 2 => 0)
      (fun u ↦ ?_) (fun u ↦ ?_) 0 <;>
      fin_cases u <;>
      norm_num [Fin.sum_univ_three, pisgSubmatrixQ, pisgSubmatrixR,
        pisgSubmatrixF1, pisgSubmatrixG1]
  have h12 : sgLimitingAvgPayoff isSGTransitionLaw_pisgSubmatrixQ pisgSubmatrixR 0
      (isSGBehavioral₁_pure pisgSubmatrixF1) (isSGBehavioral₂_pure pisgSubmatrixG2) = 0 := by
    refine sgLimitingAvgPayoff_pureStationary_eq_of_poisson isSGTransitionLaw_pisgSubmatrixQ
      pisgSubmatrixR pisgSubmatrixF1 pisgSubmatrixG2
      (fun | 0 => 0 | 1 => 0 | 2 => 1) (fun _ ↦ 0) (fun u ↦ ?_) (fun u ↦ ?_) 0 <;>
      fin_cases u <;>
      norm_num [Fin.sum_univ_three, pisgSubmatrixQ, pisgSubmatrixR,
        pisgSubmatrixF1, pisgSubmatrixG2]
  have h21 : sgLimitingAvgPayoff isSGTransitionLaw_pisgSubmatrixQ pisgSubmatrixR 0
      (isSGBehavioral₁_pure pisgSubmatrixF2) (isSGBehavioral₂_pure pisgSubmatrixG1) = 0 := by
    refine sgLimitingAvgPayoff_pureStationary_eq_of_poisson isSGTransitionLaw_pisgSubmatrixQ
      pisgSubmatrixR pisgSubmatrixF2 pisgSubmatrixG1
      (fun | 0 => 0 | 1 => 1 | 2 => 0) (fun _ ↦ 0) (fun u ↦ ?_) (fun u ↦ ?_) 0 <;>
      fin_cases u <;>
      norm_num [Fin.sum_univ_three, pisgSubmatrixQ, pisgSubmatrixR,
        pisgSubmatrixF2, pisgSubmatrixG1]
  have h22 : sgLimitingAvgPayoff isSGTransitionLaw_pisgSubmatrixQ pisgSubmatrixR 0
      (isSGBehavioral₁_pure pisgSubmatrixF2) (isSGBehavioral₂_pure pisgSubmatrixG2) = 1 := by
    refine sgLimitingAvgPayoff_pureStationary_eq_of_poisson isSGTransitionLaw_pisgSubmatrixQ
      pisgSubmatrixR pisgSubmatrixF2 pisgSubmatrixG2
      (fun | 0 => 1 | 1 => 0 | 2 => 1) (fun | 0 => -1 | 1 => 0 | 2 => 0)
      (fun u ↦ ?_) (fun u ↦ ?_) 0 <;>
      fin_cases u <;>
      norm_num [Fin.sum_univ_three, pisgSubmatrixQ, pisgSubmatrixR,
        pisgSubmatrixF2, pisgSubmatrixG2]
  refine ⟨pisgSubmatrixQ, pisgSubmatrixR, isSGTransitionLaw_pisgSubmatrixQ,
    pisgSubmatrixF1, pisgSubmatrixF2, pisgSubmatrixG1, pisgSubmatrixG2,
    hdecomp, ⟨0, Set.mem_singleton 0⟩, ⟨1, by simp⟩, h11, h12, h21, h22, ?_⟩
  dsimp only
  rintro ⟨i, j, hrow, hcol⟩
  fin_cases i <;> fin_cases j
  · have hle := hcol 1; dsimp only at hle; norm_num [h11, h12] at hle
  · have hle := hrow 1; dsimp only at hle; norm_num [h12, h22] at hle
  · have hle := hrow 0; dsimp only at hle; norm_num [h11, h21] at hle
  · have hle := hcol 0; dsimp only at hle; norm_num [h21, h22] at hle

end SubmatrixSaddleCounterexample

end Papers.arxiv_2302_07151
