module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiacai Liu, Wenye Li, Dachao Lin, Ke Wei,
   Zhihua Zhang, "On the Convergence of Projected Policy Gradient for Any Constant Step Sizes",
   arXiv:2311.01104 (v1), https://arxiv.org/abs/2311.01104v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01104.SimplexUpdate

import PaperLib.Optimization.FirstOrder.DescentRecurrence
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Sublinear Convergence of Projected Policy Gradient for Arbitrary Constant Step Sizes

Formalization of Section 3 of `arXiv:2311.01104v1`
(`3.Sublinear.tex`), establishing global `O(1 / k)` sublinear
convergence of Projected Policy Gradient (PPG) for arbitrary positive constant step sizes under
standard Lean axioms:

- Exact variance-plus-outside-support decomposition of the one-step prototype improvement
  function `f_s(η_s) = ∑_a π^+_{s,a}(η_s) A^π_{s,a}`;
- Rational lower bound `f_s(η_s) ≥ (max_a A^π_{s,a})^2 / (max_a A^π_{s,a} + (2 + 5 |A|) / η_s)`
  via support-set variance reduction, the simplex projection gap inequality, and Cauchy–Schwarz;
- Discounted state-visitation mismatch ratio `‖d^*_ρ / ρ‖_∞` (`visitationRatioSup`), Jensen's
  inequality for `x ↦ x^2 / (x + c)` on `[0, ∞)`, one-step quadratic suboptimality decrease, and
  global `O(1 / k)` sublinear convergence of `ppgSeq` for any constant step size `η > 0`, together
  with the smoothness-step (`η = (1 - γ)^3 / (2 γ |A|)`) and large-step
  (`η ≥ (2 + 5 |A|) / μMin`) specializations.

## Main declarations

- `Papers.arxiv_2311_01104.improvementFn`, `Papers.arxiv_2311_01104.improvementFn_eq`,
  `Papers.arxiv_2311_01104.improvementFn_eq_sdiff`: one-step prototype improvement function and
  its variance-plus-gap identity.
- `Papers.arxiv_2311_01104.improvementFn_ge`: rational lower bound on `improvementFn` for any
  `η_s > 0`.
- `Papers.arxiv_2311_01104.visitationRatioSup`,
  `Papers.arxiv_2311_01104.one_le_visitationRatioSup`,
  `Papers.arxiv_2311_01104.stateVisitation_le_visitationRatioSup_mul`: supremum visitation
  mismatch ratio `‖d^*_ρ / ρ‖_∞`.
- `Papers.arxiv_2311_01104.ppgStep_suboptimality_decrease_ge`,
  `Papers.arxiv_2311_01104.ppgSeq_sublinear_convergence`,
  `Papers.arxiv_2311_01104.ppgSeq_sublinear_convergence_of_pos`,
  `Papers.arxiv_2311_01104.ppgSeq_sublinear_convergence_init`,
  `Papers.arxiv_2311_01104.ppgSeq_sublinear_smoothness_step`,
  `Papers.arxiv_2311_01104.ppgSeq_sublinear_large_step`: global sublinear convergence of PPG and
  step-size corollaries.

## Source correspondence

Corresponds to `3.Sublinear.tex`:
- Lemma `\ref{Improvement expression}` and `\eqref{lambda expression}`: `improvementFn_eq`,
  `improvementFn_eq_sdiff`.
- Theorem `\ref{theorem:improvement lower bound for PPG}` (`\eqref{ieq: 1}`,
  `\eqref{ieq: 1 argument}`, `\eqref{upper_bound_of_G2}`, `\eqref{ieq: 2}`,
  `\eqref{lower bound of f}`): `improvementFn_ge`.
- Theorem `\ref{theorem:sublinear of PPG}` (`\eqref{eq:sublinear}`,
  `\eqref{lower_bound_of_error_difference}`, `\eqref{expectation_of_max_A}`,
  `\eqref{delta bound}`): `ppgStep_suboptimality_decrease_ge`, `ppgSeq_sublinear_convergence`,
  `ppgSeq_sublinear_convergence_of_pos`, `ppgSeq_sublinear_convergence_init`.
- Step-size specializations comparing against `\eqref{PPG_result_2}`:
  `ppgSeq_sublinear_smoothness_step`, `ppgSeq_sublinear_large_step`.

## Formalization Notes

None in Section 3.
-/

public section
noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2311_01104

section ImprovementFunction

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- One-step prototype advantage inner product `f_s(η_s) = ∑ a, π^+_{s,a}(η_s) * A^π(s, a)` at
state `s` with local step size `ηs`. -/
def improvementFn (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (ηs : ℝ) (s : S) : ℝ :=
  ∑ a : A, (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal * advantage P r hγ₀ hγ₁ π s a

lemma improvementFn_def (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (ηs : ℝ) (s : S) :
    improvementFn P r hγ₀ hγ₁ π ηs s =
      ∑ a : A, (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal * advantage P r hγ₀ hγ₁ π s a := by
  rfl

@[simp, grind =]
lemma improvementFn_apply (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (ηs : ℝ) (s : S) :
    improvementFn P r hγ₀ hγ₁ π ηs s =
      ∑ a : A, (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal * advantage P r hγ₀ hγ₁ π s a := by
  rfl

/-- For any nonnegative step size `ηs ≥ 0`, the one-step prototype improvement `improvementFn` is
nonnegative. -/
lemma improvementFn_nonneg {P : S → A → PMF S} {r : S → A → S → ℝ} {γ : ℝ}
    {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} (π : S → PMF A) {ηs : ℝ} (hη : 0 ≤ ηs) (s : S) :
    0 ≤ improvementFn P r hγ₀ hγ₁ π ηs s := by
  rw [improvementFn_def]
  exact prototypeStep_sum_mul_advantage_nonneg π hη s

private lemma prototypeStep_lam_eq [DecidableEq A] {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} (π : S → PMF A) (ηs : ℝ) (s : S) {lam : ℝ}
    (hmax : ∀ a : A, (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal =
      max 0 ((π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a + lam)) :
    lam = (1 / ((supportSet P r hγ₀ hγ₁ π ηs s).card : ℝ)) *
      ((∑ a' ∈ Finset.univ \ supportSet P r hγ₀ hγ₁ π ηs s, (π s a').toReal) -
        ηs * ∑ a ∈ supportSet P r hγ₀ hγ₁ π ηs s, advantage P r hγ₀ hγ₁ π s a) := by
  set B := supportSet P r hγ₀ hγ₁ π ηs s
  have hB_ne : B.Nonempty := supportSet_nonempty P r hγ₀ hγ₁ π ηs s
  have hB_pos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB_ne.card_pos
  have honB : ∀ a ∈ B, (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal =
      (π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a + lam := fun a ha ↦ by
    have hpos : 0 < (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal := mem_supportSet_iff.mp ha
    rw [hmax a] at hpos ⊢
    rcases le_total ((π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a + lam) 0 with hle | hge
    · rw [max_eq_left hle] at hpos
      exact absurd hpos (lt_irrefl _)
    · exact max_eq_right hge
  have hsum1 : 1 = (∑ a ∈ B, (π s a).toReal) +
      ηs * (∑ a ∈ B, advantage P r hγ₀ hγ₁ π s a) + (B.card : ℝ) * lam := by
    calc
      (1 : ℝ) = ∑ a ∈ B, (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal :=
          (sum_supportSet_toReal_eq_one P r hγ₀ hγ₁ π ηs s).symm
      _ = ∑ a ∈ B, ((π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a + lam) :=
          Finset.sum_congr rfl honB
      _ = (∑ a ∈ B, (π s a).toReal) +
            ηs * (∑ a ∈ B, advantage P r hγ₀ hγ₁ π s a) + (B.card : ℝ) * lam := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hpi_part : (∑ a ∈ B, (π s a).toReal) +
      (∑ a' ∈ Finset.univ \ B, (π s a').toReal) = 1 := by
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ B), PMF.sum_toReal_eq_one]
  have hcard_lam : (B.card : ℝ) * lam =
      (∑ a' ∈ Finset.univ \ B, (π s a').toReal) -
        ηs * ∑ a ∈ B, advantage P r hγ₀ hγ₁ π s a := by
    linarith
  calc
    lam = (1 / (B.card : ℝ)) * ((B.card : ℝ) * lam) := by
        field_simp [hB_pos.ne']
    _ = (1 / (B.card : ℝ)) *
          ((∑ a' ∈ Finset.univ \ B, (π s a').toReal) -
            ηs * ∑ a ∈ B, advantage P r hγ₀ hγ₁ π s a) := by
        rw [hcard_lam]

/-- Exact decomposition of `improvementFn` into `ηs` times the unnormalized empirical variance of
`advantage` on `supportSet` plus the `π_s`-weighted mean advantage gap across the set difference
`Finset.univ \ supportSet`. -/
theorem improvementFn_eq_sdiff [DecidableEq A] (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (ηs : ℝ) (s : S) :
    improvementFn P r hγ₀ hγ₁ π ηs s =
      ηs * ((∑ a ∈ supportSet P r hγ₀ hγ₁ π ηs s, advantage P r hγ₀ hγ₁ π s a ^ 2) -
        (1 / ((supportSet P r hγ₀ hγ₁ π ηs s).card : ℝ)) *
          (∑ a ∈ supportSet P r hγ₀ hγ₁ π ηs s, advantage P r hγ₀ hγ₁ π s a) ^ 2) +
      ∑ a' ∈ Finset.univ \ supportSet P r hγ₀ hγ₁ π ηs s,
        (π s a').toReal *
          ((1 / ((supportSet P r hγ₀ hγ₁ π ηs s).card : ℝ)) *
            ∑ a ∈ supportSet P r hγ₀ hγ₁ π ηs s,
              (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s a')) := by
  set B := supportSet P r hγ₀ hγ₁ π ηs s
  have hB_ne : B.Nonempty := supportSet_nonempty P r hγ₀ hγ₁ π ηs s
  have hB_ne_zero : ((B.card : ℝ)) ≠ 0 := (Nat.cast_pos.mpr hB_ne.card_pos).ne'
  obtain ⟨lam, hmax, _⟩ := exists_prototypeStep_eq_max_add P r hγ₀ hγ₁ π ηs s
  have hlam := prototypeStep_lam_eq π ηs s hmax
  have honB : ∀ a ∈ B, (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal =
      (π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a + lam := fun a ha ↦ by
    have hpos : 0 < (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal := mem_supportSet_iff.mp ha
    rw [hmax a] at hpos ⊢
    rcases le_total ((π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a + lam) 0 with hle | hge
    · rw [max_eq_left hle] at hpos
      exact absurd hpos (lt_irrefl _)
    · exact max_eq_right hge
  have hrestrict : improvementFn P r hγ₀ hγ₁ π ηs s =
      ∑ a ∈ B, (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal * advantage P r hγ₀ hγ₁ π s a := by
    rw [improvementFn_def, ← Finset.sum_subset (Finset.subset_univ B)]
    intro a _ ha
    rw [not_mem_supportSet_iff.mp ha, zero_mul]
  have hpi_adv_B : ∑ a ∈ B, (π s a).toReal * advantage P r hγ₀ hγ₁ π s a =
      - ∑ a' ∈ Finset.univ \ B, (π s a').toReal * advantage P r hγ₀ hγ₁ π s a' := by
    have htot : (∑ a ∈ B, (π s a).toReal * advantage P r hγ₀ hγ₁ π s a) +
        (∑ a' ∈ Finset.univ \ B, (π s a').toReal * advantage P r hγ₀ hγ₁ π s a') = 0 := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ B)]
      exact sum_toReal_mul_advantage π s
    linarith
  have hexpand : improvementFn P r hγ₀ hγ₁ π ηs s =
      (∑ a ∈ B, (π s a).toReal * advantage P r hγ₀ hγ₁ π s a) +
      ηs * (∑ a ∈ B, advantage P r hγ₀ hγ₁ π s a ^ 2) +
      lam * (∑ a ∈ B, advantage P r hγ₀ hγ₁ π s a) := by
    rw [hrestrict]
    calc
      ∑ a ∈ B, (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal * advantage P r hγ₀ hγ₁ π s a
        = ∑ a ∈ B, ((π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a + lam) *
            advantage P r hγ₀ hγ₁ π s a :=
          Finset.sum_congr rfl fun a ha ↦ by rw [honB a ha]
      _ = ∑ a ∈ B, ((π s a).toReal * advantage P r hγ₀ hγ₁ π s a +
            ηs * advantage P r hγ₀ hγ₁ π s a ^ 2 + lam * advantage P r hγ₀ hγ₁ π s a) :=
          Finset.sum_congr rfl fun a _ ↦ by ring
      _ = (∑ a ∈ B, (π s a).toReal * advantage P r hγ₀ hγ₁ π s a) +
            ηs * (∑ a ∈ B, advantage P r hγ₀ hγ₁ π s a ^ 2) +
            lam * (∑ a ∈ B, advantage P r hγ₀ hγ₁ π s a) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hout : ∑ a' ∈ Finset.univ \ B,
        (π s a').toReal * ((1 / (B.card : ℝ)) *
          ∑ a ∈ B, (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s a')) =
      (1 / (B.card : ℝ)) * (∑ a' ∈ Finset.univ \ B, (π s a').toReal) *
        (∑ a ∈ B, advantage P r hγ₀ hγ₁ π s a) -
      ∑ a' ∈ Finset.univ \ B, (π s a').toReal * advantage P r hγ₀ hγ₁ π s a' := by
    calc
      ∑ a' ∈ Finset.univ \ B,
          (π s a').toReal * ((1 / (B.card : ℝ)) *
            ∑ a ∈ B, (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s a'))
        = ∑ a' ∈ Finset.univ \ B,
            ((π s a').toReal * ((1 / (B.card : ℝ)) * ∑ a ∈ B, advantage P r hγ₀ hγ₁ π s a) -
              (π s a').toReal * advantage P r hγ₀ hγ₁ π s a') := by
          refine Finset.sum_congr rfl fun a' _ ↦ ?_
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          field_simp [hB_ne_zero]
      _ = (1 / (B.card : ℝ)) * (∑ a' ∈ Finset.univ \ B, (π s a').toReal) *
            (∑ a ∈ B, advantage P r hγ₀ hγ₁ π s a) -
          ∑ a' ∈ Finset.univ \ B, (π s a').toReal * advantage P r hγ₀ hγ₁ π s a' := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
          ring
  rw [hexpand, hpi_adv_B, hlam, hout]
  ring

/-- Exact decomposition of `improvementFn` into `ηs` times the unnormalized empirical variance of
`advantage` on `supportSet` plus the `π_s`-weighted mean advantage gap over actions outside
`supportSet`. -/
theorem improvementFn_eq (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (ηs : ℝ) (s : S) :
    improvementFn P r hγ₀ hγ₁ π ηs s =
      ηs * ((∑ a ∈ supportSet P r hγ₀ hγ₁ π ηs s, advantage P r hγ₀ hγ₁ π s a ^ 2) -
        (1 / ((supportSet P r hγ₀ hγ₁ π ηs s).card : ℝ)) *
          (∑ a ∈ supportSet P r hγ₀ hγ₁ π ηs s, advantage P r hγ₀ hγ₁ π s a) ^ 2) +
      ∑ a' ∈ @Finset.filter A (fun a' ↦ a' ∉ supportSet P r hγ₀ hγ₁ π ηs s)
          (Classical.decPred _) Finset.univ,
        (π s a').toReal *
          ((1 / ((supportSet P r hγ₀ hγ₁ π ηs s).card : ℝ)) *
            ∑ a ∈ supportSet P r hγ₀ hγ₁ π ηs s,
              (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s a')) := by
  classical
  rw [improvementFn_eq_sdiff P r hγ₀ hγ₁ π ηs s]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a'
  rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_sdiff]

end ImprovementFunction

section ImprovementLowerBound

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

private lemma support_variance_lower_bound {P : S → A → PMF S}
    {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} (π : S → PMF A)
    {ηs : ℝ} (hη : 0 < ηs) (s : S) :
    (1 / ((supportSet P r hγ₀ hγ₁ π ηs s).card : ℝ)) *
        (∑ a ∈ supportSet P r hγ₀ hγ₁ π ηs s,
          (Finset.univ.sup' Finset.univ_nonempty (fun b ↦ advantage P r hγ₀ hγ₁ π s b) -
            advantage P r hγ₀ hγ₁ π s a) ^ 2) ≤
      (∑ a ∈ supportSet P r hγ₀ hγ₁ π ηs s, advantage P r hγ₀ hγ₁ π s a ^ 2) -
        (1 / ((supportSet P r hγ₀ hγ₁ π ηs s).card : ℝ)) *
          (∑ a ∈ supportSet P r hγ₀ hγ₁ π ηs s, advantage P r hγ₀ hγ₁ π s a) ^ 2 := by
  classical
  set B := supportSet P r hγ₀ hγ₁ π ηs s
  set M := Finset.univ.sup' Finset.univ_nonempty (fun b ↦ advantage P r hγ₀ hγ₁ π s b)
  set Δ : A → ℝ := fun a ↦ M - advantage P r hγ₀ hγ₁ π s a
  have hB_ne : B.Nonempty := supportSet_nonempty P r hγ₀ hγ₁ π ηs s
  have hB_pos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB_ne.card_pos
  have hvar_shift :
      (∑ a ∈ B, advantage P r hγ₀ hγ₁ π s a ^ 2) -
        (1 / (B.card : ℝ)) * (∑ a ∈ B, advantage P r hγ₀ hγ₁ π s a) ^ 2 =
      (∑ a ∈ B, Δ a ^ 2) - (1 / (B.card : ℝ)) * (∑ a ∈ B, Δ a) ^ 2 := by
    have hsq : ∑ a ∈ B, advantage P r hγ₀ hγ₁ π s a ^ 2 =
        (B.card : ℝ) * M ^ 2 - 2 * M * (∑ a ∈ B, Δ a) + ∑ a ∈ B, Δ a ^ 2 := by
      calc
        ∑ a ∈ B, advantage P r hγ₀ hγ₁ π s a ^ 2
          = ∑ a ∈ B, (M ^ 2 - 2 * M * Δ a + Δ a ^ 2) :=
              Finset.sum_congr rfl fun a _ ↦ by simp only [Δ]; ring
        _ = (B.card : ℝ) * M ^ 2 - 2 * M * (∑ a ∈ B, Δ a) + ∑ a ∈ B, Δ a ^ 2 := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
                nsmul_eq_mul, ← Finset.mul_sum]
    have hlin : ∑ a ∈ B, advantage P r hγ₀ hγ₁ π s a =
        (B.card : ℝ) * M - ∑ a ∈ B, Δ a := by
      calc
        ∑ a ∈ B, advantage P r hγ₀ hγ₁ π s a = ∑ a ∈ B, (M - Δ a) :=
            Finset.sum_congr rfl fun a _ ↦ by simp only [Δ]; ring
        _ = (B.card : ℝ) * M - ∑ a ∈ B, Δ a := by
            simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsq, hlin]
    field_simp [hB_pos.ne']
    ring
  rw [hvar_shift]
  set Bsub := B \ policyOptActions P r hγ₀ hγ₁ π s
  have hsum_Δ : ∑ a ∈ B, Δ a = ∑ a ∈ Bsub, Δ a := by
    rw [← Finset.sum_subset Finset.sdiff_subset]
    intro a haB ha_not
    rw [Finset.mem_sdiff, not_and, not_not] at ha_not
    have hopt := mem_policyOptActions_iff.mp (ha_not haB)
    dsimp only [Δ]
    rw [hopt]
    exact sub_self M
  have hcs : (∑ a ∈ Bsub, Δ a) ^ 2 ≤ (Bsub.card : ℝ) * ∑ a ∈ Bsub, Δ a ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Bsub (fun _ ↦ (1 : ℝ)) Δ
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h
  have hsub_sq : ∑ a ∈ Bsub, Δ a ^ 2 ≤ ∑ a ∈ B, Δ a ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ sq_nonneg _
  obtain ⟨a₀, ha₀_B, ha₀_opt⟩ := exists_mem_policyOptActions_inter_supportSet π hη s
  have hBsub_sub : Bsub ⊆ B.erase a₀ := fun a ha ↦ by
    rw [Finset.mem_sdiff] at ha
    exact Finset.mem_erase.mpr ⟨fun heq ↦ ha.2 (heq ▸ ha₀_opt), ha.1⟩
  have hcard_le : (Bsub.card : ℝ) ≤ (B.card : ℝ) - 1 := by
    have hnat : Bsub.card ≤ (B.erase a₀).card := Finset.card_le_card hBsub_sub
    rw [Finset.card_erase_of_mem ha₀_B] at hnat
    have h1 : 1 ≤ B.card := hB_ne.card_pos
    have hcast : (Bsub.card : ℝ) ≤ ((B.card - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    rwa [Nat.cast_sub h1, Nat.cast_one] at hcast
  have hsq_bound : (∑ a ∈ B, Δ a) ^ 2 ≤ ((B.card : ℝ) - 1) * ∑ a ∈ B, Δ a ^ 2 := by
    rw [hsum_Δ]
    calc
      (∑ a ∈ Bsub, Δ a) ^ 2 ≤ (Bsub.card : ℝ) * ∑ a ∈ Bsub, Δ a ^ 2 := hcs
      _ ≤ (Bsub.card : ℝ) * ∑ a ∈ B, Δ a ^ 2 :=
          mul_le_mul_of_nonneg_left hsub_sq (Nat.cast_nonneg _)
      _ ≤ ((B.card : ℝ) - 1) * ∑ a ∈ B, Δ a ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hdiv_le : (1 / (B.card : ℝ)) * (∑ a ∈ B, Δ a) ^ 2 ≤
      (((B.card : ℝ) - 1) / (B.card : ℝ)) * ∑ a ∈ B, Δ a ^ 2 := by
    calc
      (1 / (B.card : ℝ)) * (∑ a ∈ B, Δ a) ^ 2
        ≤ (1 / (B.card : ℝ)) * (((B.card : ℝ) - 1) * ∑ a ∈ B, Δ a ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_bound (by positivity)
      _ = (((B.card : ℝ) - 1) / (B.card : ℝ)) * ∑ a ∈ B, Δ a ^ 2 := by ring
  have hid : (∑ a ∈ B, Δ a ^ 2) - (((B.card : ℝ) - 1) / (B.card : ℝ)) * ∑ a ∈ B, Δ a ^ 2 =
      (1 / (B.card : ℝ)) * ∑ a ∈ B, Δ a ^ 2 := by
    field_simp [hB_pos.ne']
    ring
  linarith

private lemma outside_support_gap_ge {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} (π : S → PMF A) {ηs : ℝ} (hη : 0 < ηs)
    {s : S} {a' : A} (ha' : a' ∉ supportSet P r hγ₀ hγ₁ π ηs s) :
    (π s a').toReal / ηs ≤
      (1 / ((supportSet P r hγ₀ hγ₁ π ηs s).card : ℝ)) *
        ∑ a ∈ supportSet P r hγ₀ hγ₁ π ηs s,
          (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s a') := by
  classical
  set B := supportSet P r hγ₀ hγ₁ π ηs s
  set C := Finset.univ \ B
  set v : A → ℝ := fun a ↦ (π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a
  have hB_ne : B.Nonempty := supportSet_nonempty P r hγ₀ hγ₁ π ηs s
  have hB_pos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB_ne.card_pos
  have hdisj : Disjoint B C := disjoint_sdiff_self_right
  have hcover : ∀ a : A, a ∈ B ∨ a ∈ C := fun a ↦ by
    by_cases ha : a ∈ B
    · exact Or.inl ha
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)
  have ha'_C : a' ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a', ha'⟩
  have hC_ne : C.Nonempty := ⟨a', ha'_C⟩
  have hzero_on : ∀ b ∈ C, (projSimplexPMF v b).toReal = 0 := fun b hb ↦ by
    rw [← prototypeStep_def, ← not_mem_supportSet_iff]
    exact (Finset.mem_sdiff.mp hb).2
  have hgap := (projSimplexPMF_eq_zero_on_iff_gap v hdisj hcover hC_ne).mp hzero_on
  have hlt_all : ∀ a ∈ B, v a' < v a := fun a ha ↦ by
    have ha_pos : 0 < (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal := mem_supportSet_iff.mp ha
    have ha'_zero : (prototypeStep P r hγ₀ hγ₁ π ηs s a').toReal = 0 :=
      not_mem_supportSet_iff.mp ha'
    rw [prototypeStep_def] at ha_pos ha'_zero
    exact projSimplexPMF_pos_gt_zero ha_pos ha'_zero
  have hsum_v : 1 ≤ ∑ a ∈ B, (v a - v a') := by
    calc
      (1 : ℝ) ≤ ∑ a ∈ B, max 0 (v a - C.sup' hC_ne v) := hgap
      _ ≤ ∑ a ∈ B, max 0 (v a - v a') := by
          refine Finset.sum_le_sum fun a _ ↦ max_le_max_left 0 ?_
          have hle : v a' ≤ C.sup' hC_ne v := Finset.le_sup' v ha'_C
          linarith
      _ = ∑ a ∈ B, (v a - v a') :=
          Finset.sum_congr rfl fun a ha ↦ max_eq_right (sub_pos.mpr (hlt_all a ha)).le
  have hexp : ∑ a ∈ B, (v a - v a') =
      (∑ a ∈ B, (π s a).toReal) - (B.card : ℝ) * (π s a').toReal +
      ηs * ∑ a ∈ B, (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s a') := by
    calc
      ∑ a ∈ B, (v a - v a')
        = ∑ a ∈ B, ((π s a).toReal - (π s a').toReal +
            ηs * (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s a')) :=
          Finset.sum_congr rfl fun a _ ↦ by simp only [v]; ring
      _ = (∑ a ∈ B, (π s a).toReal) - (B.card : ℝ) * (π s a').toReal +
            ηs * ∑ a ∈ B, (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s a') := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum]
  have hpi_B_le : ∑ a ∈ B, (π s a).toReal ≤ 1 := by
    rw [← PMF.sum_toReal_eq_one (π s)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      fun _ _ _ ↦ ENNReal.toReal_nonneg
  have hmul_le : (B.card : ℝ) * (π s a').toReal ≤
      ηs * ∑ a ∈ B, (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s a') := by
    linarith
  rw [div_le_iff₀ hη]
  have hpos_card_inv : 0 ≤ 1 / (B.card : ℝ) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hmul_le hpos_card_inv
  have hlhs : (1 / (B.card : ℝ)) * ((B.card : ℝ) * (π s a').toReal) = (π s a').toReal := by
    field_simp [hB_pos.ne']
  have hrhs : (1 / (B.card : ℝ)) *
        (ηs * ∑ a ∈ B, (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s a')) =
      (1 / (B.card : ℝ)) *
        (∑ a ∈ B, (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s a')) * ηs := by
    ring
  linarith

/-- Rational lower bound on the one-step prototype improvement `improvementFn` for any positive
step size `ηs > 0` in terms of the maximum advantage `max_a A^π(s, a)` and action cardinality
`|A|`. -/
theorem improvementFn_ge (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) {ηs : ℝ} (hη : 0 < ηs) (s : S) :
    (Finset.univ.sup' Finset.univ_nonempty (fun a ↦ advantage P r hγ₀ hγ₁ π s a)) ^ 2 /
        (Finset.univ.sup' Finset.univ_nonempty (fun a ↦ advantage P r hγ₀ hγ₁ π s a) +
          (2 + 5 * (Fintype.card A : ℝ)) / ηs) ≤
      improvementFn P r hγ₀ hγ₁ π ηs s := by
  classical
  set M := Finset.univ.sup' Finset.univ_nonempty (fun a ↦ advantage P r hγ₀ hγ₁ π s a)
  have hM_nn : 0 ≤ M := max_advantage_nonneg π s
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · rw [← hM0, sq, zero_mul, zero_div]
    exact improvementFn_nonneg π hη.le s
  · set B := supportSet P r hγ₀ hγ₁ π ηs s
    set Δ : A → ℝ := fun a ↦ M - advantage P r hγ₀ hγ₁ π s a
    set barΔ : ℝ := (1 / (B.card : ℝ)) * ∑ a ∈ B, Δ a
    set C₀ : Finset A := (Finset.univ \ B).filter fun a' ↦ 0 < (π s a').toReal
    have hB_ne : B.Nonempty := supportSet_nonempty P r hγ₀ hγ₁ π ηs s
    have hB_pos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB_ne.card_pos
    have hΔ_nn : ∀ a : A, 0 ≤ Δ a := fun a ↦ sub_nonneg.mpr
      (Finset.le_sup' (fun b ↦ advantage P r hγ₀ hγ₁ π s b) (Finset.mem_univ a))
    have hbarΔ_nn : 0 ≤ barΔ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦ hΔ_nn a)
    have hgap_rewrite : ∀ a' : A,
        (1 / (B.card : ℝ)) *
          (∑ a ∈ B, (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s a')) =
        Δ a' - barΔ := fun a' ↦ by
      have h1 : ∑ a ∈ B, (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s a') =
          (B.card : ℝ) * Δ a' - ∑ a ∈ B, Δ a := by
        calc
          ∑ a ∈ B, (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s a')
            = ∑ a ∈ B, (Δ a' - Δ a) :=
                Finset.sum_congr rfl fun a _ ↦ by simp only [Δ]; ring
          _ = (B.card : ℝ) * Δ a' - ∑ a ∈ B, Δ a := by
                simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [h1]
      simp only [barΔ]
      field_simp [hB_pos.ne']
    have hgap_C₀ : ∀ a' ∈ C₀, (π s a').toReal / ηs ≤ Δ a' - barΔ := fun a' ha' ↦ by
      have ha'_not : a' ∉ B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha').1).2
      rw [← hgap_rewrite a']
      exact outside_support_gap_ge π hη ha'_not
    have hgap_pos : ∀ a' ∈ C₀, 0 < Δ a' - barΔ := fun a' ha' ↦
      (div_pos (Finset.mem_filter.mp ha').2 hη).trans_le (hgap_C₀ a' ha')
    have hC₀_sub : C₀ ⊆ Finset.univ \ B := Finset.filter_subset _ _
    have hI2_eq : ∑ a' ∈ Finset.univ \ B,
          (π s a').toReal * ((1 / (B.card : ℝ)) *
            ∑ a ∈ B, (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s a')) =
        ∑ a' ∈ C₀, (π s a').toReal * (Δ a' - barΔ) := by
      simp_rw [hgap_rewrite]
      rw [← Finset.sum_subset hC₀_sub]
      intro a' ha'_mem ha'_not
      rw [Finset.mem_filter] at ha'_not
      have hle0 : (π s a').toReal ≤ 0 := not_lt.mp fun hpos ↦ ha'_not ⟨ha'_mem, hpos⟩
      have h0 : (π s a').toReal = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
      rw [h0, zero_mul]
    have hf_ge : (ηs / (B.card : ℝ)) * (∑ a ∈ B, Δ a ^ 2) +
          (∑ a' ∈ C₀, (π s a').toReal * (Δ a' - barΔ)) ≤
        improvementFn P r hγ₀ hγ₁ π ηs s := by
      rw [improvementFn_eq_sdiff P r hγ₀ hγ₁ π ηs s, hI2_eq]
      have hI1 := mul_le_mul_of_nonneg_left
        (support_variance_lower_bound (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) π hη s) hη.le
      have hlhs : ηs * ((1 / (B.card : ℝ)) * ∑ a ∈ B, Δ a ^ 2) =
          (ηs / (B.card : ℝ)) * ∑ a ∈ B, Δ a ^ 2 := by ring
      linarith
    have hdisj_BC₀ : Disjoint B C₀ := disjoint_sdiff_self_right.mono_right hC₀_sub
    let u : A → ℝ := fun a ↦
      if a ∈ B then Real.sqrt (ηs / (B.card : ℝ)) * Δ a
      else Real.sqrt ((π s a).toReal * (Δ a - barΔ))
    let w : A → ℝ := fun a ↦
      if a ∈ B then Real.sqrt ((B.card : ℝ) / ηs) * (π s a).toReal
      else Real.sqrt ((π s a).toReal / (Δ a - barΔ)) * Δ a
    have hu_B : ∀ a ∈ B, u a = Real.sqrt (ηs / (B.card : ℝ)) * Δ a := fun a ha ↦
      ite_eq_left_iff.mpr fun h ↦ (h ha).elim
    have hu_notB : ∀ a, a ∉ B → u a = Real.sqrt ((π s a).toReal * (Δ a - barΔ)) :=
      fun a ha ↦ ite_eq_right_iff.mpr fun h ↦ (ha h).elim
    have hw_B : ∀ a ∈ B, w a = Real.sqrt ((B.card : ℝ) / ηs) * (π s a).toReal := fun a ha ↦
      ite_eq_left_iff.mpr fun h ↦ (h ha).elim
    have hw_notB : ∀ a, a ∉ B → w a = Real.sqrt ((π s a).toReal / (Δ a - barΔ)) * Δ a :=
      fun a ha ↦ ite_eq_right_iff.mpr fun h ↦ (ha h).elim
    have hu_sq : ∑ a ∈ B ∪ C₀, u a ^ 2 =
        (ηs / (B.card : ℝ)) * (∑ a ∈ B, Δ a ^ 2) +
          ∑ a' ∈ C₀, (π s a').toReal * (Δ a' - barΔ) := by
      rw [Finset.sum_union hdisj_BC₀]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [hu_B a ha, mul_pow, Real.sq_sqrt (div_pos hη hB_pos).le]
      · refine Finset.sum_congr rfl fun a' ha' ↦ ?_
        have ha'_not : a' ∉ B := Finset.disjoint_right.mp hdisj_BC₀ ha'
        rw [hu_notB a' ha'_not,
          Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (hgap_pos a' ha').le)]
    set G₁ : ℝ := ((B.card : ℝ) / ηs) * ∑ a ∈ B, (π s a).toReal ^ 2
    set G₂ : ℝ := ∑ a' ∈ C₀, (π s a').toReal * (Δ a' ^ 2 / (Δ a' - barΔ))
    have hw_sq : ∑ a ∈ B ∪ C₀, w a ^ 2 = G₁ + G₂ := by
      rw [Finset.sum_union hdisj_BC₀]
      congr 1
      · simp only [G₁, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [hw_B a ha, mul_pow, Real.sq_sqrt (div_pos hB_pos hη).le]
      · refine Finset.sum_congr rfl fun a' ha' ↦ ?_
        have ha'_not : a' ∉ B := Finset.disjoint_right.mp hdisj_BC₀ ha'
        rw [hw_notB a' ha'_not, mul_pow,
          Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg (hgap_pos a' ha').le)]
        ring
    have huw : ∑ a ∈ B ∪ C₀, u a * w a = M := by
      have hprod : ∑ a ∈ B ∪ C₀, u a * w a = ∑ a ∈ B ∪ C₀, (π s a).toReal * Δ a := by
        rw [Finset.sum_union hdisj_BC₀, Finset.sum_union hdisj_BC₀]
        congr 1
        · refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [hu_B a ha, hw_B a ha]
          have hsqrt : Real.sqrt (ηs / (B.card : ℝ)) * Real.sqrt ((B.card : ℝ) / ηs) = 1 := by
            rw [← Real.sqrt_mul (div_pos hη hB_pos).le,
              div_mul_div_cancel₀ hB_pos.ne', div_self hη.ne', Real.sqrt_one]
          calc
            (Real.sqrt (ηs / (B.card : ℝ)) * Δ a) *
                (Real.sqrt ((B.card : ℝ) / ηs) * (π s a).toReal)
              = (Real.sqrt (ηs / (B.card : ℝ)) * Real.sqrt ((B.card : ℝ) / ηs)) *
                  ((π s a).toReal * Δ a) := by ring
            _ = (π s a).toReal * Δ a := by rw [hsqrt, one_mul]
        · refine Finset.sum_congr rfl fun a' ha' ↦ ?_
          have ha'_not : a' ∉ B := Finset.disjoint_right.mp hdisj_BC₀ ha'
          have hpos_diff : 0 < Δ a' - barΔ := hgap_pos a' ha'
          rw [hu_notB a' ha'_not, hw_notB a' ha'_not, ← mul_assoc]
          have hsqrt : Real.sqrt ((π s a').toReal * (Δ a' - barΔ)) *
              Real.sqrt ((π s a').toReal / (Δ a' - barΔ)) = (π s a').toReal := by
            rw [← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg hpos_diff.le)]
            have heq : ((π s a').toReal * (Δ a' - barΔ)) * ((π s a').toReal / (Δ a' - barΔ)) =
                (π s a').toReal ^ 2 := by
              field_simp [hpos_diff.ne']
            rw [heq, Real.sqrt_sq ENNReal.toReal_nonneg]
          rw [hsqrt]
      have hfull : ∑ a ∈ B ∪ C₀, (π s a).toReal * Δ a = ∑ a : A, (π s a).toReal * Δ a := by
        refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
        rw [Finset.mem_union, not_or] at ha
        have ha_sdiff : a ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha.1⟩
        have hnot_pos : ¬ 0 < (π s a).toReal := fun hpos ↦
          ha.2 (Finset.mem_filter.mpr ⟨ha_sdiff, hpos⟩)
        have h0 : (π s a).toReal = 0 := le_antisymm (not_lt.mp hnot_pos) ENNReal.toReal_nonneg
        rw [h0, zero_mul]
      rw [hprod, hfull]
      calc
        ∑ a : A, (π s a).toReal * Δ a
          = M * (∑ a : A, (π s a).toReal) -
              ∑ a : A, (π s a).toReal * advantage P r hγ₀ hγ₁ π s a :=
            by simp only [Δ, mul_sub, Finset.sum_sub_distrib, ← mul_comm M, ← Finset.mul_sum]
        _ = M := by rw [PMF.sum_toReal_eq_one, mul_one, sum_toReal_mul_advantage, sub_zero]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (B ∪ C₀) u w
    rw [huw, hu_sq, hw_sq] at hcs
    have hG_nn : 0 ≤ G₁ + G₂ := by
      rw [← hw_sq]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hM_sq_le_fG : M ^ 2 ≤ improvementFn P r hγ₀ hγ₁ π ηs s * (G₁ + G₂) :=
      hcs.trans (mul_le_mul_of_nonneg_right hf_ge hG_nn)
    have hG₁_le : G₁ ≤ (Fintype.card A : ℝ) / ηs := by
      have hsq_le : ∑ a ∈ B, (π s a).toReal ^ 2 ≤ 1 := by
        calc
          ∑ a ∈ B, (π s a).toReal ^ 2 ≤ ∑ a ∈ B, (π s a).toReal := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            have hle1 : (π s a).toReal ≤ 1 := by
              rw [← PMF.sum_toReal_eq_one (π s)]
              exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)
            nlinarith [ENNReal.toReal_nonneg (a := π s a)]
          _ ≤ ∑ a : A, (π s a).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
                fun _ _ _ ↦ ENNReal.toReal_nonneg
          _ = 1 := PMF.sum_toReal_eq_one (π s)
      have hcard_le : (B.card : ℝ) ≤ Fintype.card A := Nat.cast_le.mpr (Finset.card_le_univ B)
      calc
        G₁ ≤ ((B.card : ℝ) / ηs) * 1 := mul_le_mul_of_nonneg_left hsq_le (div_pos hB_pos hη).le
        _ = (B.card : ℝ) / ηs := mul_one _
        _ ≤ (Fintype.card A : ℝ) / ηs := div_le_div_of_nonneg_right hcard_le hη.le
    have hbarΔ_le : barΔ ≤ 2 / ηs := by
      have hpt : ∀ a ∈ B, Δ a ≤ 2 / ηs := fun a ha ↦ by
        have hadv := advantage_ge_max_sub_of_mem_supportSet π hη ha
        have hb1 : nonPolicyOptProb P r hγ₀ hγ₁ π s ≤ 1 := nonPolicyOptProb_le_one P r hγ₀ hγ₁ π s
        have hdiv : 2 * nonPolicyOptProb P r hγ₀ hγ₁ π s / ηs ≤ 2 / ηs :=
          div_le_div_of_nonneg_right (by linarith) hη.le
        simp only [Δ]
        linarith
      calc
        barΔ ≤ (1 / (B.card : ℝ)) * ∑ _a ∈ B, (2 / ηs) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
        _ = 2 / ηs := by
            rw [Finset.sum_const, nsmul_eq_mul]
            field_simp [hB_pos.ne']
    have hG₂_le : G₂ ≤ M + (2 + 4 * (Fintype.card A : ℝ)) / ηs := by
      have hdecomp : G₂ =
          (∑ a' ∈ C₀, (π s a').toReal * Δ a') +
          barΔ * (∑ a' ∈ C₀, (π s a').toReal) +
          barΔ ^ 2 * (∑ a' ∈ C₀, (π s a').toReal / (Δ a' - barΔ)) := by
        simp only [G₂, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a' ha' ↦ ?_
        have hne : Δ a' - barΔ ≠ 0 := (hgap_pos a' ha').ne'
        field_simp [hne]
        ring
      have ht1 : ∑ a' ∈ C₀, (π s a').toReal * Δ a' ≤ M := by
        calc
          ∑ a' ∈ C₀, (π s a').toReal * Δ a' ≤ ∑ a : A, (π s a).toReal * Δ a :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C₀)
                fun a _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hΔ_nn a)
          _ = M * (∑ a : A, (π s a).toReal) -
                ∑ a : A, (π s a).toReal * advantage P r hγ₀ hγ₁ π s a := by
              simp only [Δ, mul_sub, Finset.sum_sub_distrib, ← mul_comm M, ← Finset.mul_sum]
          _ = M := by rw [PMF.sum_toReal_eq_one, mul_one, sum_toReal_mul_advantage, sub_zero]
      have ht2 : barΔ * (∑ a' ∈ C₀, (π s a').toReal) ≤ 2 / ηs := by
        have hsum_pi : ∑ a' ∈ C₀, (π s a').toReal ≤ 1 := by
          rw [← PMF.sum_toReal_eq_one (π s)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C₀)
            fun _ _ _ ↦ ENNReal.toReal_nonneg
        calc
          barΔ * (∑ a' ∈ C₀, (π s a').toReal) ≤ (2 / ηs) * 1 :=
              mul_le_mul hbarΔ_le hsum_pi (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
                (by positivity)
          _ = 2 / ηs := mul_one _
      have ht3 : barΔ ^ 2 * (∑ a' ∈ C₀, (π s a').toReal / (Δ a' - barΔ)) ≤
          4 * (Fintype.card A : ℝ) / ηs := by
        have hratio : ∑ a' ∈ C₀, (π s a').toReal / (Δ a' - barΔ) ≤
            (Fintype.card A : ℝ) * ηs := by
          calc
            ∑ a' ∈ C₀, (π s a').toReal / (Δ a' - barΔ) ≤ ∑ _a' ∈ C₀, ηs := by
              refine Finset.sum_le_sum fun a' ha' ↦ ?_
              have hpi_pos : 0 < (π s a').toReal := (Finset.mem_filter.mp ha').2
              rw [div_le_iff₀ (hgap_pos a' ha')]
              have hg := (div_le_iff₀ hη).mp (hgap_C₀ a' ha')
              linarith
            _ = (C₀.card : ℝ) * ηs := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (Fintype.card A : ℝ) * ηs :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ C₀)) hη.le
        have hsq_bar : barΔ ^ 2 ≤ (2 / ηs) ^ 2 :=
          pow_le_pow_left₀ hbarΔ_nn hbarΔ_le 2
        have hsum_nn : 0 ≤ ∑ a' ∈ C₀, (π s a').toReal / (Δ a' - barΔ) :=
          Finset.sum_nonneg fun a' ha' ↦ div_nonneg ENNReal.toReal_nonneg (hgap_pos a' ha').le
        calc
          barΔ ^ 2 * (∑ a' ∈ C₀, (π s a').toReal / (Δ a' - barΔ))
            ≤ (2 / ηs) ^ 2 * ((Fintype.card A : ℝ) * ηs) :=
              mul_le_mul hsq_bar hratio hsum_nn (by positivity)
          _ = 4 * (Fintype.card A : ℝ) / ηs := by
              field_simp [hη.ne']
              ring
      rw [hdecomp]
      have hcomb : 2 / ηs + 4 * (Fintype.card A : ℝ) / ηs =
          (2 + 4 * (Fintype.card A : ℝ)) / ηs := by ring
      linarith
    set D : ℝ := M + (2 + 5 * (Fintype.card A : ℝ)) / ηs
    have hD_pos : 0 < D := by
      have hcard_nn : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
      have hdiv_pos : 0 < (2 + 5 * (Fintype.card A : ℝ)) / ηs :=
        div_pos (by linarith) hη
      linarith
    have hG_le_D : G₁ + G₂ ≤ D := by
      have hcomb : (Fintype.card A : ℝ) / ηs + (M + (2 + 4 * (Fintype.card A : ℝ)) / ηs) = D := by
        simp only [D]; ring
      linarith
    rw [div_le_iff₀ hD_pos]
    exact hM_sq_le_fG.trans (mul_le_mul_of_nonneg_left hG_le_D (improvementFn_nonneg π hη.le s))

end ImprovementLowerBound

section SublinearConvergence

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Supremum visitation mismatch ratio `‖d^*_ρ / ρ‖_∞ = max_s (d^{πStar}_ρ(s) / ρ(s))` between
the discounted state visitation of a reference policy `πStar` and distribution `ρ`. -/
def visitationRatioSup [Nonempty S] (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ : PMF S) (πStar : S → PMF A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun s ↦ stateVisitation P hγ₀ hγ₁ ρ πStar s / (ρ s).toReal)

lemma visitationRatioSup_def [Nonempty S] (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ : PMF S) (πStar : S → PMF A) :
    visitationRatioSup P hγ₀ hγ₁ ρ πStar =
      Finset.univ.sup' Finset.univ_nonempty
        (fun s ↦ stateVisitation P hγ₀ hγ₁ ρ πStar s / (ρ s).toReal) := by
  rfl

/-- Unconditional lower bound `1 - γ ≤ visitationRatioSup`. -/
lemma one_sub_le_visitationRatioSup [Nonempty S] (P : S → A → PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) (πStar : S → PMF A) :
    1 - γ ≤ visitationRatioSup P hγ₀ hγ₁ ρ πStar := by
  have hpos_ex : ∃ s : S, 0 < (ρ s).toReal := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ s : S, (ρ s).toReal = 0 := Finset.sum_eq_zero fun s _ ↦
      le_antisymm (hnone s) ENNReal.toReal_nonneg
    linarith [PMF.sum_toReal_eq_one ρ]
  obtain ⟨s₀, hs₀⟩ := hpos_ex
  rw [visitationRatioSup_def]
  refine le_trans ?_ (Finset.le_sup'
    (fun s ↦ stateVisitation P hγ₀ hγ₁ ρ πStar s / (ρ s).toReal) (Finset.mem_univ s₀))
  rw [le_div_iff₀ hs₀]
  exact stateVisitation_ge ρ πStar s₀

/-- Positivity `0 < visitationRatioSup` for any discount factor `γ < 1`. -/
lemma visitationRatioSup_pos [Nonempty S] (P : S → A → PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) (πStar : S → PMF A) :
    0 < visitationRatioSup P hγ₀ hγ₁ ρ πStar :=
  (sub_pos.mpr hγ₁).trans_le (one_sub_le_visitationRatioSup P hγ₀ hγ₁ ρ πStar)

/-- Pointwise change-of-measure bound `d^{πStar}_ρ(s) ≤ visitationRatioSup * ρ(s)` when
`d^{πStar}_ρ` is absolutely continuous with respect to `ρ`. -/
lemma stateVisitation_le_visitationRatioSup_mul [Nonempty S] {P : S → A → PMF S} {γ : ℝ}
    {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {ρ : PMF S} {πStar : S → PMF A}
    (hdom : ∀ s, stateVisitation P hγ₀ hγ₁ ρ πStar s ≠ 0 → (ρ s).toReal ≠ 0) (s : S) :
    stateVisitation P hγ₀ hγ₁ ρ πStar s ≤
      visitationRatioSup P hγ₀ hγ₁ ρ πStar * (ρ s).toReal := by
  by_cases hρ0 : (ρ s).toReal = 0
  · have hvis0 : stateVisitation P hγ₀ hγ₁ ρ πStar s = 0 := by
      by_contra hne
      exact hdom s hne hρ0
    rw [hvis0, hρ0, mul_zero]
  · have hρ_pos : 0 < (ρ s).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hρ0)
    rw [visitationRatioSup_def, ← div_le_iff₀ hρ_pos]
    exact Finset.le_sup' (fun s' ↦ stateVisitation P hγ₀ hγ₁ ρ πStar s' / (ρ s').toReal)
      (Finset.mem_univ s)

/-- Whenever `d^{πStar}_ρ` is absolutely continuous with respect to `ρ`, the supremum density
ratio satisfies `1 ≤ visitationRatioSup`. -/
lemma one_le_visitationRatioSup [Nonempty S] {P : S → A → PMF S} {γ : ℝ}
    {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {ρ : PMF S} {πStar : S → PMF A}
    (hdom : ∀ s, stateVisitation P hγ₀ hγ₁ ρ πStar s ≠ 0 → (ρ s).toReal ≠ 0) :
    1 ≤ visitationRatioSup P hγ₀ hγ₁ ρ πStar := by
  calc
    (1 : ℝ) = ∑ s : S, stateVisitation P hγ₀ hγ₁ ρ πStar s :=
        (sum_stateVisitation_eq_one ρ πStar).symm
    _ ≤ ∑ s : S, visitationRatioSup P hγ₀ hγ₁ ρ πStar * (ρ s).toReal :=
        Finset.sum_le_sum fun s _ ↦ stateVisitation_le_visitationRatioSup_mul hdom s
    _ = visitationRatioSup P hγ₀ hγ₁ ρ πStar := by
        rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

private lemma convexOn_sq_div_add {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ 2 / (x + c)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ici] at hx hy
  simp only [smul_eq_mul]
  have hxc : 0 < x + c := by linarith
  have hyc : 0 < y + c := by linarith
  have hxy_nn : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hxyc : 0 < a * x + b * y + c := by linarith
  have hb_eq : b = 1 - a := by linarith
  suffices hdiff : 0 ≤ (a * (x ^ 2 / (x + c)) + b * (y ^ 2 / (y + c))) -
      (a * x + b * y) ^ 2 / (a * x + b * y + c) by linarith
  have hid : (a * (x ^ 2 / (x + c)) + (1 - a) * (y ^ 2 / (y + c))) -
        (a * x + (1 - a) * y) ^ 2 / (a * x + (1 - a) * y + c) =
      a * (1 - a) * c ^ 2 * (x - y) ^ 2 /
        ((x + c) * (y + c) * (a * x + (1 - a) * y + c)) := by
    have hxyc' : 0 < a * x + (1 - a) * y + c := by rw [← hb_eq]; exact hxyc
    field_simp [hxc.ne', hyc.ne', hxyc'.ne']
    ring
  rw [hb_eq, hid]
  have h1a : 0 ≤ 1 - a := by linarith
  have hxyc' : 0 < a * x + (1 - a) * y + c := by rw [← hb_eq]; exact hxyc
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha h1a) (sq_nonneg c)) (sq_nonneg (x - y)))
    (mul_pos (mul_pos hxc hyc) hxyc').le

private lemma sq_div_add_mono {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ 2 / (x + c) ≤ y ^ 2 / (y + c) := by
  have hxc : 0 < x + c := by linarith
  have hyc : 0 < y + c := by linarith
  rw [div_le_div_iff₀ hxc hyc]
  have hid : y ^ 2 * (x + c) - x ^ 2 * (y + c) = (y - x) * (x * y + c * (x + y)) := by ring
  have hnn : 0 ≤ (y - x) * (x * y + c * (x + y)) :=
    mul_nonneg (sub_nonneg.mpr hxy)
      (add_nonneg (mul_nonneg hx (hx.trans hxy)) (mul_nonneg hc.le (by linarith)))
  linarith

/-- One-step rational suboptimality decrease of Projected Policy Gradient: for any policy `π`,
step size `η > 0`, exploration lower bound `0 < μMin ≤ μ(s)`, and optimal policy `πStar` whose
discounted visitation is dominated by `ρ`, a single `ppgStep` reduces the suboptimality gap
`δ = V^*(ρ) - V^π(ρ)` by at least
`visitationRatioSup⁻¹ * ((1 - γ)^2 * δ^2 / ((1 - γ) * δ + (2 + 5 |A|) / (η * μMin)))`. -/
theorem ppgStep_suboptimality_decrease_ge [Nonempty S] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ ρ : PMF S) {μMin η : ℝ} (hμPos : 0 < μMin) (hμ : ∀ s, μMin ≤ (μ s).toReal)
    (hη : 0 < η) (π πStar : S → PMF A) (hStar : IsOptimalPolicy P r hγ₀ hγ₁ πStar)
    (hdom : ∀ s, stateVisitation P hγ₀ hγ₁ ρ πStar s ≠ 0 → (ρ s).toReal ≠ 0) :
    (visitationRatioSup P hγ₀ hγ₁ ρ πStar)⁻¹ *
        (((1 - γ) * (weightedVal (optStateVal P r hγ₀ hγ₁) ρ -
            weightedVal (stateVal P r hγ₀ hγ₁ π) ρ)) ^ 2 /
          ((1 - γ) * (weightedVal (optStateVal P r hγ₀ hγ₁) ρ -
              weightedVal (stateVal P r hγ₀ hγ₁ π) ρ) +
            (2 + 5 * (Fintype.card A : ℝ)) / (η * μMin))) ≤
      (weightedVal (optStateVal P r hγ₀ hγ₁) ρ - weightedVal (stateVal P r hγ₀ hγ₁ π) ρ) -
        (weightedVal (optStateVal P r hγ₀ hγ₁) ρ -
          weightedVal (stateVal P r hγ₀ hγ₁ (ppgStep P r hγ₀ hγ₁ μ η π)) ρ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  set πNext := ppgStep P r hγ₀ hγ₁ μ η π
  set δ := weightedVal (optStateVal P r hγ₀ hγ₁) ρ - weightedVal (stateVal P r hγ₀ hγ₁ π) ρ
  set M : S → ℝ := fun s ↦
    Finset.univ.sup' Finset.univ_nonempty (fun a ↦ advantage P r hγ₀ hγ₁ π s a)
  set c : ℝ := (2 + 5 * (Fintype.card A : ℝ)) / (η * μMin)
  set g : ℝ → ℝ := fun x ↦ x ^ 2 / (x + c)
  set W : ℝ := visitationRatioSup P hγ₀ hγ₁ ρ πStar
  have hc_pos : 0 < c := by
    have hcard_nn : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
    exact div_pos (by linarith) (mul_pos hη hμPos)
  have hW_pos : 0 < W := visitationRatioSup_pos P hγ₀ hγ₁ ρ πStar
  have hM_nn : ∀ s, 0 ≤ M s := fun s ↦ max_advantage_nonneg π s
  have hg_nn : ∀ s, 0 ≤ g (M s) := fun s ↦
    div_nonneg (sq_nonneg _) (add_pos_of_nonneg_of_pos (hM_nn s) hc_pos).le
  have hstep_diff : (weightedVal (optStateVal P r hγ₀ hγ₁) ρ -
        weightedVal (stateVal P r hγ₀ hγ₁ π) ρ) -
      (weightedVal (optStateVal P r hγ₀ hγ₁) ρ -
        weightedVal (stateVal P r hγ₀ hγ₁ πNext) ρ) =
      weightedVal (stateVal P r hγ₀ hγ₁ πNext) ρ - weightedVal (stateVal P r hγ₀ hγ₁ π) ρ := by
    ring
  rw [hstep_diff]
  have hpdl : weightedVal (stateVal P r hγ₀ hγ₁ πNext) ρ -
        weightedVal (stateVal P r hγ₀ hγ₁ π) ρ =
      (1 - γ)⁻¹ * ∑ s : S, stateVisitation P hγ₀ hγ₁ ρ πNext s *
        improvementFn P r hγ₀ hγ₁ π (η * stateVisitation P hγ₀ hγ₁ μ π s / (1 - γ)) s := by
    rw [weightedVal_sub_weightedVal_eq_visitation ρ πNext π]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    simp only [πNext, ppgStep_def, improvementFn_def]
  have hηs_ge : ∀ s, η * μMin ≤ η * stateVisitation P hγ₀ hγ₁ μ π s / (1 - γ) := fun s ↦ by
    rw [le_div_iff₀ h1γ]
    have hd := stateVisitation_ge_of_min (P := P) (hγ₀ := hγ₀) (hγ₁ := hγ₁) μ hμ π s
    have hmul := mul_le_mul_of_nonneg_left hd hη.le
    linarith
  have hpt_imp : ∀ s, g (M s) ≤
      improvementFn P r hγ₀ hγ₁ π (η * stateVisitation P hγ₀ hγ₁ μ π s / (1 - γ)) s := fun s ↦ by
    set ηs := η * stateVisitation P hγ₀ hγ₁ μ π s / (1 - γ)
    have hημ_pos : 0 < η * μMin := mul_pos hη hμPos
    have hηs_pos : 0 < ηs := hημ_pos.trans_le (hηs_ge s)
    have hlow := improvementFn_ge P r hγ₀ hγ₁ π hηs_pos s
    refine le_trans ?_ hlow
    have hcard_nn : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
    have hnum_nn : 0 ≤ 2 + 5 * (Fintype.card A : ℝ) := by linarith
    have hdiv_le : (2 + 5 * (Fintype.card A : ℝ)) / ηs ≤
        (2 + 5 * (Fintype.card A : ℝ)) / (η * μMin) :=
      div_le_div_of_nonneg_left hnum_nn hημ_pos (hηs_ge s)
    have hden_pos : 0 < M s + (2 + 5 * (Fintype.card A : ℝ)) / ηs :=
      add_pos_of_nonneg_of_pos (hM_nn s)
        (div_pos (by linarith) hηs_pos)
    have hden_le : M s + (2 + 5 * (Fintype.card A : ℝ)) / ηs ≤ M s + c := by
      simp only [c]; linarith
    exact div_le_div_of_nonneg_left (sq_nonneg (M s)) hden_pos hden_le
  have hstep1 : ∑ s : S, (ρ s).toReal * g (M s) ≤
      weightedVal (stateVal P r hγ₀ hγ₁ πNext) ρ - weightedVal (stateVal P r hγ₀ hγ₁ π) ρ := by
    rw [hpdl]
    calc
      ∑ s : S, (ρ s).toReal * g (M s)
        = (1 - γ)⁻¹ * ∑ s : S, ((1 - γ) * (ρ s).toReal) * g (M s) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            field_simp [h1γ.ne']
      _ ≤ (1 - γ)⁻¹ * ∑ s : S, stateVisitation P hγ₀ hγ₁ ρ πNext s *
            improvementFn P r hγ₀ hγ₁ π (η * stateVisitation P hγ₀ hγ₁ μ π s / (1 - γ)) s := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_)
              (inv_nonneg.mpr h1γ.le)
            exact mul_le_mul (stateVisitation_ge ρ πNext s) (hpt_imp s) (hg_nn s)
              (stateVisitation_nonneg ρ πNext s)
  have hstep2 : W⁻¹ * ∑ s : S, stateVisitation P hγ₀ hγ₁ ρ πStar s * g (M s) ≤
      ∑ s : S, (ρ s).toReal * g (M s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hdom_s := stateVisitation_le_visitationRatioSup_mul hdom s
    have hle_ρ : W⁻¹ * stateVisitation P hγ₀ hγ₁ ρ πStar s ≤ (ρ s).toReal := by
      calc
        W⁻¹ * stateVisitation P hγ₀ hγ₁ ρ πStar s ≤ W⁻¹ * (W * (ρ s).toReal) :=
            mul_le_mul_of_nonneg_left hdom_s (inv_nonneg.mpr hW_pos.le)
        _ = (ρ s).toReal := inv_mul_cancel_left₀ hW_pos.ne' _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hle_ρ (hg_nn s)
  have hjensen : g (∑ s : S, stateVisitation P hγ₀ hγ₁ ρ πStar s * M s) ≤
      ∑ s : S, stateVisitation P hγ₀ hγ₁ ρ πStar s * g (M s) := by
    have h := (convexOn_sq_div_add hc_pos).map_sum_le (t := Finset.univ)
      (w := stateVisitation P hγ₀ hγ₁ ρ πStar) (p := M)
      (fun s _ ↦ stateVisitation_nonneg ρ πStar s)
      (sum_stateVisitation_eq_one ρ πStar)
      (fun s _ ↦ hM_nn s)
    simpa only [g, smul_eq_mul] using h
  have hexp_max_ge : (1 - γ) * δ ≤ ∑ s : S, stateVisitation P hγ₀ hγ₁ ρ πStar s * M s := by
    have hpdl_star := weightedVal_sub_weightedVal_eq_visitation
      (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) ρ πStar π
    have hV_star : stateVal P r hγ₀ hγ₁ πStar = optStateVal P r hγ₀ hγ₁ :=
      isOptimalPolicy_iff.mp hStar
    rw [hV_star] at hpdl_star
    have hδ_eq : (1 - γ) * δ =
        ∑ s : S, stateVisitation P hγ₀ hγ₁ ρ πStar s *
          ∑ a : A, (πStar s a).toReal * advantage P r hγ₀ hγ₁ π s a := by
      simp only [δ]
      rw [hpdl_star, ← mul_assoc, mul_inv_cancel₀ h1γ.ne', one_mul]
    rw [hδ_eq]
    refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_
      (stateVisitation_nonneg ρ πStar s)
    calc
      ∑ a : A, (πStar s a).toReal * advantage P r hγ₀ hγ₁ π s a
        ≤ ∑ a : A, (πStar s a).toReal * M s :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun b ↦ advantage P r hγ₀ hγ₁ π s b) (Finset.mem_univ a))
            ENNReal.toReal_nonneg
      _ = M s := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hδ_nn : 0 ≤ δ := weightedVal_opt_sub_stateVal_nonneg ρ π
  have hg_mono : g ((1 - γ) * δ) ≤ g (∑ s : S, stateVisitation P hγ₀ hγ₁ ρ πStar s * M s) :=
    sq_div_add_mono hc_pos (mul_nonneg h1γ.le hδ_nn) hexp_max_ge
  calc
    W⁻¹ * g ((1 - γ) * δ)
      ≤ W⁻¹ * g (∑ s : S, stateVisitation P hγ₀ hγ₁ ρ πStar s * M s) :=
        mul_le_mul_of_nonneg_left hg_mono (inv_nonneg.mpr hW_pos.le)
    _ ≤ W⁻¹ * ∑ s : S, stateVisitation P hγ₀ hγ₁ ρ πStar s * g (M s) :=
        mul_le_mul_of_nonneg_left hjensen (inv_nonneg.mpr hW_pos.le)
    _ ≤ ∑ s : S, (ρ s).toReal * g (M s) := hstep2
    _ ≤ weightedVal (stateVal P r hγ₀ hγ₁ πNext) ρ - weightedVal (stateVal P r hγ₀ hγ₁ π) ρ :=
        hstep1

/-- Global `O(1 / k)` sublinear convergence of Projected Policy Gradient for any constant step
size `η > 0` and evaluation distribution `ρ` dominating the optimal visitation distribution
`d^{πStar}_ρ`. -/
theorem ppgSeq_sublinear_convergence [Nonempty S] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ ρ : PMF S) {μMin η : ℝ} (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1)
    (hμPos : 0 < μMin) (hμ : ∀ s, μMin ≤ (μ s).toReal) (hη : 0 < η)
    (π₀ πStar : S → PMF A) (hStar : IsOptimalPolicy P r hγ₀ hγ₁ πStar)
    (hdom : ∀ s, stateVisitation P hγ₀ hγ₁ ρ πStar s ≠ 0 → (ρ s).toReal ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    weightedVal (optStateVal P r hγ₀ hγ₁) ρ -
        weightedVal (stateVal P r hγ₀ hγ₁ (ppgSeq P r hγ₀ hγ₁ μ (fun _ ↦ η) π₀ k)) ρ ≤
      (1 / (k : ℝ)) * (1 / (1 - γ) ^ 2) *
        visitationRatioSup P hγ₀ hγ₁ ρ πStar *
        (1 + (2 + 5 * (Fintype.card A : ℝ)) / (η * μMin)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  set πSeq : ℕ → S → PMF A := ppgSeq P r hγ₀ hγ₁ μ (fun _ ↦ η) π₀
  set δ : ℕ → ℝ := fun j ↦
    weightedVal (optStateVal P r hγ₀ hγ₁) ρ - weightedVal (stateVal P r hγ₀ hγ₁ (πSeq j)) ρ
  set c : ℝ := (2 + 5 * (Fintype.card A : ℝ)) / (η * μMin)
  set W : ℝ := visitationRatioSup P hγ₀ hγ₁ ρ πStar
  have hc_pos : 0 < c := by
    have hcard_nn : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
    exact div_pos (by linarith) (mul_pos hη hμPos)
  have hW_pos : 0 < W := visitationRatioSup_pos P hγ₀ hγ₁ ρ πStar
  set α : ℝ := W⁻¹ * (1 - γ) ^ 2 / (1 + c)
  have hα_pos : 0 < α := div_pos (mul_pos (inv_pos.mpr hW_pos) (pow_pos h1γ 2)) (by linarith)
  have hδ_nn : ∀ j ≥ 0, 0 ≤ δ j := fun j _ ↦ weightedVal_opt_sub_stateVal_nonneg ρ (πSeq j)
  have hδ_le : ∀ j, (1 - γ) * δ j ≤ 1 := fun j ↦ by
    have hle_div : δ j ≤ 1 / (1 - γ) := by
      simp only [δ, weightedVal_def, ← Finset.sum_sub_distrib, ← mul_sub]
      calc
        ∑ s : S, (ρ s).toReal *
            (optStateVal P r hγ₀ hγ₁ s - stateVal P r hγ₀ hγ₁ (πSeq j) s)
          ≤ ∑ s : S, (ρ s).toReal * (1 / (1 - γ)) := by
            refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hopt := optStateVal_mem_Icc (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) hr s
            have hval := stateVal_mem_Icc (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) hr
              (πSeq j) s
            linarith [hopt.2, hval.1]
        _ = 1 / (1 - γ) := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    calc
      (1 - γ) * δ j ≤ (1 - γ) * (1 / (1 - γ)) := mul_le_mul_of_nonneg_left hle_div h1γ.le
      _ = 1 := mul_one_div_cancel h1γ.ne'
  have hstep : ∀ j ≥ 0, α * (δ j) ^ 2 ≤ δ j - δ (j + 1) := fun j _ ↦ by
    have hdec := ppgStep_suboptimality_decrease_ge P r hγ₀ hγ₁ μ ρ hμPos hμ hη
      (πSeq j) πStar hStar hdom
    have hsucc : δ (j + 1) = weightedVal (optStateVal P r hγ₀ hγ₁) ρ -
        weightedVal (stateVal P r hγ₀ hγ₁ (ppgStep P r hγ₀ hγ₁ μ η (πSeq j))) ρ := by
      simp only [δ, πSeq, ppgSeq_succ]
    rw [← hsucc] at hdec
    refine le_trans ?_ hdec
    have hden_pos : 0 < (1 - γ) * δ j + c :=
      add_pos_of_nonneg_of_pos (mul_nonneg h1γ.le (hδ_nn j (Nat.zero_le j))) hc_pos
    have hden_le : (1 - γ) * δ j + c ≤ 1 + c := by linarith [hδ_le j]
    have hdiv : ((1 - γ) * δ j) ^ 2 / (1 + c) ≤
        ((1 - γ) * δ j) ^ 2 / ((1 - γ) * δ j + c) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
    have hrew : α * (δ j) ^ 2 = W⁻¹ * (((1 - γ) * δ j) ^ 2 / (1 + c)) := by
      simp only [α]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hW_pos.le)
  have huniv := Optimization.quad_descent_le_universal hα_pos hδ_nn hstep
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  rw [Nat.sub_zero] at huniv
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1c_ne : 1 + c ≠ 0 := by linarith
  have hrhs_eq : 1 / (α * (k : ℝ)) =
      (1 / (k : ℝ)) * (1 / (1 - γ) ^ 2) * W * (1 + c) := by
    simp only [α]
    field_simp [hW_pos.ne', h1γ.ne', h1c_ne, hk_ne]
  exact huniv.trans (le_of_eq hrhs_eq)

/-- Sublinear convergence of Projected Policy Gradient under a strictly positive evaluation
distribution `ρ`. -/
theorem ppgSeq_sublinear_convergence_of_pos [Nonempty S] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ ρ : PMF S) {μMin η : ℝ} (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1)
    (hμPos : 0 < μMin) (hμ : ∀ s, μMin ≤ (μ s).toReal) (hη : 0 < η)
    (π₀ πStar : S → PMF A) (hStar : IsOptimalPolicy P r hγ₀ hγ₁ πStar)
    (hρ : ∀ s, 0 < (ρ s).toReal) {k : ℕ} (hk : 1 ≤ k) :
    weightedVal (optStateVal P r hγ₀ hγ₁) ρ -
        weightedVal (stateVal P r hγ₀ hγ₁ (ppgSeq P r hγ₀ hγ₁ μ (fun _ ↦ η) π₀ k)) ρ ≤
      (1 / (k : ℝ)) * (1 / (1 - γ) ^ 2) *
        visitationRatioSup P hγ₀ hγ₁ ρ πStar *
        (1 + (2 + 5 * (Fintype.card A : ℝ)) / (η * μMin)) :=
  ppgSeq_sublinear_convergence P r hγ₀ hγ₁ μ ρ hr hμPos hμ hη π₀ πStar hStar
    (fun s _ ↦ (hρ s).ne') hk

/-- Sublinear convergence of Projected Policy Gradient evaluated directly under the exploratory
initial distribution `μ`. -/
theorem ppgSeq_sublinear_convergence_init [Nonempty S] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : PMF S) {μMin η : ℝ} (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1)
    (hμPos : 0 < μMin) (hμ : ∀ s, μMin ≤ (μ s).toReal) (hη : 0 < η)
    (π₀ πStar : S → PMF A) (hStar : IsOptimalPolicy P r hγ₀ hγ₁ πStar)
    {k : ℕ} (hk : 1 ≤ k) :
    weightedVal (optStateVal P r hγ₀ hγ₁) μ -
        weightedVal (stateVal P r hγ₀ hγ₁ (ppgSeq P r hγ₀ hγ₁ μ (fun _ ↦ η) π₀ k)) μ ≤
      (1 / (k : ℝ)) * (1 / (1 - γ) ^ 2) *
        visitationRatioSup P hγ₀ hγ₁ μ πStar *
        (1 + (2 + 5 * (Fintype.card A : ℝ)) / (η * μMin)) :=
  ppgSeq_sublinear_convergence_of_pos P r hγ₀ hγ₁ μ μ hr hμPos hμ hη π₀ πStar hStar
    (fun s ↦ hμPos.trans_le (hμ s)) hk

/-- Sublinear convergence of Projected Policy Gradient at the inverse-smoothness step size
`η = (1 - γ)^3 / (2 * γ * |A|)` for `0 < γ < 1`, exhibiting quadratic dependence on `|A|` and
zero explicit dependence on `|S|`. -/
theorem ppgSeq_sublinear_smoothness_step [Nonempty S] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hγPos : 0 < γ) (μ : PMF S) {μMin : ℝ} (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1)
    (hμPos : 0 < μMin) (hμ : ∀ s, μMin ≤ (μ s).toReal)
    (π₀ πStar : S → PMF A) (hStar : IsOptimalPolicy P r hγ₀ hγ₁ πStar)
    {k : ℕ} (hk : 1 ≤ k) :
    weightedVal (optStateVal P r hγ₀ hγ₁) μ -
        weightedVal (stateVal P r hγ₀ hγ₁
          (ppgSeq P r hγ₀ hγ₁ μ
            (fun _ ↦ (1 - γ) ^ 3 / (2 * γ * (Fintype.card A : ℝ))) π₀ k)) μ ≤
      (1 / (k : ℝ)) * (1 / (1 - γ) ^ 2) *
        visitationRatioSup P hγ₀ hγ₁ μ πStar *
        (1 + 2 * γ * (Fintype.card A : ℝ) * (2 + 5 * (Fintype.card A : ℝ)) /
          ((1 - γ) ^ 3 * μMin)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  set η : ℝ := (1 - γ) ^ 3 / (2 * γ * (Fintype.card A : ℝ))
  have hη_pos : 0 < η := div_pos (pow_pos h1γ 3) (by positivity)
  have hbase := ppgSeq_sublinear_convergence_init P r hγ₀ hγ₁ μ hr hμPos hμ hη_pos π₀ πStar
    hStar hk
  refine hbase.trans (le_of_eq ?_)
  congr 1
  congr 1
  simp only [η]
  field_simp [h1γ.ne', hγPos.ne', hcard_pos.ne', hμPos.ne']

/-- Large-step sublinear convergence of Projected Policy Gradient: whenever
`(2 + 5 * |A|) / μMin ≤ η`, the suboptimality gap satisfies
`V^*(ρ) - V^k(ρ) ≤ (2 / (k * (1 - γ)^2)) * visitationRatioSup`. -/
theorem ppgSeq_sublinear_large_step [Nonempty S] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ ρ : PMF S) {μMin η : ℝ} (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1)
    (hμPos : 0 < μMin) (hμ : ∀ s, μMin ≤ (μ s).toReal)
    (hη : (2 + 5 * (Fintype.card A : ℝ)) / μMin ≤ η)
    (π₀ πStar : S → PMF A) (hStar : IsOptimalPolicy P r hγ₀ hγ₁ πStar)
    (hdom : ∀ s, stateVisitation P hγ₀ hγ₁ ρ πStar s ≠ 0 → (ρ s).toReal ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    weightedVal (optStateVal P r hγ₀ hγ₁) ρ -
        weightedVal (stateVal P r hγ₀ hγ₁ (ppgSeq P r hγ₀ hγ₁ μ (fun _ ↦ η) π₀ k)) ρ ≤
      (2 / ((k : ℝ) * (1 - γ) ^ 2)) * visitationRatioSup P hγ₀ hγ₁ ρ πStar := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard_nn : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
  have hnum_pos : 0 < 2 + 5 * (Fintype.card A : ℝ) := by linarith
  have hη_pos : 0 < η := (div_pos hnum_pos hμPos).trans_le hη
  have hbase := ppgSeq_sublinear_convergence P r hγ₀ hγ₁ μ ρ hr hμPos hμ hη_pos π₀ πStar
    hStar hdom hk
  have hημ_ge : 2 + 5 * (Fintype.card A : ℝ) ≤ η * μMin := (div_le_iff₀ hμPos).mp hη
  have hημ_pos : 0 < η * μMin := mul_pos hη_pos hμPos
  have hfrac_le : (2 + 5 * (Fintype.card A : ℝ)) / (η * μMin) ≤ 1 :=
    (div_le_one hημ_pos).mpr hημ_ge
  have hW_nn : 0 ≤ visitationRatioSup P hγ₀ hγ₁ ρ πStar :=
    (visitationRatioSup_pos P hγ₀ hγ₁ ρ πStar).le
  have hpref_nn : 0 ≤ (1 / (k : ℝ)) * (1 / (1 - γ) ^ 2) *
      visitationRatioSup P hγ₀ hγ₁ ρ πStar := by positivity
  calc
    weightedVal (optStateVal P r hγ₀ hγ₁) ρ -
        weightedVal (stateVal P r hγ₀ hγ₁ (ppgSeq P r hγ₀ hγ₁ μ (fun _ ↦ η) π₀ k)) ρ
      ≤ (1 / (k : ℝ)) * (1 / (1 - γ) ^ 2) *
          visitationRatioSup P hγ₀ hγ₁ ρ πStar *
          (1 + (2 + 5 * (Fintype.card A : ℝ)) / (η * μMin)) := hbase
    _ ≤ (1 / (k : ℝ)) * (1 / (1 - γ) ^ 2) *
          visitationRatioSup P hγ₀ hγ₁ ρ πStar * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) hpref_nn
    _ = (2 / ((k : ℝ) * (1 - γ) ^ 2)) * visitationRatioSup P hγ₀ hγ₁ ρ πStar := by
        field_simp [h1γ.ne', hk_ne]

end SublinearConvergence

end Papers.arxiv_2311_01104

end
end
