module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bobo Hua, Wendi Xu, "The existence of
   ground state solutions for nonlinear p-Laplacian equations on lattice graphs",
   arXiv:2310.08119, https://arxiv.org/abs/2310.08119v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.Nehari
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2310_08119.LatticeSpace
public import Papers.arxiv_2310_08119.LpSmoothness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinearities, $C^1$ Variational Functional, Solutions, and Nehari Manifold

This module formalizes the structural assumptions $(A_1)$--$(A_5)$ on the potential $V$ and
nonlinearity $f$, the superlinear growth and antiderivative estimates, the $C^1$ variational
functional $\Phi(u) = \frac{1}{p}\|u\|^p - \sum_{x \in \mathbb{V}} F(x, u(x))$ on the weighted
energy space $E$, weak and pointwise solutions of $-\Delta_p u + V(x)|u|^{p-2}u = f(x, u)$,
ground state solutions, and membership in the Nehari manifold $\mathcal{N}$.

## Main declarations

* `antideriv`, `antideriv_add_smul_of_isTPeriodic`: $F(x, u) = \int_0^u f(x, s)\,ds$ and
  $T$-periodicity.
* `AssumptionA1`, `AssumptionA2`, `AssumptionA3`, `AssumptionA4`, `AssumptionA5`: hypotheses
  $(A_1)$--$(A_5)$ on $V$ and $f$.
* `f_zero_eq_zero_of_A1_A3`, `abs_f_le_of_A1_A3`, `lemma_epsilon_of_growth`, `lemma_epsilon`:
  origin vanishing and $\varepsilon$--$C_\varepsilon$ polynomial growth bounds.
* `f_pos_of_A3_A4`, `f_neg_of_A3_A4`, `strictMonoOn_f_of_A3_A4`, `intervalIntegrable_of_A3_A4`,
  `lemma_f_antideriv`: sign, strict monotonicity, integrability, and $0 < F < \frac{1}{p}fu$.
* `energyEdgeCLM`, `energyVertCLM`, `kineticEnergy`, `kineticDeriv`, `hasFDerivAt_kineticEnergy`,
  `contDiff_kineticEnergy`: kinetic functional $\phi(u) = \frac{1}{p}\|u\|^p$ and $C^1$ regularity.
* `antideriv_abs_le_of_growth`, `summable_antideriv`, `potentialEnergy`, `summable_f_mul`,
  `potentialDeriv`, `hasDerivAt_potentialEnergy_ray`, `hasFDerivAt_potentialEnergy`,
  `contDiff_potentialEnergy`: $C^1$ regularity of $\sum_x F(x, u(x))$ on $E$.
* `energyFunctional`, `energyDeriv`, `hasFDerivAt_energyFunctional`, `fderiv_energyFunctional`,
  `contDiff_energyFunctional`, `energyFunctional_shift`, `energyDeriv_shift`,
  `norm_energyDeriv_shift`, `energyFunctional_sub_one_div_mul_deriv`: functional $\Phi$, shift
  invariance, and Nehari identity.
* `IsWeakSolution`, `IsPointwiseSolution`, `isPointwiseSolution_of_isWeakSolution`,
  `IsGroundState`, `energyFunctional_pos_of_isWeakSolution`, `isGroundState_iff_least_nontrivial`,
  `isGroundState_of_mem_nehariManifold`, `mem_nehariManifold_energyFunctional_iff`: solutions and
  Nehari manifold characterizations.

## Source correspondence

Corresponds to `p-laplacian.tex` (Section 1 assumptions
$(A_1)$--$(A_5)$, functional $\Phi$, Nehari manifold $\mathcal{N}$, ground states; Section 2
weak/pointwise solution lemma, Lemmas `\label{epsilon}` and `\label{f&F}`; Section 3 lemma on
$\phi \in C^1(E, \mathbb{R})$ and translation invariance).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2310_08119

section AntiderivAndAssumptions

/-- Antiderivative $F(x, u) = \int_0^u f(x, s)\,ds$ of the nonlinearity `f`. -/
def antideriv {N : ℕ} (f : LatticeVertex N → ℝ → ℝ) (x : LatticeVertex N) (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, f x s

/-- Unfolding formula for `antideriv`. -/
theorem antideriv_def {N : ℕ} (f : LatticeVertex N → ℝ → ℝ) (x : LatticeVertex N) (u : ℝ) :
    antideriv f x u = ∫ s in (0 : ℝ)..u, f x s := by rfl

/-- At `u = 0`, the antiderivative vanishes. -/
@[simp] theorem antideriv_zero {N : ℕ} (f : LatticeVertex N → ℝ → ℝ) (x : LatticeVertex N) :
    antideriv f x 0 = 0 := by rw [antideriv_def, intervalIntegral.integral_same]
/-- If `f` is $T$-periodic in its vertex variable, then so is `antideriv f`. -/
theorem antideriv_add_smul_of_isTPeriodic {N T : ℕ} {f : LatticeVertex N → ℝ → ℝ}
    (hf : ∀ u : ℝ, IsTPeriodic N T (fun x ↦ f x u)) (x k : LatticeVertex N) (u : ℝ) :
    antideriv f (x + (T : ℤ) • k) u = antideriv f x u :=
  intervalIntegral.integral_congr fun s _ ↦ (hf s).add_smul x k
/-- Continuity and super-`p` polynomial growth hypothesis on `f`. -/
def AssumptionA1 (N : ℕ) (p : ℝ) (f : LatticeVertex N → ℝ → ℝ) : Prop :=
  (∀ x : LatticeVertex N, Continuous (f x)) ∧
    ∃ a > (0 : ℝ), ∃ q > p, ∀ (x : LatticeVertex N) (u : ℝ), |f x u| ≤ a * (1 + |u| ^ (q - 1))
/-- Characterization of `AssumptionA1`. -/
theorem assumptionA1_def (N : ℕ) (p : ℝ) (f : LatticeVertex N → ℝ → ℝ) :
    AssumptionA1 N p f ↔ (∀ x : LatticeVertex N, Continuous (f x)) ∧ ∃ a > (0 : ℝ), ∃ q > p,
      ∀ (x : LatticeVertex N) (u : ℝ), |f x u| ≤ a * (1 + |u| ^ (q - 1)) := by rfl
/-- Positive $T$-periodicity hypothesis on the potential `V` and nonlinearity `f`. -/
def AssumptionA2 (N T : ℕ) (V : LatticeVertex N → ℝ) (f : LatticeVertex N → ℝ → ℝ) : Prop :=
  0 < T ∧ IsTPeriodic N T V ∧ (∀ u : ℝ, IsTPeriodic N T (fun x ↦ f x u)) ∧
    ∀ x : LatticeVertex N, 0 < V x
/-- Characterization of `AssumptionA2`. -/
theorem assumptionA2_def (N T : ℕ) (V : LatticeVertex N → ℝ) (f : LatticeVertex N → ℝ → ℝ) :
    AssumptionA2 N T V f ↔ 0 < T ∧ IsTPeriodic N T V ∧
      (∀ u : ℝ, IsTPeriodic N T (fun x ↦ f x u)) ∧ ∀ x : LatticeVertex N, 0 < V x := by rfl
/-- Uniform positive bounds $0 < V_1 \le V(x) \le V_2$ implied by `AssumptionA2`. -/
theorem exists_bounds_of_assumptionA2 {N T : ℕ} {V : LatticeVertex N → ℝ}
    {f : LatticeVertex N → ℝ → ℝ} (hA2 : AssumptionA2 N T V f) :
    ∃ V₁ V₂ : ℝ, 0 < V₁ ∧ ∀ x : LatticeVertex N, V₁ ≤ V x ∧ V x ≤ V₂ :=
  exists_bounds_of_isTPeriodic_pos hA2.1 hA2.2.1 hA2.2.2.2
/-- Uniform lower bound $0 < V_1 \le V(x)$ implied by `AssumptionA2`. -/
theorem exists_lb_of_assumptionA2 {N T : ℕ} {V : LatticeVertex N → ℝ}
    {f : LatticeVertex N → ℝ → ℝ} (hA2 : AssumptionA2 N T V f) :
    ∃ V₁ > (0 : ℝ), ∀ x : LatticeVertex N, V₁ ≤ V x :=
  let ⟨V₁, _, hV₁, hVb⟩ := exists_bounds_of_assumptionA2 hA2; ⟨V₁, hV₁, fun x ↦ (hVb x).1⟩
/-- Uniform $o(|u|^{p-1})$ asymptotic condition on `f(x, u)` as `u → 0`. -/
def AssumptionA3 (N : ℕ) (p : ℝ) (f : LatticeVertex N → ℝ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (x : LatticeVertex N) (u : ℝ),
    u ≠ 0 → |u| < δ → |f x u| ≤ ε * |u| ^ (p - 1)
/-- Characterization of `AssumptionA3`. -/
theorem assumptionA3_def (N : ℕ) (p : ℝ) (f : LatticeVertex N → ℝ → ℝ) :
    AssumptionA3 N p f ↔ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (x : LatticeVertex N) (u : ℝ),
      u ≠ 0 → |u| < δ → |f x u| ≤ ε * |u| ^ (p - 1) := by rfl

/-- Under continuity and the small-`u` growth condition, `f x 0 = 0` for every vertex `x`. -/
theorem f_zero_eq_zero_of_A1_A3 {N : ℕ} {p : ℝ} (hp : 1 < p) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (x : LatticeVertex N) : f x 0 = 0 := by
  obtain ⟨δ, hδ, hsmall⟩ := hA3 1 zero_lt_one
  let seq : ℕ → ℝ := fun n ↦ (δ / 2) / ((n : ℝ) + 1)
  have hseq : Tendsto seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hrpow : Tendsto (fun n ↦ |seq n| ^ (p - 1)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hp1.ne'] using
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hp1.le).tendsto 0).comp hseq
  have hle : ∀ n : ℕ, |f x (seq n)| ≤ |seq n| ^ (p - 1) := fun n ↦ by
    have hn : 0 < seq n := div_pos (half_pos hδ) (by positivity)
    have hdiv : (δ / 2) / ((n : ℝ) + 1) ≤ δ / 2 :=
      div_le_self (half_pos hδ).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    simpa [one_mul] using hsmall x (seq n) hn.ne' (by rw [abs_of_pos hn]; linarith)
  exact abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto
    (((hA1.1 x).continuousAt.tendsto.comp hseq).abs) hrpow (Eventually.of_forall hle))
    (abs_nonneg _))

/-- Small-`u` bound including `u = 0` under continuity and the asymptotic `o(|u|^{p-1})` hypothesis.
-/
theorem abs_f_le_of_A1_A3 {N : ℕ} {p : ℝ} (hp : 1 < p) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ (x : LatticeVertex N) (u : ℝ), |u| < δ → |f x u| ≤ ε * |u| ^ (p - 1) := by
  obtain ⟨δ, hδ, hsmall⟩ := hA3 ε hε
  refine ⟨δ, hδ, fun x u hu ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hne
  · simp [f_zero_eq_zero_of_A1_A3 hp hA1 hA3 x, Real.zero_rpow (sub_pos.mpr hp).ne']
  · exact hsmall x u hne hu

/-- Nehari monotonicity hypothesis: `u ↦ f(x, u) / |u|^{p-1}` is strictly increasing on `(-∞, 0)`
and `(0, ∞)`. -/
def AssumptionA4 (N : ℕ) (p : ℝ) (f : LatticeVertex N → ℝ → ℝ) : Prop :=
  ∀ x : LatticeVertex N, StrictMonoOn (fun u : ℝ ↦ f x u / |u| ^ (p - 1)) (Set.Iio 0) ∧
    StrictMonoOn (fun u : ℝ ↦ f x u / |u| ^ (p - 1)) (Set.Ioi 0)

/-- Characterization of `AssumptionA4`. -/
theorem assumptionA4_def (N : ℕ) (p : ℝ) (f : LatticeVertex N → ℝ → ℝ) :
    AssumptionA4 N p f ↔ ∀ x : LatticeVertex N,
      StrictMonoOn (fun u : ℝ ↦ f x u / |u| ^ (p - 1)) (Set.Iio 0) ∧
        StrictMonoOn (fun u : ℝ ↦ f x u / |u| ^ (p - 1)) (Set.Ioi 0) := by rfl

/-- Super-`p`-linear growth of the antiderivative `F(x, u) / |u|^p → ∞` uniformly in `x`. -/
def AssumptionA5 (N : ℕ) (p : ℝ) (f : LatticeVertex N → ℝ → ℝ) : Prop :=
  ∀ M : ℝ, ∃ R > (0 : ℝ), ∀ (x : LatticeVertex N) (u : ℝ), R ≤ |u| → M ≤ antideriv f x u / |u| ^ p

/-- Characterization of `AssumptionA5`. -/
theorem assumptionA5_def (N : ℕ) (p : ℝ) (f : LatticeVertex N → ℝ → ℝ) :
    AssumptionA5 N p f ↔ ∀ M : ℝ, ∃ R > (0 : ℝ), ∀ (x : LatticeVertex N) (u : ℝ),
      R ≤ |u| → M ≤ antideriv f x u / |u| ^ p := by rfl

end AntiderivAndAssumptions

section EpsilonGrowth

/-- Explicit-growth form of the $\varepsilon$--$C_\varepsilon$ estimate: given `f x 0 = 0`,
growth `|f x u| ≤ a * (1 + |u| ^ (q - 1))`, and the small-`u` `o(|u|^{p-1})` condition,
`|f x u| ≤ ε * |u| ^ (p - 1) + C * |u| ^ (q - 1)` globally. -/
theorem lemma_epsilon_of_growth {N : ℕ} {p a q : ℝ} (hp : 1 < p) (ha : 0 < a) (hq : p < q)
    {f : LatticeVertex N → ℝ → ℝ} (hf0 : ∀ x : LatticeVertex N, f x 0 = 0)
    (hgrowth : ∀ (x : LatticeVertex N) (u : ℝ), |f x u| ≤ a * (1 + |u| ^ (q - 1)))
    (hA3 : AssumptionA3 N p f) :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (x : LatticeVertex N) (u : ℝ),
      |f x u| ≤ ε * |u| ^ (p - 1) + C * |u| ^ (q - 1) := by
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := hA3 ε hε
  have hq1 : 0 < q - 1 := by linarith
  have hδq : 0 < δ ^ (q - 1) := Real.rpow_pos_of_pos hδ _
  refine ⟨a / δ ^ (q - 1) + a, by positivity, fun x u ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hne
  · simp [hf0 x, Real.zero_rpow (sub_pos.mpr hp).ne', Real.zero_rpow hq1.ne']
  · rcases lt_or_ge |u| δ with hlt | hge
    · exact (hsmall x u hne hlt).trans (le_add_of_nonneg_right (by positivity))
    · have h1_le : 1 ≤ |u| ^ (q - 1) / δ ^ (q - 1) :=
        (one_le_div hδq).mpr (Real.rpow_le_rpow hδ.le hge hq1.le)
      have hC_ge : a * (1 + |u| ^ (q - 1)) ≤ (a / δ ^ (q - 1) + a) * |u| ^ (q - 1) := by
        calc a * (1 + |u| ^ (q - 1))
            ≤ a * (|u| ^ (q - 1) / δ ^ (q - 1) + |u| ^ (q - 1)) := by gcongr
          _ = (a / δ ^ (q - 1) + a) * |u| ^ (q - 1) := by ring
      exact ((hgrowth x u).trans hC_ge).trans (le_add_of_nonneg_left (by positivity))

/-- Global $\varepsilon$--$C_\varepsilon$ bound from polynomial growth and small-`u` decay. -/
theorem lemma_epsilon {N : ℕ} {p : ℝ} (hp : 1 < p) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) :
    ∃ q > p, ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (x : LatticeVertex N) (u : ℝ),
      |f x u| ≤ ε * |u| ^ (p - 1) + C * |u| ^ (q - 1) :=
  let ⟨hcont, a, ha, q, hq, hgrowth⟩ := hA1
  ⟨q, hq, lemma_epsilon_of_growth hp ha hq
    (f_zero_eq_zero_of_A1_A3 hp ⟨hcont, a, ha, q, hq, hgrowth⟩ hA3) hgrowth hA3⟩

end EpsilonGrowth

section SuperquadraticFAndAntideriv

private lemma a3_a4_neg_reflect {N : ℕ} {p : ℝ} {f : LatticeVertex N → ℝ → ℝ}
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) :
    AssumptionA3 N p (fun y s ↦ -f y (-s)) ∧ AssumptionA4 N p (fun y s ↦ -f y (-s)) := by
  refine ⟨fun ε hε ↦ ?_, fun y ↦ ⟨fun a ha b hb hab ↦ ?_, fun a ha b hb hab ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hsmall⟩ := hA3 ε hε
    exact ⟨δ, hδ, fun y s hs hlt ↦ by
      simpa [abs_neg] using hsmall y (-s) (neg_ne_zero.mpr hs) (by simpa using hlt)⟩
  · simpa [abs_neg, neg_div] using
      neg_lt_neg ((hA4 y).2 (neg_pos.mpr hb) (neg_pos.mpr ha) (neg_lt_neg hab))
  · simpa [abs_neg, neg_div] using
      neg_lt_neg ((hA4 y).1 (neg_lt_zero.mpr hb) (neg_lt_zero.mpr ha) (neg_lt_neg hab))

private lemma ratio_pos_of_A3_A4 {N : ℕ} {p : ℝ} {f : LatticeVertex N → ℝ → ℝ}
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) (x : LatticeVertex N) {u : ℝ}
    (hu : 0 < u) : 0 < f x u / |u| ^ (p - 1) := by
  by_contra! hle
  let g : ℝ → ℝ := fun s ↦ f x s / |s| ^ (p - 1)
  have ht₀ : 0 < u / 2 := half_pos hu
  have hgt₀ : 0 < -g (u / 2) := by have := (hA4 x).2 ht₀ hu (half_lt_self hu); linarith
  obtain ⟨δ, hδ, hsmall⟩ := hA3 ((-g (u / 2)) / 2) (half_pos hgt₀)
  let t : ℝ := min ((u / 2) / 2) (δ / 2)
  have ht : 0 < t := lt_min (half_pos ht₀) (half_pos hδ)
  have hgt_lt : g t < g (u / 2) :=
    (hA4 x).2 ht ht₀ ((min_le_left _ _).trans_lt (half_lt_self ht₀))
  have hpow : 0 < |t| ^ (p - 1) := Real.rpow_pos_of_pos (abs_pos.mpr ht.ne') _
  have hbound : |g t| ≤ (-g (u / 2)) / 2 := by
    rw [show |g t| = |f x t| / |t| ^ (p - 1) by simp [g, abs_div, abs_of_pos hpow]]
    exact (div_le_iff₀ hpow).mpr (hsmall x t ht.ne'
      (by rw [abs_of_pos ht]; exact (min_le_right _ _).trans_lt (half_lt_self hδ)))
  linarith [lt_of_lt_of_le (by linarith : -g (u / 2) < -g t) (neg_le_abs (g t))]

private lemma ratio_neg_of_A3_A4 {N : ℕ} {p : ℝ} {f : LatticeVertex N → ℝ → ℝ}
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) (x : LatticeVertex N) {u : ℝ}
    (hu : u < 0) : f x u / |u| ^ (p - 1) < 0 := by
  obtain ⟨hA3', hA4'⟩ := a3_a4_neg_reflect hA3 hA4
  simpa [abs_neg, neg_div] using ratio_pos_of_A3_A4 hA3' hA4' x (neg_pos.mpr hu)

/-- For `u > 0`, `f x u > 0` under `(A_3)` and `(A_4)` (without assuming continuity). -/
theorem f_pos_of_A3_A4 {N : ℕ} {p : ℝ} {f : LatticeVertex N → ℝ → ℝ}
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) (x : LatticeVertex N) {u : ℝ}
    (hu : 0 < u) : 0 < f x u := by
  have hpow : 0 < |u| ^ (p - 1) := Real.rpow_pos_of_pos (abs_pos.mpr hu.ne') _
  simpa [div_mul_cancel₀ _ hpow.ne'] using mul_pos (ratio_pos_of_A3_A4 hA3 hA4 x hu) hpow

/-- For `u < 0`, `f x u < 0` under `(A_3)` and `(A_4)` (without assuming continuity). -/
theorem f_neg_of_A3_A4 {N : ℕ} {p : ℝ} {f : LatticeVertex N → ℝ → ℝ}
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) (x : LatticeVertex N) {u : ℝ}
    (hu : u < 0) : f x u < 0 := by
  have hpow : 0 < |u| ^ (p - 1) := Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _
  simpa [div_mul_cancel₀ _ hpow.ne'] using
    mul_neg_of_neg_of_pos (ratio_neg_of_A3_A4 hA3 hA4 x hu) hpow

/-- Under `1 < p`, `(A_3)`, and `(A_4)`, `f x` is strictly increasing on both `(-∞, 0)` and
`(0, ∞)` without assuming continuity. -/
theorem strictMonoOn_f_of_A3_A4 {N : ℕ} {p : ℝ} (hp : 1 < p) {f : LatticeVertex N → ℝ → ℝ}
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) (x : LatticeVertex N) :
    StrictMonoOn (f x) (Set.Iio 0) ∧ StrictMonoOn (f x) (Set.Ioi 0) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine ⟨fun s hs t ht hst ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · have hpt : 0 < |t| ^ (p - 1) := Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _
    have hps : 0 < |s| ^ (p - 1) := Real.rpow_pos_of_pos (abs_pos.mpr hs.ne) _
    have hpow_lt : |t| ^ (p - 1) < |s| ^ (p - 1) :=
      Real.rpow_lt_rpow (abs_nonneg t) (by rw [abs_of_neg ht, abs_of_neg hs]; linarith) hp1
    have hlt := mul_lt_mul'' (neg_lt_neg ((hA4 x).1 hs ht hst)) hpow_lt
      (neg_pos.mpr (ratio_neg_of_A3_A4 hA3 hA4 x ht)).le hpt.le
    rw [neg_mul, div_mul_cancel₀ _ hpt.ne', neg_mul, div_mul_cancel₀ _ hps.ne'] at hlt; linarith
  · have hps : 0 < |s| ^ (p - 1) := Real.rpow_pos_of_pos (abs_pos.mpr hs.ne') _
    have hpt : 0 < |t| ^ (p - 1) := Real.rpow_pos_of_pos (abs_pos.mpr ht.ne') _
    have hpow_lt : |s| ^ (p - 1) < |t| ^ (p - 1) :=
      Real.rpow_lt_rpow (abs_nonneg s) (by rw [abs_of_pos hs, abs_of_pos ht]; exact hst) hp1
    have hmul := mul_lt_mul'' ((hA4 x).2 hs ht hst) hpow_lt
      (ratio_pos_of_A3_A4 hA3 hA4 x hs).le hps.le
    rwa [div_mul_cancel₀ _ hps.ne', div_mul_cancel₀ _ hpt.ne'] at hmul

private lemma strictMono_ite_zero_f_of_A3_A4 {N : ℕ} {p : ℝ} (hp : 1 < p)
    {f : LatticeVertex N → ℝ → ℝ} (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
    (x : LatticeVertex N) : StrictMono (fun s : ℝ ↦ if s = 0 then 0 else f x s) := by
  obtain ⟨hmono_neg, hmono_pos⟩ := strictMonoOn_f_of_A3_A4 hp hA3 hA4 x
  intro a b hab; dsimp only
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp [ha.ne, hb.ne, hmono_neg ha hb hab]
  · simp [ha.ne, f_neg_of_A3_A4 hA3 hA4 x ha]
  · simp [ha.ne, hb.ne', (f_neg_of_A3_A4 hA3 hA4 x ha).trans (f_pos_of_A3_A4 hA3 hA4 x hb)]
  · exact absurd hab (not_lt_of_gt hb)
  · exact absurd hab (lt_irrefl 0)
  · simp [hb.ne', f_pos_of_A3_A4 hA3 hA4 x hb]
  · exact absurd (ha.trans hab) (not_lt_of_gt hb)
  · exact absurd hab (not_lt_of_gt ha)
  · simp [ha.ne', hb.ne', hmono_pos ha hb hab]

/-- Under `1 < p`, `(A_3)`, and `(A_4)`, `f x` is interval integrable on every interval `a..b`
without assuming continuity. -/
theorem intervalIntegrable_of_A3_A4 {N : ℕ} {p : ℝ} (hp : 1 < p) {f : LatticeVertex N → ℝ → ℝ}
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) (x : LatticeVertex N) (a b : ℝ) :
    IntervalIntegrable (f x) volume a b := by
  let f₀ : ℝ → ℝ := fun s ↦ if s = 0 then 0 else f x s
  have hf₀_int : IntervalIntegrable f₀ volume a b :=
    (strictMono_ite_zero_f_of_A3_A4 hp hA3 hA4 x).monotone.intervalIntegrable
  have hae : f₀ =ᵐ[volume] f x := by
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (t := ({0} : Set ℝ)) (fun s hs ↦ by
      by_contra hs0; exact hs (ite_eq_right hs0)) Real.volume_singleton
  exact hf₀_int.congr_ae (ae_restrict_of_ae hae)

private lemma lemma_f_antideriv_pos {N : ℕ} {p : ℝ} (hp : 1 < p) {f : LatticeVertex N → ℝ → ℝ}
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) (x : LatticeVertex N) {u : ℝ}
    (hu : 0 < u) : 0 < antideriv f x u ∧ antideriv f x u < (1 / p) * f x u * u := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hu2_pos : 0 < u / 2 := half_pos hu
  have hint1 := intervalIntegrable_of_A3_A4 hp hA3 hA4 x 0 (u / 2)
  have hint2 := intervalIntegrable_of_A3_A4 hp hA3 hA4 x (u / 2) u
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hmono := (strictMonoOn_f_of_A3_A4 hp hA3 hA4 x).2
  have hlower1 : 0 ≤ ∫ s in (0 : ℝ)..(u / 2), f x s := by
    simpa using intervalIntegral.integral_mono_on_of_le_Ioo hu2_pos.le intervalIntegrable_const
      hint1 fun s hs ↦ (f_pos_of_A3_A4 hA3 hA4 x hs.1).le
  have hlower2 : (u - u / 2) * f x (u / 2) ≤ ∫ s in (u / 2)..u, f x s := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const (a := u / 2) (b := u) (f x (u / 2))]
    exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint2
      fun s hs ↦ (eq_or_lt_of_le hs.1).elim (fun h ↦ h ▸ le_rfl)
        fun h ↦ (hmono hu2_pos (hu2_pos.trans h) h).le
  refine ⟨by rw [antideriv_def, hsplit]
             linarith [mul_pos (by linarith : 0 < u - u / 2) (f_pos_of_A3_A4 hA3 hA4 x hu2_pos)],
    ?_⟩
  let c : ℝ := f x u / u ^ (p - 1)
  let c₂ : ℝ := f x (u / 2) / (u / 2) ^ (p - 1)
  have hc_lt : c₂ < c := by
    simpa [c, c₂, abs_of_pos hu2_pos, abs_of_pos hu] using (hA4 x).2 hu2_pos hu (half_lt_self hu)
  have hr_gt : -1 < p - 1 := by linarith
  have hsub : p - 1 + 1 = p := by ring
  have hpow1 := intervalIntegral.intervalIntegrable_rpow' hr_gt (a := 0) (b := u / 2)
  have hpow2 := intervalIntegral.intervalIntegrable_rpow' hr_gt (a := u / 2) (b := u)
  have hupper1 : ∫ s in (0 : ℝ)..(u / 2), f x s ≤ c₂ * ∫ s in (0 : ℝ)..(u / 2), s ^ (p - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hu2_pos.le hint1 (hpow1.const_mul c₂)
      fun s hs ↦ ((div_lt_iff₀ (Real.rpow_pos_of_pos hs.1 _)).mp (by
        simpa [c₂, abs_of_pos hs.1, abs_of_pos hu2_pos] using (hA4 x).2 hs.1 hu2_pos hs.2)).le
  have hupper2 : ∫ s in (u / 2)..u, f x s ≤ c * ∫ s in (u / 2)..u, s ^ (p - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) hint2 (hpow2.const_mul c)
      fun s hs ↦ ((div_lt_iff₀ (Real.rpow_pos_of_pos (hu2_pos.trans hs.1) _)).mp (by
        simpa [c, abs_of_pos (hu2_pos.trans hs.1), abs_of_pos hu] using
          (hA4 x).2 (hu2_pos.trans hs.1) hu hs.2)).le
  have hpow_half_pos : 0 < ∫ s in (0 : ℝ)..(u / 2), s ^ (p - 1) := by
    rw [integral_rpow (Or.inl hr_gt), hsub, Real.zero_rpow hp_pos.ne', sub_zero]; positivity
  have hpow_total : ∫ s in (0 : ℝ)..u, s ^ (p - 1) = u ^ p / p := by
    rw [integral_rpow (Or.inl hr_gt), hsub, Real.zero_rpow hp_pos.ne', sub_zero]
  have hstrict : c₂ * (∫ s in (0 : ℝ)..(u / 2), s ^ (p - 1)) +
      c * (∫ s in (u / 2)..u, s ^ (p - 1)) < c * ∫ s in (0 : ℝ)..u, s ^ (p - 1) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hpow1 hpow2, mul_add]
    linarith [mul_lt_mul_of_pos_right hc_lt hpow_half_pos]
  have hcu : c * (u ^ p / p) = (1 / p) * f x u * u := by
    have hpow_eq : u ^ (p - 1) * u = u ^ p := by
      calc u ^ (p - 1) * u = u ^ (p - 1) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = u ^ ((p - 1) + 1) := (Real.rpow_add hu _ _).symm
        _ = u ^ p := by rw [hsub]
    dsimp [c]; rw [← hpow_eq]; field_simp [hp_pos.ne', (Real.rpow_pos_of_pos hu (p - 1)).ne']
  rw [antideriv_def, hsplit]
  exact ((add_le_add hupper1 hupper2).trans_lt hstrict).trans_eq (by rw [hpow_total, hcu])

/-- Superquadratic inequality $0 < F(x, u) < \frac{1}{p} f(x, u) u$ for $u \ne 0$, proved under
$(A_3)$ and $(A_4)$ alone without continuity. -/
theorem lemma_f_antideriv {N : ℕ} {p : ℝ} (hp : 1 < p) {f : LatticeVertex N → ℝ → ℝ}
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) {u : ℝ} (hu : u ≠ 0) :
    ∀ x : LatticeVertex N, 0 < antideriv f x u ∧ antideriv f x u < (1 / p) * f x u * u := fun x ↦
  (lt_or_gt_of_ne hu).elim
    (fun h ↦ by
      obtain ⟨hA3', hA4'⟩ := a3_a4_neg_reflect hA3 hA4
      have hpos := lemma_f_antideriv_pos hp hA3' hA4' x (neg_pos.mpr h)
      have hant : antideriv (fun y s ↦ -f y (-s)) x (-u) = antideriv f x u := by
        rw [antideriv_def, antideriv_def, intervalIntegral.integral_neg,
          intervalIntegral.integral_comp_neg (f := f x), neg_neg, neg_zero,
          intervalIntegral.integral_symm, neg_neg]
      have hmul : (1 / p) * (-f x (-(-u))) * (-u) = (1 / p) * f x u * u := by simp
      rwa [hant, hmul] at hpos)
    (fun h ↦ lemma_f_antideriv_pos hp hA3 hA4 x h)

end SuperquadraticFAndAntideriv

section KineticFunctional

variable {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p} {hV : ∀ x, 0 < V x}

private lemma signedRpow_const_mul {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    signedRpow p (c * a) * (c * b) = c ^ p * signedRpow p a * b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have hcp : c ^ (p - 2) * c * c = c ^ p := by
      calc c ^ (p - 2) * c * c = c ^ (p - 2) * (c ^ (1 : ℝ) * c ^ (1 : ℝ)) := by
            rw [Real.rpow_one, mul_assoc]
        _ = c ^ (p - 2) * c ^ ((1 : ℝ) + 1) := by rw [← Real.rpow_add hc]
        _ = c ^ ((p - 2) + (1 + 1)) := (Real.rpow_add hc _ _).symm
        _ = c ^ p := by ring_nf
    rw [signedRpow_def, signedRpow_def, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
    calc c ^ (p - 2) * |a| ^ (p - 2) * (c * a) * (c * b)
        = (c ^ (p - 2) * c * c) * (|a| ^ (p - 2) * a) * b := by ring
      _ = c ^ p * (|a| ^ (p - 2) * a) * b := by rw [hcp]

/-- Bounded linear edge-difference coordinate map from `E` to `ℓᵖ(E)` with operator norm `≤ 1`. -/
def energyEdgeCLM (hp : 1 ≤ p) (hV : ∀ x, 0 < V x) [Fact (1 ≤ ENNReal.ofReal p)] :
    EnergySpace N V p hp hV →L[ℝ] lpReal (LatticeEdge N) p :=
  LinearMap.mkContinuous
    { toFun := energyEdgeCoord, map_add' := fun u v ↦ by ext e; simp; ring
      map_smul' := fun c u ↦ by ext e; simp; ring } 1 fun u ↦ by
    rw [one_mul]
    refine (Real.rpow_le_rpow_iff (lp.norm_nonneg' _) (norm_nonneg u)
      (zero_lt_one.trans_le hp)).mp ?_
    change ‖energyEdgeCoord u‖ ^ p ≤ ‖u‖ ^ p
    rw [energySpace_edgeCoord_norm_rpow]; exact energySpace_edge_tsum_le_norm_rpow u

/-- Unfolding formula for `energyEdgeCLM`. -/
theorem energyEdgeCLM_def (hp : 1 ≤ p) (hV : ∀ x, 0 < V x) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : EnergySpace N V p hp hV) : energyEdgeCLM hp hV u = energyEdgeCoord u := by rfl
/-- Evaluation formula for `energyEdgeCLM`. -/
@[simp] theorem energyEdgeCLM_apply (hp : 1 ≤ p) (hV : ∀ x, 0 < V x) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : EnergySpace N V p hp hV) : energyEdgeCLM hp hV u = energyEdgeCoord u := by rfl
/-- Operator norm bound `‖energyEdgeCLM hp hV‖ ≤ 1`. -/
theorem norm_energyEdgeCLM_le (hp : 1 ≤ p) (hV : ∀ x, 0 < V x) [Fact (1 ≤ ENNReal.ofReal p)] :
    ‖energyEdgeCLM hp hV‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
/-- Bounded linear vertex coordinate map from `E` to `ℓᵖ(V)` with operator norm `≤ 1`. -/
def energyVertCLM (hp : 1 ≤ p) (hV : ∀ x, 0 < V x) [Fact (1 ≤ ENNReal.ofReal p)] :
    EnergySpace N V p hp hV →L[ℝ] lpReal (LatticeVertex N) p :=
  LinearMap.mkContinuous
    { toFun := energyVertCoord, map_add' := fun u v ↦ by ext x; simp; ring
      map_smul' := fun c u ↦ by ext x; simp; ring } 1 fun u ↦ by
    rw [one_mul]
    refine (Real.rpow_le_rpow_iff (lp.norm_nonneg' _) (norm_nonneg u)
      (zero_lt_one.trans_le hp)).mp ?_
    change ‖energyVertCoord u‖ ^ p ≤ ‖u‖ ^ p
    rw [energySpace_vertCoord_norm_rpow]; exact energySpace_vert_tsum_le_norm_rpow u
/-- Unfolding formula for `energyVertCLM`. -/
theorem energyVertCLM_def (hp : 1 ≤ p) (hV : ∀ x, 0 < V x) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : EnergySpace N V p hp hV) : energyVertCLM hp hV u = energyVertCoord u := by rfl
/-- Evaluation formula for `energyVertCLM`. -/
@[simp] theorem energyVertCLM_apply (hp : 1 ≤ p) (hV : ∀ x, 0 < V x) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : EnergySpace N V p hp hV) : energyVertCLM hp hV u = energyVertCoord u := by rfl
/-- Operator norm bound `‖energyVertCLM hp hV‖ ≤ 1`. -/
theorem norm_energyVertCLM_le (hp : 1 ≤ p) (hV : ∀ x, 0 < V x) [Fact (1 ≤ ENNReal.ofReal p)] :
    ‖energyVertCLM hp hV‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
/-- The kinetic functional $\phi(u) = \frac{1}{p}\|u\|^p$ on the energy space `E`. -/
def kineticEnergy (u : EnergySpace N V p hp hV) : ℝ := (1 / p) * ‖u‖ ^ p
/-- Unfolding formula for `kineticEnergy`. -/
theorem kineticEnergy_def (u : EnergySpace N V p hp hV) :
    kineticEnergy u = (1 / p) * ‖u‖ ^ p := by rfl
/-- At `u = 0`, `kineticEnergy` vanishes. -/
@[simp] theorem kineticEnergy_zero : kineticEnergy (0 : EnergySpace N V p hp hV) = 0 := by
  rw [kineticEnergy_def, norm_zero, Real.zero_rpow (zero_lt_one.trans_le hp).ne', mul_zero]
/-- Decomposition of `kineticEnergy u` into edge and vertex `ℓᵖ` norms. -/
theorem kineticEnergy_eq_lp (u : EnergySpace N V p hp hV) :
    kineticEnergy u = (1 / p) * ‖energyEdgeCoord u‖ ^ p + (1 / p) * ‖energyVertCoord u‖ ^ p := by
  rw [kineticEnergy_def, energySpace_norm_rpow, energySpace_edgeCoord_norm_rpow,
    energySpace_vertCoord_norm_rpow, mul_add]

/-- Fr\'echet derivative $\phi'(u)$ of `kineticEnergy` as a continuous linear functional on `E`. -/
def kineticDeriv (hp₁ : 1 < p) (u : EnergySpace N V p hp hV) : EnergySpace N V p hp hV →L[ℝ] ℝ :=
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp₁
  (lpNormDeriv (LatticeEdge N) hp₁ (energyEdgeCLM hp hV u)).comp (energyEdgeCLM hp hV) +
    (lpNormDeriv (LatticeVertex N) hp₁ (energyVertCLM hp hV u)).comp (energyVertCLM hp hV)

/-- Unfolding formula for `kineticDeriv`. -/
theorem kineticDeriv_def (hp₁ : 1 < p) (u : EnergySpace N V p hp hV) : kineticDeriv hp₁ u =
    have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp₁
    (lpNormDeriv (LatticeEdge N) hp₁ (energyEdgeCLM hp hV u)).comp (energyEdgeCLM hp hV) +
      (lpNormDeriv (LatticeVertex N) hp₁ (energyVertCLM hp hV u)).comp (energyVertCLM hp hV) := by
  rfl

/-- Explicit series formula for `kineticDeriv hp₁ u v`. -/
@[simp] theorem kineticDeriv_apply (hp₁ : 1 < p) (u v : EnergySpace N V p hp hV) :
    kineticDeriv hp₁ u v =
      (1 / 2 : ℝ) * ∑' e : LatticeEdge N,
          signedRpow p (u e.1.2 - u e.1.1) * (v e.1.2 - v e.1.1) +
        ∑' x : LatticeVertex N, V x * signedRpow p (u x) * v x := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp₁
  have hp_pos : 0 < p := zero_lt_one.trans hp₁
  rw [kineticDeriv_def]
  simp only [add_apply, ContinuousLinearMap.comp_apply, energyEdgeCLM_apply, energyVertCLM_apply,
    lpNormDeriv_apply, energyEdgeCoord_apply, energyVertCoord_apply]
  have hedge : (∑' e : LatticeEdge N, signedRpow p ((2 : ℝ)⁻¹ ^ (1 / p) * (u e.1.2 - u e.1.1)) *
      ((2 : ℝ)⁻¹ ^ (1 / p) * (v e.1.2 - v e.1.1))) =
      (1 / 2 : ℝ) * ∑' e : LatticeEdge N,
        signedRpow p (u e.1.2 - u e.1.1) * (v e.1.2 - v e.1.1) := by
    have hcp : ((2 : ℝ)⁻¹ ^ (1 / p)) ^ p = (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hp_pos.ne', Real.rpow_one, one_div]
    rw [← tsum_mul_left]
    exact tsum_congr fun e ↦ by
      rw [signedRpow_const_mul (Real.rpow_pos_of_pos (by norm_num) _), hcp, mul_assoc]
  have hvert : (∑' x : LatticeVertex N, signedRpow p ((V x) ^ (1 / p) * u x) *
      ((V x) ^ (1 / p) * v x)) = ∑' x : LatticeVertex N, V x * signedRpow p (u x) * v x :=
    tsum_congr fun x ↦ by
      have hcp : ((V x) ^ (1 / p)) ^ p = V x := by
        rw [← Real.rpow_mul (hV x).le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      rw [signedRpow_const_mul (Real.rpow_pos_of_pos (hV x) _), hcp]
  rw [hedge, hvert]

/-- Diagonal evaluation `kineticDeriv hp₁ u u = ‖u‖ ^ p`. -/
theorem kineticDeriv_self (hp₁ : 1 < p) (u : EnergySpace N V p hp hV) :
    kineticDeriv hp₁ u u = ‖u‖ ^ p := by
  rw [kineticDeriv_apply, energySpace_norm_rpow]
  congr 1
  · congr 1; exact tsum_congr fun e ↦ signedRpow_mul_self hp₁ (u e.1.2 - u e.1.1)
  · exact tsum_congr fun x ↦ by rw [mul_assoc, signedRpow_mul_self hp₁ (u x)]

private lemma norm_lpNormDeriv_comp_le (hp₁ : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (ι : Type*)
    (L : EnergySpace N V p hp hV →L[ℝ] lpReal ι p) (hL : ‖L‖ ≤ 1)
    (u : EnergySpace N V p hp hV) : ‖(lpNormDeriv ι hp₁ (L u)).comp L‖ ≤ ‖u‖ ^ (p - 1) :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul (norm_lpNormDeriv hp₁ _).le hL (norm_nonneg _) (by positivity)).trans <| by
      rw [mul_one]
      exact Real.rpow_le_rpow (norm_nonneg _)
        ((L.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) hL)) (sub_pos.mpr hp₁).le

/-- Operator norm bound `‖kineticDeriv hp₁ u‖ ≤ 2 * ‖u‖ ^ (p - 1)`. -/
theorem norm_kineticDeriv_le (hp₁ : 1 < p) (u : EnergySpace N V p hp hV) :
    ‖kineticDeriv hp₁ u‖ ≤ 2 * ‖u‖ ^ (p - 1) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp₁
  rw [kineticDeriv_def]
  exact (norm_add_le _ _).trans ((add_le_add (norm_lpNormDeriv_comp_le hp₁ _ _
    (norm_energyEdgeCLM_le hp hV) u) (norm_lpNormDeriv_comp_le hp₁ _ _
    (norm_energyVertCLM_le hp hV) u)).trans_eq (two_mul _).symm)

/-- Continuity of `u ↦ kineticDeriv hp₁ u` from `E` to its dual `E*`. -/
theorem continuous_kineticDeriv (hp₁ : 1 < p) :
    Continuous (fun u : EnergySpace N V p hp hV ↦ kineticDeriv hp₁ u) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp₁
  rw [show (fun u : EnergySpace N V p hp hV ↦ kineticDeriv hp₁ u) = fun u ↦
      (lpNormDeriv (LatticeEdge N) hp₁ (energyEdgeCLM hp hV u)).comp (energyEdgeCLM hp hV) +
        (lpNormDeriv (LatticeVertex N) hp₁ (energyVertCLM hp hV u)).comp (energyVertCLM hp hV) from
    funext (kineticDeriv_def hp₁)]
  exact (((continuous_lpNormDeriv hp₁).comp (energyEdgeCLM hp hV).continuous).clm_comp
    continuous_const).add (((continuous_lpNormDeriv hp₁).comp
    (energyVertCLM hp hV).continuous).clm_comp continuous_const)

/-- Fr\'echet differentiability of `kineticEnergy` at every `u : E`. -/
theorem hasFDerivAt_kineticEnergy (hp₁ : 1 < p) (u : EnergySpace N V p hp hV) :
    HasFDerivAt (kineticEnergy (N := N) (V := V) (p := p) (hp := hp) (hV := hV))
      (kineticDeriv hp₁ u) u := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp₁
  rw [show (kineticEnergy (N := N) (V := V) (p := p) (hp := hp) (hV := hV)) = fun z ↦
      (1 / p) * ‖energyEdgeCLM hp hV z‖ ^ p + (1 / p) * ‖energyVertCLM hp hV z‖ ^ p from
    funext fun z ↦ kineticEnergy_eq_lp z, kineticDeriv_def]
  exact ((hasFDerivAt_one_div_mul_lpNorm_rpow hp₁ (energyEdgeCLM hp hV u)).comp u
    (energyEdgeCLM hp hV).hasFDerivAt).add
    ((hasFDerivAt_one_div_mul_lpNorm_rpow hp₁ (energyVertCLM hp hV u)).comp u
      (energyVertCLM hp hV).hasFDerivAt)

/-- `kineticEnergy` is $C^1$ on the energy space `E`. -/
theorem contDiff_kineticEnergy (hp₁ : 1 < p) :
    ContDiff ℝ 1 (kineticEnergy (N := N) (V := V) (p := p) (hp := hp) (hV := hV)) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp₁
  rw [show (kineticEnergy (N := N) (V := V) (p := p) (hp := hp) (hV := hV)) = fun z ↦
      (1 / p) * ‖energyEdgeCLM hp hV z‖ ^ p + (1 / p) * ‖energyVertCLM hp hV z‖ ^ p from
    funext fun z ↦ kineticEnergy_eq_lp z]
  exact ((contDiff_one_div_mul_lpNorm_rpow hp₁).comp (energyEdgeCLM hp hV).contDiff).add
    ((contDiff_one_div_mul_lpNorm_rpow hp₁).comp (energyVertCLM hp hV).contDiff)

end KineticFunctional

section PotentialFunctional

private lemma abs_add_rpow_le {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    |a + b| ^ r ≤ 2 ^ r * (|a| ^ r + |b| ^ r) := by
  have htri : |a + b| ≤ 2 * max |a| |b| :=
    (abs_add_le a b).trans (by linarith [le_max_left |a| |b|, le_max_right |a| |b|])
  have hmax : (max |a| |b|) ^ r ≤ |a| ^ r + |b| ^ r :=
    (le_total |a| |b|).elim
      (fun h ↦ (max_eq_right h).symm ▸ le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg a) r))
      (fun h ↦ (max_eq_left h).symm ▸ le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg b) r))
  calc |a + b| ^ r ≤ (2 * max |a| |b|) ^ r := Real.rpow_le_rpow (abs_nonneg _) htri hr
    _ = 2 ^ r * (max |a| |b|) ^ r := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ 2 ^ r * (|a| ^ r + |b| ^ r) := mul_le_mul_of_nonneg_left hmax (by positivity)

/-- Growth bound on the antiderivative `|antideriv f x u|` from polynomial growth of `f`. -/
theorem antideriv_abs_le_of_growth {N : ℕ} {p q ε C : ℝ} (hp : 1 < p) (hq : p < q)
    (hC : 0 ≤ C) {f : LatticeVertex N → ℝ → ℝ} (hcont : ∀ x : LatticeVertex N, Continuous (f x))
    (hbound : ∀ (x : LatticeVertex N) (s : ℝ), |f x s| ≤ ε * |s| ^ (p - 1) + C * |s| ^ (q - 1))
    (x : LatticeVertex N) (u : ℝ) :
    |antideriv f x u| ≤ (ε / p) * |u| ^ p + (C / q) * |u| ^ q ∧
      |antideriv f x u| ≤ (1 / p) * (ε * |u| ^ p + C * |u| ^ q) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := hp_pos.trans hq
  have hp_gt : -1 < p - 1 := by linarith
  have hq_gt : -1 < q - 1 := by linarith
  have hmain : |antideriv f x u| ≤ (ε / p) * |u| ^ p + (C / q) * |u| ^ q := by
    have hpow_p := intervalIntegral.intervalIntegrable_rpow' hp_gt (a := 0) (b := |u|)
    have hpow_q := intervalIntegral.intervalIntegrable_rpow' hq_gt (a := 0) (b := |u|)
    have hrhs_int : IntervalIntegrable (fun s : ℝ ↦ ε * s ^ (p - 1) + C * s ^ (q - 1))
        volume 0 |u| := (hpow_p.const_mul ε).add (hpow_q.const_mul C)
    have hrhs_val : ∫ s in (0 : ℝ)..|u|, (ε * s ^ (p - 1) + C * s ^ (q - 1)) =
        (ε / p) * |u| ^ p + (C / q) * |u| ^ q := by
      rw [intervalIntegral.integral_add (hpow_p.const_mul ε) (hpow_q.const_mul C),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl hp_gt), integral_rpow (Or.inl hq_gt),
        show p - 1 + 1 = p by ring, show q - 1 + 1 = q by ring,
        Real.zero_rpow hp_pos.ne', Real.zero_rpow hq_pos.ne']; ring_nf
    rw [antideriv_def, ← hrhs_val]
    rcases le_total 0 u with hu_nn | hu_np
    · rw [abs_of_nonneg hu_nn] at hrhs_int ⊢
      exact (intervalIntegral.abs_integral_le_integral_abs hu_nn).trans
        (intervalIntegral.integral_mono_on hu_nn ((hcont x).abs.intervalIntegrable 0 u) hrhs_int
          fun s hs ↦ by simpa [abs_of_nonneg hs.1] using hbound x s)
    · rw [abs_of_nonpos hu_np] at hrhs_int
      rw [abs_of_nonpos hu_np, intervalIntegral.integral_symm, abs_neg]
      refine (intervalIntegral.abs_integral_le_integral_abs hu_np).trans ?_
      rw [show ∫ s in u..0, |f x s| = ∫ s in (0 : ℝ)..(-u), |f x (-s)| by
        rw [intervalIntegral.integral_comp_neg (f := fun s ↦ |f x s|)]; simp]
      exact intervalIntegral.integral_mono_on (neg_nonneg.mpr hu_np)
        ((hcont x).abs.comp continuous_neg |>.intervalIntegrable 0 (-u)) hrhs_int fun s hs ↦ by
        simpa [abs_neg, abs_of_nonneg hs.1] using hbound x (-s)
  refine ⟨hmain, hmain.trans ?_⟩
  have hCq : C / q ≤ C / p := div_le_div_of_nonneg_left hC hp_pos hq.le
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCq (by positivity))).trans_eq (by ring)

variable {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p} {hV : ∀ x, 0 < V x}

private lemma summable_abs_rpow_of_energySpace {V₁ : ℝ} (hV₁ : 0 < V₁)
    (hV_lb : ∀ x : LatticeVertex N, V₁ ≤ V x) (u : EnergySpace N V p hp hV) :
    Summable (fun x : LatticeVertex N ↦ |u x| ^ p) := by
  have hV1_sum : Summable (fun x : LatticeVertex N ↦ V₁ * |u x| ^ p) :=
    u.summable_vert.of_nonneg_of_le (fun _ ↦ mul_nonneg hV₁.le (by positivity))
      fun x ↦ mul_le_mul_of_nonneg_right (hV_lb x) (by positivity)
  simpa [hV₁.ne'] using hV1_sum.mul_left V₁⁻¹

private lemma lp_norm_le_of_energySpace {V₁ : ℝ} (hV₁ : 0 < V₁)
    (hV_lb : ∀ x : LatticeVertex N, V₁ ≤ V x) (u : EnergySpace N V p hp hV) :
    let hp_tr : 0 < (ENNReal.ofReal p).toReal := by
      rw [ENNReal.toReal_ofReal (zero_le_one.trans hp)]; exact zero_lt_one.trans_le hp
    let uL : lpReal (LatticeVertex N) p := ⟨⇑u, (memℓp_gen_iff hp_tr).mpr (by
      simpa [ENNReal.toReal_ofReal (zero_le_one.trans hp), Real.norm_eq_abs] using
        summable_abs_rpow_of_energySpace hV₁ hV_lb u)⟩
    ‖uL‖ ≤ V₁ ^ (-(1 / p)) * ‖u‖ := by
  intro hp_tr uL
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hnorm_p : ‖uL‖ ^ p = ∑' x : LatticeVertex N, |u x| ^ p := by
    simpa [uL, ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using lp.norm_rpow_eq_tsum hp_tr uL
  have hV1_le : (V₁ ^ (1 / p) * ‖uL‖) ^ p ≤ ‖u‖ ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg hV₁.le _) (lp.norm_nonneg' uL),
      ← Real.rpow_mul hV₁.le, one_div_mul_cancel hp0.ne', Real.rpow_one, hnorm_p, ← tsum_mul_left]
    exact (((summable_abs_rpow_of_energySpace hV₁ hV_lb u).mul_left V₁).tsum_le_tsum
      (fun x ↦ mul_le_mul_of_nonneg_right (hV_lb x) (by positivity)) u.summable_vert).trans
      (energySpace_vert_tsum_le_norm_rpow u)
  have hV1_norm := (Real.rpow_le_rpow_iff
    (mul_nonneg (Real.rpow_nonneg hV₁.le _) (lp.norm_nonneg' uL)) (norm_nonneg u) hp0).mp hV1_le
  exact (show ‖uL‖ = V₁ ^ (-(1 / p)) * (V₁ ^ (1 / p) * ‖uL‖) by
    rw [← mul_assoc, ← Real.rpow_add hV₁, neg_add_cancel, Real.rpow_zero, one_mul]) ▸
      mul_le_mul_of_nonneg_left hV1_norm (Real.rpow_nonneg hV₁.le _)

private lemma memℓp_of_energySpace {q : ℝ} (hpq : p ≤ q)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) (u : EnergySpace N V p hp hV) :
    Memℓp (⇑u) (ENNReal.ofReal q) := by
  obtain ⟨V₁, hV₁, hVb⟩ := hV_lb
  have hp_tr : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal (zero_le_one.trans hp)]; exact zero_lt_one.trans_le hp
  exact (lp_embedding hp hpq ((memℓp_gen_iff hp_tr).mpr (by
    simpa [ENNReal.toReal_ofReal (zero_le_one.trans hp), Real.norm_eq_abs] using
      summable_abs_rpow_of_energySpace hV₁ hVb u))).1

private lemma summable_abs_rpow_ge_of_energySpace {q : ℝ} (hpq : p ≤ q)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) (u : EnergySpace N V p hp hV) :
    Summable (fun x : LatticeVertex N ↦ |u x| ^ q) := by
  have hq_pos : 0 < q := (zero_lt_one.trans_le hp).trans_le hpq
  have hq_tr : 0 < (ENNReal.ofReal q).toReal := by
    rw [ENNReal.toReal_ofReal hq_pos.le]; exact hq_pos
  simpa [ENNReal.toReal_ofReal hq_pos.le, Real.norm_eq_abs] using
    (memℓp_of_energySpace hpq hV_lb u).summable hq_tr

/-- Summability of `x ↦ antideriv f x (u x)` for every `u ∈ E`. -/
theorem summable_antideriv (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (u : EnergySpace N V p hp hV) : Summable (fun x : LatticeVertex N ↦ antideriv f x (u x)) := by
  obtain ⟨q, hq, heps⟩ := lemma_epsilon hp₁ hA1 hA3
  obtain ⟨C, hC, hbound⟩ := heps 1 zero_lt_one
  refine Summable.of_norm_bounded
    (((summable_abs_rpow_ge_of_energySpace le_rfl hV_lb u).mul_left (1 / p)).add
      ((summable_abs_rpow_ge_of_energySpace hq.le hV_lb u).mul_left (C / q))) fun x ↦ ?_
  rw [Real.norm_eq_abs]
  simpa [one_mul] using (antideriv_abs_le_of_growth (ε := 1) hp₁ hq hC.le hA1.1
    (fun y s ↦ by simpa [one_mul] using hbound y s) x (u x)).1

/-- The potential energy term $\sum_{x \in \mathbb{V}} F(x, u(x))$ on `E`. -/
def potentialEnergy (f : LatticeVertex N → ℝ → ℝ) (u : EnergySpace N V p hp hV) : ℝ :=
  ∑' x : LatticeVertex N, antideriv f x (u x)

/-- Unfolding formula for `potentialEnergy`. -/
theorem potentialEnergy_def (f : LatticeVertex N → ℝ → ℝ) (u : EnergySpace N V p hp hV) :
    potentialEnergy f u = ∑' x : LatticeVertex N, antideriv f x (u x) := by rfl

/-- At `u = 0`, `potentialEnergy` vanishes. -/
@[simp] theorem potentialEnergy_zero (f : LatticeVertex N → ℝ → ℝ) :
    potentialEnergy f (0 : EnergySpace N V p hp hV) = 0 := by simp [potentialEnergy_def]

private lemma summable_and_tsum_abs_f_mul_le {q C V₁ : ℝ} (hp₁ : 1 < p) (hq : p < q) (hC : 0 < C)
    (hV₁ : 0 < V₁) (hVb : ∀ x : LatticeVertex N, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hbound : ∀ (x : LatticeVertex N) (s : ℝ), |f x s| ≤ |s| ^ (p - 1) + C * |s| ^ (q - 1))
    (u v : EnergySpace N V p hp hV) :
    Summable (fun x : LatticeVertex N ↦ f x (u x) * v x) ∧
      |∑' x : LatticeVertex N, f x (u x) * v x| ≤
        ((V₁ ^ (-(1 / p)) * ‖u‖) ^ (p - 1) * V₁ ^ (-(1 / p)) +
          C * (V₁ ^ (-(1 / p)) * ‖u‖) ^ (q - 1) * V₁ ^ (-(1 / p))) * ‖v‖ := by
  have hq₁ : 1 < q := hp₁.trans hq
  have hp_tr : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal (zero_le_one.trans hp)]; exact zero_lt_one.trans hp₁
  have hmem : ∀ w : EnergySpace N V p hp hV, Memℓp (⇑w) (ENNReal.ofReal p) := fun w ↦
    (memℓp_gen_iff hp_tr).mpr (by
      simpa [ENNReal.toReal_ofReal (zero_le_one.trans hp), Real.norm_eq_abs] using
        summable_abs_rpow_of_energySpace hV₁ hVb w)
  let up : lpReal (LatticeVertex N) p := ⟨⇑u, hmem u⟩
  let vp : lpReal (LatticeVertex N) p := ⟨⇑v, hmem v⟩
  let uq : lpReal (LatticeVertex N) q := ⟨⇑u, (lp_embedding hp hq.le (hmem u)).1⟩
  let vq : lpReal (LatticeVertex N) q := ⟨⇑v, (lp_embedding hp hq.le (hmem v)).1⟩
  obtain ⟨hsum_p, hhol_p⟩ := tsum_abs_rpow_holder_le hp₁ up vp
  obtain ⟨hsum_q, hhol_q⟩ := tsum_abs_rpow_holder_le hq₁ uq vq
  have hnorm_up := lp_norm_le_of_energySpace hV₁ hVb u
  have hnorm_vp := lp_norm_le_of_energySpace hV₁ hVb v
  have hnorm_uq := (lp_embedding hp hq.le (hmem u)).2.2.1.trans hnorm_up
  have hnorm_vq := (lp_embedding hp hq.le (hmem v)).2.2.1.trans hnorm_vp
  have hpt : ∀ x, ‖f x (u x) * v x‖ ≤ |up x| ^ (p - 1) * |vp x| +
      C * (|uq x| ^ (q - 1) * |vq x|) := fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (hbound x (u x)) (abs_nonneg _)).trans_eq (by
      simp only [up, vp, uq, vq]; ring)
  have hsum_abs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
    (hsum_p.add (hsum_q.mul_left C))
  refine ⟨hsum_abs.of_norm, ?_⟩
  have htsum_abs : |∑' x : LatticeVertex N, f x (u x) * v x| ≤
      ‖up‖ ^ (p - 1) * ‖vp‖ + C * (‖uq‖ ^ (q - 1) * ‖vq‖) :=
    ((norm_tsum_le_tsum_norm hsum_abs).trans
      (hsum_abs.tsum_le_tsum hpt (hsum_p.add (hsum_q.mul_left C)))).trans
      (by rw [hsum_p.tsum_add (hsum_q.mul_left C), tsum_mul_left]
          exact add_le_add hhol_p (mul_le_mul_of_nonneg_left hhol_q hC.le))
  exact htsum_abs.trans <| (add_le_add
    (mul_le_mul (Real.rpow_le_rpow (lp.norm_nonneg' up) hnorm_up (sub_pos.mpr hp₁).le)
      hnorm_vp (lp.norm_nonneg' vp) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul
      (Real.rpow_le_rpow (lp.norm_nonneg' uq) hnorm_uq (sub_pos.mpr hq₁).le)
      hnorm_vq (lp.norm_nonneg' vq) (by positivity)) hC.le)).trans_eq (by ring)

/-- Summability of `x ↦ f x (u x) * v x` for `u, v ∈ E`. -/
theorem summable_f_mul (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (u v : EnergySpace N V p hp hV) : Summable (fun x : LatticeVertex N ↦ f x (u x) * v x) := by
  obtain ⟨V₁, hV₁, hVb⟩ := hV_lb
  obtain ⟨q, hq, heps⟩ := lemma_epsilon hp₁ hA1 hA3
  obtain ⟨C, hC, hbound⟩ := heps 1 zero_lt_one
  exact (summable_and_tsum_abs_f_mul_le hp₁ hq hC hV₁ hVb
    (fun x s ↦ by simpa [one_mul] using hbound x s) u v).1

/-- Fr\'echet derivative of `potentialEnergy f` at `u` as a continuous linear functional
`v ↦ ∑' x, f x (u x) * v x` on `E`. -/
def potentialDeriv (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (u : EnergySpace N V p hp hV) : EnergySpace N V p hp hV →L[ℝ] ℝ :=
  let hqC := lemma_epsilon hp₁ hA1 hA3
  let q := Classical.choose hqC
  let hq := (Classical.choose_spec hqC).1
  let hC := (Classical.choose_spec hqC).2 1 zero_lt_one
  let C := Classical.choose hC
  let hCpos := (Classical.choose_spec hC).1
  let hbound : ∀ x s, |f x s| ≤ |s| ^ (p - 1) + C * |s| ^ (q - 1) := fun x s ↦ by
    simpa [one_mul, C, q] using (Classical.choose_spec hC).2 x s
  let V₁ := Classical.choose hV_lb
  let hV₁ := (Classical.choose_spec hV_lb).1
  let hVb := (Classical.choose_spec hV_lb).2
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∑' x : LatticeVertex N, f x (u x) * v x
      map_add' := fun v₁ v₂ ↦ by
        rw [show (fun x : LatticeVertex N ↦ f x (u x) * (v₁ + v₂) x) =
            fun x ↦ f x (u x) * v₁ x + f x (u x) * v₂ x by ext x; simp [mul_add],
          (summable_f_mul hp₁ hV_lb hA1 hA3 u v₁).tsum_add (summable_f_mul hp₁ hV_lb hA1 hA3 u v₂)]
      map_smul' := fun c v ↦ by
        rw [show (fun x : LatticeVertex N ↦ f x (u x) * (c • v) x) =
            fun x ↦ c * (f x (u x) * v x) by ext x; simp; ring,
          tsum_mul_left, smul_eq_mul, RingHom.id_apply] }
    ((V₁ ^ (-(1 / p)) * ‖u‖) ^ (p - 1) * V₁ ^ (-(1 / p)) +
      C * (V₁ ^ (-(1 / p)) * ‖u‖) ^ (q - 1) * V₁ ^ (-(1 / p)))
    (fun v ↦ (summable_and_tsum_abs_f_mul_le hp₁ hq hCpos hV₁ hVb hbound u v).2)

/-- Unfolding formula for `potentialDeriv`. -/
theorem potentialDeriv_def (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (u v : EnergySpace N V p hp hV) :
    potentialDeriv hp₁ hV_lb hA1 hA3 u v = ∑' x : LatticeVertex N, f x (u x) * v x := by rfl

/-- Evaluation formula for `potentialDeriv`. -/
@[simp] theorem potentialDeriv_apply (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (u v : EnergySpace N V p hp hV) :
    potentialDeriv hp₁ hV_lb hA1 hA3 u v = ∑' x : LatticeVertex N, f x (u x) * v x := by rfl

private lemma exists_finset_delta_rpow_tail {r : ℝ} (hp₁ : 1 < p) (hpr : p ≤ r)
    {V₁ : ℝ} (hV₁ : 0 < V₁) (hVb : ∀ x : LatticeVertex N, V₁ ≤ V x)
    (u₀ : EnergySpace N V p hp hV) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s₀ : Finset (LatticeVertex N)) (δ : ℝ), 0 < δ ∧
      ∀ (s : Finset (LatticeVertex N)), s₀ ⊆ s → ∀ u v : EnergySpace N V p hp hV,
        ‖u - u₀‖ < δ →
        Summable (fun x : ↑(sᶜ : Set (LatticeVertex N)) ↦
          (|u x.1| ^ (r - 1) + |u₀ x.1| ^ (r - 1)) * |v x.1|) ∧
        ∑' x : ↑(sᶜ : Set (LatticeVertex N)),
          (|u x.1| ^ (r - 1) + |u₀ x.1| ^ (r - 1)) * |v x.1| ≤ ε * ‖v‖ := by
  classical
  have hr₁ : 1 < r := hp₁.trans_le hpr
  have hr_pos : 0 < r := zero_lt_one.trans hr₁
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr₁
  have hr_tr : 0 < (ENNReal.ofReal r).toReal := (ENNReal.toReal_ofReal hr_pos.le).symm ▸ hr_pos
  let κ : ℝ := V₁ ^ (-(1 / p))
  have hκ_pos : 0 < κ := Real.rpow_pos_of_pos hV₁ _
  have hu₀_sum := summable_abs_rpow_ge_of_energySpace hpr ⟨V₁, hV₁, hVb⟩ u₀
  let K : ℝ := (2 ^ (r - 1) + 1) * κ
  have hK_pos : 0 < K := by positivity
  obtain ⟨s₀, hs₀⟩ := ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero
    (fun x ↦ |u₀ x| ^ r))).2 _ (by positivity : 0 < ((ε / 2) / K) ^ (r / (r - 1)))).exists
  let δ : ℝ := ((ε / 2) / (2 ^ (r - 1) * κ ^ r)) ^ (1 / (r - 1))
  refine ⟨s₀, δ, by positivity, fun s hs_sub u v hdiff ↦ ?_⟩
  have hmem_sub : ∀ w : EnergySpace N V p hp hV,
      Memℓp (fun x : ↑(sᶜ : Set (LatticeVertex N)) ↦ w x.1) (ENNReal.ofReal r) := fun w ↦
    (memℓp_gen_iff hr_tr).mpr (by
      rw [ENNReal.toReal_ofReal hr_pos.le]
      simpa [Function.comp_def, Real.norm_eq_abs] using
        (summable_abs_rpow_ge_of_energySpace hpr ⟨V₁, hV₁, hVb⟩ w).comp_injective
          Subtype.coe_injective)
  let u₀_sub : lpReal ↑(sᶜ : Set (LatticeVertex N)) r := ⟨fun x ↦ u₀ x.1, hmem_sub u₀⟩
  let d_sub : lpReal ↑(sᶜ : Set (LatticeVertex N)) r := ⟨fun x ↦ (u - u₀) x.1, hmem_sub (u - u₀)⟩
  let v_sub : lpReal ↑(sᶜ : Set (LatticeVertex N)) r := ⟨fun x ↦ v x.1, hmem_sub v⟩
  obtain ⟨hsu₀, hhol_u₀⟩ := tsum_abs_rpow_holder_le hr₁ u₀_sub v_sub
  obtain ⟨hsd, hhol_d⟩ := tsum_abs_rpow_holder_le hr₁ d_sub v_sub
  have hnorm_sub_le : ∀ w : EnergySpace N V p hp hV,
      ‖(⟨fun x : ↑(sᶜ : Set (LatticeVertex N)) ↦ w x.1, hmem_sub w⟩ :
        lpReal ↑(sᶜ : Set (LatticeVertex N)) r)‖ ≤ κ * ‖w‖ := fun w ↦ by
    let wr : lpReal (LatticeVertex N) r := ⟨⇑w, memℓp_of_energySpace hpr ⟨V₁, hV₁, hVb⟩ w⟩
    let wsub : lpReal ↑(sᶜ : Set (LatticeVertex N)) r := ⟨fun x ↦ w x.1, hmem_sub w⟩
    have h1 : ‖wsub‖ ^ r ≤ ‖wr‖ ^ r := by
      rw [show ‖wsub‖ ^ r = ∑' x : ↑(sᶜ : Set (LatticeVertex N)), |w x.1| ^ r by
          simpa [wsub, ENNReal.toReal_ofReal hr_pos.le, Real.norm_eq_abs] using
            lp.norm_rpow_eq_tsum hr_tr wsub,
        show ‖wr‖ ^ r = ∑' x : LatticeVertex N, |w x| ^ r by
          simpa [wr, ENNReal.toReal_ofReal hr_pos.le, Real.norm_eq_abs] using
            lp.norm_rpow_eq_tsum hr_tr wr,
        ← (summable_abs_rpow_ge_of_energySpace hpr ⟨V₁, hV₁, hVb⟩ w).sum_add_tsum_compl (s := s)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
    exact ((Real.rpow_le_rpow_iff (lp.norm_nonneg' wsub) (lp.norm_nonneg' wr) hr_pos).mp h1).trans
      ((lp_embedding hp hpr (memℓp_of_energySpace le_rfl ⟨V₁, hV₁, hVb⟩ w)).2.2.1.trans
        (lp_norm_le_of_energySpace hV₁ hVb w))
  have hu₀_sub_le : ‖u₀_sub‖ ^ (r - 1) ≤ (ε / 2) / K := by
    have h1 : ‖u₀_sub‖ ^ r = ∑' x : ↑(sᶜ : Set (LatticeVertex N)), |u₀ x.1| ^ r := by
      simpa [u₀_sub, ENNReal.toReal_ofReal hr_pos.le, Real.norm_eq_abs] using
        lp.norm_rpow_eq_tsum hr_tr u₀_sub
    have hsub_le : ∑' x : ↑(sᶜ : Set (LatticeVertex N)), |u₀ x.1| ^ r ≤
        ∑' x : ↑(s₀ᶜ : Set (LatticeVertex N)), |u₀ x.1| ^ r := by
      have := hu₀_sum.sum_add_tsum_compl (s := s); have := hu₀_sum.sum_add_tsum_compl (s := s₀)
      linarith [Finset.sum_le_sum_of_subset_of_nonneg hs_sub
        (fun y _ _ ↦ (by positivity : 0 ≤ |u₀ y| ^ r))]
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (lp.norm_nonneg' u₀_sub) _)
      ((h1 ▸ hsub_le).trans_lt hs₀).le (by positivity : 0 ≤ (r - 1) / r)
    rw [← Real.rpow_mul (lp.norm_nonneg' u₀_sub), ← Real.rpow_mul (by positivity)] at hpow
    rwa [show r * ((r - 1) / r) = r - 1 by field_simp [hr_pos.ne'],
      show (r / (r - 1)) * ((r - 1) / r) = 1 by field_simp [hr_pos.ne', hr1_pos.ne'],
      Real.rpow_one] at hpow
  have hpt : ∀ x : ↑(sᶜ : Set (LatticeVertex N)), (|u x.1| ^ (r - 1) + |u₀ x.1| ^ (r - 1)) *
      |v x.1| ≤ 2 ^ (r - 1) * (|d_sub x| ^ (r - 1) * |v_sub x|) +
        (2 ^ (r - 1) + 1) * (|u₀_sub x| ^ (r - 1) * |v_sub x|) := fun x ↦ by
    have htri : |u x.1| ^ (r - 1) ≤ 2 ^ (r - 1) * (|d_sub x| ^ (r - 1) + |u₀_sub x| ^ (r - 1)) := by
      rw [show u x.1 = d_sub x + u₀_sub x by simp [d_sub, u₀_sub]]
      exact abs_add_rpow_le hr1_pos.le _ _
    have hadd : |u x.1| ^ (r - 1) + |u₀ x.1| ^ (r - 1) ≤ 2 ^ (r - 1) * |d_sub x| ^ (r - 1) +
        (2 ^ (r - 1) + 1) * |u₀_sub x| ^ (r - 1) := by dsimp [u₀_sub]; linarith
    exact (mul_le_mul_of_nonneg_right hadd (abs_nonneg _)).trans_eq (by ring)
  have hsum_lhs := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt
    ((hsd.mul_left _).add (hsu₀.mul_left _))
  refine ⟨hsum_lhs, ?_⟩
  have htsum_le := hsum_lhs.tsum_le_tsum hpt ((hsd.mul_left _).add (hsu₀.mul_left _))
  rw [(hsd.mul_left _).tsum_add (hsu₀.mul_left _), tsum_mul_left, tsum_mul_left] at htsum_le
  have hkr : κ ^ (r - 1) * κ = κ ^ r := by
    calc κ ^ (r - 1) * κ = κ ^ (r - 1) * κ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = κ ^ ((r - 1) + 1) := (Real.rpow_add hκ_pos _ _).symm
      _ = κ ^ r := by ring_nf
  have hδr : δ ^ (r - 1) = (ε / 2) / (2 ^ (r - 1) * κ ^ r) := by
    dsimp [δ]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr1_pos.ne', Real.rpow_one]
  have hterm1 : 2 ^ (r - 1) * ∑' x, |d_sub x| ^ (r - 1) * |v_sub x| ≤ (ε / 2) * ‖v‖ :=
    (mul_le_mul_of_nonneg_left hhol_d (by positivity)).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul (Real.rpow_le_rpow (lp.norm_nonneg' d_sub)
        ((hnorm_sub_le (u - u₀)).trans (mul_le_mul_of_nonneg_left hdiff.le hκ_pos.le)) hr1_pos.le)
        (hnorm_sub_le v) (lp.norm_nonneg' v_sub) (by positivity)) (by positivity)).trans_eq
        (by rw [Real.mul_rpow hκ_pos.le (by positivity)]
            calc 2 ^ (r - 1) * (κ ^ (r - 1) * δ ^ (r - 1) * (κ * ‖v‖))
                = 2 ^ (r - 1) * (κ ^ (r - 1) * κ) * δ ^ (r - 1) * ‖v‖ := by ring
              _ = (ε / 2) * ‖v‖ := by rw [hkr, hδr]; field_simp [hκ_pos.ne'])
  have hterm2 : (2 ^ (r - 1) + 1) * ∑' x, |u₀_sub x| ^ (r - 1) * |v_sub x| ≤ (ε / 2) * ‖v‖ :=
    (mul_le_mul_of_nonneg_left hhol_u₀ (by positivity)).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul hu₀_sub_le (hnorm_sub_le v) (lp.norm_nonneg' v_sub)
        (by positivity)) (by positivity)).trans_eq (by dsimp [K]; field_simp [hK_pos.ne'])
  linarith

/-- Continuity of `u ↦ potentialDeriv hp₁ hV_lb hA1 hA3 u` from `E` to `E*`. -/
theorem continuous_potentialDeriv (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) :
    Continuous (fun u : EnergySpace N V p hp hV ↦ potentialDeriv hp₁ hV_lb hA1 hA3 u) := by
  classical
  rw [continuous_iff_continuousAt]; intro u₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨V₁, hV₁, hVb⟩ := hV_lb
  obtain ⟨q, hq, heps⟩ := lemma_epsilon hp₁ hA1 hA3
  obtain ⟨C, hC, hbound⟩ := heps 1 zero_lt_one
  have hbound' : ∀ x s, |f x s| ≤ |s| ^ (p - 1) + C * |s| ^ (q - 1) := fun x s ↦ by
    simpa [one_mul] using hbound x s
  set κ : ℝ := V₁ ^ (-(1 / p))
  obtain ⟨s₁, δ₁, hδ₁_pos, hs₁⟩ :=
    exists_finset_delta_rpow_tail hp₁ le_rfl hV₁ hVb u₀ (by positivity : 0 < ε / 6)
  obtain ⟨s₂, δ₂, hδ₂_pos, hs₂⟩ :=
    exists_finset_delta_rpow_tail hp₁ hq.le hV₁ hVb u₀ (by positivity : 0 < ε / (6 * C))
  let s : Finset (LatticeVertex N) := s₁ ∪ s₂
  have hfin_cont : ContinuousAt
      (fun u : EnergySpace N V p hp hV ↦ κ * ∑ x ∈ s, |f x (u x) - f x (u₀ x)|) u₀ := by
    refine Continuous.continuousAt (continuous_const.mul (continuous_finsetSum s fun x _ ↦ ?_))
    have heval : Continuous (fun u : EnergySpace N V p hp hV ↦ u x) := by
      rw [show (fun u : EnergySpace N V p hp hV ↦ u x) =
          ⇑(evalCLM (N := N) (V := V) (p := p) (hp := hp) (hV := hV) x) from
        funext fun u ↦ (evalCLM_apply x u).symm]
      exact (evalCLM _).continuous
    exact (((hA1.1 x).comp heval).sub continuous_const).abs
  have hfin_ev : ∀ᶠ u in 𝓝 u₀, κ * ∑ x ∈ s, |f x (u x) - f x (u₀ x)| < ε / 2 := by
    rw [ContinuousAt, show κ * ∑ x ∈ s, |f x (u₀ x) - f x (u₀ x)| = 0 by simp] at hfin_cont
    exact hfin_cont (Iio_mem_nhds (by positivity))
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.mem_nhds_iff.mp hfin_ev
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos), fun {u} hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have hu_fin : κ * ∑ x ∈ s, |f x (u x) - f x (u₀ x)| < ε / 2 :=
    hδ₃ (Metric.mem_ball.mpr ((dist_eq_norm _ _).trans_lt
      (hu.trans_le ((min_le_right _ _).trans (min_le_right _ _)))))
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
    (by linarith : 5 * ε / 6 < ε)
  have hsum_diff : Summable (fun x : LatticeVertex N ↦ (f x (u x) - f x (u₀ x)) * v x) :=
    ((summable_f_mul hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 u v).sub
      (summable_f_mul hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 u₀ v)).congr fun x ↦ by ring
  have hclm_eq : (potentialDeriv hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 u -
      potentialDeriv hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 u₀) v =
      ∑' x : LatticeVertex N, (f x (u x) - f x (u₀ x)) * v x := by
    rw [sub_apply, potentialDeriv_apply, potentialDeriv_apply,
      ← (summable_f_mul hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 u v).tsum_sub
        (summable_f_mul hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 u₀ v)]
    exact tsum_congr fun x ↦ by ring
  rw [Real.norm_eq_abs, hclm_eq, ← hsum_diff.sum_add_tsum_compl (s := s)]
  have hfin_part : |∑ x ∈ s, (f x (u x) - f x (u₀ x)) * v x| ≤ (ε / 2) * ‖v‖ := by
    calc |∑ x ∈ s, (f x (u x) - f x (u₀ x)) * v x|
        ≤ ∑ x ∈ s, |(f x (u x) - f x (u₀ x)) * v x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ s, |f x (u x) - f x (u₀ x)| * (κ * ‖v‖) := Finset.sum_le_sum fun x _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_apply_le_norm hV₁ hVb v x) (abs_nonneg _)
      _ = (κ * ∑ x ∈ s, |f x (u x) - f x (u₀ x)|) * ‖v‖ := by rw [← Finset.sum_mul]; ring
      _ ≤ (ε / 2) * ‖v‖ := mul_le_mul_of_nonneg_right hu_fin.le (norm_nonneg _)
  obtain ⟨hsum_p_maj, hp_tail⟩ := hs₁ s Finset.subset_union_left u v
    (hu.trans_le (min_le_left _ _))
  obtain ⟨hsum_q_maj, hq_tail⟩ := hs₂ s Finset.subset_union_right u v
    (hu.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hsub_abs : Summable (fun x : ↑(sᶜ : Set (LatticeVertex N)) ↦
      ‖(f x.1 (u x.1) - f x.1 (u₀ x.1)) * v x.1‖) :=
    (hsum_diff.subtype _).abs.congr fun x ↦ (Real.norm_eq_abs _).symm
  have hpt_tail : ∀ x : ↑(sᶜ : Set (LatticeVertex N)),
      ‖(f x.1 (u x.1) - f x.1 (u₀ x.1)) * v x.1‖ ≤
        (|u x.1| ^ (p - 1) + |u₀ x.1| ^ (p - 1)) * |v x.1| +
          C * ((|u x.1| ^ (q - 1) + |u₀ x.1| ^ (q - 1)) * |v x.1|) := fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (((abs_sub_le (f x.1 (u x.1)) 0 (f x.1 (u₀ x.1))).trans
      (by simp)).trans (add_le_add (hbound' x.1 (u x.1)) (hbound' x.1 (u₀ x.1))))
        (abs_nonneg _)).trans_eq (by ring)
  have htail_part : |∑' x : ↑(sᶜ : Set (LatticeVertex N)),
      (f x.1 (u x.1) - f x.1 (u₀ x.1)) * v x.1| ≤ (ε / 3) * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hsub_abs).trans <|
      (hsub_abs.tsum_le_tsum hpt_tail (hsum_p_maj.add (hsum_q_maj.mul_left C))).trans ?_
    rw [hsum_p_maj.tsum_add (hsum_q_maj.mul_left C), tsum_mul_left]
    exact (add_le_add hp_tail (mul_le_mul_of_nonneg_left hq_tail hC.le)).trans_eq
      (by field_simp [hC.ne']; ring)
  exact (abs_add_le _ _).trans ((add_le_add hfin_part htail_part).trans_eq (by ring))

private lemma antideriv_mvt_slope {f : LatticeVertex N → ℝ → ℝ} (hcont : ∀ x, Continuous (f x))
    (u v : LatticeVertex N → ℝ) (x : LatticeVertex N) {t : ℝ} (ht : t ≠ 0) (ht_ball : |t| ≤ 1) :
    ∃ c : ℝ, |c| ≤ 1 ∧
      t⁻¹ * (antideriv f x (u x + t * v x) - antideriv f x (u x)) =
        f x (u x + c * v x) * v x := by
  let φ : ℝ → ℝ := fun r ↦ antideriv f x (u x + r * v x)
  have hderiv : ∀ r₀ : ℝ, HasDerivAt φ (f x (u x + r₀ * v x) * v x) r₀ := fun r₀ ↦ by
    have hF : HasDerivAt (fun w : ℝ ↦ antideriv f x w) (f x (u x + r₀ * v x)) (u x + r₀ * v x) := by
      simpa [antideriv_def] using intervalIntegral.integral_hasDerivAt_right
        ((hcont x).intervalIntegrable 0 (u x + r₀ * v x))
        ((hcont x).stronglyMeasurableAtFilter volume (𝓝 _)) (hcont x).continuousAt
    have hlin : HasDerivAt (fun r : ℝ ↦ u x + r * v x) (v x) r₀ := by
      simpa using (hasDerivAt_const r₀ (u x)).fun_add ((hasDerivAt_id r₀).mul_const (v x))
    exact hF.comp r₀ hlin
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun r ↦ f x (u x + r * v x) * v x)
      ht_neg (fun r _ ↦ (hderiv r).continuousAt.continuousWithinAt) (fun r _ ↦ hderiv r)
    have hdiff : (φ 0 - φ t) / (0 - t) =
        t⁻¹ * (antideriv f x (u x + t * v x) - antideriv f x (u x)) := by
      simp only [φ, zero_mul, add_zero, zero_sub]; field_simp [ht]; ring
    exact ⟨c, (by rw [abs_of_neg ht_neg, abs_of_neg hc.2]; linarith [hc.1] : |c| ≤ |t|).trans
      ht_ball, (hslope.trans hdiff).symm⟩
  · exact absurd rfl ht
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun r ↦ f x (u x + r * v x) * v x)
      ht_pos (fun r _ ↦ (hderiv r).continuousAt.continuousWithinAt) (fun r _ ↦ hderiv r)
    have hdiff : (φ t - φ 0) / (t - 0) =
        t⁻¹ * (antideriv f x (u x + t * v x) - antideriv f x (u x)) := by
      simp only [φ, zero_mul, add_zero, sub_zero]; field_simp [ht]
    exact ⟨c, (by rw [abs_of_pos ht_pos, abs_of_pos hc.1]; exact hc.2.le : |c| ≤ |t|).trans
      ht_ball, (hslope.trans hdiff).symm⟩

/-- Directional derivative along every ray `t ↦ u + t • v` of `potentialEnergy f` at `t = 0`. -/
theorem hasDerivAt_potentialEnergy_ray (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (u v : EnergySpace N V p hp hV) :
    HasDerivAt (fun t : ℝ ↦ potentialEnergy f (u + t • v))
      (potentialDeriv hp₁ hV_lb hA1 hA3 u v) 0 := by
  classical
  rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨q, hq, heps⟩ := lemma_epsilon hp₁ hA1 hA3
  obtain ⟨C, hC, hbound⟩ := heps 1 zero_lt_one
  have hbound' : ∀ x s, |f x s| ≤ |s| ^ (p - 1) + C * |s| ^ (q - 1) := fun x s ↦ by
    simpa [one_mul] using hbound x s
  have hsum_abs_r : ∀ (r : ℝ), p ≤ r →
      Summable (fun x : LatticeVertex N ↦ (|u x| + |v x|) ^ (r - 1) * |v x|) := fun r hpr ↦ by
    let ur : lpReal (LatticeVertex N) r := ⟨⇑u, memℓp_of_energySpace hpr hV_lb u⟩
    let vr : lpReal (LatticeVertex N) r := ⟨⇑v, memℓp_of_energySpace hpr hV_lb v⟩
    refine (tsum_abs_rpow_holder_le (hp₁.trans_le hpr) (lp.toNorm ur + lp.toNorm vr) vr).1.congr
      fun x ↦ ?_
    have hval : (lp.toNorm ur + lp.toNorm vr) x = |u x| + |v x| := by
      simp [ur, vr, Real.norm_eq_abs]
    rw [hval, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  have hsum_u_r : ∀ (r : ℝ), p ≤ r →
      Summable (fun x : LatticeVertex N ↦ |u x| ^ (r - 1) * |v x|) := fun r hpr ↦
    (tsum_abs_rpow_holder_le (hp₁.trans_le hpr)
      (⟨⇑u, memℓp_of_energySpace hpr hV_lb u⟩ : lpReal (LatticeVertex N) r)
      ⟨⇑v, memℓp_of_energySpace hpr hV_lb v⟩).1
  let M : LatticeVertex N → ℝ := fun x ↦ ((|u x| + |v x|) ^ (p - 1) + |u x| ^ (p - 1) +
    C * ((|u x| + |v x|) ^ (q - 1) + |u x| ^ (q - 1))) * |v x|
  have hM_sum : Summable M := by
    simpa [M, add_mul, mul_add, mul_assoc] using ((hsum_abs_r p le_rfl).add (hsum_u_r p le_rfl)).add
      (((hsum_abs_r q hq.le).add (hsum_u_r q hq.le)).mul_left C)
  obtain ⟨s, hs⟩ := ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero M)).2 _ (by positivity :
    0 < ε / 2)).exists
  let d : LatticeVertex N → ℝ → ℝ := fun x t ↦
    t⁻¹ * (antideriv f x (u x + t * v x) - antideriv f x (u x)) - f x (u x) * v x
  have hd_tendsto : ∀ x ∈ s, Tendsto (fun t ↦ d x t) (𝓝[≠] 0) (𝓝 0) := fun x _ ↦ by
    have hF : HasDerivAt (fun w : ℝ ↦ antideriv f x w) (f x (u x)) (u x + 0 * v x) := by
      simpa [antideriv_def] using intervalIntegral.integral_hasDerivAt_right
        ((hA1.1 x).intervalIntegrable 0 (u x))
        ((hA1.1 x).stronglyMeasurableAtFilter volume (𝓝 _)) (hA1.1 x).continuousAt
    have hlin : HasDerivAt (fun t : ℝ ↦ u x + t * v x) (v x) (0 : ℝ) := by
      simpa using (hasDerivAt_const (0 : ℝ) (u x)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (v x))
    have h0 := hF.comp (0 : ℝ) hlin
    rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff] at h0
    exact h0.congr' (by filter_upwards [self_mem_nhdsWithin] with t _; simp [d])
  have hfin_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖∑ x ∈ s, d x t‖ < ε / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp (by simpa using tendsto_finsetSum s hd_tendsto)
      (ε / 2) (by positivity)] with t ht
    simpa [dist_zero_right] using ht
  have hball_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| ≤ 1 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)] with t ht
    simpa [Real.norm_eq_abs] using ht
  filter_upwards [self_mem_nhdsWithin, hfin_ev, hball_ev] with t (ht : t ≠ 0) ht_fin ht_ball
  have hsum_ant_t := summable_antideriv hp₁ hV_lb hA1 hA3 (u + t • v)
  have hsum_ant_0 := summable_antideriv hp₁ hV_lb hA1 hA3 u
  have hsum_d : Summable (fun x : LatticeVertex N ↦ d x t) :=
    ((hsum_ant_t.sub hsum_ant_0).mul_left t⁻¹ |>.congr fun x ↦ by simp).sub
      (summable_f_mul hp₁ hV_lb hA1 hA3 u v)
  have hslope_eq : t⁻¹ • (potentialEnergy f (u + (0 + t) • v) -
      potentialEnergy f (u + (0 : ℝ) • v)) - potentialDeriv hp₁ hV_lb hA1 hA3 u v =
      ∑' x, d x t := by
    rw [zero_add, zero_smul, add_zero, potentialEnergy_def, potentialEnergy_def,
      potentialDeriv_apply, smul_eq_mul, ← hsum_ant_t.tsum_sub hsum_ant_0, ← tsum_mul_left,
      ← ((hsum_ant_t.sub hsum_ant_0).mul_left t⁻¹).tsum_sub (summable_f_mul hp₁ hV_lb hA1 hA3 u v)]
    exact tsum_congr fun x ↦ by simp [d]
  have hbound_d : ∀ x : LatticeVertex N, |d x t| ≤ M x := fun x ↦ by
    obtain ⟨c, hc1, hcmvt⟩ := antideriv_mvt_slope hA1.1 u v x ht ht_ball
    have hxc : |u x + c * v x| ≤ |u x| + |v x| :=
      (abs_add_le _ _).trans (by
        rw [abs_mul]; gcongr; exact mul_le_of_le_one_left (abs_nonneg _) hc1)
    have hp1_nn : 0 ≤ p - 1 := (sub_pos.mpr hp₁).le
    have hq1_nn : 0 ≤ q - 1 := (sub_pos.mpr (hp₁.trans hq)).le
    have hfdiff : |f x (u x + c * v x) - f x (u x)| ≤
        (|u x| + |v x|) ^ (p - 1) + C * (|u x| + |v x|) ^ (q - 1) +
          (|u x| ^ (p - 1) + C * |u x| ^ (q - 1)) :=
      ((abs_sub_le (f x (u x + c * v x)) 0 (f x (u x))).trans (by simp)).trans <| add_le_add
        ((hbound' x (u x + c * v x)).trans (by gcongr)) (hbound' x (u x))
    exact (le_of_eq (by simp only [d, hcmvt, ← sub_mul, abs_mul])).trans
      ((mul_le_mul_of_nonneg_right hfdiff (abs_nonneg (v x))).trans_eq (by dsimp only [M]; ring))
  rw [dist_zero_right, hslope_eq, ← hsum_d.sum_add_tsum_compl (s := s)]
  have hterm_abs_sum : Summable (fun x : ↑(sᶜ : Set (LatticeVertex N)) ↦ ‖d x t‖) :=
    (hsum_d.subtype _).abs.congr fun x ↦ (Real.norm_eq_abs _).symm
  have htail_norm : ‖∑' x : ↑(sᶜ : Set (LatticeVertex N)), d x t‖ < ε / 2 :=
    (norm_tsum_le_tsum_norm hterm_abs_sum).trans_lt <| (hterm_abs_sum.tsum_le_tsum
      (fun x ↦ by simpa [Real.norm_eq_abs] using hbound_d x) (hM_sum.subtype _)).trans_lt hs
  exact (norm_add_le _ _).trans_lt (add_lt_add ht_fin htail_norm |>.trans_eq (add_halves ε))

/-- Fr\'echet differentiability of `potentialEnergy f` at every `u : E`. -/
theorem hasFDerivAt_potentialEnergy (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (u : EnergySpace N V p hp hV) :
    HasFDerivAt (potentialEnergy (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f)
      (potentialDeriv hp₁ hV_lb hA1 hA3 u) u :=
  hasFDerivAt_of_hasDerivAt_zero_of_continuous isOpen_univ (mem_univ u)
    (continuous_potentialDeriv hp₁ hV_lb hA1 hA3).continuousAt
    (fun y _ h ↦ hasDerivAt_potentialEnergy_ray hp₁ hV_lb hA1 hA3 y h)

/-- `potentialEnergy f` is $C^1$ on the energy space `E`. -/
theorem contDiff_potentialEnergy (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) :
    ContDiff ℝ 1 (potentialEnergy (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f) :=
  (contDiff_one_of_hasDerivAt_zero_of_continuous (continuous_potentialDeriv hp₁ hV_lb hA1 hA3)
    (fun y h ↦ hasDerivAt_potentialEnergy_ray hp₁ hV_lb hA1 hA3 y h)).1

end PotentialFunctional

section EnergyFunctional

variable {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p} {hV : ∀ x, 0 < V x}

/-- The variational energy $\Phi(u) = \frac{1}{p}\|u\|^p - \sum_x F(x, u(x))$ on `E`. -/
def energyFunctional (f : LatticeVertex N → ℝ → ℝ) (u : EnergySpace N V p hp hV) : ℝ :=
  kineticEnergy u - potentialEnergy f u

/-- Unfolding formula for `energyFunctional`. -/
theorem energyFunctional_def (f : LatticeVertex N → ℝ → ℝ) (u : EnergySpace N V p hp hV) :
    energyFunctional f u = kineticEnergy u - potentialEnergy f u := by rfl

/-- At `u = 0`, `energyFunctional f 0 = 0`. -/
@[simp] theorem energyFunctional_zero (f : LatticeVertex N → ℝ → ℝ) :
    energyFunctional f (0 : EnergySpace N V p hp hV) = 0 := by
  rw [energyFunctional_def, kineticEnergy_zero, potentialEnergy_zero, sub_zero]

/-- Fr\'echet derivative $\Phi'(u)$ of `energyFunctional f` in `E*`. -/
def energyDeriv (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (u : EnergySpace N V p hp hV) : EnergySpace N V p hp hV →L[ℝ] ℝ :=
  kineticDeriv hp₁ u - potentialDeriv hp₁ hV_lb hA1 hA3 u

/-- Unfolding formula for `energyDeriv`. -/
theorem energyDeriv_def (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (u : EnergySpace N V p hp hV) : energyDeriv hp₁ hV_lb hA1 hA3 u =
      kineticDeriv hp₁ u - potentialDeriv hp₁ hV_lb hA1 hA3 u := by rfl

/-- Explicit pairing formula for `energyDeriv`. -/
@[simp] theorem energyDeriv_apply (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (u v : EnergySpace N V p hp hV) :
    energyDeriv hp₁ hV_lb hA1 hA3 u v =
      (1 / 2 : ℝ) * ∑' e : LatticeEdge N,
          signedRpow p (u e.1.2 - u e.1.1) * (v e.1.2 - v e.1.1) +
        ∑' x : LatticeVertex N, V x * signedRpow p (u x) * v x -
        ∑' x : LatticeVertex N, f x (u x) * v x := by
  rw [energyDeriv_def, sub_apply, kineticDeriv_apply, potentialDeriv_apply]

/-- Diagonal evaluation `energyDeriv hp₁ hV_lb hA1 hA3 u u = ‖u‖ ^ p - ∑' x, f x (u x) * u x`. -/
theorem energyDeriv_self (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (u : EnergySpace N V p hp hV) :
    energyDeriv hp₁ hV_lb hA1 hA3 u u = ‖u‖ ^ p - ∑' x : LatticeVertex N, f x (u x) * u x := by
  rw [energyDeriv_def, sub_apply, kineticDeriv_self, potentialDeriv_apply]

/-- Continuity of `u ↦ energyDeriv hp₁ hV_lb hA1 hA3 u` from `E` to `E*`. -/
theorem continuous_energyDeriv (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) :
    Continuous (fun u : EnergySpace N V p hp hV ↦ energyDeriv hp₁ hV_lb hA1 hA3 u) :=
  (continuous_kineticDeriv hp₁).sub (continuous_potentialDeriv hp₁ hV_lb hA1 hA3)

/-- Fr\'echet differentiability of `energyFunctional f` at every `u : E`. -/
theorem hasFDerivAt_energyFunctional (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (u : EnergySpace N V p hp hV) : HasFDerivAt
      (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f)
      (energyDeriv hp₁ hV_lb hA1 hA3 u) u := by
  rw [show (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f) = fun z ↦
      kineticEnergy z - potentialEnergy f z from funext (energyFunctional_def f), energyDeriv_def]
  exact (hasFDerivAt_kineticEnergy hp₁ u).sub (hasFDerivAt_potentialEnergy hp₁ hV_lb hA1 hA3 u)

/-- Identification of `fderiv ℝ (energyFunctional f) u` with `energyDeriv`. -/
theorem fderiv_energyFunctional (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (u : EnergySpace N V p hp hV) : fderiv ℝ (energyFunctional
      (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f) u = energyDeriv hp₁ hV_lb hA1 hA3 u :=
  (hasFDerivAt_energyFunctional hp₁ hV_lb hA1 hA3 u).fderiv

/-- `energyFunctional f` is $C^1$ on `E`. -/
theorem contDiff_energyFunctional (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) :
    ContDiff ℝ 1 (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f) := by
  rw [show (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f) = fun z ↦
      kineticEnergy z - potentialEnergy f z from funext (energyFunctional_def f)]
  exact (contDiff_kineticEnergy hp₁).sub (contDiff_potentialEnergy hp₁ hV_lb hA1 hA3)

/-- Translation invariance of `energyFunctional f` under `shiftEnergy`. -/
theorem energyFunctional_shift {T : ℕ} (hperV : IsTPeriodic N T V)
    {f : LatticeVertex N → ℝ → ℝ} (hperf : ∀ u : ℝ, IsTPeriodic N T (fun x ↦ f x u))
    (k : LatticeVertex N) (u : EnergySpace N V p hp hV) :
    energyFunctional f (shiftEnergy hperV k u) = energyFunctional f u := by
  rw [energyFunctional_def, energyFunctional_def, kineticEnergy_def, kineticEnergy_def,
    LinearIsometryEquiv.norm_map, potentialEnergy_def, potentialEnergy_def]
  congr 1
  let τ : LatticeVertex N ≃ LatticeVertex N := Equiv.addRight ((T : ℤ) • k)
  rw [show (fun x : LatticeVertex N ↦ antideriv f x (shiftEnergy hperV k u x)) =
      fun x ↦ antideriv f (τ x) (u (τ x)) by
    ext x; rw [shiftEnergy_apply]
    exact (antideriv_add_smul_of_isTPeriodic hperf x k (u (τ x))).symm]
  exact τ.tsum_eq (fun x ↦ antideriv f x (u x))

/-- Translation invariance of `energyDeriv` under `shiftEnergy`. -/
theorem energyDeriv_shift {T : ℕ} (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    (hperV : IsTPeriodic N T V) {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f)
    (hA3 : AssumptionA3 N p f) (hperf : ∀ w : ℝ, IsTPeriodic N T (fun x ↦ f x w))
    (k : LatticeVertex N) (u v : EnergySpace N V p hp hV) :
    energyDeriv hp₁ hV_lb hA1 hA3 (shiftEnergy hperV k u) (shiftEnergy hperV k v) =
      energyDeriv hp₁ hV_lb hA1 hA3 u v := by
  rw [energyDeriv_apply, energyDeriv_apply]
  let eτ : LatticeEdge N ≃ LatticeEdge N :=
    { toFun := fun e ↦ ⟨(e.1.1 + (T : ℤ) • k, e.1.2 + (T : ℤ) • k), by
        simpa [latticeGraph_adj, latticeAdj_def, add_sub_add_right_eq_sub] using e.2⟩
      invFun := fun e ↦ ⟨(e.1.1 - (T : ℤ) • k, e.1.2 - (T : ℤ) • k), by
        simpa [latticeGraph_adj, latticeAdj_def, sub_sub_sub_cancel_right] using e.2⟩
      left_inv := fun e ↦ by ext <;> simp, right_inv := fun e ↦ by ext <;> simp }
  let τ : LatticeVertex N ≃ LatticeVertex N := Equiv.addRight ((T : ℤ) • k)
  have hedge : (∑' e : LatticeEdge N,
      signedRpow p ((shiftEnergy hperV k u) e.1.2 - (shiftEnergy hperV k u) e.1.1) *
        ((shiftEnergy hperV k v) e.1.2 - (shiftEnergy hperV k v) e.1.1)) =
      ∑' e : LatticeEdge N, signedRpow p (u e.1.2 - u e.1.1) * (v e.1.2 - v e.1.1) :=
    (show (fun e : LatticeEdge N ↦ signedRpow p ((shiftEnergy hperV k u) e.1.2 -
        (shiftEnergy hperV k u) e.1.1) * ((shiftEnergy hperV k v) e.1.2 -
          (shiftEnergy hperV k v) e.1.1)) = fun e ↦ signedRpow p (u (eτ e).1.2 - u (eτ e).1.1) *
        (v (eτ e).1.2 - v (eτ e).1.1) by ext e; simp [shiftEnergy_apply, eτ]) ▸
      eτ.tsum_eq (fun e ↦ signedRpow p (u e.1.2 - u e.1.1) * (v e.1.2 - v e.1.1))
  have hvert : (∑' x : LatticeVertex N,
      V x * signedRpow p ((shiftEnergy hperV k u) x) * (shiftEnergy hperV k v) x) =
      ∑' x : LatticeVertex N, V x * signedRpow p (u x) * v x :=
    (show (fun x : LatticeVertex N ↦ V x * signedRpow p ((shiftEnergy hperV k u) x) *
        (shiftEnergy hperV k v) x) = fun x ↦ V (τ x) * signedRpow p (u (τ x)) * v (τ x) by
      ext x; simp only [shiftEnergy_apply, τ, Equiv.coe_addRight, hperV.add_smul x k]) ▸
      τ.tsum_eq (fun x ↦ V x * signedRpow p (u x) * v x)
  have hpot : (∑' x : LatticeVertex N,
      f x ((shiftEnergy hperV k u) x) * (shiftEnergy hperV k v) x) =
      ∑' x : LatticeVertex N, f x (u x) * v x :=
    (show (fun x : LatticeVertex N ↦ f x ((shiftEnergy hperV k u) x) *
        (shiftEnergy hperV k v) x) = fun x ↦ f (τ x) (u (τ x)) * v (τ x) by
      ext x; simp only [shiftEnergy_apply, τ, Equiv.coe_addRight]
      rw [(hperf (u (x + (T : ℤ) • k))).add_smul x k]) ▸
      τ.tsum_eq (fun x ↦ f x (u x) * v x)
  rw [hedge, hvert, hpot]

/-- Dual-norm invariance of `energyDeriv` under `shiftEnergy`. -/
theorem norm_energyDeriv_shift {T : ℕ} (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    (hperV : IsTPeriodic N T V) {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f)
    (hA3 : AssumptionA3 N p f) (hperf : ∀ w : ℝ, IsTPeriodic N T (fun x ↦ f x w))
    (k : LatticeVertex N) (u : EnergySpace N V p hp hV) :
    ‖energyDeriv hp₁ hV_lb hA1 hA3 (shiftEnergy hperV k u)‖ =
      ‖energyDeriv hp₁ hV_lb hA1 hA3 u‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_)
  · have hv : energyDeriv hp₁ hV_lb hA1 hA3 (shiftEnergy hperV k u) v =
        energyDeriv hp₁ hV_lb hA1 hA3 u ((shiftEnergy hperV k).symm v) := by
      simpa using energyDeriv_shift hp₁ hV_lb hperV hA1 hA3 hperf k u ((shiftEnergy hperV k).symm v)
    rw [hv, Real.norm_eq_abs, ← Real.norm_eq_abs]
    simpa [LinearIsometryEquiv.norm_map] using
      (energyDeriv hp₁ hV_lb hA1 hA3 u).le_opNorm ((shiftEnergy hperV k).symm v)
  · rw [← (energyDeriv_shift hp₁ hV_lb hperV hA1 hA3 hperf k u v), Real.norm_eq_abs,
      ← Real.norm_eq_abs]
    simpa [LinearIsometryEquiv.norm_map] using
      (energyDeriv hp₁ hV_lb hA1 hA3 (shiftEnergy hperV k u)).le_opNorm (shiftEnergy hperV k v)

/-- Energy identity $\Phi(u) - \frac{1}{p}\Phi'(u)u =
\sum_{x \in \mathbb{V}} \left(\frac{1}{p}f(x, u(x))u(x) - F(x, u(x))\right)$. -/
theorem energyFunctional_sub_one_div_mul_deriv (hp₁ : 1 < p)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (u : EnergySpace N V p hp hV) :
    energyFunctional f u - (1 / p) * energyDeriv hp₁ hV_lb hA1 hA3 u u =
      ∑' x : LatticeVertex N, ((1 / p) * f x (u x) * u x - antideriv f x (u x)) := by
  rw [energyFunctional_def, kineticEnergy_def, potentialEnergy_def, energyDeriv_self]
  have h1 := (summable_f_mul hp₁ hV_lb hA1 hA3 u u).mul_left (1 / p)
  rw [show (1 / p) * ‖u‖ ^ p - ∑' x, antideriv f x (u x) -
      (1 / p) * (‖u‖ ^ p - ∑' x, f x (u x) * u x) =
      (1 / p) * ∑' x, f x (u x) * u x - ∑' x, antideriv f x (u x) by ring,
    ← tsum_mul_left, ← h1.tsum_sub (summable_antideriv hp₁ hV_lb hA1 hA3 u)]
  exact tsum_congr fun x ↦ by ring

end EnergyFunctional

section SolutionsAndNehari

/-- Pointwise solution condition $-\Delta_p u(x) + V(x)|u(x)|^{p-2}u(x) = f(x, u(x))$. -/
def IsPointwiseSolution {N : ℕ} (V : LatticeVertex N → ℝ) (p : ℝ)
    (f : LatticeVertex N → ℝ → ℝ) (u : LatticeVertex N → ℝ) : Prop :=
  ∀ x : LatticeVertex N, -pLaplacian N p u x + V x * signedRpow p (u x) = f x (u x)

/-- Characterization of `IsPointwiseSolution`. -/
theorem isPointwiseSolution_def {N : ℕ} (V : LatticeVertex N → ℝ) (p : ℝ)
    (f : LatticeVertex N → ℝ → ℝ) (u : LatticeVertex N → ℝ) : IsPointwiseSolution V p f u ↔
      ∀ x : LatticeVertex N, -pLaplacian N p u x + V x * signedRpow p (u x) = f x (u x) := by rfl

variable {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p} {hV : ∀ x, 0 < V x}

/-- Weak solution condition $\Phi'(u)v = 0$ for every test function $v \in E$, with summable
nonlinear pairing. -/
def IsWeakSolution (f : LatticeVertex N → ℝ → ℝ) (u : EnergySpace N V p hp hV) : Prop :=
  ∀ v : EnergySpace N V p hp hV, Summable (fun x : LatticeVertex N ↦ f x (u x) * v x) ∧
    (1 / 2 : ℝ) * ∑' e : LatticeEdge N,
        signedRpow p (u e.1.2 - u e.1.1) * (v e.1.2 - v e.1.1) +
      ∑' x : LatticeVertex N, V x * signedRpow p (u x) * v x =
      ∑' x : LatticeVertex N, f x (u x) * v x

/-- Characterization of `IsWeakSolution`. -/
theorem isWeakSolution_def (f : LatticeVertex N → ℝ → ℝ) (u : EnergySpace N V p hp hV) :
    IsWeakSolution f u ↔ ∀ v : EnergySpace N V p hp hV,
      Summable (fun x : LatticeVertex N ↦ f x (u x) * v x) ∧
        (1 / 2 : ℝ) * ∑' e : LatticeEdge N,
            signedRpow p (u e.1.2 - u e.1.1) * (v e.1.2 - v e.1.1) +
          ∑' x : LatticeVertex N, V x * signedRpow p (u x) * v x =
          ∑' x : LatticeVertex N, f x (u x) * v x := by rfl

/-- Under `(A_1)`, `(A_3)`, and a positive lower bound on `V`, weak solutions are equivalently
characterized by the pairing identity alone. -/
theorem isWeakSolution_iff_tsum_eq (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (u : EnergySpace N V p hp hV) :
    IsWeakSolution f u ↔ ∀ v : EnergySpace N V p hp hV,
      (1 / 2 : ℝ) * ∑' e : LatticeEdge N,
          signedRpow p (u e.1.2 - u e.1.1) * (v e.1.2 - v e.1.1) +
        ∑' x : LatticeVertex N, V x * signedRpow p (u x) * v x =
        ∑' x : LatticeVertex N, f x (u x) * v x :=
  ⟨fun h v ↦ (h v).2, fun h v ↦ ⟨summable_f_mul hp₁ hV_lb hA1 hA3 u v, h v⟩⟩

/-- Weak solutions coincide with zeros of `energyDeriv`. -/
theorem isWeakSolution_iff_energyDeriv_eq_zero (hp₁ : 1 < p)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (u : EnergySpace N V p hp hV) :
    IsWeakSolution f u ↔ energyDeriv hp₁ hV_lb hA1 hA3 u = 0 := by
  rw [isWeakSolution_iff_tsum_eq hp₁ hV_lb hA1 hA3 u, ContinuousLinearMap.ext_iff]
  exact ⟨fun h v ↦ by rw [energyDeriv_apply, zero_apply, sub_eq_zero]; exact h v,
    fun h v ↦ by have hv := h v; rw [energyDeriv_apply, zero_apply, sub_eq_zero] at hv; exact hv⟩

/-- Weak solutions coincide with critical points of `energyFunctional f`. -/
theorem isWeakSolution_iff_fderiv_eq_zero (hp₁ : 1 < p)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (u : EnergySpace N V p hp hV) :
    IsWeakSolution f u ↔ fderiv ℝ (energyFunctional f) u = 0 := by
  rw [isWeakSolution_iff_energyDeriv_eq_zero hp₁ hV_lb hA1 hA3 u, fderiv_energyFunctional]

/-- Every weak solution in `E` is a pointwise solution via discrete integration by parts against
vertex delta test functions $\delta_x$. -/
theorem isPointwiseSolution_of_isWeakSolution {f : LatticeVertex N → ℝ → ℝ}
    {u : EnergySpace N V p hp hV} (hu : IsWeakSolution f u) : IsPointwiseSolution V p f u := by
  classical
  rw [isPointwiseSolution_def]; intro x
  have htest := ((isWeakSolution_def f u).mp hu (deltaE N V p hp hV x)).2
  let δ : LatticeVertex N →₀ ℝ := Finsupp.single x 1
  have hδ_eq : ∀ y : LatticeVertex N, deltaE N V p hp hV x y = δ y := fun y ↦ by
    rw [deltaE_apply]; simp [δ, Finsupp.single_apply, eq_comm]
  have hedge : (1 / 2 : ℝ) * ∑' e : LatticeEdge N, signedRpow p (u e.1.2 - u e.1.1) *
      (deltaE N V p hp hV x e.1.2 - deltaE N V p hp hV x e.1.1) = -pLaplacian N p u x := by
    rw [tsum_congr fun e ↦ by rw [signedRpow_def, hδ_eq e.1.2, hδ_eq e.1.1],
      integration_by_parts u δ]
    exact (tsum_eq_single x fun y hy ↦ by
      rw [show δ y = 0 from Finsupp.single_eq_of_ne hy, mul_zero]).trans (by simp [δ])
  have hvert : (∑' y : LatticeVertex N, V y * signedRpow p (u y) * deltaE N V p hp hV x y) =
      V x * signedRpow p (u x) :=
    (tsum_eq_single x fun y hy ↦ by simp [deltaE_apply, hy]).trans (by simp [deltaE_apply])
  have hrhs : (∑' y : LatticeVertex N, f y (u y) * deltaE N V p hp hV x y) = f x (u x) :=
    (tsum_eq_single x fun y hy ↦ by simp [deltaE_apply, hy]).trans (by simp [deltaE_apply])
  rwa [hedge, hvert, hrhs] at htest

/-- Ground state: weak solution with positive energy minimizing `energyFunctional f`. -/
def IsGroundState (f : LatticeVertex N → ℝ → ℝ) (u : EnergySpace N V p hp hV) : Prop :=
  IsWeakSolution f u ∧ 0 < energyFunctional f u ∧
    ∀ v : EnergySpace N V p hp hV, IsWeakSolution f v → 0 < energyFunctional f v →
      energyFunctional f u ≤ energyFunctional f v

/-- Characterization of `IsGroundState`. -/
theorem isGroundState_def (f : LatticeVertex N → ℝ → ℝ) (u : EnergySpace N V p hp hV) :
    IsGroundState f u ↔ IsWeakSolution f u ∧ 0 < energyFunctional f u ∧
      ∀ v : EnergySpace N V p hp hV, IsWeakSolution f v → 0 < energyFunctional f v →
        energyFunctional f u ≤ energyFunctional f v := by rfl

/-- Any ground state solution is nonzero. -/
theorem IsGroundState.ne_zero {f : LatticeVertex N → ℝ → ℝ} {u : EnergySpace N V p hp hV}
    (hu : IsGroundState f u) : u ≠ 0 := fun h0 ↦ by
  have hpos := ((isGroundState_def f u).mp hu).2.1
  rw [h0, energyFunctional_zero] at hpos; exact lt_irrefl 0 hpos

private lemma energyFunctional_pos_of_nehari_eq (hp₁ : 1 < p)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
    {u : EnergySpace N V p hp hV} (hne : u ≠ 0)
    (hderiv : energyDeriv hp₁ hV_lb hA1 hA3 u u = 0) : 0 < energyFunctional f u := by
  have hid := energyFunctional_sub_one_div_mul_deriv hp₁ hV_lb hA1 hA3 u
  rw [hderiv, mul_zero, sub_zero] at hid
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : LatticeVertex N, u x₀ ≠ 0 := by
    by_contra! hzero; exact hne (EnergySpace.ext (funext hzero))
  have h1 : Summable (fun x : LatticeVertex N ↦ (1 / p) * f x (u x) * u x) := by
    simpa [mul_assoc] using (summable_f_mul hp₁ hV_lb hA1 hA3 u u).mul_left (1 / p)
  rw [hid]
  exact (sub_pos.mpr (lemma_f_antideriv hp₁ hA3 hA4 hx₀ x₀).2).trans_le
    ((h1.sub (summable_antideriv hp₁ hV_lb hA1 hA3 u)).le_tsum x₀ fun y _ ↦
      (eq_or_ne (u y) 0).elim (fun h0 ↦ by simp [h0])
        fun hny ↦ (sub_pos.mpr (lemma_f_antideriv hp₁ hA3 hA4 hny y).2).le)

/-- Under `(A_1)`, `(A_3)`, `(A_4)`, and a uniform positive lower bound on `V`, every nontrivial
weak solution has strictly positive energy. -/
theorem energyFunctional_pos_of_isWeakSolution (hp₁ : 1 < p)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
    {u : EnergySpace N V p hp hV} (hne : u ≠ 0) (hu : IsWeakSolution f u) :
    0 < energyFunctional f u := energyFunctional_pos_of_nehari_eq hp₁ hV_lb hA1 hA3 hA4 hne
  (by rw [(isWeakSolution_iff_energyDeriv_eq_zero hp₁ hV_lb hA1 hA3 u).mp hu, zero_apply])

/-- Under `(A_1)`, `(A_3)`, `(A_4)`, and a uniform positive lower bound on `V`, `IsGroundState` is
equivalent to minimizing `energyFunctional f` among all nontrivial weak solutions. -/
theorem isGroundState_iff_least_nontrivial (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (hA4 : AssumptionA4 N p f) (u : EnergySpace N V p hp hV) :
    IsGroundState f u ↔ u ≠ 0 ∧ IsWeakSolution f u ∧
      ∀ v : EnergySpace N V p hp hV, v ≠ 0 → IsWeakSolution f v →
        energyFunctional f u ≤ energyFunctional f v := by
  rw [isGroundState_def]
  exact ⟨fun ⟨hw, hpos, hmin⟩ ↦ ⟨fun h0 ↦ by simp [h0] at hpos, hw, fun v hv hvw ↦
    hmin v hvw (energyFunctional_pos_of_isWeakSolution hp₁ hV_lb hA1 hA3 hA4 hv hvw)⟩,
    fun ⟨hne, hw, hmin⟩ ↦ ⟨hw, energyFunctional_pos_of_isWeakSolution hp₁ hV_lb hA1 hA3 hA4 hne hw,
      fun v hvw hvpos ↦ hmin v (fun h0 ↦ by simp [h0] at hvpos) hvw⟩⟩

/-- Under `(A_1)`, `(A_3)`, `(A_4)`, and a uniform positive lower bound on `V`, any critical point
on the Nehari manifold attaining the Nehari infimum is a ground state. -/
theorem isGroundState_of_mem_nehariManifold (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (hA4 : AssumptionA4 N p f) {u : EnergySpace N V p hp hV}
    (hu_mem : u ∈ TauCeti.nehariManifold (energyFunctional f)) (hu_val : energyFunctional f u =
      TauCeti.nehariInfimum (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f))
    (hu_crit : fderiv ℝ (energyFunctional f) u = 0) : IsGroundState f u := by
  let Φ : EnergySpace N V p hp hV → ℝ :=
    energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f
  have hmem : u ≠ 0 ∧ fderiv ℝ Φ u u = 0 := TauCeti.mem_nehariManifold_iff.mp hu_mem
  have hu_pos : 0 < energyFunctional f u :=
    energyFunctional_pos_of_nehari_eq hp₁ hV_lb hA1 hA3 hA4 hmem.1
      (by simpa [Φ, fderiv_energyFunctional hp₁ hV_lb hA1 hA3 u] using hmem.2)
  have hbdd : BddBelow (Φ '' TauCeti.nehariManifold Φ) := by
    by_contra hnb
    have hu0 : energyFunctional f u = 0 :=
      hu_val.trans (by rw [TauCeti.nehariInfimum_def]; exact Real.sInf_of_not_bddBelow hnb)
    linarith
  rw [isGroundState_def]
  refine ⟨(isWeakSolution_iff_fderiv_eq_zero hp₁ hV_lb hA1 hA3 u).mpr hu_crit, hu_pos,
    fun v hv hv_pos ↦ ?_⟩
  rw [hu_val]
  exact TauCeti.nehariInfimum_le hbdd (TauCeti.mem_nehariManifold_of_fderiv_eq_zero
    (fun h0 ↦ by simp [h0] at hv_pos)
    ((isWeakSolution_iff_fderiv_eq_zero hp₁ hV_lb hA1 hA3 v).mp hv))

/-- Membership characterization for the Nehari manifold of `energyFunctional f`. -/
theorem mem_nehariManifold_energyFunctional_iff (hp₁ : 1 < p)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (u : EnergySpace N V p hp hV) :
    u ∈ TauCeti.nehariManifold (energyFunctional f) ↔
      u ≠ 0 ∧ ‖u‖ ^ p = ∑' x : LatticeVertex N, f x (u x) * u x := by
  rw [TauCeti.mem_nehariManifold_iff, fderiv_energyFunctional hp₁ hV_lb hA1 hA3 u,
    energyDeriv_self, sub_eq_zero]

end SolutionsAndNehari

end Papers.arxiv_2310_08119
