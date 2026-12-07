module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Yan, Moitrish Majumdar, Stefano Ruffo,
   Yuzuru Sato, Christian Beck, Rainer Klages, "Transition to anomalous dynamics in a simple
   random map", arXiv:2308.09269 (v2), https://arxiv.org/abs/2308.09269, DOI:
   https://doi.org/10.1063/5.0176310. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09269.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.StrongLaw

/-!
# Generalized Symmetric-Slope Lyapunov Dynamics (`arXiv:2308.09269v2`)

Formalization of local logarithmic slopes, branch differentiability, finite-time Lyapunov
exponents, trajectory growth bounds, and Strong Law of Large Numbers convergence for the
generalized symmetric-slope random dynamical system (`s₁ = s, s₂ = s⁻¹`) from Yan et al.,
*Transition to anomalous dynamics in a simple random map* (`arXiv:2308.09269v2`, Section 2.3),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_09269.genLogSlope`, `Papers.arxiv_2308_09269.hasDerivAt_genStep_true`,
  `Papers.arxiv_2308_09269.hasDerivAt_genStep_false`,
  `Papers.arxiv_2308_09269.hasDerivAt_genStep`: local logarithmic slopes $\ln s$ and $\ln s^{-1}$
  and branch derivatives of `genStep s s⁻¹` away from the discontinuities $k / s$.
- `Papers.arxiv_2308_09269.genFiniteTimeLyapunov`,
  `Papers.arxiv_2308_09269.genFiniteTimeLyapunov_eq_card`,
  `Papers.arxiv_2308_09269.genFiniteTimeLyapunov_ge_neg_log`,
  `Papers.arxiv_2308_09269.genFiniteTimeLyapunov_le_log`: finite-time Lyapunov exponents along
  binary noise sequences, combinatorial formula, and uniform bounds $[-\ln s, \ln s]$ for
  $s \ge 1$.
- `Papers.arxiv_2308_09269.genOrbit_nonneg`,
  `Papers.arxiv_2308_09269.genOrbit_le_mul_exp_genFiniteTimeLyapunov`,
  `Papers.arxiv_2308_09269.ae_tendsto_genFiniteTimeLyapunov_bernoulli`,
  `Papers.arxiv_2308_09269.integral_limUnder_genFiniteTimeLyapunov_bernoulli`,
  `Papers.arxiv_2308_09269.ae_tendsto_genOrbit_zero_bernoulli`: trajectory bounds, almost-sure
  Strong Law convergence to $p \ln s + (1 - p) \ln s^{-1}$, expected asymptotic exponent, and
  almost-sure collapse to $0$ when $s > 1$ and $0 \le p < 1 / 2$.

## Source correspondence

- `rds_arxiv.tex:549-565`, `653-661`: symmetric slope generalization $s_1 = s = 1 / s_2$,
  finite-time Lyapunov exponents, Strong Law convergence, and trajectory contraction for $p < 1/2$.
-/

public section

namespace Papers.arxiv_2308_09269

open scoped BigOperators
open MeasureTheory Set

noncomputable section

/-! ### Local logarithmic slopes and branch derivatives -/

/-- Local logarithmic expansion/contraction rate for the generalized symmetric-slope map
($s_1 = s, s_2 = s^{-1}$): equals $\ln s$ on the expanding branch ($\omega = \mathrm{true}$) and
$\ln(s^{-1})$ on the contracting branch ($\omega = \mathrm{false}$). -/
def genLogSlope (s : ℝ) (ω : Bool) : ℝ :=
  if ω then Real.log s else Real.log s⁻¹

@[simp]
lemma genLogSlope_true (s : ℝ) : genLogSlope s true = Real.log s := by
  simp [genLogSlope]

@[simp]
lemma genLogSlope_false (s : ℝ) : genLogSlope s false = Real.log s⁻¹ := by
  simp [genLogSlope]

lemma genLogSlope_two (ω : Bool) :
    genLogSlope 2 ω = if ω then Real.log 2 else Real.log (1 / 2) := by
  cases ω <;> simp [one_div]

lemma genLogSlope_false_eq {s : ℝ} (hs : 0 < s) : genLogSlope s false = -Real.log s := by
  rw [genLogSlope_false, ← one_div, Real.log_div one_ne_zero hs.ne', Real.log_one, zero_sub]

lemma genLogSlope_eq_ite_sub {s : ℝ} (hs : 0 < s) (ω : Bool) :
    genLogSlope s ω = (if ω then (2 : ℝ) else 0) * Real.log s - Real.log s := by
  cases ω
  · simp [genLogSlope_false_eq hs]
  · simp only [genLogSlope_true, ↓reduceIte]
    ring

/-- For $s > 0$, on $(0, 1) \setminus \{k / s : k \in \mathbb{N}\}$, the expanding branch
`genStep s s⁻¹ true` has derivative $s$. -/
theorem hasDerivAt_genStep_true {s : ℝ} (hs : 0 < s) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hnot : ∀ k : ℕ, x ≠ (k : ℝ) / s) :
    HasDerivAt (genStep s s⁻¹ true) s x := by
  have hfun : genStep s s⁻¹ true = Dynamics.betaMap s := by
    ext y
    simp
  rw [hfun]
  have hx_mem : x ∈ ⋃ k < Nat.ceil s, Dynamics.betaBranch s k := by
    rw [Dynamics.biUnion_betaBranch hs]
    exact Ioo_subset_Ico_self hx
  obtain ⟨k, _, hxk⟩ := Set.mem_iUnion₂.mp hx_mem
  rw [Dynamics.betaBranch_of_pos hs k] at hxk
  have hlt_left : (k : ℝ) / s < x := lt_of_le_of_ne hxk.1 (hnot k).symm
  have hx_int : x ∈ interior (Dynamics.betaBranch s k) := by
    rw [Dynamics.betaBranch_of_pos hs k]
    exact mem_interior.mpr ⟨Ioo ((k : ℝ) / s) (min (((k : ℝ) + 1) / s) 1),
      Ioo_subset_Ico_self, isOpen_Ioo, ⟨hlt_left, hxk.2⟩⟩
  exact Dynamics.hasDerivAt_betaMap_of_mem_interior_betaBranch s k hx_int

/-- Everywhere on $\mathbb{R}$, the contracting branch `genStep s s⁻¹ false` has derivative
$s^{-1}$. -/
theorem hasDerivAt_genStep_false (s x : ℝ) :
    HasDerivAt (genStep s s⁻¹ false) s⁻¹ x := by
  have hfun : genStep s s⁻¹ false = fun y : ℝ ↦ s⁻¹ * y := by
    ext y
    simp
  rw [hfun]
  simpa using (hasDerivAt_id x).const_mul s⁻¹

/-- Derivative and logarithmic slope verification for both branches of `genStep s s⁻¹` when
$s > 0$. -/
theorem hasDerivAt_genStep {s : ℝ} (hs : 0 < s) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, (∀ k : ℕ, x ≠ (k : ℝ) / s) →
      HasDerivAt (genStep s s⁻¹ true) s x ∧ Real.log |s| = genLogSlope s true) ∧
    (∀ x : ℝ,
      HasDerivAt (genStep s s⁻¹ false) s⁻¹ x ∧ Real.log |s⁻¹| = genLogSlope s false) := by
  refine ⟨fun x hx hnot ↦ ?_, fun x ↦ ?_⟩
  · exact ⟨hasDerivAt_genStep_true hs hx hnot, by rw [abs_of_pos hs, genLogSlope_true]⟩
  · exact ⟨hasDerivAt_genStep_false s x, by rw [abs_of_pos (inv_pos.mpr hs), genLogSlope_false]⟩

/-! ### Finite-time Lyapunov exponents -/

/-- Finite-time Lyapunov exponent $\frac{1}{n} \sum_{i=0}^{n-1} \ln |T_{\omega_i}'|$ for the
generalized symmetric-slope map `genStep s s⁻¹` along a binary noise sequence $\omega$. -/
def genFiniteTimeLyapunov (s : ℝ) (ω : ℕ → Bool) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, genLogSlope s (ω i)

@[simp]
lemma genFiniteTimeLyapunov_zero (s : ℝ) (ω : ℕ → Bool) :
    genFiniteTimeLyapunov s ω 0 = 0 := by
  simp [genFiniteTimeLyapunov]

lemma genFiniteTimeLyapunov_two (ω : ℕ → Bool) (n : ℕ) :
    genFiniteTimeLyapunov 2 ω n =
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, (if ω i then Real.log 2 else Real.log (1 / 2)) := by
  rw [genFiniteTimeLyapunov]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ genLogSlope_two (ω i)

/-- Combinatorial formula for the generalized finite-time Lyapunov exponent in terms of the number
of expanding steps among the first $n \ge 1$ iterations. -/
theorem genFiniteTimeLyapunov_eq_card {s : ℝ} (hs : 0 < s) (ω : ℕ → Bool) {n : ℕ}
    (hn : 1 ≤ n) :
    genFiniteTimeLyapunov s ω n =
      (2 * (((Finset.range n).filter (fun i ↦ ω i)).card : ℝ) / (n : ℝ) - 1) * Real.log s := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum :
      (∑ i ∈ Finset.range n, genLogSlope s (ω i)) =
        (2 * (((Finset.range n).filter (fun i ↦ ω i)).card : ℝ) - (n : ℝ)) * Real.log s := by
    simp_rw [genLogSlope_eq_ite_sub hs]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have hfilter :
        (∑ i ∈ Finset.range n, if ω i then (2 : ℝ) else 0) =
          2 * (((Finset.range n).filter (fun i ↦ ω i)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hfilter]
    ring
  rw [genFiniteTimeLyapunov, hsum]
  field_simp

lemma genFiniteTimeLyapunov_ge_neg_log {s : ℝ} (hs : 1 ≤ s) (ω : ℕ → Bool) {n : ℕ}
    (hn : 1 ≤ n) : -Real.log s ≤ genFiniteTimeLyapunov s ω n := by
  rw [genFiniteTimeLyapunov_eq_card (lt_of_lt_of_le zero_lt_one hs) ω hn]
  have hlog : 0 ≤ Real.log s := Real.log_nonneg hs
  have hdiv : 0 ≤ 2 * (((Finset.range n).filter (fun i ↦ ω i)).card : ℝ) / (n : ℝ) := by
    positivity
  nlinarith

lemma genFiniteTimeLyapunov_le_log {s : ℝ} (hs : 1 ≤ s) (ω : ℕ → Bool) {n : ℕ}
    (hn : 1 ≤ n) : genFiniteTimeLyapunov s ω n ≤ Real.log s := by
  rw [genFiniteTimeLyapunov_eq_card (lt_of_lt_of_le zero_lt_one hs) ω hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (((Finset.range n).filter (fun i ↦ ω i)).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hdiv : 2 * (((Finset.range n).filter (fun i ↦ ω i)).card : ℝ) / (n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hn_pos]
    linarith
  have hlog : 0 ≤ Real.log s := Real.log_nonneg hs
  nlinarith

/-! ### Trajectory bounds and Strong Law of Large Numbers -/

lemma genOrbit_nonneg {s : ℝ} (hs : 0 < s) (ω : ℕ → Bool) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ genOrbit s s⁻¹ ω n x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [genOrbit_succ]
    cases ω n
    · rw [genStep_false, contractingBranch_apply]
      exact mul_nonneg (inv_nonneg.mpr hs.le) ih
    · rw [genStep_true, expandingBranch_apply]
      exact (Dynamics.betaMap_mem_Ico s _).1

lemma genOrbit_le_mul_exp_genFiniteTimeLyapunov {s : ℝ} (hs : 0 < s) (ω : ℕ → Bool) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    genOrbit s s⁻¹ ω n x ≤ x * Real.exp ((n : ℝ) * genFiniteTimeLyapunov s ω n) := by
  have hstep_le : ∀ (b : Bool) {y : ℝ}, 0 ≤ y →
      genStep s s⁻¹ b y ≤ y * Real.exp (genLogSlope s b) := by
    intro b y hy
    cases b
    · rw [genStep_false, contractingBranch_apply, genLogSlope_false, Real.exp_log (inv_pos.mpr hs),
        mul_comm]
    · rw [genStep_true, expandingBranch_apply, Dynamics.betaMap_apply, genLogSlope_true,
        Real.exp_log hs]
      have hfl : 0 ≤ (⌊s * y⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hs.le hy)
      have hfr : Int.fract (s * y) = s * y - ⌊s * y⌋ := rfl
      linarith
  have hsum_bound : ∀ m : ℕ,
      genOrbit s s⁻¹ ω m x ≤ x * Real.exp (∑ i ∈ Finset.range m, genLogSlope s (ω i)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [genOrbit_succ, Finset.sum_range_succ, Real.exp_add, ← mul_assoc]
      exact (hstep_le (ω m) (genOrbit_nonneg hs ω m hx)).trans
        (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp :
        (n : ℝ) * genFiniteTimeLyapunov s ω n = ∑ i ∈ Finset.range n, genLogSlope s (ω i) := by
      rw [genFiniteTimeLyapunov]
      field_simp
    rw [hexp]
    exact hsum_bound n

/-- Strong Law of Large Numbers for generalized finite-time Lyapunov exponents under the i.i.d.
Bernoulli($p$) noise process (`rds_arxiv.tex:653-661`). -/
theorem ae_tendsto_genFiniteTimeLyapunov_bernoulli (s : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ ω ∂(MeasureTheory.Measure.infinitePi fun _ : ℕ ↦
        ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p)),
      Filter.Tendsto (fun n : ℕ ↦ genFiniteTimeLyapunov s ω n) Filter.atTop
        (nhds (p * Real.log s + (1 - p) * Real.log s⁻¹)) := by
  let Q : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p)
  have hint : Integrable (genLogSlope s) Q := ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi Q hint
  have hint_eq : ∫ b, genLogSlope s b ∂Q = p * Real.log s + (1 - p) * Real.log s⁻¹ := by
    dsimp only [Q]
    rw [Set.projIcc_of_mem zero_le_one ⟨hp0, hp1⟩, ProbabilityTheory.integral_bernoulliMeasure,
      smul_eq_mul, smul_eq_mul, genLogSlope_true, genLogSlope_false]
  refine hslln.mono fun ω hω ↦ ?_
  have hfun : (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, genLogSlope s (ω i)) =
      fun n : ℕ ↦ genFiniteTimeLyapunov s ω n := by
    ext n
    rw [genFiniteTimeLyapunov, smul_eq_mul, one_div]
  rwa [hfun, hint_eq] at hω

/-- Expected asymptotic finite-time Lyapunov exponent under the i.i.d. Bernoulli($p$) noise
process (`rds_arxiv.tex:552, 659`). -/
theorem integral_limUnder_genFiniteTimeLyapunov_bernoulli (s : ℝ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ∫ ω, Filter.limUnder Filter.atTop (fun n : ℕ ↦ genFiniteTimeLyapunov s ω n)
        ∂(MeasureTheory.Measure.infinitePi fun _ : ℕ ↦
          ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p)) =
      p * Real.log s + (1 - p) * Real.log s⁻¹ := by
  have hae :
      ∀ᵐ ω ∂(MeasureTheory.Measure.infinitePi fun _ : ℕ ↦
          ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p)),
        Filter.limUnder Filter.atTop (fun n : ℕ ↦ genFiniteTimeLyapunov s ω n) =
          p * Real.log s + (1 - p) * Real.log s⁻¹ :=
    (ae_tendsto_genFiniteTimeLyapunov_bernoulli s hp0 hp1).mono fun _ hω ↦ hω.limUnder_eq
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Almost-sure collapse of generalized symmetric-slope trajectories onto $0$ in the globally
contracting-on-average regime $s > 1$ and $0 \le p < 1 / 2$ (`rds_arxiv.tex:653-661`). -/
theorem ae_tendsto_genOrbit_zero_bernoulli {s p : ℝ} (hs : 1 < s) (hp0 : 0 ≤ p) (hp12 : p < 1 / 2)
    {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ ω ∂(MeasureTheory.Measure.infinitePi fun _ : ℕ ↦
        ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p)),
      Filter.Tendsto (fun n : ℕ ↦ genOrbit s s⁻¹ ω n x) Filter.atTop (nhds 0) := by
  have hs0 : 0 < s := by linarith
  let L : ℝ := p * Real.log s + (1 - p) * Real.log s⁻¹
  have hL_eq : L = (2 * p - 1) * Real.log s := by
    dsimp only [L]
    rw [← one_div, Real.log_div one_ne_zero hs0.ne', Real.log_one]
    ring
  have hneg : L < 0 := by
    rw [hL_eq]
    exact mul_neg_of_neg_of_pos (by linarith) (Real.log_pos hs)
  refine (ae_tendsto_genFiniteTimeLyapunov_bernoulli s hp0 (by linarith)).mono fun ω hω ↦ ?_
  have hev : ∀ᶠ n in Filter.atTop, genFiniteTimeLyapunov s ω n ≤ L / 2 :=
    ((tendsto_order.mp hω).2 (L / 2) (by linarith)).mono fun _ h ↦ h.le
  set c : ℝ := Real.exp (L / 2)
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpow : Filter.Tendsto (fun n : ℕ ↦ x * c ^ n) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1)
  have hle_ev : ∀ᶠ n in Filter.atTop, genOrbit s s⁻¹ ω n x ≤ x * c ^ n := by
    refine hev.mono fun n hn ↦ ?_
    refine (genOrbit_le_mul_exp_genFiniteTimeLyapunov hs0 ω n hx).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hx
    rw [show c ^ n = Real.exp ((n : ℝ) * (L / 2)) from (Real.exp_nat_mul (L / 2) n).symm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg n))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Filter.Eventually.of_forall fun n ↦ genOrbit_nonneg hs0 ω n hx) hle_ev

end

end Papers.arxiv_2308_09269
