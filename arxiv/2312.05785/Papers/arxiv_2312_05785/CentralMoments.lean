module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bertrand Ottino-Loffler, Gabriel Victora,
   "On Possible Indicators of Negative Selection in Germinal Centers", arXiv:2312.05785 (v1),
   https://arxiv.org/abs/2312.05785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05785.InfiniteLimits
public import Papers.arxiv_2312_05785.MomentRecursion

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Central Moments, Vanishing Long-Time Skewness, and Mutation Ratio Convergence

Formalizes Sections V–VI and Appendix D of Ottino-Loffler and Victora,
*On Possible Indicators of Negative Selection in Germinal Centers* (`arXiv:2312.05785v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Central moments `centralMoment` (`\eqref{eq_CaFull}`, lines 559–560 & 1201–1203) and base cases
  `a = 0` (`C_0(t) = 1`) and `a = 1` (`C_1(t) = 0`),
- Polynomial-exponential expansion `centralMoment_eq_poly_add_expRemainder` (`\eqref{eq_CaFull}`,
  line 1218) and exponential decay `tendsto_centralExpRemainder_atTop` of the remainder
  `\mathcal{E}_a(t)` as `t \to \infty`,
- Leading-order cancellation `C_a[t^a] = 0` for `a \ge 1` (`centralPolyCoeff_top_eq_zero`,
  `\eqref{eq_Cta}`, lines 571 & 1235),
- Subleading coefficient `C_a[t^{a-1}] = \delta_{a,2} C_2[t^1]` for `a \ge 2`
  (`centralPolyCoeff_subdiag`, `\eqref{eq_Cta-1_general}`, `\eqref{eq_Cta-1}`,
  `\eqref{eq_Cta-1_sup}`, lines 576, 580, 1259),
- Linear asymptotic growth of variance `C_2(t)/t \to C_2[t^1]` and third central moment
  `C_3(t)/t \to C_3[t^1]`, and vanishing long-time skewness `\mathrm{Skew}(t) \to 0`
  (`tendsto_skewness_atTop`, `\eqref{eq_skew_limit}`, line 589),
- Section VI inversion `(reconstructH, reconstructL)` of the `(\mathcal{M}_k, \mathcal{S}_k)`
  change of variables (lines 993–994) and asymptotic convergence of the `L`-to-`H` mean mutation
  ratio `\mathcal{L}_1(t)/\mathcal{H}_1(t) \to r_B g` (line 642).
-/

namespace Papers.arxiv_2312_05785

public section

noncomputable section

/-! ## Section 1: Central Moments and Base Cases -/

/-- `a`-th central moment `C_a(t) = \sum_{k=0}^a \binom{a}{k} \mathcal{M}_k(t)
\mathcal{M}_1(t)^{a-k} (-1)^{a-k}` of the mutation-count distribution (Section V, lines 559–560;
Appendix D, lines 1201–1203). -/
@[expose] def centralMoment (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (a + 1),
    (Nat.choose a k : ℝ) * momentM p thetaS thetaM k t *
      (momentM p thetaS thetaM 1 t) ^ (a - k) * (-1 : ℝ) ^ (a - k)

theorem centralMoment_def (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a : ℕ) :
    centralMoment p thetaS thetaM a = fun t ↦
      ∑ k ∈ Finset.range (a + 1),
        (Nat.choose a k : ℝ) * momentM p thetaS thetaM k t *
          (momentM p thetaS thetaM 1 t) ^ (a - k) * (-1 : ℝ) ^ (a - k) :=
  rfl

@[grind =]
theorem centralMoment_apply (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a : ℕ) (t : ℝ) :
    centralMoment p thetaS thetaM a t =
      ∑ k ∈ Finset.range (a + 1),
        (Nat.choose a k : ℝ) * momentM p thetaS thetaM k t *
          (momentM p thetaS thetaM 1 t) ^ (a - k) * (-1 : ℝ) ^ (a - k) :=
  rfl

/-- Zeroth central moment `C_0(t) = 1`. -/
@[simp]
theorem centralMoment_zero (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (t : ℝ) :
    centralMoment p thetaS thetaM 0 t = 1 := by
  simp [centralMoment_apply]

/-- First central moment `C_1(t) = 0` (Appendix D, line 1205). -/
@[simp]
theorem centralMoment_one (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (t : ℝ) :
    centralMoment p thetaS thetaM 1 t = 0 := by
  rw [centralMoment_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, momentM_zero, one_mul, tsub_zero, pow_one,
    Nat.choose_self, Nat.sub_self, pow_zero, mul_one]
  ring

/-! ## Section 2: Polynomial-Exponential Expansion of `C_a(t)` -/

/-- Product factor `f_{a,k}(w, r) = \binom{a-k}{w} (q_0^{M1})^{a-k-w} q_r^{Mk} \mu^w`
in the polynomial part of `C_a(t)` (`\eqref{eq_CaFull}`, line 1219). -/
@[expose] def centralPolyFactor (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    (a k w r : ℕ) : ℝ :=
  (Nat.choose (a - k) w : ℝ) * (coeffQM p thetaS thetaM 1 0) ^ (a - k - w) *
    coeffQM p thetaS thetaM k r * (mu p) ^ w

theorem centralPolyFactor_def (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    (a k w r : ℕ) :
    centralPolyFactor p thetaS thetaM a k w r =
      (Nat.choose (a - k) w : ℝ) * (coeffQM p thetaS thetaM 1 0) ^ (a - k - w) *
        coeffQM p thetaS thetaM k r * (mu p) ^ w :=
  rfl

@[grind =]
theorem centralPolyFactor_apply (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    (a k w r : ℕ) :
    centralPolyFactor p thetaS thetaM a k w r =
      (Nat.choose (a - k) w : ℝ) * (coeffQM p thetaS thetaM 1 0) ^ (a - k - w) *
        coeffQM p thetaS thetaM k r * (mu p) ^ w :=
  rfl

/-- Coefficient `C_a[t^b]` of `t^b` in the polynomial expansion of the `a`-th central moment
`C_a(t)` (`\eqref{eq_CaFull}`, line 1218). -/
@[expose] def centralPolyCoeff (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (a + 1),
    (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) *
      ∑ w ∈ Finset.Icc (b - k) (min b (a - k)),
        centralPolyFactor p thetaS thetaM a k w (b - w)

theorem centralPolyCoeff_def (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a b : ℕ) :
    centralPolyCoeff p thetaS thetaM a b =
      ∑ k ∈ Finset.range (a + 1),
        (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) *
          ∑ w ∈ Finset.Icc (b - k) (min b (a - k)),
            centralPolyFactor p thetaS thetaM a k w (b - w) :=
  rfl

@[grind =]
theorem centralPolyCoeff_apply (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a b : ℕ) :
    centralPolyCoeff p thetaS thetaM a b =
      ∑ k ∈ Finset.range (a + 1),
        (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) *
          ∑ w ∈ Finset.Icc (b - k) (min b (a - k)),
            centralPolyFactor p thetaS thetaM a k w (b - w) :=
  rfl

/-- Exponentially decaying remainder `\mathcal{E}_a(t)` in `C_a(t)` (`\eqref{eq_CaFull}`,
line 1218). -/
@[expose] def centralExpRemainder (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    (a : ℕ) (t : ℝ) : ℝ :=
  centralMoment p thetaS thetaM a t -
    ∑ b ∈ Finset.range (a + 1), centralPolyCoeff p thetaS thetaM a b * t ^ b

theorem centralExpRemainder_def (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a : ℕ) :
    centralExpRemainder p thetaS thetaM a = fun t ↦
      centralMoment p thetaS thetaM a t -
        ∑ b ∈ Finset.range (a + 1), centralPolyCoeff p thetaS thetaM a b * t ^ b :=
  rfl

@[grind =]
theorem centralExpRemainder_apply (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    (a : ℕ) (t : ℝ) :
    centralExpRemainder p thetaS thetaM a t =
      centralMoment p thetaS thetaM a t -
        ∑ b ∈ Finset.range (a + 1), centralPolyCoeff p thetaS thetaM a b * t ^ b :=
  rfl

/-- Decomposition of the `a`-th central moment into its polynomial part of degree at most `a`
and exponentially decaying remainder (`\eqref{eq_CaFull}`, line 1218). -/
theorem centralMoment_eq_poly_add_expRemainder (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    (a : ℕ) (t : ℝ) :
    centralMoment p thetaS thetaM a t =
      ∑ b ∈ Finset.range (a + 1), centralPolyCoeff p thetaS thetaM a b * t ^ b +
        centralExpRemainder p thetaS thetaM a t := by
  rw [centralExpRemainder_apply]
  ring

private def HasPolyGrowth (f : ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ᶠ t in Filter.atTop, |f t| ≤ C * t ^ d

private lemma hasPolyGrowth_const (c : ℝ) : HasPolyGrowth (fun _ ↦ c) :=
  ⟨|c|, 0, abs_nonneg c, Filter.Eventually.of_forall fun _ ↦ by simp⟩

private lemma hasPolyGrowth_id : HasPolyGrowth (fun t : ℝ ↦ t) :=
  ⟨1, 1, zero_le_one, by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [abs_of_nonneg ht, one_mul, pow_one]⟩

private lemma hasPolyGrowth_add {f g : ℝ → ℝ} (hf : HasPolyGrowth f) (hg : HasPolyGrowth g) :
    HasPolyGrowth (fun t ↦ f t + g t) := by
  rcases hf with ⟨C₁, d₁, hC₁, hf'⟩
  rcases hg with ⟨C₂, d₂, hC₂, hg'⟩
  refine ⟨C₁ + C₂, max d₁ d₂, add_nonneg hC₁ hC₂, ?_⟩
  filter_upwards [hf', hg', Filter.eventually_ge_atTop (1 : ℝ)] with t hft hgt ht1
  have ht0 : 0 ≤ t := by linarith
  have hp1 : t ^ d₁ ≤ t ^ max d₁ d₂ := pow_le_pow_right₀ ht1 (le_max_left d₁ d₂)
  have hp2 : t ^ d₂ ≤ t ^ max d₁ d₂ := pow_le_pow_right₀ ht1 (le_max_right d₁ d₂)
  have h1 : |f t| ≤ C₁ * t ^ max d₁ d₂ := hft.trans (mul_le_mul_of_nonneg_left hp1 hC₁)
  have h2 : |g t| ≤ C₂ * t ^ max d₁ d₂ := hgt.trans (mul_le_mul_of_nonneg_left hp2 hC₂)
  calc
    |f t + g t| ≤ |f t| + |g t| := abs_add_le (f t) (g t)
    _ ≤ C₁ * t ^ max d₁ d₂ + C₂ * t ^ max d₁ d₂ := add_le_add h1 h2
    _ = (C₁ + C₂) * t ^ max d₁ d₂ := by ring

private lemma hasPolyGrowth_mul {f g : ℝ → ℝ} (hf : HasPolyGrowth f) (hg : HasPolyGrowth g) :
    HasPolyGrowth (fun t ↦ f t * g t) := by
  rcases hf with ⟨C₁, d₁, hC₁, hf'⟩
  rcases hg with ⟨C₂, d₂, hC₂, hg'⟩
  refine ⟨C₁ * C₂, d₁ + d₂, mul_nonneg hC₁ hC₂, ?_⟩
  filter_upwards [hf', hg', Filter.eventually_ge_atTop (0 : ℝ)] with t hft hgt ht0
  have hpow1 : 0 ≤ C₁ * t ^ d₁ := mul_nonneg hC₁ (pow_nonneg ht0 d₁)
  calc
    |f t * g t| = |f t| * |g t| := abs_mul (f t) (g t)
    _ ≤ (C₁ * t ^ d₁) * (C₂ * t ^ d₂) := mul_le_mul hft hgt (abs_nonneg (g t)) hpow1
    _ = (C₁ * C₂) * t ^ (d₁ + d₂) := by rw [pow_add]; ring

private lemma hasPolyGrowth_pow {f : ℝ → ℝ} (hf : HasPolyGrowth f) (n : ℕ) :
    HasPolyGrowth (fun t ↦ (f t) ^ n) := by
  induction n with
  | zero =>
    simpa only [pow_zero] using hasPolyGrowth_const 1
  | succ n ih =>
    simpa only [pow_succ] using hasPolyGrowth_mul ih hf

private lemma hasPolyGrowth_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, HasPolyGrowth (f i)) :
    HasPolyGrowth (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using hasPolyGrowth_const 0
  | @insert i s hi ih =>
    have hf_i : HasPolyGrowth (f i) := hf i (Finset.mem_insert_self i s)
    have hf_s : HasPolyGrowth (fun t ↦ ∑ j ∈ s, f j t) :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using hasPolyGrowth_add hf_i hf_s

private lemma hasPolyGrowth_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    HasPolyGrowth (fun t ↦ Real.exp (-c * t)) := by
  refine ⟨1, 0, zero_le_one, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  have hexp_pos : 0 < Real.exp (-c * t) := Real.exp_pos _
  have hexp_le : Real.exp (-c * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  rw [abs_of_pos hexp_pos, pow_zero, mul_one]
  exact hexp_le

private lemma tendsto_pow_mul_exp_neg_mul_atTop (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ ↦ t ^ d * Real.exp (-c * t)) Filter.atTop (nhds 0) := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hcd_ne : c ^ d ≠ 0 := pow_ne_zero d hc_ne
  have hlin : Filter.Tendsto (fun t : ℝ ↦ c * t) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hc
  have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp hlin
  have hdiv := hcomp.div_const (c ^ d)
  rw [zero_div] at hdiv
  refine hdiv.congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [mul_pow, show -(c * t) = -c * t by ring]
  field_simp [hcd_ne]

private lemma tendsto_mul_exp_neg_mul_atTop {f : ℝ → ℝ} (hf : HasPolyGrowth f)
    {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun t ↦ f t * Real.exp (-c * t)) Filter.atTop (nhds 0) := by
  rcases hf with ⟨C, d, hC, hf'⟩
  have hdom : Filter.Tendsto (fun t : ℝ ↦ C * (t ^ d * Real.exp (-c * t)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_mul_exp_neg_mul_atTop d hc).const_mul C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hf'] with t hft
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    |f t| * Real.exp (-c * t) ≤ (C * t ^ d) * Real.exp (-c * t) :=
      mul_le_mul_of_nonneg_right hft (le_of_lt (Real.exp_pos _))
    _ = C * (t ^ d * Real.exp (-c * t)) := by ring

private def momentMPoly (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ w ∈ Finset.range (k + 1), coeffQM p thetaS thetaM k w * t ^ w

private def momentMExp (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ w ∈ Finset.range k, coeffPM p thetaS thetaM k w * t ^ w * Real.exp (-tau p * t)

private lemma momentM_eq_poly_add_exp (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    (k : ℕ) (t : ℝ) :
    momentM p thetaS thetaM k t =
      momentMPoly p thetaS thetaM k t + momentMExp p thetaS thetaM k t :=
  rfl

private lemma momentMPoly_one (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (t : ℝ) :
    momentMPoly p thetaS thetaM 1 t = coeffQM p thetaS thetaM 1 0 + mu p * t := by
  rw [momentMPoly, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, mul_one, pow_one, coeffQM_diag]

private lemma momentMExp_one (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (t : ℝ) :
    momentMExp p thetaS thetaM 1 t = coeffPM p thetaS thetaM 1 0 * Real.exp (-tau p * t) := by
  rw [momentMExp, Finset.sum_range_one]
  simp only [pow_zero, mul_one]

private lemma hasPolyGrowth_momentMPoly (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) :
    HasPolyGrowth (momentMPoly p thetaS thetaM k) :=
  hasPolyGrowth_sum (Finset.range (k + 1)) _ fun w _ ↦
    hasPolyGrowth_mul (hasPolyGrowth_const _) (hasPolyGrowth_pow hasPolyGrowth_id w)

private lemma hasPolyGrowth_momentM (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) :
    HasPolyGrowth (momentM p thetaS thetaM k) := by
  have hexp : HasPolyGrowth (momentMExp p thetaS thetaM k) :=
    hasPolyGrowth_sum (Finset.range k) _ fun w _ ↦
      hasPolyGrowth_mul
        (hasPolyGrowth_mul (hasPolyGrowth_const _) (hasPolyGrowth_pow hasPolyGrowth_id w))
        (hasPolyGrowth_exp_neg_mul (tau_pos p))
  exact hasPolyGrowth_add (hasPolyGrowth_momentMPoly p thetaS thetaM k) hexp

private lemma tendsto_momentMExp_mul_atTop (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    (k : ℕ) {g : ℝ → ℝ} (hg : HasPolyGrowth g) :
    Filter.Tendsto (fun t ↦ momentMExp p thetaS thetaM k t * g t) Filter.atTop (nhds 0) := by
  have hfactor : ∀ t : ℝ,
      momentMExp p thetaS thetaM k t * g t =
        ((∑ w ∈ Finset.range k, coeffPM p thetaS thetaM k w * t ^ w) * g t) *
          Real.exp (-tau p * t) := by
    intro t
    rw [momentMExp, ← Finset.sum_mul]
    ring
  simp_rw [hfactor]
  have hpoly : HasPolyGrowth
      (fun t ↦ (∑ w ∈ Finset.range k, coeffPM p thetaS thetaM k w * t ^ w) * g t) :=
    hasPolyGrowth_mul
      (hasPolyGrowth_sum (Finset.range k) _ fun w _ ↦
        hasPolyGrowth_mul (hasPolyGrowth_const _) (hasPolyGrowth_pow hasPolyGrowth_id w))
      hg
  exact tendsto_mul_exp_neg_mul_atTop hpoly (tau_pos p)

private lemma poly_central_inner_eq (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    {a k : ℕ} (hk : k ≤ a) (t : ℝ) :
    momentMPoly p thetaS thetaM k t * (momentMPoly p thetaS thetaM 1 t) ^ (a - k) =
      ∑ b ∈ Finset.range (a + 1),
        (∑ w ∈ Finset.Icc (b - k) (min b (a - k)),
          centralPolyFactor p thetaS thetaM a k w (b - w)) * t ^ b := by
  rw [momentMPoly_one, add_comm (coeffQM p thetaS thetaM 1 0), add_pow, momentMPoly,
    Finset.sum_mul]
  have hprod :
      (∑ r ∈ Finset.range (k + 1),
          coeffQM p thetaS thetaM k r * t ^ r *
            ∑ w ∈ Finset.range (a - k + 1),
              (mu p * t) ^ w * (coeffQM p thetaS thetaM 1 0) ^ (a - k - w) *
                (Nat.choose (a - k) w : ℝ)) =
      ∑ x ∈ (Finset.range (a - k + 1)) ×ˢ (Finset.range (k + 1)),
        centralPolyFactor p thetaS thetaM a k x.1 x.2 * t ^ (x.1 + x.2) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [centralPolyFactor_apply, mul_pow, pow_add]
    ring
  rw [hprod]
  symm
  conv_lhs =>
    arg 2
    ext b
    rw [Finset.sum_mul]
  rw [← Finset.sum_sigma
    (f := fun u : Σ _ : ℕ, ℕ ↦ centralPolyFactor p thetaS thetaM a k u.2 (u.1 - u.2) * t ^ u.1)]
  refine Finset.sum_bij
    (fun (u : Σ _ : ℕ, ℕ) _ ↦ (u.2, u.1 - u.2))
    ?_ ?_ ?_ ?_
  · intro u hu
    rcases Finset.mem_sigma.mp hu with ⟨_, hw⟩
    rcases Finset.mem_Icc.mp hw with ⟨hw_lo, hw_hi⟩
    have hw_b : u.2 ≤ u.1 := le_trans hw_hi (min_le_left _ _)
    have hw_ak : u.2 ≤ a - k := le_trans hw_hi (min_le_right _ _)
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hw_ak),
      Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
    omega
  · intro u₁ hu₁ u₂ hu₂ heq
    rcases Finset.mem_sigma.mp hu₁ with ⟨_, hw₁⟩
    rcases Finset.mem_sigma.mp hu₂ with ⟨_, hw₂⟩
    have hw1_b : u₁.2 ≤ u₁.1 := le_trans (Finset.mem_Icc.mp hw₁).2 (min_le_left _ _)
    have hw2_b : u₂.2 ≤ u₂.1 := le_trans (Finset.mem_Icc.mp hw₂).2 (min_le_left _ _)
    have h2 : u₁.2 = u₂.2 := congrArg Prod.fst heq
    have h1 : u₁.1 = u₂.1 := by
      have hsub := congrArg Prod.snd heq
      dsimp only at hsub
      omega
    cases u₁; cases u₂; simp only at h1 h2; subst h1; subst h2; rfl
  · intro x hx
    rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
    have hx1' : x.1 ≤ a - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx1)
    have hx2' : x.2 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx2)
    refine ⟨⟨x.1 + x.2, x.1⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      change x.1 + x.2 ∈ Finset.range (a + 1) ∧
        x.1 ∈ Finset.Icc (x.1 + x.2 - k) (min (x.1 + x.2) (a - k))
      exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨by omega, le_min (by omega) hx1'⟩⟩
    · simp
  · intro u hu
    rcases Finset.mem_sigma.mp hu with ⟨_, hw⟩
    have hw_b : u.2 ≤ u.1 := le_trans (Finset.mem_Icc.mp hw).2 (min_le_left _ _)
    rw [Nat.add_sub_of_le hw_b]

private lemma poly_central_sum_eq (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    (a : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range (a + 1),
      (Nat.choose a k : ℝ) * momentMPoly p thetaS thetaM k t *
        (momentMPoly p thetaS thetaM 1 t) ^ (a - k) * (-1 : ℝ) ^ (a - k) =
    ∑ b ∈ Finset.range (a + 1), centralPolyCoeff p thetaS thetaM a b * t ^ b := by
  have hterm : ∀ k ∈ Finset.range (a + 1),
      (Nat.choose a k : ℝ) * momentMPoly p thetaS thetaM k t *
        (momentMPoly p thetaS thetaM 1 t) ^ (a - k) * (-1 : ℝ) ^ (a - k) =
      ∑ b ∈ Finset.range (a + 1),
        ((Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) *
          ∑ w ∈ Finset.Icc (b - k) (min b (a - k)),
            centralPolyFactor p thetaS thetaM a k w (b - w)) * t ^ b := by
    intro k hk
    have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc
      (Nat.choose a k : ℝ) * momentMPoly p thetaS thetaM k t *
          (momentMPoly p thetaS thetaM 1 t) ^ (a - k) * (-1 : ℝ) ^ (a - k)
        = ((Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k)) *
            (momentMPoly p thetaS thetaM k t * (momentMPoly p thetaS thetaM 1 t) ^ (a - k)) := by
          ring
      _ = ((Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k)) *
            ∑ b ∈ Finset.range (a + 1),
              (∑ w ∈ Finset.Icc (b - k) (min b (a - k)),
                centralPolyFactor p thetaS thetaM a k w (b - w)) * t ^ b := by
          rw [poly_central_inner_eq p thetaS thetaM hka t]
      _ = ∑ b ∈ Finset.range (a + 1),
            ((Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) *
              ∑ w ∈ Finset.Icc (b - k) (min b (a - k)),
                centralPolyFactor p thetaS thetaM a k w (b - w)) * t ^ b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [centralPolyCoeff_apply, Finset.sum_mul]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t ↦ ∑ i ∈ s, f i t) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h0 := (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    rwa [add_zero] at h0

/-- Exponential decay `\lim_{t \to \infty} \mathcal{E}_a(t) = 0` of the non-polynomial
remainder in `C_a(t)` (`\eqref{eq_CaFull}`, line 1218). -/
theorem tendsto_centralExpRemainder_atTop (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a : ℕ) :
    Filter.Tendsto (centralExpRemainder p thetaS thetaM a) Filter.atTop (nhds 0) := by
  have hrew : ∀ t : ℝ,
      centralExpRemainder p thetaS thetaM a t =
        ∑ k ∈ Finset.range (a + 1),
          ((Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) * momentMPoly p thetaS thetaM k t *
              (∑ j ∈ Finset.range (a - k),
                (momentMPoly p thetaS thetaM 1 t) ^ j *
                  (momentMExp p thetaS thetaM 1 t) ^ (a - k - j) *
                  (Nat.choose (a - k) j : ℝ)) +
            momentMExp p thetaS thetaM k t *
              ((Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) *
                (momentM p thetaS thetaM 1 t) ^ (a - k))) := by
    intro t
    rw [centralExpRemainder_apply, centralMoment_apply, ← poly_central_sum_eq,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow :
        (momentM p thetaS thetaM 1 t) ^ (a - k) =
          (momentMPoly p thetaS thetaM 1 t) ^ (a - k) +
            ∑ j ∈ Finset.range (a - k),
              (momentMPoly p thetaS thetaM 1 t) ^ j *
                (momentMExp p thetaS thetaM 1 t) ^ (a - k - j) *
                (Nat.choose (a - k) j : ℝ) := by
      rw [momentM_eq_poly_add_exp, add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero,
        mul_one, Nat.choose_self, Nat.cast_one]
      ring
    calc
      (Nat.choose a k : ℝ) * momentM p thetaS thetaM k t *
          (momentM p thetaS thetaM 1 t) ^ (a - k) * (-1 : ℝ) ^ (a - k) -
        (Nat.choose a k : ℝ) * momentMPoly p thetaS thetaM k t *
          (momentMPoly p thetaS thetaM 1 t) ^ (a - k) * (-1 : ℝ) ^ (a - k)
        = (Nat.choose a k : ℝ) * momentMPoly p thetaS thetaM k t *
            ((momentM p thetaS thetaM 1 t) ^ (a - k) -
              (momentMPoly p thetaS thetaM 1 t) ^ (a - k)) * (-1 : ℝ) ^ (a - k) +
          (Nat.choose a k : ℝ) * momentMExp p thetaS thetaM k t *
            (momentM p thetaS thetaM 1 t) ^ (a - k) * (-1 : ℝ) ^ (a - k) := by
          rw [momentM_eq_poly_add_exp p thetaS thetaM k t]
          ring
      _ = _ := by
          rw [hpow]
          ring
  rw [funext hrew]
  refine tendsto_finset_sum_zero (Finset.range (a + 1)) _ fun k _ ↦ ?_
  rw [show (0 : ℝ) = 0 + 0 by ring]
  refine Filter.Tendsto.add ?_ ?_
  · simp_rw [Finset.mul_sum]
    refine tendsto_finset_sum_zero (Finset.range (a - k)) _ fun j hj ↦ ?_
    have hj_lt : j < a - k := Finset.mem_range.mp hj
    have hexp_sub : a - k - j = (a - k - j - 1) + 1 := by omega
    have hterm_eq : ∀ t : ℝ,
        (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) * momentMPoly p thetaS thetaM k t *
            ((momentMPoly p thetaS thetaM 1 t) ^ j *
              (momentMExp p thetaS thetaM 1 t) ^ (a - k - j) *
              (Nat.choose (a - k) j : ℝ)) =
          ((Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) * momentMPoly p thetaS thetaM k t *
              (momentMPoly p thetaS thetaM 1 t) ^ j * (Nat.choose (a - k) j : ℝ) *
              (coeffPM p thetaS thetaM 1 0) ^ (a - k - j - 1) *
              coeffPM p thetaS thetaM 1 0 *
              (Real.exp (-tau p * t)) ^ (a - k - j - 1)) *
            Real.exp (-tau p * t) := by
      intro t
      rw [momentMExp_one, mul_pow]
      conv_lhs =>
        rw [hexp_sub, pow_succ (coeffPM p thetaS thetaM 1 0),
          pow_succ (Real.exp (-tau p * t))]
      ring
    simp_rw [hterm_eq]
    have hpoly_part : HasPolyGrowth fun t : ℝ ↦
        (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) * momentMPoly p thetaS thetaM k t *
          (momentMPoly p thetaS thetaM 1 t) ^ j * (Nat.choose (a - k) j : ℝ) *
          (coeffPM p thetaS thetaM 1 0) ^ (a - k - j - 1) *
          coeffPM p thetaS thetaM 1 0 *
          (Real.exp (-tau p * t)) ^ (a - k - j - 1) :=
      hasPolyGrowth_mul
        (hasPolyGrowth_mul
          (hasPolyGrowth_mul
            (hasPolyGrowth_mul
              (hasPolyGrowth_mul
                (hasPolyGrowth_mul (hasPolyGrowth_const _)
                  (hasPolyGrowth_momentMPoly p thetaS thetaM k))
                (hasPolyGrowth_pow (hasPolyGrowth_momentMPoly p thetaS thetaM 1) j))
              (hasPolyGrowth_const _))
            (hasPolyGrowth_const _))
          (hasPolyGrowth_const _))
        (hasPolyGrowth_pow (hasPolyGrowth_exp_neg_mul (tau_pos p)) _)
    exact tendsto_mul_exp_neg_mul_atTop hpoly_part (tau_pos p)
  · refine tendsto_momentMExp_mul_atTop p thetaS thetaM k ?_
    exact hasPolyGrowth_mul (hasPolyGrowth_const _)
      (hasPolyGrowth_pow (hasPolyGrowth_momentM p thetaS thetaM 1) (a - k))

/-! ## Section 3: Leading and Subleading Central Moment Coefficients -/

private lemma alternating_sum_choose_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (-1 : ℝ) ^ (n - k) = 0 := by
  have h := add_pow (1 : ℝ) (-1 : ℝ) n
  rw [add_neg_cancel, zero_pow (by omega)] at h
  symm
  convert h using 2 with k _
  rw [one_pow, one_mul, mul_comm]

/-- Vanishing of the `t^a` leading coefficient `C_a[t^a] = 0` for all `a ≥ 1`
(`\eqref{eq_Cta}`, lines 571 & 1235). -/
theorem centralPolyCoeff_top_eq_zero (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    {a : ℕ} (ha : 1 ≤ a) :
    centralPolyCoeff p thetaS thetaM a a = 0 := by
  rw [centralPolyCoeff_apply]
  have hterm : ∀ k ∈ Finset.range (a + 1),
      (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) *
          ∑ w ∈ Finset.Icc (a - k) (min a (a - k)),
            centralPolyFactor p thetaS thetaM a k w (a - w) =
        (mu p) ^ a * ((Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k)) := by
    intro k hk
    have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmin : min a (a - k) = a - k := min_eq_right (Nat.sub_le a k)
    have hsub1 : a - (a - k) = k := Nat.sub_sub_self hka
    rw [hmin, Finset.Icc_self, Finset.sum_singleton, centralPolyFactor_apply, Nat.choose_self,
      Nat.cast_one, Nat.sub_self, pow_zero, one_mul, one_mul, hsub1, coeffQM_diag]
    calc
      (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) * ((mu p) ^ k * (mu p) ^ (a - k))
        = ((mu p) ^ k * (mu p) ^ (a - k)) * ((Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k)) := by
          ring
      _ = (mu p) ^ a * ((Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k)) := by
          rw [← pow_add, Nat.add_sub_of_le hka]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, alternating_sum_choose_eq_zero ha, mul_zero]

private lemma alternating_sum_choose_mul_sub_eq_zero {a : ℕ} (ha : 2 ≤ a) :
    ∑ k ∈ Finset.range (a + 1),
      (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) * ((a - k : ℕ) : ℝ) = 0 := by
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
  have ha1 : a - 1 + 1 = a := Nat.sub_add_cancel (by omega)
  have hterm : ∀ k ∈ Finset.range a,
      (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) * ((a - k : ℕ) : ℝ) =
        -(a : ℝ) * ((Nat.choose (a - 1) k : ℝ) * (-1 : ℝ) ^ (a - 1 - k)) := by
    intro k hk
    have hka : k < a := Finset.mem_range.mp hk
    have hsub : a - 1 - k + 1 = a - k := by omega
    have hch : Nat.choose a k * (a - k) = a * Nat.choose (a - 1) k := by
      have h := Nat.add_one_mul_choose_eq (a - 1) (a - 1 - k)
      rw [ha1, hsub, Nat.choose_symm (by omega : k ≤ a),
        Nat.choose_symm (by omega : k ≤ a - 1)] at h
      exact h.symm
    have hch_real : (Nat.choose a k : ℝ) * ((a - k : ℕ) : ℝ) =
        (a : ℝ) * (Nat.choose (a - 1) k : ℝ) := by
      exact_mod_cast hch
    have hpow : (-1 : ℝ) ^ (a - k) = -(-1 : ℝ) ^ (a - 1 - k) := by
      rw [← hsub, pow_succ]
      ring
    calc
      (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) * ((a - k : ℕ) : ℝ)
        = ((Nat.choose a k : ℝ) * ((a - k : ℕ) : ℝ)) * (-1 : ℝ) ^ (a - k) := by ring
      _ = ((a : ℝ) * (Nat.choose (a - 1) k : ℝ)) * (-(-1 : ℝ) ^ (a - 1 - k)) := by
          rw [hch_real, hpow]
      _ = -(a : ℝ) * ((Nat.choose (a - 1) k : ℝ) * (-1 : ℝ) ^ (a - 1 - k)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hzero := alternating_sum_choose_eq_zero (n := a - 1) (by omega)
  rw [ha1] at hzero
  rw [hzero, mul_zero]

private lemma alternating_sum_Icc_choose_mul_eq_zero {a : ℕ} (ha : 2 ≤ a) :
    ∑ k ∈ Finset.Icc 1 a, (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) * (k : ℝ) = 0 := by
  have ha1 : a - 1 + 1 = a := Nat.sub_add_cancel (by omega)
  have hbij :
      ∑ k ∈ Finset.Icc 1 a, (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) * (k : ℝ) =
        (a : ℝ) * ∑ j ∈ Finset.range a,
          (Nat.choose (a - 1) j : ℝ) * (-1 : ℝ) ^ (a - 1 - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have := Finset.mem_Icc.mp hk₁
        have := Finset.mem_Icc.mp hk₂
        omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
        Nat.add_sub_cancel j 1⟩)
      (fun k hk ↦ ?_)
    have hk_mem := Finset.mem_Icc.mp hk
    have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk_mem.1
    have hch : Nat.choose a k * k = a * Nat.choose (a - 1) (k - 1) := by
      have h := Nat.add_one_mul_choose_eq (a - 1) (k - 1)
      rw [ha1, hk_sub] at h
      exact h.symm
    have hch_real : (Nat.choose a k : ℝ) * (k : ℝ) =
        (a : ℝ) * (Nat.choose (a - 1) (k - 1) : ℝ) := by
      exact_mod_cast hch
    have hexp : a - k = a - 1 - (k - 1) := by omega
    rw [hexp]
    calc
      (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - 1 - (k - 1)) * (k : ℝ)
        = ((Nat.choose a k : ℝ) * (k : ℝ)) * (-1 : ℝ) ^ (a - 1 - (k - 1)) := by ring
      _ = (a : ℝ) * ((Nat.choose (a - 1) (k - 1) : ℝ) * (-1 : ℝ) ^ (a - 1 - (k - 1))) := by
          rw [hch_real]; ring
  have hzero := alternating_sum_choose_eq_zero (n := a - 1) (by omega)
  rw [ha1] at hzero
  rw [hbij, hzero, mul_zero]

private lemma alternating_sum_Icc_choose_mul_sub_one {a : ℕ} (ha : 2 ≤ a) :
    ∑ k ∈ Finset.Icc 1 a,
        (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) * ((k : ℝ) * ((k : ℝ) - 1)) =
      if a = 2 then 2 else 0 := by
  have hIcc : Finset.Icc 1 a = insert 1 (Finset.Icc 2 a) :=
    (Finset.insert_Icc_add_one_left_eq_Icc (by omega)).symm
  have hnot_mem : (1 : ℕ) ∉ Finset.Icc 2 a := by simp
  rw [hIcc, Finset.sum_insert hnot_mem]
  simp only [Nat.cast_one, sub_self, mul_zero, zero_add]
  have ha1 : a - 1 + 1 = a := Nat.sub_add_cancel (by omega)
  have ha2 : a - 2 + 1 = a - 1 := by omega
  have hbij :
      ∑ k ∈ Finset.Icc 2 a,
          (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) * ((k : ℝ) * ((k : ℝ) - 1)) =
        (a : ℝ) * ((a : ℝ) - 1) *
          ∑ j ∈ Finset.range (a - 1),
            (Nat.choose (a - 2) j : ℝ) * (-1 : ℝ) ^ (a - 2 - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun k _ ↦ k - 2)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have := Finset.mem_Icc.mp hk₁
        have := Finset.mem_Icc.mp hk₂
        omega)
      (fun j hj ↦ ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
        Nat.add_sub_cancel j 2⟩)
      (fun k hk ↦ ?_)
    have hk_mem := Finset.mem_Icc.mp hk
    have hk_sub1 : k - 1 + 1 = k := by omega
    have hk_sub2 : k - 2 + 1 = k - 1 := by omega
    have hch1 : Nat.choose a k * k = a * Nat.choose (a - 1) (k - 1) := by
      have h := Nat.add_one_mul_choose_eq (a - 1) (k - 1)
      rw [ha1, hk_sub1] at h
      exact h.symm
    have hch2 : Nat.choose (a - 1) (k - 1) * (k - 1) = (a - 1) * Nat.choose (a - 2) (k - 2) := by
      have h := Nat.add_one_mul_choose_eq (a - 2) (k - 2)
      rw [ha2, hk_sub2] at h
      exact h.symm
    have hch_nat : Nat.choose a k * (k * (k - 1)) = a * (a - 1) * Nat.choose (a - 2) (k - 2) := by
      calc
        Nat.choose a k * (k * (k - 1)) = (Nat.choose a k * k) * (k - 1) := by ring
        _ = a * (Nat.choose (a - 1) (k - 1) * (k - 1)) := by rw [hch1]; ring
        _ = a * (a - 1) * Nat.choose (a - 2) (k - 2) := by rw [hch2]; ring
    have ha_cast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub (m := 1) (n := a) (by omega), Nat.cast_one]
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (m := 1) (n := k) (by omega), Nat.cast_one]
    have hch_real : (Nat.choose a k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) =
        (a : ℝ) * ((a : ℝ) - 1) * (Nat.choose (a - 2) (k - 2) : ℝ) := by
      rw [← ha_cast, ← hk_cast]
      exact_mod_cast hch_nat
    have hexp : a - k = a - 2 - (k - 2) := by omega
    rw [hexp]
    calc
      (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - 2 - (k - 2)) * ((k : ℝ) * ((k : ℝ) - 1))
        = ((Nat.choose a k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1))) *
            (-1 : ℝ) ^ (a - 2 - (k - 2)) := by ring
      _ = (a : ℝ) * ((a : ℝ) - 1) *
            ((Nat.choose (a - 2) (k - 2) : ℝ) * (-1 : ℝ) ^ (a - 2 - (k - 2))) := by
          rw [hch_real]; ring
  rw [hbij]
  split_ifs with ha_eq
  · subst ha_eq
    norm_num
  · have hzero := alternating_sum_choose_eq_zero (n := a - 2) (by omega)
    rw [ha2] at hzero
    rw [hzero, mul_zero]

private lemma centralPolyCoeff_subdiag_inner (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    {a k : ℕ} (ha : 2 ≤ a) (hk : k ≤ a) :
    ∑ w ∈ Finset.Icc ((a - 1) - k) (min (a - 1) (a - k)),
        centralPolyFactor p thetaS thetaM a k w ((a - 1) - w) =
      ((a - k : ℕ) : ℝ) * coeffQM p thetaS thetaM 1 0 * (mu p) ^ (a - 1) +
        if 1 ≤ k then coeffQM p thetaS thetaM k (k - 1) * (mu p) ^ (a - k) else 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    have hmin : min (a - 1) (a - 0) = a - 1 := min_eq_left (by omega)
    have ha1 : a - (a - 1) = 1 := by omega
    have hch : Nat.choose a (a - 1) = a := by
      rw [← Nat.choose_symm (by omega), ha1, Nat.choose_one_right]
    rw [Nat.sub_zero, hmin, Finset.Icc_self, Finset.sum_singleton, centralPolyFactor_apply,
      Nat.sub_zero, hch, ha1, pow_one, Nat.sub_self, coeffQM_zero]
    simp
  · by_cases hka : k = a
    · subst hka
      have hmin : min (k - 1) (k - k) = 0 := by omega
      have hsub0 : k - 1 - k = 0 := by omega
      rw [hsub0, hmin, Finset.Icc_self, Finset.sum_singleton, centralPolyFactor_apply,
        Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, one_mul,
        one_mul, Nat.sub_zero, pow_zero, mul_one, ite_eq_left_iff.mpr (fun _ ↦ by omega)]
      ring
    · have hk_ge1 : 1 ≤ k := by omega
      have hk_lt : k < a := by omega
      have hmin : min (a - 1) (a - k) = a - k := min_eq_right (by omega)
      have hlo : a - 1 - k = a - k - 1 := by omega
      have hIcc : Finset.Icc (a - 1 - k) (min (a - 1) (a - k)) =
          insert (a - k - 1) {a - k} := by
        rw [hmin, hlo, ← Finset.insert_Icc_add_one_left_eq_Icc (by omega),
          Nat.sub_add_cancel (by omega), Finset.Icc_self]
      have hnot_mem : a - k - 1 ∉ ({a - k} : Finset ℕ) := by
        simp only [Finset.mem_singleton]
        omega
      rw [hIcc, Finset.sum_insert hnot_mem, Finset.sum_singleton,
        ite_eq_left_iff.mpr (fun _ ↦ by omega)]
      have h1_sub1 : a - k - (a - k - 1) = 1 := by omega
      have h1_sub2 : a - 1 - (a - k - 1) = k := by omega
      have h1_ch : Nat.choose (a - k) (a - k - 1) = a - k := by
        rw [← Nat.choose_symm (by omega), h1_sub1, Nat.choose_one_right]
      have h1_pow : (mu p) ^ k * (mu p) ^ (a - k - 1) = (mu p) ^ (a - 1) := by
        rw [← pow_add]
        congr 1
        omega
      have ht1 : centralPolyFactor p thetaS thetaM a k (a - k - 1) (a - 1 - (a - k - 1)) =
          ((a - k : ℕ) : ℝ) * coeffQM p thetaS thetaM 1 0 * (mu p) ^ (a - 1) := by
        rw [centralPolyFactor_apply, h1_ch, h1_sub1, pow_one, h1_sub2, coeffQM_diag]
        calc
          ((a - k : ℕ) : ℝ) * coeffQM p thetaS thetaM 1 0 * (mu p) ^ k * (mu p) ^ (a - k - 1)
            = ((a - k : ℕ) : ℝ) * coeffQM p thetaS thetaM 1 0 *
                ((mu p) ^ k * (mu p) ^ (a - k - 1)) := by ring
          _ = ((a - k : ℕ) : ℝ) * coeffQM p thetaS thetaM 1 0 * (mu p) ^ (a - 1) := by
              rw [h1_pow]
      have h2_sub : a - 1 - (a - k) = k - 1 := by omega
      have ht2 : centralPolyFactor p thetaS thetaM a k (a - k) (a - 1 - (a - k)) =
          coeffQM p thetaS thetaM k (k - 1) * (mu p) ^ (a - k) := by
        rw [centralPolyFactor_apply, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero,
          one_mul, one_mul, h2_sub]
      rw [ht1, ht2]

/-- Closed form `C_a[t^{a-1}] = \delta_{a,2} C_2[t^1]` for the subleading central-moment
coefficient for all `a ≥ 2` (`\eqref{eq_Cta-1_general}`, `\eqref{eq_Cta-1}`,
`\eqref{eq_Cta-1_sup}`, lines 576, 580, 1259). -/
theorem centralPolyCoeff_subdiag (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    {a : ℕ} (ha : 2 ≤ a) :
    centralPolyCoeff p thetaS thetaM a (a - 1) = if a = 2 then varSlope p else 0 := by
  rw [centralPolyCoeff_apply]
  have hsplit :
      ∑ k ∈ Finset.range (a + 1),
          (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) *
            ∑ w ∈ Finset.Icc (a - 1 - k) (min (a - 1) (a - k)),
              centralPolyFactor p thetaS thetaM a k w (a - 1 - w) =
        (∑ k ∈ Finset.range (a + 1),
            (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) * ((a - k : ℕ) : ℝ)) *
          coeffQM p thetaS thetaM 1 0 * (mu p) ^ (a - 1) +
        ∑ k ∈ Finset.Icc 1 a,
          (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) *
            coeffQM p thetaS thetaM k (k - 1) * (mu p) ^ (a - k) := by
    have hterm : ∀ k ∈ Finset.range (a + 1),
        (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) *
            ∑ w ∈ Finset.Icc (a - 1 - k) (min (a - 1) (a - k)),
              centralPolyFactor p thetaS thetaM a k w (a - 1 - w) =
          (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) * ((a - k : ℕ) : ℝ) *
            coeffQM p thetaS thetaM 1 0 * (mu p) ^ (a - 1) +
          if 1 ≤ k then
            (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) *
              coeffQM p thetaS thetaM k (k - 1) * (mu p) ^ (a - k)
          else 0 := by
      intro k hk
      have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [centralPolyCoeff_subdiag_inner p thetaS thetaM ha hka]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    congr 1
    rw [Finset.sum_range_succ', ite_eq_right_iff.mpr (fun _ ↦ by omega), add_zero]
    have hIcc : Finset.Icc 1 a = (Finset.range a).image (· + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hk1, hka⟩
        exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hja, rfl⟩
        omega
    rw [hIcc, Finset.sum_image (fun x _ y _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  rw [hsplit, alternating_sum_choose_mul_sub_eq_zero ha, zero_mul, zero_mul, zero_add]
  set cLin : ℝ := thetaS 1 / tau p + (coeffMM p / tau p + coeffMS p - mu p / tau p)
  have hsub_term : ∀ k ∈ Finset.Icc 1 a,
      (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) *
          coeffQM p thetaS thetaM k (k - 1) * (mu p) ^ (a - k) =
        cLin * (mu p) ^ (a - 1) *
          ((Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) * (k : ℝ)) +
        (varSlope p / 2) * (mu p) ^ (a - 2) *
          ((Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) * ((k : ℝ) * ((k : ℝ) - 1))) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hka⟩
    rw [coeffQM_subdiag_of_one_le p thetaS thetaM hk1]
    have hpow1 : (mu p) ^ (k - 1) * (mu p) ^ (a - k) = (mu p) ^ (a - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hquad :
        (if k ≤ 1 then 0 else
          (k : ℝ) * ((k : ℝ) - 1) * (mu p) ^ (k - 2) *
            (mu p / 2 +
              (coeffSM p / tau p) * (coeffMM p / tau p + coeffMS p - mu p / tau p))) *
          (mu p) ^ (a - k) =
        (varSlope p / 2) * (mu p) ^ (a - 2) * ((k : ℝ) * ((k : ℝ) - 1)) := by
      split_ifs with hk_le1
      · have hk_eq : k = 1 := by omega
        subst hk_eq
        simp
      · have hk2 : 2 ≤ k := by omega
        have hpow2 : (mu p) ^ (k - 2) * (mu p) ^ (a - k) = (mu p) ^ (a - 2) := by
          rw [← pow_add]
          congr 1
          omega
        rw [varSlope_def]
        calc
          (k : ℝ) * ((k : ℝ) - 1) * (mu p) ^ (k - 2) *
              (mu p / 2 +
                (coeffSM p / tau p) * (coeffMM p / tau p + coeffMS p - mu p / tau p)) *
              (mu p) ^ (a - k)
            = ((mu p + 2 * coeffSM p / tau p *
                  (coeffMM p / tau p + coeffMS p - mu p / tau p)) / 2) *
                ((mu p) ^ (k - 2) * (mu p) ^ (a - k)) * ((k : ℝ) * ((k : ℝ) - 1)) := by
              ring
          _ = ((mu p + 2 * coeffSM p / tau p *
                  (coeffMM p / tau p + coeffMS p - mu p / tau p)) / 2) *
                (mu p) ^ (a - 2) * ((k : ℝ) * ((k : ℝ) - 1)) := by
              rw [hpow2]
    calc
      (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) *
          (((k : ℝ) / tau p) * (mu p) ^ (k - 1) * thetaS 1 +
            (k : ℝ) * (mu p) ^ (k - 1) * (coeffMM p / tau p + coeffMS p - mu p / tau p) +
            if k ≤ 1 then 0 else
              (k : ℝ) * ((k : ℝ) - 1) * (mu p) ^ (k - 2) *
                (mu p / 2 +
                  (coeffSM p / tau p) * (coeffMM p / tau p + coeffMS p - mu p / tau p))) *
          (mu p) ^ (a - k)
        = (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) * (k : ℝ) *
            (thetaS 1 / tau p + (coeffMM p / tau p + coeffMS p - mu p / tau p)) *
            ((mu p) ^ (k - 1) * (mu p) ^ (a - k)) +
          (Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) *
            ((if k ≤ 1 then 0 else
              (k : ℝ) * ((k : ℝ) - 1) * (mu p) ^ (k - 2) *
                (mu p / 2 +
                  (coeffSM p / tau p) * (coeffMM p / tau p + coeffMS p - mu p / tau p))) *
              (mu p) ^ (a - k)) := by ring
      _ = cLin * (mu p) ^ (a - 1) *
            ((Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) * (k : ℝ)) +
          (varSlope p / 2) * (mu p) ^ (a - 2) *
            ((Nat.choose a k : ℝ) * (-1 : ℝ) ^ (a - k) * ((k : ℝ) * ((k : ℝ) - 1))) := by
          rw [hpow1, hquad]
          dsimp only [cLin]
          ring
  rw [Finset.sum_congr rfl hsub_term, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, alternating_sum_Icc_choose_mul_eq_zero ha, mul_zero, zero_add,
    alternating_sum_Icc_choose_mul_sub_one ha]
  split_ifs with ha_eq
  · subst ha_eq
    simp
  · simp

/-- Vanishing of the subleading coefficient `C_a[t^{a-1}] = 0` for all `a ≥ 3`
(`\eqref{eq_Cta-1_general}`, line 576). -/
theorem centralPolyCoeff_subdiag_of_three_le (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    {a : ℕ} (ha : 3 ≤ a) :
    centralPolyCoeff p thetaS thetaM a (a - 1) = 0 := by
  rw [centralPolyCoeff_subdiag p thetaS thetaM (by omega),
    ite_eq_right_iff.mpr (fun _ ↦ by omega)]

/-- Linear variance growth coefficient `C_2[t^1] = \mathrm{varSlope}(p)` (`\eqref{eq_Cta-1}`,
line 580). -/
theorem centralPolyCoeff_two_one (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) :
    centralPolyCoeff p thetaS thetaM 2 1 = varSlope p := by
  simpa using centralPolyCoeff_subdiag p thetaS thetaM (le_refl 2)

/-! ## Section 4: Linear Variance/Third-Moment Growth and Vanishing Long-Time Skewness -/

/-- Linear asymptotic growth `\lim_{t \to \infty} C_2(t) / t = C_2[t^1]` of the mutation-count
variance (Section V, line 585). -/
theorem tendsto_centralMoment_two_div_id_atTop (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) :
    Filter.Tendsto (fun t ↦ centralMoment p thetaS thetaM 2 t / t)
      Filter.atTop (nhds (varSlope p)) := by
  have hrem : Filter.Tendsto
      (fun t ↦ (centralPolyCoeff p thetaS thetaM 2 0 +
        centralExpRemainder p thetaS thetaM 2 t) / t)
      Filter.atTop (nhds 0) :=
    ((tendsto_const_nhds (x := centralPolyCoeff p thetaS thetaM 2 0)).add
      (tendsto_centralExpRemainder_atTop p thetaS thetaM 2)).div_atTop Filter.tendsto_id
  have hlim := (tendsto_const_nhds (x := varSlope p)).add hrem
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  have ht_ne : t ≠ 0 := ne_of_gt ht
  rw [centralMoment_eq_poly_add_expRemainder p thetaS thetaM 2 t,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    centralPolyCoeff_top_eq_zero p thetaS thetaM (by omega : 1 ≤ 2),
    centralPolyCoeff_two_one]
  simp only [pow_zero, mul_one, pow_one, zero_mul, add_zero]
  field_simp [ht_ne]
  ring

/-- Linear asymptotic growth `\lim_{t \to \infty} C_3(t) / t = C_3[t^1]` of the third central
moment (Section V, line 585). -/
theorem tendsto_centralMoment_three_div_id_atTop (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) :
    Filter.Tendsto (fun t ↦ centralMoment p thetaS thetaM 3 t / t)
      Filter.atTop (nhds (centralPolyCoeff p thetaS thetaM 3 1)) := by
  have hrem : Filter.Tendsto
      (fun t ↦ (centralPolyCoeff p thetaS thetaM 3 0 +
        centralExpRemainder p thetaS thetaM 3 t) / t)
      Filter.atTop (nhds 0) :=
    ((tendsto_const_nhds (x := centralPolyCoeff p thetaS thetaM 3 0)).add
      (tendsto_centralExpRemainder_atTop p thetaS thetaM 3)).div_atTop Filter.tendsto_id
  have hlim := (tendsto_const_nhds (x := centralPolyCoeff p thetaS thetaM 3 1)).add hrem
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  have ht_ne : t ≠ 0 := ne_of_gt ht
  rw [centralMoment_eq_poly_add_expRemainder p thetaS thetaM 3 t,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    centralPolyCoeff_top_eq_zero p thetaS thetaM (by omega : 1 ≤ 3),
    centralPolyCoeff_subdiag_of_three_le p thetaS thetaM (le_refl 3)]
  simp only [pow_zero, mul_one, pow_one, zero_mul, add_zero]
  field_simp [ht_ne]
  ring

/-- Skewness `\mathrm{Skew}(t) = C_3(t) / C_2(t)^{3/2}` of the mutation-count distribution
(`\eqref{eq_skew_limit}`, line 589). -/
@[expose] def skewness (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (t : ℝ) : ℝ :=
  centralMoment p thetaS thetaM 3 t /
    (centralMoment p thetaS thetaM 2 t) ^ ((3 : ℝ) / 2)

theorem skewness_def (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (t : ℝ) :
    skewness p thetaS thetaM t =
      centralMoment p thetaS thetaM 3 t /
        (centralMoment p thetaS thetaM 2 t) ^ ((3 : ℝ) / 2) :=
  rfl

@[grind =]
theorem skewness_apply (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (t : ℝ) :
    skewness p thetaS thetaM t =
      centralMoment p thetaS thetaM 3 t /
        (centralMoment p thetaS thetaM 2 t) ^ ((3 : ℝ) / 2) :=
  rfl

/-- Vanishing long-time skewness `\lim_{t \to \infty} \mathrm{Skew}(t) = 0` whenever
`C_2[t^1] > 0` (`\eqref{eq_skew_limit}`, line 589). -/
theorem tendsto_skewness_atTop (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    (hvar : 0 < varSlope p) :
    Filter.Tendsto (skewness p thetaS thetaM) Filter.atTop (nhds 0) := by
  have hc2_div := tendsto_centralMoment_two_div_id_atTop p thetaS thetaM
  have hc3_div := tendsto_centralMoment_three_div_id_atTop p thetaS thetaM
  have hc2_atTop : Filter.Tendsto (fun t ↦ centralMoment p thetaS thetaM 2 t)
      Filter.atTop Filter.atTop := by
    refine (hc2_div.pos_mul_atTop hvar Filter.tendsto_id).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have ht_ne : t ≠ 0 := ne_of_gt ht
    dsimp only [id_eq]
    field_simp [ht_ne]
  have hsqrt_atTop : Filter.Tendsto (fun t ↦ Real.sqrt (centralMoment p thetaS thetaM 2 t))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨t₀, ht₀⟩ := Filter.tendsto_atTop_atTop.mp hc2_atTop ((max B 0) ^ 2)
      refine ⟨t₀, fun t ht ↦ ?_⟩
      have h1 : max B 0 ≤ Real.sqrt (centralMoment p thetaS thetaM 2 t) := by
        rw [← Real.sqrt_sq (le_max_right B 0)]
        exact Real.sqrt_le_sqrt (ht₀ t ht)
      exact le_trans (le_max_left B 0) h1
  have hratio : Filter.Tendsto
      (fun t ↦ (centralMoment p thetaS thetaM 3 t / t) /
        (centralMoment p thetaS thetaM 2 t / t))
      Filter.atTop (nhds (centralPolyCoeff p thetaS thetaM 3 1 / varSlope p)) :=
    hc3_div.div hc2_div (ne_of_gt hvar)
  have hprod := hratio.mul ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt_atTop)
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [hc2_atTop.eventually_gt_atTop (0 : ℝ),
    Filter.eventually_gt_atTop (0 : ℝ)] with t hc2_pos ht_pos
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have hc2_ne : centralMoment p thetaS thetaM 2 t ≠ 0 := ne_of_gt hc2_pos
  have hsqrt_ne : Real.sqrt (centralMoment p thetaS thetaM 2 t) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hc2_pos)
  rw [skewness_apply]
  have hpow : (centralMoment p thetaS thetaM 2 t) ^ ((3 : ℝ) / 2) =
      centralMoment p thetaS thetaM 2 t * Real.sqrt (centralMoment p thetaS thetaM 2 t) := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add hc2_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hpow]
  field_simp [ht_ne, hc2_ne, hsqrt_ne]

/-! ## Section 5: Inversion of `(\mathcal{M}_k, \mathcal{S}_k)` and `L`-to-`H` Mutation Ratio -/

/-- Reconstructed high-affinity `k`-th mutation moment `\mathcal{H}_k(t)` obtained by inverting
the `(\mathcal{M}_k, \mathcal{S}_k)` linear transformation (Section VI, line 642; Appendix D,
line 993). -/
@[expose] def reconstructH (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (momentS p thetaS thetaM k t -
      (ssZB p * p.betaL / steadyStateH p) * momentM p thetaS thetaM k t) /
    (p.rB * ssZB p * p.betaH / (1 - steadyStateH p) - ssZB p * p.betaL / steadyStateH p)

/-- Reconstructed low-affinity `k`-th mutation moment `\mathcal{L}_k(t)` obtained by inverting
the `(\mathcal{M}_k, \mathcal{S}_k)` linear transformation (Section VI, line 642; Appendix D,
line 994). -/
@[expose] def reconstructL (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (-momentS p thetaS thetaM k t +
      (p.rB * ssZB p * p.betaH / (1 - steadyStateH p)) * momentM p thetaS thetaM k t) /
    (p.rB * ssZB p * p.betaH / (1 - steadyStateH p) - ssZB p * p.betaL / steadyStateH p)

theorem reconstructH_def (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    reconstructH p thetaS thetaM k t =
      (momentS p thetaS thetaM k t -
          (ssZB p * p.betaL / steadyStateH p) * momentM p thetaS thetaM k t) /
        (p.rB * ssZB p * p.betaH / (1 - steadyStateH p) - ssZB p * p.betaL / steadyStateH p) :=
  rfl

theorem reconstructL_def (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    reconstructL p thetaS thetaM k t =
      (-momentS p thetaS thetaM k t +
          (p.rB * ssZB p * p.betaH / (1 - steadyStateH p)) * momentM p thetaS thetaM k t) /
        (p.rB * ssZB p * p.betaH / (1 - steadyStateH p) - ssZB p * p.betaL / steadyStateH p) :=
  rfl

@[grind =]
theorem reconstructH_apply (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    reconstructH p thetaS thetaM k t =
      (momentS p thetaS thetaM k t -
          (ssZB p * p.betaL / steadyStateH p) * momentM p thetaS thetaM k t) /
        (p.rB * ssZB p * p.betaH / (1 - steadyStateH p) - ssZB p * p.betaL / steadyStateH p) :=
  rfl

@[grind =]
theorem reconstructL_apply (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    reconstructL p thetaS thetaM k t =
      (-momentS p thetaS thetaM k t +
          (p.rB * ssZB p * p.betaH / (1 - steadyStateH p)) * momentM p thetaS thetaM k t) /
        (p.rB * ssZB p * p.betaH / (1 - steadyStateH p) - ssZB p * p.betaL / steadyStateH p) :=
  rfl

private lemma reconstruct_denom_eq (p : SelectionParams) :
    p.rB * ssZB p * p.betaH / (1 - steadyStateH p) - ssZB p * p.betaL / steadyStateH p =
      ssZB p * (1 + p.rB * ssG p) * (p.betaH - p.betaL * ssG p) / ssG p := by
  have hrB := p.rB_pos
  have hg := ssG_pos p
  have hrB_ne : p.rB ≠ 0 := ne_of_gt hrB
  have hg_ne : ssG p ≠ 0 := ne_of_gt hg
  have h1 : 1 + p.rB * ssG p ≠ 0 := by positivity
  have h1mh : 1 - steadyStateH p = p.rB * ssG p / (1 + p.rB * ssG p) := by
    rw [steadyStateH_def, ← ssG_def]
    field_simp
    ring
  rw [h1mh, steadyStateH_def, ← ssG_def]
  field_simp

private lemma reconstruct_denom_ne_zero (p : SelectionParams) (hsel : 1 < p.rB * p.rD) :
    p.rB * ssZB p * p.betaH / (1 - steadyStateH p) - ssZB p * p.betaL / steadyStateH p ≠ 0 := by
  rw [reconstruct_denom_eq]
  have hz := ssZB_pos p
  have hrB := p.rB_pos
  have hg := ssG_pos p
  have hdiff := betaH_sub_betaL_mul_ssG_pos p hsel
  positivity

/-- Exact inversion property: `(reconstructH, reconstructL)` maps back to `(momentM, momentS)`
under the `(\mathcal{M}_k, \mathcal{S}_k)` linear transformation when `1 < r_B r_D`
(Appendix D, lines 993–994). -/
theorem reconstruct_momentTotal_and_momentAux (p : SelectionParams) (hsel : 1 < p.rB * p.rD)
    (thetaS thetaM : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    momentTotal (fun j ↦ reconstructH p thetaS thetaM j t)
        (fun j ↦ reconstructL p thetaS thetaM j t) k = momentM p thetaS thetaM k t ∧
      momentAux p (fun j ↦ reconstructH p thetaS thetaM j t)
        (fun j ↦ reconstructL p thetaS thetaM j t) k = momentS p thetaS thetaM k t := by
  set aH : ℝ := p.rB * ssZB p * p.betaH / (1 - steadyStateH p)
  set aL : ℝ := ssZB p * p.betaL / steadyStateH p
  have hden : aH - aL ≠ 0 := reconstruct_denom_ne_zero p hsel
  refine ⟨?_, ?_⟩
  · rw [momentTotal_def, reconstructH_apply, reconstructL_apply]
    change (momentS p thetaS thetaM k t - aL * momentM p thetaS thetaM k t) / (aH - aL) +
        (-momentS p thetaS thetaM k t + aH * momentM p thetaS thetaM k t) / (aH - aL) =
      momentM p thetaS thetaM k t
    field_simp [hden]
    ring
  · rw [momentAux_def, reconstructH_apply, reconstructL_apply]
    change aH * ((momentS p thetaS thetaM k t - aL * momentM p thetaS thetaM k t) / (aH - aL)) +
        aL * ((-momentS p thetaS thetaM k t + aH * momentM p thetaS thetaM k t) / (aH - aL)) =
      momentS p thetaS thetaM k t
    field_simp [hden]
    ring

/-- Uniqueness of reconstructed moments: any `(H, L)` whose `(momentTotal, momentAux)` equals
`(momentM, momentS)` coincides with `(reconstructH, reconstructL)` when `1 < r_B r_D`. -/
theorem reconstructH_reconstructL_eq_of_moments (p : SelectionParams) (hsel : 1 < p.rB * p.rD)
    (thetaS thetaM : ℕ → ℝ) (H L : ℕ → ℝ) (k : ℕ) (t : ℝ)
    (hM : momentTotal H L k = momentM p thetaS thetaM k t)
    (hS : momentAux p H L k = momentS p thetaS thetaM k t) :
    reconstructH p thetaS thetaM k t = H k ∧ reconstructL p thetaS thetaM k t = L k := by
  set aH : ℝ := p.rB * ssZB p * p.betaH / (1 - steadyStateH p)
  set aL : ℝ := ssZB p * p.betaL / steadyStateH p
  have hden : aH - aL ≠ 0 := reconstruct_denom_ne_zero p hsel
  refine ⟨?_, ?_⟩
  · rw [reconstructH_apply, ← hM, ← hS, momentTotal_def, momentAux_def]
    change (aH * H k + aL * L k - aL * (H k + L k)) / (aH - aL) = H k
    field_simp [hden]
    ring
  · rw [reconstructL_apply, ← hM, ← hS, momentTotal_def, momentAux_def]
    change (-(aH * H k + aL * L k) + aH * (H k + L k)) / (aH - aL) = L k
    field_simp [hden]
    ring

private lemma tendsto_momentS_one_div_id_atTop (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) :
    Filter.Tendsto (fun t ↦ momentS p thetaS thetaM 1 t / t)
      Filter.atTop (nhds (tau p * mu p)) := by
  have hconst : Filter.Tendsto (fun t ↦ coeffQS p thetaS thetaM 1 0 / t) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := coeffQS p thetaS thetaM 1 0)).div_atTop Filter.tendsto_id
  have hlim := (tendsto_const_nhds (x := tau p * mu p)).add hconst
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  have ht_ne : t ≠ 0 := ne_of_gt ht
  rw [momentS_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, mul_one,
    pow_one, coeffQS_diag]
  field_simp [ht_ne]
  ring

private lemma tendsto_momentM_one_div_id_atTop (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) :
    Filter.Tendsto (fun t ↦ momentM p thetaS thetaM 1 t / t)
      Filter.atTop (nhds (mu p)) := by
  have hrem : Filter.Tendsto
      (fun t ↦ (coeffQM p thetaS thetaM 1 0 +
        coeffPM p thetaS thetaM 1 0 * Real.exp (-tau p * t)) / t)
      Filter.atTop (nhds 0) := by
    have hexp : Filter.Tendsto
        (fun t ↦ coeffPM p thetaS thetaM 1 0 * Real.exp (-tau p * t)) Filter.atTop (nhds 0) := by
      have h0 := (tendsto_pow_mul_exp_neg_mul_atTop 0 (tau_pos p)).const_mul
        (coeffPM p thetaS thetaM 1 0)
      simp only [pow_zero, one_mul, mul_zero] at h0
      exact h0
    exact ((tendsto_const_nhds (x := coeffQM p thetaS thetaM 1 0)).add hexp).div_atTop
      Filter.tendsto_id
  have hlim := (tendsto_const_nhds (x := mu p)).add hrem
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  have ht_ne : t ≠ 0 := ne_of_gt ht
  rw [momentM_apply, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one]
  simp only [pow_zero, mul_one, pow_one, coeffQM_diag]
  field_simp [ht_ne]
  ring

/-- Convergence `\lim_{t \to \infty} \mathcal{L}_1(t) / \mathcal{H}_1(t) = r_B g` of the ratio
of low-affinity to high-affinity mean mutation counts under non-neutral selection `1 < r_B r_D`
(Section VI, line 642). -/
theorem tendsto_reconstructL_div_reconstructH_one_atTop (p : SelectionParams)
    (hsel : 1 < p.rB * p.rD) (thetaS thetaM : ℕ → ℝ) :
    Filter.Tendsto
      (fun t ↦ reconstructL p thetaS thetaM 1 t / reconstructH p thetaS thetaM 1 t)
      Filter.atTop (nhds (p.rB * ssG p)) := by
  set aH : ℝ := p.rB * ssZB p * p.betaH / (1 - steadyStateH p)
  set aL : ℝ := ssZB p * p.betaL / steadyStateH p
  have hrB := p.rB_pos
  have hg := ssG_pos p
  have hz := ssZB_pos p
  have hdiff := betaH_sub_betaL_mul_ssG_pos p hsel
  have hmu := mu_pos p hsel
  have hrB_ne : p.rB ≠ 0 := ne_of_gt hrB
  have hg_ne : ssG p ≠ 0 := ne_of_gt hg
  have h1 : 1 + p.rB * ssG p ≠ 0 := by positivity
  have h1mh : 1 - steadyStateH p = p.rB * ssG p / (1 + p.rB * ssG p) := by
    rw [steadyStateH_def, ← ssG_def]
    field_simp
    ring
  have haH_eq : aH = ssZB p * p.betaH * (1 + p.rB * ssG p) / ssG p := by
    dsimp only [aH]
    rw [h1mh]
    field_simp
  have haL_eq : aL = ssZB p * p.betaL * (1 + p.rB * ssG p) := by
    dsimp only [aL]
    rw [steadyStateH_def, ← ssG_def]
    field_simp
  have hnum_diff : aH - tau p = ssZB p * p.rB * (p.betaH - p.betaL * ssG p) := by
    rw [haH_eq, tau_def]
    field_simp
    ring
  have hden_diff : tau p - aL = ssZB p * (p.betaH - p.betaL * ssG p) / ssG p := by
    rw [haL_eq, tau_def]
    field_simp
    ring
  have hden_lim_pos : 0 < (tau p - aL) * mu p := by
    rw [hden_diff]
    positivity
  have hS_div := tendsto_momentS_one_div_id_atTop p thetaS thetaM
  have hM_div := tendsto_momentM_one_div_id_atTop p thetaS thetaM
  have hnum_lim : Filter.Tendsto
      (fun t ↦ -(momentS p thetaS thetaM 1 t / t) + aH * (momentM p thetaS thetaM 1 t / t))
      Filter.atTop (nhds ((aH - tau p) * mu p)) := by
    have h := hS_div.neg.add (hM_div.const_mul aH)
    rw [show -(tau p * mu p) + aH * mu p = (aH - tau p) * mu p by ring] at h
    exact h
  have hden_lim : Filter.Tendsto
      (fun t ↦ momentS p thetaS thetaM 1 t / t - aL * (momentM p thetaS thetaM 1 t / t))
      Filter.atTop (nhds ((tau p - aL) * mu p)) := by
    have h := hS_div.sub (hM_div.const_mul aL)
    rw [show tau p * mu p - aL * mu p = (tau p - aL) * mu p by ring] at h
    exact h
  have hquot := hnum_lim.div hden_lim (ne_of_gt hden_lim_pos)
  have hval : ((aH - tau p) * mu p) / ((tau p - aL) * mu p) = p.rB * ssG p := by
    rw [hnum_diff, hden_diff]
    have hmu_ne : mu p ≠ 0 := ne_of_gt hmu
    have hz_ne : ssZB p ≠ 0 := ne_of_gt hz
    have hdiff_ne : p.betaH - p.betaL * ssG p ≠ 0 := ne_of_gt hdiff
    field_simp [hmu_ne, hz_ne, hdiff_ne, hg_ne]
  rw [hval] at hquot
  refine hquot.congr' ?_
  have hD_ne : aH - aL ≠ 0 := reconstruct_denom_ne_zero p hsel
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  have ht_ne : t ≠ 0 := ne_of_gt ht
  rw [reconstructL_apply, reconstructH_apply]
  change (-(momentS p thetaS thetaM 1 t / t) + aH * (momentM p thetaS thetaM 1 t / t)) /
      (momentS p thetaS thetaM 1 t / t - aL * (momentM p thetaS thetaM 1 t / t)) =
    ((-momentS p thetaS thetaM 1 t + aH * momentM p thetaS thetaM 1 t) / (aH - aL)) /
      ((momentS p thetaS thetaM 1 t - aL * momentM p thetaS thetaM 1 t) / (aH - aL))
  rw [div_div_div_cancel_right₀ hD_ne]
  field_simp [ht_ne]

end

end

end Papers.arxiv_2312_05785
