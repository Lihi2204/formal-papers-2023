module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Elisa Calzola, Giacomo
   Dimarco, "A data-driven kinetic model for opinion dynamics with social network contacts",
   arXiv:2307.00906 (v1), https://arxiv.org/abs/2307.00906, DOI:
   https://doi.org/10.1017/S0956792524000068. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2307_00906.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Prospect-Theory Value Function and Inflection Asymmetry

Analytical characterization of the prospect-theory value function $\Psi_\delta(s)$ in Section 2 of
Giacomo Albi, Elisa Calzola, and Giacomo Dimarco, *"A data-driven kinetic model for opinion
dynamics with social network contacts"*, `arXiv:2307.00906v1` (*Eur. J. Appl. Math.* 36 (2025),
264–290), proved under standard Lean axioms.

## Main results

* `Papers.«arxiv-2307.00906».valueFun_denom_pos`, `valueFun_one`, `valueFun_neg_of_lt_one`,
  `valueFun_pos_of_one_lt`, `strictMonoOn_valueFun`: positivity, sign, and strict monotonicity.
* `Papers.«arxiv-2307.00906».hasDerivAt_valueFun`, `deriv_valueFun`, `deriv_valueFun_pos`,
  `tendsto_valueFun_nhdsGT_zero`, `tendsto_valueFun_atTop`, `tendsto_deriv_valueFun_nhdsGT_zero`,
  `tendsto_deriv_rescaledValueFun_nhds_zero`: derivatives and asymptotic limits.
* `Papers.«arxiv-2307.00906».valueFun_strict_bounds`, `valueFun_bounds`,
  `valueFun_loss_aversion_asymmetry`: two-sided bounds and Kahneman–Tversky loss aversion.
* `Papers.«arxiv-2307.00906».existsUnique_inflectionPoint_valueFun`,
  `existsUnique_inflectionPoint_Ioo`, `exists_deriv_valueFun_reversal`,
  `deriv_valueFun_counterexample`: unique inflection point $\bar s \in (0, 1)$, convexity/concavity
  splitting, repaired derivative asymmetry for $0 < \Delta s \le 1 - \bar s$, and reversal
  counterexamples as $\Delta s \to 1^-$.

## Source correspondence

* Section 2 (`\label{know5}`): `\label{k1}`, `\label{eq:p1}`, `\label{eq:pr2}`, `\label{eq:vf}`,
  `\label{eq:psibounds}`, `\label{k1eps}`, `\label{eq:vfeps}`, and vanishing derivative at
  $\epsilon \to 0$ on line 223.
-/

public section

namespace Papers.arxiv_2307_00906

open Filter Set Topology

private noncomputable def psiMobius (μ E : ℝ) : ℝ :=
  -μ * (E - 1) / ((1 - μ) * E + 1 + μ)

private lemma psiMobius_denom_pos {μ E : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hE : 0 ≤ E) :
    0 < (1 - μ) * E + 1 + μ := by nlinarith

private lemma psiMobius_strictAnti {μ E₁ E₂ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hE₁ : 0 ≤ E₁) (hlt : E₁ < E₂) : psiMobius μ E₂ < psiMobius μ E₁ := by
  have hd₁ : 0 < (1 - μ) * E₁ + 1 + μ := psiMobius_denom_pos hμ0 hμ1 hE₁
  have hd₂ : 0 < (1 - μ) * E₂ + 1 + μ := psiMobius_denom_pos hμ0 hμ1 (hE₁.trans hlt.le)
  have hsub : psiMobius μ E₂ - psiMobius μ E₁ =
      -2 * μ * (E₂ - E₁) / (((1 - μ) * E₂ + 1 + μ) * ((1 - μ) * E₁ + 1 + μ)) := by
    change -μ * (E₂ - 1) / ((1 - μ) * E₂ + 1 + μ) -
      -μ * (E₁ - 1) / ((1 - μ) * E₁ + 1 + μ) = _
    rw [div_sub_div _ _ hd₂.ne' hd₁.ne']; congr 1; ring
  have hneg : psiMobius μ E₂ - psiMobius μ E₁ < 0 := by
    rw [hsub]; exact div_neg_of_neg_of_pos (by nlinarith) (mul_pos hd₂ hd₁)
  linarith

private lemma psiMobius_partial_fraction {μ E : ℝ} (hμ1 : μ ≠ 1)
    (hd : (1 - μ) * E + 1 + μ ≠ 0) :
    psiMobius μ E = -μ / (1 - μ) + 2 * μ / ((1 - μ) * ((1 - μ) * E + 1 + μ)) := by
  have h1m : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ1.symm
  change -μ * (E - 1) / ((1 - μ) * E + 1 + μ) = _
  rw [div_add_div _ _ h1m (mul_ne_zero h1m hd),
    div_eq_div_iff hd (mul_ne_zero h1m (mul_ne_zero h1m hd))]; ring

private lemma hasDerivAt_psiMobius {μ E : ℝ} (hd : (1 - μ) * E + 1 + μ ≠ 0) :
    HasDerivAt (psiMobius μ) (-2 * μ / ((1 - μ) * E + 1 + μ) ^ 2) E := by
  have hnum : HasDerivAt (fun x ↦ -μ * (x - 1)) (-μ) E := by
    simpa using ((hasDerivAt_id E).sub_const 1).const_mul (-μ)
  have hden : HasDerivAt (fun x ↦ (1 - μ) * x + 1 + μ) (1 - μ) E := by
    simpa [add_assoc] using (((hasDerivAt_id E).const_mul (1 - μ)).add_const 1).add_const μ
  change HasDerivAt (fun x ↦ -μ * (x - 1) / ((1 - μ) * x + 1 + μ)) _ E
  refine (hnum.div hden hd).congr_deriv ?_
  rw [div_eq_div_iff (pow_ne_zero 2 hd) (pow_ne_zero 2 hd)]; ring

private lemma valueFun_eq_psiMobius (μ δ s : ℝ) :
    valueFun μ δ s = psiMobius μ (Real.exp ((s ^ (-δ) - 1) / δ)) := by rw [valueFun_def]; rfl

private lemma rescaledValueFun_eq_psiMobius (ε μ δ s : ℝ) :
    rescaledValueFun ε μ δ s = psiMobius μ (Real.exp (ε * (s ^ (-δ) - 1) / δ)) := by
  rw [rescaledValueFun_def]; rfl

/-- The denominator of the prospect-theory value function $\Psi_\delta(s)$ is strictly positive for
all $\mu \in (0, 1)$, ensuring $\Psi_\delta$ is well-defined and finite everywhere. -/
theorem valueFun_denom_pos {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (δ s : ℝ) :
    0 < (1 - μ) * Real.exp ((s ^ (-δ) - 1) / δ) + 1 + μ := by
  nlinarith [Real.exp_pos ((s ^ (-δ) - 1) / δ)]

/-- At the satisfaction reference point $s = 1$, the value function $\Psi_\delta(1)$ vanishes. -/
@[simp]
theorem valueFun_one (μ δ : ℝ) : valueFun μ δ 1 = 0 := by rw [valueFun_def]; simp

/-- Below the reference point ($0 < s < 1$), the value function $\Psi_\delta(s)$ is strictly
negative, modeling net contact acquisition. -/
theorem valueFun_neg_of_lt_one {μ δ s : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ)
    (hs0 : 0 < s) (hs1 : s < 1) : valueFun μ δ s < 0 := by
  rw [← valueFun_one μ δ, valueFun_eq_psiMobius, valueFun_eq_psiMobius]
  refine psiMobius_strictAnti hμ0 hμ1 (Real.exp_pos _).le ?_
  simp only [Real.one_rpow, sub_self, zero_div, Real.exp_zero, Real.one_lt_exp_iff]
  exact div_pos (by linarith [Real.one_lt_rpow_of_pos_of_lt_one_of_neg hs0 hs1 (neg_neg_of_pos hδ)])
    hδ

/-- Above the reference point ($s > 1$), the value function $\Psi_\delta(s)$ is strictly
positive. -/
theorem valueFun_pos_of_one_lt {μ δ s : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ)
    (hs1 : 1 < s) : 0 < valueFun μ δ s := by
  rw [← valueFun_one μ δ, valueFun_eq_psiMobius, valueFun_eq_psiMobius]
  refine psiMobius_strictAnti hμ0 hμ1 (Real.exp_pos _).le ?_
  simp only [Real.one_rpow, sub_self, zero_div, Real.exp_zero, Real.exp_lt_one_iff]
  have hlt := Real.rpow_lt_one_of_one_lt_of_neg hs1 (neg_neg_of_pos hδ)
  exact div_neg_of_neg_of_pos (by linarith) hδ

/-- The prospect-theory value function $\Psi_\delta$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_valueFun {μ δ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ) :
    StrictMonoOn (valueFun μ δ) (Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [valueFun_eq_psiMobius, valueFun_eq_psiMobius]
  refine psiMobius_strictAnti hμ0 hμ1 (Real.exp_pos _).le (Real.exp_lt_exp.mpr ?_)
  exact div_lt_div_of_pos_right
    (by linarith [Real.rpow_lt_rpow_of_neg hs₁ hlt (neg_neg_of_pos hδ)]) hδ

private lemma hasDerivAt_psiArg {δ s : ℝ} (hδ : δ ≠ 0) (hs : 0 < s) :
    HasDerivAt (fun x ↦ (x ^ (-δ) - 1) / δ) (-(s ^ (-δ - 1))) s := by
  refine (((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).sub_const 1).div_const δ).congr_deriv ?_
  field_simp

/-- Pointwise derivative formula for $\Psi_\delta(s)$ on $(0, \infty)$. -/
theorem hasDerivAt_valueFun {μ δ s : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ) (hs : 0 < s) :
    HasDerivAt (valueFun μ δ)
      (2 * μ * Real.exp ((s ^ (-δ) - 1) / δ) * s ^ (-δ - 1) /
        ((1 - μ) * Real.exp ((s ^ (-δ) - 1) / δ) + 1 + μ) ^ 2) s := by
  have heq : valueFun μ δ = (psiMobius μ ∘ fun x ↦ Real.exp ((x ^ (-δ) - 1) / δ)) := by
    ext x; exact valueFun_eq_psiMobius μ δ x
  rw [heq]
  exact ((hasDerivAt_psiMobius (valueFun_denom_pos hμ0 hμ1 δ s).ne').comp s
    (hasDerivAt_psiArg hδ.ne' hs).exp).congr_deriv (by ring)

/-- Explicit first derivative of $\Psi_\delta(s)$ on $(0, \infty)$. -/
theorem deriv_valueFun {μ δ s : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ) (hs : 0 < s) :
    deriv (valueFun μ δ) s =
      2 * μ * Real.exp ((s ^ (-δ) - 1) / δ) * s ^ (-δ - 1) /
        ((1 - μ) * Real.exp ((s ^ (-δ) - 1) / δ) + 1 + μ) ^ 2 := by
  exact (hasDerivAt_valueFun hμ0 hμ1 hδ hs).deriv

/-- The derivative $\Psi_\delta'(s)$ is strictly positive on $(0, \infty)$. -/
theorem deriv_valueFun_pos {μ δ s : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ) (hs : 0 < s) :
    0 < deriv (valueFun μ δ) s := by
  rw [deriv_valueFun hμ0 hμ1 hδ hs]
  have hd := valueFun_denom_pos hμ0 hμ1 δ s
  have hpow : 0 < s ^ (-δ - 1) := Real.rpow_pos_of_pos hs _
  positivity

/-- Vanishing individual growth rate $\lim_{\epsilon \to 0} \partial_s \Psi_\delta^\epsilon(s) = 0$
for every $s > 0$, motivating the collision-frequency rescaling $\alpha = 1/(\kappa \epsilon)$. -/
theorem tendsto_deriv_rescaledValueFun_nhds_zero {μ δ s : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hδ : δ ≠ 0) (hs : 0 < s) :
    Tendsto (fun ε ↦ deriv (rescaledValueFun ε μ δ) s) (𝓝 0) (𝓝 0) := by
  have hderiv : ∀ ε : ℝ, deriv (rescaledValueFun ε μ δ) s =
      2 * μ * ε * Real.exp (ε * (s ^ (-δ) - 1) / δ) * s ^ (-δ - 1) /
        ((1 - μ) * Real.exp (ε * (s ^ (-δ) - 1) / δ) + 1 + μ) ^ 2 := by
    intro ε
    have heq : rescaledValueFun ε μ δ =
        psiMobius μ ∘ fun x ↦ Real.exp (ε * (x ^ (-δ) - 1) / δ) := by
      ext x; exact rescaledValueFun_eq_psiMobius ε μ δ x
    have harg : HasDerivAt (fun x ↦ ε * (x ^ (-δ) - 1) / δ) (ε * -(s ^ (-δ - 1))) s := by
      have h1 := ((Real.hasDerivAt_rpow_const (p := -δ) (Or.inl hs.ne')).sub_const 1).const_mul ε
      refine (h1.div_const δ).congr_deriv ?_
      field_simp
    have hden_pos : 0 < (1 - μ) * Real.exp (ε * (s ^ (-δ) - 1) / δ) + 1 + μ := by
      nlinarith [Real.exp_pos (ε * (s ^ (-δ) - 1) / δ)]
    rw [heq]
    exact (((hasDerivAt_psiMobius hden_pos.ne').comp s harg.exp).congr_deriv (by ring)).deriv
  simp_rw [hderiv]
  have hexp : Continuous (fun ε : ℝ ↦ Real.exp (ε * (s ^ (-δ) - 1) / δ)) := by fun_prop
  have hden_cont : Continuous (fun ε : ℝ ↦
      ((1 - μ) * Real.exp (ε * (s ^ (-δ) - 1) / δ) + 1 + μ) ^ 2) := by fun_prop
  have hnum_cont : Continuous (fun ε : ℝ ↦
      2 * μ * ε * Real.exp (ε * (s ^ (-δ) - 1) / δ) * s ^ (-δ - 1)) := by fun_prop
  have hdiv : Continuous (fun ε : ℝ ↦
      2 * μ * ε * Real.exp (ε * (s ^ (-δ) - 1) / δ) * s ^ (-δ - 1) /
        ((1 - μ) * Real.exp (ε * (s ^ (-δ) - 1) / δ) + 1 + μ) ^ 2) :=
    hnum_cont.div hden_cont fun ε ↦ pow_ne_zero 2 (by
      nlinarith [Real.exp_pos (ε * (s ^ (-δ) - 1) / δ)])
  have ht := hdiv.tendsto 0
  have h0 : 2 * μ * 0 * Real.exp (0 * (s ^ (-δ) - 1) / δ) * s ^ (-δ - 1) /
      ((1 - μ) * Real.exp (0 * (s ^ (-δ) - 1) / δ) + 1 + μ) ^ 2 = 0 := by norm_num
  rwa [h0] at ht

/-- Right-hand limit $\lim_{s \to 0^+} \Psi_\delta(s) = -\mu / (1 - \mu)$. -/
theorem tendsto_valueFun_nhdsGT_zero {μ δ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ) :
    Tendsto (valueFun μ δ) (𝓝[>] 0) (𝓝 (-μ / (1 - μ))) := by
  have hexp : Tendsto (fun s : ℝ ↦ Real.exp ((s ^ (-δ) - 1) / δ)) (𝓝[>] 0) atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_atTop_add_const_right (𝓝[>] (0 : ℝ)) (-1)
      (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hδ))).atTop_div_const hδ)
  have hden : Tendsto (fun s : ℝ ↦ (1 - μ) *
      ((1 - μ) * Real.exp ((s ^ (-δ) - 1) / δ) + 1 + μ)) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun s : ℝ ↦ (1 - μ) * Real.exp ((s ^ (-δ) - 1) / δ) + (1 + μ))
        (𝓝[>] 0) atTop :=
      tendsto_atTop_add_const_right (𝓝[>] (0 : ℝ)) (1 + μ) (hexp.const_mul_atTop (by linarith))
    simpa [add_assoc] using h1.const_mul_atTop (by linarith : 0 < 1 - μ)
  have hlim : Tendsto (fun s : ℝ ↦ -μ / (1 - μ) + 2 * μ /
      ((1 - μ) * ((1 - μ) * Real.exp ((s ^ (-δ) - 1) / δ) + 1 + μ)))
      (𝓝[>] 0) (𝓝 (-μ / (1 - μ))) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden))
  refine hlim.congr fun s ↦ ?_
  rw [valueFun_eq_psiMobius]
  exact (psiMobius_partial_fraction hμ1.ne (valueFun_denom_pos hμ0 hμ1 δ s).ne').symm

/-- Asymptotic limit
$\lim_{s \to +\infty} \Psi_\delta(s) = \mathrm{valueFunUpperBound}\;\mu\;\delta$. -/
theorem tendsto_valueFun_atTop {μ δ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ) :
    Tendsto (valueFun μ δ) atTop (𝓝 (valueFunUpperBound μ δ)) := by
  rw [valueFunUpperBound_def]
  have hsub : Tendsto (fun s : ℝ ↦ s ^ (-δ) - 1) atTop (𝓝 (0 - 1)) :=
    (tendsto_rpow_neg_atTop hδ).sub tendsto_const_nhds
  have harg : Tendsto (fun s : ℝ ↦ (s ^ (-δ) - 1) / δ) atTop (𝓝 (-1 / δ)) := by
    simpa [neg_div] using hsub.div_const δ
  have hexp : Tendsto (fun s : ℝ ↦ Real.exp ((s ^ (-δ) - 1) / δ)) atTop
      (𝓝 (Real.exp (-1 / δ))) := Real.continuous_exp.continuousAt.tendsto.comp harg
  exact ((tendsto_const_nhds.mul (hexp.sub tendsto_const_nhds)).div
    (((tendsto_const_nhds.mul hexp).add tendsto_const_nhds).add tendsto_const_nhds)
    (psiMobius_denom_pos hμ0 hμ1 (Real.exp_pos _).le).ne').congr fun s ↦ (valueFun_def μ δ s).symm

/-- The slope $\Psi_\delta'(s)$ vanishes as $s \to 0^+$ due to exponential damping below the
inflection point. -/
theorem tendsto_deriv_valueFun_nhdsGT_zero {μ δ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ) :
    Tendsto (deriv (valueFun μ δ)) (𝓝[>] 0) (𝓝 0) := by
  let n : ℕ := ⌈1 + 1 / δ⌉₊
  let C : ℝ := 2 * μ * Real.exp (1 / δ) * δ ^ n / (1 - μ) ^ 2
  have hu : Tendsto (fun s : ℝ ↦ s ^ (-δ) / δ) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hδ)).atTop_div_const hδ
  have hmaj : Tendsto (fun s : ℝ ↦ C * ((s ^ (-δ) / δ) ^ n * Real.exp (-(s ^ (-δ) / δ))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hu)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (deriv_valueFun_pos hμ0 hμ1 hδ hs).le
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
    rw [deriv_valueFun hμ0 hμ1 hδ hs.1]
    have hy1 : 1 ≤ s ^ (-δ) :=
      (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hs.1 hs.2 (neg_neg_of_pos hδ)).le
    have hpow_eq : s ^ (-δ - 1) = (s ^ (-δ)) ^ (1 + 1 / δ) := by
      rw [← Real.rpow_mul hs.1.le]; congr 1; field_simp [hδ.ne']; ring
    have hpow_le : s ^ (-δ - 1) ≤ (s ^ (-δ)) ^ n := by
      rw [hpow_eq, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hy1 (Nat.le_ceil _)
    have h1m : 0 < 1 - μ := by linarith
    have hden_pos : 0 < (1 - μ) * Real.exp ((s ^ (-δ) - 1) / δ) := by positivity
    have hsq_ge : ((1 - μ) * Real.exp ((s ^ (-δ) - 1) / δ)) ^ 2 ≤
        ((1 - μ) * Real.exp ((s ^ (-δ) - 1) / δ) + 1 + μ) ^ 2 :=
      pow_le_pow_left₀ hden_pos.le (by linarith) 2
    have hdiv : 2 * μ * Real.exp ((s ^ (-δ) - 1) / δ) * s ^ (-δ - 1) /
        ((1 - μ) * Real.exp ((s ^ (-δ) - 1) / δ) + 1 + μ) ^ 2 ≤
        2 * μ * Real.exp ((s ^ (-δ) - 1) / δ) * (s ^ (-δ)) ^ n /
          ((1 - μ) * Real.exp ((s ^ (-δ) - 1) / δ)) ^ 2 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow_le (by positivity))
        (pow_pos hden_pos 2) hsq_ge
    refine hdiv.trans_eq ?_
    have hexp_split : Real.exp ((s ^ (-δ) - 1) / δ) =
        Real.exp (s ^ (-δ) / δ) * Real.exp (-(1 / δ)) := by rw [← Real.exp_add]; congr 1; ring
    dsimp only [C]; rw [hexp_split, div_pow, Real.exp_neg, Real.exp_neg]; field_simp

/-- Strict two-sided bounds
$-\mu / (1 - \mu) < \Psi_\delta(s) < \mathrm{valueFunUpperBound}\;\mu\;\delta$ for all $s > 0$. -/
theorem valueFun_strict_bounds {μ δ s : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ)
    (hs : 0 < s) : -μ / (1 - μ) < valueFun μ δ s ∧ valueFun μ δ s < valueFunUpperBound μ δ := by
  have hd := valueFun_denom_pos hμ0 hμ1 δ s
  refine ⟨?_, ?_⟩
  · rw [valueFun_eq_psiMobius, psiMobius_partial_fraction hμ1.ne hd.ne']
    have : 0 < 2 * μ / ((1 - μ) * ((1 - μ) * Real.exp ((s ^ (-δ) - 1) / δ) + 1 + μ)) :=
      div_pos (by linarith) (mul_pos (by linarith) hd)
    linarith
  · rw [valueFun_eq_psiMobius, valueFunUpperBound_def]
    refine psiMobius_strictAnti hμ0 hμ1 (Real.exp_pos _).le (Real.exp_lt_exp.mpr ?_)
    have hpow : 0 < s ^ (-δ) := Real.rpow_pos_of_pos hs _
    simpa [neg_div] using div_lt_div_of_pos_right (by linarith : -1 < s ^ (-δ) - 1) hδ

/-- Non-strict two-sided bounds on $\Psi_\delta(s)$ for $s > 0$. -/
theorem valueFun_bounds {μ δ s : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ) (hs : 0 < s) :
    -μ / (1 - μ) ≤ valueFun μ δ s ∧ valueFun μ δ s ≤ valueFunUpperBound μ δ := by
  have h := valueFun_strict_bounds hμ0 hμ1 hδ hs; exact ⟨h.1.le, h.2.le⟩

private lemma strictConvexOn_rpow_neg_Ioi {δ : ℝ} (hδ : 0 < δ) :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun s : ℝ ↦ s ^ (-δ)) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0)
    (fun s hs ↦ (Real.continuousAt_rpow_const s (-δ) (Or.inl hs.ne')).continuousWithinAt)
    fun s hs ↦ ?_
  rw [interior_Ioi] at hs
  have h1 : ∀ᶠ x in 𝓝 s, deriv (fun y : ℝ ↦ y ^ (-δ)) x = -δ * x ^ (-δ - 1) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).deriv
  have h2 : HasDerivAt (deriv (fun y : ℝ ↦ y ^ (-δ))) (-δ * ((-δ - 1) * s ^ (-δ - 1 - 1))) s :=
    ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul (-δ)).congr_of_eventuallyEq h1
  rw [Function.iterate_succ_apply', Function.iterate_one, h2.deriv]
  have hpow : 0 < s ^ (-δ - 1 - 1) := Real.rpow_pos_of_pos hs _
  have hcoeff : 0 < -δ * (-δ - 1) := by nlinarith
  nlinarith

/-- Strict Kahneman–Tversky loss-aversion asymmetry: for every $\mu \in (0, 1)$, $\delta > 0$,
and $\Delta s \in (0, 1)$, losses below the reference point outweigh symmetric gains above it via
$-\Psi_\delta(1 - \Delta s) > \Psi_\delta(1 + \Delta s)$. -/
theorem valueFun_loss_aversion_asymmetry {μ δ Δs : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hδ : 0 < δ) (hΔ0 : 0 < Δs) (hΔ1 : Δs < 1) :
    valueFun μ δ (1 + Δs) < -valueFun μ δ (1 - Δs) := by
  have hconv := (strictConvexOn_rpow_neg_Ioi hδ).2 (show 1 - Δs ∈ Ioi (0 : ℝ) by simp; linarith)
    (show 1 + Δs ∈ Ioi (0 : ℝ) by simp; linarith) (by linarith)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (1 - Δs) + (1 / 2 : ℝ) • (1 + Δs) = 1 := by simp [smul_eq_mul]; ring
  rw [hmid] at hconv; dsimp only at hconv; rw [Real.one_rpow] at hconv
  simp only [smul_eq_mul] at hconv
  let x : ℝ := -(((1 + Δs) ^ (-δ) - 1) / δ)
  have hx_pos : 0 < x := by
    have hlt := Real.rpow_lt_one_of_one_lt_of_neg (by linarith : 1 < 1 + Δs) (neg_neg_of_pos hδ)
    have hdiv : ((1 + Δs) ^ (-δ) - 1) / δ < 0 := div_neg_of_neg_of_pos (by linarith) hδ
    dsimp only [x]; linarith
  have hx_lt_u : x < ((1 - Δs) ^ (-δ) - 1) / δ := by
    dsimp only [x]; rw [← neg_div]; exact div_lt_div_of_pos_right (by linarith) hδ
  have hstep1 : valueFun μ δ (1 - Δs) < psiMobius μ (Real.exp x) := by
    rw [valueFun_eq_psiMobius]
    exact psiMobius_strictAnti hμ0 hμ1 (Real.exp_pos _).le (Real.exp_lt_exp.mpr hx_lt_u)
  have hstep2 : psiMobius μ (Real.exp (-x)) < -psiMobius μ (Real.exp x) := by
    let E : ℝ := Real.exp x
    have hE1 : 1 < E := Real.one_lt_exp_iff.mpr hx_pos
    have hd1 : 0 < (1 - μ) * E + 1 + μ := by nlinarith
    have hd2 : 0 < (1 + μ) * E + (1 - μ) := by nlinarith
    have hd3 : 0 < (1 - μ) * E⁻¹ + 1 + μ := by positivity
    have hdiff : -psiMobius μ E - psiMobius μ E⁻¹ =
        2 * μ ^ 2 * (E - 1) ^ 2 / (((1 - μ) * E + 1 + μ) * ((1 + μ) * E + (1 - μ))) := by
      change -(-μ * (E - 1) / ((1 - μ) * E + 1 + μ)) -
        (-μ * (E⁻¹ - 1) / ((1 - μ) * E⁻¹ + 1 + μ)) = _
      have hE_ne : E ≠ 0 := by linarith
      field_simp [hd1.ne', hd3.ne', hd2.ne']; ring
    have hpos : 0 < -psiMobius μ E - psiMobius μ E⁻¹ := by
      rw [hdiff]; have : 0 < (E - 1) ^ 2 := sq_pos_of_pos (by linarith); positivity
    change psiMobius μ (Real.exp (-x)) < -psiMobius μ E; rw [Real.exp_neg]; linarith
  have hval_plus : valueFun μ δ (1 + Δs) = psiMobius μ (Real.exp (-x)) := by
    rw [valueFun_eq_psiMobius]; dsimp only [x]; rw [neg_neg]
  linarith

/-- Endpoint $\Delta s = 1$ loss-aversion inequality:
$\Psi_\delta(2) < \mu / (1 - \mu) = -\lim_{s \to 0^+} \Psi_\delta(s)$. -/
theorem valueFun_two_lt_neg_limit_zero {μ δ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ) :
    valueFun μ δ 2 < μ / (1 - μ) := by
  have h1 := valueFun_loss_aversion_asymmetry (Δs := 1 / 2) hμ0 hμ1 hδ (by norm_num) (by norm_num)
  have h2 := valueFun_strict_bounds hμ0 hμ1 hδ (by norm_num : (0 : ℝ) < 2)
  have hbound : valueFunUpperBound μ δ ≤ μ / (1 - μ) := by
    rw [valueFunUpperBound_def]
    have hexp : 0 < Real.exp (-1 / δ) := Real.exp_pos _
    have hexp_lt : Real.exp (-1 / δ) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hδ)
    have hden : 0 < (1 - μ) * Real.exp (-1 / δ) + 1 + μ := psiMobius_denom_pos hμ0 hμ1 hexp.le
    rw [div_le_div_iff₀ hden (by linarith)]
    nlinarith [mul_pos hμ0 (by linarith : 0 < 1 - Real.exp (-1 / δ))]
  linarith [h2.2]

private noncomputable def inflectionAux (μ δ x : ℝ) : ℝ :=
  x * (((1 - μ) * Real.exp ((x - 1) / δ) - (1 + μ)) /
    ((1 - μ) * Real.exp ((x - 1) / δ) + (1 + μ))) - (δ + 1)

private lemma hasDerivAt_deriv_valueFun {μ δ s : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hδ : 0 < δ) (hs : 0 < s) :
    HasDerivAt (deriv (valueFun μ δ))
      (deriv (valueFun μ δ) s / s * inflectionAux μ δ (s ^ (-δ))) s := by
  let g : ℝ → ℝ := fun x ↦ 2 * μ * Real.exp ((x ^ (-δ) - 1) / δ) * x ^ (-δ - 1) /
    ((1 - μ) * Real.exp ((x ^ (-δ) - 1) / δ) + 1 + μ) ^ 2
  have heq : ∀ᶠ x in 𝓝 s, deriv (valueFun μ δ) x = g x := by
    filter_upwards [Ioi_mem_nhds hs] with x hx; exact deriv_valueFun hμ0 hμ1 hδ hx
  let E : ℝ := Real.exp ((s ^ (-δ) - 1) / δ)
  let D : ℝ := (1 - μ) * E + 1 + μ
  have hD : D ≠ 0 := (valueFun_denom_pos hμ0 hμ1 δ s).ne'
  have hexp : HasDerivAt (fun x ↦ Real.exp ((x ^ (-δ) - 1) / δ)) (E * -(s ^ (-δ - 1))) s :=
    (hasDerivAt_psiArg hδ.ne' hs).exp
  have hpow : HasDerivAt (fun x ↦ x ^ (-δ - 1)) ((-δ - 1) * s ^ (-δ - 1 - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  have hnum := (hexp.const_mul (2 * μ)).mul hpow
  have hden1 : HasDerivAt (fun x ↦ (1 - μ) * Real.exp ((x ^ (-δ) - 1) / δ) + 1 + μ)
      ((1 - μ) * (E * -(s ^ (-δ - 1)))) s := by
    simpa [add_assoc] using ((hexp.const_mul (1 - μ)).add_const 1).add_const μ
  have hg := hnum.div (hden1.pow 2) (pow_ne_zero 2 hD)
  refine (hg.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [deriv_valueFun hμ0 hμ1 hδ hs]
  change _ = (2 * μ * E * s ^ (-δ - 1) / D ^ 2) / s *
    (s ^ (-δ) * (((1 - μ) * E - (1 + μ)) / ((1 - μ) * E + (1 + μ))) - (δ + 1))
  have hr1 : s ^ (-δ - 1) * s ^ (-δ - 1) = s ^ (-δ - 1 - 1) * s ^ (-δ) := by
    rw [← Real.rpow_add hs, ← Real.rpow_add hs]; congr 1; ring
  have hr2 : s ^ (-δ - 1 - 1) * s = s ^ (-δ - 1) := by
    nth_rw 2 [← Real.rpow_one s]; rw [← Real.rpow_add hs]; congr 1; ring
  have hD' : (1 - μ) * E + (1 + μ) = D := by dsimp only [D]; ring
  rw [hD', show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  have hrhs : (2 * μ * E * s ^ (-δ - 1) / D ^ 2) / s *
      (s ^ (-δ) * (((1 - μ) * E - (1 + μ)) / D) - (δ + 1)) =
      2 * μ * E * s ^ (-δ - 1) * (s ^ (-δ) * ((1 - μ) * E - (1 + μ)) - (δ + 1) * D) /
        (D ^ 3 * s) := by field_simp [hD, hs.ne']
  rw [hrhs]
  change ((2 * μ * (E * -s ^ (-δ - 1)) * s ^ (-δ - 1) +
        2 * μ * E * ((-δ - 1) * s ^ (-δ - 1 - 1))) * D ^ 2 -
      2 * μ * E * s ^ (-δ - 1) * (2 * D * ((1 - μ) * (E * -s ^ (-δ - 1))))) / (D ^ 2) ^ 2 = _
  rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hD))
    (mul_ne_zero (pow_ne_zero 3 hD) hs.ne')]
  have hcomb : s ^ (-δ - 1) * s ^ (-δ - 1) * s = s ^ (-δ - 1) * s ^ (-δ) := by
    rw [hr1, mul_assoc, mul_comm (s ^ (-δ)) s, ← mul_assoc, hr2]
  calc
    (((2 * μ * (E * -s ^ (-δ - 1))) * s ^ (-δ - 1) +
          (2 * μ * E) * ((-δ - 1) * s ^ (-δ - 1 - 1))) * D ^ 2 -
        (2 * μ * E * s ^ (-δ - 1)) * (2 * D * ((1 - μ) * (E * -s ^ (-δ - 1))))) *
          (D ^ 3 * s)
      = 2 * μ * E * D ^ 4 * (-(s ^ (-δ - 1) * s ^ (-δ - 1) * s) * D -
          (δ + 1) * (s ^ (-δ - 1 - 1) * s) * D +
          2 * (1 - μ) * E * (s ^ (-δ - 1) * s ^ (-δ - 1) * s)) := by ring
    _ = 2 * μ * E * D ^ 4 * (-(s ^ (-δ - 1) * s ^ (-δ)) * D - (δ + 1) * s ^ (-δ - 1) * D +
          2 * (1 - μ) * E * (s ^ (-δ - 1) * s ^ (-δ))) := by rw [hcomb, hr2]
    _ = _ := by dsimp only [D]; ring

private lemma iteratedDeriv_two_valueFun {μ δ s : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hδ : 0 < δ) (hs : 0 < s) :
    iteratedDeriv 2 (valueFun μ δ) s =
      deriv (valueFun μ δ) s / s * inflectionAux μ δ (s ^ (-δ)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hasDerivAt_deriv_valueFun hμ0 hμ1 hδ hs).deriv

private lemma inflectionAux_root_and_sign {μ δ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ) :
    ∃ xStar > (1 : ℝ), inflectionAux μ δ xStar = 0 ∧
      (∀ x, 0 < x → x < xStar → inflectionAux μ δ x < 0) ∧
      (∀ x, xStar < x → 0 < inflectionAux μ δ x) := by
  let θ : ℝ → ℝ := fun x ↦
    ((1 - μ) * Real.exp ((x - 1) / δ) - (1 + μ)) / ((1 - μ) * Real.exp ((x - 1) / δ) + (1 + μ))
  have hθ_den : ∀ x, 0 < (1 - μ) * Real.exp ((x - 1) / δ) + (1 + μ) := fun x ↦ by
    have := Real.exp_pos ((x - 1) / δ); nlinarith
  have hθ_eq : ∀ x, θ x = 1 - 2 * (1 + μ) / ((1 - μ) * Real.exp ((x - 1) / δ) + (1 + μ)) :=
    fun x ↦ by dsimp only [θ]; field_simp [(hθ_den x).ne']; ring
  have hθ_mono : StrictMono θ := fun x₁ x₂ hlt ↦ by
    rw [hθ_eq, hθ_eq]
    have hexp : Real.exp ((x₁ - 1) / δ) < Real.exp ((x₂ - 1) / δ) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hδ)
    have hdiv := div_lt_div_of_pos_left (by linarith : 0 < 2 * (1 + μ)) (hθ_den x₁)
      (by nlinarith : (1 - μ) * Real.exp ((x₁ - 1) / δ) + (1 + μ) <
        (1 - μ) * Real.exp ((x₂ - 1) / δ) + (1 + μ))
    linarith
  let x₀ : ℝ := 1 + δ * Real.log ((1 + μ) / (1 - μ))
  have hx₀_gt : 1 < x₀ := by
    have hr : 1 < (1 + μ) / (1 - μ) := (one_lt_div (by linarith)).mpr (by linarith)
    have : 0 < Real.log ((1 + μ) / (1 - μ)) := Real.log_pos hr
    dsimp only [x₀]; nlinarith
  have hθ_x₀ : θ x₀ = 0 := by
    dsimp only [θ, x₀]
    have harg : (1 + δ * Real.log ((1 + μ) / (1 - μ)) - 1) / δ = Real.log ((1 + μ) / (1 - μ)) := by
      field_simp; ring
    rw [harg, Real.exp_log (by positivity)]
    have h1m : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ1.ne'
    have hnum : (1 - μ) * ((1 + μ) / (1 - μ)) - (1 + μ) = 0 := by field_simp; ring
    rw [hnum, zero_div]
  have hneg_le : ∀ x, 0 < x → x ≤ x₀ → inflectionAux μ δ x < 0 := fun x hx0 hxle ↦ by
    change x * θ x - (δ + 1) < 0
    have hθ_nonpos : θ x ≤ 0 := by rw [← hθ_x₀]; exact hθ_mono.monotone hxle
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hx0.le hθ_nonpos]
  have hmono_ge : StrictMonoOn (inflectionAux μ δ) (Ici x₀) := fun x₁ hx₁ x₂ hx₂ hlt ↦ by
    change x₁ * θ x₁ - (δ + 1) < x₂ * θ x₂ - (δ + 1)
    have hx₂_pos : 0 < x₂ := (lt_of_lt_of_le (by linarith) (mem_Ici.mp hx₁)).trans hlt
    have hθ₁ : 0 ≤ θ x₁ := by rw [← hθ_x₀]; exact hθ_mono.monotone (mem_Ici.mp hx₁)
    nlinarith [mul_le_mul_of_nonneg_right hlt.le hθ₁, mul_lt_mul_of_pos_left (hθ_mono hlt) hx₂_pos]
  let x₁ : ℝ := max (x₀ + δ * Real.log 3) (2 * (δ + 1) + 1)
  have hx₀_le_x₁ : x₀ ≤ x₁ :=
    (by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)] : x₀ ≤ x₀ + δ * Real.log 3).trans
      (le_max_left _ _)
  have hΦ_x₀ : inflectionAux μ δ x₀ < 0 := hneg_le x₀ (by linarith) le_rfl
  have hΦ_x₁ : 0 < inflectionAux μ δ x₁ := by
    change 0 < x₁ * θ x₁ - (δ + 1)
    have hexp_ge : 3 * ((1 + μ) / (1 - μ)) ≤ Real.exp ((x₁ - 1) / δ) := by
      have harg_ge : Real.log ((1 + μ) / (1 - μ)) + Real.log 3 ≤ (x₁ - 1) / δ := by
        have hle1 : x₀ + δ * Real.log 3 ≤ x₁ := le_max_left _ _
        have hsub : δ * (Real.log ((1 + μ) / (1 - μ)) + Real.log 3) ≤ x₁ - 1 := by
          dsimp only [x₀] at hle1; linarith
        exact (le_div_iff₀ hδ).mpr (by linarith)
      calc 3 * ((1 + μ) / (1 - μ)) = Real.exp (Real.log ((1 + μ) / (1 - μ)) + Real.log 3) := by
            rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)]; ring
        _ ≤ Real.exp ((x₁ - 1) / δ) := Real.exp_le_exp.mpr harg_ge
    have h1m_exp : 3 * (1 + μ) ≤ (1 - μ) * Real.exp ((x₁ - 1) / δ) := by
      have hmul := mul_le_mul_of_nonneg_left hexp_ge (by linarith : 0 ≤ 1 - μ)
      have h1m : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ1.ne'
      have : (1 - μ) * (3 * ((1 + μ) / (1 - μ))) = 3 * (1 + μ) := by field_simp
      linarith
    have hθ_ge : 1 / 2 ≤ θ x₁ := by
      rw [hθ_eq]
      have : 2 * (1 + μ) / ((1 - μ) * Real.exp ((x₁ - 1) / δ) + (1 + μ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (hθ_den x₁) (by norm_num)]; linarith
      linarith
    have : 2 * (δ + 1) + 1 ≤ x₁ := le_max_right _ _
    nlinarith
  have hcont : ContinuousOn (inflectionAux μ δ) (Icc x₀ x₁) := by
    intro x _
    change ContinuousWithinAt (fun x ↦ x * (((1 - μ) * Real.exp ((x - 1) / δ) - (1 + μ)) /
      ((1 - μ) * Real.exp ((x - 1) / δ) + (1 + μ))) - (δ + 1)) (Icc x₀ x₁) x
    have hc_exp : ContinuousAt (fun y ↦ Real.exp ((y - 1) / δ)) x :=
      Real.continuous_exp.continuousAt.comp ((continuousAt_id.sub continuousAt_const).div_const δ)
    exact ((continuousAt_id.mul (((continuousAt_const.mul hc_exp).sub continuousAt_const).div
      ((continuousAt_const.mul hc_exp).add continuousAt_const) (hθ_den x).ne')).sub
      continuousAt_const).continuousWithinAt
  obtain ⟨xStar, hxStar_mem, hxStar_eq⟩ :=
    intermediate_value_Icc hx₀_le_x₁ hcont ⟨hΦ_x₀.le, hΦ_x₁.le⟩
  have hx₀_lt_xStar : x₀ < xStar :=
    lt_of_le_of_ne hxStar_mem.1 (fun h ↦ by rw [← h] at hxStar_eq; linarith)
  refine ⟨xStar, lt_trans hx₀_gt hx₀_lt_xStar, hxStar_eq, ?_, fun x hxgt ↦ ?_⟩
  · intro x hx0 hxlt
    rcases le_or_gt x x₀ with hxle | hxgt
    · exact hneg_le x hx0 hxle
    · rw [← hxStar_eq]; exact hmono_ge (mem_Ici.mpr hxgt.le) (mem_Ici.mpr hxStar_mem.1) hxlt
  · rw [← hxStar_eq]
    exact hmono_ge (mem_Ici.mpr hxStar_mem.1) (mem_Ici.mpr (hxStar_mem.1.trans hxgt.le)) hxgt

/-- Existence, uniqueness, convexity/concavity splitting, and repaired derivative asymmetry for the
inflection point $\bar s \in (0, 1)$ of $\Psi_\delta$:
$\Psi_\delta''(\bar s) = 0$, $\Psi_\delta$ is strictly convex on $(0, \bar s)$ and strictly concave
on $[\bar s, \infty)$, and $\Psi_\delta'(1 + \Delta s) < \Psi_\delta'(1 - \Delta s)$ holds for all
$0 < \Delta s \le 1 - \bar s$. -/
theorem existsUnique_inflectionPoint_valueFun {μ δ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hδ : 0 < δ) :
    ∃ sBar ∈ Ioo (0 : ℝ) 1,
      iteratedDeriv 2 (valueFun μ δ) sBar = 0 ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, iteratedDeriv 2 (valueFun μ δ) s = 0 → s = sBar) ∧
      (∀ s ∈ Ioo (0 : ℝ) sBar, 0 < iteratedDeriv 2 (valueFun μ δ) s) ∧
      (∀ s ∈ Ioi sBar, iteratedDeriv 2 (valueFun μ δ) s < 0) ∧
      StrictConvexOn ℝ (Ioo 0 sBar) (valueFun μ δ) ∧
      StrictConcaveOn ℝ (Ici sBar) (valueFun μ δ) ∧
      (∀ Δs, 0 < Δs → Δs ≤ 1 - sBar →
        deriv (valueFun μ δ) (1 + Δs) < deriv (valueFun μ δ) (1 - Δs)) := by
  obtain ⟨xStar, hxStar1, hxStar_root, hxStar_neg, hxStar_pos⟩ :=
    inflectionAux_root_and_sign hμ0 hμ1 hδ
  have hxStar0 : 0 < xStar := by linarith
  let sBar : ℝ := xStar ^ (-1 / δ)
  have hsBar0 : 0 < sBar := Real.rpow_pos_of_pos hxStar0 _
  have hsBar1 : sBar < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hxStar1 (div_neg_of_neg_of_pos (by norm_num) hδ)
  have hsBar_rpow : sBar ^ (-δ) = xStar := by
    dsimp only [sBar]; rw [← Real.rpow_mul hxStar0.le, show (-1 / δ) * (-δ) = 1 by field_simp,
      Real.rpow_one]
  have hsBar_zero : iteratedDeriv 2 (valueFun μ δ) sBar = 0 := by
    rw [iteratedDeriv_two_valueFun hμ0 hμ1 hδ hsBar0, hsBar_rpow, hxStar_root, mul_zero]
  have hpos_below : ∀ s ∈ Ioo (0 : ℝ) sBar, 0 < iteratedDeriv 2 (valueFun μ δ) s := fun s hs ↦ by
    rw [iteratedDeriv_two_valueFun hμ0 hμ1 hδ hs.1]
    have hx_gt : xStar < s ^ (-δ) := by
      rw [← hsBar_rpow]; exact Real.rpow_lt_rpow_of_neg hs.1 hs.2 (neg_neg_of_pos hδ)
    exact mul_pos (div_pos (deriv_valueFun_pos hμ0 hμ1 hδ hs.1) hs.1) (hxStar_pos _ hx_gt)
  have hneg_above : ∀ s ∈ Ioi sBar, iteratedDeriv 2 (valueFun μ δ) s < 0 := fun s hs ↦ by
    have hs0 : 0 < s := hsBar0.trans hs
    rw [iteratedDeriv_two_valueFun hμ0 hμ1 hδ hs0]
    have hx_lt : s ^ (-δ) < xStar := by
      rw [← hsBar_rpow]; exact Real.rpow_lt_rpow_of_neg hsBar0 hs (neg_neg_of_pos hδ)
    exact mul_neg_of_pos_of_neg (div_pos (deriv_valueFun_pos hμ0 hμ1 hδ hs0) hs0)
      (hxStar_neg _ (Real.rpow_pos_of_pos hs0 _) hx_lt)
  have huniq : ∀ s ∈ Ioo (0 : ℝ) 1, iteratedDeriv 2 (valueFun μ δ) s = 0 → s = sBar :=
    fun s hs hz ↦ by
      rcases lt_trichotomy s sBar with hlt | rfl | hgt
      · linarith [hpos_below s ⟨hs.1, hlt⟩]
      · rfl
      · linarith [hneg_above s hgt]
  have hcont_Ioi : ContinuousOn (valueFun μ δ) (Ioi 0) := fun s hs ↦
    (hasDerivAt_valueFun hμ0 hμ1 hδ hs).continuousAt.continuousWithinAt
  have hconv : StrictConvexOn ℝ (Ioo 0 sBar) (valueFun μ δ) := by
    refine strictConvexOn_of_deriv2_pos' (convex_Ioo 0 sBar) (hcont_Ioi.mono fun s hs ↦ hs.1)
      fun s hs ↦ ?_
    rw [← iteratedDeriv_eq_iterate]; exact hpos_below s hs
  have hconc : StrictConcaveOn ℝ (Ici sBar) (valueFun μ δ) := by
    refine strictConcaveOn_of_deriv2_neg (convex_Ici sBar)
      (hcont_Ioi.mono fun s hs ↦ lt_of_lt_of_le hsBar0 hs) fun s hs ↦ ?_
    rw [interior_Ici] at hs; rw [← iteratedDeriv_eq_iterate]; exact hneg_above s hs
  have hderiv_anti : StrictAntiOn (deriv (valueFun μ δ)) (Ici sBar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici sBar) (fun s hs ↦ ?_) fun s hs ↦ ?_
    · exact (hasDerivAt_deriv_valueFun hμ0 hμ1 hδ (lt_of_lt_of_le hsBar0 hs)).continuousAt
        |>.continuousWithinAt
    · rw [interior_Ici] at hs
      have h := hneg_above s hs
      rwa [iteratedDeriv_succ, iteratedDeriv_one] at h
  refine ⟨sBar, ⟨hsBar0, hsBar1⟩, hsBar_zero, huniq, hpos_below, hneg_above, hconv, hconc, ?_⟩
  intro Δs hΔ0 hΔle
  exact hderiv_anti (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) (by linarith)

/-- Unique inflection point $\bar s \in (0, 1)$ of the prospect-theory value function
$\Psi_\delta$. -/
theorem existsUnique_inflectionPoint_Ioo {μ δ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ) :
    ∃! sBar, sBar ∈ Ioo (0 : ℝ) 1 ∧ iteratedDeriv 2 (valueFun μ δ) sBar = 0 := by
  obtain ⟨sBar, hsBar, hzero, huniq, -⟩ := existsUnique_inflectionPoint_valueFun hμ0 hμ1 hδ
  exact ⟨sBar, ⟨hsBar, hzero⟩, fun s hs ↦ huniq s hs.1 hs.2⟩

/-- General counterexample showing that the unguarded derivative inequality
$\Psi_\delta'(1 + \Delta s) < \Psi_\delta'(1 - \Delta s)$ fails near $\Delta s = 1$ for every
$\mu \in (0, 1)$ and $\delta > 0$: there exists $\Delta s \in (0, 1)$ with
$\Psi_\delta'(1 - \Delta s) < \Psi_\delta'(1 + \Delta s)$. -/
theorem exists_deriv_valueFun_reversal {μ δ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ) :
    ∃ Δs ∈ Ioo (0 : ℝ) 1, deriv (valueFun μ δ) (1 - Δs) < deriv (valueFun μ δ) (1 + Δs) := by
  have hsub : Tendsto (fun Δs : ℝ ↦ 1 - Δs) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := (continuous_const.sub continuous_id : Continuous (fun Δs : ℝ ↦ 1 - Δs)).tendsto 1
      change Tendsto (fun Δs : ℝ ↦ 1 - Δs) (𝓝[<] 1) (𝓝 0)
      rw [← show (1 : ℝ) - 1 = 0 by norm_num]
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with Δs hΔs
      simp only [mem_Iio] at hΔs; simp only [mem_Ioi]; linarith
  have hleft : Tendsto (fun Δs : ℝ ↦ deriv (valueFun μ δ) (1 - Δs)) (𝓝[<] 1) (𝓝 0) :=
    (tendsto_deriv_valueFun_nhdsGT_zero hμ0 hμ1 hδ).comp hsub
  have hadd : Tendsto (fun Δs : ℝ ↦ 1 + Δs) (𝓝[<] 1) (𝓝 2) := by
    have h := (continuous_const.add continuous_id : Continuous (fun Δs : ℝ ↦ 1 + Δs)).tendsto 1
    change Tendsto (fun Δs : ℝ ↦ 1 + Δs) (𝓝[<] 1) (𝓝 2)
    rw [← show (1 : ℝ) + 1 = 2 by norm_num]
    exact h.mono_left nhdsWithin_le_nhds
  have hright : Tendsto (fun Δs : ℝ ↦ deriv (valueFun μ δ) (1 + Δs)) (𝓝[<] 1)
      (𝓝 (deriv (valueFun μ δ) 2)) :=
    (hasDerivAt_deriv_valueFun hμ0 hμ1 hδ (by norm_num : (0 : ℝ) < 2)).continuousAt.tendsto.comp
      hadd
  have hdiff : Tendsto (fun Δs : ℝ ↦ deriv (valueFun μ δ) (1 + Δs) - deriv (valueFun μ δ) (1 - Δs))
      (𝓝[<] 1) (𝓝 (deriv (valueFun μ δ) 2)) := by simpa using hright.sub hleft
  have hev_pos := hdiff.eventually (Ioi_mem_nhds (deriv_valueFun_pos hμ0 hμ1 hδ (by norm_num)))
  have hev_mem : ∀ᶠ Δs in 𝓝[<] (1 : ℝ), Δs ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)
  obtain ⟨Δs, hΔs_mem, hΔs_pos⟩ := (hev_mem.and hev_pos).exists
  exact ⟨Δs, hΔs_mem, by linarith⟩

/-- Concrete numerical counterexample at the paper's plotted parameter $\mu = 3/20$ ($0.15$),
$\delta = 1$, and $\Delta s = 9/10$: $\Psi_1'(1 - 9/10) < \Psi_1'(1 + 9/10)$. -/
theorem deriv_valueFun_counterexample :
    deriv (valueFun (3 / 20) 1) (1 - 9 / 10) < deriv (valueFun (3 / 20) 1) (1 + 9 / 10) := by
  have hμ0 : (0 : ℝ) < 3 / 20 := by norm_num
  have hμ1 : (3 / 20 : ℝ) < 1 := by norm_num
  have hδ : (0 : ℝ) < 1 := by norm_num
  rw [show (1 : ℝ) - 9 / 10 = 1 / 10 by norm_num, show (1 : ℝ) + 9 / 10 = 19 / 10 by norm_num,
    deriv_valueFun hμ0 hμ1 hδ (by norm_num), deriv_valueFun hμ0 hμ1 hδ (by norm_num)]
  rw [show ((1 / 10 : ℝ) ^ (-(1 : ℝ)) - 1) / 1 = 9 by norm_num,
    show (1 / 10 : ℝ) ^ (-(1 : ℝ) - 1) = 100 by norm_num,
    show ((19 / 10 : ℝ) ^ (-(1 : ℝ)) - 1) / 1 = -9 / 19 by norm_num,
    show (19 / 10 : ℝ) ^ (-(1 : ℝ) - 1) = 100 / 361 by norm_num]
  have hexp9 : (27 / 10 : ℝ) ^ 9 < Real.exp 9 := by
    rw [show Real.exp 9 = Real.exp 1 ^ 9 by rw [← Real.exp_nat_mul]; norm_num]
    exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
  have hden_left : (17 / 20 * Real.exp 9) ^ 2 < ((1 - 3 / 20) * Real.exp 9 + 1 + 3 / 20) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
  have hdiv1 : 2 * (3 / 20) * Real.exp 9 * 100 / ((1 - 3 / 20) * Real.exp 9 + 1 + 3 / 20) ^ 2 <
      12000 / (289 * Real.exp 9) := by
    have h := div_lt_div_of_pos_left (by positivity : 0 < 2 * (3 / 20) * Real.exp 9 * 100)
      (by positivity) hden_left
    have hsimp : 2 * (3 / 20) * Real.exp 9 * 100 / (17 / 20 * Real.exp 9) ^ 2 =
        12000 / (289 * Real.exp 9) := by field_simp; ring
    linarith [h]
  have hdiv2 : 12000 / (289 * Real.exp 9) < 6 / 1000 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show (7500 : ℝ) < (27 / 10 : ℝ) ^ 9 by norm_num]
  have hexp_neg_lo : 10 / 19 ≤ Real.exp (-9 / 19) := by linarith [Real.add_one_le_exp (-9 / 19)]
  have hexp_neg_hi : Real.exp (-9 / 19) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden_lt : ((1 - 3 / 20) * Real.exp (-9 / 19) + 1 + 3 / 20) ^ 2 < 4 := by
    nlinarith [show (1 - 3 / 20) * Real.exp (-9 / 19) + 1 + 3 / 20 < 2 by linarith]
  have hright_gt : 1 / 100 < 2 * (3 / 20) * Real.exp (-9 / 19) * (100 / 361) /
      ((1 - 3 / 20) * Real.exp (-9 / 19) + 1 + 3 / 20) ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  linarith

end Papers.arxiv_2307_00906
