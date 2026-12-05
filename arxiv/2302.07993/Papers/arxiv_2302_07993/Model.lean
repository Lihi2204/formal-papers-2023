module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Börgers, Bruce Boghosian, Natasa
   Dragovic, Anna Haensch, "A blue sky bifurcation in the dynamics of political candidates",
   arXiv:2302.07993 (v2), https://arxiv.org/abs/2302.07993. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Voter Densities, Loyalty Kernels, and Vote Share Integrals

This module defines the standing structures and vote-share integrals from Sections 2–4 of
`arXiv:2302.07993v2` (*A blue sky bifurcation in the dynamics of political candidates*,
`BBDH.tex`):

- `PositiveC1Density`: continuously differentiable, strictly positive, bounded densities
  $f : \mathbb{R} \to \mathbb{R}$ with bounded derivative (Assumptions 1–2 of Section 2.1).
- `VoterDensity`: `PositiveC1Density` additionally normalized as a probability density
  (`InformationTheory.IsProbabilityDensity`) with median at $0$ (Assumption 3 of Section 2.1).
- `LoyaltyKernel`: continuous, antitone loyalty kernels $g_0 : [0, \infty) \to \mathbb{R}$
  satisfying $g_0(0) = 1$, $g_0(z) = O(z^{-2})$ as $z \to \infty$, and $\int_0^\infty g_0 = 1$
  (Assumptions 1–4 of Section 4.2), together with integrability from $O(z^{-2})$ and
  rescaling normalization `LoyaltyKernel.rescale`.
- `voteShareLeftNoAbst`, `voteShareRightNoAbst`, `voteShareLeft`, `voteShareRight`: vote share
  integrals without and with voter abstention, plus explicit derivative formulas
  `partialVoteShareLeft`, `partialVoteShareRight`, `partialVoteShareLeftSubst`, and
  `partialVoteShareRightSubst`.

## Main declarations

- `Papers.«arxiv-2302.07993».PositiveC1Density`, `Papers.«arxiv-2302.07993».VoterDensity`
- `Papers.«arxiv-2302.07993».LoyaltyKernel`, `Papers.«arxiv-2302.07993».LoyaltyKernel.rescale`
- `Papers.«arxiv-2302.07993».voteShareLeftNoAbst`,
  `Papers.«arxiv-2302.07993».voteShareRightNoAbst`
- `Papers.«arxiv-2302.07993».voteShareLeft`, `Papers.«arxiv-2302.07993».voteShareRight`
- `Papers.«arxiv-2302.07993».partialVoteShareLeft`,
  `Papers.«arxiv-2302.07993».partialVoteShareRight`
- `Papers.«arxiv-2302.07993».partialVoteShareLeftSubst`,
  `Papers.«arxiv-2302.07993».partialVoteShareRightSubst`

## Source correspondence

- `BBDH.tex` (`arXiv:2302.07993v2`, submitted 2023-02-15,
  updated 2023-10-23):
  - Section 2.1 (Assumptions 1–3): `PositiveC1Density`, `VoterDensity`
  - Section 3.1 (`\label{SLSR}`): `voteShareLeftNoAbst`, `voteShareRightNoAbst`
  - Section 4.2 (`\label{eq:tired}`, `\label{eq:tiredR}`, loyalty Assumptions 1–4,
    integrability and normalization remarks, `\label{eq:partial_S_L_partial_ell}`,
    `\label{eq:partial_S_L_partial_ell0}`, `\label{eq:partial_S_R_partial_r}`,
    `\label{eq:partial_S_R_partial_r0}`): `LoyaltyKernel`,
    `LoyaltyKernel.integrableOn_Ici_of_isBigO`, `LoyaltyKernel.rescale`,
    `voteShareLeft`, `voteShareRight`, `partialVoteShareLeft`, `partialVoteShareRight`,
    `partialVoteShareLeftSubst`, `partialVoteShareRightSubst`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_07993

open Filter MeasureTheory Set Topology
open scoped Asymptotics Topology

/-! ### 1. Voter Density Assumptions -/

/-- A continuously differentiable, strictly positive, bounded density $f : \mathbb{R} \to
\mathbb{R}$ with bounded derivative (Assumptions 1–2 of the electorate model). -/
@[ext]
structure PositiveC1Density where
  /-- Underlying density function on $\mathbb{R}$. -/
  pdf : ℝ → ℝ
  /-- Continuous differentiability of the density. -/
  contDiff : ContDiff ℝ 1 pdf
  /-- Positivity of the density everywhere on $\mathbb{R}$. -/
  pos : ∀ x, 0 < pdf x
  /-- Global boundedness of the density. -/
  bounded : ∃ M : ℝ, ∀ x, |pdf x| ≤ M
  /-- Global boundedness of the derivative. -/
  deriv_bounded : ∃ M' : ℝ, ∀ x, |deriv pdf x| ≤ M'

namespace PositiveC1Density

/-- A `PositiveC1Density` is everywhere nonnegative. -/
lemma nonneg (f : PositiveC1Density) (x : ℝ) : 0 ≤ f.pdf x := (f.pos x).le

/-- A `PositiveC1Density` is continuous on $\mathbb{R}$. -/
lemma continuous (f : PositiveC1Density) : Continuous f.pdf := f.contDiff.continuous

/-- A `PositiveC1Density` is differentiable on $\mathbb{R}$. -/
lemma differentiable (f : PositiveC1Density) : Differentiable ℝ f.pdf :=
  f.contDiff.differentiable one_ne_zero

/-- Pointwise `HasDerivAt` for a `PositiveC1Density`. -/
lemma hasDerivAt (f : PositiveC1Density) (x : ℝ) :
    HasDerivAt f.pdf (deriv f.pdf x) x :=
  (f.differentiable x).hasDerivAt

/-- The derivative of a `PositiveC1Density` is continuous on $\mathbb{R}$. -/
lemma continuous_deriv (f : PositiveC1Density) : Continuous (deriv f.pdf) :=
  f.contDiff.continuous_deriv le_rfl

/-- Strict positive upper bound on $|f(x)|$ for a `PositiveC1Density`. -/
lemma exists_bound_pos (f : PositiveC1Density) : ∃ M > 0, ∀ x, |f.pdf x| ≤ M := by
  obtain ⟨M, hM⟩ := f.bounded
  refine ⟨max M 1, by positivity, fun x ↦ (hM x).trans (le_max_left _ _)⟩

/-- Strict positive upper bound on $|f'(x)|$ for a `PositiveC1Density`. -/
lemma exists_deriv_bound_pos (f : PositiveC1Density) :
    ∃ M' > 0, ∀ x, |deriv f.pdf x| ≤ M' := by
  obtain ⟨M', hM'⟩ := f.deriv_bounded
  refine ⟨max M' 1, by positivity, fun x ↦ (hM' x).trans (le_max_left _ _)⟩

end PositiveC1Density

/-- A normalized voter density on $\mathbb{R}$: a `PositiveC1Density` that is a Lebesgue
probability density with median $0$, i.e. $\int_{-\infty}^0 f(x)\,dx = 1/2$ (Assumptions 1–3). -/
@[ext]
structure VoterDensity extends PositiveC1Density where
  /-- Unit total probability mass on $\mathbb{R}$. -/
  isProbabilityDensity : InformationTheory.IsProbabilityDensity pdf
  /-- Median convention: half of voters lie at or to the left of $0$. -/
  median_zero : ∫ x in Iic (0 : ℝ), pdf x = 1 / 2

namespace VoterDensity

/-- A `VoterDensity` is Lebesgue integrable on $\mathbb{R}$. -/
lemma integrable (f : VoterDensity) : Integrable f.pdf volume :=
  f.isProbabilityDensity.integrable

/-- The total integral of a `VoterDensity` over $\mathbb{R}$ is $1$. -/
lemma integral_eq_one (f : VoterDensity) : ∫ x, f.pdf x = 1 :=
  f.isProbabilityDensity.integral_eq_one

/-- Half of voters lie strictly to the right of the median $0$. -/
lemma integral_Ioi_zero (f : VoterDensity) : ∫ x in Ioi (0 : ℝ), f.pdf x = 1 / 2 := by
  have hsum := intervalIntegral.integral_Iic_add_Ioi f.integrable.integrableOn
    f.integrable.integrableOn (b := (0 : ℝ))
  linarith [f.median_zero, f.integral_eq_one]

/-- Half of voters lie at or to the right of the median $0$. -/
lemma integral_Ici_zero (f : VoterDensity) : ∫ x in Ici (0 : ℝ), f.pdf x = 1 / 2 := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  exact f.integral_Ioi_zero

end VoterDensity

/-! ### 2. Loyalty Kernels -/

/-- A voter loyalty profile $g_0 : [0, \infty) \to \mathbb{R}$ satisfying Assumptions 1–4:
continuous and antitone on $[0, \infty)$, $g_0(0) = 1$, $g_0(z) = O(z^{-2})$ as $z \to \infty$,
and normalized to $\int_0^\infty g_0(z)\,dz = 1$. -/
@[ext]
structure LoyaltyKernel where
  /-- Base loyalty kernel evaluated at scaled distance $z / \gamma$. -/
  kernel : ℝ → ℝ
  /-- Continuity on $[0, \infty)$. -/
  continuousOn : ContinuousOn kernel (Ici 0)
  /-- Monotone decrease on $[0, \infty)$. -/
  antitoneOn : AntitoneOn kernel (Ici 0)
  /-- Full participation at zero ideological distance. -/
  at_zero : kernel 0 = 1
  /-- Inverse-square tail decay $g_0(z) = O(z^{-2})$ as $z \to \infty$. -/
  isBigO_inv_sq : kernel =O[atTop] fun z : ℝ ↦ z ^ (-2 : ℝ)
  /-- Unit integral normalization $\int_0^\infty g_0(z)\,dz = 1$. -/
  integral_eq_one : ∫ z in Ici (0 : ℝ), kernel z = 1

namespace LoyaltyKernel

/-- Any `LoyaltyKernel` tends to $0$ at $+\infty$. -/
lemma tendsto_zero (g : LoyaltyKernel) : Tendsto g.kernel atTop (𝓝 0) := by
  have hpow : Tendsto (fun z : ℝ ↦ z ^ (-2 : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  exact g.isBigO_inv_sq.trans_tendsto hpow

/-- A `LoyaltyKernel` is nonnegative on $[0, \infty)$. -/
lemma nonneg (g : LoyaltyKernel) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ g.kernel z := by
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ w in atTop, g.kernel w ≤ g.kernel z :=
    eventually_atTop.mpr ⟨z, fun w hw ↦ g.antitoneOn hz (hz.trans hw) hw⟩
  have hle : (0 : ℝ) ≤ g.kernel z :=
    le_of_tendsto g.tendsto_zero (hev.mono fun _ hw ↦ hw)
  linarith

/-- A `LoyaltyKernel` is bounded above by $1$ on $[0, \infty)$. -/
lemma le_one (g : LoyaltyKernel) {z : ℝ} (hz : 0 ≤ z) : g.kernel z ≤ 1 := by
  calc g.kernel z ≤ g.kernel 0 := g.antitoneOn (le_refl 0) hz hz
    _ = 1 := g.at_zero

/-- Absolute value bound $|g_0(z)| \le 1$ on $[0, \infty)$. -/
lemma abs_le_one (g : LoyaltyKernel) {z : ℝ} (hz : 0 ≤ z) : |g.kernel z| ≤ 1 :=
  abs_le.mpr ⟨by linarith [g.nonneg hz], g.le_one hz⟩

/-- Assumption 3 ($g_0(z) = O(z^{-2})$ with continuity on $[0, \infty)$) implies integrability of
$g_0$ on $[0, \infty)$. -/
lemma integrableOn_Ici_of_isBigO (g₀ : ℝ → ℝ) (hcont : ContinuousOn g₀ (Ici 0))
    (hO : g₀ =O[atTop] fun z : ℝ ↦ z ^ (-2 : ℝ)) :
    IntegrableOn g₀ (Ici 0) volume := by
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨R, hR⟩ := eventually_atTop.mp hC
  let R₀ := max R 1
  have hR₀_pos : 0 < R₀ := by positivity
  have hcompact : IntegrableOn g₀ (Icc 0 R₀) volume :=
    (hcont.mono Icc_subset_Ici_self).integrableOn_Icc
  have htail_dom : IntegrableOn (fun z : ℝ ↦ C * z ^ (-2 : ℝ)) (Ioi R₀) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hR₀_pos).const_mul C
  have htail_meas : AEStronglyMeasurable g₀ (volume.restrict (Ioi R₀)) :=
    (hcont.mono (Ioi_subset_Ici hR₀_pos.le)).aestronglyMeasurable measurableSet_Ioi
  have htail : IntegrableOn g₀ (Ioi R₀) volume := by
    refine htail_dom.mono' htail_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hzR : R ≤ z := le_trans (le_max_left R 1) hz.le
    have hz_pos : 0 < z := lt_of_lt_of_le hR₀_pos hz.le
    have hnorm := hR z hzR
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hz_pos.le _)] at hnorm
  have hsplit : Ici (0 : ℝ) = Icc (0 : ℝ) R₀ ∪ Ioi R₀ := by
    ext z; simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]
    constructor
    · intro hz
      by_cases h : z ≤ R₀
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hz, _⟩ | hz)
      · exact hz
      · exact hR₀_pos.le.trans hz.le
  rw [hsplit]
  exact hcompact.union htail

/-- A `LoyaltyKernel` is integrable on $[0, \infty)$. -/
lemma integrableOn_Ici (g : LoyaltyKernel) : IntegrableOn g.kernel (Ici 0) volume :=
  integrableOn_Ici_of_isBigO g.kernel g.continuousOn g.isBigO_inv_sq

/-- A `LoyaltyKernel` is integrable on $(0, \infty)$. -/
lemma integrableOn_Ioi (g : LoyaltyKernel) : IntegrableOn g.kernel (Ioi 0) volume :=
  g.integrableOn_Ici.mono_set Ioi_subset_Ici_self

/-- The integral of a `LoyaltyKernel` over $(0, \infty)$ is $1$. -/
lemma integral_Ioi_eq_one (g : LoyaltyKernel) : ∫ z in Ioi (0 : ℝ), g.kernel z = 1 := by
  rw [← MeasureTheory.integral_Ici_eq_integral_Ioi]
  exact g.integral_eq_one

/-- Even extension $u \mapsto g_0(|u|)$ is continuous on $\mathbb{R}$. -/
lemma continuous_abs (g : LoyaltyKernel) : Continuous (fun u : ℝ ↦ g.kernel |u|) :=
  g.continuousOn.comp_continuous _root_.continuous_abs abs_nonneg

/-- Even extension $u \mapsto g_0(|u|)$ is Lebesgue integrable on $\mathbb{R}$. -/
lemma integrable_abs (g : LoyaltyKernel) : Integrable (fun u : ℝ ↦ g.kernel |u|) volume := by
  have hpos : IntegrableOn (fun u : ℝ ↦ g.kernel |u|) (Ioi 0) volume := by
    refine g.integrableOn_Ioi.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    simp only [abs_of_pos hu]
  have hneg : IntegrableOn (fun u : ℝ ↦ g.kernel |u|) (Iic 0) volume := by
    have hneg_pre : IntegrableOn (fun u : ℝ ↦ g.kernel (-u)) (Iic 0) volume := by
      have hmp : MeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
        Measure.measurePreserving_neg volume
      have himg : (fun x : ℝ ↦ -x) ⁻¹' Ici (0 : ℝ) = Iic (0 : ℝ) := by ext x; simp
      simpa [Function.comp_def, himg] using (hmp.integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).mpr g.integrableOn_Ici
    refine hneg_pre.congr_fun (fun u hu ↦ ?_) measurableSet_Iic
    simp only [abs_of_nonpos hu]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

/-- Total integral $\int_{-\infty}^\infty g_0(|u|)\,du = 2$. -/
lemma integral_abs_eq_two (g : LoyaltyKernel) : ∫ u : ℝ, g.kernel |u| = 2 := by
  rw [integral_comp_abs, g.integral_Ioi_eq_one, mul_one]

/-- The scaled loyalty function $g(z) = g_0(z / \gamma)$ on $\mathbb{R}$. -/
noncomputable def scaled (g : LoyaltyKernel) (γ z : ℝ) : ℝ := g.kernel (z / γ)

/-- Definitional unfolding of `LoyaltyKernel.scaled`. -/
lemma scaled_def (g : LoyaltyKernel) (γ : ℝ) :
    g.scaled γ = fun z ↦ g.kernel (z / γ) := by rfl

@[simp, grind =] lemma scaled_apply (g : LoyaltyKernel) (γ z : ℝ) :
    g.scaled γ z = g.kernel (z / γ) := by rfl

/-- Nonnegativity of `g.scaled γ z` for $\gamma > 0$ and $z \ge 0$. -/
lemma scaled_nonneg (g : LoyaltyKernel) {γ z : ℝ} (hγ : 0 < γ) (hz : 0 ≤ z) :
    0 ≤ g.scaled γ z :=
  g.nonneg (div_nonneg hz hγ.le)

/-- Upper bound `g.scaled γ z ≤ 1` for $\gamma > 0$ and $z \ge 0$. -/
lemma scaled_le_one (g : LoyaltyKernel) {γ z : ℝ} (hγ : 0 < γ) (hz : 0 ≤ z) :
    g.scaled γ z ≤ 1 :=
  g.le_one (div_nonneg hz hγ.le)

/-- Value `g.scaled γ 0 = 1`. -/
lemma scaled_zero (g : LoyaltyKernel) (γ : ℝ) : g.scaled γ 0 = 1 := by
  simp [g.at_zero]

/-- Integrability of $x \mapsto g_0(|x| / \gamma)$ on $\mathbb{R}$ for $\gamma > 0$. -/
lemma integrable_scaled_abs (g : LoyaltyKernel) {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun x : ℝ ↦ g.scaled γ |x|) volume := by
  have hfun : (fun x : ℝ ↦ g.scaled γ |x|) = fun x ↦ g.kernel |(x / γ)| := by
    ext x
    simp [scaled_apply, abs_div, abs_of_pos hγ]
  rw [hfun]
  exact g.integrable_abs.comp_div hγ.ne'

/-- Total integral $\int_{-\infty}^\infty g_0(|x|/\gamma)\,dx = 2\gamma$ for $\gamma > 0$. -/
lemma integral_scaled_abs (g : LoyaltyKernel) {γ : ℝ} (hγ : 0 < γ) :
    ∫ x : ℝ, g.scaled γ |x| = 2 * γ := by
  have hfun : (fun x : ℝ ↦ g.scaled γ |x|) = fun x ↦ g.kernel |(x / γ)| := by
    ext x
    simp [scaled_apply, abs_div, abs_of_pos hγ]
  rw [hfun, Measure.integral_comp_div (fun y : ℝ ↦ g.kernel |y|) γ, abs_of_pos hγ, smul_eq_mul,
    g.integral_abs_eq_two]
  ring

/-- Normalization of a kernel $g_0$ with integral $C \in (0, \infty)$ by defining
$\tilde{g}_0(z) = g_0(C z)$ (Remark in Section 4.2 of `BBDH.tex`). -/
noncomputable def rescale (g₀ : ℝ → ℝ) (hcont : ContinuousOn g₀ (Ici 0))
    (hanti : AntitoneOn g₀ (Ici 0)) (h0 : g₀ 0 = 1)
    (hO : g₀ =O[atTop] fun z : ℝ ↦ z ^ (-2 : ℝ))
    (hCpos : 0 < ∫ z in Ici (0 : ℝ), g₀ z) : LoyaltyKernel where
  kernel z := g₀ ((∫ t in Ici (0 : ℝ), g₀ t) * z)
  continuousOn := by
    refine hcont.comp (continuous_const.mul continuous_id).continuousOn fun z hz ↦ ?_
    exact mul_nonneg hCpos.le hz
  antitoneOn := fun a ha b hb hab ↦
    hanti (mul_nonneg hCpos.le ha) (mul_nonneg hCpos.le hb) (mul_le_mul_of_nonneg_left hab hCpos.le)
  at_zero := by simp [h0]
  isBigO_inv_sq := by
    obtain ⟨M, hM⟩ := hO.bound
    obtain ⟨R, hR⟩ := eventually_atTop.mp hM
    refine Asymptotics.isBigO_iff.mpr ⟨M / (∫ t in Ici (0 : ℝ), g₀ t) ^ 2, ?_⟩
    refine eventually_atTop.mpr ⟨max (R / ∫ t in Ici (0 : ℝ), g₀ t) 1, fun z hz ↦ ?_⟩
    have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hz)
    have hCz : R ≤ (∫ t in Ici (0 : ℝ), g₀ t) * z := by
      have hz' : R / ∫ t in Ici (0 : ℝ), g₀ t ≤ z := le_trans (le_max_left _ _) hz
      exact (div_le_iff₀' hCpos).mp hz'
    have hbound := hR _ hCz
    have hCz_pos : 0 < (∫ t in Ici (0 : ℝ), g₀ t) * z := mul_pos hCpos hz_pos
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hCz_pos.le _)] at hbound
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hz_pos.le _)]
    calc ‖g₀ ((∫ t in Ici (0 : ℝ), g₀ t) * z)‖
        ≤ M * ((∫ t in Ici (0 : ℝ), g₀ t) * z) ^ (-2 : ℝ) := hbound
      _ = M * ((∫ t in Ici (0 : ℝ), g₀ t) ^ (-2 : ℝ) * z ^ (-2 : ℝ)) := by
          rw [Real.mul_rpow hCpos.le hz_pos.le]
      _ = (M / (∫ t in Ici (0 : ℝ), g₀ t) ^ 2) * z ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hCpos.le, Real.rpow_two, div_eq_mul_inv]; ring
  integral_eq_one := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    rw [MeasureTheory.integral_comp_mul_left_Ioi g₀ 0 hCpos, mul_zero, smul_eq_mul,
      ← MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact inv_mul_cancel₀ hCpos.ne'

@[simp, grind =] lemma rescale_apply (g₀ : ℝ → ℝ) (hcont : ContinuousOn g₀ (Ici 0))
    (hanti : AntitoneOn g₀ (Ici 0)) (h0 : g₀ 0 = 1)
    (hO : g₀ =O[atTop] fun z : ℝ ↦ z ^ (-2 : ℝ))
    (hCpos : 0 < ∫ z in Ici (0 : ℝ), g₀ z) (z : ℝ) :
    (rescale g₀ hcont hanti h0 hO hCpos).kernel z = g₀ ((∫ t in Ici (0 : ℝ), g₀ t) * z) := by
  rfl

end LoyaltyKernel

/-! ### 3. Vote Share Integrals and Partial Derivative Expressions -/

/-- Vote share $S_L(\ell, r) = \int_{-\infty}^{(\ell+r)/2} f(x)\,dx$ without abstentions. -/
noncomputable def voteShareLeftNoAbst (f : ℝ → ℝ) (ℓ r : ℝ) : ℝ :=
  ∫ x in Iic ((ℓ + r) / 2), f x

lemma voteShareLeftNoAbst_def (f : ℝ → ℝ) (ℓ r : ℝ) :
    voteShareLeftNoAbst f ℓ r = ∫ x in Iic ((ℓ + r) / 2), f x := by rfl

@[simp, grind =] lemma voteShareLeftNoAbst_apply (f : ℝ → ℝ) (ℓ r : ℝ) :
    voteShareLeftNoAbst f ℓ r = ∫ x in Iic ((ℓ + r) / 2), f x := by rfl

/-- Vote share $S_R(\ell, r) = \int_{(\ell+r)/2}^\infty f(x)\,dx$ without abstentions. -/
noncomputable def voteShareRightNoAbst (f : ℝ → ℝ) (ℓ r : ℝ) : ℝ :=
  ∫ x in Ici ((ℓ + r) / 2), f x

lemma voteShareRightNoAbst_def (f : ℝ → ℝ) (ℓ r : ℝ) :
    voteShareRightNoAbst f ℓ r = ∫ x in Ici ((ℓ + r) / 2), f x := by rfl

@[simp, grind =] lemma voteShareRightNoAbst_apply (f : ℝ → ℝ) (ℓ r : ℝ) :
    voteShareRightNoAbst f ℓ r = ∫ x in Ici ((ℓ + r) / 2), f x := by rfl

/-- Vote share $S_L(\ell, r) = \int_{-\infty}^{(\ell+r)/2} f(x) g_0(|\ell - x|/\gamma)\,dx$
with abstentions governed by $g_0$ and loyalty $\gamma$. -/
noncomputable def voteShareLeft (f g₀ : ℝ → ℝ) (γ ℓ r : ℝ) : ℝ :=
  ∫ x in Iic ((ℓ + r) / 2), f x * g₀ (|ℓ - x| / γ)

lemma voteShareLeft_def (f g₀ : ℝ → ℝ) (γ ℓ r : ℝ) :
    voteShareLeft f g₀ γ ℓ r = ∫ x in Iic ((ℓ + r) / 2), f x * g₀ (|ℓ - x| / γ) := by rfl

@[simp, grind =] lemma voteShareLeft_apply (f g₀ : ℝ → ℝ) (γ ℓ r : ℝ) :
    voteShareLeft f g₀ γ ℓ r = ∫ x in Iic ((ℓ + r) / 2), f x * g₀ (|ℓ - x| / γ) := by rfl

/-- Vote share $S_R(\ell, r) = \int_{(\ell+r)/2}^\infty f(x) g_0(|r - x|/\gamma)\,dx$
with abstentions governed by $g_0$ and loyalty $\gamma$. -/
noncomputable def voteShareRight (f g₀ : ℝ → ℝ) (γ ℓ r : ℝ) : ℝ :=
  ∫ x in Ici ((ℓ + r) / 2), f x * g₀ (|r - x| / γ)

lemma voteShareRight_def (f g₀ : ℝ → ℝ) (γ ℓ r : ℝ) :
    voteShareRight f g₀ γ ℓ r = ∫ x in Ici ((ℓ + r) / 2), f x * g₀ (|r - x| / γ) := by rfl

@[simp, grind =] lemma voteShareRight_apply (f g₀ : ℝ → ℝ) (γ ℓ r : ℝ) :
    voteShareRight f g₀ γ ℓ r = ∫ x in Ici ((ℓ + r) / 2), f x * g₀ (|r - x| / γ) := by rfl

/-- Explicit partial derivative formula for $\partial S_L / \partial \ell$ in the $x$-coordinate
(`eq:partial_S_L_partial_ell`, extended across $|r - \ell|$). -/
noncomputable def partialVoteShareLeft (f g₀ : ℝ → ℝ) (γ ℓ r : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * f ((ℓ + r) / 2) * g₀ (|r - ℓ| / (2 * γ)) +
    ∫ x in Iic ((ℓ + r) / 2), deriv f x * g₀ (|ℓ - x| / γ)

lemma partialVoteShareLeft_def (f g₀ : ℝ → ℝ) (γ ℓ r : ℝ) :
    partialVoteShareLeft f g₀ γ ℓ r =
      -(1 / 2 : ℝ) * f ((ℓ + r) / 2) * g₀ (|r - ℓ| / (2 * γ)) +
        ∫ x in Iic ((ℓ + r) / 2), deriv f x * g₀ (|ℓ - x| / γ) := by rfl

@[simp, grind =] lemma partialVoteShareLeft_apply (f g₀ : ℝ → ℝ) (γ ℓ r : ℝ) :
    partialVoteShareLeft f g₀ γ ℓ r =
      -(1 / 2 : ℝ) * f ((ℓ + r) / 2) * g₀ (|r - ℓ| / (2 * γ)) +
        ∫ x in Iic ((ℓ + r) / 2), deriv f x * g₀ (|ℓ - x| / γ) := by rfl

/-- Explicit partial derivative formula for $\partial S_L / \partial \ell$ in the substituted
$u = (\ell - x) / \gamma$ coordinate (`eq:partial_S_L_partial_ell0`). -/
noncomputable def partialVoteShareLeftSubst (f g₀ : ℝ → ℝ) (γ ℓ r : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * f ((ℓ + r) / 2) * g₀ ((r - ℓ) / (2 * γ)) +
    γ * ∫ u in Ici (-((r - ℓ) / (2 * γ))), deriv f (ℓ - γ * u) * g₀ |u|

lemma partialVoteShareLeftSubst_def (f g₀ : ℝ → ℝ) (γ ℓ r : ℝ) :
    partialVoteShareLeftSubst f g₀ γ ℓ r =
      -(1 / 2 : ℝ) * f ((ℓ + r) / 2) * g₀ ((r - ℓ) / (2 * γ)) +
        γ * ∫ u in Ici (-((r - ℓ) / (2 * γ))), deriv f (ℓ - γ * u) * g₀ |u| := by rfl

@[simp, grind =] lemma partialVoteShareLeftSubst_apply (f g₀ : ℝ → ℝ) (γ ℓ r : ℝ) :
    partialVoteShareLeftSubst f g₀ γ ℓ r =
      -(1 / 2 : ℝ) * f ((ℓ + r) / 2) * g₀ ((r - ℓ) / (2 * γ)) +
        γ * ∫ u in Ici (-((r - ℓ) / (2 * γ))), deriv f (ℓ - γ * u) * g₀ |u| := by rfl

/-- Explicit partial derivative formula for $\partial S_R / \partial r$ in the $x$-coordinate
(`eq:partial_S_R_partial_r`, extended across $|r - \ell|$). -/
noncomputable def partialVoteShareRight (f g₀ : ℝ → ℝ) (γ ℓ r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * f ((ℓ + r) / 2) * g₀ (|r - ℓ| / (2 * γ)) +
    ∫ x in Ici ((ℓ + r) / 2), deriv f x * g₀ (|r - x| / γ)

lemma partialVoteShareRight_def (f g₀ : ℝ → ℝ) (γ ℓ r : ℝ) :
    partialVoteShareRight f g₀ γ ℓ r =
      (1 / 2 : ℝ) * f ((ℓ + r) / 2) * g₀ (|r - ℓ| / (2 * γ)) +
        ∫ x in Ici ((ℓ + r) / 2), deriv f x * g₀ (|r - x| / γ) := by rfl

@[simp, grind =] lemma partialVoteShareRight_apply (f g₀ : ℝ → ℝ) (γ ℓ r : ℝ) :
    partialVoteShareRight f g₀ γ ℓ r =
      (1 / 2 : ℝ) * f ((ℓ + r) / 2) * g₀ (|r - ℓ| / (2 * γ)) +
        ∫ x in Ici ((ℓ + r) / 2), deriv f x * g₀ (|r - x| / γ) := by rfl

/-- Explicit partial derivative formula for $\partial S_R / \partial r$ in the substituted
$u = (x - r) / \gamma$ coordinate (`eq:partial_S_R_partial_r0`). -/
noncomputable def partialVoteShareRightSubst (f g₀ : ℝ → ℝ) (γ ℓ r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * f ((ℓ + r) / 2) * g₀ ((r - ℓ) / (2 * γ)) +
    γ * ∫ u in Ici (-((r - ℓ) / (2 * γ))), deriv f (r + γ * u) * g₀ |u|

lemma partialVoteShareRightSubst_def (f g₀ : ℝ → ℝ) (γ ℓ r : ℝ) :
    partialVoteShareRightSubst f g₀ γ ℓ r =
      (1 / 2 : ℝ) * f ((ℓ + r) / 2) * g₀ ((r - ℓ) / (2 * γ)) +
        γ * ∫ u in Ici (-((r - ℓ) / (2 * γ))), deriv f (r + γ * u) * g₀ |u| := by rfl

@[simp, grind =] lemma partialVoteShareRightSubst_apply (f g₀ : ℝ → ℝ) (γ ℓ r : ℝ) :
    partialVoteShareRightSubst f g₀ γ ℓ r =
      (1 / 2 : ℝ) * f ((ℓ + r) / 2) * g₀ ((r - ℓ) / (2 * γ)) +
        γ * ∫ u in Ici (-((r - ℓ) / (2 * γ))), deriv f (r + γ * u) * g₀ |u| := by rfl

end Papers.arxiv_2302_07993
