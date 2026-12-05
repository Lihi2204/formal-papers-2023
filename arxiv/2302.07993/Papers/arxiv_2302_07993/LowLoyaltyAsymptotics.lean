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

public import Papers.arxiv_2302_07993.Model
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Papers.arxiv_2302_07993.AbstentionCalculus
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.OrderClosed

/-!
# Low-Loyalty Asymptotics: Diagonal Repulsion and Shadowing

This module formalizes Sections 4.3–4.4 of `arXiv:2302.07993v2`
(`BBDH.tex`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Diagonal repulsion (Section 4.3, `\label{prop:R_repels}`)**: for $\gamma > 0$,
   $\partial S_L / \partial \ell (r, r) = -f(r)/2 + O(\gamma)$, so
   $\partial S_L / \partial \ell (r, r) \to -f(r)/2 < 0$ as $\gamma \to 0^+$, together with an
   explicit threshold $\gamma M' < f(r) / 2$ and left-sided continuity at the diagonal.
2. **Low-loyalty shadowing (Section 4.4, `\label{prop:SL_shadows_f}`)**: for fixed $\ell < r$,
   $S_L(\ell, r) \sim 2\gamma f(\ell)$ as $\gamma \to 0^+$, while
   $\gamma^{-1} \partial S_L / \partial \ell (\ell, r) \to 2 f'(\ell)$ as $\gamma \to 0^+$ (via
   quadratic decay of the boundary term and dominated convergence), yielding
   $\partial S_L / \partial \ell (\ell, r) \sim 2\gamma f'(\ell)$ when $f'(\ell) \ne 0$ and
   $\partial S_L / \partial \ell (\ell, r) = o(\gamma)$ when $f'(\ell) = 0$.
3. **Non-uniformity near the diagonal**: when $f'(r) > 0$, diagonal repulsion still forces
   $\partial S_L / \partial \ell (\ell, r) < 0$ for $\ell$ close to $r$, showing that
   $\gamma^{-1} \partial S_L / \partial \ell (\ell, r) \to 2 f'(\ell)$ cannot hold uniformly on
   $(r - \delta, r)$.

## Main declarations

- `Papers.«arxiv-2302.07993».partialVoteShareLeft_diag_eq`
- `Papers.«arxiv-2302.07993».tendsto_partialVoteShareLeft_left_at_diag`
- `Papers.«arxiv-2302.07993».tendsto_integral_Ici_deriv_sub_mul_kernel`
- `Papers.«arxiv-2302.07993».partialVoteShareLeft_diag_add_half_isBigO`
- `Papers.«arxiv-2302.07993».tendsto_partialVoteShareLeft_diag`
- `Papers.«arxiv-2302.07993».eventually_partialVoteShareLeft_diag_neg`
- `Papers.«arxiv-2302.07993».partialVoteShareLeft_diag_neg_of_bound`
- `Papers.«arxiv-2302.07993».tendsto_inv_mul_voteShareLeft`
- `Papers.«arxiv-2302.07993».isEquivalent_voteShareLeft`
- `Papers.«arxiv-2302.07993».boundary_partialVoteShareLeft_isBigO_sq`
- `Papers.«arxiv-2302.07993».tendsto_integral_Ici_deriv_sub_mul_kernel_abs`
- `Papers.«arxiv-2302.07993».tendsto_inv_mul_partialVoteShareLeft`
- `Papers.«arxiv-2302.07993».isEquivalent_partialVoteShareLeft_of_deriv_ne_zero`
- `Papers.«arxiv-2302.07993».partialVoteShareLeft_isLittleO_of_deriv_eq_zero`
- `Papers.«arxiv-2302.07993».eventually_partialVoteShareLeft_pos_of_deriv_pos`
- `Papers.«arxiv-2302.07993».eventually_partialVoteShareLeft_neg_of_deriv_neg`
- `Papers.«arxiv-2302.07993».exists_near_diag_neg_of_deriv_pos`
- `Papers.«arxiv-2302.07993».not_tendstoUniformlyOn_inv_mul_partialVoteShareLeft`

## Source correspondence

- `BBDH.tex` (`arXiv:2302.07993v2`, submitted 2023-02-15,
  updated 2023-10-23):
  - Section 4.3 (`\label{prop:R_repels}`): `partialVoteShareLeft_diag_eq`,
    `tendsto_partialVoteShareLeft_left_at_diag`, `tendsto_integral_Ici_deriv_sub_mul_kernel`,
    `partialVoteShareLeft_diag_add_half_isBigO`, `tendsto_partialVoteShareLeft_diag`,
    `eventually_partialVoteShareLeft_diag_neg`, `partialVoteShareLeft_diag_neg_of_bound`
  - Section 4.4 (`\label{prop:SL_shadows_f}`, `\label{eq:S_L_asymptotics}`,
    `\label{eq:S_L_prime_asymptotics}`, `\label{stop}`, non-uniformity remark):
    `tendsto_inv_mul_voteShareLeft`, `isEquivalent_voteShareLeft`,
    `boundary_partialVoteShareLeft_isBigO_sq`,
    `tendsto_integral_Ici_deriv_sub_mul_kernel_abs`, `tendsto_inv_mul_partialVoteShareLeft`,
    `isEquivalent_partialVoteShareLeft_of_deriv_ne_zero`,
    `partialVoteShareLeft_isLittleO_of_deriv_eq_zero`,
    `eventually_partialVoteShareLeft_pos_of_deriv_pos`,
    `eventually_partialVoteShareLeft_neg_of_deriv_neg`,
    `exists_near_diag_neg_of_deriv_pos`,
    `not_tendstoUniformlyOn_inv_mul_partialVoteShareLeft`

## Formalization notes

- Section 4.4 (`BBDH.tex` lines 443–454, `\label{eq:S_L_prime_asymptotics}`) writes
  $\partial S_L / \partial \ell (\ell, r) \sim 2\gamma f'(\ell)$ without requiring
  $f'(\ell) \ne 0$. When $f'(\ell) = 0$, the asymptotic equivalence fails (see
  `Papers.«arxiv-2302.07993».Errata` and `README.md` `## Formalization Notes`), and is
  replaced by the dichotomy `isEquivalent_partialVoteShareLeft_of_deriv_ne_zero` ($f'(\ell) \ne 0$)
  and `partialVoteShareLeft_isLittleO_of_deriv_eq_zero` ($f'(\ell) = 0$).
-/

public section

namespace Papers.arxiv_2302_07993

open Filter MeasureTheory Set Topology
open scoped Asymptotics Topology

/-! ### 1. Diagonal Repulsion -/

/-- Diagonal expression for the left candidate's vote-share derivative:
$\partial S_L / \partial \ell (r, r) = -f(r)/2 +
\gamma \int_0^\infty f'(r - \gamma u) g_0(u)\,du$ for $\gamma > 0$. -/
lemma partialVoteShareLeft_diag_eq (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) (r : ℝ) :
    partialVoteShareLeft f.pdf g.kernel γ r r =
      -(f.pdf r / 2) + γ * ∫ u in Ici (0 : ℝ), deriv f.pdf (r - γ * u) * g.kernel u := by
  rw [partialVoteShareLeft_eq_subst f g hγ le_rfl, partialVoteShareLeftSubst_apply]
  have hmid : (r + r) / 2 = r := by ring
  have hzero : (r - r) / (2 * γ) = 0 := by simp
  have hint :
      ∫ u in Ici (-((r - r) / (2 * γ))), deriv f.pdf (r - γ * u) * g.kernel |u| =
        ∫ u in Ici (0 : ℝ), deriv f.pdf (r - γ * u) * g.kernel u := by
    rw [hzero, neg_zero]
    refine setIntegral_congr_fun measurableSet_Ici fun u hu ↦ ?_
    rw [abs_of_nonneg hu]
  rw [hmid, hint, hzero, g.at_zero]
  ring

/-- Left-sided limit of $\ell \mapsto \partial S_L / \partial \ell (\ell, r)$ as
$\ell \to r^-$ equals the diagonal value $\partial S_L / \partial \ell (r, r)$ for
$\gamma > 0$. -/
lemma tendsto_partialVoteShareLeft_left_at_diag (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) (r : ℝ) :
    Tendsto (fun ℓ ↦ partialVoteShareLeft f.pdf g.kernel γ ℓ r)
      (𝓝[<] r) (𝓝 (partialVoteShareLeft f.pdf g.kernel γ r r)) := by
  have hcont : Continuous (fun ℓ ↦ partialVoteShareLeft f.pdf g.kernel γ ℓ r) :=
    (continuous_partialVoteShareLeft f g hγ).comp (continuous_id.prodMk continuous_const)
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma abs_integral_Ici_deriv_sub_mul_kernel_le (f : PositiveC1Density)
    (g : LoyaltyKernel) {M' : ℝ} (hM' : ∀ x, |deriv f.pdf x| ≤ M') (γ r : ℝ) :
    |∫ u in Ici (0 : ℝ), deriv f.pdf (r - γ * u) * g.kernel u| ≤ M' := by
  let μ : Measure ℝ := volume.restrict (Ici (0 : ℝ))
  have hcont_d : Continuous (fun u : ℝ ↦ deriv f.pdf (r - γ * u)) :=
    f.continuous_deriv.comp (continuous_const.sub (continuous_const.mul continuous_id))
  have hmeas : AEStronglyMeasurable (fun u ↦ deriv f.pdf (r - γ * u) * g.kernel u) μ :=
    (hcont_d.continuousOn.mul g.continuousOn).aestronglyMeasurable measurableSet_Ici
  have hdom : Integrable (fun u ↦ M' * g.kernel u) μ := g.integrableOn_Ici.const_mul M'
  have hint : Integrable (fun u ↦ deriv f.pdf (r - γ * u) * g.kernel u) μ := by
    refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ici fun u hu ↦ ?_)
    have hkn : 0 ≤ g.kernel u := g.nonneg hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hkn]
    exact mul_le_mul_of_nonneg_right (hM' _) hkn
  calc |∫ u in Ici (0 : ℝ), deriv f.pdf (r - γ * u) * g.kernel u|
      = ‖∫ u in Ici (0 : ℝ), deriv f.pdf (r - γ * u) * g.kernel u‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u in Ici (0 : ℝ), ‖deriv f.pdf (r - γ * u) * g.kernel u‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ici (0 : ℝ), M' * g.kernel u := by
        refine setIntegral_mono_on hint.norm hdom measurableSet_Ici fun u hu ↦ ?_
        have hkn : 0 ≤ g.kernel u := g.nonneg hu
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hkn]
        exact mul_le_mul_of_nonneg_right (hM' _) hkn
    _ = M' * ∫ u in Ici (0 : ℝ), g.kernel u := integral_const_mul _ _
    _ = M' := by rw [g.integral_eq_one, mul_one]

/-- Dominated convergence limit $\lim_{\gamma \to 0^+} \int_0^\infty f'(r - \gamma u)
g_0(u)\,du = f'(r)$. -/
lemma tendsto_integral_Ici_deriv_sub_mul_kernel (f : PositiveC1Density) (g : LoyaltyKernel)
    (r : ℝ) :
    Tendsto (fun γ : ℝ ↦ ∫ u in Ici (0 : ℝ), deriv f.pdf (r - γ * u) * g.kernel u)
      (𝓝[>] 0) (𝓝 (deriv f.pdf r)) := by
  obtain ⟨M', _, hM'⟩ := f.exists_deriv_bound_pos
  have hlim_val : ∫ u in Ici (0 : ℝ), deriv f.pdf r * g.kernel u = deriv f.pdf r := by
    rw [integral_const_mul, g.integral_eq_one, mul_one]
  rw [← hlim_val]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ M' * g.kernel u) ?_ ?_ (g.integrableOn_Ici.const_mul M') ?_
  · refine Eventually.of_forall fun γ ↦ ?_
    have hcont_d : ContinuousOn (fun u : ℝ ↦ deriv f.pdf (r - γ * u)) (Ici 0) :=
      (f.continuous_deriv.comp
        (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
    exact (hcont_d.mul g.continuousOn).aestronglyMeasurable measurableSet_Ici
  · refine Eventually.of_forall fun γ ↦ ae_restrict_of_forall_mem measurableSet_Ici fun u hu ↦ ?_
    have hkn : 0 ≤ g.kernel u := g.nonneg hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hkn]
    exact mul_le_mul_of_nonneg_right (hM' _) hkn
  · refine Eventually.of_forall fun u ↦ ?_
    have hcont : Continuous (fun γ : ℝ ↦ deriv f.pdf (r - γ * u) * g.kernel u) :=
      (f.continuous_deriv.comp (continuous_const.sub (continuous_id.mul continuous_const))).mul
        continuous_const
    simpa only [zero_mul, sub_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

/-- Asymptotic expansion $\partial S_L / \partial \ell (r, r) + f(r)/2 = O(\gamma)$
as $\gamma \to 0^+$. -/
lemma partialVoteShareLeft_diag_add_half_isBigO (f : PositiveC1Density) (g : LoyaltyKernel)
    (r : ℝ) :
    (fun γ : ℝ ↦ partialVoteShareLeft f.pdf g.kernel γ r r + f.pdf r / 2)
      =O[𝓝[>] 0] (fun γ ↦ γ) := by
  have hlim := tendsto_integral_Ici_deriv_sub_mul_kernel f g r
  have hmul :
      (fun γ : ℝ ↦ γ * ∫ u in Ici (0 : ℝ), deriv f.pdf (r - γ * u) * g.kernel u)
        =O[𝓝[>] 0] (fun γ ↦ γ * (1 : ℝ)) :=
    (Asymptotics.isBigO_refl (fun γ : ℝ ↦ γ) (𝓝[>] 0)).mul (hlim.isBigO_one ℝ)
  refine (hmul.congr' ?_ (Eventually.of_forall fun γ ↦ by dsimp only; rw [mul_one]))
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  rw [partialVoteShareLeft_diag_eq f g hγ r]
  ring

/-- Low-loyalty limit at the diagonal:
$\lim_{\gamma \to 0^+} \partial S_L / \partial \ell (r, r) = -f(r)/2$. -/
lemma tendsto_partialVoteShareLeft_diag (f : PositiveC1Density) (g : LoyaltyKernel) (r : ℝ) :
    Tendsto (fun γ : ℝ ↦ partialVoteShareLeft f.pdf g.kernel γ r r)
      (𝓝[>] 0) (𝓝 (-(f.pdf r / 2))) := by
  have h0 :
      Tendsto (fun γ : ℝ ↦ partialVoteShareLeft f.pdf g.kernel γ r r + f.pdf r / 2)
        (𝓝[>] 0) (𝓝 0) :=
    (partialVoteShareLeft_diag_add_half_isBigO f g r).trans_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  simpa using h0.sub_const (f.pdf r / 2)

/-- Diagonal repulsion for sufficiently small loyalty: $\partial S_L / \partial \ell (r, r) < 0$
eventually as $\gamma \to 0^+$. -/
lemma eventually_partialVoteShareLeft_diag_neg (f : PositiveC1Density) (g : LoyaltyKernel)
    (r : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), partialVoteShareLeft f.pdf g.kernel γ r r < 0 :=
  (tendsto_partialVoteShareLeft_diag f g r).eventually
    (Iio_mem_nhds (by linarith [f.pos r]))

/-- Explicit loyalty threshold for diagonal repulsion: if $|f'(x)| \le M'$ everywhere and
$\gamma M' < f(r) / 2$ with $\gamma > 0$, then $\partial S_L / \partial \ell (r, r) < 0$. -/
lemma partialVoteShareLeft_diag_neg_of_bound (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ M' r : ℝ} (hγ : 0 < γ) (hM' : ∀ x, |deriv f.pdf x| ≤ M')
    (hlt : γ * M' < f.pdf r / 2) :
    partialVoteShareLeft f.pdf g.kernel γ r r < 0 := by
  rw [partialVoteShareLeft_diag_eq f g hγ r]
  have hbound : ∫ u in Ici (0 : ℝ), deriv f.pdf (r - γ * u) * g.kernel u ≤ M' :=
    (le_abs_self _).trans (abs_integral_Ici_deriv_sub_mul_kernel_le f g hM' γ r)
  nlinarith

/-! ### 2. Low-Loyalty Shadowing -/

private lemma eventually_neg_div_le {a : ℝ} (ha : 0 < a) (u : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), -(a / (2 * γ)) ≤ u := by
  let δ : ℝ := a / (2 * (|u| + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  filter_upwards [Ioo_mem_nhdsGT hδ] with γ hγ
  have h1 : γ * (2 * (|u| + 1)) < a := by
    have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|u| + 1))).mp hγ.2
    linarith
  have h2 : |u| + 1 < a / (2 * γ) := by
    rw [lt_div_iff₀ (mul_pos two_pos hγ.1)]
    linarith
  have hu : -(|u| + 1) ≤ u := by linarith [neg_abs_le u]
  linarith

private lemma tendsto_integral_Ici_affine_mul_kernel_abs {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hbound : ∃ M : ℝ, ∀ x, |φ x| ≤ M) (g : LoyaltyKernel) {a : ℝ} (ha : 0 < a) (ℓ : ℝ) :
    Tendsto
      (fun γ : ℝ ↦ ∫ u in Ici (-(a / (2 * γ))), φ (ℓ - γ * u) * g.kernel |u|)
      (𝓝[>] 0) (𝓝 (2 * φ ℓ)) := by
  obtain ⟨M, hM⟩ := hbound
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  let F : ℝ → ℝ → ℝ :=
    fun γ u ↦ (Ici (-(a / (2 * γ)))).indicator (fun u ↦ φ (ℓ - γ * u) * g.kernel |u|) u
  have heq :
      (fun γ : ℝ ↦ ∫ u in Ici (-(a / (2 * γ))), φ (ℓ - γ * u) * g.kernel |u|) =
        fun γ ↦ ∫ u : ℝ, F γ u := by
    ext γ
    rw [MeasureTheory.integral_indicator measurableSet_Ici]
  rw [heq]
  have hlim_val : ∫ u : ℝ, φ ℓ * g.kernel |u| = 2 * φ ℓ := by
    rw [integral_const_mul, g.integral_abs_eq_two, mul_comm]
  rw [← hlim_val]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ M * g.kernel |u|) ?_ ?_ (g.integrable_abs.const_mul M) ?_
  · refine Eventually.of_forall fun γ ↦ ?_
    have hcont : Continuous (fun u ↦ φ (ℓ - γ * u) * g.kernel |u|) :=
      (hφ.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul g.continuous_abs
    exact hcont.aestronglyMeasurable.indicator measurableSet_Ici
  · refine Eventually.of_forall fun γ ↦ Eventually.of_forall fun u ↦ ?_
    have hkn : 0 ≤ g.kernel |u| := g.nonneg (abs_nonneg u)
    by_cases hu : u ∈ Ici (-(a / (2 * γ)))
    · dsimp only [F]
      rw [indicator_of_mem hu, Real.norm_eq_abs, abs_mul, abs_of_nonneg hkn]
      exact mul_le_mul_of_nonneg_right (hM _) hkn
    · dsimp only [F]
      rw [indicator_of_notMem hu, norm_zero]
      exact mul_nonneg hM0 hkn
  · refine Eventually.of_forall fun u ↦ ?_
    have hcont : Continuous (fun γ : ℝ ↦ φ (ℓ - γ * u) * g.kernel |u|) :=
      (hφ.comp (continuous_const.sub (continuous_id.mul continuous_const))).mul continuous_const
    have ht :
        Tendsto (fun γ : ℝ ↦ φ (ℓ - γ * u) * g.kernel |u|)
          (𝓝[>] 0) (𝓝 (φ ℓ * g.kernel |u|)) := by
      simpa only [zero_mul, sub_zero] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [eventually_neg_div_le ha u] with γ hγ
    dsimp only [F]
    rw [indicator_of_mem (mem_Ici.mpr hγ)]

private lemma isEquivalent_of_tendsto_inv_mul {F : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hlim : Tendsto (fun γ : ℝ ↦ γ⁻¹ * F γ) (𝓝[>] 0) (𝓝 c)) :
    F ~[𝓝[>] 0] (fun γ ↦ c * γ) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hmul : Tendsto (fun γ : ℝ ↦ c⁻¹ * (γ⁻¹ * F γ)) (𝓝[>] 0) (𝓝 1) := by
    simpa [inv_mul_cancel₀ hc] using (tendsto_const_nhds (x := c⁻¹)).mul hlim
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  change c⁻¹ * (γ⁻¹ * F γ) = F γ / (c * γ)
  field_simp [hγ.ne', hc]

/-- Scaled low-loyalty limit of the left vote share:
$\lim_{\gamma \to 0^+} \gamma^{-1} S_L(\ell, r) = 2 f(\ell)$ for fixed $\ell < r$. -/
lemma tendsto_inv_mul_voteShareLeft (f : PositiveC1Density) (g : LoyaltyKernel)
    {ℓ r : ℝ} (hℓr : ℓ < r) :
    Tendsto (fun γ : ℝ ↦ γ⁻¹ * voteShareLeft f.pdf g.kernel γ ℓ r)
      (𝓝[>] 0) (𝓝 (2 * f.pdf ℓ)) := by
  have ht := tendsto_integral_Ici_affine_mul_kernel_abs f.continuous f.bounded g
    (sub_pos.mpr hℓr) ℓ
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  rw [voteShareLeft_eq_subst f g hγ ℓ r, inv_mul_cancel_left₀ hγ.ne']

/-- Low-loyalty asymptotic equivalence $S_L(\ell, r) \sim 2 \gamma f(\ell)$ as
$\gamma \to 0^+$ for fixed $\ell < r$. -/
lemma isEquivalent_voteShareLeft (f : PositiveC1Density) (g : LoyaltyKernel)
    {ℓ r : ℝ} (hℓr : ℓ < r) :
    (fun γ : ℝ ↦ voteShareLeft f.pdf g.kernel γ ℓ r) ~[𝓝[>] 0] (fun γ ↦ 2 * γ * f.pdf ℓ) := by
  have hc : 2 * f.pdf ℓ ≠ 0 := by positivity [f.pos ℓ]
  have heq := isEquivalent_of_tendsto_inv_mul hc (tendsto_inv_mul_voteShareLeft f g hℓr)
  exact heq.congr_right (Eventually.of_forall fun γ ↦ by ring)

/-- Quadratic decay of the boundary term in $\partial S_L / \partial \ell (\ell, r)$ as
$\gamma \to 0^+$ for fixed $\ell < r$. -/
lemma boundary_partialVoteShareLeft_isBigO_sq (f : PositiveC1Density) (g : LoyaltyKernel)
    {ℓ r : ℝ} (hℓr : ℓ < r) :
    (fun γ : ℝ ↦ (1 / 2 : ℝ) * f.pdf ((ℓ + r) / 2) * g.kernel ((r - ℓ) / (2 * γ)))
      =O[𝓝[>] 0] (fun γ ↦ γ ^ (2 : ℕ)) := by
  have ha : 0 < r - ℓ := sub_pos.mpr hℓr
  have harg : Tendsto (fun γ : ℝ ↦ (r - ℓ) / (2 * γ)) (𝓝[>] 0) atTop := by
    have hmul := tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : 0 < (r - ℓ) / 2)
    refine hmul.congr fun γ ↦ ?_
    ring
  have hkernel :
      (fun γ : ℝ ↦ g.kernel ((r - ℓ) / (2 * γ)))
        =O[𝓝[>] 0] (fun γ : ℝ ↦ ((r - ℓ) / (2 * γ)) ^ (-2 : ℝ)) :=
    g.isBigO_inv_sq.comp_tendsto harg
  have hconst := hkernel.const_mul_left ((1 / 2 : ℝ) * f.pdf ((ℓ + r) / 2))
  have hrhs :
      (fun γ : ℝ ↦ ((r - ℓ) / (2 * γ)) ^ (-2 : ℝ)) =O[𝓝[>] 0] (fun γ ↦ γ ^ (2 : ℕ)) := by
    have hscale :
        (fun γ : ℝ ↦ (4 / (r - ℓ) ^ 2) * γ ^ (2 : ℕ)) =O[𝓝[>] 0] (fun γ ↦ γ ^ (2 : ℕ)) :=
      (Asymptotics.isBigO_refl (fun γ : ℝ ↦ γ ^ (2 : ℕ)) (𝓝[>] 0)).const_mul_left _
    refine hscale.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    have hpos : 0 ≤ (r - ℓ) / (2 * γ) := by positivity
    rw [Real.rpow_neg hpos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [ha.ne', hγ.ne']
    norm_num
  exact hconst.trans hrhs

/-- Dominated convergence limit
$\lim_{\gamma \to 0^+} \int_{-(r-\ell)/(2\gamma)}^\infty f'(\ell - \gamma u) g_0(|u|)\,du
= 2 f'(\ell)$ for fixed $\ell < r$. -/
lemma tendsto_integral_Ici_deriv_sub_mul_kernel_abs (f : PositiveC1Density) (g : LoyaltyKernel)
    {ℓ r : ℝ} (hℓr : ℓ < r) :
    Tendsto
      (fun γ : ℝ ↦ ∫ u in Ici (-((r - ℓ) / (2 * γ))), deriv f.pdf (ℓ - γ * u) * g.kernel |u|)
      (𝓝[>] 0) (𝓝 (2 * deriv f.pdf ℓ)) :=
  tendsto_integral_Ici_affine_mul_kernel_abs f.continuous_deriv f.deriv_bounded g
    (sub_pos.mpr hℓr) ℓ

/-- Sharp low-loyalty derivative limit
$\lim_{\gamma \to 0^+} \gamma^{-1} \frac{\partial S_L}{\partial \ell}(\ell, r) = 2 f'(\ell)$
for fixed $\ell < r$. -/
lemma tendsto_inv_mul_partialVoteShareLeft (f : PositiveC1Density) (g : LoyaltyKernel)
    {ℓ r : ℝ} (hℓr : ℓ < r) :
    Tendsto (fun γ : ℝ ↦ γ⁻¹ * partialVoteShareLeft f.pdf g.kernel γ ℓ r)
      (𝓝[>] 0) (𝓝 (2 * deriv f.pdf ℓ)) := by
  have hbdry :
      (fun γ : ℝ ↦
        γ⁻¹ * ((1 / 2 : ℝ) * f.pdf ((ℓ + r) / 2) * g.kernel ((r - ℓ) / (2 * γ))))
        =O[𝓝[>] 0] (fun γ ↦ γ⁻¹ * γ ^ (2 : ℕ)) :=
    (Asymptotics.isBigO_refl (fun γ : ℝ ↦ γ⁻¹) (𝓝[>] 0)).mul
      (boundary_partialVoteShareLeft_isBigO_sq f g hℓr)
  have hpow : Tendsto (fun γ : ℝ ↦ γ⁻¹ * γ ^ (2 : ℕ)) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    change γ = γ⁻¹ * γ ^ (2 : ℕ)
    field_simp [hγ.ne']
  have hbdry0 :
      Tendsto
        (fun γ : ℝ ↦
          γ⁻¹ * ((1 / 2 : ℝ) * f.pdf ((ℓ + r) / 2) * g.kernel ((r - ℓ) / (2 * γ))))
        (𝓝[>] 0) (𝓝 0) :=
    hbdry.trans_tendsto hpow
  have hint := tendsto_integral_Ici_deriv_sub_mul_kernel_abs f g hℓr
  have hsum :
      Tendsto
        (fun γ : ℝ ↦
          -(γ⁻¹ * ((1 / 2 : ℝ) * f.pdf ((ℓ + r) / 2) * g.kernel ((r - ℓ) / (2 * γ)))) +
            ∫ u in Ici (-((r - ℓ) / (2 * γ))), deriv f.pdf (ℓ - γ * u) * g.kernel |u|)
        (𝓝[>] 0) (𝓝 (-0 + 2 * deriv f.pdf ℓ)) :=
    hbdry0.neg.add hint
  rw [neg_zero, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  rw [partialVoteShareLeft_eq_subst f g hγ hℓr.le, partialVoteShareLeftSubst_apply]
  have h1 :
      γ⁻¹ * (-(1 / 2 : ℝ) * f.pdf ((ℓ + r) / 2) * g.kernel ((r - ℓ) / (2 * γ))) =
        -(γ⁻¹ * ((1 / 2 : ℝ) * f.pdf ((ℓ + r) / 2) * g.kernel ((r - ℓ) / (2 * γ)))) := by
    ring
  rw [mul_add, h1, inv_mul_cancel_left₀ hγ.ne']

/-- Low-loyalty derivative asymptotic equivalence
$\frac{\partial S_L}{\partial \ell}(\ell, r) \sim 2 \gamma f'(\ell)$ as $\gamma \to 0^+$
for fixed $\ell < r$ with $f'(\ell) \ne 0$. -/
lemma isEquivalent_partialVoteShareLeft_of_deriv_ne_zero (f : PositiveC1Density)
    (g : LoyaltyKernel) {ℓ r : ℝ} (hℓr : ℓ < r) (hderiv : deriv f.pdf ℓ ≠ 0) :
    (fun γ : ℝ ↦ partialVoteShareLeft f.pdf g.kernel γ ℓ r)
      ~[𝓝[>] 0] (fun γ ↦ 2 * γ * deriv f.pdf ℓ) := by
  have hc : 2 * deriv f.pdf ℓ ≠ 0 := mul_ne_zero two_ne_zero hderiv
  have heq := isEquivalent_of_tendsto_inv_mul hc (tendsto_inv_mul_partialVoteShareLeft f g hℓr)
  exact heq.congr_right (Eventually.of_forall fun γ ↦ by ring)

/-- When $\ell < r$ and $f'(\ell) = 0$, the derivative decays strictly faster than $\gamma$:
$\partial S_L / \partial \ell (\ell, r) = o(\gamma)$ as $\gamma \to 0^+$. -/
lemma partialVoteShareLeft_isLittleO_of_deriv_eq_zero (f : PositiveC1Density) (g : LoyaltyKernel)
    {ℓ r : ℝ} (hℓr : ℓ < r) (hderiv : deriv f.pdf ℓ = 0) :
    (fun γ : ℝ ↦ partialVoteShareLeft f.pdf g.kernel γ ℓ r) =o[𝓝[>] 0] (fun γ ↦ γ) := by
  have h0 : Tendsto (fun γ : ℝ ↦ γ⁻¹ * partialVoteShareLeft f.pdf g.kernel γ ℓ r)
      (𝓝[>] 0) (𝓝 0) := by
    simpa [hderiv] using tendsto_inv_mul_partialVoteShareLeft f g hℓr
  have hlo : (fun γ : ℝ ↦ γ⁻¹ * partialVoteShareLeft f.pdf g.kernel γ ℓ r)
      =o[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr h0
  have hmul : (fun γ : ℝ ↦ γ * (γ⁻¹ * partialVoteShareLeft f.pdf g.kernel γ ℓ r))
      =o[𝓝[>] 0] (fun γ ↦ γ * (1 : ℝ)) :=
    (Asymptotics.isBigO_refl (fun γ : ℝ ↦ γ) (𝓝[>] 0)).mul_isLittleO hlo
  refine hmul.congr' ?_ (Eventually.of_forall fun γ ↦ by dsimp only; rw [mul_one])
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  exact mul_inv_cancel_left₀ hγ.ne' _

/-- Sign corollary for shadowing: if $\ell < r$ and $f'(\ell) > 0$, then
$\partial S_L / \partial \ell (\ell, r) > 0$ for sufficiently small $\gamma > 0$. -/
lemma eventually_partialVoteShareLeft_pos_of_deriv_pos (f : PositiveC1Density)
    (g : LoyaltyKernel) {ℓ r : ℝ} (hℓr : ℓ < r) (hderiv : 0 < deriv f.pdf ℓ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < partialVoteShareLeft f.pdf g.kernel γ ℓ r := by
  have hev := (tendsto_inv_mul_partialVoteShareLeft f g hℓr).eventually
    (Ioi_mem_nhds (by linarith : 0 < 2 * deriv f.pdf ℓ))
  filter_upwards [hev, self_mem_nhdsWithin] with γ hpos (hγ : 0 < γ)
  have hmul := mul_pos hγ hpos
  rwa [mul_inv_cancel_left₀ hγ.ne'] at hmul

/-- Sign corollary for shadowing: if $\ell < r$ and $f'(\ell) < 0$, then
$\partial S_L / \partial \ell (\ell, r) < 0$ for sufficiently small $\gamma > 0$. -/
lemma eventually_partialVoteShareLeft_neg_of_deriv_neg (f : PositiveC1Density)
    (g : LoyaltyKernel) {ℓ r : ℝ} (hℓr : ℓ < r) (hderiv : deriv f.pdf ℓ < 0) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), partialVoteShareLeft f.pdf g.kernel γ ℓ r < 0 := by
  have hev := (tendsto_inv_mul_partialVoteShareLeft f g hℓr).eventually
    (Iio_mem_nhds (by linarith : 2 * deriv f.pdf ℓ < 0))
  filter_upwards [hev, self_mem_nhdsWithin] with γ hneg (hγ : 0 < γ)
  have hmul := mul_neg_of_pos_of_neg hγ hneg
  rwa [mul_inv_cancel_left₀ hγ.ne'] at hmul

/-! ### 3. Non-Uniformity Near the Diagonal -/

/-- For sufficiently small $\gamma > 0$, $\partial S_L / \partial \ell (\ell, r) < 0$ holds
on a left neighborhood of the diagonal $\ell = r$. -/
lemma eventually_near_diag_neg (f : PositiveC1Density) (g : LoyaltyKernel) (r : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      ∀ᶠ ℓ in 𝓝[<] r, partialVoteShareLeft f.pdf g.kernel γ ℓ r < 0 := by
  filter_upwards [eventually_partialVoteShareLeft_diag_neg f g r,
    self_mem_nhdsWithin] with γ hdiag (hγ : 0 < γ)
  exact (tendsto_partialVoteShareLeft_left_at_diag f g hγ r).eventually (Iio_mem_nhds hdiag)

/-- Even when $f'(r) > 0$, diagonal repulsion forces $\partial S_L / \partial \ell (\ell, r) < 0$
for some $\ell \in (r - \delta, r)$ with $f'(\ell) > 0$ whenever $\gamma > 0$ is sufficiently
small. -/
lemma exists_near_diag_neg_of_deriv_pos (f : PositiveC1Density) (g : LoyaltyKernel)
    {r : ℝ} (hr : 0 < deriv f.pdf r) :
    ∀ δ > 0, ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      ∃ ℓ ∈ Ioo (r - δ) r,
        partialVoteShareLeft f.pdf g.kernel γ ℓ r < 0 ∧ 0 < deriv f.pdf ℓ := by
  intro δ hδ
  have hderiv_near : ∀ᶠ ℓ in 𝓝[<] r, 0 < deriv f.pdf ℓ :=
    (f.continuous_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds hr)
  have hIoo : Ioo (r - δ) r ∈ 𝓝[<] r := Ioo_mem_nhdsLT (by linarith)
  filter_upwards [eventually_near_diag_neg f g r] with γ hneg
  have hall :
      ∀ᶠ ℓ in 𝓝[<] r,
        ℓ ∈ Ioo (r - δ) r ∧ partialVoteShareLeft f.pdf g.kernel γ ℓ r < 0 ∧
          0 < deriv f.pdf ℓ := by
    filter_upwards [hIoo, hneg, hderiv_near] with ℓ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  exact hall.exists

/-- Non-uniformity of the low-loyalty derivative limit near the diagonal: if $f'(r) > 0$,
then for every $\delta > 0$, $\gamma^{-1} \partial S_L / \partial \ell (\ell, r)$ does not
converge uniformly on $(r - \delta, r)$ to $2 f'(\ell)$ as $\gamma \to 0^+$. -/
lemma not_tendstoUniformlyOn_inv_mul_partialVoteShareLeft (f : PositiveC1Density)
    (g : LoyaltyKernel) {r : ℝ} (hr : 0 < deriv f.pdf r) {δ : ℝ} (hδ : 0 < δ) :
    ¬ TendstoUniformlyOn
        (fun γ ℓ ↦ γ⁻¹ * partialVoteShareLeft f.pdf g.kernel γ ℓ r)
        (fun ℓ ↦ 2 * deriv f.pdf ℓ) (𝓝[>] 0) (Ioo (r - δ) r) := by
  intro hunif
  have hcont_d :
      ∀ᶠ x in 𝓝 r, deriv f.pdf r / 2 < deriv f.pdf x :=
    f.continuous_deriv.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.mp hcont_d
  let δ' : ℝ := min δ ε₁
  have hδ' : 0 < δ' := lt_min hδ hε₁
  have hunif_eps := Metric.tendstoUniformlyOn_iff.mp hunif (deriv f.pdf r) hr
  have hnear := exists_near_diag_neg_of_deriv_pos f g hr δ' hδ'
  have hcomb :
      ∀ᶠ γ in 𝓝[>] (0 : ℝ),
        0 < γ ∧
          (∀ ℓ ∈ Ioo (r - δ) r,
            dist (2 * deriv f.pdf ℓ)
              (γ⁻¹ * partialVoteShareLeft f.pdf g.kernel γ ℓ r) < deriv f.pdf r) ∧
          (∃ ℓ ∈ Ioo (r - δ') r,
            partialVoteShareLeft f.pdf g.kernel γ ℓ r < 0 ∧ 0 < deriv f.pdf ℓ) := by
    filter_upwards [self_mem_nhdsWithin, hunif_eps, hnear] with γ hγ hdist hex
    exact ⟨hγ, hdist, hex⟩
  obtain ⟨γ, hγ, hdist_all, ℓ, hℓ_mem, hneg, _⟩ := hcomb.exists
  have hℓ_sub : ℓ ∈ Ioo (r - δ) r :=
    ⟨by linarith [hℓ_mem.1, min_le_left δ ε₁], hℓ_mem.2⟩
  have hℓ_ball : ℓ ∈ Metric.ball r ε₁ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hℓ_mem.2)]
    linarith [hℓ_mem.1, min_le_right δ ε₁]
  have hd_half : deriv f.pdf r / 2 < deriv f.pdf ℓ := hball hℓ_ball
  have hdist := hdist_all ℓ hℓ_sub
  rw [Real.dist_eq] at hdist
  have hneg_inv : γ⁻¹ * partialVoteShareLeft f.pdf g.kernel γ ℓ r < 0 :=
    mul_neg_of_pos_of_neg (inv_pos.mpr hγ) hneg
  have hgap :
      deriv f.pdf r <
        2 * deriv f.pdf ℓ - γ⁻¹ * partialVoteShareLeft f.pdf g.kernel γ ℓ r := by
    linarith
  linarith [le_abs_self
    (2 * deriv f.pdf ℓ - γ⁻¹ * partialVoteShareLeft f.pdf g.kernel γ ℓ r)]

end Papers.arxiv_2302_07993
