module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingemar Kaj, Carina F. Mugal, Rebekka
   Müller, "A Wright-Fisher graph model and the impact of directional selection on genetic
   variation", arXiv:2302.07542, https://arxiv.org/abs/2302.07542. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07542.GraphModel
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Scaled Fixation Factors, Scaled Detailed Balance, and Selection Skew Integrals

This module formalizes the large-population scaled fixation factor $\omega_\gamma$, the scaled
boundary detailed balance equations $\eta$, and the selection skew integral $K_\gamma$ from
Kaj, Mugal, and Müller (`arXiv:2302.07542`, Section 3.1). All theorems are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_07542.scaledFixationFactor`,
  `Papers.arxiv_2302_07542.scaledFixationFactor_neg`,
  `Papers.arxiv_2302_07542.tendsto_nat_mul_wfFixationProb`,
  `Papers.arxiv_2302_07542.wfFixationProb_sub_scaledFixationFactor_div_isBigO`,
  `Papers.arxiv_2302_07542.scaledFixationFactor_gt_two_mul`: scaled fixation factor
  $\omega_\gamma = \frac{2\gamma}{1 - e^{-2\gamma}}$ ($\omega_0 = 1$), symmetry
  $\omega_{-\gamma} = e^{-2\gamma} \omega_\gamma$, asymptotic expansion
  $q_\gamma(1/N) = \omega_\gamma / N + O(1/N^2)$, and strict lower bound $\omega_\gamma > 2\gamma$.
* `Papers.arxiv_2302_07542.IsScaledBoundaryDetailedBalance`: scaled detailed balance
  $\eta_v \lambda_{vu} \omega_{\gamma_{vu}} = \eta_u \lambda_{uv} \omega_{\gamma_{uv}}$,
  uniqueness on connected graphs, explicit Gibbs solution for reversible mutation rates and
  fitness landscapes, and three-cycle non-existence witnesses under cyclic selection or
  asymmetric neutral mutation.
* `Papers.arxiv_2302_07542.selectionSkewIntegral`,
  `Papers.arxiv_2302_07542.selectionSkewIntegral_le_eulerMascheroni_add_log`,
  `Papers.arxiv_2302_07542.abs_selectionSkewIntegral_le_one_add_log_of_scaledFixationFactor_le`,
  `Papers.arxiv_2302_07542.tendsto_selectionSkewIntegral_sub_log`,
  `Papers.arxiv_2302_07542.sum_jumpWeight_mul_selectionSkewIntegral_nonpos`: selection skew
  integral $K_\gamma = \omega_\gamma \int_0^1 (-\ln y)(e^{-2\gamma y} - e^{-2\gamma(1-y)})\,dy$,
  sharp linear and logarithmic bounds, asymptotic $K_\gamma - \ln(2\gamma) \to \gamma_e$, and the
  pair-symmetrized nonpositivity inequality.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2302.07542`, Section 3.1):
* `\label{def:omega}`, `\label{eq:symmetry_omega}`: `scaledFixationFactor`,
  `scaledFixationFactor_neg`, `tendsto_nat_mul_wfFixationProb`,
  `wfFixationProb_sub_scaledFixationFactor_div_isBigO`.
* `\label{def:detailed_balanceN}`, `\label{rm:neutral_evolution}`:
  `scaledEmbeddedRate`, `scaledEmbeddedGenerator`, `IsScaledBoundaryDetailedBalance`,
  `scaledJumpWeight`.
* `\label{prop:statapprox}`, `\label{rem:K}`: `selectionSkewIntegral` and its bounds/asymptotics.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Asymptotics
open scoped BigOperators

namespace Papers.arxiv_2302_07542

section ScaledFixation

/-- Scaled fixation probability factor $\omega_\gamma = \frac{2\gamma}{1 - e^{-2\gamma}}$ for
$\gamma \ne 0$ and $\omega_0 = 1$, satisfying $q_\gamma(1/N) = \omega_\gamma / N + O(1/N^2)$. -/
noncomputable def scaledFixationFactor (gamma : ℝ) : ℝ :=
  if gamma = 0 then 1 else (2 * gamma) / (1 - Real.exp (-2 * gamma))

@[simp]
lemma scaledFixationFactor_zero : scaledFixationFactor 0 = 1 := by
  simp [scaledFixationFactor]

lemma scaledFixationFactor_of_ne_zero {gamma : ℝ} (hg : gamma ≠ 0) :
    scaledFixationFactor gamma = (2 * gamma) / (1 - Real.exp (-2 * gamma)) := by
  simp [scaledFixationFactor, hg]

private lemma one_sub_exp_neg_two_mul_ne_zero {gamma : ℝ} (hg : gamma ≠ 0) :
    1 - Real.exp (-2 * gamma) ≠ 0 := by
  intro heq
  have hexp : Real.exp (-2 * gamma) = Real.exp 0 := by linarith [Real.exp_zero]
  exact hg (by linarith [Real.exp_injective hexp])

/-- Positivity $\omega_\gamma > 0$ for all $\gamma \in \mathbb{R}$. -/
theorem scaledFixationFactor_pos (gamma : ℝ) : 0 < scaledFixationFactor gamma := by
  rcases lt_trichotomy gamma 0 with hg | rfl | hg
  · rw [scaledFixationFactor_of_ne_zero hg.ne]
    exact div_pos_of_neg_of_neg (by linarith)
      (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by linarith)))
  · simp
  · rw [scaledFixationFactor_of_ne_zero hg.ne']
    exact div_pos (by linarith) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))

lemma scaledFixationFactor_ne_zero (gamma : ℝ) : scaledFixationFactor gamma ≠ 0 :=
  (scaledFixationFactor_pos gamma).ne'

/-- Symmetry relation $\omega_{-\gamma} = e^{-2\gamma} \omega_\gamma$. -/
theorem scaledFixationFactor_neg (gamma : ℝ) :
    scaledFixationFactor (-gamma) = Real.exp (-2 * gamma) * scaledFixationFactor gamma := by
  by_cases hg : gamma = 0
  · subst hg; simp
  · have hng : -gamma ≠ 0 := neg_ne_zero.mpr hg
    rw [scaledFixationFactor_of_ne_zero hng, scaledFixationFactor_of_ne_zero hg,
      mul_div_assoc', div_eq_div_iff (one_sub_exp_neg_two_mul_ne_zero hng)
        (one_sub_exp_neg_two_mul_ne_zero hg)]
    have h2ng : -2 * -gamma = 2 * gamma := by ring
    have hexp : Real.exp (-2 * gamma) * Real.exp (2 * gamma) = 1 := by
      rw [← Real.exp_add]; simp
    rw [h2ng]
    linear_combination 2 * gamma * hexp

lemma scaledFixationFactor_div_two_gamma_ge_one {gamma : ℝ} (hg : 0 < gamma) :
    1 ≤ scaledFixationFactor gamma / (2 * gamma) := by
  rw [scaledFixationFactor_of_ne_zero hg.ne', div_div, mul_comm (1 - Real.exp (-2 * gamma)),
    div_mul_cancel_left₀ (by linarith : (2 : ℝ) * gamma ≠ 0) _]
  have hden_pos : 0 < 1 - Real.exp (-2 * gamma) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  exact (one_le_inv₀ hden_pos).mpr (by linarith [Real.exp_pos (-2 * gamma)])

/-- Strict lower bound $2\gamma < \omega_\gamma$ for all $\gamma > 0$. -/
theorem scaledFixationFactor_gt_two_mul {gamma : ℝ} (hg : 0 < gamma) :
    2 * gamma < scaledFixationFactor gamma := by
  rw [scaledFixationFactor_of_ne_zero hg.ne']
  have hden_pos : 0 < 1 - Real.exp (-2 * gamma) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [lt_div_iff₀ hden_pos]
  nlinarith [Real.exp_pos (-2 * gamma)]

private lemma tendsto_inv_one_sub_exp_neg_two :
    Tendsto (fun gamma : ℝ ↦ (1 - Real.exp (-2 * gamma))⁻¹) atTop (𝓝 1) := by
  have hexp : Tendsto (fun gamma : ℝ ↦ Real.exp (-2 * gamma)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id)
  have hsub : Tendsto (fun gamma : ℝ ↦ 1 - Real.exp (-2 * gamma)) atTop (𝓝 (1 - 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  rw [sub_zero] at hsub
  simpa using hsub.inv₀ one_ne_zero

/-- Large-selection limit $\omega_\gamma / (2\gamma) \to 1$ as $\gamma \to +\infty$. -/
theorem tendsto_scaledFixationFactor_div_two_gamma :
    Tendsto (fun gamma : ℝ ↦ scaledFixationFactor gamma / (2 * gamma)) atTop (𝓝 1) := by
  refine tendsto_inv_one_sub_exp_neg_two.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with gamma hg
  rw [scaledFixationFactor_of_ne_zero hg.ne', div_div, mul_comm (1 - Real.exp (-2 * gamma)),
    div_mul_cancel_left₀ (by linarith : (2 : ℝ) * gamma ≠ 0) _]

private lemma abs_exp_sub_one_add_le {x : ℝ} (hx : x ≤ 1 / 2) :
    |Real.exp x - (1 + x)| ≤ 2 * x ^ 2 := by
  rw [abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
  have h1mx_pos : 0 < 1 - x := by linarith
  have hmul : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-x)]) (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hexp_le : Real.exp x ≤ 1 / (1 - x) := (le_div_iff₀' h1mx_pos).mpr hmul
  have hdiff : 1 / (1 - x) - (1 + x) = x ^ 2 / (1 - x) := by field_simp [h1mx_pos.ne']; ring
  have hdiv_le : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ h1mx_pos]; nlinarith [sq_nonneg x]
  linarith

/-- Quantitative large-$N$ expansion $q_\gamma(1/N) = \omega_\gamma / N + O(1/N^2)$ as
$N \to \infty$. -/
theorem wfFixationProb_sub_scaledFixationFactor_div_isBigO (gamma : ℝ) :
    (fun N : ℕ ↦ wfFixationProb gamma (1 / (N : ℝ)) - scaledFixationFactor gamma / (N : ℝ))
      =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) ^ 2)) := by
  by_cases hg : gamma = 0
  · subst hg
    refine (Asymptotics.isBigO_zero _ atTop).congr' ?_ EventuallyEq.rfl
    exact Filter.Eventually.of_forall fun N ↦ by
      simp [wfFixationProb_zero_param, scaledFixationFactor_zero]
  · have hden_ne := one_sub_exp_neg_two_mul_ne_zero hg
    have hden_pos : 0 < |1 - Real.exp (-2 * gamma)| := abs_pos.mpr hden_ne
    rw [Asymptotics.isBigO_iff]
    refine ⟨8 * gamma ^ 2 / |1 - Real.exp (-2 * gamma)|, ?_⟩
    filter_upwards [eventually_ge_atTop (⌈4 * |gamma|⌉₊ + 1)] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have h4g : 4 * |gamma| ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈4 * |gamma|⌉₊ ≤ N))
    set x : ℝ := -2 * gamma * (1 / (N : ℝ))
    have hx_le : x ≤ 1 / 2 := by
      have h2 : |x| = 2 * |gamma| / (N : ℝ) := by
        simp only [x, abs_mul, abs_neg, abs_div, abs_one,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hN_pos]
        ring
      have h3 : 2 * |gamma| / (N : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hN_pos]; linarith
      linarith [le_abs_self x]
    have hdiff : wfFixationProb gamma (1 / (N : ℝ)) - scaledFixationFactor gamma / (N : ℝ) =
        -(Real.exp x - (1 + x)) / (1 - Real.exp (-2 * gamma)) := by
      rw [wfFixationProb_of_ne_zero hg, scaledFixationFactor_of_ne_zero hg]
      simp only [x]; field_simp [hden_ne, hN_pos.ne']; ring
    rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2)]
    have hxsq : 2 * x ^ 2 = 8 * gamma ^ 2 * (1 / (N : ℝ) ^ 2) := by
      simp only [x]; field_simp [hN_pos.ne']; ring
    calc |Real.exp x - (1 + x)| / |1 - Real.exp (-2 * gamma)|
        ≤ (2 * x ^ 2) / |1 - Real.exp (-2 * gamma)| :=
          div_le_div_of_nonneg_right (abs_exp_sub_one_add_le hx_le) hden_pos.le
      _ = 8 * gamma ^ 2 / |1 - Real.exp (-2 * gamma)| * (1 / (N : ℝ) ^ 2) := by
          rw [hxsq]; ring

/-- Large-$N$ asymptotic $N q_\gamma(1/N) \to \omega_\gamma$ as $N \to \infty$. -/
theorem tendsto_nat_mul_wfFixationProb (gamma : ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * wfFixationProb gamma (1 / (N : ℝ)))
      atTop (𝓝 (scaledFixationFactor gamma)) := by
  have hbigO : (fun N : ℕ ↦ (N : ℝ) * wfFixationProb gamma (1 / (N : ℝ)) -
      scaledFixationFactor gamma) =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
    have hmul := (Asymptotics.isBigO_refl (fun N : ℕ ↦ (N : ℝ)) atTop).mul
      (wfFixationProb_sub_scaledFixationFactor_div_isBigO gamma)
    refine hmul.congr' ?_ ?_ <;>
      filter_upwards [eventually_ge_atTop 1] with N hN <;>
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega) <;>
      field_simp [hNpos.ne']
  have hzero : Tendsto (fun N : ℕ ↦ (N : ℝ) * wfFixationProb gamma (1 / (N : ℝ)) -
      scaledFixationFactor gamma) atTop (𝓝 0) :=
    hbigO.trans_tendsto tendsto_one_div_atTop_nhds_zero_nat
  simpa using hzero.add_const (scaledFixationFactor gamma)

end ScaledFixation

section ScaledDetailedBalance

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Scaled embedded jump rate $h_{uv} = \lambda_{uv} \omega_{\gamma_{uv}}$ for $u \ne v$. -/
noncomputable def scaledEmbeddedRate (lam gamma : V → V → ℝ) (u v : V) : ℝ :=
  if u = v then 0 else lam u v * scaledFixationFactor (gamma u v)

/-- Scaled embedded continuous-time Markov chain generator $\mathcal{H} = (h_{uv})$ on
$\mathcal{V}$. -/
noncomputable def scaledEmbeddedGenerator (lam gamma : V → V → ℝ) (u v : V) : ℝ :=
  if u = v then -(∑ w ∈ Finset.univ.erase u, scaledEmbeddedRate lam gamma u w)
  else scaledEmbeddedRate lam gamma u v

/-- Scaled boundary detailed balance:
$$\eta_v \lambda_{vu} \omega_{\gamma_{vu}} = \eta_u \lambda_{uv} \omega_{\gamma_{uv}},
\quad u \ne v,$$
with $\eta_u \ge 0$ and $\sum_{u \in \mathcal{V}} \eta_u = 1$. -/
def IsScaledBoundaryDetailedBalance (lam gamma : V → V → ℝ) (eta : V → ℝ) : Prop :=
  (∀ u, 0 ≤ eta u) ∧ (∑ u, eta u = 1) ∧
    ∀ u v, u ≠ v →
      eta v * lam v u * scaledFixationFactor (gamma v u) =
        eta u * lam u v * scaledFixationFactor (gamma u v)

/-- Stationarity $\sum_{u \in \mathcal{V}} \eta_u \mathcal{H}_{uv} = 0$ of a scaled detailed
balance distribution $\eta$. -/
theorem IsScaledBoundaryDetailedBalance.stationary_scaledEmbeddedGenerator
    {lam gamma : V → V → ℝ} {eta : V → ℝ}
    (hdb : IsScaledBoundaryDetailedBalance lam gamma eta) (v : V) :
    ∑ u : V, eta u * scaledEmbeddedGenerator lam gamma u v = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
  simp only [scaledEmbeddedGenerator, ↓reduceIte]
  have hrev : ∑ u ∈ Finset.univ.erase v,
      eta u * (if u = v then -(∑ w ∈ Finset.univ.erase u, scaledEmbeddedRate lam gamma u w)
        else scaledEmbeddedRate lam gamma u v) =
      ∑ u ∈ Finset.univ.erase v, eta v * scaledEmbeddedRate lam gamma v u := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huv : u ≠ v := Finset.ne_of_mem_erase hu
    simp only [huv, huv.symm, scaledEmbeddedRate, ↓reduceIte]
    simpa [mul_assoc] using hdb.2.2 v u huv.symm
  rw [hrev, ← Finset.mul_sum]; ring

/-- Strict positivity $\eta_u > 0$ for every vertex $u \in \mathcal{V}$ when the mutation graph is
irreducible and reversible. -/
theorem IsScaledBoundaryDetailedBalance.pos_of_irreducible
    {lam gamma : V → V → ℝ} {eta : V → ℝ}
    (hmut : IsIrreducibleReversibleMutation lam)
    (hdb : IsScaledBoundaryDetailedBalance lam gamma eta) (u : V) :
    0 < eta u := by
  have : Nonempty V := ⟨u⟩
  obtain ⟨w, hw_pos⟩ : ∃ w, 0 < eta w := by
    by_contra! hall
    linarith [Finset.sum_nonpos (s := Finset.univ) fun v _ ↦ hall v, hdb.2.1]
  have hreach : ∀ {a b : V}, (mutationSimpleGraph lam hmut.reversible).Reachable a b →
      0 < eta a → 0 < eta b := by
    intro a b hr ha
    rcases hr with ⟨p⟩
    induction p with
    | nil => exact ha
    | @cons y z _ hadj _ ih =>
      have hyz : y ≠ z := (mutationSimpleGraph lam hmut.reversible).ne_of_adj hadj
      have hlam_zy : 0 < lam z y := (hmut.reversible z y hyz.symm).mpr hadj.2
      have hpos_rhs : 0 < eta y * lam y z * scaledFixationFactor (gamma y z) :=
        mul_pos (mul_pos ha hadj.2) (scaledFixationFactor_pos _)
      rw [← hdb.2.2 y z hyz] at hpos_rhs
      have hfac_pos : 0 < lam z y * scaledFixationFactor (gamma z y) :=
        mul_pos hlam_zy (scaledFixationFactor_pos _)
      refine ih ?_
      by_contra! hle
      have : eta z * lam z y * scaledFixationFactor (gamma z y) ≤ 0 := by
        rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hle hfac_pos.le
      linarith
  exact hreach (hmut.connected_mutationSimpleGraph w u) hw_pos

/-- Uniqueness of the scaled detailed balance distribution $\eta$ on a connected mutation graph. -/
theorem IsScaledBoundaryDetailedBalance.unique_of_irreducible [Nonempty V]
    {lam gamma : V → V → ℝ} {eta₁ eta₂ : V → ℝ}
    (hmut : IsIrreducibleReversibleMutation lam)
    (hdb₁ : IsScaledBoundaryDetailedBalance lam gamma eta₁)
    (hdb₂ : IsScaledBoundaryDetailedBalance lam gamma eta₂) :
    eta₁ = eta₂ := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have h1_pos : 0 < eta₁ u₀ := hdb₁.pos_of_irreducible hmut u₀
  have h2_pos : 0 < eta₂ u₀ := hdb₂.pos_of_irreducible hmut u₀
  have hratio : ∀ u : V, eta₁ u / eta₁ u₀ = eta₂ u / eta₂ u₀ := by
    intro u
    have hreach : ∀ {a b : V}, (mutationSimpleGraph lam hmut.reversible).Reachable a b →
        eta₁ a / eta₁ u₀ = eta₂ a / eta₂ u₀ → eta₁ b / eta₁ u₀ = eta₂ b / eta₂ u₀ := by
      intro a b hr ha
      rcases hr with ⟨p⟩
      induction p with
      | nil => exact ha
      | @cons y z _ hadj _ ih =>
        have hyz : y ≠ z := (mutationSimpleGraph lam hmut.reversible).ne_of_adj hadj
        have hden : lam z y * scaledFixationFactor (gamma z y) ≠ 0 :=
          mul_ne_zero ((hmut.reversible z y hyz.symm).mpr hadj.2).ne'
            (scaledFixationFactor_ne_zero _)
        have hstep : ∀ {eta : V → ℝ}, IsScaledBoundaryDetailedBalance lam gamma eta →
            eta z = eta y * (lam y z * scaledFixationFactor (gamma y z)) /
              (lam z y * scaledFixationFactor (gamma z y)) := fun {eta} hdb ↦ by
          rw [eq_div_iff hden]; linarith [hdb.2.2 y z hyz,
            show eta z * (lam z y * scaledFixationFactor (gamma z y)) =
              eta z * lam z y * scaledFixationFactor (gamma z y) by ring]
        refine ih ?_
        rw [hstep hdb₁, hstep hdb₂]
        calc eta₁ y * (lam y z * scaledFixationFactor (gamma y z)) /
              (lam z y * scaledFixationFactor (gamma z y)) / eta₁ u₀
            = (eta₁ y / eta₁ u₀) * ((lam y z * scaledFixationFactor (gamma y z)) /
                (lam z y * scaledFixationFactor (gamma z y))) := by ring
          _ = (eta₂ y / eta₂ u₀) * ((lam y z * scaledFixationFactor (gamma y z)) /
                (lam z y * scaledFixationFactor (gamma z y))) := by rw [ha]
          _ = eta₂ y * (lam y z * scaledFixationFactor (gamma y z)) /
                (lam z y * scaledFixationFactor (gamma z y)) / eta₂ u₀ := by ring
    exact hreach (hmut.connected_mutationSimpleGraph u₀ u)
      (by rw [div_self h1_pos.ne', div_self h2_pos.ne'])
  have hsum : (∑ u : V, eta₁ u) / eta₁ u₀ = (∑ u : V, eta₂ u) / eta₂ u₀ := by
    rw [Finset.sum_div, Finset.sum_div]; exact Finset.sum_congr rfl fun u _ ↦ hratio u
  rw [hdb₁.2.1, hdb₂.2.1] at hsum
  have hu₀ : eta₁ u₀ = eta₂ u₀ := inv_injective (by simpa using hsum)
  ext u
  have hu := hratio u
  rw [hu₀] at hu
  exact (div_left_inj₀ h2_pos.ne').mp hu

/-- First-jump weight $\eta_u \lambda_{uv}$ under the scaled boundary distribution $\eta$. -/
def scaledJumpWeight (lam : V → V → ℝ) (eta : V → ℝ) (u v : V) : ℝ :=
  if u = v then 0 else eta u * lam u v

end

section

variable {V : Type*} [Fintype V]

/-- Explicit Gibbs scaled stationary boundary distribution
$\eta_u = \pi_u e^{2 F_u} / \sum_w \pi_w e^{2 F_w}$ for reversible mutation rates
$\pi_u \lambda_{uv} = \pi_v \lambda_{vu}$ and fitness selection $\gamma_{uv} = F_v - F_u$. -/
theorem IsScaledBoundaryDetailedBalance.exists_of_reversibleMutation_fitnessLandscape [Nonempty V]
    {lam : V → V → ℝ} {pi : V → ℝ}
    (hpi_pos : ∀ u, 0 < pi u)
    (hrev : ∀ u v, u ≠ v → pi u * lam u v = pi v * lam v u)
    (F : V → ℝ) :
    IsScaledBoundaryDetailedBalance lam (fitnessSelection F)
      (fun u ↦ pi u * Real.exp (2 * F u) / ∑ w : V, pi w * Real.exp (2 * F w)) := by
  set Z := ∑ w : V, pi w * Real.exp (2 * F w)
  have hZ : 0 < Z :=
    Finset.sum_pos (fun w _ ↦ mul_pos (hpi_pos w) (Real.exp_pos _)) Finset.univ_nonempty
  refine ⟨fun u ↦ div_nonneg (mul_pos (hpi_pos u) (Real.exp_pos _)).le hZ.le, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hZ.ne']
  · intro u v huv
    rw [isAntisymmetricSelection_fitnessSelection F v u, scaledFixationFactor_neg]
    have hexp :
        Real.exp (2 * F v) * Real.exp (-2 * fitnessSelection F u v) = Real.exp (2 * F u) := by
      rw [← Real.exp_add]; congr 1; simp only [fitnessSelection_def]; ring
    calc pi v * Real.exp (2 * F v) / Z * lam v u *
          (Real.exp (-2 * fitnessSelection F u v) * scaledFixationFactor (fitnessSelection F u v))
          = (pi v * lam v u) * (Real.exp (2 * F v) * Real.exp (-2 * fitnessSelection F u v)) / Z *
              scaledFixationFactor (fitnessSelection F u v) := by ring
      _ = (pi u * lam u v) * Real.exp (2 * F u) / Z *
            scaledFixationFactor (fitnessSelection F u v) := by rw [← hrev u v huv, hexp]
      _ = pi u * Real.exp (2 * F u) / Z * lam u v *
            scaledFixationFactor (fitnessSelection F u v) := by ring

/-- Explicit Gibbs scaled stationary boundary distribution $\eta_u = e^{2 F_u} / \sum_w e^{2 F_w}$
for symmetric mutation rates $\lambda_{uv} = \lambda_{vu}$ and fitness selection
$\gamma_{uv} = F_v - F_u$. -/
theorem IsScaledBoundaryDetailedBalance.exists_of_fitnessLandscape [Nonempty V]
    {lam : V → V → ℝ} (hsym : ∀ u v, lam u v = lam v u) (F : V → ℝ) :
    IsScaledBoundaryDetailedBalance lam (fitnessSelection F)
      (fun u ↦ Real.exp (2 * F u) / ∑ w : V, Real.exp (2 * F w)) := by
  simpa using IsScaledBoundaryDetailedBalance.exists_of_reversibleMutation_fitnessLandscape
    (pi := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) (fun u v _ ↦ by simpa using hsym u v) F

/-- Under scaled detailed balance and anti-symmetric selection, the reverse edge flow satisfies
$\eta_v \lambda_{vu} = \eta_u \lambda_{uv} e^{2\gamma_{uv}}$. -/
theorem IsScaledBoundaryDetailedBalance.reverse_mul_eq {lam gamma : V → V → ℝ} {eta : V → ℝ}
    (hdb : IsScaledBoundaryDetailedBalance lam gamma eta)
    (hanti : IsAntisymmetricSelection gamma) {u v : V} (huv : u ≠ v) :
    eta v * lam v u = eta u * lam u v * Real.exp (2 * gamma u v) := by
  have h1 : eta v * lam v u * Real.exp (-2 * gamma u v) * scaledFixationFactor (gamma u v) =
      eta u * lam u v * scaledFixationFactor (gamma u v) := by
    simpa [hanti v u, scaledFixationFactor_neg, mul_assoc] using hdb.2.2 u v huv
  have h2 := (mul_left_inj' (scaledFixationFactor_ne_zero (gamma u v))).mp h1
  calc eta v * lam v u =
        (eta v * lam v u * Real.exp (-2 * gamma u v)) * Real.exp (2 * gamma u v) := by
        rw [mul_assoc (eta v * lam v u), ← Real.exp_add]; simp
    _ = eta u * lam u v * Real.exp (2 * gamma u v) := by rw [h2]

/-- Under neutral evolution ($\gamma_{uv} = 0$ for all $u \ne v$), scaled detailed balance reduces
to $\eta_v \lambda_{vu} = \eta_u \lambda_{uv}$. -/
theorem IsScaledBoundaryDetailedBalance.neutral_iff {lam gamma : V → V → ℝ} {eta : V → ℝ}
    (hneut : ∀ u v, u ≠ v → gamma u v = 0) :
    IsScaledBoundaryDetailedBalance lam gamma eta ↔
      (∀ u, 0 ≤ eta u) ∧ (∑ u, eta u = 1) ∧
        ∀ u v, u ≠ v → eta v * lam v u = eta u * lam u v := by
  simp only [IsScaledBoundaryDetailedBalance]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun u v ↦
    imp_congr_right fun huv ↦ ?_
  rw [hneut u v huv, hneut v u huv.symm, scaledFixationFactor_zero, mul_one, mul_one]

/-- Non-existence of scaled detailed balance on a 3-cycle with symmetric unit mutation rates and
cyclic anti-symmetric selection. -/
theorem no_scaledBoundaryDetailedBalance_threeCycle_cyclicSelection :
    ∃ (lam gamma : Fin 3 → Fin 3 → ℝ),
      IsIrreducibleReversibleMutation lam ∧
      (∀ u v, lam u v = lam v u) ∧
      IsAntisymmetricSelection gamma ∧
      ¬ ∃ eta : Fin 3 → ℝ, IsScaledBoundaryDetailedBalance lam gamma eta := by
  let lam : Fin 3 → Fin 3 → ℝ := fun u v ↦ if u = v then 0 else 1
  let gamma : Fin 3 → Fin 3 → ℝ := fun u v ↦ if v = u + 1 then 1 else if u = v + 1 then -1 else 0
  have hmut : IsIrreducibleReversibleMutation lam := by
    refine ⟨fun u ↦ by simp [lam],
      fun u v ↦ by dsimp only [lam]; split_ifs <;> norm_num, ?_, ?_, ?_⟩
    · intro u; rw [totalMutationRate_def]; fin_cases u <;> simp [lam, Fin.sum_univ_three]
    · intro u v huv; simp [lam, huv, huv.symm]
    · intro u v
      by_cases huv : u = v
      · subst huv; exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨huv, by simp [lam, huv]⟩
  have hsym : ∀ u v, lam u v = lam v u := fun u v ↦ by
    by_cases huv : u = v <;> simp [lam, huv, eq_comm]
  have hanti : IsAntisymmetricSelection gamma := fun u v ↦ by
    fin_cases u <;> fin_cases v <;> simp [gamma]
  refine ⟨lam, gamma, hmut, hsym, hanti, ?_⟩
  rintro ⟨eta, hdb⟩
  have h0_pos : 0 < eta 0 := hdb.pos_of_irreducible hmut 0
  have h01 : eta 1 = eta 0 * Real.exp 2 := by
    simpa [lam, gamma] using hdb.reverse_mul_eq hanti (by decide : (0 : Fin 3) ≠ 1)
  have h12 : eta 2 = eta 1 * Real.exp 2 := by
    simpa [lam, gamma] using hdb.reverse_mul_eq hanti (by decide : (1 : Fin 3) ≠ 2)
  have h20 : eta 0 = eta 2 * Real.exp 2 := by
    simpa [lam, gamma] using hdb.reverse_mul_eq hanti (by decide : (2 : Fin 3) ≠ 0)
  have hcycle : eta 0 = eta 0 * Real.exp 6 := by
    calc eta 0 = eta 2 * Real.exp 2 := h20
      _ = (eta 1 * Real.exp 2) * Real.exp 2 := by rw [h12]
      _ = ((eta 0 * Real.exp 2) * Real.exp 2) * Real.exp 2 := by rw [h01]
      _ = eta 0 * Real.exp 6 := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; norm_num
  have hexp6 : (1 : ℝ) < Real.exp 6 := Real.one_lt_exp_iff.mpr (by norm_num)
  nlinarith

/-- Non-existence of scaled detailed balance on a 3-cycle with neutral selection and asymmetric
reversible mutation rates. -/
theorem no_scaledBoundaryDetailedBalance_threeCycle_asymmetricMutation :
    ∃ (lam : Fin 3 → Fin 3 → ℝ),
      IsIrreducibleReversibleMutation lam ∧
      ¬ ∃ eta : Fin 3 → ℝ, IsScaledBoundaryDetailedBalance lam (fun _ _ ↦ 0) eta := by
  let lam : Fin 3 → Fin 3 → ℝ := fun u v ↦ if u = v then 0 else if v = u + 1 then 2 else 1
  have hmut : IsIrreducibleReversibleMutation lam := by
    refine ⟨fun u ↦ by simp [lam],
      fun u v ↦ by dsimp only [lam]; split_ifs <;> norm_num, ?_, ?_, ?_⟩
    · intro u; rw [totalMutationRate_def]
      fin_cases u <;> simp [lam, Fin.sum_univ_three] <;> norm_num
    · intro u v huv
      have h1 : 0 < lam u v := by simp only [lam, huv, ↓reduceIte]; split_ifs <;> norm_num
      have h2 : 0 < lam v u := by simp only [lam, huv.symm, ↓reduceIte]; split_ifs <;> norm_num
      exact iff_of_true h1 h2
    · intro u v
      by_cases huv : u = v
      · subst huv; exact Relation.ReflTransGen.refl
      · refine Relation.ReflTransGen.single ⟨huv, ?_⟩
        simp only [lam, huv, ↓reduceIte]; split_ifs <;> norm_num
  refine ⟨lam, hmut, ?_⟩
  rintro ⟨eta, hdb⟩
  have h0_pos : 0 < eta 0 := hdb.pos_of_irreducible hmut 0
  have hbal := (IsScaledBoundaryDetailedBalance.neutral_iff (fun _ _ _ ↦ rfl)).mp hdb
  have h01 : eta 1 = eta 0 * 2 := by simpa [lam] using hbal.2.2 0 1 (by decide)
  have h12 : eta 2 = eta 1 * 2 := by simpa [lam] using hbal.2.2 1 2 (by decide)
  have h20 : eta 0 = eta 2 * 2 := by simpa [lam] using hbal.2.2 2 0 (by decide)
  linarith

end

end ScaledDetailedBalance

section SelectionSkewIntegral

/-- The selection skew integral
$$K_\gamma = \omega_\gamma \int_0^1 (-\ln y)\,(e^{-2\gamma y} - e^{-2\gamma(1-y)})\,dy$$
appearing in the large-$N$ normalization constant $\Omega_N$. -/
noncomputable def selectionSkewIntegral (gamma : ℝ) : ℝ :=
  scaledFixationFactor gamma *
    ∫ y in (0 : ℝ)..1, (-Real.log y) * (Real.exp (-2 * gamma * y) - Real.exp (-2 * gamma * (1 - y)))

private lemma intervalIntegrable_neg_log_mul_continuous (g : ℝ → ℝ) (hg : Continuous g)
    (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ (-Real.log y) * g y) volume a b := by
  have hlog : IntervalIntegrable (fun y : ℝ ↦ -Real.log y) volume a b :=
    intervalIntegral.intervalIntegrable_log'.neg
  simpa only [mul_comm] using hlog.continuousOn_mul hg.continuousOn

private lemma intervalIntegrable_skewIntegrand (gamma : ℝ) (a b : ℝ) :
    IntervalIntegrable
      (fun y : ℝ ↦ (-Real.log y) * (Real.exp (-2 * gamma * y) - Real.exp (-2 * gamma * (1 - y))))
      volume a b :=
  intervalIntegrable_neg_log_mul_continuous _
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))) a b

@[simp]
theorem selectionSkewIntegral_zero : selectionSkewIntegral 0 = 0 := by
  simp [selectionSkewIntegral]

/-- Oddness $K_{-\gamma} = -K_\gamma$. -/
theorem selectionSkewIntegral_neg (gamma : ℝ) :
    selectionSkewIntegral (-gamma) = -selectionSkewIntegral gamma := by
  unfold selectionSkewIntegral
  rw [scaledFixationFactor_neg, ← intervalIntegral.integral_const_mul,
    ← neg_mul, ← intervalIntegral.integral_const_mul]
  congr 1; ext y
  have hexp1 : Real.exp (-2 * gamma) * Real.exp (-2 * -gamma * y) =
      Real.exp (-2 * gamma * (1 - y)) := by rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-2 * gamma) * Real.exp (-2 * -gamma * (1 - y)) =
      Real.exp (-2 * gamma * y) := by rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-2 * gamma) * scaledFixationFactor gamma *
        ((-Real.log y) * (Real.exp (-2 * -gamma * y) - Real.exp (-2 * -gamma * (1 - y))))
        = scaledFixationFactor gamma * ((-Real.log y) *
            (Real.exp (-2 * gamma) * Real.exp (-2 * -gamma * y) -
              Real.exp (-2 * gamma) * Real.exp (-2 * -gamma * (1 - y)))) := by ring
    _ = -scaledFixationFactor gamma *
          ((-Real.log y) * (Real.exp (-2 * gamma * y) - Real.exp (-2 * gamma * (1 - y)))) := by
        rw [hexp1, hexp2]; ring

private lemma selectionSkewIntegral_half_eq (gamma : ℝ) :
    selectionSkewIntegral gamma =
      scaledFixationFactor gamma *
        ∫ y in (0 : ℝ)..(1 / 2 : ℝ),
          (Real.log (1 - y) - Real.log y) *
            (Real.exp (-2 * gamma * y) - Real.exp (-2 * gamma * (1 - y))) := by
  unfold selectionSkewIntegral; congr 1
  have h1 := intervalIntegrable_skewIntegrand gamma 0 (1 / 2)
  have h2 := intervalIntegrable_skewIntegrand gamma (1 / 2) 1
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hsub :
      (∫ y in (1 / 2 : ℝ)..1,
        (-Real.log y) * (Real.exp (-2 * gamma * y) - Real.exp (-2 * gamma * (1 - y)))) =
      ∫ y in (0 : ℝ)..(1 / 2 : ℝ),
        (-Real.log (1 - y)) * (Real.exp (-2 * gamma * (1 - y)) - Real.exp (-2 * gamma * y)) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun y : ℝ ↦ (-Real.log y) * (Real.exp (-2 * gamma * y) - Real.exp (-2 * gamma * (1 - y))))
      (1 : ℝ) (a := 0) (b := 1 / 2)
    rw [h12, sub_zero] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [show 1 - (1 - y) = y by ring]
  have h2' : IntervalIntegrable
      (fun y : ℝ ↦ (-Real.log (1 - y)) *
        (Real.exp (-2 * gamma * (1 - y)) - Real.exp (-2 * gamma * y))) volume 0 (1 / 2) := by
    have hcomp := (h2.comp_sub_left (1 : ℝ)).symm
    rw [sub_self, h12] at hcomp
    exact hcomp.congr fun y _ ↦ by rw [show 1 - (1 - y) = y by ring]
  rw [hsub, ← intervalIntegral.integral_add h1 h2']
  exact intervalIntegral.integral_congr fun y _ ↦ by ring

/-- Nonnegativity $K_\gamma \ge 0$ for $\gamma \ge 0$. -/
theorem selectionSkewIntegral_nonneg {gamma : ℝ} (hg : 0 ≤ gamma) :
    0 ≤ selectionSkewIntegral gamma := by
  rw [selectionSkewIntegral_half_eq]
  refine mul_nonneg (scaledFixationFactor_pos gamma).le ?_
  rw [intervalIntegral.integral_of_le (by norm_num)]
  refine setIntegral_nonneg measurableSet_Ioc fun y hy ↦ ?_
  exact mul_nonneg (sub_nonneg.mpr (Real.log_le_log hy.1 (by linarith [hy.2])))
    (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hy.2])))

/-- Nonpositivity $K_\gamma \le 0$ for $\gamma \le 0$. -/
theorem selectionSkewIntegral_nonpos {gamma : ℝ} (hg : gamma ≤ 0) :
    selectionSkewIntegral gamma ≤ 0 := by
  have h := selectionSkewIntegral_nonneg (neg_nonneg.mpr hg)
  rw [selectionSkewIntegral_neg] at h; linarith

private lemma tendsto_id_mul_log_nhdsNE_zero :
    Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[≠] 0) (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt |t|) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ 2 * Real.sqrt |t|) :=
      continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ 2 * Real.sqrt |t|) ?_ hlim
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht ht0
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have habs_pos : 0 < |t| := abs_pos.mpr ht0
  set u := Real.sqrt |t|
  have hu_pos : 0 < u := Real.sqrt_pos.mpr habs_pos
  have hu_sq : u ^ 2 = |t| := Real.sq_sqrt habs_pos.le
  have hlog_u : -Real.log |t| = 2 * (-Real.log u) := by rw [← hu_sq, Real.log_pow]; ring
  have hlog_bound : -Real.log u ≤ u⁻¹ := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
    rw [Real.log_inv] at h1; linarith [inv_pos.mpr hu_pos]
  rw [Real.norm_eq_abs, abs_mul, ← Real.log_abs,
    abs_of_nonpos (Real.log_nonpos habs_pos.le ht.le), hlog_u, ← hu_sq]
  calc u ^ 2 * (2 * -Real.log u) ≤ u ^ 2 * (2 * u⁻¹) := by nlinarith
    _ = 2 * u := by field_simp [hu_pos.ne']

private lemma integral_neg_log_mul_one_sub_two_mul :
    ∫ y in (0 : ℝ)..1, (-Real.log y) * (1 - 2 * y) = 1 / 2 := by
  have hlog : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  have hid_log : ∫ y in (0 : ℝ)..1, y * Real.log y = -(1 / 4) := by
    have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 * Real.log t - t ^ 2 / 4) (y * Real.log y) y := by
      intro y _
      by_cases hy0 : y = 0
      · subst hy0
        rw [hasDerivAt_iff_tendsto_slope]
        have hcongr : slope (fun t : ℝ ↦ t ^ 2 / 2 * Real.log t - t ^ 2 / 4) 0 =
            fun t : ℝ ↦ t / 2 * Real.log t - t / 4 := by
          ext t; by_cases ht : t = 0
          · simp [ht]
          · simp only [slope_def_field, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              zero_div, Real.log_zero, mul_zero, sub_self, sub_zero]; field_simp [ht]
        rw [hcongr]
        have ht2 := (tendsto_id_mul_log_nhdsNE_zero.div_const 2).sub
          (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.tendsto 0).div_const 4))
        simpa using ht2.congr fun t ↦ by simp only [id_eq]; ring
      · have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) y y := by
          convert ((hasDerivAt_pow 2 y).div_const 2) using 1; ring
        have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (y / 2) y := by
          convert ((hasDerivAt_pow 2 y).div_const 4) using 1; ring
        convert (h1.mul (Real.hasDerivAt_log hy0)).sub h2 using 1; field_simp [hy0]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (by simpa [mul_comm] using hlog.continuousOn_mul continuousOn_id)]; norm_num
  have h1 : IntervalIntegrable (fun y : ℝ ↦ -Real.log y) volume 0 1 := hlog.neg
  have h2 : IntervalIntegrable (fun y : ℝ ↦ 2 * (y * Real.log y)) volume 0 1 := by
    simpa [mul_comm] using (hlog.continuousOn_mul continuousOn_id).const_mul 2
  have heq : (fun y : ℝ ↦ (-Real.log y) * (1 - 2 * y)) =
      (fun y : ℝ ↦ (-Real.log y) + 2 * (y * Real.log y)) := by ext y; ring
  rw [heq, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, integral_log, hid_log]; norm_num

private lemma scaledFixationFactor_mul_exp_diff_le {gamma y : ℝ} (hg : 0 < gamma)
    (hy0 : 0 ≤ y) (hy12 : y ≤ 1 / 2) :
    scaledFixationFactor gamma *
      (Real.exp (-2 * gamma * y) - Real.exp (-2 * gamma * (1 - y))) ≤
      2 * gamma * (1 - 2 * y) := by
  rw [scaledFixationFactor_of_ne_zero hg.ne']
  have hden_pos : 0 < 1 - Real.exp (-2 * gamma) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  set u := 1 - 2 * y
  have hexp_lhs : Real.exp (-2 * gamma * y) - Real.exp (-2 * gamma * (1 - y)) =
      Real.exp (-gamma) * (Real.exp (gamma * u) - Real.exp (-(gamma * u))) := by
    rw [mul_sub (Real.exp (-gamma)), ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> (simp only [u]; ring)
  have hexp_rhs : 1 - Real.exp (-2 * gamma) =
      Real.exp (-gamma) * (Real.exp gamma - Real.exp (-gamma)) := by
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add]; simp only [neg_add_cancel, Real.exp_zero]
    congr 2; ring
  rw [hexp_lhs, hexp_rhs]
  by_cases hu0' : u = 0
  · rw [hu0']; simp
  · by_cases hu1' : u = 1
    · rw [hu1']; simp
    · have hpos_u : 0 < u := lt_of_le_of_ne (by linarith) (Ne.symm hu0')
      have hlt_u : u < 1 := lt_of_le_of_ne (by linarith) hu1'
      have hd1 : deriv (fun t : ℝ ↦ Real.exp (gamma * t) - Real.exp (-(gamma * t))) =
          fun t : ℝ ↦ gamma * Real.exp (gamma * t) + gamma * Real.exp (-(gamma * t)) := by
        ext t
        have h : HasDerivAt (fun s : ℝ ↦ Real.exp (gamma * s) - Real.exp (-(gamma * s)))
            (gamma * Real.exp (gamma * t) + gamma * Real.exp (-(gamma * t))) t := by
          convert (((hasDerivAt_id t).const_mul gamma).exp.sub
            ((hasDerivAt_id t).const_mul gamma).neg.exp) using 1
          · ext s; simp
          · simp; ring
        exact h.deriv
      have hd2 : ∀ x : ℝ, HasDerivAt
          (fun t : ℝ ↦ gamma * Real.exp (gamma * t) + gamma * Real.exp (-(gamma * t)))
          (gamma ^ 2 * (Real.exp (gamma * x) - Real.exp (-(gamma * x)))) x := fun x ↦ by
        convert ((((hasDerivAt_id x).const_mul gamma).exp.const_mul gamma).add
          (((hasDerivAt_id x).const_mul gamma).neg.exp.const_mul gamma)) using 1
        · ext s; simp
        · simp; ring
      have hconv : ConvexOn ℝ (Ici (0 : ℝ))
          (fun t : ℝ ↦ Real.exp (gamma * t) - Real.exp (-(gamma * t))) := by
        refine convexOn_of_deriv2_nonneg (convex_Ici 0) ?_ ?_ ?_ ?_
        · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
            (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousOn
        · intro x _
          exact (((hasDerivAt_id x).const_mul gamma).exp.sub
            ((hasDerivAt_id x).const_mul gamma).neg.exp).differentiableAt.differentiableWithinAt
        · rw [hd1]; exact fun x _ ↦ (hd2 x).differentiableAt.differentiableWithinAt
        · intro x hx
          simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
          rw [hd1, (hd2 x).deriv]
          have hx0 : 0 ≤ x := interior_subset hx
          exact mul_nonneg (sq_nonneg gamma) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
      have hsec := hconv.secant_mono_aux2 (x := 0) (y := u) (z := 1)
        (le_refl 0) (by norm_num) hpos_u hlt_u
      have h0 : Real.exp (gamma * 0) - Real.exp (-(gamma * 0)) = 0 := by simp
      simp only [h0, sub_zero, mul_one, div_one] at hsec
      rw [div_le_iff₀ hpos_u] at hsec
      have hfac_nn : 0 ≤ 2 * gamma * Real.exp (-gamma) := by positivity
      calc 2 * gamma * (Real.exp (-gamma) * (Real.exp (gamma * u) - Real.exp (-(gamma * u))))
          = (2 * gamma * Real.exp (-gamma)) * (Real.exp (gamma * u) - Real.exp (-(gamma * u))) :=
            by ring
        _ ≤ (2 * gamma * Real.exp (-gamma)) * ((Real.exp gamma - Real.exp (-gamma)) * u) :=
            mul_le_mul_of_nonneg_left hsec hfac_nn
        _ = 2 * gamma * u * (Real.exp (-gamma) * (Real.exp gamma - Real.exp (-gamma))) := by ring

/-- Linear upper bound $K_\gamma \le \gamma$ for all $\gamma \ge 0$. -/
theorem selectionSkewIntegral_le_self {gamma : ℝ} (hg : 0 ≤ gamma) :
    selectionSkewIntegral gamma ≤ gamma := by
  rcases eq_or_lt_of_le hg with rfl | hg_pos
  · simp
  · rw [selectionSkewIntegral_half_eq, ← intervalIntegral.integral_const_mul]
    have h1 := intervalIntegrable_neg_log_mul_continuous (fun y : ℝ ↦ 1 - 2 * y)
      (continuous_const.sub (continuous_const.mul continuous_id)) 0 (1 / 2)
    have h2 := intervalIntegrable_neg_log_mul_continuous (fun y : ℝ ↦ 1 - 2 * y)
      (continuous_const.sub (continuous_const.mul continuous_id)) (1 / 2) 1
    have h2' :
        IntervalIntegrable (fun y : ℝ ↦ (-Real.log (1 - y)) * (2 * y - 1)) volume 0 (1 / 2) := by
      have hcomp := (h2.comp_sub_left (1 : ℝ)).symm
      norm_num at hcomp
      exact hcomp.congr fun y _ ↦ by ring
    have hhalf_eq :
        2 * gamma * ∫ y in (0 : ℝ)..(1 / 2 : ℝ), (Real.log (1 - y) - Real.log y) * (1 - 2 * y) =
          gamma := by
      have hsub :
          (∫ y in (1 / 2 : ℝ)..1, (-Real.log y) * (1 - 2 * y)) =
          ∫ y in (0 : ℝ)..(1 / 2 : ℝ), (-Real.log (1 - y)) * (2 * y - 1) := by
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun y : ℝ ↦ (-Real.log y) * (1 - 2 * y)) (1 : ℝ) (a := 0) (b := 1 / 2)
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero] at hcomp; rw [← hcomp]
        exact intervalIntegral.integral_congr fun y _ ↦ by ring
      have hsum :
          (∫ y in (0 : ℝ)..(1 / 2 : ℝ), (Real.log (1 - y) - Real.log y) * (1 - 2 * y)) =
          ∫ y in (0 : ℝ)..1, (-Real.log y) * (1 - 2 * y) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hsub,
          ← intervalIntegral.integral_add h1 h2']
        exact intervalIntegral.integral_congr fun y _ ↦ by ring
      rw [hsum, integral_neg_log_mul_one_sub_two_mul]; ring
    calc
      ∫ y in (0 : ℝ)..(1 / 2 : ℝ),
          scaledFixationFactor gamma *
            ((Real.log (1 - y) - Real.log y) *
              (Real.exp (-2 * gamma * y) - Real.exp (-2 * gamma * (1 - y))))
          ≤ ∫ y in (0 : ℝ)..(1 / 2 : ℝ),
              2 * gamma * ((Real.log (1 - y) - Real.log y) * (1 - 2 * y)) := by
            refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun y hy ↦ ?_
            · have hcomp := ((intervalIntegrable_skewIntegrand gamma (1 / 2) 1).comp_sub_left
                (1 : ℝ)).symm
              norm_num at hcomp
              have hsk : IntervalIntegrable
                  (fun y : ℝ ↦ (-Real.log (1 - y)) *
                    (Real.exp (-2 * gamma * (1 - y)) - Real.exp (-2 * gamma * y)))
                  volume 0 (1 / 2) := hcomp.congr fun t _ ↦ by ring_nf
              exact ((intervalIntegrable_skewIntegrand gamma 0 (1 / 2)).add hsk).congr
                (fun t _ ↦ by ring) |>.const_mul _
            · exact (h1.add h2').congr (fun t _ ↦ by ring) |>.const_mul _
            · by_cases hy0 : y = 0
              · subst hy0; simp
              · have hlog : 0 ≤ Real.log (1 - y) - Real.log y := sub_nonneg.mpr
                  (Real.log_le_log (lt_of_le_of_ne hy.1 (Ne.symm hy0)) (by linarith [hy.2]))
                have hfac := scaledFixationFactor_mul_exp_diff_le hg_pos hy.1 hy.2; nlinarith
      _ = 2 * gamma *
            ∫ y in (0 : ℝ)..(1 / 2 : ℝ), (Real.log (1 - y) - Real.log y) * (1 - 2 * y) := by
          rw [intervalIntegral.integral_const_mul]
      _ = gamma := hhalf_eq

/-- Symmetric bound $|K_\gamma| \le |\gamma|$ for all $\gamma \in \mathbb{R}$. -/
theorem abs_selectionSkewIntegral_le_abs (gamma : ℝ) :
    |selectionSkewIntegral gamma| ≤ |gamma| := by
  rcases le_total 0 gamma with hg | hg
  · rw [abs_of_nonneg (selectionSkewIntegral_nonneg hg), abs_of_nonneg hg]
    exact selectionSkewIntegral_le_self hg
  · rw [abs_of_nonpos (selectionSkewIntegral_nonpos hg), abs_of_nonpos hg,
      ← selectionSkewIntegral_neg]
    exact selectionSkewIntegral_le_self (neg_nonneg.mpr hg)

private lemma integrableOn_log_mul_exp_neg_Ioi :
    IntegrableOn (fun t : ℝ ↦ Real.log t * Real.exp (-t)) (Ioi 0) := by
  have h := Real.eulerMascheroniConstant_eq_neg_integral_log
  by_contra hnot
  rw [integral_undef hnot, neg_zero] at h
  linarith [Real.one_half_lt_eulerMascheroniConstant]

private lemma neg_log_one_sub_div_nonneg {a t : ℝ} (ha : 0 < a) (ht0 : 0 ≤ t) (hta : t ≤ a) :
    0 ≤ -Real.log (1 - t / a) := by
  by_cases ht_top : t = a
  · subst ht_top; simp [div_self ha.ne']
  · have h1_pos : 0 < 1 - t / a := sub_pos.mpr ((div_lt_one ha).mpr (lt_of_le_of_ne hta ht_top))
    exact neg_nonneg.mpr (Real.log_nonpos h1_pos.le (sub_le_self _ (div_nonneg ht0 ha.le)))

private lemma integral_div_mul_exp_neg {x : ℝ} (hx : 0 < x) :
    (∫ t in (0 : ℝ)..x, (t / x) * Real.exp (-t)) = (1 - (1 + x) * Real.exp (-x)) / x := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t / x) * Real.exp (-t)) volume 0 x :=
    ((continuous_id.div_const _).mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable
      _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ -(s + 1) / x * Real.exp (-s))
    (fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(s + 1) / x) (-1 / x) t := by
        convert ((hasDerivAt_id t).add_const (1 : ℝ)).neg.div_const x using 1; ext s; simp
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (hasDerivAt_id t).neg.exp
      convert h1.mul h2 using 2; field_simp [hx.ne']; ring)
    hint
  rw [h]; simp only [zero_add, neg_zero, Real.exp_zero]; field_simp [hx.ne']; ring

private lemma intervalIntegrable_neg_log_one_sub_div_mul_exp {gamma : ℝ} (hg : 0 < gamma) :
    IntervalIntegrable
      (fun t : ℝ ↦ (-Real.log (1 - t / (2 * gamma))) * Real.exp (-t)) volume 0 (2 * gamma) := by
  have h2g : 0 < 2 * gamma := by linarith
  have h0 : IntervalIntegrable
      (fun y : ℝ ↦ (-Real.log y) * Real.exp (-2 * gamma * (1 - y))) volume 0 1 :=
    intervalIntegrable_neg_log_mul_continuous _
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))) 0 1
  have h1 : IntervalIntegrable
      (fun y : ℝ ↦ (-Real.log (1 - y)) * Real.exp (-2 * gamma * y)) volume 0 1 := by
    have hcomp := (h0.comp_sub_left (1 : ℝ)).symm
    norm_num at hcomp
    exact hcomp.congr fun y _ ↦ by ring_nf
  have h1' := h1.comp_mul_left (c := (2 * gamma)⁻¹)
  simp only [div_inv_eq_mul, zero_mul, one_mul] at h1'
  exact h1'.congr fun t _ ↦ by
    have hdiv : (2 * gamma)⁻¹ * t = t / (2 * gamma) := by ring
    rw [hdiv, show -2 * gamma * (t / (2 * gamma)) = -t by field_simp [h2g.ne']]

private lemma selectionSkewIntegral_eq_sub {gamma : ℝ} (hg : 0 < gamma) :
    selectionSkewIntegral gamma =
      Real.log (2 * gamma) +
        (1 / (1 - Real.exp (-2 * gamma))) *
          (Real.eulerMascheroniConstant +
            (∫ t in Ioi (2 * gamma), Real.log t * Real.exp (-t)) -
            ∫ t in (0 : ℝ)..(2 * gamma), (-Real.log (1 - t / (2 * gamma))) * Real.exp (-t)) := by
  have h2g_pos : 0 < 2 * gamma := by linarith
  have hden_pos : 0 < 1 - Real.exp (-2 * gamma) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsub1 :
      (∫ y in (0 : ℝ)..1, (-Real.log y) * Real.exp (-2 * gamma * y)) =
        (1 / (2 * gamma)) *
          ∫ t in (0 : ℝ)..(2 * gamma), (Real.log (2 * gamma) - Real.log t) * Real.exp (-t) := by
    have hcomp := intervalIntegral.mul_integral_comp_mul_left (2 * gamma)
      (f := fun t : ℝ ↦ (Real.log (2 * gamma) - Real.log t) * Real.exp (-t)) (a := 0) (b := 1)
    rw [mul_zero, mul_one] at hcomp
    rw [← hcomp, one_div, inv_mul_cancel_left₀ h2g_pos.ne']
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy0 _
    rw [Real.log_mul h2g_pos.ne' hy0, show -(2 * gamma * y) = -2 * gamma * y by ring]; ring
  have hsub2 :
      (∫ y in (0 : ℝ)..1, (-Real.log y) * Real.exp (-2 * gamma * (1 - y))) =
        (1 / (2 * gamma)) *
          ∫ t in (0 : ℝ)..(2 * gamma), (-Real.log (1 - t / (2 * gamma))) * Real.exp (-t) := by
    have hsym := intervalIntegral.integral_comp_sub_left
      (fun y : ℝ ↦ Real.log y * Real.exp (-2 * gamma * (1 - y))) (1 : ℝ) (a := 0) (b := 1)
    norm_num at hsym
    have hcomp := intervalIntegral.mul_integral_comp_mul_left (2 * gamma)
      (f := fun t : ℝ ↦ (-Real.log (1 - t / (2 * gamma))) * Real.exp (-t)) (a := 0) (b := 1)
    rw [mul_zero, mul_one] at hcomp
    rw [← hcomp, one_div, inv_mul_cancel_left₀ h2g_pos.ne']
    simp_rw [neg_mul]
    rw [intervalIntegral.integral_neg, ← hsym, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [mul_div_cancel_left₀ y h2g_pos.ne']
  have hint1 : IntervalIntegrable
      (fun y : ℝ ↦ (-Real.log y) * Real.exp (-2 * gamma * y)) volume 0 1 :=
    intervalIntegrable_neg_log_mul_continuous _
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)) 0 1
  have hint2 : IntervalIntegrable
      (fun y : ℝ ↦ (-Real.log y) * Real.exp (-2 * gamma * (1 - y))) volume 0 1 :=
    intervalIntegrable_neg_log_mul_continuous _
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))) 0 1
  have hint_log2g : IntervalIntegrable
      (fun t : ℝ ↦ Real.log (2 * gamma) * Real.exp (-t)) volume 0 (2 * gamma) :=
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 (2 * gamma)).const_mul _
  have hint_logt : IntervalIntegrable
      (fun t : ℝ ↦ Real.log t * Real.exp (-t)) volume 0 (2 * gamma) :=
    (intervalIntegral.intervalIntegrable_log'.continuousOn_mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).congr fun t _ ↦ by simp [mul_comm]
  have hlog2g_eval :
      (∫ t in (0 : ℝ)..(2 * gamma), Real.log (2 * gamma) * Real.exp (-t)) =
        Real.log (2 * gamma) * (1 - Real.exp (-2 * gamma)) := by
    rw [intervalIntegral.integral_const_mul]
    have h1 : ∀ t ∈ uIcc (0 : ℝ) (2 * gamma),
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := fun t _ ↦ by
      convert (hasDerivAt_id t).neg.exp.neg using 1
      · ext s; simp
      · simp
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 (2 * gamma))
    rw [h]; simp [sub_eq_add_neg, add_comm]
  have h_euler_split :
      (∫ t in (0 : ℝ)..(2 * gamma), -(Real.log t * Real.exp (-t))) =
        Real.eulerMascheroniConstant + ∫ t in Ioi (2 * gamma), Real.log t * Real.exp (-t) := by
    have hadd := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrableOn_log_mul_exp_neg_Ioi.mono_set Ioc_subset_Ioi_self)
      (integrableOn_log_mul_exp_neg_Ioi.mono_set (Ioi_subset_Ioi h2g_pos.le))
    rw [Ioc_union_Ioi_eq_Ioi h2g_pos.le] at hadd
    rw [Real.eulerMascheroniConstant_eq_neg_integral_log, hadd,
      intervalIntegral.integral_of_le h2g_pos.le]
    simp only [integral_neg]; ring
  unfold selectionSkewIntegral
  rw [scaledFixationFactor_of_ne_zero hg.ne']
  have heq :
      (fun y : ℝ ↦ (-Real.log y) * (Real.exp (-2 * gamma * y) - Real.exp (-2 * gamma * (1 - y)))) =
      (fun y : ℝ ↦ (-Real.log y) * Real.exp (-2 * gamma * y) -
        (-Real.log y) * Real.exp (-2 * gamma * (1 - y))) := by ext y; ring
  have heq_t :
      (∫ t in (0 : ℝ)..(2 * gamma), (Real.log (2 * gamma) - Real.log t) * Real.exp (-t)) =
      Real.log (2 * gamma) * (1 - Real.exp (-2 * gamma)) +
        (Real.eulerMascheroniConstant + ∫ t in Ioi (2 * gamma), Real.log t * Real.exp (-t)) := by
    have hsplit : (fun t : ℝ ↦ (Real.log (2 * gamma) - Real.log t) * Real.exp (-t)) =
        (fun t : ℝ ↦ (fun s ↦ Real.log (2 * gamma) * Real.exp (-s)) t +
          (-fun s ↦ Real.log s * Real.exp (-s)) t) := by ext t; simp only [Pi.neg_apply]; ring
    rw [hsplit, intervalIntegral.integral_add hint_log2g hint_logt.neg]
    simp only [Pi.neg_apply]; rw [hlog2g_eval, h_euler_split]
  rw [heq, intervalIntegral.integral_sub hint1 hint2, hsub1, hsub2, heq_t]
  set D := 1 - Real.exp (-2 * gamma)
  set I1 := ∫ t in Ioi (2 * gamma), Real.log t * Real.exp (-t)
  set I2 := ∫ t in (0 : ℝ)..(2 * gamma), (-Real.log (1 - t / (2 * gamma))) * Real.exp (-t)
  have hD : D ≠ 0 := hden_pos.ne'
  field_simp [h2g_pos.ne', hD]; ring

private lemma tendsto_id_mul_exp_neg_atTop :
    Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ 2 / t) ?_
    (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.le (Real.exp_pos _).le),
    Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos t) ht]
  have hexp := Real.sum_le_exp_of_nonneg ht.le 3
  simp [Finset.sum_range_succ, Nat.factorial] at hexp; nlinarith

/-- Logarithmic upper bound $K_\gamma \le \gamma_e + \ln(2\gamma)$ for $\gamma \ge 1$, where
$\gamma_e = \text{Real.eulerMascheroniConstant}$. -/
theorem selectionSkewIntegral_le_eulerMascheroni_add_log {gamma : ℝ} (hg : 1 ≤ gamma) :
    selectionSkewIntegral gamma ≤ Real.eulerMascheroniConstant + Real.log (2 * gamma) := by
  have hg_pos : 0 < gamma := by linarith
  have h2g_pos : 0 < 2 * gamma := by linarith
  have hden_pos : 0 < 1 - Real.exp (-2 * gamma) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h_tail :
      (∫ t in Ioi (2 * gamma), Real.log t * Real.exp (-t)) ≤
        Real.exp (-2 * gamma) * (Real.log (2 * gamma) + 1 / (2 * gamma)) := by
    let gDom : ℝ → ℝ :=
      fun t ↦ (Real.log (2 * gamma) + (t - 2 * gamma) / (2 * gamma)) * Real.exp (-t)
    have hgDom_cont : Continuous gDom :=
      (continuous_const.add ((continuous_id.sub continuous_const).div_const _)).mul
        (Real.continuous_exp.comp continuous_neg)
    have hgDom_nn : ∀ t ∈ Ioi (2 * gamma), 0 ≤ gDom t := fun t ht ↦
      mul_nonneg (add_nonneg (Real.log_nonneg (by linarith))
        (div_nonneg (by linarith [ht.out]) h2g_pos.le)) (Real.exp_pos _).le
    have hftc : Tendsto (fun b : ℝ ↦ ∫ t in (2 * gamma)..b, gDom t)
        atTop (𝓝 (Real.exp (-2 * gamma) * (Real.log (2 * gamma) + 1 / (2 * gamma)))) := by
      have heq_int : ∀ b : ℝ,
          (∫ t in (2 * gamma)..b, gDom t) =
          (-Real.exp (-b) * (Real.log (2 * gamma) + (b - 2 * gamma + 1) / (2 * gamma))) -
            (-Real.exp (-2 * gamma) * (Real.log (2 * gamma) + 1 / (2 * gamma))) := fun b ↦ by
        convert intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ ↦ -Real.exp (-s) *
            (Real.log (2 * gamma) + (s - 2 * gamma + 1) / (2 * gamma)))
          (fun t _ ↦ by
            have h1 : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := by
              convert (hasDerivAt_id t).neg.exp.neg using 1
              · ext s; simp
              · simp
            have h2 : HasDerivAt
                (fun s : ℝ ↦ Real.log (2 * gamma) + (s - 2 * gamma + 1) / (2 * gamma))
                (1 / (2 * gamma)) t := by
              convert (hasDerivAt_const t (Real.log (2 * gamma))).add
                ((((hasDerivAt_id t).sub_const (2 * gamma)).add_const (1 : ℝ)).div_const
                  (2 * gamma)) using 1
              · ext s; simp only [Pi.add_apply, id_eq]
              · ring
            convert h1.mul h2 using 2; dsimp only [gDom]; field_simp [h2g_pos.ne']; ring)
          (hgDom_cont.intervalIntegrable (2 * gamma) b) using 1
        field_simp [h2g_pos.ne']; ring
      simp_rw [heq_int]
      have hlim0 : Tendsto
          (fun b : ℝ ↦ -Real.exp (-b) *
            (Real.log (2 * gamma) + (b - 2 * gamma + 1) / (2 * gamma)))
          atTop (𝓝 0) := by
        have hexp_0 : Tendsto (fun b : ℝ ↦ Real.exp (-b)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        have hlin : (fun b : ℝ ↦
            -Real.exp (-b) * (Real.log (2 * gamma) + (b - 2 * gamma + 1) / (2 * gamma))) =
            (fun b : ℝ ↦ (-Real.log (2 * gamma) + (2 * gamma - 1) / (2 * gamma)) * Real.exp (-b) +
              (-1 / (2 * gamma)) * (b * Real.exp (-b))) := by
          ext b; field_simp [h2g_pos.ne']; ring
        rw [hlin]
        simpa using (hexp_0.const_mul _).add (tendsto_id_mul_exp_neg_atTop.const_mul _)
      convert hlim0.sub_const
        (-Real.exp (-2 * gamma) * (Real.log (2 * gamma) + 1 / (2 * gamma))) using 1
      simp only [zero_sub, neg_mul, neg_neg]
    have hftc_norm : Tendsto (fun b : ℝ ↦ ∫ t in (2 * gamma)..b, ‖gDom t‖)
        atTop (𝓝 (Real.exp (-2 * gamma) * (Real.log (2 * gamma) + 1 / (2 * gamma)))) := by
      refine hftc.congr' ?_
      filter_upwards [eventually_ge_atTop (2 * gamma)] with b hb
      rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hgDom_nn t ht.1)]
    have hint_dom : IntegrableOn gDom (Ioi (2 * gamma)) :=
      integrableOn_Ioi_of_intervalIntegral_norm_tendsto _ (2 * gamma)
        (fun _ ↦ hgDom_cont.integrableOn_Ioc) tendsto_id hftc_norm
    have hle : (∫ t in Ioi (2 * gamma), Real.log t * Real.exp (-t)) ≤
        ∫ t in Ioi (2 * gamma), gDom t := by
      refine setIntegral_mono_on
        (integrableOn_log_mul_exp_neg_Ioi.mono_set (Ioi_subset_Ioi h2g_pos.le))
        hint_dom measurableSet_Ioi fun t ht ↦ ?_
      have h1 := Real.log_le_sub_one_of_pos (div_pos (h2g_pos.trans ht) h2g_pos)
      rw [Real.log_div (h2g_pos.trans ht).ne' h2g_pos.ne'] at h1
      have h2 : t / (2 * gamma) - 1 = (t - 2 * gamma) / (2 * gamma) := by field_simp [h2g_pos.ne']
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    exact hle.trans_eq (tendsto_nhds_unique
      (intervalIntegral_tendsto_integral_Ioi (2 * gamma) hint_dom tendsto_id) hftc)
  rw [selectionSkewIntegral_eq_sub hg_pos, add_comm (Real.log (2 * gamma)), add_le_add_iff_right,
    one_div, inv_mul_le_iff₀ hden_pos]
  set x := 2 * gamma
  have hx2 : 2 ≤ x := by linarith
  have hx_pos : 0 < x := h2g_pos
  have h_lower :
      (1 - (1 + x) * Real.exp (-x)) / x ≤
        ∫ t in (0 : ℝ)..x, (-Real.log (1 - t / x)) * Real.exp (-t) := by
    have hint_lin : IntervalIntegrable (fun t : ℝ ↦ (t / x) * Real.exp (-t)) volume 0 x :=
      ((continuous_id.div_const _).mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable
        _ _
    rw [← integral_div_mul_exp_neg hx_pos, intervalIntegral.integral_of_le hx_pos.le,
      intervalIntegral.integral_of_le hx_pos.le,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_mono_on (hint_lin.1.mono_set Ioo_subset_Ioc_self)
      ((intervalIntegrable_neg_log_one_sub_div_mul_exp hg_pos).1.mono_set Ioo_subset_Ioc_self)
      measurableSet_Ioo fun t ht ↦ ?_
    have h1_pos : 0 < 1 - t / x := sub_pos.mpr ((div_lt_one hx_pos).mpr ht.2)
    exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos h1_pos])
      (Real.exp_pos _).le
  have hlogx_le : Real.log x ≤ x / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < x / 2)
    have h2 : Real.log x = Real.log (x / 2) + Real.log 2 := by
      rw [← Real.log_mul (by linarith) two_ne_zero]; ring_nf
    linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hexp_bound : Real.exp x ≥ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 +
      x ^ 5 / 120 + x ^ 6 / 720 := by
    have h := Real.sum_le_exp_of_nonneg hx_pos.le 7
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have h_eul_ub := Real.eulerMascheroniConstant_lt_two_thirds
  have h_rem :
      x * Real.exp (-x) * (Real.log x + 2 / x + Real.eulerMascheroniConstant + 1) ≤ 1 := by
    rw [Real.exp_neg, mul_comm x (Real.exp x)⁻¹, mul_assoc,
      inv_mul_le_iff₀ (Real.exp_pos x), mul_one]
    have hprod : x * (Real.log x + 2 / x + Real.eulerMascheroniConstant + 1) ≤
        x * (x / 2 + 2 / 2 + 2 / 3 + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ hx_pos.le
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) zero_lt_two hx2]
    have hpoly : x * (x / 2 + 2 / 2 + 2 / 3 + 1) ≤
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 := by
      nlinarith [sq_nonneg (x - 2), sq_nonneg x, sq_nonneg (x ^ 2)]
    linarith
  have h_combined :
      Real.exp (-x) * (Real.log x + 1 / x) + Real.exp (-x) * Real.eulerMascheroniConstant ≤
        (1 - (1 + x) * Real.exp (-x)) / x := by
    rw [le_div_iff₀ hx_pos]
    have h1 :
        (Real.exp (-x) * (Real.log x + 1 / x) + Real.exp (-x) * Real.eulerMascheroniConstant) * x +
          (1 + x) * Real.exp (-x) =
        x * Real.exp (-x) * (Real.log x + 2 / x + Real.eulerMascheroniConstant + 1) := by
      field_simp [hx_pos.ne']; ring
    linarith
  have hexp_x : Real.exp (-2 * gamma) = Real.exp (-x) := by congr 1; simp only [x]; ring
  rw [hexp_x] at h_tail ⊢; linarith

/-- Sharpness bridge $|K_\gamma| \le 1 + \ln N$ whenever $N \ge 1$ dominates both
$\omega_\gamma$ and $\omega_{-\gamma}$. -/
theorem abs_selectionSkewIntegral_le_one_add_log_of_scaledFixationFactor_le
    {gamma N : ℝ} (hN1 : 1 ≤ N)
    (hpos : scaledFixationFactor gamma ≤ N)
    (hneg : scaledFixationFactor (-gamma) ≤ N) :
    |selectionSkewIntegral gamma| ≤ 1 + Real.log N := by
  set g := |gamma|
  have hK_eq : |selectionSkewIntegral gamma| = selectionSkewIntegral g := by
    rcases le_total 0 gamma with hg | hg
    · simp only [g, abs_of_nonneg hg, abs_of_nonneg (selectionSkewIntegral_nonneg hg)]
    · simp only [g, abs_of_nonpos hg, abs_of_nonpos (selectionSkewIntegral_nonpos hg),
        selectionSkewIntegral_neg]
  have hω_le : scaledFixationFactor g ≤ N := by
    rcases le_total 0 gamma with hg | hg
    · simpa [g, abs_of_nonneg hg] using hpos
    · simpa [g, abs_of_nonpos hg] using hneg
  by_cases hg1 : g ≤ 1
  · linarith [abs_selectionSkewIntegral_le_abs gamma, Real.log_nonneg hN1]
  · push Not at hg1
    have h2g_lt : 2 * g < N := (scaledFixationFactor_gt_two_mul (by linarith)).trans_le hω_le
    have hlog_le : Real.log (2 * g) ≤ Real.log N := Real.log_le_log (by linarith) h2g_lt.le
    have heul : Real.eulerMascheroniConstant < 1 :=
      Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)
    rw [hK_eq]
    linarith [selectionSkewIntegral_le_eulerMascheroni_add_log hg1.le]

/-- Large-selection asymptotic $\lim_{\gamma \to \infty} (K_\gamma - \ln(2\gamma)) = \gamma_e$. -/
theorem tendsto_selectionSkewIntegral_sub_log :
    Tendsto (fun gamma : ℝ ↦ selectionSkewIntegral gamma - Real.log (2 * gamma))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  have h_int_zero :
      Tendsto (fun gamma : ℝ ↦
        ∫ t in (0 : ℝ)..(2 * gamma), (-Real.log (1 - t / (2 * gamma))) * Real.exp (-t))
        atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun gamma : ℝ ↦ 2 / gamma + 2 * (gamma * Real.exp (-gamma))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with gamma hg
      have hg_pos : 0 < gamma := by linarith
      have h2g_pos : 0 < 2 * gamma := by linarith
      have hint_l := intervalIntegrable_neg_log_one_sub_div_mul_exp hg_pos
      have hint_l1 : IntervalIntegrable
          (fun t : ℝ ↦ (-Real.log (1 - t / (2 * gamma))) * Real.exp (-t)) volume 0 gamma :=
        hint_l.mono_set (by
          rw [uIcc_of_le h2g_pos.le, uIcc_of_le hg_pos.le]
          exact Icc_subset_Icc_right (by linarith))
      have hint_l2 : IntervalIntegrable
          (fun t : ℝ ↦ (-Real.log (1 - t / (2 * gamma))) * Real.exp (-t))
          volume gamma (2 * gamma) :=
        hint_l.mono_set (by
          rw [uIcc_of_le h2g_pos.le, uIcc_of_le (by linarith : gamma ≤ 2 * gamma)]
          exact Icc_subset_Icc_left hg_pos.le)
      have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..(2 * gamma),
          (-Real.log (1 - t / (2 * gamma))) * Real.exp (-t) := by
        rw [intervalIntegral.integral_of_le h2g_pos.le]
        exact setIntegral_nonneg measurableSet_Ioc fun t ht ↦
          mul_nonneg (neg_log_one_sub_div_nonneg h2g_pos ht.1.le ht.2) (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg,
        ← intervalIntegral.integral_add_adjacent_intervals hint_l1 hint_l2]
      have hpart1 :
          (∫ t in (0 : ℝ)..gamma, (-Real.log (1 - t / (2 * gamma))) * Real.exp (-t)) ≤
            2 / gamma := by
        have hint_b : IntervalIntegrable (fun t : ℝ ↦ (t / gamma) * Real.exp (-t)) volume 0 gamma :=
          ((continuous_id.div_const _).mul
            (Real.continuous_exp.comp continuous_neg)).intervalIntegrable _ _
        have hle1 :
            (∫ t in (0 : ℝ)..gamma, (-Real.log (1 - t / (2 * gamma))) * Real.exp (-t)) ≤
              ∫ t in (0 : ℝ)..gamma, (t / gamma) * Real.exp (-t) := by
          rw [intervalIntegral.integral_of_le hg_pos.le, intervalIntegral.integral_of_le hg_pos.le]
          refine setIntegral_mono_on hint_l1.1 hint_b.1 measurableSet_Ioc fun t ht ↦ ?_
          have h1_pos : 0 < 1 - t / (2 * gamma) := by
            rw [sub_pos, div_lt_one h2g_pos]; linarith [ht.2]
          have hlog_le : -Real.log (1 - t / (2 * gamma)) ≤ t / gamma := by
            have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1_pos)
            rw [Real.log_inv] at h
            have hdiv : (1 - t / (2 * gamma))⁻¹ - 1 ≤ t / gamma := by
              rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' h1_pos]
              have hmul : (1 - t / (2 * gamma)) * (t / gamma + 1) =
                  1 + t / (2 * gamma) * (1 - t / gamma) := by
                field_simp [hg_pos.ne', h2g_pos.ne']; ring
              rw [hmul]
              have h1t : 0 ≤ 1 - t / gamma := sub_nonneg.mpr ((div_le_one hg_pos).mpr ht.2)
              nlinarith [div_nonneg ht.1.le h2g_pos.le]
            linarith
          exact mul_le_mul_of_nonneg_right hlog_le (Real.exp_pos _).le
        have hle2 : (∫ t in (0 : ℝ)..gamma, (t / gamma) * Real.exp (-t)) ≤ 2 / gamma := by
          rw [integral_div_mul_exp_neg hg_pos, div_le_div_iff_of_pos_right hg_pos]
          nlinarith [Real.exp_pos (-gamma)]
        exact hle1.trans hle2
      have hpart2 :
          (∫ t in gamma..(2 * gamma), (-Real.log (1 - t / (2 * gamma))) * Real.exp (-t)) ≤
            2 * (gamma * Real.exp (-gamma)) := by
        have hfull_int : IntervalIntegrable (fun t : ℝ ↦ -Real.log (1 - t / (2 * gamma)))
            volume 0 (2 * gamma) := by
          have h1 : IntervalIntegrable (fun y : ℝ ↦ -Real.log y) volume 0 1 :=
            intervalIntegral.intervalIntegrable_log'.neg
          have h2 := (h1.comp_sub_left (1 : ℝ)).symm
          rw [sub_zero, sub_self] at h2
          have h2' := h2.comp_mul_left (c := (2 * gamma)⁻¹)
          simp only [div_inv_eq_mul, zero_mul, one_mul] at h2'
          exact h2'.congr fun t _ ↦ by rw [show (2 * gamma)⁻¹ * t = t / (2 * gamma) by ring]
        have h0 : IntervalIntegrable (fun t : ℝ ↦ -Real.log (1 - t / (2 * gamma)))
            volume gamma (2 * gamma) :=
          hfull_int.mono_set (by
            rw [uIcc_of_le h2g_pos.le, uIcc_of_le (by linarith : gamma ≤ 2 * gamma)]
            exact Icc_subset_Icc_left hg_pos.le)
        have hle1 :
            (∫ t in gamma..(2 * gamma), (-Real.log (1 - t / (2 * gamma))) * Real.exp (-t)) ≤
              ∫ t in gamma..(2 * gamma), (-Real.log (1 - t / (2 * gamma))) * Real.exp (-gamma) := by
          rw [intervalIntegral.integral_of_le (by linarith),
            intervalIntegral.integral_of_le (by linarith)]
          refine setIntegral_mono_on hint_l2.1 (h0.mul_const _).1 measurableSet_Ioc fun t ht ↦ ?_
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.1]))
            (neg_log_one_sub_div_nonneg h2g_pos (hg_pos.trans ht.1).le ht.2)
        have hle_full : (∫ t in gamma..(2 * gamma), -Real.log (1 - t / (2 * gamma))) ≤
            ∫ t in (0 : ℝ)..(2 * gamma), -Real.log (1 - t / (2 * gamma)) := by
          have h0g : IntervalIntegrable (fun t : ℝ ↦ -Real.log (1 - t / (2 * gamma)))
              volume 0 gamma :=
            hfull_int.mono_set (by
              rw [uIcc_of_le h2g_pos.le, uIcc_of_le hg_pos.le]
              exact Icc_subset_Icc_right (by linarith))
          rw [← intervalIntegral.integral_add_adjacent_intervals h0g h0]
          have h0g_nn : 0 ≤ ∫ t in (0 : ℝ)..gamma, -Real.log (1 - t / (2 * gamma)) := by
            rw [intervalIntegral.integral_of_le hg_pos.le]
            exact setIntegral_nonneg measurableSet_Ioc fun t ht ↦
              neg_log_one_sub_div_nonneg h2g_pos ht.1.le (by linarith [ht.2])
          linarith
        have heval_full :
            (∫ t in (0 : ℝ)..(2 * gamma), -Real.log (1 - t / (2 * gamma))) = 2 * gamma := by
          have hcomp := intervalIntegral.mul_integral_comp_mul_left (2 * gamma)
            (f := fun t : ℝ ↦ -Real.log (1 - t / (2 * gamma))) (a := 0) (b := 1)
          rw [mul_zero, mul_one] at hcomp
          have hsym := intervalIntegral.integral_comp_sub_left
            (fun y : ℝ ↦ -Real.log y) (1 : ℝ) (a := 0) (b := 1)
          rw [sub_self, sub_zero] at hsym
          have hfull : (∫ y in (0 : ℝ)..1, -Real.log y) = 1 := by
            rw [intervalIntegral.integral_neg, integral_log]; simp
          have heq_y :
              (∫ y in (0 : ℝ)..1, -Real.log (1 - (2 * gamma * y) / (2 * gamma))) = 1 := by
            conv_rhs => rw [← hfull, ← hsym]
            exact intervalIntegral.integral_congr (μ := volume) fun y _ ↦ by
              rw [mul_div_cancel_left₀ y h2g_pos.ne']
          rw [← hcomp, heq_y, mul_one]
        calc (∫ t in gamma..(2 * gamma), (-Real.log (1 - t / (2 * gamma))) * Real.exp (-t))
            ≤ (∫ t in gamma..(2 * gamma), -Real.log (1 - t / (2 * gamma))) * Real.exp (-gamma) := by
              rw [← intervalIntegral.integral_mul_const]; exact hle1
          _ ≤ 2 * (gamma * Real.exp (-gamma)) := by nlinarith [Real.exp_pos (-gamma)]
      linarith
    · simpa using (tendsto_const_nhds.div_atTop tendsto_id).add
        (tendsto_id_mul_exp_neg_atTop.const_mul 2)
  have h_lower_lim :
      Tendsto (fun gamma : ℝ ↦
        (1 / (1 - Real.exp (-2 * gamma))) *
          (Real.eulerMascheroniConstant -
            ∫ t in (0 : ℝ)..(2 * gamma), (-Real.log (1 - t / (2 * gamma))) * Real.exp (-t)))
        atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa [one_div] using tendsto_inv_one_sub_exp_neg_two.mul (tendsto_const_nhds.sub h_int_zero)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower_lim
    (tendsto_const_nhds (x := Real.eulerMascheroniConstant)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with gamma hg
    have hg_pos : 0 < gamma := by linarith
    have hden_pos : 0 < 1 - Real.exp (-2 * gamma) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have htail_nn : 0 ≤ ∫ t in Ioi (2 * gamma), Real.log t * Real.exp (-t) :=
      setIntegral_nonneg measurableSet_Ioi fun t ht ↦
        mul_nonneg (Real.log_nonneg (by linarith [ht.out])) (Real.exp_pos _).le
    rw [selectionSkewIntegral_eq_sub hg_pos, add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (by linarith) (one_div_nonneg.mpr hden_pos.le)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with gamma hg
    linarith [selectionSkewIntegral_le_eulerMascheroni_add_log hg]

/-- Pair-symmetrized inequality $\sum_{u \ne v} \eta_u \lambda_{uv} K_{\gamma_{uv}} \le 0$. -/
theorem sum_jumpWeight_mul_selectionSkewIntegral_nonpos
    {V : Type*} [Fintype V] [DecidableEq V]
    {lam gamma : V → V → ℝ} {eta : V → ℝ}
    (hlam : ∀ u v, 0 ≤ lam u v) (hanti : IsAntisymmetricSelection gamma)
    (hdb : IsScaledBoundaryDetailedBalance lam gamma eta) :
    ∑ u : V, ∑ v ∈ Finset.univ.erase u,
      eta u * lam u v * selectionSkewIntegral (gamma u v) ≤ 0 := by
  have hswap :
      (∑ u : V, ∑ v ∈ Finset.univ.erase u, eta v * lam v u * selectionSkewIntegral (gamma v u)) =
      ∑ u : V, ∑ v ∈ Finset.univ.erase u, eta u * lam u v * selectionSkewIntegral (gamma u v) := by
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_comm
  have hpair :
      2 * ∑ u : V, ∑ v ∈ Finset.univ.erase u, eta u * lam u v * selectionSkewIntegral (gamma u v) =
      ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (eta u * lam u v * selectionSkewIntegral (gamma u v) +
          eta v * lam v u * selectionSkewIntegral (gamma v u)) := by
    conv_lhs => rw [two_mul]; arg 2; rw [← hswap]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_add_distrib ..).symm
  suffices hnonpos :
      ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (eta u * lam u v * selectionSkewIntegral (gamma u v) +
          eta v * lam v u * selectionSkewIntegral (gamma v u)) ≤ 0 by linarith
  refine Finset.sum_nonpos fun u _ ↦ Finset.sum_nonpos fun v hv ↦ ?_
  have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
  rw [hdb.reverse_mul_eq hanti huv, hanti v u, selectionSkewIntegral_neg]
  have heq :
      eta u * lam u v * selectionSkewIntegral (gamma u v) +
        eta u * lam u v * Real.exp (2 * gamma u v) * -selectionSkewIntegral (gamma u v) =
      eta u * lam u v *
        ((1 - Real.exp (2 * gamma u v)) * selectionSkewIntegral (gamma u v)) := by ring
  rw [heq]
  refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hdb.1 u) (hlam u v)) ?_
  rcases le_total 0 (gamma u v) with hg | hg
  · exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Real.one_le_exp (by linarith))) (selectionSkewIntegral_nonneg hg)
  · exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (selectionSkewIntegral_nonpos hg)

end SelectionSkewIntegral

end Papers.arxiv_2302_07542
