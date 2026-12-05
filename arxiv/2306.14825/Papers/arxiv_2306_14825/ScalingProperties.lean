module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. M. Schütz, "Mesoscale mode coupling
   theory for the weakly asymmetric simple exclusion process", arXiv:2306.14825 (v1),
   https://arxiv.org/abs/2306.14825v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14825.Corollaries
public import Papers.arxiv_2306_14825.Theorem1Repairs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Scaling Properties of the DSF, Macroscopic Limit, Phase Diagram, and Gradient Bound

This module formalizes Section 4.3 (`\label{critchi}`,
`\label{Fig:WASEPMCT}` in `WASEPMCT.eps.png`) and the controlled discrete-gradient error bound of
Section 5 in Schütz (`arXiv:2306.14825v1`) under standard Lean axioms:

- **Critical observation scale and mesoscopic DSF** (`critChi`, `mesoDSFStar`,
  `mesoscopicDSF_eq_mesoDSFStar`): $\chi^\ast = \min(3/2 + \kappa, 2)$ and the space-time
  mesoscopic DSF limit $S^\ast(p, t)$.
- **Scale invariance and SBE non-invariance** (`scalVarU_scale_invariant`,
  `not_scalVarU_pos_exp_scale_invariant`, `mesoDSFStar_scale_invariant_kpz`,
  `mesoDSFStar_scale_invariant_ew`, `not_mesoDSFStar_scale_invariant_sbe`): scale invariance on the
  KPZ ($\kappa < 1/2$, $z = 3/2$) and EW ($\kappa > 1/2$, $z = 2$) lines, and absence of scale
  invariance for any exponent $z$ at the SBE crossover $\kappa = 1/2$.
- **EW Gaussian solution** (`satisfiesMCTIntEW_ewGaussianDSF`, `ewGaussianDSF_mesoDSFStar_eq`).
- **Macroscopic DSF limit** (`mesoDSFStarMacroPreLimit`, `mesoDSFStar_macro_arg_eq`,
  `macroDSFStar`, `macroscopicDSF_mesoDSFStar_eq`, `macroDSFStar_three_halves`,
  `macroDSFStar_two`, `macroDSFStar_scale_invariant`).
- **Phase diagram discrepancy** (`WASEPPhase`, `wasepPhaseOf`, `figWASEPMCTKPZRay`,
  `not_fig_wasepmct_origin_eq_critChi`, `fig_wasepmct_kpz_ray_lt_critChi`): formalization of the
  phase diagram `WASEPMCT.eps.png` and proof that its straight ray $4\kappa$ from $(0, 0)$ to
  $(1/2, 2)$ differs from $\chi^\ast(\kappa) = \min(3/2 + \kappa, 2)$ on $[0, 1/2)$.
- **Controlled discrete gradient bound** (`abs_lapEigenval_div_sq_sub_one_le`): quantitative
  error bound $|\mathsf{e}(q)/q^2 - 1| \le q^2 / 12$ for all $q \neq 0$.

## Main declarations

- `Papers.arxiv_2306_14825.critChi`, `Papers.arxiv_2306_14825.mesoDSFStar`,
  `Papers.arxiv_2306_14825.mesoscopicDSF_eq_mesoDSFStar`
- `Papers.arxiv_2306_14825.scalVarU_scale_invariant`,
  `Papers.arxiv_2306_14825.not_scalVarU_pos_exp_scale_invariant`,
  `Papers.arxiv_2306_14825.not_mesoDSFStar_scale_invariant_sbe`
- `Papers.arxiv_2306_14825.satisfiesMCTIntEW_ewGaussianDSF`,
  `Papers.arxiv_2306_14825.ewGaussianDSF_mesoDSFStar_eq`
- `Papers.arxiv_2306_14825.mesoDSFStarMacroPreLimit`,
  `Papers.arxiv_2306_14825.macroDSFStar`,
  `Papers.arxiv_2306_14825.macroscopicDSF_mesoDSFStar_eq`,
  `Papers.arxiv_2306_14825.macroDSFStar_three_halves`,
  `Papers.arxiv_2306_14825.macroDSFStar_two`,
  `Papers.arxiv_2306_14825.macroDSFStar_scale_invariant`
- `Papers.arxiv_2306_14825.WASEPPhase`, `Papers.arxiv_2306_14825.wasepPhaseOf`,
  `Papers.arxiv_2306_14825.fig_wasepmct_kpz_ray_lt_critChi`
- `Papers.arxiv_2306_14825.abs_lapEigenval_div_sq_sub_one_le`

## Source correspondence

Corresponds to `PSPDEX_Schuetz_arxiv.tex` (`arXiv:2306.14825v1`):
- Section 4.3 (`\label{critchi}`, lines 1797–1958) and `WASEPMCT.eps.png`.
- Section 5 (`\label{apprx3}`, lines 1980–1984).

## Formalization Notes

- In `\label{MCTmacrosol}` (lines 1887–1905), the $\varepsilon$-factors $\varepsilon^{1 - a / z_i}$
  are left unevaluated inside the RHS of $S^\bullet(p, t)$ (`mesoDSFStarMacroPreLimit`,
  `mesoDSFStar_macro_arg_eq`); taking $\varepsilon \to 0^+$ yields `macroDSFStar`.
- In `WASEPMCT.eps.png`, the plotted KPZ boundary ray `4 * κ` runs from
  $(0, 0)$ to $(1/2, 2)$, lying strictly below $\chi^\ast(\kappa) = 3/2 + \kappa$ for
  $\kappa \in [0, 1/2)$ (`not_fig_wasepmct_origin_eq_critChi`, `fig_wasepmct_kpz_ray_lt_critChi`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_14825

open MeasureTheory Real Filter
open scoped Topology

/-! ### Private analytic helpers -/

section ScalingHelpers

private lemma tendsto_rpow_nhdsWithin_zero_sp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ ε ^ c) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).rpow_const_nhds_zero hc

private lemma tendsto_rpow_neg_nhdsWithin_zero_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ ε ^ (-c)) (𝓝[>] (0 : ℝ)) atTop := by
  have hpos : Tendsto (fun ε : ℝ ↦ ε ^ c) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_rpow_nhdsWithin_zero_sp hc) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Real.rpow_pos_of_pos (Set.mem_Ioi.mp hε) c
  refine hpos.inv_tendsto_nhdsGT_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (Real.rpow_neg (Set.mem_Ioi.mp hε).le c).symm

private lemma tendsto_rpow_atTop_sp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ x ^ c) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨max 1 (max M 1 ^ (1 / c)), fun x hx ↦ ?_⟩
  have hM1 : 1 ≤ max M 1 := le_max_right M 1
  have h0 : 0 ≤ max M 1 ^ (1 / c) := Real.rpow_nonneg (by linarith) _
  have hx' : max M 1 ^ (1 / c) ≤ x := le_trans (le_max_right 1 _) hx
  calc M ≤ max M 1 := le_max_left M 1
    _ = (max M 1 ^ (1 / c)) ^ c := by
        rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hc.ne', Real.rpow_one]
    _ ≤ x ^ c := Real.rpow_le_rpow h0 hx' hc.le

private lemma tendsto_rpow_neg_atTop_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ x ^ (-c)) atTop (𝓝 0) := by
  refine (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop_sp hc)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact (Real.rpow_neg hx c).symm

private lemma scalVarU_scale_mul {l z p t lam : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) (hlam : 0 < lam)
    (hz : z ≠ 0) :
    scalVarU l z (lam * p) t = lam * scalVarU l z p t := by
  rw [scalVarU_def, scalVarU_def, abs_mul, abs_of_pos hlam,
    Real.mul_rpow hlam.le (abs_nonneg p)]
  have hrew : l * (lam ^ z * |p| ^ z) * t = lam ^ z * (l * |p| ^ z * t) := by ring
  rw [hrew, Real.mul_rpow (Real.rpow_nonneg hlam.le z)
      (mul_nonneg (mul_nonneg hl (Real.rpow_nonneg (abs_nonneg p) z)) ht),
    ← Real.rpow_mul hlam.le, mul_one_div_cancel hz, Real.rpow_one]

private lemma scalVarU_pos {l z p t : ℝ} (hl : 0 < l) (hp : p ≠ 0) (ht : 0 < t) :
    0 < scalVarU l z p t := by
  rw [scalVarU_def]
  exact Real.rpow_pos_of_pos (mul_pos (mul_pos hl (Real.rpow_pos_of_pos (abs_pos.mpr hp) z)) ht)
    (1 / z)

private lemma scalVarU_macro_mul {l z p t a c : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) (hc : 0 < c)
    (hz : z ≠ 0) :
    scalVarU l z (c * p) (c ^ (-a) * t) = c ^ (1 - a / z) * scalVarU l z p t := by
  rw [scalVarU_def, scalVarU_def, abs_mul, abs_of_pos hc,
    Real.mul_rpow hc.le (abs_nonneg p)]
  have hpow : c ^ z * c ^ (-a) = c ^ (z - a) := by
    rw [← Real.rpow_add hc, ← sub_eq_add_neg]
  have hrew : l * (c ^ z * |p| ^ z) * (c ^ (-a) * t) =
      (c ^ z * c ^ (-a)) * (l * |p| ^ z * t) := by ring
  rw [hrew, hpow, Real.mul_rpow (Real.rpow_nonneg hc.le _)
      (mul_nonneg (mul_nonneg hl (Real.rpow_nonneg (abs_nonneg p) z)) ht),
    ← Real.rpow_mul hc.le, show (z - a) * (1 / z) = 1 - a / z by field_simp [hz]]

private lemma scalVarU_rpow_mul {l z p t c : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) (hc : 0 < c)
    (hz : z ≠ 0) :
    scalVarU l z (c * p) (c ^ (-z) * t) = scalVarU l z p t := by
  simpa only [div_self hz, sub_self, Real.rpow_zero, one_mul] using
    scalVarU_macro_mul hl ht hc hz (a := z)

private lemma tendsto_abs_le_decay_zero {α : Type*} {l : Filter α} {f : α → ℝ} {u : α → ℝ}
    {b : ℝ → ℝ}
    (hb : ∀ᶠ x in l, |f x| ≤ b (u x))
    (hu : Tendsto u l atTop)
    (hb_top : Tendsto b atTop (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hb_top.comp hu)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hb] with x hx
  change ‖f x‖ ≤ b (u x)
  rw [Real.norm_eq_abs]
  exact hx

end ScalingHelpers

/-! ### Critical observation scale and mesoscopic DSF -/

section MesoscopicScalingSolution

/-- Critical observation scale $\chi^\ast(\kappa) = \min(3/2 + \kappa, 2)$. -/
def critChi (κ : ℝ) : ℝ := min (3 / 2 + κ) 2

/-- Definitional expansion of `critChi`. -/
theorem critChi_def (κ : ℝ) : critChi κ = min (3 / 2 + κ) 2 := by rfl

/-- Exact agreement between `critChi κ` and `chiRing (3 / 2 + κ) 2`. -/
theorem critChi_eq_chiRing (κ : ℝ) : critChi κ = chiRing (3 / 2 + κ) 2 := by
  rw [critChi_def, chiRing_def]

/-- Mesoscopic DSF $S^\ast(p, t)$ across $\chi < \chi^\ast$, $\chi = \chi^\ast$, and
$\chi > \chi^\ast$. -/
def mesoDSFStar (K g D κ χ : ℝ) (s : ℝ → ℝ → ℝ) (p t : ℝ) : ℝ :=
  let u₁ := scalVarU (Real.sqrt 2 * |g|) (3 / 2) p t
  let u₂ := scalVarU D 2 p t
  (K / Real.sqrt (2 * Real.pi)) *
    if χ < critChi κ then 1
    else if χ = critChi κ then
      if 1 / 2 < κ then s 0 u₂
      else if κ = 1 / 2 then s u₁ u₂
      else s u₁ 0
    else 0

/-- Definitional expansion of `mesoDSFStar`. -/
theorem mesoDSFStar_def (K g D κ χ : ℝ) (s : ℝ → ℝ → ℝ) (p t : ℝ) :
    mesoDSFStar K g D κ χ s p t =
      (K / Real.sqrt (2 * Real.pi)) *
        if χ < critChi κ then 1
        else if χ = critChi κ then
          if 1 / 2 < κ then s 0 (scalVarU D 2 p t)
          else if κ = 1 / 2 then
            s (scalVarU (Real.sqrt 2 * |g|) (3 / 2) p t) (scalVarU D 2 p t)
          else s (scalVarU (Real.sqrt 2 * |g|) (3 / 2) p t) 0
        else 0 := by rfl

/-- Space-time convergence $S_\varepsilon(\varepsilon p, \varepsilon^{-\chi} t) \to S^\ast(p, t)$
yielding `mesoDSFStar`. -/
theorem mesoscopicDSF_eq_mesoDSFStar {K D g κ χ p t : ℝ} {s : ℝ → ℝ → ℝ}
    {S sε : ℝ → ℝ → ℝ → ℝ} {b₁ b₂ : ℝ → ℝ}
    (hD : 0 < D) (hg : g ≠ 0) (hp : p ≠ 0) (ht : 0 < t)
    (hs_init : s 0 0 = 1)
    (hs_lim : ∀ u v, Tendsto (fun q : ℝ × ℝ × ℝ ↦ sε q.1 q.2.1 q.2.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (u, v)) (𝓝 (s u v)))
    (hb₁_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u v, |sε ε u v| ≤ b₁ |u|)
    (hb₂_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u v, |sε ε u v| ≤ b₂ |v|)
    (hb₁_top : Tendsto b₁ atTop (𝓝 0))
    (hb₂_top : Tendsto b₂ atTop (𝓝 0))
    (hscale : ∀ ε > 0, ∀ τ > 0, S ε (ε * p) τ =
      (K / Real.sqrt (2 * Real.pi)) *
        sε ε (ε ^ ((3 / 2 + κ - χ) / (3 / 2)) *
            scalVarU (Real.sqrt 2 * |g|) (3 / 2) p (ε ^ χ * τ))
          (ε ^ ((2 - χ) / 2) * scalVarU D 2 p (ε ^ χ * τ))) :
    Tendsto (fun ε ↦ S ε (ε * p) (ε ^ (-χ) * t)) (𝓝[>] (0 : ℝ))
        (𝓝 (mesoDSFStar K g D κ χ s p t)) ∧
      mesoscopicDSF χ S p t = mesoDSFStar K g D κ χ s p t := by
  set l₁ := Real.sqrt 2 * |g|
  have hl₁ : 0 < l₁ := by dsimp [l₁]; positivity
  set u₁ := scalVarU l₁ (3 / 2) p t
  set u₂ := scalVarU D 2 p t
  have hu₁ : 0 < u₁ := scalVarU_pos hl₁ hp ht
  have hu₂ : 0 < u₂ := scalVarU_pos hD hp ht
  have hS_rew : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      S ε (ε * p) (ε ^ (-χ) * t) =
        (K / Real.sqrt (2 * Real.pi)) *
          sε ε (ε ^ ((3 / 2 + κ - χ) / (3 / 2)) * u₁) (ε ^ ((2 - χ) / 2) * u₂) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := Set.mem_Ioi.mp hε
    have hτpos : 0 < ε ^ (-χ) * t := mul_pos (Real.rpow_pos_of_pos hεpos _) ht
    have hmul : ε ^ χ * (ε ^ (-χ) * t) = t := by
      rw [← mul_assoc, ← Real.rpow_add hεpos, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [hscale ε hεpos (ε ^ (-χ) * t) hτpos, hmul]
  have hsε_lim :
      Tendsto (fun ε ↦ sε ε (ε ^ ((3 / 2 + κ - χ) / (3 / 2)) * u₁) (ε ^ ((2 - χ) / 2) * u₂))
        (𝓝[>] (0 : ℝ))
        (𝓝 (if χ < critChi κ then 1
          else if χ = critChi κ then
            if 1 / 2 < κ then s 0 u₂
            else if κ = 1 / 2 then s u₁ u₂
            else s u₁ 0
          else 0)) := by
    rcases lt_trichotomy χ (critChi κ) with hlt | heq | hgt
    · rw [ite_eq_left hlt]
      have hlt' : χ < min (3 / 2 + κ) 2 := by simpa only [critChi_def] using hlt
      have h1 : 0 < (3 / 2 + κ - χ) / (3 / 2) :=
        div_pos (sub_pos.mpr (lt_of_lt_of_le hlt' (min_le_left _ _))) (by norm_num)
      have h2 : 0 < (2 - χ) / 2 :=
        div_pos (sub_pos.mpr (lt_of_lt_of_le hlt' (min_le_right _ _))) two_pos
      have ha1 : Tendsto (fun ε : ℝ ↦ ε ^ ((3 / 2 + κ - χ) / (3 / 2)) * u₁)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [zero_mul] using (tendsto_rpow_nhdsWithin_zero_sp h1).mul_const u₁
      have ha2 : Tendsto (fun ε : ℝ ↦ ε ^ ((2 - χ) / 2) * u₂) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [zero_mul] using (tendsto_rpow_nhdsWithin_zero_sp h2).mul_const u₂
      rw [← hs_init]
      exact (hs_lim 0 0).comp (tendsto_id.prodMk (ha1.prodMk_nhds ha2))
    · rw [ite_eq_right (not_lt_of_ge heq.symm.le), ite_eq_left heq]
      rcases lt_trichotomy (1 / 2 : ℝ) κ with hκgt | hκeq | hκlt
      · rw [ite_eq_left hκgt]
        have hcrit : critChi κ = 2 := by rw [critChi_def]; exact min_eq_right (by linarith)
        have hχ2 : χ = 2 := heq.trans hcrit
        have h1 : 0 < (3 / 2 + κ - χ) / (3 / 2) := by rw [hχ2]; linarith
        have ha1 : Tendsto (fun ε : ℝ ↦ ε ^ ((3 / 2 + κ - χ) / (3 / 2)) * u₁)
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa only [zero_mul] using (tendsto_rpow_nhdsWithin_zero_sp h1).mul_const u₁
        have ha2 : Tendsto (fun ε : ℝ ↦ ε ^ ((2 - χ) / 2) * u₂) (𝓝[>] (0 : ℝ)) (𝓝 u₂) := by
          simpa only [hχ2, sub_self, zero_div, Real.rpow_zero, one_mul] using
            (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ u₂) (𝓝[>] (0 : ℝ)) (𝓝 u₂))
        exact (hs_lim 0 u₂).comp (tendsto_id.prodMk (ha1.prodMk_nhds ha2))
      · rw [ite_eq_right (not_lt_of_ge hκeq.symm.le), ite_eq_left hκeq.symm]
        have hcrit : critChi κ = 2 := by rw [critChi_def, ← hκeq]; norm_num
        have hχ2 : χ = 2 := heq.trans hcrit
        have ha1 : Tendsto (fun ε : ℝ ↦ ε ^ ((3 / 2 + κ - χ) / (3 / 2)) * u₁)
            (𝓝[>] (0 : ℝ)) (𝓝 u₁) := by
          simpa only [← hκeq, hχ2, show (3 / 2 + (1 / 2 : ℝ) - 2) / (3 / 2) = 0 by norm_num,
            Real.rpow_zero, one_mul] using
            (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ u₁) (𝓝[>] (0 : ℝ)) (𝓝 u₁))
        have ha2 : Tendsto (fun ε : ℝ ↦ ε ^ ((2 - χ) / 2) * u₂) (𝓝[>] (0 : ℝ)) (𝓝 u₂) := by
          simpa only [hχ2, sub_self, zero_div, Real.rpow_zero, one_mul] using
            (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ u₂) (𝓝[>] (0 : ℝ)) (𝓝 u₂))
        exact (hs_lim u₁ u₂).comp (tendsto_id.prodMk (ha1.prodMk_nhds ha2))
      · rw [ite_eq_right (not_lt_of_gt hκlt), ite_eq_right (ne_of_lt hκlt)]
        have hcrit : critChi κ = 3 / 2 + κ := by rw [critChi_def]; exact min_eq_left (by linarith)
        have hχ1 : χ = 3 / 2 + κ := heq.trans hcrit
        have h2 : 0 < (2 - χ) / 2 := by rw [hχ1]; linarith
        have ha1 : Tendsto (fun ε : ℝ ↦ ε ^ ((3 / 2 + κ - χ) / (3 / 2)) * u₁)
            (𝓝[>] (0 : ℝ)) (𝓝 u₁) := by
          simpa only [hχ1, sub_self, zero_div, Real.rpow_zero, one_mul] using
            (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ u₁) (𝓝[>] (0 : ℝ)) (𝓝 u₁))
        have ha2 : Tendsto (fun ε : ℝ ↦ ε ^ ((2 - χ) / 2) * u₂) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa only [zero_mul] using (tendsto_rpow_nhdsWithin_zero_sp h2).mul_const u₂
        exact (hs_lim u₁ 0).comp (tendsto_id.prodMk (ha1.prodMk_nhds ha2))
    · rw [ite_eq_right (not_lt_of_gt hgt), ite_eq_right (ne_of_gt hgt)]
      rcases le_or_gt (3 / 2 + κ) 2 with hle | hlt2
      · have hcrit : critChi κ = 3 / 2 + κ := by rw [critChi_def]; exact min_eq_left hle
        have hc : 0 < (χ - (3 / 2 + κ)) / (3 / 2) := div_pos (by linarith) (by norm_num)
        have ha1_top : Tendsto (fun ε : ℝ ↦ ε ^ ((3 / 2 + κ - χ) / (3 / 2)) * u₁)
            (𝓝[>] (0 : ℝ)) atTop := by
          have hrew : (fun ε : ℝ ↦ ε ^ ((3 / 2 + κ - χ) / (3 / 2)) * u₁) =
              fun ε ↦ ε ^ (-((χ - (3 / 2 + κ)) / (3 / 2))) * u₁ := by
            ext ε; congr 2; ring
          rw [hrew]
          exact (tendsto_rpow_neg_nhdsWithin_zero_atTop hc).atTop_mul_const hu₁
        refine tendsto_abs_le_decay_zero ?_ ha1_top hb₁_top
        filter_upwards [hb₁_bound, self_mem_nhdsWithin] with ε hb₁ε hε
        have hεpos : 0 < ε := Set.mem_Ioi.mp hε
        have hnn : 0 ≤ ε ^ ((3 / 2 + κ - χ) / (3 / 2)) * u₁ :=
          mul_nonneg (Real.rpow_nonneg hεpos.le _) hu₁.le
        have hle := hb₁ε (ε ^ ((3 / 2 + κ - χ) / (3 / 2)) * u₁) (ε ^ ((2 - χ) / 2) * u₂)
        rwa [abs_of_nonneg hnn] at hle
      · have hcrit : critChi κ = 2 := by rw [critChi_def]; exact min_eq_right hlt2.le
        have hc : 0 < (χ - 2) / 2 := div_pos (by linarith) two_pos
        have ha2_top : Tendsto (fun ε : ℝ ↦ ε ^ ((2 - χ) / 2) * u₂)
            (𝓝[>] (0 : ℝ)) atTop := by
          have hrew : (fun ε : ℝ ↦ ε ^ ((2 - χ) / 2) * u₂) =
              fun ε ↦ ε ^ (-((χ - 2) / 2)) * u₂ := by
            ext ε; congr 2; ring
          rw [hrew]
          exact (tendsto_rpow_neg_nhdsWithin_zero_atTop hc).atTop_mul_const hu₂
        refine tendsto_abs_le_decay_zero ?_ ha2_top hb₂_top
        filter_upwards [hb₂_bound, self_mem_nhdsWithin] with ε hb₂ε hε
        have hεpos : 0 < ε := Set.mem_Ioi.mp hε
        have hnn : 0 ≤ ε ^ ((2 - χ) / 2) * u₂ :=
          mul_nonneg (Real.rpow_nonneg hεpos.le _) hu₂.le
        have hle := hb₂ε (ε ^ ((3 / 2 + κ - χ) / (3 / 2)) * u₁) (ε ^ ((2 - χ) / 2) * u₂)
        rwa [abs_of_nonneg hnn] at hle
  have htend : Tendsto (fun ε ↦ S ε (ε * p) (ε ^ (-χ) * t)) (𝓝[>] (0 : ℝ))
      (𝓝 (mesoDSFStar K g D κ χ s p t)) := by
    rw [mesoDSFStar_def]
    exact (tendsto_const_nhds.mul hsε_lim).congr' (hS_rew.mono fun _ h ↦ h.symm)
  exact ⟨htend, by rw [mesoscopicDSF_def]; exact htend.limUnder_eq⟩

end MesoscopicScalingSolution

/-! ### Scale invariance, SBE non-invariance, and EW Gaussian solution -/

section ScaleInvarianceAndEW

/-- Exact space-time scale invariance $u_i(\lambda p, \lambda^{-z_i} t) = u_i(p, t)$ of `scalVarU`
for $\lambda > 0$ when $l \ge 0$, $t \ge 0$, and $z \neq 0$. -/
theorem scalVarU_scale_invariant {l z p t lam : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) (hlam : 0 < lam)
    (hz : z ≠ 0) :
    scalVarU l z (lam * p) (lam ^ (-z) * t) = scalVarU l z p t :=
  scalVarU_rpow_mul hl ht hlam hz

/-- Refutation of the positive-exponent scaling rule $p \mapsto \lambda p$,
$t \mapsto \lambda^{z_i} t$ printed at lines 1040–1041 of Schütz (`arXiv:2306.14825v1`). -/
theorem not_scalVarU_pos_exp_scale_invariant :
    ∃ (l z p t lam : ℝ), 0 < l ∧ 0 < z ∧ p ≠ 0 ∧ 0 < t ∧ 0 < lam ∧
      scalVarU l z (lam * p) (lam ^ z * t) ≠ scalVarU l z p t := by
  refine ⟨1, 2, 1, 1, 2, one_pos, two_pos, one_ne_zero, one_pos, two_pos, ?_⟩
  rw [scalVarU_def, scalVarU_def]
  norm_num

/-- Scale invariance of `mesoDSFStar` on the critical KPZ line ($\kappa < 1/2$,
$\chi = \chi^\ast(\kappa)$) with dynamical exponent $z = 3/2$ (when $0 \le t$). -/
theorem mesoDSFStar_scale_invariant_kpz {K g D κ : ℝ} {s : ℝ → ℝ → ℝ} {p t lam : ℝ}
    (hκ : κ < 1 / 2) (ht : 0 ≤ t) (hlam : 0 < lam) :
    mesoDSFStar K g D κ (critChi κ) s (lam * p) (lam ^ (-(3 / 2 : ℝ)) * t) =
      mesoDSFStar K g D κ (critChi κ) s p t := by
  rw [mesoDSFStar_def, mesoDSFStar_def]
  simp only [lt_self_iff_false, ite_false, ite_true, ite_eq_right (not_lt_of_gt hκ),
    ite_eq_right (ne_of_lt hκ)]
  rw [scalVarU_rpow_mul (by positivity) ht hlam (by norm_num)]

/-- Scale invariance of `mesoDSFStar` on the critical EW line ($\kappa > 1/2$,
$\chi = \chi^\ast(\kappa) = 2$) with diffusive exponent $z = 2$ (when $0 \le D$ and $0 \le t$). -/
theorem mesoDSFStar_scale_invariant_ew {K g D κ : ℝ} {s : ℝ → ℝ → ℝ} {p t lam : ℝ}
    (hD : 0 ≤ D) (hκ : 1 / 2 < κ) (ht : 0 ≤ t) (hlam : 0 < lam) :
    mesoDSFStar K g D κ (critChi κ) s (lam * p) (lam ^ (-(2 : ℝ)) * t) =
      mesoDSFStar K g D κ (critChi κ) s p t := by
  rw [mesoDSFStar_def, mesoDSFStar_def]
  simp only [lt_self_iff_false, ite_false, ite_true, ite_eq_left hκ]
  rw [scalVarU_rpow_mul hD ht hlam two_ne_zero]

/-- **Absence of scale invariance at the SBE crossover** ($\kappa = 1/2$, $\chi = \chi^\ast = 2$):
for any nontrivial scaling function $s$ with $s(0, 0) = 1$ decaying to $0$ at infinity in both
arguments, `mesoDSFStar K g D (1/2) 2 s` is not invariant under $(p, t) \mapsto (\lambda p,
\lambda^{-z} t)$ for any exponent $z \in \mathbb{R}$. -/
theorem not_mesoDSFStar_scale_invariant_sbe {K g D : ℝ} {s : ℝ → ℝ → ℝ} {b₁ b₂ : ℝ → ℝ}
    (hK : K ≠ 0) (hg : g ≠ 0) (hD : 0 < D)
    (hs_init : s 0 0 = 1) (hs_cont : Continuous (Function.uncurry s))
    (hb₁_bound : ∀ u v, |s u v| ≤ b₁ |u|) (hb₂_bound : ∀ u v, |s u v| ≤ b₂ |v|)
    (hb₁_top : Tendsto b₁ atTop (𝓝 0)) (hb₂_top : Tendsto b₂ atTop (𝓝 0)) :
    ¬ ∃ z : ℝ, ∀ (p t lam : ℝ), 0 < p → 0 < t → 0 < lam →
      mesoDSFStar K g D (1 / 2) 2 s (lam * p) (lam ^ (-z) * t) =
        mesoDSFStar K g D (1 / 2) 2 s p t := by
  rintro ⟨z, hz⟩
  set l₁ := Real.sqrt 2 * |g|
  have hl₁ : 0 < l₁ := by dsimp [l₁]; positivity
  have hcrit : critChi (1 / 2 : ℝ) = 2 := by rw [critChi_def]; norm_num
  have hKπ : K / Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hs_inv : ∀ p t lam : ℝ, 0 < p → 0 < t → 0 < lam →
      s (scalVarU l₁ (3 / 2) (lam * p) (lam ^ (-z) * t))
          (scalVarU D 2 (lam * p) (lam ^ (-z) * t)) =
        s (scalVarU l₁ (3 / 2) p t) (scalVarU D 2 p t) := by
    intro p t lam hp ht hlam
    have h := hz p t lam hp ht hlam
    rw [mesoDSFStar_def, mesoDSFStar_def] at h
    simp only [hcrit, lt_self_iff_false, ite_false, ite_true] at h
    exact mul_left_cancel₀ hKπ h
  have h_scal : ∀ (l z₀ p t lam : ℝ), 0 < l → 0 < z₀ → 0 < t → 0 < lam →
      scalVarU l z₀ (lam * p) (lam ^ (-z) * t) =
        lam ^ (1 - z / z₀) * scalVarU l z₀ p t := fun l z₀ p t lam hl hz₀ ht hlam ↦ by
    simpa only [div_eq_mul_inv] using scalVarU_macro_mul hl.le ht.le hlam hz₀.ne'
  rcases lt_trichotomy z 2 with hlt | heq | hgt
  · have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), (1 / 2 : ℝ) ≤ s q.1 q.2 := by
      have ht : Tendsto (Function.uncurry s) (𝓝 (0, 0)) (𝓝 1) := by
        simpa only [Function.uncurry_apply_pair, hs_init] using
          (hs_cont.continuousAt (x := (0, 0))).tendsto
      exact ht.eventually (Ici_mem_nhds (by norm_num))
    have ht1 : Tendsto (fun t : ℝ ↦ scalVarU l₁ (3 / 2) 1 t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hrew : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          scalVarU l₁ (3 / 2) 1 t = l₁ ^ (1 / (3 / 2 : ℝ)) * t ^ (1 / (3 / 2 : ℝ)) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [scalVarU_def, abs_one, Real.one_rpow, mul_one,
          Real.mul_rpow hl₁.le (Set.mem_Ioi.mp ht).le]
      have hlim : Tendsto (fun t : ℝ ↦ l₁ ^ (1 / (3 / 2 : ℝ)) * t ^ (1 / (3 / 2 : ℝ)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [mul_zero] using
          tendsto_const_nhds.mul (tendsto_rpow_nhdsWithin_zero_sp (by norm_num))
      exact hlim.congr' (hrew.mono fun _ h ↦ h.symm)
    have ht2 : Tendsto (fun t : ℝ ↦ scalVarU D 2 1 t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hrew : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          scalVarU D 2 1 t = D ^ (1 / (2 : ℝ)) * t ^ (1 / (2 : ℝ)) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [scalVarU_def, abs_one, Real.one_rpow, mul_one,
          Real.mul_rpow hD.le (Set.mem_Ioi.mp ht).le]
      have hlim : Tendsto (fun t : ℝ ↦ D ^ (1 / (2 : ℝ)) * t ^ (1 / (2 : ℝ)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [mul_zero] using
          tendsto_const_nhds.mul (tendsto_rpow_nhdsWithin_zero_sp (by norm_num))
      exact hlim.congr' (hrew.mono fun _ h ↦ h.symm)
    have hnear_t : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (1 / 2 : ℝ) ≤ s (scalVarU l₁ (3 / 2) 1 t) (scalVarU D 2 1 t) :=
      (ht1.prodMk_nhds ht2).eventually hnear
    have h_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        0 < t ∧ (1 / 2 : ℝ) ≤ s (scalVarU l₁ (3 / 2) 1 t) (scalVarU D 2 1 t) := by
      filter_upwards [self_mem_nhdsWithin, hnear_t] with t ht1 ht2
      exact ⟨Set.mem_Ioi.mp ht1, ht2⟩
    rcases h_ev.exists with ⟨t₀, ht₀, ht₀_ge⟩
    have hu₂ : 0 < scalVarU D 2 1 t₀ := scalVarU_pos hD one_ne_zero ht₀
    have hc : 0 < 1 - z / 2 := sub_pos.mpr (by linarith)
    have hu₂_top : Tendsto (fun lam : ℝ ↦ scalVarU D 2 (lam * 1) (lam ^ (-z) * t₀))
        atTop atTop := by
      refine ((tendsto_rpow_atTop_sp hc).atTop_mul_const hu₂).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      exact (h_scal D 2 1 t₀ lam hD two_pos ht₀ hlam).symm
    have hzero : Tendsto (fun lam : ℝ ↦
          s (scalVarU l₁ (3 / 2) (lam * 1) (lam ^ (-z) * t₀))
            (scalVarU D 2 (lam * 1) (lam ^ (-z) * t₀)))
        atTop (𝓝 0) := by
      refine tendsto_abs_le_decay_zero ?_ hu₂_top hb₂_top
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hpos : 0 < scalVarU D 2 (lam * 1) (lam ^ (-z) * t₀) :=
        scalVarU_pos hD (mul_ne_zero hlam.ne' one_ne_zero)
          (mul_pos (Real.rpow_pos_of_pos hlam _) ht₀)
      have hle := hb₂_bound (scalVarU l₁ (3 / 2) (lam * 1) (lam ^ (-z) * t₀))
        (scalVarU D 2 (lam * 1) (lam ^ (-z) * t₀))
      rwa [abs_of_pos hpos] at hle
    have hconst : Tendsto (fun lam : ℝ ↦
          s (scalVarU l₁ (3 / 2) (lam * 1) (lam ^ (-z) * t₀))
            (scalVarU D 2 (lam * 1) (lam ^ (-z) * t₀)))
        atTop (𝓝 (s (scalVarU l₁ (3 / 2) 1 t₀) (scalVarU D 2 1 t₀))) :=
      tendsto_const_nhds.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun lam hlam ↦
        (hs_inv 1 t₀ lam one_pos ht₀ hlam).symm)
    linarith [tendsto_nhds_unique hconst hzero]
  · have h_indep : ∀ p t : ℝ, 0 < p → 0 < t →
        s (scalVarU l₁ (3 / 2) p t) (scalVarU D 2 p t) = s 0 (scalVarU D 2 p t) := by
      intro p t hp ht
      have heq_u2 : ∀ lam > (0 : ℝ),
          scalVarU D 2 (lam * p) (lam ^ (-z) * t) = scalVarU D 2 p t := fun lam hlam ↦ by
        rw [heq]
        exact scalVarU_rpow_mul hD.le ht.le hlam two_ne_zero
      have h13 : 0 < z / (3 / 2) - 1 := by rw [heq]; norm_num
      have hu₁_zero : Tendsto (fun lam : ℝ ↦ scalVarU l₁ (3 / 2) (lam * p) (lam ^ (-z) * t))
          atTop (𝓝 0) := by
        have hu1_rew : ∀ᶠ lam in atTop,
            scalVarU l₁ (3 / 2) (lam * p) (lam ^ (-z) * t) =
              lam ^ (-(z / (3 / 2) - 1)) * scalVarU l₁ (3 / 2) p t := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
          rw [h_scal l₁ (3 / 2) p t lam hl₁ (by norm_num) ht hlam]
          congr 2; ring
        have hlim : Tendsto (fun lam : ℝ ↦ lam ^ (-(z / (3 / 2) - 1)) * scalVarU l₁ (3 / 2) p t)
            atTop (𝓝 0) := by
          simpa only [zero_mul] using (tendsto_rpow_neg_atTop_zero h13).mul_const _
        exact hlim.congr' (hu1_rew.mono fun _ h ↦ h.symm)
      have hlim : Tendsto (fun lam : ℝ ↦
            s (scalVarU l₁ (3 / 2) (lam * p) (lam ^ (-z) * t))
              (scalVarU D 2 (lam * p) (lam ^ (-z) * t)))
          atTop (𝓝 (s 0 (scalVarU D 2 p t))) := by
        have hlim0 : Tendsto (fun lam : ℝ ↦
              s (scalVarU l₁ (3 / 2) (lam * p) (lam ^ (-z) * t)) (scalVarU D 2 p t))
            atTop (𝓝 (s 0 (scalVarU D 2 p t))) :=
          (hs_cont.continuousAt (x := (0, scalVarU D 2 p t))).tendsto.comp
            (hu₁_zero.prodMk_nhds tendsto_const_nhds)
        refine hlim0.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun lam hlam ↦ ?_)
        dsimp only
        rw [heq_u2 lam hlam]
      have hconst : Tendsto (fun lam : ℝ ↦
            s (scalVarU l₁ (3 / 2) (lam * p) (lam ^ (-z) * t))
              (scalVarU D 2 (lam * p) (lam ^ (-z) * t)))
          atTop (𝓝 (s (scalVarU l₁ (3 / 2) p t) (scalVarU D 2 p t))) :=
        tendsto_const_nhds.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun lam hlam ↦
          (hs_inv p t lam hp ht hlam).symm)
      exact tendsto_nhds_unique hconst hlim
    have hs_zero_y : ∀ y > (0 : ℝ), s 0 y = 0 := by
      intro y hy
      let t_of : ℝ → ℝ := fun p ↦ y ^ 2 / (D * p ^ 2)
      have ht_pos : ∀ {p : ℝ}, 0 < p → 0 < t_of p := fun hp ↦ by dsimp [t_of]; positivity
      have hu2_val : ∀ {p : ℝ}, 0 < p → scalVarU D 2 p (t_of p) = y := fun {p} hp ↦ by
        dsimp [t_of]
        rw [scalVarU_def, abs_of_pos hp, Real.rpow_two]
        have hmul : D * p ^ 2 * (y ^ 2 / (D * p ^ 2)) = y ^ 2 := by
          field_simp [hD.ne', hp.ne']
        rw [hmul, ← Real.sqrt_eq_rpow, Real.sqrt_sq hy.le]
      have hu1_val : ∀ {p : ℝ}, 0 < p →
          scalVarU l₁ (3 / 2) p (t_of p) = p ^ (-(1 / 3 : ℝ)) * (l₁ * y ^ 2 / D) ^ (2 / 3 : ℝ) :=
        fun {p} hp ↦ by
        dsimp [t_of]
        rw [scalVarU_def, abs_of_pos hp]
        have hrew : l₁ * p ^ (3 / 2 : ℝ) * (y ^ 2 / (D * p ^ 2)) =
            p ^ (-(1 / 2 : ℝ)) * (l₁ * y ^ 2 / D) := by
          rw [show (-(1 / 2 : ℝ)) = 3 / 2 - (2 : ℕ) by norm_num, sub_eq_add_neg,
            Real.rpow_add hp, Real.rpow_neg hp.le, Real.rpow_natCast]
          field_simp [hD.ne', hp.ne']
        rw [hrew, Real.mul_rpow (Real.rpow_nonneg hp.le _) (by positivity),
          ← Real.rpow_mul hp.le, show (-(1 / 2 : ℝ)) * (1 / (3 / 2 : ℝ)) = -(1 / 3 : ℝ) by
            norm_num,
          show (1 / (3 / 2 : ℝ)) = (2 / 3 : ℝ) by norm_num]
      have hu1_top : Tendsto (fun p : ℝ ↦ scalVarU l₁ (3 / 2) p (t_of p))
          (𝓝[>] (0 : ℝ)) atTop := by
        have hpos_c : 0 < (l₁ * y ^ 2 / D) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
        refine ((tendsto_rpow_neg_nhdsWithin_zero_atTop
          (by norm_num : (0 : ℝ) < 1 / 3)).atTop_mul_const hpos_c).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with p hp
        exact (hu1_val (Set.mem_Ioi.mp hp)).symm
      have hzero : Tendsto (fun p : ℝ ↦ s (scalVarU l₁ (3 / 2) p (t_of p)) y)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        refine tendsto_abs_le_decay_zero ?_ hu1_top hb₁_top
        filter_upwards [self_mem_nhdsWithin] with p hp
        have hp_pos : 0 < p := Set.mem_Ioi.mp hp
        have hnn : 0 ≤ scalVarU l₁ (3 / 2) p (t_of p) :=
          (scalVarU_pos hl₁ hp_pos.ne' (ht_pos hp_pos)).le
        have hle := hb₁_bound (scalVarU l₁ (3 / 2) p (t_of p)) y
        rwa [abs_of_nonneg hnn] at hle
      have hconst : Tendsto (fun p : ℝ ↦ s (scalVarU l₁ (3 / 2) p (t_of p)) y)
          (𝓝[>] (0 : ℝ)) (𝓝 (s 0 y)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with p hp
        have hp_pos : 0 < p := Set.mem_Ioi.mp hp
        rw [← hu2_val hp_pos, h_indep p (t_of p) hp_pos (ht_pos hp_pos)]
      exact tendsto_nhds_unique hconst hzero
    have h0_lim : Tendsto (fun y : ℝ ↦ s 0 y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hs_zero_y y (Set.mem_Ioi.mp hy)).symm
    have h1_lim : Tendsto (fun y : ℝ ↦ s 0 y) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Tendsto (fun y : ℝ ↦ ((0 : ℝ), y)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ), (0 : ℝ))) :=
        tendsto_const_nhds.prodMk_nhds
          (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
      simpa only [Function.comp_def, Function.uncurry_apply_pair, hs_init] using
        (hs_cont.continuousAt (x := (0, 0))).tendsto.comp hc
    exact one_ne_zero (tendsto_nhds_unique h1_lim h0_lim)
  · have h_all_one : ∀ p t : ℝ, 0 < p → 0 < t →
        s (scalVarU l₁ (3 / 2) p t) (scalVarU D 2 p t) = 1 := by
      intro p t hp ht
      have hc1 : 0 < z / (3 / 2) - 1 := by linarith
      have hc2 : 0 < z / 2 - 1 := by linarith
      have hu1_zero : Tendsto (fun lam : ℝ ↦ scalVarU l₁ (3 / 2) (lam * p) (lam ^ (-z) * t))
          atTop (𝓝 0) := by
        have hrew : ∀ᶠ lam in atTop,
            scalVarU l₁ (3 / 2) (lam * p) (lam ^ (-z) * t) =
              lam ^ (-(z / (3 / 2) - 1)) * scalVarU l₁ (3 / 2) p t := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
          rw [h_scal l₁ (3 / 2) p t lam hl₁ (by norm_num) ht hlam]
          congr 2; ring
        have hlim : Tendsto (fun lam : ℝ ↦ lam ^ (-(z / (3 / 2) - 1)) * scalVarU l₁ (3 / 2) p t)
            atTop (𝓝 0) := by
          simpa only [zero_mul] using (tendsto_rpow_neg_atTop_zero hc1).mul_const _
        exact hlim.congr' (hrew.mono fun _ h ↦ h.symm)
      have hu2_zero : Tendsto (fun lam : ℝ ↦ scalVarU D 2 (lam * p) (lam ^ (-z) * t))
          atTop (𝓝 0) := by
        have hrew : ∀ᶠ lam in atTop,
            scalVarU D 2 (lam * p) (lam ^ (-z) * t) =
              lam ^ (-(z / 2 - 1)) * scalVarU D 2 p t := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
          rw [h_scal D 2 p t lam hD two_pos ht hlam]
          congr 2; ring
        have hlim : Tendsto (fun lam : ℝ ↦ lam ^ (-(z / 2 - 1)) * scalVarU D 2 p t)
            atTop (𝓝 0) := by
          simpa only [zero_mul] using (tendsto_rpow_neg_atTop_zero hc2).mul_const _
        exact hlim.congr' (hrew.mono fun _ h ↦ h.symm)
      have hlim : Tendsto (fun lam : ℝ ↦
            s (scalVarU l₁ (3 / 2) (lam * p) (lam ^ (-z) * t))
              (scalVarU D 2 (lam * p) (lam ^ (-z) * t)))
          atTop (𝓝 1) := by
        simpa only [Function.comp_def, Function.uncurry_apply_pair, hs_init] using
          (hs_cont.continuousAt (x := (0, 0))).tendsto.comp (hu1_zero.prodMk_nhds hu2_zero)
      have hconst : Tendsto (fun lam : ℝ ↦
            s (scalVarU l₁ (3 / 2) (lam * p) (lam ^ (-z) * t))
              (scalVarU D 2 (lam * p) (lam ^ (-z) * t)))
          atTop (𝓝 (s (scalVarU l₁ (3 / 2) p t) (scalVarU D 2 p t))) :=
        tendsto_const_nhds.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun lam hlam ↦
          (hs_inv p t lam hp ht hlam).symm)
      exact tendsto_nhds_unique hconst hlim
    have hu2_top : Tendsto (fun t : ℝ ↦ scalVarU D 2 1 t) atTop atTop := by
      have hrew : ∀ᶠ t in atTop, scalVarU D 2 1 t = t ^ (1 / (2 : ℝ)) * D ^ (1 / (2 : ℝ)) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [scalVarU_def, abs_one, Real.one_rpow, mul_one, Real.mul_rpow hD.le ht, mul_comm]
      exact ((tendsto_rpow_atTop_sp (by norm_num)).atTop_mul_const
        (Real.rpow_pos_of_pos hD _)).congr' (hrew.mono fun _ h ↦ h.symm)
    have hzero : Tendsto (fun t : ℝ ↦ s (scalVarU l₁ (3 / 2) 1 t) (scalVarU D 2 1 t))
        atTop (𝓝 0) := by
      refine tendsto_abs_le_decay_zero ?_ hu2_top hb₂_top
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hnn := (scalVarU_pos (z := 2) hD one_ne_zero ht).le
      have hle := hb₂_bound (scalVarU l₁ (3 / 2) 1 t) (scalVarU D 2 1 t)
      rwa [abs_of_nonneg hnn] at hle
    have hconst : Tendsto (fun t : ℝ ↦ s (scalVarU l₁ (3 / 2) 1 t) (scalVarU D 2 1 t))
        atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦
        (h_all_one 1 t one_pos ht).symm)
    exact one_ne_zero (tendsto_nhds_unique hconst hzero)

/-- `ewGaussianDSF` solves the Edwards-Wilkinson equation `\label{MCTintEW}`. -/
theorem satisfiesMCTIntEW_ewGaussianDSF (z₁ : ℝ) : SatisfiesMCTIntEW z₁ 2 ewGaussianDSF := by
  rw [satisfiesMCTIntEW_def]
  exact fun _ hy ↦ sTildeStar_ewGaussian_zero_left hy

/-- Exact Edwards-Wilkinson Gaussian DSF at $\kappa > 1/2$, $\chi = 2$ (lines 1848–1855). -/
theorem ewGaussianDSF_mesoDSFStar_eq {K g D κ p t : ℝ} (hD : 0 ≤ D) (hκ : 1 / 2 < κ) (ht : 0 ≤ t) :
    mesoDSFStar K g D κ 2 ewGaussianDSF p t =
      (K / Real.sqrt (2 * Real.pi)) * Real.exp (-(D * |p| ^ 2 * t)) := by
  have hcrit : critChi κ = 2 := by rw [critChi_def]; exact min_eq_right (by linarith)
  rw [mesoDSFStar_def, hcrit, ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_left hκ,
    ewGaussianDSF_def, scalVarU_def, Real.rpow_two,
    ← Real.rpow_natCast ((D * |p| ^ 2 * t) ^ (1 / (2 : ℝ))) 2,
    ← Real.rpow_mul (mul_nonneg (mul_nonneg hD (sq_nonneg |p|)) ht)]
  norm_num

end ScaleInvarianceAndEW

/-! ### Macroscopic limit, phase diagram, and gradient bound -/

section MacroscopicAndPhaseDiagram

/-- Literal un-evaluated pre-limit expression printed as `\label{MCTmacrosol}` (lines 1887–1905
of Schütz `arXiv:2306.14825v1`), retaining $\varepsilon^{1 - a / z_i}$ inside $s$. -/
def mesoDSFStarMacroPreLimit (K g D κ χ a ε : ℝ) (s : ℝ → ℝ → ℝ) (p t : ℝ) : ℝ :=
  let u₁ := scalVarU (Real.sqrt 2 * |g|) (3 / 2) p t
  let u₂ := scalVarU D 2 p t
  (K / Real.sqrt (2 * Real.pi)) *
    if χ < critChi κ then 1
    else if χ = critChi κ then
      if 1 / 2 < κ then s 0 (ε ^ (1 - a / 2) * u₂)
      else if κ = 1 / 2 then s (ε ^ (1 - a / (3 / 2)) * u₁) (ε ^ (1 - a / 2) * u₂)
      else s (ε ^ (1 - a / (3 / 2)) * u₁) 0
    else 0

/-- Definitional expansion of `mesoDSFStarMacroPreLimit`. -/
theorem mesoDSFStarMacroPreLimit_def (K g D κ χ a ε : ℝ) (s : ℝ → ℝ → ℝ) (p t : ℝ) :
    mesoDSFStarMacroPreLimit K g D κ χ a ε s p t =
      (K / Real.sqrt (2 * Real.pi)) *
        if χ < critChi κ then 1
        else if χ = critChi κ then
          if 1 / 2 < κ then s 0 (ε ^ (1 - a / 2) * scalVarU D 2 p t)
          else if κ = 1 / 2 then
            s (ε ^ (1 - a / (3 / 2)) * scalVarU (Real.sqrt 2 * |g|) (3 / 2) p t)
              (ε ^ (1 - a / 2) * scalVarU D 2 p t)
          else s (ε ^ (1 - a / (3 / 2)) * scalVarU (Real.sqrt 2 * |g|) (3 / 2) p t) 0
        else 0 := by rfl

/-- Exact algebraic equality showing `mesoDSFStar` at $(\varepsilon p, \varepsilon^{-a} t)$
equals `mesoDSFStarMacroPreLimit` for $\varepsilon > 0$, $D \ge 0$, and $t \ge 0$. -/
theorem mesoDSFStar_macro_arg_eq {K g D κ χ a ε p t : ℝ} {s : ℝ → ℝ → ℝ}
    (hD : 0 ≤ D) (hε : 0 < ε) (ht : 0 ≤ t) :
    mesoDSFStar K g D κ χ s (ε * p) (ε ^ (-a) * t) =
      mesoDSFStarMacroPreLimit K g D κ χ a ε s p t := by
  rw [mesoDSFStar_def, mesoDSFStarMacroPreLimit_def,
    scalVarU_macro_mul (l := Real.sqrt 2 * |g|) (z := 3 / 2) (by positivity) ht hε (by norm_num),
    scalVarU_macro_mul (l := D) (z := 2) hD ht hε two_ne_zero]

/-- Evaluated macroscopic limit $S^\bullet(p, t) = \lim_{\varepsilon \to 0^+} S^\ast(\varepsilon p,
\varepsilon^{-a} t)$ of `\label{MCTmacrosol}`. -/
def macroDSFStar (K g D κ χ a : ℝ) (s : ℝ → ℝ → ℝ) (p t : ℝ) : ℝ :=
  let u₁ := scalVarU (Real.sqrt 2 * |g|) (3 / 2) p t
  let u₂ := scalVarU D 2 p t
  (K / Real.sqrt (2 * Real.pi)) *
    if χ < critChi κ then 1
    else if χ = critChi κ then
      if 1 / 2 < κ then
        if a < 2 then s 0 0 else if a = 2 then s 0 u₂ else 0
      else
        if a < 3 / 2 then s 0 0 else if a = 3 / 2 then s u₁ 0 else 0
    else 0

/-- Definitional expansion of `macroDSFStar`. -/
theorem macroDSFStar_def (K g D κ χ a : ℝ) (s : ℝ → ℝ → ℝ) (p t : ℝ) :
    macroDSFStar K g D κ χ a s p t =
      (K / Real.sqrt (2 * Real.pi)) *
        if χ < critChi κ then 1
        else if χ = critChi κ then
          if 1 / 2 < κ then
            if a < 2 then s 0 0 else if a = 2 then s 0 (scalVarU D 2 p t) else 0
          else
            if a < 3 / 2 then s 0 0
            else if a = 3 / 2 then s (scalVarU (Real.sqrt 2 * |g|) (3 / 2) p t) 0 else 0
        else 0 := by rfl

/-- Convergence $S^\ast(\varepsilon p, \varepsilon^{-a} t) \to S^\bullet(p, t)$ as
$\varepsilon \to 0^+$ evaluating `\label{MCTmacrosol}` to `macroDSFStar`. -/
theorem macroscopicDSF_mesoDSFStar_eq {K D g κ χ a p t : ℝ} {s : ℝ → ℝ → ℝ}
    {b₁ b₂ : ℝ → ℝ}
    (hD : 0 < D) (hg : g ≠ 0) (hp : p ≠ 0) (ht : 0 < t)
    (hs_cont : Continuous (Function.uncurry s))
    (hb₁_bound : ∀ u v, |s u v| ≤ b₁ |u|) (hb₂_bound : ∀ u v, |s u v| ≤ b₂ |v|)
    (hb₁_top : Tendsto b₁ atTop (𝓝 0)) (hb₂_top : Tendsto b₂ atTop (𝓝 0)) :
    Tendsto (fun ε ↦ mesoDSFStar K g D κ χ s (ε * p) (ε ^ (-a) * t)) (𝓝[>] (0 : ℝ))
        (𝓝 (macroDSFStar K g D κ χ a s p t)) ∧
      macroscopicDSF a (mesoDSFStar K g D κ χ s) p t = macroDSFStar K g D κ χ a s p t := by
  set l₁ := Real.sqrt 2 * |g|
  have hl₁ : 0 < l₁ := by dsimp [l₁]; positivity
  set u₁ := scalVarU l₁ (3 / 2) p t
  set u₂ := scalVarU D 2 p t
  have hu₁ : 0 < u₁ := scalVarU_pos hl₁ hp ht
  have hu₂ : 0 < u₂ := scalVarU_pos hD hp ht
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      mesoDSFStar K g D κ χ s (ε * p) (ε ^ (-a) * t) =
        mesoDSFStarMacroPreLimit K g D κ χ a ε s p t := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mesoDSFStar_macro_arg_eq hD.le (Set.mem_Ioi.mp hε) ht.le
  have hlim_pre : Tendsto (fun ε ↦ mesoDSFStarMacroPreLimit K g D κ χ a ε s p t) (𝓝[>] (0 : ℝ))
      (𝓝 (macroDSFStar K g D κ χ a s p t)) := by
    rw [macroDSFStar_def]
    simp only [mesoDSFStarMacroPreLimit_def]
    refine tendsto_const_nhds.mul ?_
    rcases lt_trichotomy χ (critChi κ) with hlt | heqχ | hgt
    · simp only [ite_eq_left hlt]; exact tendsto_const_nhds
    · simp only [ite_eq_right (not_lt_of_ge heqχ.symm.le), ite_eq_left heqχ]
      by_cases hκ : 1 / 2 < κ
      · simp only [ite_eq_left hκ]
        rcases lt_trichotomy a 2 with ha | ha | ha
        · simp only [ite_eq_left ha]
          have hpow : Tendsto (fun ε : ℝ ↦ ε ^ (1 - a / 2) * u₂) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            simpa only [zero_mul] using
              (tendsto_rpow_nhdsWithin_zero_sp (by linarith)).mul_const u₂
          exact (hs_cont.continuousAt (x := (0, 0))).tendsto.comp
            (tendsto_const_nhds.prodMk_nhds hpow)
        · simp only [ite_eq_right (not_lt_of_ge ha.symm.le), ite_eq_left ha]
          subst ha
          simp only [show (1 - (2 : ℝ) / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul]
          exact tendsto_const_nhds
        · simp only [ite_eq_right (not_lt_of_gt ha), ite_eq_right (ne_of_gt ha)]
          have hc : 0 < a / 2 - 1 := by linarith
          have ha2_top : Tendsto (fun ε : ℝ ↦ ε ^ (1 - a / 2) * u₂) (𝓝[>] (0 : ℝ)) atTop := by
            have hrew : (fun ε : ℝ ↦ ε ^ (1 - a / 2) * u₂) =
                fun ε ↦ ε ^ (-(a / 2 - 1)) * u₂ := by ext ε; congr 2; ring
            rw [hrew]
            exact (tendsto_rpow_neg_nhdsWithin_zero_atTop hc).atTop_mul_const hu₂
          refine tendsto_abs_le_decay_zero ?_ ha2_top hb₂_top
          filter_upwards [self_mem_nhdsWithin] with ε hε
          have hnn : 0 ≤ ε ^ (1 - a / 2) * u₂ :=
            mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hε).le _) hu₂.le
          have hle := hb₂_bound 0 (ε ^ (1 - a / 2) * u₂)
          rwa [abs_of_nonneg hnn] at hle
      · simp only [ite_eq_right hκ]
        by_cases hκeq : κ = 1 / 2
        · simp only [ite_eq_left hκeq]
          rcases lt_trichotomy a (3 / 2) with ha | ha | ha
          · simp only [ite_eq_left ha]
            have h1 : Tendsto (fun ε : ℝ ↦ ε ^ (1 - a / (3 / 2)) * u₁)
                (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              simpa only [zero_mul] using
                (tendsto_rpow_nhdsWithin_zero_sp (by linarith)).mul_const u₁
            have h2 : Tendsto (fun ε : ℝ ↦ ε ^ (1 - a / 2) * u₂)
                (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              simpa only [zero_mul] using
                (tendsto_rpow_nhdsWithin_zero_sp (by linarith)).mul_const u₂
            exact (hs_cont.continuousAt (x := (0, 0))).tendsto.comp (h1.prodMk_nhds h2)
          · simp only [ite_eq_right (not_lt_of_ge ha.symm.le), ite_eq_left ha]
            subst ha
            simp only [show (1 - (3 / 2 : ℝ) / (3 / 2 : ℝ) : ℝ) = 0 by norm_num,
              Real.rpow_zero, one_mul]
            have h2 : Tendsto (fun ε : ℝ ↦ ε ^ (1 - (3 / 2 : ℝ) / 2) * u₂)
                (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              simpa only [zero_mul] using
                (tendsto_rpow_nhdsWithin_zero_sp (by norm_num)).mul_const u₂
            exact (hs_cont.continuousAt (x := (u₁, 0))).tendsto.comp
              (tendsto_const_nhds.prodMk_nhds h2)
          · simp only [ite_eq_right (not_lt_of_gt ha), ite_eq_right (ne_of_gt ha)]
            have hc : 0 < a / (3 / 2) - 1 := by linarith
            have ha1_top : Tendsto (fun ε : ℝ ↦ ε ^ (1 - a / (3 / 2)) * u₁)
                (𝓝[>] (0 : ℝ)) atTop := by
              have hrew : (fun ε : ℝ ↦ ε ^ (1 - a / (3 / 2)) * u₁) =
                  fun ε ↦ ε ^ (-(a / (3 / 2) - 1)) * u₁ := by ext ε; congr 2; ring
              rw [hrew]
              exact (tendsto_rpow_neg_nhdsWithin_zero_atTop hc).atTop_mul_const hu₁
            refine tendsto_abs_le_decay_zero ?_ ha1_top hb₁_top
            filter_upwards [self_mem_nhdsWithin] with ε hε
            have hnn : 0 ≤ ε ^ (1 - a / (3 / 2)) * u₁ :=
              mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hε).le _) hu₁.le
            have hle := hb₁_bound (ε ^ (1 - a / (3 / 2)) * u₁) (ε ^ (1 - a / 2) * u₂)
            rwa [abs_of_nonneg hnn] at hle
        · simp only [ite_eq_right hκeq]
          rcases lt_trichotomy a (3 / 2) with ha | ha | ha
          · simp only [ite_eq_left ha]
            have h1 : Tendsto (fun ε : ℝ ↦ ε ^ (1 - a / (3 / 2)) * u₁)
                (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              simpa only [zero_mul] using
                (tendsto_rpow_nhdsWithin_zero_sp (by linarith)).mul_const u₁
            exact (hs_cont.continuousAt (x := (0, 0))).tendsto.comp
              (h1.prodMk_nhds tendsto_const_nhds)
          · simp only [ite_eq_right (not_lt_of_ge ha.symm.le), ite_eq_left ha]
            subst ha
            simp only [show (1 - (3 / 2 : ℝ) / (3 / 2 : ℝ) : ℝ) = 0 by norm_num,
              Real.rpow_zero, one_mul]
            exact tendsto_const_nhds
          · simp only [ite_eq_right (not_lt_of_gt ha), ite_eq_right (ne_of_gt ha)]
            have hc : 0 < a / (3 / 2) - 1 := by linarith
            have ha1_top : Tendsto (fun ε : ℝ ↦ ε ^ (1 - a / (3 / 2)) * u₁)
                (𝓝[>] (0 : ℝ)) atTop := by
              have hrew : (fun ε : ℝ ↦ ε ^ (1 - a / (3 / 2)) * u₁) =
                  fun ε ↦ ε ^ (-(a / (3 / 2) - 1)) * u₁ := by ext ε; congr 2; ring
              rw [hrew]
              exact (tendsto_rpow_neg_nhdsWithin_zero_atTop hc).atTop_mul_const hu₁
            refine tendsto_abs_le_decay_zero ?_ ha1_top hb₁_top
            filter_upwards [self_mem_nhdsWithin] with ε hε
            have hnn : 0 ≤ ε ^ (1 - a / (3 / 2)) * u₁ :=
              mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hε).le _) hu₁.le
            have hle := hb₁_bound (ε ^ (1 - a / (3 / 2)) * u₁) 0
            rwa [abs_of_nonneg hnn] at hle
    · simp only [ite_eq_right (not_lt_of_gt hgt), ite_eq_right (ne_of_gt hgt)]
      exact tendsto_const_nhds
  have htend := hlim_pre.congr' (heq.mono fun _ h ↦ h.symm)
  exact ⟨htend, by rw [macroscopicDSF_def]; exact htend.limUnder_eq⟩

/-- Macroscopic DSF specialization at $a = z_1 = 3/2$ on the critical line $\chi = \chi^\ast$
(lines 1913–1920): $1$ for $\kappa > 1/2$ and $s(u_1, 0)$ for $\kappa \le 1/2$. -/
theorem macroDSFStar_three_halves {K g D κ p t : ℝ} {s : ℝ → ℝ → ℝ} (hs_init : s 0 0 = 1) :
    macroDSFStar K g D κ (critChi κ) (3 / 2) s p t =
      (K / Real.sqrt (2 * Real.pi)) *
        if 1 / 2 < κ then 1 else s (scalVarU (Real.sqrt 2 * |g|) (3 / 2) p t) 0 := by
  rw [macroDSFStar_def, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  by_cases hκ : 1 / 2 < κ
  · simp only [ite_eq_left hκ, ite_eq_left (by norm_num : (3 / 2 : ℝ) < 2), hs_init]
  · simp only [ite_eq_right hκ, ite_eq_right (lt_irrefl (3 / 2 : ℝ)), ite_true]

/-- Macroscopic DSF specialization at $a = z_2 = 2$ on the critical line $\chi = \chi^\ast$
(lines 1928–1935): $s(0, u_2)$ for $\kappa > 1/2$ and $0$ for $\kappa \le 1/2$. -/
theorem macroDSFStar_two {K g D κ p t : ℝ} {s : ℝ → ℝ → ℝ} :
    macroDSFStar K g D κ (critChi κ) 2 s p t =
      (K / Real.sqrt (2 * Real.pi)) *
        if 1 / 2 < κ then s 0 (scalVarU D 2 p t) else 0 := by
  rw [macroDSFStar_def, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  by_cases hκ : 1 / 2 < κ
  · simp only [ite_eq_left hκ, ite_eq_right (lt_irrefl (2 : ℝ)), ite_true]
  · simp only [ite_eq_right hκ, ite_eq_right (not_lt_of_gt (by norm_num : (3 / 2 : ℝ) < 2)),
      ite_eq_right (by norm_num : (2 : ℝ) ≠ 3 / 2)]

/-- Universal macroscopic scale invariance $S^\bullet(\lambda p, \lambda^{-a} t) = S^\bullet(p, t)$
for all $a \in \mathbb{R}$, $\lambda > 0$, $D \ge 0$, and $t \ge 0$, including $\kappa = 1/2$. -/
theorem macroDSFStar_scale_invariant {K g D κ χ a p t lam : ℝ} {s : ℝ → ℝ → ℝ}
    (hD : 0 ≤ D) (ht : 0 ≤ t) (hlam : 0 < lam) :
    macroDSFStar K g D κ χ a s (lam * p) (lam ^ (-a) * t) =
      macroDSFStar K g D κ χ a s p t := by
  rw [macroDSFStar_def, macroDSFStar_def]
  congr 1
  by_cases h1 : χ < critChi κ
  · simp only [ite_eq_left h1]
  · simp only [ite_eq_right h1]
    by_cases h2 : χ = critChi κ
    · simp only [ite_eq_left h2]
      by_cases hκ : 1 / 2 < κ
      · simp only [ite_eq_left hκ]
        by_cases ha : a < 2
        · simp only [ite_eq_left ha]
        · simp only [ite_eq_right ha]
          by_cases ha2 : a = 2
          · subst ha2
            simp only [ite_true]
            rw [scalVarU_rpow_mul hD ht hlam (two_ne_zero : (2 : ℝ) ≠ 0)]
          · simp only [ite_eq_right ha2]
      · simp only [ite_eq_right hκ]
        by_cases ha : a < 3 / 2
        · simp only [ite_eq_left ha]
        · simp only [ite_eq_right ha]
          by_cases ha32 : a = 3 / 2
          · subst ha32
            simp only [ite_true]
            rw [scalVarU_rpow_mul (by positivity) ht hlam (by norm_num : (3 / 2 : ℝ) ≠ 0)]
          · simp only [ite_eq_right ha32]
    · simp only [ite_eq_right h2]

/-- Phase classification in the $(\kappa, \chi)$ phase diagram. -/
inductive WASEPPhase : Type
  | ballistic
  | kpz
  | sbe
  | ew
  | relaxation
  deriving DecidableEq

/-- Phase assigned to $(\kappa, \chi)$ by `\label{critchi}` and `\label{MCTmesosol}`. -/
def wasepPhaseOf (κ χ : ℝ) : WASEPPhase :=
  if χ < critChi κ then WASEPPhase.ballistic
  else if critChi κ < χ then WASEPPhase.relaxation
  else if κ < 1 / 2 then WASEPPhase.kpz
  else if κ = 1 / 2 then WASEPPhase.sbe
  else WASEPPhase.ew

/-- Definitional expansion of `wasepPhaseOf`. -/
theorem wasepPhaseOf_def (κ χ : ℝ) :
    wasepPhaseOf κ χ =
      if χ < critChi κ then WASEPPhase.ballistic
      else if critChi κ < χ then WASEPPhase.relaxation
      else if κ < 1 / 2 then WASEPPhase.kpz
      else if κ = 1 / 2 then WASEPPhase.sbe
      else WASEPPhase.ew := by rfl

/-- Straight line $4\kappa$ passing through $(0, 0)$ and $(1/2, 2)$ drawn as the KPZ boundary in
`WASEPMCT.eps.png`. -/
def figWASEPMCTKPZRay (κ : ℝ) : ℝ := 4 * κ

/-- Definitional expansion of `figWASEPMCTKPZRay`. -/
theorem figWASEPMCTKPZRay_def (κ : ℝ) : figWASEPMCTKPZRay κ = 4 * κ := by rfl

/-- In `WASEPMCT.eps.png`, the plotted KPZ ray originates at $(0, 0)$ rather than
$(0, \chi^\ast(0)) = (0, 3/2)$. -/
theorem not_fig_wasepmct_origin_eq_critChi :
    figWASEPMCTKPZRay 0 ≠ critChi 0 := by
  rw [figWASEPMCTKPZRay_def, critChi_def]
  norm_num

/-- On the entire moderate-bias range $0 \le \kappa < 1/2$, the straight ray $4\kappa$ drawn in
`WASEPMCT.eps.png` lies strictly below the true critical curve $\chi^\ast(\kappa) = 3/2 + \kappa$.
-/
theorem fig_wasepmct_kpz_ray_lt_critChi {κ : ℝ} (hκ : κ < 1 / 2) :
    figWASEPMCTKPZRay κ < critChi κ := by
  rw [figWASEPMCTKPZRay_def, critChi_def, min_eq_left (by linarith)]
  linarith

end MacroscopicAndPhaseDiagram

/-! ### Section 5 controlled discrete gradient error bound -/

section DiscreteGradientBound

private lemma sin_le_self_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t := by
  let f : ℝ → ℝ := fun x ↦ x - Real.sin x
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    (continuous_id.sub Real.continuous_sin).continuousOn
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Ici 0)) :=
    (differentiable_id.sub Real.differentiable_sin).differentiableOn
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hf_cont hf_diff fun x _ ↦ ?_
    have hd : HasDerivAt f (1 - Real.cos x) x := (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
    rw [hd.deriv]
    linarith [Real.cos_le_one x]
  have h0 := hf_mono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [f, Real.sin_zero, sub_zero] at h0
  linarith

private lemma one_sub_sq_div_two_le_cos {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 ≤ Real.cos t := by
  let f : ℝ → ℝ := fun x ↦ Real.cos x - (1 - x ^ 2 / 2)
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    (Real.continuous_cos.sub (continuous_const.sub
      ((continuous_pow 2).div_const 2))).continuousOn
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Ici 0)) :=
    (Real.differentiable_cos.sub (differentiable_const _ |>.sub
      ((differentiable_pow 2).div_const 2))).differentiableOn
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hf_cont hf_diff fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hd : HasDerivAt f (-Real.sin x + x) x :=
      ((Real.hasDerivAt_cos x).sub
        ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv
        (by norm_num)
    rw [hd.deriv]
    linarith [sin_le_self_nonneg (Set.mem_Ioi.mp hx).le]
  have h0 := hf_mono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [f, Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero, sub_self] at h0
  linarith

private lemma sub_cube_div_six_le_sin {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 ≤ Real.sin t := by
  let f : ℝ → ℝ := fun x ↦ Real.sin x - (x - x ^ 3 / 6)
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    (Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Ici 0)) :=
    (Real.differentiable_sin.sub (differentiable_id.sub
      ((differentiable_pow 3).div_const 6))).differentiableOn
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hf_cont hf_diff fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hd : HasDerivAt f (Real.cos x - (1 - x ^ 2 / 2)) x :=
      ((Real.hasDerivAt_sin x).sub
        ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv
        (by norm_num; ring)
    rw [hd.deriv]
    linarith [one_sub_sq_div_two_le_cos (Set.mem_Ioi.mp hx).le]
  have h0 := hf_mono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [f, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at h0
  linarith

private lemma cos_le_one_sub_sq_div_two_add_pow_four_div {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  let f : ℝ → ℝ := fun x ↦ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
      ((continuous_pow 4).div_const 24)).sub Real.continuous_cos).continuousOn
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Ici 0)) :=
    (((differentiable_const _ |>.sub ((differentiable_pow 2).div_const 2)).add
      ((differentiable_pow 4).div_const 24)).sub Real.differentiable_cos).differentiableOn
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hf_cont hf_diff fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hd : HasDerivAt f (-x + x ^ 3 / 6 + Real.sin x) x :=
      ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)).congr_deriv
        (by norm_num; ring)
    rw [hd.deriv]
    linarith [sub_cube_div_six_le_sin (Set.mem_Ioi.mp hx).le]
  have h0 := hf_mono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.cos_zero, sub_self] at h0
  linarith

/-- Quantitative Section 5 error bound for the discrete Laplacian eigenvalue in `\label{apprx3}`:
for every $q \neq 0$, $|\mathsf{e}(q) / q^2 - 1| \le q^2 / 12$. -/
theorem abs_lapEigenval_div_sq_sub_one_le {q : ℝ} (hq : q ≠ 0) :
    |lapEigenval q / q ^ 2 - 1| ≤ q ^ 2 / 12 := by
  have hnn : 0 ≤ |q| := abs_nonneg q
  have hcos_ge : 1 - q ^ 2 / 2 ≤ Real.cos q := by
    simpa only [sq_abs, Real.cos_abs] using one_sub_sq_div_two_le_cos hnn
  have hcos_le : Real.cos q ≤ 1 - q ^ 2 / 2 + q ^ 4 / 24 := by
    have h4 : |q| ^ 4 = q ^ 4 := by rw [show |q| ^ 4 = (|q| ^ 2) ^ 2 by ring, sq_abs]; ring
    simpa only [sq_abs, h4, Real.cos_abs] using cos_le_one_sub_sq_div_two_add_pow_four_div hnn
  have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq
  have hnum_le : lapEigenval q ≤ q ^ 2 := by rw [lapEigenval_def]; linarith
  have hnum_ge : q ^ 2 - q ^ 4 / 12 ≤ lapEigenval q := by rw [lapEigenval_def]; linarith
  have hdiv_le : lapEigenval q / q ^ 2 ≤ 1 := (div_le_one hq2).mpr hnum_le
  have hdiv_ge : 1 - q ^ 2 / 12 ≤ lapEigenval q / q ^ 2 := by
    have h1 : (1 - q ^ 2 / 12) * q ^ 2 ≤ lapEigenval q := by
      have : (1 - q ^ 2 / 12) * q ^ 2 = q ^ 2 - q ^ 4 / 12 := by ring
      linarith
    exact (le_div_iff₀ hq2).mpr h1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end DiscreteGradientBound

end Papers.arxiv_2306_14825

end

end
