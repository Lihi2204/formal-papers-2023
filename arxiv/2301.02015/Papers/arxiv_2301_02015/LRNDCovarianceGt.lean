module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatas Surgailis, "Scaling transition for
   singular linear random fields on $\mathbb{Z}^2$: spectral approach", arXiv:2301.02015,
   https://arxiv.org/abs/2301.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.02015/README.md.
-/

public import Papers.arxiv_2301_02015.LRNDRescale

import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2301_02015.RadialIntegrability

/-!
# Long-Range Negative Dependence: Covariance Limits for $\gamma > \gamma_0$

Formalizes the partial-sum covariance convergence `\eqref{Rlim}` for the supercritical anisotropy
regime $\gamma > \gamma_0 = \upsilon_1/\upsilon_2$ (covering both $\upsilon_1 + \mu\upsilon_1/
\upsilon_2 < 1$ and $\upsilon_1 + \mu\upsilon_1/\upsilon_2 > 1$) under `AssumptionFLRND2` in
Donatas Surgailis, *Scaling transition for singular linear random fields on $\mathbb{Z}^2$: spectral
approach* (`arXiv:2301.02015`).

## Main declarations
- `tendsto_scaledCov_flrnd2_gt_lt`: covariance limit `\eqref{Rlim}` for $\gamma > \gamma_0$ and
  $\upsilon_1 + \mu \upsilon_1 / \upsilon_2 < 1$.
- `tendsto_scaledCov_flrnd2_gt_gt`: covariance limit `\eqref{Rlim}` for $\gamma > \gamma_0$ and
  $1 < \upsilon_1 + \mu \upsilon_1 / \upsilon_2$.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: Theorem 3 (`\label{thmGaussLRND}`),
  `\eqref{kappaLRND}`, `\eqref{kappaLRND1}`.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate

section LRNDCovarianceGt

private lemma tendsto_f_rescale_flrnd2_gt_lt {v₁ v₂ mu ell gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L f) (hgamma : v₁ / v₂ < gamma)
    {u : ℝ × ℝ} (hu1 : u.1 ≠ 0) (hu2 : u.2 ≠ 0) :
    Tendsto (fun lam : ℝ ↦
        lam ^ (-(v₁ + mu * v₁ / v₂ - gamma * mu)) * f (u.1 / lam, u.2 / lam ^ gamma)) atTop
      (𝓝 (ell * |u.1| ^ (-(v₁ + mu * v₁ / v₂)) * |u.2| ^ mu)) := by
  have hgamma_pos : 0 < gamma := (div_pos hF.v₁_pos hF.v₂_pos).trans hgamma
  have hdiv_zero : Tendsto (fun lam : ℝ ↦ (u.1 / lam, u.2 / lam ^ gamma)) atTop
      (nhdsWithin (0, 0) {x : ℝ × ℝ | x.2 ≠ 0}) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [nhds_prod_eq]
      exact ((tendsto_const_nhds (x := u.1)).div_atTop tendsto_id).prodMk
        ((tendsto_const_nhds (x := u.2)).div_atTop (tendsto_rpow_atTop hgamma_pos))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      exact div_ne_zero hu2 (Real.rpow_pos_of_pos hlam gamma).ne'
  have h_f := hF.asymp_f.comp hdiv_zero
  let sgn : ℝ := if 0 < u.1 then 1 else -1
  let y₂ : ℝ → ℝ := fun lam ↦ sgn * (|u.1| ^ (-v₁ / v₂) * lam ^ (v₁ / v₂ - gamma) * u.2)
  have hy2_tend : Tendsto y₂ atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hgamma)).const_mul
      (sgn * |u.1| ^ (-v₁ / v₂))).mul_const u.2
    rw [mul_zero, zero_mul] at h
    refine h.congr fun lam ↦ ?_
    dsimp only [y₂]
    rw [neg_sub]; ring
  have hL_lim : Tendsto (fun lam : ℝ ↦ L (u.1 / lam, u.2 / lam ^ gamma) /
      (ell * |u.1| ^ (-mu * v₁ / v₂) * |u.2| ^ mu * lam ^ (mu * v₁ / v₂ - gamma * mu)))
      atTop (𝓝 1) := by
    have hy_in : Tendsto (fun lam : ℝ ↦ (1, y₂ lam)) atTop
        (nhdsWithin (1, 0) {x : ℝ × ℝ | x.2 ≠ 0}) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · rw [nhds_prod_eq]; exact tendsto_const_nhds.prodMk hy2_tend
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        have hsgn : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
        exact mul_ne_zero hsgn (mul_ne_zero (mul_ne_zero
          (Real.rpow_pos_of_pos (abs_pos.mpr hu1) _).ne'
          (Real.rpow_pos_of_pos hlam _).ne') hu2)
    have hL_ax := hF.asymp_L_axis.comp hy_in
    have hrho_lim : Tendsto (fun lam : ℝ ↦ anisoRadial v₁ v₂ (1, y₂ lam)) atTop (𝓝 1) := by
      have hpow : Tendsto (fun lam : ℝ ↦ |y₂ lam| ^ v₂) atTop (𝓝 0) := by
        have h := (continuous_abs.tendsto 0 |>.comp hy2_tend).rpow_const
          (p := v₂) (Or.inr hF.v₂_pos.le)
        simpa [Real.zero_rpow hF.v₂_pos.ne'] using h
      have h1 : Tendsto (fun lam : ℝ ↦ |(1 : ℝ)| ^ v₁ + |y₂ lam| ^ v₂) atTop (𝓝 (1 + 0)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hpow
      rw [add_zero] at h1
      exact h1.congr fun lam ↦ by simp [anisoRadial_def]
    have hden_lim : Tendsto (fun lam : ℝ ↦ (anisoRadial v₁ v₂ (1, y₂ lam)) ^ (mu / v₂))
        atTop (𝓝 1) := by
      simpa [Real.one_rpow] using hrho_lim.rpow_const (Or.inr (div_pos hF.mu_pos hF.v₂_pos).le)
    have hprod := hL_ax.div hden_lim one_ne_zero
    rw [div_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have ha1 : 0 < |u.1| := abs_pos.mpr hu1
    have hmu_pos : 0 < (|u.1| / lam) ^ (-v₁) := Real.rpow_pos_of_pos (div_pos ha1 hlam) _
    have hL_eq : L (u.1 / lam, u.2 / lam ^ gamma) = L (1, y₂ lam) := by
      have hsc := hF.inv_L ((|u.1| / lam) ^ (-v₁)) hmu_pos (u.1 / lam, u.2 / lam ^ gamma)
        (fun h0 ↦ hu2 (div_eq_zero_iff.mp (congrArg Prod.snd h0) |>.resolve_right
          (Real.rpow_pos_of_pos hlam gamma).ne'))
      have h1 : ((|u.1| / lam) ^ (-v₁)) ^ (1 / v₁) * (u.1 / lam) = sgn := by
        rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hlam.le), neg_mul, one_div,
          mul_inv_cancel₀ hF.v₁_pos.ne', Real.rpow_neg_one, inv_div]
        rcases lt_or_gt_of_ne hu1 with hn | hp
        · dsimp [sgn]
          simp only [hn.not_gt, ↓reduceIte]
          rw [abs_of_neg hn]
          field_simp [hu1, hlam.ne']
        · dsimp [sgn]; simp only [hp, ↓reduceIte]; rw [abs_of_pos hp]; field_simp [hu1, hlam.ne']
      have h2 : ((|u.1| / lam) ^ (-v₁)) ^ (1 / v₂) * (u.2 / lam ^ gamma) = sgn * y₂ lam := by
        have h_pow : ((|u.1| / lam) ^ (-v₁)) ^ (1 / v₂) =
            |u.1| ^ (-v₁ / v₂) * lam ^ (v₁ / v₂) := by
          rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hlam.le),
            Real.div_rpow (abs_nonneg _) hlam.le, div_eq_mul_inv,
            ← Real.rpow_neg hlam.le,
            show -v₁ * (1 / v₂) = -v₁ / v₂ by ring,
            show -(-v₁ / v₂) = v₁ / v₂ by ring]
        have hs2 : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> ring
        rw [h_pow]
        dsimp only [y₂]
        calc |u.1| ^ (-v₁ / v₂) * lam ^ (v₁ / v₂) * (u.2 / lam ^ gamma)
            = |u.1| ^ (-v₁ / v₂) * (lam ^ (v₁ / v₂) * lam ^ (-gamma)) * u.2 := by
              rw [Real.rpow_neg hlam.le]; ring
          _ = (sgn * sgn) * (|u.1| ^ (-v₁ / v₂) * lam ^ (v₁ / v₂ - gamma) * u.2) := by
              rw [← Real.rpow_add hlam, ← sub_eq_add_neg, hs2, one_mul]
          _ = sgn * (sgn * (|u.1| ^ (-v₁ / v₂) * lam ^ (v₁ / v₂ - gamma) * u.2)) := by ring
      rw [← hsc, h1, h2]
      rcases lt_or_gt_of_ne hu1 with hn | hp
      · dsimp [sgn]; simp only [hn.not_gt, ↓reduceIte, neg_one_mul]
        exact hF.even_L (1, y₂ lam)
      · dsimp [sgn]; simp only [hp, ↓reduceIte, one_mul]
    have hrho_pos : 0 < anisoRadial v₁ v₂ (1, y₂ lam) :=
      anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos (by simp)
    have hy2_abs : |y₂ lam| ^ mu =
        |u.1| ^ (-mu * v₁ / v₂) * |u.2| ^ mu * lam ^ (mu * v₁ / v₂ - gamma * mu) := by
      have hsabs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      dsimp only [y₂]
      rw [abs_mul, hsabs, one_mul, abs_mul, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos ha1 _), abs_of_pos (Real.rpow_pos_of_pos hlam _),
        Real.mul_rpow (by positivity) (abs_nonneg _),
        Real.mul_rpow (Real.rpow_nonneg ha1.le _) (Real.rpow_nonneg hlam.le _),
        ← Real.rpow_mul ha1.le, ← Real.rpow_mul hlam.le]
      have he1 : -v₁ / v₂ * mu = -mu * v₁ / v₂ := by ring
      have he2 : (v₁ / v₂ - gamma) * mu = mu * v₁ / v₂ - gamma * mu := by ring
      rw [he1, he2]; ring
    have h_div_pow' : (|y₂ lam| / anisoRadial v₁ v₂ (1, y₂ lam) ^ (1 / v₂)) ^ mu *
        anisoRadial v₁ v₂ (1, y₂ lam) ^ (mu / v₂) =
        |u.1| ^ (-mu * v₁ / v₂) * |u.2| ^ mu * lam ^ (mu * v₁ / v₂ - gamma * mu) := by
      have hp1 : (anisoRadial v₁ v₂ (1, y₂ lam) ^ (1 / v₂)) ^ mu =
          anisoRadial v₁ v₂ (1, y₂ lam) ^ (mu / v₂) := by
        rw [← Real.rpow_mul hrho_pos.le]; congr 1; ring
      rw [Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hrho_pos.le _), hp1,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hrho_pos _).ne', hy2_abs]
    dsimp only [Pi.div_apply, Function.comp_apply]
    rw [← hL_eq]
    have hden_ne : (|y₂ lam| / anisoRadial v₁ v₂ (1, y₂ lam) ^ (1 / v₂)) ^ mu ≠ 0 := by
      have hy_ne : y₂ lam ≠ 0 := by
        have hsgn : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
        exact mul_ne_zero hsgn (mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos ha1 _).ne'
          (Real.rpow_pos_of_pos hlam _).ne') hu2)
      exact (Real.rpow_pos_of_pos (div_pos (abs_pos.mpr hy_ne)
        (Real.rpow_pos_of_pos hrho_pos _)) _).ne'
    calc L (u.1 / lam, u.2 / lam ^ gamma) /
          (ell * (|y₂ lam| / anisoRadial v₁ v₂ (1, y₂ lam) ^ (1 / v₂)) ^ mu) /
          anisoRadial v₁ v₂ (1, y₂ lam) ^ (mu / v₂)
        = L (u.1 / lam, u.2 / lam ^ gamma) /
            (ell * ((|y₂ lam| / anisoRadial v₁ v₂ (1, y₂ lam) ^ (1 / v₂)) ^ mu *
              anisoRadial v₁ v₂ (1, y₂ lam) ^ (mu / v₂))) := by
          field_simp [hF.ell_pos.ne', hden_ne, (Real.rpow_pos_of_pos hrho_pos _).ne']
      _ = L (u.1 / lam, u.2 / lam ^ gamma) /
            (ell * |u.1| ^ (-mu * v₁ / v₂) * |u.2| ^ mu * lam ^ (mu * v₁ / v₂ - gamma * mu)) := by
          rw [h_div_pow']; congr 1; ring
  have hrho_lim : Tendsto (fun lam : ℝ ↦
      lam ^ v₁ * anisoRadial v₁ v₂ (u.1 / lam, u.2 / lam ^ gamma)) atTop (𝓝 (|u.1| ^ v₁)) := by
    have h2 : Tendsto (fun lam : ℝ ↦ |u.1| ^ v₁ + lam ^ (v₁ - gamma * v₂) * |u.2| ^ v₂)
        atTop (𝓝 (|u.1| ^ v₁ + 0)) := by
      have hexp : 0 < gamma * v₂ - v₁ := by
        have := (div_lt_iff₀ hF.v₂_pos).mp hgamma; linarith
      refine tendsto_const_nhds.add ?_
      simpa using ((tendsto_rpow_neg_atTop hexp).mul_const (|u.2| ^ v₂)).congr fun lam ↦ by
        rw [neg_sub]
    rw [add_zero] at h2
    have h2_term : ∀ lam : ℝ, 0 < lam →
        lam ^ v₁ * (|u.2| ^ v₂ / (lam ^ gamma) ^ v₂) =
          lam ^ (v₁ - gamma * v₂) * |u.2| ^ v₂ := fun lam hlam ↦ by
      rw [← Real.rpow_mul hlam.le, div_eq_mul_inv, ← Real.rpow_neg hlam.le,
        sub_eq_add_neg, Real.rpow_add hlam]
      ring
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hlg := Real.rpow_pos_of_pos hlam gamma
    rw [anisoRadial_def, abs_div, abs_div, abs_of_pos hlam, abs_of_pos hlg,
      Real.div_rpow (abs_nonneg _) hlam.le, Real.div_rpow (abs_nonneg _) hlg.le,
      mul_add, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hlam _).ne', h2_term lam hlam]
  have hlim_comb := ((h_f.mul hL_lim).div hrho_lim
    (Real.rpow_pos_of_pos (abs_pos.mpr hu1) _).ne').mul_const
    (ell * |u.1| ^ (-mu * v₁ / v₂) * |u.2| ^ mu)
  rw [one_mul, one_div] at hlim_comb
  refine (hlim_comb.congr' ?_).trans_eq (congrArg 𝓝 ?_)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have ha1 : 0 < |u.1| := abs_pos.mpr hu1
    have ha2 : 0 < |u.2| := abs_pos.mpr hu2
    have h_ne : (u.1 / lam, u.2 / lam ^ gamma) ≠ (0, 0) :=
      fun h0 ↦ hu1 (div_eq_zero_iff.mp (congrArg Prod.fst h0) |>.resolve_right hlam.ne')
    have hL_ne : L (u.1 / lam, u.2 / lam ^ gamma) ≠ 0 :=
      (hF.pos_L_off_axis _ (div_ne_zero hu2 (Real.rpow_pos_of_pos hlam gamma).ne')).ne'
    have hrho_ne : anisoRadial v₁ v₂ (u.1 / lam, u.2 / lam ^ gamma) ≠ 0 :=
      (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos h_ne).ne'
    have hlam_ne : lam ^ v₁ ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
    have hpow_comb : (lam ^ (mu * v₁ / v₂ - gamma * mu))⁻¹ * (lam ^ v₁)⁻¹ =
        lam ^ (-(v₁ + mu * v₁ / v₂ - gamma * mu)) := by
      rw [← Real.rpow_neg hlam.le, ← Real.rpow_neg hlam.le, ← Real.rpow_add hlam]
      congr 1; ring
    dsimp only [Function.comp_apply]
    calc (f (u.1 / lam, u.2 / lam ^ gamma) * anisoRadial v₁ v₂ (u.1 / lam, u.2 / lam ^ gamma) /
          L (u.1 / lam, u.2 / lam ^ gamma)) *
          (L (u.1 / lam, u.2 / lam ^ gamma) / (ell * |u.1| ^ (-mu * v₁ / v₂) * |u.2| ^ mu *
            lam ^ (mu * v₁ / v₂ - gamma * mu))) /
          (lam ^ v₁ * anisoRadial v₁ v₂ (u.1 / lam, u.2 / lam ^ gamma)) *
          (ell * |u.1| ^ (-mu * v₁ / v₂) * |u.2| ^ mu)
        = ((lam ^ (mu * v₁ / v₂ - gamma * mu))⁻¹ * (lam ^ v₁)⁻¹) *
            f (u.1 / lam, u.2 / lam ^ gamma) := by
          field_simp [hL_ne, hrho_ne, hlam_ne, hF.ell_pos.ne',
            (Real.rpow_pos_of_pos ha1 (-mu * v₁ / v₂)).ne',
            (Real.rpow_pos_of_pos ha2 mu).ne',
            (Real.rpow_pos_of_pos hlam (mu * v₁ / v₂ - gamma * mu)).ne']
      _ = lam ^ (-(v₁ + mu * v₁ / v₂ - gamma * mu)) * f (u.1 / lam, u.2 / lam ^ gamma) := by
          rw [hpow_comb]
  · have ha1 : 0 < |u.1| := abs_pos.mpr hu1
    calc (|u.1| ^ v₁)⁻¹ * (ell * |u.1| ^ (-mu * v₁ / v₂) * |u.2| ^ mu)
        = ell * (|u.1| ^ (-v₁) * |u.1| ^ (-mu * v₁ / v₂)) * |u.2| ^ mu := by
          rw [← Real.rpow_neg ha1.le]; ring
      _ = ell * |u.1| ^ (-(v₁ + mu * v₁ / v₂)) * |u.2| ^ mu := by
          rw [← Real.rpow_add ha1, show -v₁ + -mu * v₁ / v₂ = -(v₁ + mu * v₁ / v₂) by ring]

theorem tendsto_scaledCov_flrnd2_gt_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) {v₁ v₂ mu ell gamma : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L X.f) (hgamma : lrndGamma0 v₁ v₂ < gamma)
    (hlt : v₁ + mu * v₁ / v₂ < 1)
    (hf_axis : ∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
      ∀ u ∈ piBox, delta < l1Norm2 u → X.f u ≤ M * |u.2| ^ mu)
    (x y : PosQuad) :
    Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ lrndNorm v₁ v₂ mu gamma l) lam gamma x y) atTop
      (𝓝 (lrndKappaPlusSq v₁ v₂ mu ell L *
        fbsKernel2D (lrndHp1 v₁ v₂ mu) (lrndHp2 v₁ v₂ mu) x y)) := by
  have hgamma_pos : 0 < gamma := (lrndGamma0_pos hF.v₁_pos hF.v₂_pos).trans hgamma
  have hγ₀_lt : v₁ / v₂ < gamma := by simpa [lrndGamma0_def] using hgamma
  let q : ℝ := -(v₁ + mu * v₁ / v₂ - gamma * mu)
  have hmu_le : mu ≤ v₂ / v₁ - v₂ := by
    have hm := mul_le_mul_of_nonneg_right hlt.le (div_pos hF.v₂_pos hF.v₁_pos).le
    have heq : (v₁ + mu * v₁ / v₂) * (v₂ / v₁) = v₂ + mu := by
      field_simp [hF.v₁_pos.ne', hF.v₂_pos.ne']
    linarith
  have hH_eq : lrndH v₁ v₂ mu gamma =
      (1 + v₁ + mu * v₁ / v₂) / 2 + gamma * ((1 - mu) / 2) := by
    simp only [lrndH_def, hγ₀_lt.le, ↓reduceIte, lrndHp1_def, lrndHp2_def, min_eq_left hlt.le,
      min_eq_left hmu_le]
    ring
  have hcov_eq := scaledCov_eq_integral_rescaleG (f := X.f)
    (fun l g ↦ lrndNorm v₁ v₂ mu g l) (H := lrndH v₁ v₂ mu gamma) (gamma := gamma)
    (alpha₁ := 1) (alpha₂ := gamma) (q := q)
    (fun lam _ ↦ by rw [lrndNorm_def]) (by rw [hH_eq]; dsimp [q]; ring) x y
  have hG_meas := aestronglyMeasurable_rescaleG X.integrable_f x y gamma 1 gamma q
  obtain ⟨K, hK, hK_ae⟩ := ae_bound_flrnd2_mu hF hf_axis
  obtain ⟨C₁, _, hbd1⟩ := dirichlet_pair_bound_sq x.2.1 y.2.1
  obtain ⟨C₂, _, hbd2⟩ := dirichlet_pair_bound_sq x.2.2 y.2.2
  let bound : ℝ × ℝ → ℝ := fun u ↦ (C₁ * C₂ * K) *
    ((|u.1| ^ (-(v₁ + mu * v₁ / v₂)) * (1 + u.1 ^ 2)⁻¹) * (|u.2| ^ mu * (1 + u.2 ^ 2)⁻¹))
  have hbound_int : Integrable bound volume := by
    have hv₁ := hF.v₁_pos
    have hv₂ := hF.v₂_pos
    have hmu := hF.mu_pos
    have hpos_v : 0 < v₁ + mu * v₁ / v₂ := by positivity
    have h1 := integrable_rpow_mul_one_add_sq_inv (p := -(v₁ + mu * v₁ / v₂))
      (by linarith) (by linarith)
    have h2 := integrable_rpow_mul_one_add_sq_inv (p := mu)
      (by linarith) hF.mu_lt_one
    rw [Measure.volume_eq_prod]
    exact (h1.mul_prod h2).const_mul (C₁ * C₂ * K)
  let L₁ : ℝ := max (max 1 (2 / x.1.1)) (max 1 (2 / y.1.1))
  let L₂ : ℝ := (max (max 1 (2 / x.1.2)) (max 1 (2 / y.1.2))) ^ gamma⁻¹
  have hG_bound : ∀ᶠ lam in atTop, ∀ᵐ u ∂volume,
      ‖rescaleG X.f x y gamma 1 gamma q lam u‖ ≤ bound u := by
    filter_upwards [eventually_ge_atTop (max 1 (max L₁ L₂))] with lam hlam
    have hlam1 : 1 ≤ lam := le_trans (le_max_left _ _) hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
    have hL1 : L₁ ≤ lam ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlam)
    have hL2 : max (max 1 (2 / x.1.2)) (max 1 (2 / y.1.2)) ≤ lam ^ gamma := by
      have hle : L₂ ≤ lam := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlam)
      calc max (max 1 (2 / x.1.2)) (max 1 (2 / y.1.2))
          = L₂ ^ gamma := by
            dsimp only [L₂]
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hgamma_pos.ne', Real.rpow_one]
        _ ≤ lam ^ gamma := Real.rpow_le_rpow (by positivity) hle hgamma_pos.le
    have hqmp := quasiMeasurePreserving_rescale_piBox hlam_pos (Real.rpow_pos_of_pos hlam_pos gamma)
    have hK_S := hqmp.ae hK_ae
    rw [ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)] at hK_S
    filter_upwards [ae_axes_ne_zero_lrnd, hK_S] with u ⟨hu1, hu2⟩ hfu
    rw [rescaleG_def]
    by_cases huS : u ∈ rescaleBox 1 gamma lam
    · rw [Set.indicator_of_mem huS]
      rw [rescaleBox_def] at huS
      have hu1_bd : |u.1| ≤ lam ^ (1 : ℝ) * Real.pi := by
        rw [Real.rpow_one] at huS ⊢
        rw [abs_le]; exact ⟨by linarith [huS.1.1], by linarith [huS.1.2]⟩
      have hu2_bd : |u.2| ≤ lam ^ gamma * Real.pi := by
        rw [abs_le]; exact ⟨by linarith [huS.2.1], by linarith [huS.2.2]⟩
      have hD1_bd : ‖rescaleD1 x y 1 lam u.1‖ ≤ C₁ * (1 + u.1 ^ 2)⁻¹ := by
        simpa [rescaleD1_def, Real.rpow_one] using hbd1 zero_lt_one hL1 hu1_bd
      have hD2_bd : ‖rescaleD2 x y gamma gamma lam u.2‖ ≤ C₂ * (1 + u.2 ^ 2)⁻¹ := by
        simpa [rescaleD2_def] using hbd2 hgamma_pos hL2 hu2_bd
      have hre_bd :
          |(rescaleD1 x y 1 lam u.1 * rescaleD2 x y gamma gamma lam u.2).re| ≤
            (C₁ * (1 + u.1 ^ 2)⁻¹) * (C₂ * (1 + u.2 ^ 2)⁻¹) :=
        (Complex.abs_re_le_norm _).trans ((norm_mul_le _ _).trans
          (mul_le_mul hD1_bd hD2_bd (norm_nonneg _) (by positivity)))
      have hfu' : X.f (u.1 / lam, u.2 / lam ^ gamma) ≤
          K * |u.2 / lam ^ gamma| ^ mu *
            (anisoRadial v₁ v₂ (u.1 / lam, u.2 / lam ^ gamma)) ^ (-(1 + mu / v₂)) := by
        simpa [Real.rpow_one] using hfu (by simpa [Real.rpow_one] using huS)
      have ha1_pos : 0 < |u.1 / lam| := abs_pos.mpr (div_ne_zero hu1 hlam_pos.ne')
      have hrho_le : (anisoRadial v₁ v₂ (u.1 / lam, u.2 / lam ^ gamma)) ^ (-(1 + mu / v₂)) ≤
          |u.1 / lam| ^ (-(v₁ + mu * v₁ / v₂)) := by
        have hle : |u.1 / lam| ^ v₁ ≤ anisoRadial v₁ v₂ (u.1 / lam, u.2 / lam ^ gamma) := by
          rw [anisoRadial_def]; exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
        calc (anisoRadial v₁ v₂ (u.1 / lam, u.2 / lam ^ gamma)) ^ (-(1 + mu / v₂))
            ≤ (|u.1 / lam| ^ v₁) ^ (-(1 + mu / v₂)) :=
              Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ha1_pos _) hle
                (by linarith [div_pos hF.mu_pos hF.v₂_pos])
          _ = |u.1 / lam| ^ (-(v₁ + mu * v₁ / v₂)) := by
              rw [← Real.rpow_mul ha1_pos.le]; congr 1; ring
      have hpow1 : |u.1 / lam| ^ (-(v₁ + mu * v₁ / v₂)) =
          lam ^ (v₁ + mu * v₁ / v₂) * |u.1| ^ (-(v₁ + mu * v₁ / v₂)) := by
        rw [abs_div, abs_of_pos hlam_pos, Real.div_rpow (abs_nonneg _) hlam_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg hlam_pos.le, neg_neg, mul_comm]
      have hpow2 : |u.2 / lam ^ gamma| ^ mu = lam ^ (-(gamma * mu)) * |u.2| ^ mu := by
        have hlg := Real.rpow_pos_of_pos hlam_pos gamma
        rw [abs_div, abs_of_pos hlg, Real.div_rpow (abs_nonneg _) hlg.le, div_eq_mul_inv,
          ← Real.rpow_neg hlg.le, ← Real.rpow_mul hlam_pos.le, mul_neg, mul_comm]
      have hcancel : lam ^ q * (lam ^ (v₁ + mu * v₁ / v₂) * lam ^ (-(gamma * mu))) = 1 := by
        rw [← Real.rpow_add hlam_pos, ← Real.rpow_add hlam_pos,
          show q + (v₁ + mu * v₁ / v₂ + -(gamma * mu)) = 0 by dsimp [q]; ring, Real.rpow_zero]
      have hf_bd : lam ^ q * X.f (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ gamma) ≤
          K * |u.1| ^ (-(v₁ + mu * v₁ / v₂)) * |u.2| ^ mu := by
        rw [Real.rpow_one]
        calc lam ^ q * X.f (u.1 / lam, u.2 / lam ^ gamma)
            ≤ lam ^ q * (K * |u.2 / lam ^ gamma| ^ mu *
                |u.1 / lam| ^ (-(v₁ + mu * v₁ / v₂))) := by
              refine mul_le_mul_of_nonneg_left (hfu'.trans ?_) (Real.rpow_nonneg hlam_pos.le _)
              gcongr
          _ = (lam ^ q * (lam ^ (v₁ + mu * v₁ / v₂) * lam ^ (-(gamma * mu)))) *
                (K * |u.1| ^ (-(v₁ + mu * v₁ / v₂)) * |u.2| ^ mu) := by
              rw [hpow1, hpow2]; ring
          _ = K * |u.1| ^ (-(v₁ + mu * v₁ / v₂)) * |u.2| ^ mu := by rw [hcancel, one_mul]
      have hf_nn : 0 ≤ lam ^ q * X.f (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ gamma) :=
        mul_nonneg (Real.rpow_nonneg hlam_pos.le _) (X.nonneg_f _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf_nn]
      calc |(rescaleD1 x y 1 lam u.1 * rescaleD2 x y gamma gamma lam u.2).re| *
            (lam ^ q * X.f (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ gamma))
          ≤ ((C₁ * (1 + u.1 ^ 2)⁻¹) * (C₂ * (1 + u.2 ^ 2)⁻¹)) *
              (K * |u.1| ^ (-(v₁ + mu * v₁ / v₂)) * |u.2| ^ mu) :=
            mul_le_mul hre_bd hf_bd hf_nn (by positivity)
        _ = bound u := by dsimp only [bound]; ring
    · rw [Set.indicator_of_notMem huS, norm_zero]
      dsimp only [bound]; positivity
  let limitVal : ℝ × ℝ → ℝ := fun u ↦
    (pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re *
      (ell * (|u.1| ^ (1 - 2 * lrndHp1 v₁ v₂ mu) * |u.2| ^ (1 - 2 * lrndHp2 v₁ v₂ mu)))
  have hG_lim : ∀ᵐ u ∂volume,
      Tendsto (fun lam ↦ rescaleG X.f x y gamma 1 gamma q lam u) atTop (𝓝 (limitVal u)) := by
    filter_upwards [ae_axes_ne_zero_lrnd] with u ⟨hu1, hu2⟩
    have hD1_lim : Tendsto (fun lam ↦ rescaleD1 x y 1 lam u.1) atTop
        (𝓝 (pairKernel1D x.1.1 y.1.1 u.1)) := by
      simpa only [rescaleD1_def, Real.rpow_one] using
        tendsto_dirichlet_pair_complex zero_lt_one x.2.1 y.2.1 hu1
    have hD2_lim : Tendsto (fun lam ↦ rescaleD2 x y gamma gamma lam u.2) atTop
        (𝓝 (pairKernel1D x.1.2 y.1.2 u.2)) := by
      simpa only [rescaleD2_def] using tendsto_dirichlet_pair_complex hgamma_pos x.2.2 y.2.2 hu2
    have hre_lim := (Complex.continuous_re.tendsto _).comp (hD1_lim.mul hD2_lim)
    have hf_lim : Tendsto (fun lam : ℝ ↦
        lam ^ q * X.f (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ gamma)) atTop
        (𝓝 (ell * (|u.1| ^ (1 - 2 * lrndHp1 v₁ v₂ mu) *
          |u.2| ^ (1 - 2 * lrndHp2 v₁ v₂ mu)))) := by
      have h1 := tendsto_f_rescale_flrnd2_gt_lt hF hγ₀_lt hu1 hu2
      have he1 : -(v₁ + mu * v₁ / v₂) = 1 - 2 * lrndHp1 v₁ v₂ mu := by
        rw [lrndHp1_def, min_eq_left hlt.le]; ring
      have he2 : mu = 1 - 2 * lrndHp2 v₁ v₂ mu := by
        rw [lrndHp2_def, min_eq_left hmu_le]; ring
      rw [← he1, ← he2, ← mul_assoc]
      exact h1.congr fun lam ↦ by simp [q, Real.rpow_one]
    refine (hre_lim.mul hf_lim).congr' ?_
    filter_upwards [eventually_mem_rescaleBox zero_lt_one hgamma_pos u] with lam huS
    dsimp only [Function.comp_apply]
    rw [rescaleG_def, Set.indicator_of_mem huS]
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    bound hG_meas hG_bound hbound_int hG_lim
  have hlim_eq : ∫ u : ℝ × ℝ, limitVal u =
      lrndKappaPlusSq v₁ v₂ mu ell L *
        fbsKernel2D (lrndHp1 v₁ v₂ mu) (lrndHp2 v₁ v₂ mu) x y := by
    have h_pull : (fun u : ℝ × ℝ ↦ limitVal u) = fun u ↦ ell *
        ((pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re *
          (|u.1| ^ (1 - 2 * lrndHp1 v₁ v₂ mu) * |u.2| ^ (1 - 2 * lrndHp2 v₁ v₂ mu))) := by
      ext u; dsimp only [limitVal]; ring
    have hp1_0 : 0 < lrndHp1 v₁ v₂ mu :=
      lt_trans (by norm_num) (lrndHp1_gt_half hF.v₁_pos hF.v₂_pos hF.mu_pos)
    have hp1_1 := lrndHp1_lt_one_of_lt hlt
    have hp2_0 : 0 < lrndHp2 v₁ v₂ mu := lrndHp2_pos hF.mu_lt_one
    have hp2_1 : lrndHp2 v₁ v₂ mu < 1 :=
      lrndHp2_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one hF.mu_pos
    rw [h_pull, integral_const_mul, ← spectralKernel2D_def,
      spectralKernel2D_rpow_prod hp1_0 hp1_1 hp2_0 hp2_1, lrndKappaPlusSq_def]
    simp only [hlt, ↓reduceIte]; ring
  rw [hlim_eq] at hDCT
  exact hDCT.congr' hcov_eq.symm

private lemma tendsto_f_rescale_flrnd2_gt_gt {v₁ v₂ mu ell gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L f) (hgamma : v₁ / v₂ < gamma)
    {u : ℝ × ℝ} (hu2 : u.2 ≠ 0) :
    Tendsto (fun lam : ℝ ↦
        lam ^ (-(gamma * v₂)) * f (u.1 / lam ^ (gamma * v₂ / v₁), u.2 / lam ^ gamma)) atTop
      (𝓝 (L u / anisoRadial v₁ v₂ u)) := by
  have hgamma_pos : 0 < gamma := (div_pos hF.v₁_pos hF.v₂_pos).trans hgamma
  have halpha₁_pos : 0 < gamma * v₂ / v₁ := by
    have := hF.v₁_pos; have := hF.v₂_pos; positivity
  have hdiv_zero : Tendsto (fun lam : ℝ ↦ (u.1 / lam ^ (gamma * v₂ / v₁), u.2 / lam ^ gamma))
      atTop (nhdsWithin (0, 0) {x : ℝ × ℝ | x.2 ≠ 0}) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [nhds_prod_eq]
      exact ((tendsto_const_nhds (x := u.1)).div_atTop (tendsto_rpow_atTop halpha₁_pos)).prodMk
        ((tendsto_const_nhds (x := u.2)).div_atTop (tendsto_rpow_atTop hgamma_pos))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      exact div_ne_zero hu2 (Real.rpow_pos_of_pos hlam gamma).ne'
  have h_ne : u ≠ (0, 0) := fun h0 ↦ hu2 (congrArg Prod.snd h0)
  have hL_pos : 0 < L u := hF.pos_L_off_axis u hu2
  have hrho_pos : 0 < anisoRadial v₁ v₂ u := anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos h_ne
  have hlim := (hF.asymp_f.comp hdiv_zero).mul_const (L u / anisoRadial v₁ v₂ u)
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  let v : ℝ × ℝ := (u.1 / lam ^ (gamma * v₂ / v₁), u.2 / lam ^ gamma)
  have hv2_ne : v.2 ≠ 0 := div_ne_zero hu2 (Real.rpow_pos_of_pos hlam gamma).ne'
  have hv_ne : v ≠ (0, 0) := fun h0 ↦ hv2_ne (congrArg Prod.snd h0)
  have hμ : 0 < lam ^ (gamma * v₂) := Real.rpow_pos_of_pos hlam (gamma * v₂)
  have h1_mul : (lam ^ (gamma * v₂)) ^ (1 / v₁) * v.1 = u.1 := by
    rw [← Real.rpow_mul hlam.le, mul_one_div]
    exact mul_div_cancel₀ u.1 (Real.rpow_pos_of_pos hlam _).ne'
  have h2_mul : (lam ^ (gamma * v₂)) ^ (1 / v₂) * v.2 = u.2 := by
    rw [← Real.rpow_mul hlam.le, show gamma * v₂ * (1 / v₂) = gamma by field_simp [hF.v₂_pos.ne']]
    exact mul_div_cancel₀ u.2 (Real.rpow_pos_of_pos hlam _).ne'
  have hL_eq : L v = L u := by
    have hsc := hF.inv_L (lam ^ (gamma * v₂)) hμ v hv_ne
    rw [h1_mul, h2_mul] at hsc
    exact hsc.symm
  have hrho_eq : lam ^ (gamma * v₂) * anisoRadial v₁ v₂ v = anisoRadial v₁ v₂ u := by
    have hsc := anisoRadial_scaling hF.v₁_pos hF.v₂_pos hμ v
    rw [h1_mul, h2_mul] at hsc
    exact hsc.symm
  dsimp only [Function.comp_apply]
  rw [hL_eq, ← hrho_eq]
  have h_inv_rpow : (lam ^ (gamma * v₂))⁻¹ = lam ^ (-(gamma * v₂)) :=
    (Real.rpow_neg hlam.le (gamma * v₂)).symm
  calc (f v * anisoRadial v₁ v₂ v / L u) * (L u / (lam ^ (gamma * v₂) * anisoRadial v₁ v₂ v))
      = (lam ^ (gamma * v₂))⁻¹ * f v := by
        field_simp [hL_pos.ne', hμ.ne',
          (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hv_ne).ne']
    _ = lam ^ (-(gamma * v₂)) * f v := by rw [h_inv_rpow]

theorem tendsto_scaledCov_flrnd2_gt_gt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) {v₁ v₂ mu ell gamma : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L X.f) (hgamma : lrndGamma0 v₁ v₂ < gamma)
    (hgt : 1 < v₁ + mu * v₁ / v₂)
    (hf_axis : ∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
      ∀ u ∈ piBox, delta < l1Norm2 u → X.f u ≤ M * |u.2| ^ mu)
    (x y : PosQuad) :
    Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ lrndNorm v₁ v₂ mu gamma l) lam gamma x y) atTop
      (𝓝 (lrndKappaPlusSq v₁ v₂ mu ell L *
        fbsKernel2D (lrndHp1 v₁ v₂ mu) (lrndHp2 v₁ v₂ mu) x y)) := by
  have hgamma_pos : 0 < gamma := (lrndGamma0_pos hF.v₁_pos hF.v₂_pos).trans hgamma
  have hγ₀_lt : v₁ / v₂ < gamma := by simpa [lrndGamma0_def] using hgamma
  let alpha₁ : ℝ := gamma * v₂ / v₁
  have halpha₁_pos : 0 < alpha₁ := by
    have := hF.v₁_pos; have := hF.v₂_pos; positivity
  have halpha₁_gt : 1 < alpha₁ := by
    have hmul : (v₁ / v₂) * (v₂ / v₁) < gamma * (v₂ / v₁) :=
      mul_lt_mul_of_pos_right hγ₀_lt (div_pos hF.v₂_pos hF.v₁_pos)
    have h1 : (v₁ / v₂) * (v₂ / v₁) = 1 := by field_simp [hF.v₁_pos.ne', hF.v₂_pos.ne']
    have h2 : gamma * (v₂ / v₁) = alpha₁ := by dsimp [alpha₁]; ring
    linarith
  let q : ℝ := -(gamma * v₂)
  have hmu_gt : v₂ / v₁ - v₂ < mu := by
    have hm := mul_lt_mul_of_pos_right hgt (div_pos hF.v₂_pos hF.v₁_pos)
    have heq : (v₁ + mu * v₁ / v₂) * (v₂ / v₁) = v₂ + mu := by
      field_simp [hF.v₁_pos.ne', hF.v₂_pos.ne']
    linarith
  have hH_eq : lrndH v₁ v₂ mu gamma = 1 + gamma * ((1 - (v₂ / v₁ - v₂)) / 2) := by
    simp only [lrndH_def, hγ₀_lt.le, ↓reduceIte, lrndHp1_def, lrndHp2_def, min_eq_right hgt.le,
      min_eq_right hmu_gt.le]
    ring
  have hq_eq : q = 2 + 2 * gamma - 2 * lrndH v₁ v₂ mu gamma - alpha₁ - gamma := by
    rw [hH_eq]; dsimp only [q, alpha₁]; ring
  have hcov_eq := scaledCov_eq_integral_rescaleG (f := X.f)
    (fun l g ↦ lrndNorm v₁ v₂ mu g l) (H := lrndH v₁ v₂ mu gamma) (gamma := gamma)
    (alpha₁ := alpha₁) (alpha₂ := gamma) (q := q)
    (fun lam _ ↦ by rw [lrndNorm_def]) hq_eq x y
  have hG_meas := aestronglyMeasurable_rescaleG X.integrable_f x y gamma alpha₁ gamma q
  obtain ⟨K, hK_pos, hK_ae⟩ := ae_bound_flrnd2_mu hF hf_axis
  obtain ⟨C₂, hC2_pos, hbd2⟩ := dirichlet_pair_bound_sq x.2.2 y.2.2
  let bound : ℝ × ℝ → ℝ := fun u ↦ (x.1.1 * y.1.1 * C₂ * K) *
    ((1 + u.2 ^ 2)⁻¹ * |u.2| ^ mu * (anisoRadial v₁ v₂ u) ^ (-(1 + mu / v₂)))
  have hbound_int : Integrable bound volume :=
    (integrable_slice_bound_left hF.v₁_pos hF.v₂_pos hF.mu_pos hF.mu_lt_one
      hF.upsilon_gt_one hgt).const_mul (x.1.1 * y.1.1 * C₂ * K)
  let L₂ : ℝ := (max (max 1 (2 / x.1.2)) (max 1 (2 / y.1.2))) ^ gamma⁻¹
  have hG_bound : ∀ᶠ lam in atTop, ∀ᵐ u ∂volume,
      ‖rescaleG X.f x y gamma alpha₁ gamma q lam u‖ ≤ bound u := by
    filter_upwards [eventually_ge_atTop (max 1 L₂)] with lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hlam)
    have hL2 : max (max 1 (2 / x.1.2)) (max 1 (2 / y.1.2)) ≤ lam ^ gamma := by
      have hle : L₂ ≤ lam := le_trans (le_max_right _ _) hlam
      calc max (max 1 (2 / x.1.2)) (max 1 (2 / y.1.2))
          = L₂ ^ gamma := by
            dsimp only [L₂]
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hgamma_pos.ne', Real.rpow_one]
        _ ≤ lam ^ gamma := Real.rpow_le_rpow (by positivity) hle hgamma_pos.le
    have hqmp := quasiMeasurePreserving_rescale_piBox
      (Real.rpow_pos_of_pos hlam_pos alpha₁) (Real.rpow_pos_of_pos hlam_pos gamma)
    have hK_S := hqmp.ae hK_ae
    rw [ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)] at hK_S
    filter_upwards [ae_axes_ne_zero_lrnd, hK_S] with u ⟨_, hu2⟩ hfu
    have hρ_nn : 0 ≤ (anisoRadial v₁ v₂ u) ^ (-(1 + mu / v₂)) :=
      Real.rpow_nonneg (anisoRadial_nonneg v₁ v₂ u) _
    rw [rescaleG_def]
    by_cases huS : u ∈ rescaleBox alpha₁ gamma lam
    · rw [Set.indicator_of_mem huS]
      rw [rescaleBox_def] at huS
      have hu2_bd : |u.2| ≤ lam ^ gamma * Real.pi := by
        rw [abs_le]; exact ⟨by linarith [huS.2.1], by linarith [huS.2.2]⟩
      have hD1_bd : ‖rescaleD1 x y alpha₁ lam u.1‖ ≤ x.1.1 * y.1.1 := by
        rw [rescaleD1_def, norm_mul, RCLike.norm_conj]
        have hx1 := norm_dirichlet_super_le (beta := 1) (alpha := alpha₁) hlam_pos x.2.1 u.1
        have hy1 := norm_dirichlet_super_le (beta := 1) (alpha := alpha₁) hlam_pos y.2.1 u.1
        rw [Real.rpow_one] at hx1 hy1
        exact mul_le_mul hx1 hy1 (norm_nonneg _) x.2.1.le
      have hD2_bd : ‖rescaleD2 x y gamma gamma lam u.2‖ ≤ C₂ * (1 + u.2 ^ 2)⁻¹ := by
        simpa [rescaleD2_def] using hbd2 hgamma_pos hL2 hu2_bd
      have hre_bd :
          |(rescaleD1 x y alpha₁ lam u.1 * rescaleD2 x y gamma gamma lam u.2).re| ≤
            (x.1.1 * y.1.1) * (C₂ * (1 + u.2 ^ 2)⁻¹) :=
        (Complex.abs_re_le_norm _).trans ((norm_mul_le _ _).trans
          (mul_le_mul hD1_bd hD2_bd (norm_nonneg _) (mul_pos x.2.1 y.2.1).le))
      have hfu' := hfu huS
      let v : ℝ × ℝ := (u.1 / lam ^ alpha₁, u.2 / lam ^ gamma)
      have hv2_ne : v.2 ≠ 0 := div_ne_zero hu2 (Real.rpow_pos_of_pos hlam_pos gamma).ne'
      have hv_ne : v ≠ (0, 0) := fun h0 ↦ hv2_ne (congrArg Prod.snd h0)
      have hμ_pos : 0 < lam ^ (gamma * v₂) := Real.rpow_pos_of_pos hlam_pos (gamma * v₂)
      have hrho_rel : anisoRadial v₁ v₂ u = lam ^ (gamma * v₂) * anisoRadial v₁ v₂ v := by
        have hsc := anisoRadial_scaling hF.v₁_pos hF.v₂_pos hμ_pos v
        have h1_mul : (lam ^ (gamma * v₂)) ^ (1 / v₁) * v.1 = u.1 := by
          rw [← Real.rpow_mul hlam_pos.le, mul_one_div]
          exact mul_div_cancel₀ u.1 (Real.rpow_pos_of_pos hlam_pos _).ne'
        have h2_mul : (lam ^ (gamma * v₂)) ^ (1 / v₂) * v.2 = u.2 := by
          rw [← Real.rpow_mul hlam_pos.le,
            show gamma * v₂ * (1 / v₂) = gamma by field_simp [hF.v₂_pos.ne']]
          exact mul_div_cancel₀ u.2 (Real.rpow_pos_of_pos hlam_pos _).ne'
        rw [h1_mul, h2_mul] at hsc
        exact hsc
      have hrho_inv_pow :
          (anisoRadial v₁ v₂ v) ^ (-(1 + mu / v₂)) =
            lam ^ (gamma * v₂ + gamma * mu) * (anisoRadial v₁ v₂ u) ^ (-(1 + mu / v₂)) := by
        have hv_eq : anisoRadial v₁ v₂ v = lam ^ (-(gamma * v₂)) * anisoRadial v₁ v₂ u := by
          rw [hrho_rel, ← mul_assoc, ← Real.rpow_add hlam_pos, neg_add_cancel, Real.rpow_zero,
            one_mul]
        rw [hv_eq, Real.mul_rpow (Real.rpow_nonneg hlam_pos.le _) (anisoRadial_nonneg v₁ v₂ u),
          ← Real.rpow_mul hlam_pos.le]
        congr 2
        field_simp [hF.v₂_pos.ne']
      have hpow2 : |v.2| ^ mu = lam ^ (-(gamma * mu)) * |u.2| ^ mu := by
        have hlg := Real.rpow_pos_of_pos hlam_pos gamma
        dsimp only [v]
        rw [abs_div, abs_of_pos hlg, Real.div_rpow (abs_nonneg _) hlg.le, div_eq_mul_inv,
          ← Real.rpow_neg hlg.le, ← Real.rpow_mul hlam_pos.le, mul_neg, mul_comm]
      have hcancel : lam ^ q * (lam ^ (-(gamma * mu)) * lam ^ (gamma * v₂ + gamma * mu)) = 1 := by
        rw [← Real.rpow_add hlam_pos, ← Real.rpow_add hlam_pos]
        dsimp only [q]
        rw [show -(gamma * v₂) + (-(gamma * mu) + (gamma * v₂ + gamma * mu)) = 0 by ring,
          Real.rpow_zero]
      have hf_bd : lam ^ q * X.f v ≤
          K * |u.2| ^ mu * (anisoRadial v₁ v₂ u) ^ (-(1 + mu / v₂)) := by
        calc lam ^ q * X.f v
            ≤ lam ^ q * (K * |v.2| ^ mu * (anisoRadial v₁ v₂ v) ^ (-(1 + mu / v₂))) :=
              mul_le_mul_of_nonneg_left hfu' (Real.rpow_nonneg hlam_pos.le _)
          _ = (lam ^ q * (lam ^ (-(gamma * mu)) * lam ^ (gamma * v₂ + gamma * mu))) *
                (K * |u.2| ^ mu * (anisoRadial v₁ v₂ u) ^ (-(1 + mu / v₂))) := by
              rw [hpow2, hrho_inv_pow]; ring
          _ = K * |u.2| ^ mu * (anisoRadial v₁ v₂ u) ^ (-(1 + mu / v₂)) := by
              rw [hcancel, one_mul]
      have hf_nn : 0 ≤ lam ^ q * X.f v :=
        mul_nonneg (Real.rpow_nonneg hlam_pos.le _) (X.nonneg_f _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf_nn]
      calc |(rescaleD1 x y alpha₁ lam u.1 * rescaleD2 x y gamma gamma lam u.2).re| *
            (lam ^ q * X.f v)
          ≤ ((x.1.1 * y.1.1) * (C₂ * (1 + u.2 ^ 2)⁻¹)) *
              (K * |u.2| ^ mu * (anisoRadial v₁ v₂ u) ^ (-(1 + mu / v₂))) :=
            mul_le_mul hre_bd hf_bd hf_nn (mul_nonneg (mul_pos x.2.1 y.2.1).le
              (mul_nonneg hC2_pos.le (by positivity)))
        _ = bound u := by dsimp only [bound]; ring
    · rw [Set.indicator_of_notMem huS, norm_zero]
      dsimp only [bound]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_pos x.2.1 y.2.1).le hC2_pos.le) hK_pos.le)
        (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)) hρ_nn)
  let limitVal : ℝ × ℝ → ℝ := fun u ↦
    (x.1.1 * y.1.1 * (pairKernel1D x.1.2 y.1.2 u.2).re) * (L u / anisoRadial v₁ v₂ u)
  have hG_lim : ∀ᵐ u ∂volume,
      Tendsto (fun lam ↦ rescaleG X.f x y gamma alpha₁ gamma q lam u) atTop (𝓝 (limitVal u)) := by
    filter_upwards [ae_axes_ne_zero_lrnd] with u ⟨_, hu2⟩
    have hD1_lim : Tendsto (fun lam ↦ rescaleD1 x y alpha₁ lam u.1) atTop
        (𝓝 ((x.1.1 * y.1.1 : ℝ) : ℂ)) := by
      simpa only [rescaleD1_def, Real.rpow_one] using
        tendsto_dirichlet_super_pair zero_lt_one halpha₁_gt x.2.1 y.2.1 u.1
    have hD2_lim : Tendsto (fun lam ↦ rescaleD2 x y gamma gamma lam u.2) atTop
        (𝓝 (pairKernel1D x.1.2 y.1.2 u.2)) := by
      simpa only [rescaleD2_def] using tendsto_dirichlet_pair_complex hgamma_pos x.2.2 y.2.2 hu2
    have hre_lim : Tendsto (fun lam ↦
        (rescaleD1 x y alpha₁ lam u.1 * rescaleD2 x y gamma gamma lam u.2).re) atTop
        (𝓝 (x.1.1 * y.1.1 * (pairKernel1D x.1.2 y.1.2 u.2).re)) := by
      have h := (Complex.continuous_re.tendsto _).comp (hD1_lim.mul hD2_lim)
      rwa [Complex.re_ofReal_mul] at h
    have hf_lim : Tendsto (fun lam : ℝ ↦
        lam ^ q * X.f (u.1 / lam ^ alpha₁, u.2 / lam ^ gamma)) atTop
        (𝓝 (L u / anisoRadial v₁ v₂ u)) :=
      tendsto_f_rescale_flrnd2_gt_gt hF hγ₀_lt hu2
    refine (hre_lim.mul hf_lim).congr' ?_
    filter_upwards [eventually_mem_rescaleBox halpha₁_pos hgamma_pos u] with lam huS
    rw [rescaleG_def, Set.indicator_of_mem huS]
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    bound hG_meas hG_bound hbound_int hG_lim
  have hint_limit : Integrable limitVal volume := by
    obtain ⟨C_L, hCL_pos, hL_bd⟩ := l_bound_axis_mu hF
    obtain ⟨C_k, hCk_pos, hK_bd⟩ := norm_pairKernel1D_le x.1.2 y.1.2
    have hL_meas : AEStronglyMeasurable L volume := by
      have hres : AEStronglyMeasurable L (volume.restrict {x : ℝ × ℝ | x ≠ (0, 0)}) :=
        hF.cont_L.aestronglyMeasurable isClosed_singleton.isOpen_compl.measurableSet
      have hae : ∀ᵐ z : ℝ × ℝ ∂volume, z ∈ {x : ℝ × ℝ | x ≠ (0, 0)} :=
        ae_axes_ne_zero_lrnd.mono fun z hz h0 ↦ hz.1 (congrArg Prod.fst h0)
      rwa [Measure.restrict_eq_self_of_ae_mem hae] at hres
    have hrho_meas : Measurable (anisoRadial v₁ v₂) :=
      ((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hF.v₁_pos.le).add
        ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hF.v₂_pos.le)
        |>.measurable
    have hker_meas : Measurable (fun u₂ : ℝ ↦ (pairKernel1D x.1.2 y.1.2 u₂).re) := by
      have hfun : pairKernel1D x.1.2 y.1.2 = fun u₂ : ℝ ↦
          (1 - Complex.exp (Complex.I * (x.1.2 : ℂ) * (u₂ : ℂ))) *
            (1 - Complex.exp (-Complex.I * (y.1.2 : ℂ) * (u₂ : ℂ))) / ((u₂ : ℂ) ^ 2) :=
        funext (pairKernel1D_def x.1.2 y.1.2)
      exact Complex.continuous_re.measurable.comp (by rw [hfun]; fun_prop)
    have hmeas : AEStronglyMeasurable limitVal volume :=
      (measurable_const.mul (hker_meas.comp measurable_snd)).aestronglyMeasurable.mul
        (hL_meas.mul hrho_meas.inv.aestronglyMeasurable)
    have hmaj := (integrable_slice_bound_left hF.v₁_pos hF.v₂_pos hF.mu_pos hF.mu_lt_one
      hF.upsilon_gt_one hgt).const_mul (x.1.1 * y.1.1 * C_k * C_L)
    refine hmaj.mono' hmeas ?_
    filter_upwards [ae_axes_ne_zero_lrnd] with u ⟨_, hu2⟩
    have hu_ne : u ≠ (0, 0) := fun h0 ↦ hu2 (congrArg Prod.snd h0)
    have hρ_pos : 0 < anisoRadial v₁ v₂ u := anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hu_ne
    have hker_abs : |x.1.1 * y.1.1 * (pairKernel1D x.1.2 y.1.2 u.2).re| ≤
        x.1.1 * y.1.1 * C_k * (1 + u.2 ^ 2)⁻¹ := by
      rw [abs_mul, abs_of_pos (mul_pos x.2.1 y.2.1)]
      calc x.1.1 * y.1.1 * |(pairKernel1D x.1.2 y.1.2 u.2).re|
          ≤ x.1.1 * y.1.1 * (C_k * (1 + u.2 ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hK_bd u.2))
              (mul_pos x.2.1 y.2.1).le
        _ = x.1.1 * y.1.1 * C_k * (1 + u.2 ^ 2)⁻¹ := by ring
    have hL_div : |L u / anisoRadial v₁ v₂ u| ≤
        C_L * |u.2| ^ mu * (anisoRadial v₁ v₂ u) ^ (-(1 + mu / v₂)) := by
      have hnn : 0 ≤ L u / anisoRadial v₁ v₂ u := div_nonneg (hF.nonneg_L u hu_ne) hρ_pos.le
      rw [abs_of_nonneg hnn]
      have hLu := hL_bd u hu2
      have hdiv_rpow : (|u.2| / anisoRadial v₁ v₂ u ^ (1 / v₂)) ^ mu =
          |u.2| ^ mu * (anisoRadial v₁ v₂ u ^ (1 / v₂)) ^ (-mu) := by
        rw [Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hρ_pos.le _), div_eq_mul_inv,
          Real.rpow_neg (Real.rpow_nonneg hρ_pos.le _)]
      rw [hdiv_rpow] at hLu
      have hpow_eq : (anisoRadial v₁ v₂ u)⁻¹ * (anisoRadial v₁ v₂ u ^ (1 / v₂)) ^ (-mu) =
          (anisoRadial v₁ v₂ u) ^ (-(1 + mu / v₂)) := by
        rw [← Real.rpow_mul hρ_pos.le, ← Real.rpow_neg_one, ← Real.rpow_add hρ_pos]
        congr 1; ring
      rw [div_eq_mul_inv]
      calc L u * (anisoRadial v₁ v₂ u)⁻¹
          ≤ C_L * (|u.2| ^ mu * (anisoRadial v₁ v₂ u ^ (1 / v₂)) ^ (-mu)) *
              (anisoRadial v₁ v₂ u)⁻¹ :=
            mul_le_mul_of_nonneg_right hLu (inv_nonneg.mpr hρ_pos.le)
        _ = C_L * |u.2| ^ mu *
              ((anisoRadial v₁ v₂ u)⁻¹ * (anisoRadial v₁ v₂ u ^ (1 / v₂)) ^ (-mu)) := by ring
        _ = C_L * |u.2| ^ mu * (anisoRadial v₁ v₂ u) ^ (-(1 + mu / v₂)) := by rw [hpow_eq]
    rw [Real.norm_eq_abs, abs_mul]
    calc |x.1.1 * y.1.1 * (pairKernel1D x.1.2 y.1.2 u.2).re| * |L u / anisoRadial v₁ v₂ u|
        ≤ (x.1.1 * y.1.1 * C_k * (1 + u.2 ^ 2)⁻¹) *
            (C_L * |u.2| ^ mu * (anisoRadial v₁ v₂ u) ^ (-(1 + mu / v₂))) :=
          mul_le_mul hker_abs hL_div (abs_nonneg _)
            (mul_nonneg (mul_nonneg (mul_pos x.2.1 y.2.1).le hCk_pos.le) (by positivity))
      _ = (x.1.1 * y.1.1 * C_k * C_L) *
            ((1 + u.2 ^ 2)⁻¹ * |u.2| ^ mu * (anisoRadial v₁ v₂ u) ^ (-(1 + mu / v₂))) := by ring
  have hlim_eq : ∫ u : ℝ × ℝ, limitVal u =
      lrndKappaPlusSq v₁ v₂ mu ell L *
        fbsKernel2D (lrndHp1 v₁ v₂ mu) (lrndHp2 v₁ v₂ mu) x y := by
    have hint_prod : Integrable limitVal (volume.prod volume) := by
      rwa [← Measure.volume_eq_prod]
    have hslice_ae : (fun u₂ : ℝ ↦ ∫ u₁ : ℝ, limitVal (u₁, u₂)) =ᵐ[volume] fun u₂ : ℝ ↦
        (x.1.1 * y.1.1 * ∫ w : ℝ, L (w, 1) / (|w| ^ v₁ + 1)) *
          ((pairKernel1D x.1.2 y.1.2 u₂).re * |u₂| ^ (1 - 2 * lrndHp2 v₁ v₂ mu)) := by
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u₂ hu2
      have he : v₂ / v₁ - v₂ = 1 - 2 * lrndHp2 v₁ v₂ mu := by
        rw [lrndHp2_def, min_eq_right hmu_gt.le]; ring
      dsimp only [limitVal]
      rw [integral_const_mul, integral_L_div_rho_slice_u1 hF hu2, he]
      ring
    have hp2_0 : 0 < lrndHp2 v₁ v₂ mu := lrndHp2_pos hF.mu_lt_one
    have hp2_1 : lrndHp2 v₁ v₂ mu < 1 :=
      lrndHp2_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one hF.mu_pos
    have h1d : ∫ u₂ : ℝ, (pairKernel1D x.1.2 y.1.2 u₂).re * |u₂| ^ (1 - 2 * lrndHp2 v₁ v₂ mu) =
        fbmSpectralConst (lrndHp2 v₁ v₂ mu) * fbsKernel1D (lrndHp2 v₁ v₂ mu) x.1.2 y.1.2 := by
      simpa only [pairKernel1D_def] using
        integral_one_sub_exp_pair_rpow hp2_0 hp2_1 x.2.2 y.2.2
    rw [Measure.volume_eq_prod, integral_prod_symm _ hint_prod,
      integral_congr_ae hslice_ae, integral_const_mul, h1d, fbsKernel2D_def,
      lrndHp1_eq_one_of_gt hgt.le, fbsKernel1D_one, lrndKappaPlusSq_def]
    simp only [hgt.not_gt, ↓reduceIte]; ring
  rw [hlim_eq] at hDCT
  exact hDCT.congr' hcov_eq.symm

end LRNDCovarianceGt

end Papers.arxiv_2301_02015
