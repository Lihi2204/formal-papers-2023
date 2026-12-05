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

public import Papers.arxiv_2301_02015.NDRemainders

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2301_02015.DirichletKernel
import Papers.arxiv_2301_02015.OscillatoryIntegrals
import Papers.arxiv_2301_02015.RadialIntegrability

/-!
# Negative Dependence Covariance Limits: Part I ($\upsilon_1 < 1$ Regimes)

Formalizes the Part I covariance convergence proof in Theorem 2 (`\ref{thmGaussND}`) under
`AssumptionFND` when $\upsilon_1 < 1$ and $\upsilon_2 \ne 1$ (both $\upsilon_2 < 1$ and
$1 < \upsilon_2$) across all $\gamma > 0$, for Donatas Surgailis, *Scaling transition for
singular linear random fields on $\mathbb{Z}^2$: spectral approach* (`arXiv:2301.02015`).

## Main declarations
- `tendsto_scaledCov_nd_lt_one_lt_one`: covariance limit when $\upsilon_1 < 1$ and $\upsilon_2 < 1$.
- `tendsto_scaledCov_nd_lt_one_gt_one`: covariance limit when $\upsilon_1 < 1$ and $1 < \upsilon_2$.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: Section 4, Theorem 2 Part I
  (lines 1114–1360).
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate

/-! ### 1. Case $\upsilon_1 < 1, \upsilon_2 < 1$ -/

/-- Part I Case 1: covariance convergence when $\upsilon_1 < 1$ and $\upsilon_2 < 1$. -/
theorem tendsto_scaledCov_nd_lt_one_lt_one {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (hv₁ : v₁ < 1) (hv₂ : v₂ < 1) (hgamma : 0 < gamma)
    (x y : PosQuad) :
    Tendsto (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndNorm v₁ v₂ g l) lam gamma x y) atTop
      (𝓝 (if gamma = ndGamma0 v₁ v₂ then
            spectralKernel2D (fun u ↦ L u * anisoRadial v₁ v₂ u) x y
          else if ndGamma0 v₁ v₂ < gamma then
            ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y
          else
            ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y)) := by
  have hg₀_eq : ndGamma0 v₁ v₂ = v₁ / v₂ := by
    rw [ndGamma0_def, min_eq_left hv₁.le, min_eq_left hv₂.le]
  let p : ℝ := if v₁ / v₂ ≤ gamma then v₁ else gamma * v₂
  obtain ⟨M_W, hMW, hW_bd⟩ := ndWeight_bdd hF
  obtain ⟨C₁, hC₁, hb₁⟩ := norm_pair_dirichlet_le x.2.1 y.2.1
  obtain ⟨C₂, hC₂, hb₂⟩ := norm_pair_dirichlet_le x.2.2 y.2.2
  let D1 : ℝ → ℝ → ℂ := fun lam u₁ ↦
    (lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u₁ / lam) *
      starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u₁ / lam))
  let D2 : ℝ → ℝ → ℂ := fun lam u₂ ↦
    ((lam ^ gamma : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u₂ / lam ^ gamma) *
      starRingEnd ℂ (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
        dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u₂ / lam ^ gamma))
  let S : ℝ → Set (ℝ × ℝ) := fun lam ↦
    Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ
      Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi)
  let G : ℝ → ℝ × ℝ → ℝ := fun lam u ↦
    (S lam).indicator (fun u ↦ (D1 lam u.1 * D2 lam u.2).re *
      (lam ^ p * f (u.1 / lam, u.2 / lam ^ gamma))) u
  have hmeas : ∀ᶠ lam : ℝ in atTop, AEStronglyMeasurable (G lam) volume := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hlg : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam gamma
    refine (aestronglyMeasurable_indicator_iff
      (measurableSet_Icc.prod measurableSet_Icc)).mpr ?_
    have hc : Continuous fun u : ℝ × ℝ ↦ (D1 lam u.1 * D2 lam u.2).re := by
      have hD1 : Continuous fun u₁ : ℝ ↦ D1 lam u₁ := by
        have heq : D1 lam = fun u₁ : ℝ ↦
            (lam : ℂ)⁻¹ * (∑ t ∈ Finset.Icc (1 : ℤ) ⌊lam * x.1.1⌋.toNat,
              Complex.exp (Complex.I * (t : ℂ) * ((u₁ / lam : ℝ) : ℂ))) *
            starRingEnd ℂ ((lam : ℂ)⁻¹ * (∑ t ∈ Finset.Icc (1 : ℤ) ⌊lam * y.1.1⌋.toNat,
              Complex.exp (Complex.I * (t : ℂ) * ((u₁ / lam : ℝ) : ℂ)))) := by
          ext u₁; simp only [D1, dirichletSum_def]
        rw [heq]; fun_prop
      have hD2 : Continuous fun u₂ : ℝ ↦ D2 lam u₂ := by
        have heq : D2 lam = fun u₂ : ℝ ↦
            ((lam ^ gamma : ℝ) : ℂ)⁻¹ *
              (∑ t ∈ Finset.Icc (1 : ℤ) ⌊lam ^ gamma * x.1.2⌋.toNat,
                Complex.exp (Complex.I * (t : ℂ) * ((u₂ / lam ^ gamma : ℝ) : ℂ))) *
            starRingEnd ℂ (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
              (∑ t ∈ Finset.Icc (1 : ℤ) ⌊lam ^ gamma * y.1.2⌋.toNat,
                Complex.exp (Complex.I * (t : ℂ) * ((u₂ / lam ^ gamma : ℝ) : ℂ)))) := by
          ext u₂; simp only [D2, dirichletSum_def]
        rw [heq]; fun_prop
      exact Complex.continuous_re.comp ((hD1.comp continuous_fst).mul (hD2.comp continuous_snd))
    have hf_cont : ContinuousOn (fun u : ℝ × ℝ ↦ lam ^ p * f (u.1 / lam, u.2 / lam ^ gamma))
        (S lam) :=
      continuousOn_const.mul (hF.cont_f.comp
        ((continuous_fst.div_const lam).prodMk
          (continuous_snd.div_const (lam ^ gamma))).continuousOn
        fun u hu ↦ mem_piBox_iff.mpr
          ⟨abs_le.mp (by
            rw [abs_div, abs_of_pos hlam, div_le_iff₀ hlam]
            exact (abs_le.mpr ⟨by linarith [hu.1.1], hu.1.2⟩).trans_eq (mul_comm _ _)),
           abs_le.mp (by
            rw [abs_div, abs_of_pos hlg, div_le_iff₀ hlg]
            exact (abs_le.mpr ⟨by linarith [hu.2.1], hu.2.2⟩).trans_eq (mul_comm _ _))⟩)
    exact (hc.continuousOn.mul hf_cont).aestronglyMeasurable
      (measurableSet_Icc.prod measurableSet_Icc)
  let bound : ℝ × ℝ → ℝ := fun u ↦
    (C₁ * C₂ * M_W) * ((1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * anisoRadial v₁ v₂ u)
  have hbound_int : Integrable bound volume :=
    (integrable_anisoRadial_mul_sinc_bound hF.v₁_pos hv₁ hF.v₂_pos hv₂).const_mul _
  let L₁ : ℝ := max 1 (max (2 / x.1.1) (2 / y.1.1))
  let L₂ : ℝ := (max 1 (max (2 / x.1.2) (2 / y.1.2))) ^ gamma⁻¹
  have hbound : ∀ᶠ lam : ℝ in atTop, ∀ᵐ u ∂volume, ‖G lam u‖ ≤ bound u := by
    filter_upwards [eventually_ge_atTop (max 1 (max L₁ L₂))] with lam hlam
    have hlam1 : 1 ≤ lam := le_max_left _ _ |>.trans hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
    have hlg : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam_pos gamma
    have hL1 : L₁ ≤ lam ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      exact (le_max_left L₁ L₂).trans (le_max_right 1 (max L₁ L₂)) |>.trans hlam
    have hL2 : max 1 (max (2 / x.1.2) (2 / y.1.2)) ≤ lam ^ gamma := by
      have hle : L₂ ≤ lam := (le_max_right L₁ L₂).trans (le_max_right 1 (max L₁ L₂)) |>.trans hlam
      calc max 1 (max (2 / x.1.2) (2 / y.1.2)) = L₂ ^ gamma := by
            dsimp only [L₂]
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hgamma.ne', Real.rpow_one]
        _ ≤ lam ^ gamma := Real.rpow_le_rpow (by positivity) hle hgamma.le
    refine .of_forall fun u ↦ ?_
    rw [Real.norm_eq_abs]
    dsimp only [G]
    by_cases hu : u ∈ S lam
    · rw [Set.indicator_of_mem hu, abs_mul]
      have hu1_bd : |u.1| ≤ lam ^ (1 : ℝ) * Real.pi := by
        rw [Real.rpow_one, abs_le]; exact ⟨by linarith [hu.1.1], hu.1.2⟩
      have hu2_bd : |u.2| ≤ lam ^ gamma * Real.pi :=
        abs_le.mpr ⟨by linarith [hu.2.1], hu.2.2⟩
      have hD1 : ‖D1 lam u.1‖ ≤ C₁ * (1 + u.1 ^ 2)⁻¹ := by
        simpa only [D1, norm_mul, RCLike.norm_conj, Real.rpow_one] using
          hb₁ zero_lt_one hL1 hu1_bd
      have hD2 : ‖D2 lam u.2‖ ≤ C₂ * (1 + u.2 ^ 2)⁻¹ := by
        simpa only [D2, norm_mul, RCLike.norm_conj] using hb₂ hgamma hL2 hu2_bd
      have hre : |(D1 lam u.1 * D2 lam u.2).re| ≤
          (C₁ * (1 + u.1 ^ 2)⁻¹) * (C₂ * (1 + u.2 ^ 2)⁻¹) :=
        (Complex.abs_re_le_norm _).trans ((norm_mul_le _ _).trans
          (mul_le_mul hD1 hD2 (norm_nonneg _) (by positivity)))
      have hu_pi : (u.1 / lam, u.2 / lam ^ gamma) ∈ piBox := mem_piBox_iff.mpr
        ⟨abs_le.mp (by
          rw [abs_div, abs_of_pos hlam_pos, div_le_iff₀ hlam_pos]
          exact (abs_le.mpr ⟨by linarith [hu.1.1], hu.1.2⟩).trans_eq (mul_comm _ _)),
         abs_le.mp (by
          rw [abs_div, abs_of_pos hlg, div_le_iff₀ hlg]
          exact (abs_le.mpr ⟨by linarith [hu.2.1], hu.2.2⟩).trans_eq (mul_comm _ _))⟩
      have hp1 : lam ^ (p - v₁) ≤ 1 := by
        refine Real.rpow_le_one_of_one_le_of_nonpos hlam1 ?_
        dsimp only [p]; split_ifs with hge
        · linarith
        · have hlt := (not_le.mp hge)
          have := (lt_div_iff₀ hF.v₂_pos).mp hlt
          linarith
      have hp2 : lam ^ (p - gamma * v₂) ≤ 1 := by
        refine Real.rpow_le_one_of_one_le_of_nonpos hlam1 ?_
        dsimp only [p]; split_ifs with hge
        · have := (div_le_iff₀ hF.v₂_pos).mp hge; linarith
        · linarith
      have hf_le : |lam ^ p * f (u.1 / lam, u.2 / lam ^ gamma)| ≤
          M_W * anisoRadial v₁ v₂ u := by
        rw [f_eq_anisoRadial_mul_ndWeight hF hu_pi, anisoRadial_apply, abs_div, abs_div,
          abs_of_pos hlam_pos, abs_of_pos hlg, Real.div_rpow (abs_nonneg _) hlam_pos.le,
          Real.div_rpow (abs_nonneg _) hlg.le, ← Real.rpow_mul hlam_pos.le, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hlam_pos p),
          abs_of_nonneg (add_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg hlam_pos.le _)) (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg hlam_pos.le _)))]
        have hpow_sum : lam ^ p * (|u.1| ^ v₁ / lam ^ v₁ + |u.2| ^ v₂ / lam ^ (gamma * v₂)) =
            lam ^ (p - v₁) * |u.1| ^ v₁ + lam ^ (p - gamma * v₂) * |u.2| ^ v₂ := by
          rw [mul_add, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hlam_pos.le,
            ← Real.rpow_neg hlam_pos.le, mul_left_comm (lam ^ p), mul_left_comm (lam ^ p),
            ← Real.rpow_add hlam_pos, ← Real.rpow_add hlam_pos, ← sub_eq_add_neg, ← sub_eq_add_neg,
            mul_comm (|u.1| ^ v₁), mul_comm (|u.2| ^ v₂)]
        rw [← mul_assoc, hpow_sum]
        have hsum_le : lam ^ (p - v₁) * |u.1| ^ v₁ + lam ^ (p - gamma * v₂) * |u.2| ^ v₂ ≤
            anisoRadial v₁ v₂ u := by
          rw [anisoRadial_def]
          exact add_le_add (mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) hp1)
            (mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) hp2)
        calc (lam ^ (p - v₁) * |u.1| ^ v₁ + lam ^ (p - gamma * v₂) * |u.2| ^ v₂) *
              |ndWeight v₁ v₂ L f (u.1 / lam, u.2 / lam ^ gamma)|
            ≤ anisoRadial v₁ v₂ u * M_W := mul_le_mul hsum_le (hW_bd _ hu_pi)
              (abs_nonneg _) (anisoRadial_nonneg v₁ v₂ u)
          _ = M_W * anisoRadial v₁ v₂ u := mul_comm _ _
      calc |(D1 lam u.1 * D2 lam u.2).re| * |lam ^ p * f (u.1 / lam, u.2 / lam ^ gamma)|
          ≤ ((C₁ * (1 + u.1 ^ 2)⁻¹) * (C₂ * (1 + u.2 ^ 2)⁻¹)) * (M_W * anisoRadial v₁ v₂ u) :=
            mul_le_mul hre hf_le (abs_nonneg _) (by positivity)
        _ = bound u := by dsimp only [bound]; ring
    · rw [Set.indicator_of_notMem hu, abs_zero]; dsimp only [bound]
      have := anisoRadial_nonneg v₁ v₂ u; positivity
  let L_lim : ℝ × ℝ → ℝ := fun u ↦
    if gamma = v₁ / v₂ then L u else if v₁ / v₂ < gamma then L (1, 0) else L (0, 1)
  let r_lim : ℝ × ℝ → ℝ := fun u ↦
    if gamma = v₁ / v₂ then anisoRadial v₁ v₂ u
    else if v₁ / v₂ < gamma then |u.1| ^ v₁ else |u.2| ^ v₂
  have hlim : ∀ᵐ u ∂volume, Tendsto (fun lam : ℝ ↦ G lam u) atTop
      (𝓝 ((pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re *
        (L_lim u * r_lim u))) := by
    filter_upwards [ae_axes_ne_zero] with u ⟨hu1, hu2⟩
    have hu_ne : u ≠ (0, 0) := fun h ↦ hu1 (congrArg Prod.fst h)
    have hD1 := tendsto_dirichlet_pair_complex zero_lt_one x.2.1 y.2.1 hu1
    simp only [Real.rpow_one] at hD1
    have hD2 := tendsto_dirichlet_pair_complex hgamma x.2.2 y.2.2 hu2
    have hre := (Complex.continuous_re.tendsto _).comp (hD1.mul hD2)
    have hev_mem : ∀ᶠ lam : ℝ in atTop, u ∈ S lam := by
      filter_upwards [eventually_gt_atTop (|u.1| / Real.pi),
        (tendsto_rpow_atTop hgamma).eventually (eventually_gt_atTop (|u.2| / Real.pi))] with
        lam h1 h2
      have ha1 := ((div_lt_iff₀ Real.pi_pos).mp h1).le
      have ha2 := ((div_lt_iff₀ Real.pi_pos).mp h2).le
      exact ⟨⟨by linarith [(abs_le.mp ha1).1], (abs_le.mp ha1).2⟩,
        ⟨by linarith [(abs_le.mp ha2).1], (abs_le.mp ha2).2⟩⟩
    have h_pt : Tendsto (fun lam : ℝ ↦ (u.1 / lam, u.2 / lam ^ gamma)) atTop (𝓝 (0, 0)) := by
      rw [nhds_prod_eq]
      exact ((tendsto_const_nhds (x := u.1)).div_atTop tendsto_id).prodMk
        ((tendsto_const_nhds (x := u.2)).div_atTop (tendsto_rpow_atTop hgamma))
    have h_pi : ∀ᶠ lam : ℝ in atTop, (u.1 / lam, u.2 / lam ^ gamma) ∈ piBox := by
      filter_upwards [hev_mem, eventually_gt_atTop (0 : ℝ)] with lam hmem hlam
      have hlg : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam gamma
      exact mem_piBox_iff.mpr
        ⟨abs_le.mp (by
          rw [abs_div, abs_of_pos hlam, div_le_iff₀ hlam]
          exact (abs_le.mpr ⟨by linarith [hmem.1.1], hmem.1.2⟩).trans_eq (mul_comm _ _)),
         abs_le.mp (by
          rw [abs_div, abs_of_pos hlg, div_le_iff₀ hlg]
          exact (abs_le.mpr ⟨by linarith [hmem.2.1], hmem.2.2⟩).trans_eq (mul_comm _ _))⟩
    have h0_pi : (0, 0) ∈ piBox := mem_piBox_iff.mpr
      ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
    have hT : Tendsto (fun lam : ℝ ↦ ndQuot v₁ v₂ L f (u.1 / lam, u.2 / lam ^ gamma))
        atTop (𝓝 1) :=
      ndQuot_zero v₁ v₂ L f ▸ (continuousOn_ndQuot hF (0, 0) h0_pi).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_pt h_pi)
    have hL_tend :
        Tendsto (fun lam : ℝ ↦ L (u.1 / lam, u.2 / lam ^ gamma)) atTop (𝓝 (L_lim u)) := by
      rcases lt_trichotomy gamma (v₁ / v₂) with hlt | rfl | hgt
      · have hL_eq : L_lim u = L (0, 1) := by
          simp only [L_lim, hlt.ne, hlt.not_gt, ↓reduceIte]
        rw [hL_eq, ← hF.L_axis_snd hu2]
        have hexp : 0 < 1 - gamma * v₂ / v₁ := by
          have := (lt_div_iff₀ hF.v₂_pos).mp hlt
          rw [sub_pos, div_lt_one hF.v₁_pos]; exact this
        have harg : Tendsto (fun lam : ℝ ↦ (u.1 / lam ^ (1 - gamma * v₂ / v₁), u.2))
            atTop (𝓝 (0, u.2)) := by
          rw [nhds_prod_eq]
          exact ((tendsto_const_nhds (x := u.1)).div_atTop
            (tendsto_rpow_atTop hexp)).prodMk tendsto_const_nhds
        have h0u2 : ((0 : ℝ), u.2) ≠ (0, 0) := fun h ↦ hu2 (congrArg Prod.snd h)
        have hcL := (hF.cont_L.continuousAt
          (isClosed_singleton.isOpen_compl.mem_nhds h0u2)).tendsto.comp harg
        refine hcL.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        have hne : (u.1 / lam, u.2 / lam ^ gamma) ≠ (0, 0) :=
          fun h ↦ hu1 (div_eq_zero_iff.mp (congrArg Prod.fst h) |>.resolve_right hlam.ne')
        have hsc := hF.inv_L (lam ^ (gamma * v₂)) (Real.rpow_pos_of_pos hlam _)
          (u.1 / lam, u.2 / lam ^ gamma) hne
        have ha1 : (lam ^ (gamma * v₂)) ^ (1 / v₁) * (u.1 / lam) =
            u.1 / lam ^ (1 - gamma * v₂ / v₁) := by
          rw [← Real.rpow_mul hlam.le, Real.rpow_sub hlam, Real.rpow_one]
          field_simp [hlam.ne', (Real.rpow_pos_of_pos hlam (gamma * v₂ / v₁)).ne']
        have ha2 : (lam ^ (gamma * v₂)) ^ (1 / v₂) * (u.2 / lam ^ gamma) = u.2 := by
          rw [← Real.rpow_mul hlam.le, mul_one_div, mul_div_cancel_right₀ gamma hF.v₂_pos.ne',
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hlam gamma).ne']
        rwa [ha1, ha2] at hsc
      · have hL_eq : L_lim u = L u := by simp only [L_lim, ↓reduceIte]
        rw [hL_eq]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        have hne : (u.1 / lam, u.2 / lam ^ (v₁ / v₂)) ≠ (0, 0) :=
          fun h ↦ hu1 (div_eq_zero_iff.mp (congrArg Prod.fst h) |>.resolve_right hlam.ne')
        have hsc := hF.inv_L (lam ^ v₁) (Real.rpow_pos_of_pos hlam v₁)
          (u.1 / lam, u.2 / lam ^ (v₁ / v₂)) hne
        have ha1 : (lam ^ v₁) ^ (1 / v₁) * (u.1 / lam) = u.1 := by
          rw [← Real.rpow_mul hlam.le, mul_one_div_cancel hF.v₁_pos.ne', Real.rpow_one,
            mul_div_cancel₀ _ hlam.ne']
        have ha2 : (lam ^ v₁) ^ (1 / v₂) * (u.2 / lam ^ (v₁ / v₂)) = u.2 := by
          rw [← Real.rpow_mul hlam.le, mul_one_div,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hlam (v₁ / v₂)).ne']
        rwa [ha1, ha2] at hsc
      · have hL_eq : L_lim u = L (1, 0) := by
          simp only [L_lim, hgt.ne', hgt, ↓reduceIte]
        rw [hL_eq, ← hF.L_axis_fst hu1]
        have harg : Tendsto (fun lam : ℝ ↦ (u.1, u.2 / lam ^ (gamma - v₁ / v₂)))
            atTop (𝓝 (u.1, 0)) := by
          rw [nhds_prod_eq]
          exact tendsto_const_nhds.prodMk
            ((tendsto_const_nhds (x := u.2)).div_atTop (tendsto_rpow_atTop (sub_pos.mpr hgt)))
        have hu10 : (u.1, (0 : ℝ)) ≠ (0, 0) := fun h ↦ hu1 (congrArg Prod.fst h)
        have hcL := (hF.cont_L.continuousAt
          (isClosed_singleton.isOpen_compl.mem_nhds hu10)).tendsto.comp harg
        refine hcL.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        have hne : (u.1 / lam, u.2 / lam ^ gamma) ≠ (0, 0) :=
          fun h ↦ hu1 (div_eq_zero_iff.mp (congrArg Prod.fst h) |>.resolve_right hlam.ne')
        have hsc := hF.inv_L (lam ^ v₁) (Real.rpow_pos_of_pos hlam v₁)
          (u.1 / lam, u.2 / lam ^ gamma) hne
        have ha1 : (lam ^ v₁) ^ (1 / v₁) * (u.1 / lam) = u.1 := by
          rw [← Real.rpow_mul hlam.le, mul_one_div_cancel hF.v₁_pos.ne', Real.rpow_one,
            mul_div_cancel₀ _ hlam.ne']
        have ha2 : (lam ^ v₁) ^ (1 / v₂) * (u.2 / lam ^ gamma) = u.2 / lam ^ (gamma - v₁ / v₂) := by
          rw [← Real.rpow_mul hlam.le, mul_one_div, Real.rpow_sub hlam,
            div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_div]; ring
        rwa [ha1, ha2] at hsc
    have hr_tend : Tendsto (fun lam : ℝ ↦
        lam ^ (p - v₁) * |u.1| ^ v₁ + lam ^ (p - gamma * v₂) * |u.2| ^ v₂) atTop (𝓝 (r_lim u)) := by
      rcases lt_trichotomy gamma (v₁ / v₂) with hlt | rfl | hgt
      · have hp : p = gamma * v₂ := by simp only [p, hlt.not_ge, ↓reduceIte]
        have hexp : 0 < v₁ - gamma * v₂ := by linarith [(lt_div_iff₀ hF.v₂_pos).mp hlt]
        have h1 : Tendsto (fun lam : ℝ ↦ lam ^ (p - v₁) * |u.1| ^ v₁) atTop (𝓝 0) := by
          simpa [hp, neg_sub] using (tendsto_rpow_neg_atTop hexp).mul_const (|u.1| ^ v₁)
        have h2 : Tendsto (fun lam : ℝ ↦ lam ^ (p - gamma * v₂) * |u.2| ^ v₂)
            atTop (𝓝 (|u.2| ^ v₂)) := by
          simp [hp]
        simpa [r_lim, hlt.ne, hlt.not_gt] using h1.add h2
      · have hp : p = v₁ := by simp only [p, le_rfl, ↓reduceIte]
        have hgam_eq : (v₁ / v₂) * v₂ = v₁ := div_mul_cancel₀ _ hF.v₂_pos.ne'
        simp [r_lim, hp, hgam_eq, anisoRadial_def]
      · have hp : p = v₁ := by simp only [p, hgt.le, ↓reduceIte]
        have hexp : 0 < gamma * v₂ - v₁ := by linarith [(div_lt_iff₀ hF.v₂_pos).mp hgt]
        have h1 : Tendsto (fun lam : ℝ ↦ lam ^ (p - v₁) * |u.1| ^ v₁)
            atTop (𝓝 (|u.1| ^ v₁)) := by
          simp [hp]
        have h2 : Tendsto (fun lam : ℝ ↦ lam ^ (p - gamma * v₂) * |u.2| ^ v₂) atTop (𝓝 0) := by
          simpa [hp, neg_sub] using (tendsto_rpow_neg_atTop hexp).mul_const (|u.2| ^ v₂)
        simpa [r_lim, hgt.ne', hgt] using h1.add h2
    have hf_tend : Tendsto (fun lam : ℝ ↦ lam ^ p * f (u.1 / lam, u.2 / lam ^ gamma))
        atTop (𝓝 (L_lim u * r_lim u)) := by
      have hmul := (hT.mul hL_tend).mul hr_tend
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [h_pi, eventually_gt_atTop (0 : ℝ)] with lam hu_pi hlam
      have hlg : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam gamma
      have hne : (u.1 / lam, u.2 / lam ^ gamma) ≠ (0, 0) :=
        fun h ↦ hu1 (div_eq_zero_iff.mp (congrArg Prod.fst h) |>.resolve_right hlam.ne')
      rw [f_eq_anisoRadial_mul_ndWeight hF hu_pi, ndWeight_def,
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim, anisoRadial_apply, abs_div, abs_div,
        abs_of_pos hlam, abs_of_pos hlg, Real.div_rpow (abs_nonneg _) hlam.le,
        Real.div_rpow (abs_nonneg _) hlg.le, ← Real.rpow_mul hlam.le]
      have hpow_sum : lam ^ p * (|u.1| ^ v₁ / lam ^ v₁ + |u.2| ^ v₂ / lam ^ (gamma * v₂)) =
          lam ^ (p - v₁) * |u.1| ^ v₁ + lam ^ (p - gamma * v₂) * |u.2| ^ v₂ := by
        rw [mul_add, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hlam.le,
          ← Real.rpow_neg hlam.le, mul_left_comm (lam ^ p), mul_left_comm (lam ^ p),
          ← Real.rpow_add hlam, ← Real.rpow_add hlam, ← sub_eq_add_neg, ← sub_eq_add_neg,
          mul_comm (|u.1| ^ v₁), mul_comm (|u.2| ^ v₂)]
      rw [← hpow_sum]; ring
    refine (hre.mul hf_tend).congr' ?_
    filter_upwards [hev_mem] with lam hmem
    simp only [G, Set.indicator_of_mem hmem, Function.comp_apply, D1, D2]
  have hdct := tendsto_integral_filter_of_dominated_convergence
    bound hmeas hbound hbound_int hlim
  have hcov_eq : (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndNorm v₁ v₂ g l) lam gamma x y) =ᶠ[atTop]
      fun lam : ℝ ↦ ∫ u : ℝ × ℝ, G lam u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hlg : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam gamma
    have hresc := integral_piBox_rescale hlam hlg fun v : ℝ × ℝ ↦
      (dirichletSum ⌊lam * x.1.1⌋.toNat v.1 *
        starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat v.1) *
        dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat v.2 *
        starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat v.2) *
        (f v : ℂ)).re
    rw [scaledCov_def, ndNorm_eq_rpow_of_ne_one hv₁.ne hv₂.ne]
    have hexp_eq : 1 + gamma - 2 * ndH v₁ v₂ gamma = p := by
      dsimp only [p]
      rw [ndH_def, hg₀_eq]
      split_ifs with hge
      · rw [ndHp1_def, min_eq_left hv₁.le]; ring
      · rw [ndHm2_def, min_eq_left hv₂.le]; ring
    have hfac : (lam ^ ndH v₁ v₂ gamma) ^ (-2 : ℤ) * (lam * lam ^ gamma)⁻¹ =
        lam ^ (-2 : ℝ) * lam ^ (-(2 * gamma)) * lam ^ p := by
      have h1 : (lam ^ ndH v₁ v₂ gamma) ^ (-2 : ℤ) = lam ^ (-(2 * ndH v₁ v₂ gamma)) := by
        rw [← Real.rpow_intCast, ← Real.rpow_mul hlam.le]; congr 1; push_cast; ring
      have h2 : (lam * lam ^ gamma)⁻¹ = lam ^ (-1 - gamma) := by
        rw [mul_inv, ← Real.rpow_neg_one, ← Real.rpow_neg hlam.le, ← Real.rpow_add hlam]; rfl
      rw [h1, h2, ← Real.rpow_add hlam, ← Real.rpow_add hlam, ← Real.rpow_add hlam, ← hexp_eq]
      congr 1; ring
    have hint_eq : ∫ v in piBox,
          (dirichletSum ⌊lam * x.1.1⌋.toNat v.1 *
            starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat v.1) *
            dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat v.2 *
            starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat v.2) *
            (f v : ℂ)).re =
        (lam * lam ^ gamma)⁻¹ * ∫ u in S lam,
          (dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam) *
            starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam)) *
            dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ gamma) *
            starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ gamma)) *
            (f (u.1 / lam, u.2 / lam ^ gamma) : ℂ)).re :=
      (eq_inv_mul_iff_mul_eq₀ (mul_pos hlam hlg).ne').mpr hresc
    rw [hint_eq, ← mul_assoc, hfac, ← integral_const_mul,
      ← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ S lam
    · rw [Set.indicator_of_mem hu]; dsimp only [G]; rw [Set.indicator_of_mem hu]
      have hlamC1 : (((lam ^ (-2 : ℝ) : ℝ) : ℂ)) = (lam : ℂ)⁻¹ * (lam : ℂ)⁻¹ := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_cast, Real.rpow_intCast, zpow_neg, zpow_two,
          Complex.ofReal_inv, Complex.ofReal_mul, mul_inv]
      have hlamC2 : (((lam ^ (-(2 * gamma)) : ℝ) : ℂ)) =
          ((lam ^ gamma : ℝ) : ℂ)⁻¹ * ((lam ^ gamma : ℝ) : ℂ)⁻¹ := by
        rw [show -(2 * gamma) = gamma * (-2 : ℝ) by ring, Real.rpow_mul hlam.le,
          show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_cast, Real.rpow_intCast, zpow_neg, zpow_two,
          Complex.ofReal_inv, Complex.ofReal_mul, mul_inv]
      have hre_core : (lam ^ (-2 : ℝ) * lam ^ (-(2 * gamma))) *
          (dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam) *
            starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam)) *
            dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ gamma) *
            starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ gamma)) *
            (f (u.1 / lam, u.2 / lam ^ gamma) : ℂ)).re =
          (D1 lam u.1 * D2 lam u.2).re * f (u.1 / lam, u.2 / lam ^ gamma) := by
        rw [← Complex.re_ofReal_mul]
        have hmulC : ((lam ^ (-2 : ℝ) * lam ^ (-(2 * gamma)) : ℝ) : ℂ) *
            (dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam) *
              starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam)) *
              dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ gamma) *
              starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ gamma)) *
              (f (u.1 / lam, u.2 / lam ^ gamma) : ℂ)) =
            D1 lam u.1 * D2 lam u.2 * (f (u.1 / lam, u.2 / lam ^ gamma) : ℂ) := by
          rw [Complex.ofReal_mul, hlamC1, hlamC2]
          dsimp only [D1, D2]
          rw [map_mul, map_mul, map_inv₀, map_inv₀, Complex.conj_ofReal, Complex.conj_ofReal]
          ring
        rw [hmulC, mul_comm (D1 lam u.1 * D2 lam u.2), Complex.re_ofReal_mul, mul_comm]
      calc lam ^ (-2 : ℝ) * lam ^ (-(2 * gamma)) * lam ^ p *
            (dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam) *
              starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam)) *
              dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ gamma) *
              starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ gamma)) *
              (f (u.1 / lam, u.2 / lam ^ gamma) : ℂ)).re
          = lam ^ p * ((lam ^ (-2 : ℝ) * lam ^ (-(2 * gamma))) *
              (dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam) *
                starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam)) *
                dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ gamma) *
                starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ gamma)) *
                (f (u.1 / lam, u.2 / lam ^ gamma) : ℂ)).re) := by ring
        _ = (D1 lam u.1 * D2 lam u.2).re * (lam ^ p * f (u.1 / lam, u.2 / lam ^ gamma)) := by
            rw [hre_core]; ring
    · rw [Set.indicator_of_notMem hu]; dsimp only [G]; rw [Set.indicator_of_notMem hu]
  have hlim_eq : ∫ u : ℝ × ℝ,
      (pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re * (L_lim u * r_lim u) =
      if gamma = ndGamma0 v₁ v₂ then
        spectralKernel2D (fun u ↦ L u * anisoRadial v₁ v₂ u) x y
      else if ndGamma0 v₁ v₂ < gamma then
        ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y
      else
        ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y := by
    rw [hg₀_eq]
    rcases lt_trichotomy gamma (v₁ / v₂) with hlt | rfl | hgt
    · simp only [hlt.ne, hlt.not_gt, ↓reduceIte]
      have hfac : (fun u : ℝ × ℝ ↦
          (pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re *
            (L_lim u * r_lim u)) = fun u ↦ L (0, 1) *
          ((pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re *
            |u.2| ^ (1 - 2 * ndHm2 v₂)) := by
        ext u
        have hexp : 1 - 2 * ndHm2 v₂ = v₂ := by rw [ndHm2_def, min_eq_left hv₂.le]; ring
        simp only [L_lim, r_lim, hlt.ne, hlt.not_gt, ↓reduceIte, hexp]
        ring
      have hH0 : 0 < ndHm2 v₂ := ndHm2_pos_of_lt_one hv₂
      have hH1 : ndHm2 v₂ < 1 := lt_trans (ndHm2_lt_half hF.v₂_pos) (by norm_num)
      rw [hfac, integral_const_mul, ← spectralKernel2D_def,
        spectralKernel2D_rpow_half_left hH0 hH1, ndKappaMinusSq_lt_one hv₂]
      ring
    · simp only [↓reduceIte, L_lim, r_lim, spectralKernel2D_def]
    · simp only [hgt.ne', hgt, ↓reduceIte]
      have hfac : (fun u : ℝ × ℝ ↦
          (pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re *
            (L_lim u * r_lim u)) = fun u ↦ L (1, 0) *
          ((pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re * |u.1| ^ v₁) := by
        ext u
        simp only [L_lim, r_lim, hgt.ne', hgt, ↓reduceIte]
        ring
      rw [hfac, integral_const_mul, ← spectralKernel2D_def,
        ndKappaPlusSq_lt_one_eq_spectralKernel2D hF.v₁_pos hv₁]
  rw [hlim_eq] at hdct
  exact hdct.congr' hcov_eq.symm

/-! ### 2. Case $\upsilon_1 < 1, 1 < \upsilon_2$ -/

private lemma tendsto_scaledCov_nd_lt_one_gt_one_rem_lt {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (hv₁ : v₁ < 1) (_hgamma : 0 < gamma) (hlt : gamma < v₁)
    (z : PosQuad) :
    Tendsto (fun lam : ℝ ↦ lam⁻¹ * ∫ u in piBox,
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |u.1| ^ v₁)
      atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := norm_pair_dirichlet_le z.2.1 z.2.1
  obtain ⟨C₂, hC₂, hb₂⟩ := integral_norm_dirichletSum_sq_le
  let I₁ := ∫ u₁ : ℝ, |u₁| ^ v₁ * (1 + u₁ ^ 2)⁻¹
  have hI₁_int : Integrable (fun u₁ : ℝ ↦ |u₁| ^ v₁ * (1 + u₁ ^ 2)⁻¹) volume :=
    integrable_rpow_mul_one_add_sq_inv (lt_trans (by norm_num) hF.v₁_pos) hv₁
  have hC_tend : Tendsto (fun lam : ℝ ↦ (C₁ * I₁ * (C₂ * z.1.2)) * lam ^ (gamma - v₁))
      atTop (𝓝 0) := by
    simpa [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).const_mul
      (C₁ * I₁ * (C₂ * z.1.2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_tend ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact mul_nonneg (inv_nonneg.mpr hlam.le)
      (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun _ _ ↦ by positivity)
  · filter_upwards [eventually_ge_atTop (max 1 (2 / z.1.1))] with lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_left 1 (2 / z.1.1)).trans hlam)
    have hlam1 : max 1 (max (2 / z.1.1) (2 / z.1.1)) ≤ lam ^ (1 : ℝ) := by
      simpa only [Real.rpow_one, max_self] using hlam
    have hprod : ∫ u in piBox,
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |u.1| ^ v₁ =
        (∫ u₁ in Set.Icc (-Real.pi) Real.pi,
          ‖dirichletSum ⌊lam * z.1.1⌋.toNat u₁‖ ^ 2 * |u₁| ^ v₁) *
        (∫ u₂ in Set.Icc (-Real.pi) Real.pi,
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u₂‖ ^ 2) := by
      rw [piBox_def, Measure.volume_eq_prod, ← setIntegral_prod_mul]
      refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ ?_
      ring
    have hf1 : ∫ u₁ in Set.Icc (-Real.pi) Real.pi,
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u₁‖ ^ 2 * |u₁| ^ v₁ ≤ lam ^ (1 - v₁) * (C₁ * I₁) := by
      have hresc := integral_Icc_pi_rescale hlam_pos (fun v ↦
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat v‖ ^ 2 * |v| ^ v₁)
      have hlhs : ∫ u₁ in Set.Icc (-Real.pi) Real.pi,
          ‖dirichletSum ⌊lam * z.1.1⌋.toNat u₁‖ ^ 2 * |u₁| ^ v₁ =
          lam ^ (1 - v₁) * ∫ u₁ in Set.Icc (-lam * Real.pi) (lam * Real.pi),
            ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u₁ / lam)‖ ^ 2 * |u₁| ^ v₁ := by
        rw [(eq_inv_mul_iff_mul_eq₀ hlam_pos.ne').mpr hresc]
        have hfac : ∀ u₁ : ℝ,
            ‖dirichletSum ⌊lam * z.1.1⌋.toNat (u₁ / lam)‖ ^ 2 * |u₁ / lam| ^ v₁ =
              lam ^ (2 - v₁) * (‖(lam : ℂ)⁻¹ *
                dirichletSum ⌊lam * z.1.1⌋.toNat (u₁ / lam)‖ ^ 2 * |u₁| ^ v₁) := fun u₁ ↦ by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos,
            mul_pow, inv_pow, abs_div, abs_of_pos hlam_pos,
            Real.div_rpow (abs_nonneg _) hlam_pos.le, Real.rpow_sub hlam_pos, Real.rpow_two]
          field_simp [hlam_pos.ne', (Real.rpow_pos_of_pos hlam_pos v₁).ne']
        simp_rw [hfac, integral_const_mul]
        rw [← mul_assoc, show lam⁻¹ * lam ^ (2 - v₁) = lam ^ (1 - v₁) by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hlam_pos]; congr 1; ring]
      rw [hlhs]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hlam_pos.le _)
      have hint_L : IntegrableOn (fun u₁ : ℝ ↦
          ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u₁ / lam)‖ ^ 2 * |u₁| ^ v₁)
          (Set.Icc (-lam * Real.pi) (lam * Real.pi)) volume := by
        have hcont : Continuous fun u₁ : ℝ ↦
            ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u₁ / lam)‖ ^ 2 * |u₁| ^ v₁ := by
          have hc1 : Continuous fun u₁ : ℝ ↦
              ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u₁ / lam)‖ ^ 2 := by
            simp only [dirichletSum_def]
            fun_prop
          exact hc1.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hF.v₁_pos.le)
        exact hcont.continuousOn.integrableOn_Icc
      calc ∫ u₁ in Set.Icc (-lam * Real.pi) (lam * Real.pi),
            ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u₁ / lam)‖ ^ 2 * |u₁| ^ v₁
          ≤ ∫ u₁ in Set.Icc (-lam * Real.pi) (lam * Real.pi),
              C₁ * (|u₁| ^ v₁ * (1 + u₁ ^ 2)⁻¹) := by
            refine setIntegral_mono_on hint_L (hI₁_int.integrableOn.const_mul C₁)
              measurableSet_Icc fun u₁ hu₁ ↦ ?_
            have hu1_bd : |u₁| ≤ lam ^ (1 : ℝ) * Real.pi := by
              rw [Real.rpow_one, abs_le]; exact ⟨by linarith [hu₁.1], hu₁.2⟩
            have hD1 : ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u₁ / lam)‖ ^ 2 ≤
                C₁ * (1 + u₁ ^ 2)⁻¹ := by
              simpa [Real.rpow_one, sq] using hb₁ zero_lt_one hlam1 hu1_bd
            calc ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u₁ / lam)‖ ^ 2 * |u₁| ^ v₁
                ≤ (C₁ * (1 + u₁ ^ 2)⁻¹) * |u₁| ^ v₁ :=
                  mul_le_mul_of_nonneg_right hD1 (by positivity)
              _ = C₁ * (|u₁| ^ v₁ * (1 + u₁ ^ 2)⁻¹) := by ring
        _ ≤ ∫ u₁ : ℝ, C₁ * (|u₁| ^ v₁ * (1 + u₁ ^ 2)⁻¹) :=
            setIntegral_le_integral (hI₁_int.const_mul C₁) (.of_forall fun _ ↦ by positivity)
        _ = C₁ * I₁ := integral_const_mul _ _
    have hf2 : ∫ u₂ in Set.Icc (-Real.pi) Real.pi,
        ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u₂‖ ^ 2 ≤ C₂ * (lam ^ gamma * z.1.2) :=
      (hb₂ _).trans (mul_le_mul_of_nonneg_left
        (nat_floor_toNat_le (mul_pos (Real.rpow_pos_of_pos hlam_pos gamma) z.2.2).le) hC₂.le)
    have hnn2 : 0 ≤ ∫ u₂ in Set.Icc (-Real.pi) Real.pi,
        ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u₂‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity
    rw [hprod]
    calc lam⁻¹ * ((∫ u₁ in Set.Icc (-Real.pi) Real.pi,
            ‖dirichletSum ⌊lam * z.1.1⌋.toNat u₁‖ ^ 2 * |u₁| ^ v₁) *
          (∫ u₂ in Set.Icc (-Real.pi) Real.pi,
            ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u₂‖ ^ 2))
        ≤ lam⁻¹ * ((lam ^ (1 - v₁) * (C₁ * I₁)) * (C₂ * (lam ^ gamma * z.1.2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hf1 hf2 hnn2 (by positivity))
            (inv_nonneg.mpr hlam_pos.le)
      _ = (C₁ * I₁ * (C₂ * z.1.2)) * (lam⁻¹ * lam ^ (1 - v₁) * lam ^ gamma) := by ring
      _ = (C₁ * I₁ * (C₂ * z.1.2)) * lam ^ (gamma - v₁) := by
          congr 1
          rw [← Real.rpow_neg_one, ← Real.rpow_add hlam_pos, ← Real.rpow_add hlam_pos]
          congr 1; ring

/-- Part I Case 2: covariance convergence when $\upsilon_1 < 1$ and $1 < \upsilon_2$. -/
theorem tendsto_scaledCov_nd_lt_one_gt_one {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (hv₁ : v₁ < 1) (hv₂ : 1 < v₂) (hgamma : 0 < gamma)
    (x y : PosQuad) :
    Tendsto (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndNorm v₁ v₂ g l) lam gamma x y) atTop
      (𝓝 (if gamma = ndGamma0 v₁ v₂ then
            ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y +
              ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y
          else if ndGamma0 v₁ v₂ < gamma then
            ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y
          else
            ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y)) := by
  have hg₀_eq : ndGamma0 v₁ v₂ = v₁ := by
    rw [ndGamma0_def, min_eq_left hv₁.le, min_eq_right hv₂.le, div_one]
  have hHm2 : ndHm2 v₂ = 0 := ndHm2_eq_zero_of_one_le hv₂.le
  have hv₁_div_lt : v₁ / v₂ < v₁ := by
    simpa only [div_one] using div_lt_div_of_pos_left hF.v₁_pos zero_lt_one hv₂
  obtain ⟨M_W, hMW, hW_bd⟩ := ndWeight_bdd hF
  rcases lt_trichotomy gamma v₁ with hlt | heq | hgt
  · simp only [hg₀_eq, hlt.ne, hlt.not_gt, ↓reduceIte]
    have hmain : Tendsto (fun lam : ℝ ↦
        scaledCov (fun u ↦ f (0, u.2)) (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam gamma x y)
        atTop (𝓝 (ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y)) := by
      simpa only [hHm2] using tendsto_scaledCov_f_snd_gt_one hF hv₂ hgamma x y
    let g : ℝ × ℝ → ℝ := fun u ↦ f u - f (0, u.2)
    let A : ℝ × ℝ → ℝ := fun u ↦ M_W * |u.1| ^ v₁
    let B : ℝ × ℝ → ℝ := fun u ↦ |u.2| ^ v₂ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (0, u.2)|
    have hrem : Tendsto (fun lam : ℝ ↦
        scaledCov g (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam gamma x y) atTop (𝓝 0) := by
      refine tendsto_scaledCov_zero_of_add_bound
        (hF.integrableOn_f.sub (integrableOn_f_snd_piBox hF))
        ((integrableOn_piBox_abs_pow_fst hF.v₁_pos.le).const_mul M_W)
        (integrableOn_piBox_rpow_snd_mul_ndWeight_sub_snd hF)
        (fun u hu ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_) x y
      · simp only [Pi.sub_apply]
        rw [f_sub_snd_eq hF hu]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hW_bd u hu) (Real.rpow_nonneg (abs_nonneg _) _)
        · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      · have htA := (tendsto_scaledCov_nd_lt_one_gt_one_rem_lt hF hv₁ hgamma hlt z).const_mul M_W
        rw [mul_zero] at htA
        refine htA.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        have hpow : (lam ^ (1 / 2 : ℝ)) ^ (-2 : ℤ) = lam⁻¹ := by
          rw [← Real.rpow_intCast, ← Real.rpow_mul hlam.le, Int.cast_neg, Int.cast_ofNat,
            show (1 / 2 : ℝ) * (-2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        have hint : ∫ u in piBox,
              ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
                ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * A u =
            M_W * ∫ u in piBox,
              ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
                ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |u.1| ^ v₁ := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ ?_
          dsimp only [A]; ring
        rw [hpow, hint]; ring
      · refine (tendsto_nd_remainder_sub_snd_fixed hF hv₂ hgamma z).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        have hpow : (lam ^ (1 / 2 : ℝ)) ^ (-2 : ℤ) = lam⁻¹ := by
          rw [← Real.rpow_intCast, ← Real.rpow_mul hlam.le, Int.cast_neg, Int.cast_ofNat,
            show (1 / 2 : ℝ) * (-2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        rw [hpow]
    have hcon : (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndNorm v₁ v₂ g l) lam gamma x y) =ᶠ[atTop]
        fun lam : ℝ ↦
          scaledCov (fun u ↦ f (0, u.2)) (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam gamma x y +
            scaledCov g (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam gamma x y := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hnd : ndNorm v₁ v₂ gamma lam = lam ^ (1 / 2 : ℝ) := by
        rw [ndNorm_eq_rpow_of_ne_one hv₁.ne hv₂.ne',
          ndH_of_le hF.v₂_pos (by rw [hg₀_eq]; exact hlt.le), hHm2, mul_zero, add_zero]
      have hsc : scaledCov f (fun l g ↦ ndNorm v₁ v₂ g l) lam gamma x y =
          scaledCov f (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam gamma x y := by
        simp only [scaledCov_def, hnd]
      rw [hsc]
      exact scaledCov_eq_add_of_eq_on_piBox (integrableOn_f_snd_piBox hF)
        (hF.integrableOn_f.sub (integrableOn_f_snd_piBox hF))
        (fun u _ ↦ by simp only [Pi.sub_apply]; ring)
        (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam gamma x y
    simpa only [add_zero] using (hmain.add hrem).congr' hcon.symm
  · rw [heq, hg₀_eq]; simp only [↓reduceIte]
    have hmain1 : Tendsto (fun lam : ℝ ↦
        scaledCov (fun u ↦ f (u.1, 0)) (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam v₁ x y)
        atTop (𝓝 (ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y)) := by
      refine (tendsto_scaledCov_f_fst_rpow hF hv₁ hF.v₁_pos x y).congr'
        (.of_forall fun lam ↦ by simp only [scaledCov_def, sub_add_cancel])
    have hmain2 : Tendsto (fun lam : ℝ ↦
        scaledCov (fun u ↦ f (0, u.2)) (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam v₁ x y)
        atTop (𝓝 (ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y)) := by
      simpa only [hHm2] using tendsto_scaledCov_f_snd_gt_one hF hv₂ hF.v₁_pos x y
    let g : ℝ × ℝ → ℝ := fun u ↦ f u - f (u.1, 0) - f (0, u.2)
    let A : ℝ × ℝ → ℝ := fun u ↦ |u.1| ^ v₁ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (u.1, 0)|
    let B : ℝ × ℝ → ℝ := fun u ↦ |u.2| ^ v₂ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (0, u.2)|
    have hrem : Tendsto (fun lam : ℝ ↦
        scaledCov g (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam v₁ x y) atTop (𝓝 0) := by
      refine tendsto_scaledCov_zero_of_add_bound
        ((hF.integrableOn_f.sub (integrableOn_f_fst_piBox hF)).sub (integrableOn_f_snd_piBox hF))
        (integrableOn_piBox_rpow_fst_mul_ndWeight_sub_fst hF)
        (integrableOn_piBox_rpow_snd_mul_ndWeight_sub_snd hF)
        (fun u hu ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_) x y
      · simp only [Pi.sub_apply]
        rw [f_sub_axes_eq hF hu]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      · refine (tendsto_nd_remainder_sub_fst_rpow hF hv₁ hv₁_div_lt z).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        have hpow : (lam ^ (1 / 2 : ℝ)) ^ (-2 : ℤ) = lam ^ (-(1 - v₁ + v₁)) := by
          rw [← Real.rpow_intCast, ← Real.rpow_mul hlam.le, Int.cast_neg, Int.cast_ofNat]
          congr 1; ring
        rw [hpow]
      · refine (tendsto_nd_remainder_sub_snd_fixed hF hv₂ hF.v₁_pos z).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        have hpow : (lam ^ (1 / 2 : ℝ)) ^ (-2 : ℤ) = lam⁻¹ := by
          rw [← Real.rpow_intCast, ← Real.rpow_mul hlam.le, Int.cast_neg, Int.cast_ofNat,
            show (1 / 2 : ℝ) * (-2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        rw [hpow]
    have hcon : (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndNorm v₁ v₂ g l) lam v₁ x y) =ᶠ[atTop]
        fun lam : ℝ ↦
          (scaledCov (fun u ↦ f (u.1, 0)) (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam v₁ x y +
            scaledCov (fun u ↦ f (0, u.2)) (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam v₁ x y) +
            scaledCov g (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam v₁ x y := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hnd : ndNorm v₁ v₂ v₁ lam = lam ^ (1 / 2 : ℝ) := by
        rw [ndNorm_eq_rpow_of_ne_one hv₁.ne hv₂.ne', ndH_of_ge (by rw [hg₀_eq]),
          ndHp1_def, min_eq_left hv₁.le]
        congr 1; ring
      have hsc : scaledCov f (fun l g ↦ ndNorm v₁ v₂ g l) lam v₁ x y =
          scaledCov f (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam v₁ x y := by
        simp only [scaledCov_def, hnd]
      rw [hsc, scaledCov_eq_add_of_eq_on_piBox
        ((integrableOn_f_fst_piBox hF).add (integrableOn_f_snd_piBox hF))
        ((hF.integrableOn_f.sub (integrableOn_f_fst_piBox hF)).sub (integrableOn_f_snd_piBox hF))
        (fun u _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring),
        scaledCov_eq_add_of_eq_on_piBox (integrableOn_f_fst_piBox hF)
          (integrableOn_f_snd_piBox hF) (fun _ _ ↦ by simp only [Pi.add_apply])]
      rfl
    simpa only [add_zero] using ((hmain1.add hmain2).add hrem).congr' hcon.symm
  · simp only [hg₀_eq, hgt.ne', hgt, ↓reduceIte]
    have hmain : Tendsto (fun lam : ℝ ↦
        scaledCov (fun u ↦ f (u.1, 0)) (fun l g ↦ l ^ ((1 - v₁ + g) / 2)) lam gamma x y)
        atTop (𝓝 (ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y)) :=
      tendsto_scaledCov_f_fst_rpow hF hv₁ hgamma x y
    let g : ℝ × ℝ → ℝ := fun u ↦ f u - f (u.1, 0)
    let A : ℝ × ℝ → ℝ := fun u ↦ |u.1| ^ v₁ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (u.1, 0)|
    let B : ℝ × ℝ → ℝ := fun u ↦ M_W * |u.2| ^ v₂
    have hrem : Tendsto (fun lam : ℝ ↦
        scaledCov g (fun l g' ↦ l ^ ((1 - v₁ + g') / 2)) lam gamma x y) atTop (𝓝 0) := by
      refine tendsto_scaledCov_zero_of_add_bound
        (hF.integrableOn_f.sub (integrableOn_f_fst_piBox hF))
        (integrableOn_piBox_rpow_fst_mul_ndWeight_sub_fst hF)
        ((integrableOn_piBox_abs_pow_snd hF.v₂_pos.le).const_mul M_W)
        (fun u hu ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_) x y
      · simp only [Pi.sub_apply]
        rw [f_sub_fst_eq hF hu]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hW_bd u hu) (Real.rpow_nonneg (abs_nonneg _) _)
      · refine (tendsto_nd_remainder_sub_fst_rpow hF hv₁ (lt_trans hv₁_div_lt hgt) z).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        have hpow : (lam ^ ((1 - v₁ + gamma) / 2)) ^ (-2 : ℤ) = lam ^ (-(1 - v₁ + gamma)) := by
          rw [← Real.rpow_intCast, ← Real.rpow_mul hlam.le, Int.cast_neg, Int.cast_ofNat]
          congr 1; ring
        rw [hpow]
      · obtain ⟨C, hC, hb⟩ := integral_piBox_dirichlet_sq_mul_rpow_snd_le hv₂ z
        have hmaj : Tendsto (fun lam : ℝ ↦ (M_W * C) * lam ^ (v₁ - gamma)) atTop (𝓝 0) := by
          simpa [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hgt)).const_mul (M_W * C)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
          exact mul_nonneg (by positivity)
            (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun _ _ ↦ by positivity)
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
          have hpow : (lam ^ ((1 - v₁ + gamma) / 2)) ^ (-2 : ℤ) = lam ^ (-(1 - v₁ + gamma)) := by
            rw [← Real.rpow_intCast, ← Real.rpow_mul hlam.le, Int.cast_neg, Int.cast_ofNat]
            congr 1; ring
          have hint : ∫ u in piBox,
                ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
                  ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * B u =
              M_W * ∫ u in piBox,
                ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
                  ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |u.2| ^ v₂ := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ ?_
            dsimp only [B]; ring
          rw [hpow, hint]
          calc lam ^ (-(1 - v₁ + gamma)) * (M_W * ∫ u in piBox,
                  ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
                    ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |u.2| ^ v₂)
              ≤ lam ^ (-(1 - v₁ + gamma)) * (M_W * (C * lam)) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb hlam hgamma)
                  hMW.le) (Real.rpow_nonneg hlam.le _)
            _ = (M_W * C) * (lam ^ (-(1 - v₁ + gamma)) * lam) := by ring
            _ = (M_W * C) * lam ^ (v₁ - gamma) := by
                congr 1
                conv_lhs => rhs; rw [← Real.rpow_one lam]
                rw [← Real.rpow_add hlam]
                congr 1; ring
    have hcon : (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndNorm v₁ v₂ g l) lam gamma x y) =ᶠ[atTop]
        fun lam : ℝ ↦
          scaledCov (fun u ↦ f (u.1, 0)) (fun l g ↦ l ^ ((1 - v₁ + g) / 2)) lam gamma x y +
            scaledCov g (fun l g' ↦ l ^ ((1 - v₁ + g') / 2)) lam gamma x y := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hnd : ndNorm v₁ v₂ gamma lam = lam ^ ((1 - v₁ + gamma) / 2) := by
        rw [ndNorm_eq_rpow_of_ne_one hv₁.ne hv₂.ne', ndH_of_ge (by rw [hg₀_eq]; exact hgt.le),
          ndHp1_def, min_eq_left hv₁.le]
        congr 1; ring
      have hsc : scaledCov f (fun l g ↦ ndNorm v₁ v₂ g l) lam gamma x y =
          scaledCov f (fun l g' ↦ l ^ ((1 - v₁ + g') / 2)) lam gamma x y := by
        simp only [scaledCov_def, hnd]
      rw [hsc]
      exact scaledCov_eq_add_of_eq_on_piBox (integrableOn_f_fst_piBox hF)
        (hF.integrableOn_f.sub (integrableOn_f_fst_piBox hF))
        (fun u _ ↦ by simp only [Pi.sub_apply]; ring)
        (fun l g' ↦ l ^ ((1 - v₁ + g') / 2)) lam gamma x y
    simpa only [add_zero] using (hmain.add hrem).congr' hcon.symm

end Papers.arxiv_2301_02015
