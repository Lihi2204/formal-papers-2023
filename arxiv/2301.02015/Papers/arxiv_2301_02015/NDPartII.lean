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

public import Papers.arxiv_2301_02015.NDPartIB

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2301_02015.DirichletKernel
import Papers.arxiv_2301_02015.LogAndDirichletLimits
import Papers.arxiv_2301_02015.OscillatoryIntegrals
import Papers.arxiv_2301_02015.RadialIntegrability

/-!
# Negative Dependence Covariance Limits: Part II ($\upsilon_1 = 1$ or $\upsilon_2 = 1$ & Unified)

Formalizes all boundary cases ($\upsilon_1 = 1$ or $\upsilon_2 = 1$) of Theorem 2
(`\ref{thmGaussND}`) under `AssumptionFND` and unifies Parts I and II under both the
symmetry-adjusted normalization `ndEffNorm` (`tendsto_scaledCov_nd_eff`) and the sharp
repaired normalization `ndNorm` (`tendsto_scaledCov_nd`), for Donatas Surgailis, *Scaling
transition for singular linear random fields on $\mathbb{Z}^2$: spectral approach*
(`arXiv:2301.02015`).

## Main declarations
- `tendsto_scaledCov_f_fst_eq_one_log`: shared logarithmic horizontal-axis main term when
  $\upsilon_1 = 1$.
- `tendsto_nd_remainder_sub_fst_eq_one_div_log`: shared logarithmic horizontal-axis remainder
  decay when $\upsilon_1 = 1$ and $1 / \upsilon_2 \le \gamma$.
- `tendsto_scaledCov_nd_eff`: unified Part I–II covariance limit under `ndEffNorm`.
- `tendsto_scaledCov_nd`: unified Part I–II covariance limit under `ndNorm`.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: Section 4, Theorem 2 Part II
  (lines 1361–1580).
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate

/-! ### 1. Shared Logarithmic Axis Main Term and Remainder for $\upsilon_1 = 1$ -/

private lemma log_ndNorm_sq_eq {gamma lam : ℝ} (hlam : Real.exp 1 < lam) :
    (lam ^ (gamma / 2) * Real.sqrt (max (Real.log lam) 1)) ^ (-2 : ℤ) =
      (lam ^ gamma * Real.log lam)⁻¹ := by
  have hlp : 0 < lam := lt_trans (Real.exp_pos 1) hlam
  have hlog : 1 < Real.log lam := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlam
  rw [max_eq_left hlog.le, mul_zpow, zpow_neg, zpow_neg, zpow_two, zpow_two, ← sq, ← sq,
    Real.sq_sqrt (by linarith), ← Real.rpow_two, ← Real.rpow_mul hlp.le,
    show gamma / 2 * 2 = gamma by ring, mul_inv]

private lemma div_mem_Icc_pi {a b : ℝ} (hb : 0 < b)
    (ha : a ∈ Set.Icc (-b * Real.pi) (b * Real.pi)) :
    a / b ∈ Set.Icc (-Real.pi) Real.pi := by
  rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hb, div_le_iff₀ hb]
  exact (abs_le.mpr ⟨by linarith [ha.1], ha.2⟩).trans_eq (mul_comm _ _)

/-- Shared horizontal-axis logarithmic main term when $\upsilon_1 = 1$:
for all $\gamma > 0$, the horizontal axis term with $(\lambda^\gamma \log_+ \lambda)^{1/2}$
scaling converges to $\kappa_+^2 K_{0, 1/2}(\mathbf{x}, \mathbf{y})$. -/
theorem tendsto_scaledCov_f_fst_eq_one_log {v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND 1 v₂ L f) (hgamma : 0 < gamma) (x y : PosQuad) :
    Tendsto (fun lam : ℝ ↦ scaledCov (fun u ↦ f (u.1, 0))
        (fun l g ↦ l ^ (g / 2) * Real.sqrt (max (Real.log l) 1)) lam gamma x y)
      atTop (𝓝 (ndKappaPlusSq 1 L f * fbsKernel2D 0 (1 / 2) x y)) := by
  let clampPi : ℝ → ℝ := fun v ↦ max (-Real.pi) (min Real.pi v)
  have hcm : ∀ v, clampPi v ∈ Set.Icc (-Real.pi) Real.pi := fun v ↦
    ⟨le_max_left _ _, max_le (by linarith [Real.pi_pos]) (min_le_left _ _)⟩
  have hce : ∀ v ∈ Set.Icc (-Real.pi) Real.pi, clampPi v = v := fun v hv ↦ by
    dsimp only [clampPi]; rw [min_eq_right hv.2, max_eq_right hv.1]
  let g : ℝ → ℝ := fun v ↦
    f (clampPi v, 0) * (Set.Icc (-Real.pi) Real.pi \ {0}).indicator (fun t ↦ |t|⁻¹) v
  have hg_meas : Measurable g :=
    (hF.cont_f.comp_continuous ((continuous_const.max (continuous_const.min continuous_id)).prodMk
      continuous_const) fun v ↦ mem_piBox_iff.mpr
        ⟨hcm v, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩).measurable.mul
      (continuous_abs.measurable.inv.indicator
        (measurableSet_Icc.diff (measurableSet_singleton 0)))
  obtain ⟨M_W, hMW, hW_bd⟩ := ndWeight_bdd hF
  have hg_bdd : ∃ M : ℝ, ∀ v ∈ Set.Icc (-Real.pi) Real.pi, |g v| ≤ M := by
    refine ⟨M_W, fun v hv ↦ ?_⟩
    by_cases hv0 : v = 0
    · subst hv0; simp [g, hMW.le]
    · have hpi : (v, (0 : ℝ)) ∈ piBox :=
        mem_piBox_iff.mpr ⟨hv, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
      rw [show g v = ndWeight 1 v₂ L f (v, 0) by
        dsimp only [g]
        rw [hce v hv, Set.indicator_of_mem (⟨hv, hv0⟩ : v ∈ Set.Icc (-Real.pi) Real.pi \ {0}),
          f_eq_anisoRadial_mul_ndWeight hF hpi, anisoRadial_apply, abs_zero,
          Real.zero_rpow hF.v₂_pos.ne', add_zero, Real.rpow_one, mul_assoc, mul_comm _ |v|⁻¹,
          ← mul_assoc, mul_inv_cancel₀ (abs_pos.mpr hv0).ne', one_mul]]
      exact hW_bd (v, 0) hpi
  have hg_lim : Tendsto g (nhdsWithin 0 {0}ᶜ) (𝓝 (L (1, 0))) := by
    have harg : Tendsto (fun v : ℝ ↦ (v, (0 : ℝ))) (nhdsWithin 0 {0}ᶜ)
        (nhdsWithin (0, 0) {x : ℝ × ℝ | x ≠ (0, 0)}) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_id.prodMk continuous_const).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ hv h0 ↦ hv (congrArg Prod.fst h0))
    have hq := (hF.asymp_f.comp harg).mul_const (L (1, 0))
    rw [one_mul] at hq; refine hq.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds
      ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩), self_mem_nhdsWithin] with v hv_oo hv0
    have hm : v ∈ Set.Icc (-Real.pi) Real.pi \ {0} := ⟨⟨hv_oo.1.le, hv_oo.2.le⟩, hv0⟩
    dsimp only [Function.comp_apply, g]
    rw [hce v hm.1, Set.indicator_of_mem hm, show anisoRadial 1 v₂ (v, 0) = |v| by
      simp [anisoRadial_apply, Real.zero_rpow hF.v₂_pos.ne'], hF.L_axis_fst hv0]
    field_simp [(hF.pos_L (1, 0) (by simp)).ne', (abs_pos.mpr hv0).ne']
  have hprod := (tendsto_log_dirichlet_nd_axis x.2.1 y.2.1 hg_meas hg_bdd hg_lim).mul
    (tendsto_dirichlet_one_scaled hgamma x.2.2 y.2.2)
  rw [show (2 * L (1, 0) * (if x.1.1 = y.1.1 then 2 else 1)) *
      (2 * Real.pi * fbsKernel1D (1 / 2) x.1.2 y.1.2) =
      ndKappaPlusSq 1 L f * fbsKernel2D 0 (1 / 2) x y by
    rw [ndKappaPlusSq_eq_one, fbsKernel2D_def, fbsKernel1D_zero]
    by_cases hxy : x.1.1 = y.1.1 <;> simp [hxy] <;> ring] at hprod
  refine hprod.congr' (eventually_gt_atTop (Real.exp 1) |>.mono fun lam hlam ↦ ?_)
  have hlp : 0 < lam := lt_trans (Real.exp_pos 1) hlam
  have hcongr : ∫ u in Set.Icc (-lam * Real.pi) (lam * Real.pi),
      ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u / lam) *
        starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u / lam))).re *
        |u| * g (u / lam) =
      ∫ u in Set.Icc (-lam * Real.pi) (lam * Real.pi), lam⁻¹ *
        ((dirichletSum ⌊lam * x.1.1⌋.toNat (u / lam) *
          starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat (u / lam))).re * f (u / lam, 0)) := by
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u hu0 hu_mem
    have hv_cc := div_mem_Icc_pi hlp hu_mem
    have hre : ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u / lam) *
        starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u / lam))).re =
        (lam ^ 2)⁻¹ * (dirichletSum ⌊lam * x.1.1⌋.toNat (u / lam) *
          starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat (u / lam))).re := by
      rw [← Complex.re_ofReal_mul]; congr 1
      simp only [map_mul, map_inv₀, Complex.conj_ofReal]; push_cast; ring
    dsimp only [g]
    rw [hre, hce _ hv_cc, Set.indicator_of_mem (⟨hv_cc, div_ne_zero hu0 hlp.ne'⟩ :
        u / lam ∈ Set.Icc (-Real.pi) Real.pi \ {0}), abs_div, abs_of_pos hlp]
    field_simp [hlp.ne', (abs_pos.mpr hu0).ne']
  have hpi_resc := integral_Icc_pi_rescale hlp fun v ↦ (dirichletSum ⌊lam * x.1.1⌋.toNat v *
    starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat v)).re * f (v, 0)
  dsimp only; rw [scaledCov_prod_one_left (integrableOn_f_fst_Icc hF), log_ndNorm_sq_eq hlam,
    mul_inv, hcongr, integral_const_mul, ← hpi_resc, inv_mul_cancel_left₀ hlp.ne']; ring

private lemma cont_inv_one_add_sq : Continuous fun t : ℝ ↦ (1 + t ^ 2)⁻¹ :=
  (continuous_const.add (continuous_pow 2)).inv₀ fun _ ↦ (by positivity : (0 : ℝ) < 1 + _ ^ 2).ne'

private lemma cont_abs_mul_inv_one_add_sq : Continuous fun t : ℝ ↦ |t| * (1 + t ^ 2)⁻¹ :=
  continuous_abs.mul cont_inv_one_add_sq

private lemma indicator_norm_le_self {s : Set ℝ} {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (t : ℝ) :
    ‖s.indicator f t‖ ≤ f t :=
  (Real.norm_of_nonneg (Set.indicator_nonneg (fun y _ ↦ hf y) t)).le.trans_eq' rfl |>.trans
    (Set.indicator_le_self' (fun y _ ↦ hf y) t)

private lemma integral_Icc_abs_mul_one_add_sq_inv {B : ℝ} (hB : 0 ≤ B) :
    ∫ t in Set.Icc (-B) B, |t| * (1 + t ^ 2)⁻¹ = Real.log (1 + B ^ 2) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ |t| * (1 + t ^ 2)⁻¹) volume a b :=
    fun _ _ ↦ cont_abs_mul_inv_one_add_sq.continuousOn.intervalIntegrable
  have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := B)
    (f := fun t : ℝ ↦ |t| * (1 + t ^ 2)⁻¹); rw [neg_zero] at hc
  have hfold : ∫ t in Set.Icc (-B) B, |t| * (1 + t ^ 2)⁻¹ =
      2 * ∫ t in (0 : ℝ)..B, t * (1 + t ^ 2)⁻¹ := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-B) 0) (hi 0 B), ← hc]
    simp only [abs_neg, neg_sq]; rw [← two_mul]
    congr 1; exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hB] at ht; rw [abs_of_nonneg ht.1]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) B,
      HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + x ^ 2)) (t * (1 + t ^ 2)⁻¹) t :=
    fun t _ ↦ ((hasDerivAt_pow 2 t).const_add 1 |>.log
      (by positivity : (0 : ℝ) < 1 + t ^ 2).ne' |>.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  rw [hfold, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_id.mul cont_inv_one_add_sq).continuousOn.intervalIntegrable]; norm_num; ring

private lemma integral_Icc_diff_Ioo_abs_mul_one_add_sq_inv {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    ∫ t in Set.Icc (-B) B \ Set.Ioo (-A) A, |t| * (1 + t ^ 2)⁻¹ =
      Real.log ((1 + B ^ 2) / (1 + A ^ 2)) := by
  have hsub : Set.Ioo (-A) A ⊆ Set.Icc (-B) B := fun _ h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [setIntegral_sdiff measurableSet_Ioo
      cont_abs_mul_inv_one_add_sq.continuousOn.integrableOn_Icc hsub,
    integral_Icc_abs_mul_one_add_sq_inv (hA.trans hAB), setIntegral_congr_set Ioo_ae_eq_Icc,
    integral_Icc_abs_mul_one_add_sq_inv hA, Real.log_div (by positivity) (by positivity)]

private lemma exists_tail_inv_one_add_sq_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧
      ∫ t : ℝ, (Set.Icc (-R) R)ᶜ.indicator (fun s ↦ (1 + s ^ 2)⁻¹) t < δ := by
  have hint : ∀ R : ℝ,
      Integrable (fun t ↦ (Set.Icc (-R) R)ᶜ.indicator (fun s ↦ (1 + s ^ 2)⁻¹) t) volume :=
    fun _ ↦ integrable_inv_one_add_sq.mono'
      (cont_inv_one_add_sq.measurable.indicator measurableSet_Icc.compl).aestronglyMeasurable
      (.of_forall fun t ↦ indicator_norm_le_self (fun _ ↦ by positivity) t)
  have ht := tendsto_integral_of_dominated_convergence (F := fun (n : ℕ) (t : ℝ) ↦
      (Set.Icc (-(n : ℝ)) (n : ℝ))ᶜ.indicator (fun s ↦ (1 + s ^ 2)⁻¹) t) (f := fun _ ↦ (0 : ℝ))
    (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (fun n ↦ (hint n).aestronglyMeasurable) integrable_inv_one_add_sq
    (fun _ ↦ .of_forall fun t ↦ indicator_norm_le_self (fun _ ↦ by positivity) t)
    (.of_forall fun t ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge |t|; refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (Set.indicator_of_notMem (Set.notMem_compl_iff.mpr
        (abs_le.mp (hN.trans (Nat.cast_le.mpr hn)))) _).symm)
  rw [integral_zero] at ht; obtain ⟨N, hN⟩ := (ht.eventually (eventually_lt_nhds hδ)).exists
  refine ⟨max (N : ℝ) 1, le_max_right _ _, lt_of_le_of_lt (integral_mono (hint _) (hint _) fun t ↦
    Set.indicator_le_indicator_of_subset (Set.compl_subset_compl.mpr
      (Set.Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _)))
      (fun _ ↦ by positivity) t) hN⟩

private lemma abs_L_sub_fst_lt {v₂ gamma R K δ_L ε_L lam u₁ u₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND 1 v₂ L f) (hgamma : 1 / v₂ ≤ gamma) (hK : 0 < K) (hlam1 : 1 ≤ lam)
    (hA : K ≤ |u₁|) (hu1_ne : u₁ ≠ 0) (hu2 : |u₂| ≤ R) (hK_lt : R / K ^ (1 / v₂) < δ_L)
    (hδL : ∀ p : ℝ × ℝ, dist p (1, 0) < δ_L → |L p - L (1, 0)| < ε_L) :
    |L (u₁ / lam, u₂ / lam ^ gamma) - L (u₁ / lam, 0)| < ε_L := by
  have hlam : 0 < lam := by linarith
  have hv1_ne : u₁ / lam ≠ 0 := div_ne_zero hu1_ne hlam.ne'
  have hsc := hF.inv_L (lam / |u₁|) (div_pos hlam (abs_pos.mpr hu1_ne))
    (u₁ / lam, u₂ / lam ^ gamma) (fun h ↦ hv1_ne (congrArg Prod.fst h))
  rw [div_one, Real.rpow_one, show (lam / |u₁|) ^ (1 / v₂) * (u₂ / lam ^ gamma) =
      u₂ / (|u₁| ^ (1 / v₂) * lam ^ (gamma - 1 / v₂)) by
    rw [Real.div_rpow hlam.le (abs_pos.mpr hu1_ne).le, Real.rpow_sub hlam]
    field_simp [(Real.rpow_pos_of_pos hlam _).ne',
      (Real.rpow_pos_of_pos (abs_pos.mpr hu1_ne) _).ne']] at hsc
  have hw_abs : |u₂ / (|u₁| ^ (1 / v₂) * lam ^ (gamma - 1 / v₂))| < δ_L := by
    rw [abs_div, abs_of_pos (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hu1_ne) _)
      (Real.rpow_pos_of_pos hlam _))]
    calc _ ≤ R / (K ^ (1 / v₂) * 1) := div_le_div₀ (le_trans (abs_nonneg _) hu2) hu2
          (by positivity) (mul_le_mul (Real.rpow_le_rpow hK.le hA (one_div_pos.mpr hF.v₂_pos).le)
            (Real.one_le_rpow hlam1 (sub_nonneg.mpr hgamma)) zero_le_one (by positivity))
      _ < δ_L := by simpa only [mul_one] using hK_lt
  rw [hF.L_axis_fst hv1_ne, ← hsc]
  rcases lt_or_gt_of_ne hu1_ne with h | h
  · rw [show (lam / |u₁|) * (u₁ / lam) = -1 by rw [abs_of_neg h]; field_simp [hlam.ne', h.ne],
      show L (-1, u₂ / (|u₁| ^ (1 / v₂) * lam ^ (gamma - 1 / v₂))) =
        L (1, -(u₂ / (|u₁| ^ (1 / v₂) * lam ^ (gamma - 1 / v₂)))) by
        simpa using hF.even_L (1, -(u₂ / (|u₁| ^ (1 / v₂) * lam ^ (gamma - 1 / v₂))))]
    exact hδL _ (by rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_neg,
      max_eq_right (abs_nonneg _)]; exact hw_abs)
  · rw [show (lam / |u₁|) * (u₁ / lam) = 1 by rw [abs_of_pos h]; field_simp [hlam.ne', h.ne]]
    exact hδL _ (by rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
      max_eq_right (abs_nonneg _)]; exact hw_abs)

private lemma exists_ndWeight_fst_approx {v₂ gamma M_W R η : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND 1 v₂ L f) (hgamma : 1 / v₂ ≤ gamma)
    (hW_bd : ∀ u ∈ piBox, |ndWeight 1 v₂ L f u| ≤ M_W) (hR : 1 ≤ R) (hη : 0 < η) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < Real.pi ∧ ∃ Λ₀ : ℝ, 2 ≤ Λ₀ ∧
      ∀ lam : ℝ, Λ₀ ≤ lam → ∀ u ∈ Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ
          Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi),
        |ndWeight 1 v₂ L f (u.1 / lam, u.2 / lam ^ gamma) -
          ndWeight 1 v₂ L f (u.1 / lam, 0)| ≤ (Set.Icc (-K) K).indicator (fun _ ↦ 2 * M_W) u.1 +
            (Set.Icc (-lam * Real.pi) (lam * Real.pi) \
              Set.Ioo (-lam * δ₁) (lam * δ₁)).indicator (fun _ ↦ 2 * M_W) u.1 +
            (Set.Icc (-R) R)ᶜ.indicator (fun _ ↦ 2 * M_W) u.2 + η := by
  have hgp : 0 < gamma := lt_of_lt_of_le (one_div_pos.mpr hF.v₂_pos) hgamma
  obtain ⟨_, M_L, _, _, hL_bd⟩ := hF.L_bounds; have hML_pos : 0 < max M_L 1 := by positivity
  obtain ⟨M_T0, hMT0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (by simpa only [piBox_def] using continuousOn_ndQuot hF)
  let M_T : ℝ := max M_T0 1; have hMT_pos : 0 < M_T := by positivity
  have h0_pi : (0, 0) ∈ piBox := mem_piBox_iff.mpr
    ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  rcases Metric.continuousWithinAt_iff.mp (continuousOn_ndQuot hF (0, 0) h0_pi)
      (η / (4 * max M_L 1)) (by positivity) with ⟨δ_T, hδT_pos, hδT⟩
  let δ₁ : ℝ := min (δ_T / 2) (Real.pi / 2)
  rcases Metric.continuousAt_iff.mp (hF.cont_L.continuousAt
      (isClosed_singleton.isOpen_compl.mem_nhds
        (by simp : ((1 : ℝ), (0 : ℝ)) ∈ ({(0, 0)}ᶜ : Set (ℝ × ℝ)))))
      (η / (2 * M_T)) (by positivity) with ⟨δ_L, hδL_pos, hδL⟩
  let K : ℝ := max 1 ((R / δ_L) ^ v₂ + 1)
  have hK_lt : R / K ^ (1 / v₂) < δ_L := (div_lt_iff₀ (by positivity : 0 < K ^ (1 / v₂))).mpr <| by
    have h2 := Real.rpow_lt_rpow (by positivity)
      (lt_of_lt_of_le (lt_add_one _) (le_max_right 1 ((R / δ_L) ^ v₂ + 1)))
      (one_div_pos.mpr hF.v₂_pos)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hF.v₂_pos.ne', Real.rpow_one] at h2
    exact ((div_lt_iff₀ hδL_pos).mp h2).trans_eq (mul_comm _ _)
  obtain ⟨Λ_r, hΛ_r⟩ := ((tendsto_const_nhds (x := R)).div_atTop
    (tendsto_rpow_atTop hgp)).eventually (eventually_lt_nhds hδT_pos) |>.exists_forall_of_atTop
  refine ⟨K, le_max_left _ _, δ₁, lt_min (half_pos hδT_pos) (half_pos Real.pi_pos),
    (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos), max 2 Λ_r, le_max_left _ _,
    fun lam hlam u hu ↦ ?_⟩
  have hlam1 : 1 ≤ lam := by linarith [(le_max_left 2 Λ_r).trans hlam]
  have hlp : 0 < lam := by linarith
  have hlg : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlp gamma
  let p : ℝ × ℝ := (u.1 / lam, u.2 / lam ^ gamma); let p₀ : ℝ × ℝ := (u.1 / lam, 0)
  have hp_pi : p ∈ piBox := mem_piBox_iff.mpr ⟨div_mem_Icc_pi hlp hu.1, div_mem_Icc_pi hlg hu.2⟩
  have hp₀_pi : p₀ ∈ piBox := mem_piBox_iff.mpr
    ⟨(mem_piBox_iff.mp hp_pi).1, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  have hdiff_bd : |ndWeight 1 v₂ L f p - ndWeight 1 v₂ L f p₀| ≤ 2 * M_W := by
    have := hW_bd _ hp_pi; have := hW_bd _ hp₀_pi
    linarith [abs_sub (ndWeight 1 v₂ L f p) (ndWeight 1 v₂ L f p₀)]
  have hnn : ∀ (s : Set ℝ) (t : ℝ), 0 ≤ s.indicator (fun _ ↦ 2 * M_W) t := fun _ _ ↦
    Set.indicator_nonneg (fun _ _ ↦ (abs_nonneg _).trans hdiff_bd) _
  by_cases hA : |u.1| ≤ K
  · have hm : u.1 ∈ Set.Icc (-K) K := abs_le.mp hA
    linarith [Set.indicator_of_mem hm (fun _ ↦ 2 * M_W),
      hnn (Set.Icc (-lam * Real.pi) (lam * Real.pi) \ Set.Ioo (-lam * δ₁) (lam * δ₁)) u.1,
      hnn (Set.Icc (-R) R)ᶜ u.2]
  · by_cases hB : lam * δ₁ ≤ |u.1|
    · have hm : u.1 ∈ Set.Icc (-lam * Real.pi) (lam * Real.pi) \
          Set.Ioo (-lam * δ₁) (lam * δ₁) :=
        ⟨hu.1, fun h ↦ by linarith [abs_lt.mpr ⟨by linarith [h.1], h.2⟩]⟩
      linarith [Set.indicator_of_mem hm (fun _ ↦ 2 * M_W),
        hnn (Set.Icc (-K) K) u.1, hnn (Set.Icc (-R) R)ᶜ u.2]
    · by_cases hC : R < |u.2|
      · have hm : u.2 ∈ (Set.Icc (-R) R)ᶜ := fun h ↦ by linarith [abs_le.mpr h]
        linarith [Set.indicator_of_mem hm (fun _ ↦ 2 * M_W), hnn (Set.Icc (-K) K) u.1,
          hnn (Set.Icc (-lam * Real.pi) (lam * Real.pi) \ Set.Ioo (-lam * δ₁) (lam * δ₁)) u.1]
      · push Not at hA hB hC
        have hu1_ne : u.1 ≠ 0 := fun h0 ↦ by
          rw [h0, abs_zero] at hA; linarith [le_max_left 1 ((R / δ_L) ^ v₂ + 1)]
        have hv1_ne : u.1 / lam ≠ 0 := div_ne_zero hu1_ne hlp.ne'
        have hp_ne : p ≠ (0, 0) := fun h ↦ hv1_ne (congrArg Prod.fst h)
        have hp₀_ne : p₀ ≠ (0, 0) := fun h ↦ hv1_ne (congrArg Prod.fst h)
        have hT_split : |ndWeight 1 v₂ L f p - ndWeight 1 v₂ L f p₀| ≤
            |L p| * (|ndQuot 1 v₂ L f p - 1| + |ndQuot 1 v₂ L f p₀ - 1|) +
            |ndQuot 1 v₂ L f p₀| * |L p - L p₀| := by
          simp only [ndWeight_def, hp_ne, hp₀_ne, ↓reduceIte]
          rw [show L p * ndQuot 1 v₂ L f p - L p₀ * ndQuot 1 v₂ L f p₀ =
              L p * ((ndQuot 1 v₂ L f p - 1) - (ndQuot 1 v₂ L f p₀ - 1)) +
              (L p - L p₀) * ndQuot 1 v₂ L f p₀ by ring]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
          · rw [abs_mul, mul_comm]
        have h1_lt : |u.1 / lam| < δ_T := by
          rw [abs_div, abs_of_pos hlp, div_lt_iff₀ hlp]
          exact hB.trans_le ((mul_le_mul_of_nonneg_left
            ((min_le_left _ _).trans (half_lt_self hδT_pos).le) hlp.le).trans_eq (mul_comm _ _))
        have h2_lt : |u.2 / lam ^ gamma| < δ_T := by
          rw [abs_div, abs_of_pos hlg, div_lt_iff₀ hlg]
          exact hC.trans_lt ((div_mul_cancel₀ R hlg.ne').symm.trans_lt
            (mul_lt_mul_of_pos_right (hΛ_r lam ((le_max_right 2 Λ_r).trans hlam)) hlg))
        have hTq1 : |ndQuot 1 v₂ L f p - 1| < η / (4 * max M_L 1) := by
          simpa [Real.dist_eq, ndQuot_zero] using hδT hp_pi (by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
            exact max_lt h1_lt h2_lt)
        have hTq2 : |ndQuot 1 v₂ L f p₀ - 1| < η / (4 * max M_L 1) := by
          simpa [Real.dist_eq, ndQuot_zero] using hδT hp₀_pi (by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_zero]
            exact max_lt h1_lt hδT_pos)
        have hLp : |L p| ≤ max M_L 1 := by
          rw [abs_of_pos (hF.pos_L _ hp_ne)]
          exact (hL_bd _ hp_ne).2.trans (le_max_left _ _)
        have hpart1 : |L p| * (|ndQuot 1 v₂ L f p - 1| + |ndQuot 1 v₂ L f p₀ - 1|) ≤ η / 2 :=
          (mul_le_mul hLp (add_lt_add hTq1 hTq2).le (by positivity) hML_pos.le).trans_eq
            (by field_simp [hML_pos.ne']; ring)
        have hpart2 : |ndQuot 1 v₂ L f p₀| * |L p - L p₀| ≤ η / 2 :=
          (mul_le_mul ((hMT0 _ (by simpa only [piBox_def] using hp₀_pi)).trans (le_max_left _ _))
            (abs_L_sub_fst_lt hF hgamma (by positivity) hlam1 hA.le hu1_ne hC hK_lt
              (fun q hq ↦ by simpa [Real.dist_eq] using hδL hq)).le
            (abs_nonneg _) hMT_pos.le).trans_eq (by field_simp [hMT_pos.ne']; rfl)
        linarith [hnn (Set.Icc (-K) K) u.1,
          hnn (Set.Icc (-lam * Real.pi) (lam * Real.pi) \ Set.Ioo (-lam * δ₁) (lam * δ₁)) u.1,
          hnn (Set.Icc (-R) R)ᶜ u.2]

private lemma rescale_piBox_abs_fst_mul {lam gamma : ℝ} (hlam : 0 < lam) (z : PosQuad)
    (W : ℝ × ℝ → ℝ) :
    (lam ^ gamma * Real.log lam)⁻¹ * ∫ u in piBox,
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * (|u.1| * |W u|) =
      (Real.log lam)⁻¹ * ∫ u in Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ
          Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi),
        ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u.1 / lam)‖ ^ 2 *
          ‖((lam ^ gamma : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat (u.2 / lam ^ gamma)‖ ^ 2 *
          (|u.1| * |W (u.1 / lam, u.2 / lam ^ gamma)|) := by
  have hlhs : ∫ u in piBox, ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
        ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * (|u.1| * |W u|) =
      lam ^ gamma * ∫ u in Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ
          Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi),
        ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u.1 / lam)‖ ^ 2 *
          ‖((lam ^ gamma : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat (u.2 / lam ^ gamma)‖ ^ 2 *
          (|u.1| * |W (u.1 / lam, u.2 / lam ^ gamma)|) := by
    rw [show ∫ u in piBox, ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * (|u.1| * |W u|) =
        ∫ u in piBox, ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ *
          ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ * ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ * |(|u.1| * |W u|)| from
      setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun _ _ ↦ by
        rw [abs_mul, abs_abs, abs_abs]; ring,
      integral_piBox_dirichlet_rescale (g := fun u : ℝ × ℝ ↦ |u.1| * |W u|) hlam z z,
      mul_comm lam (lam ^ gamma), mul_assoc, ← integral_const_mul]
    congr 1; refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ ?_
    rw [abs_mul, abs_abs, abs_abs, abs_div, abs_of_pos hlam]; field_simp [hlam.ne']
  rw [hlhs]; field_simp [(Real.rpow_pos_of_pos hlam gamma).ne']

private lemma eventually_nonneg_div_rpow_log {gamma : ℝ} (g : ℝ × ℝ → ℝ) (hg : ∀ u, 0 ≤ g u)
    (z : PosQuad) :
    ∀ᶠ lam : ℝ in atTop, 0 ≤ (lam ^ gamma * Real.log lam)⁻¹ * ∫ u in piBox,
      ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
        ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * g u := by
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with lam hlam
  have hlog : 1 < Real.log lam := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlam
  exact mul_nonneg (inv_nonneg.mpr (mul_pos (Real.rpow_pos_of_pos (lt_trans (Real.exp_pos 1) hlam)
    _) (by linarith)).le) (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦
    mul_nonneg (by positivity) (hg u))

private lemma ndLogMaj_bound (M_W C₁ C₂ M_I₂ K R δ₁ lam gamma η : ℝ)
    (hMW : 0 ≤ M_W) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hMI : ∫ t : ℝ, (1 + t ^ 2)⁻¹ ≤ M_I₂)
    (hK : 0 ≤ K) (hδ₁ : 0 < δ₁) (hδ₁_lt : δ₁ < Real.pi) (hlam1 : 1 ≤ lam) (hη : 0 ≤ η)
    (hlog_pos : 0 < Real.log lam) (hlog3 : (Real.log lam)⁻¹ * Real.log (1 + Real.pi ^ 2) + 2 ≤ 3)
    {F : ℝ × ℝ → ℝ} (hF_meas : AEStronglyMeasurable F (volume.restrict
      (Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ
        Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi)))) (hF_nn : ∀ u, 0 ≤ F u)
    (hF_bd : ∀ u ∈ Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ
        Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi),
      F u ≤ (C₁ * (1 + u.1 ^ 2)⁻¹) * (C₂ * (1 + u.2 ^ 2)⁻¹) *
        (|u.1| * ((Set.Icc (-K) K).indicator (fun _ ↦ 2 * M_W) u.1 +
          (Set.Icc (-lam * Real.pi) (lam * Real.pi) \
            Set.Ioo (-lam * δ₁) (lam * δ₁)).indicator (fun _ ↦ 2 * M_W) u.1 +
          (Set.Icc (-R) R)ᶜ.indicator (fun _ ↦ 2 * M_W) u.2 + η))) :
    (Real.log lam)⁻¹ * ∫ u in Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ
        Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi), F u ≤
      (Real.log lam)⁻¹ * (C₁ * C₂ * (2 * M_W * Real.log (1 + K ^ 2) +
        2 * M_W * Real.log ((1 + Real.pi ^ 2) / δ₁ ^ 2)) * M_I₂) +
      3 * (C₁ * C₂ * η * M_I₂) + 3 * (C₁ * C₂ * (2 * M_W)) *
        ∫ s : ℝ, (Set.Icc (-R) R)ᶜ.indicator (fun t ↦ (1 + t ^ 2)⁻¹) s := by
  have hlp : 0 < lam := by linarith
  have hMI_nn : 0 ≤ M_I₂ := (integral_nonneg fun _ ↦ by positivity).trans hMI
  let I₁ := Set.Icc (-lam * Real.pi) (lam * Real.pi)
  let I₂ := Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi)
  let φ₁ : ℝ → ℝ := fun t ↦ |t| * (1 + t ^ 2)⁻¹; let φ₂ : ℝ → ℝ := fun t ↦ (1 + t ^ 2)⁻¹
  let A₁ := (Set.Icc (-K) K).indicator (fun _ ↦ 2 * M_W)
  let D : Set ℝ := I₁ \ Set.Ioo (-lam * δ₁) (lam * δ₁)
  let A₂ := D.indicator (fun _ ↦ 2 * M_W); let A₃ := (Set.Icc (-R) R)ᶜ.indicator (fun _ ↦ 2 * M_W)
  let X₁ : ℝ → ℝ := fun t ↦ A₁ t + A₂ t + η
  let maj : ℝ × ℝ → ℝ :=
    fun u ↦ (C₁ * C₂) * ((X₁ u.1 * φ₁ u.1) * φ₂ u.2 + φ₁ u.1 * (A₃ u.2 * φ₂ u.2))
  have hφ₁_int : IntegrableOn φ₁ I₁ volume :=
    cont_abs_mul_inv_one_add_sq.continuousOn.integrableOn_Icc
  have hφ₂_int : IntegrableOn φ₂ I₂ volume := cont_inv_one_add_sq.continuousOn.integrableOn_Icc
  have hind : ∀ {s I : Set ℝ} {φ : ℝ → ℝ}, MeasurableSet s → IntegrableOn φ I volume →
      IntegrableOn (fun t ↦ s.indicator (fun _ ↦ 2 * M_W) t * φ t) I volume := fun hs hφ ↦
    hφ.bdd_mul (measurable_const.indicator hs).aestronglyMeasurable
      (.of_forall fun t ↦ indicator_norm_le_self (fun _ ↦ by positivity) t)
  have hA₁_int : IntegrableOn (fun t ↦ A₁ t * φ₁ t) I₁ volume := hind measurableSet_Icc hφ₁_int
  have hA₂_int : IntegrableOn (fun t ↦ A₂ t * φ₁ t) I₁ volume :=
    hind (measurableSet_Icc.diff measurableSet_Ioo) hφ₁_int
  have hX₁_int : IntegrableOn (fun t ↦ X₁ t * φ₁ t) I₁ volume := by
    rw [show (fun t ↦ X₁ t * φ₁ t) = fun t ↦ (A₁ t * φ₁ t + A₂ t * φ₁ t) + η * φ₁ t by
      ext t; dsimp only [X₁]; ring]; exact (hA₁_int.add hA₂_int).add (hφ₁_int.const_mul η)
  have hprod : ∀ {f₁ f₂ : ℝ → ℝ}, IntegrableOn f₁ I₁ volume → IntegrableOn f₂ I₂ volume →
      IntegrableOn (fun u : ℝ × ℝ ↦ f₁ u.1 * f₂ u.2) (I₁ ×ˢ I₂) volume := fun h₁ h₂ ↦ by
    rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict]; exact h₁.mul_prod h₂
  have ht1 := hprod hX₁_int hφ₂_int
  have ht2 := hprod hφ₁_int (hind (s := (Set.Icc (-R) R)ᶜ) measurableSet_Icc.compl hφ₂_int)
  have hmaj_int : IntegrableOn maj (I₁ ×ˢ I₂) volume := (ht1.add ht2).const_mul _
  have hmaj_pt : ∀ u ∈ I₁ ×ˢ I₂, F u ≤ maj u := fun u hu ↦
    (hF_bd u hu).trans_eq (by dsimp only [maj, X₁, φ₁, φ₂]; ring)
  have hmono := setIntegral_mono_on (hmaj_int.mono' hF_meas (ae_restrict_mem
    (measurableSet_Icc.prod measurableSet_Icc) |>.mono fun u hu ↦ by
      rw [Real.norm_of_nonneg (hF_nn u)]; exact hmaj_pt u hu)) hmaj_int
    (measurableSet_Icc.prod measurableSet_Icc) hmaj_pt
  let J₁ := ∫ t in I₁, φ₁ t; let J_X := ∫ t in I₁, X₁ t * φ₁ t
  let J₂ := ∫ s in I₂, φ₂ s; let J₃ := ∫ s in I₂, A₃ s * φ₂ s
  have hI₂_le : J₂ ≤ M_I₂ := (setIntegral_le_integral integrable_inv_one_add_sq
    (.of_forall fun _ ↦ by positivity)).trans hMI
  have hlog_bd : (Real.log lam)⁻¹ * J₁ ≤ 3 := by
    have hI1 : J₁ = Real.log (1 + (lam * Real.pi) ^ 2) := by
      simpa [J₁, I₁, neg_mul] using integral_Icc_abs_mul_one_add_sq_inv
        (mul_nonneg hlp.le Real.pi_pos.le)
    have hle : J₁ ≤ Real.log (1 + Real.pi ^ 2) + 2 * Real.log lam := by
      rw [hI1]; exact (Real.log_le_log (by positivity) (show 1 + (lam * Real.pi) ^ 2 ≤
        (1 + Real.pi ^ 2) * lam ^ 2 by
          rw [mul_pow]; nlinarith [one_le_pow₀ (n := 2) hlam1, sq_nonneg Real.pi])).trans_eq (by
        rw [Real.log_mul (by positivity) (pow_ne_zero 2 hlp.ne'), Real.log_pow]; norm_num)
    exact ((mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hlog_pos.le)).trans_eq (by
      rw [mul_add, mul_left_comm, inv_mul_cancel₀ hlog_pos.ne', mul_one])).trans hlog3
  have hind_le : ∀ {s : Set ℝ}, MeasurableSet s → IntegrableOn φ₁ s volume →
      ∫ t in I₁, s.indicator (fun _ ↦ 2 * M_W) t * φ₁ t ≤ 2 * M_W * ∫ t in s, φ₁ t := by
    intro s hs hφs; rw [show (fun t ↦ s.indicator (fun _ ↦ 2 * M_W) t * φ₁ t) =
      s.indicator (fun t ↦ (2 * M_W) * φ₁ t) by ext t; by_cases ht : t ∈ s <;> simp [ht]]
    exact (setIntegral_le_integral (IntegrableOn.integrable_indicator (hφs.const_mul _) hs)
      (.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _)).trans_eq
      (by rw [integral_indicator hs, integral_const_mul])
  have hA1_le : ∫ t in I₁, A₁ t * φ₁ t ≤ 2 * M_W * Real.log (1 + K ^ 2) :=
    (hind_le measurableSet_Icc cont_abs_mul_inv_one_add_sq.continuousOn.integrableOn_Icc).trans_eq
      (by rw [integral_Icc_abs_mul_one_add_sq_inv hK])
  have hA2_le : ∫ t in I₁, A₂ t * φ₁ t ≤ 2 * M_W * Real.log ((1 + Real.pi ^ 2) / δ₁ ^ 2) := by
    have hD_val : ∫ t in D, φ₁ t =
        Real.log ((1 + (lam * Real.pi) ^ 2) / (1 + (lam * δ₁) ^ 2)) := by
      rw [show D = Set.Icc (-(lam * Real.pi)) (lam * Real.pi) \
        Set.Ioo (-(lam * δ₁)) (lam * δ₁) by simp only [D, I₁, neg_mul]]
      exact integral_Icc_diff_Ioo_abs_mul_one_add_sq_inv (mul_nonneg hlp.le hδ₁.le)
        (mul_le_mul_of_nonneg_left hδ₁_lt.le hlp.le)
    have hlog_dom : Real.log ((1 + (lam * Real.pi) ^ 2) / (1 + (lam * δ₁) ^ 2)) ≤
        Real.log ((1 + Real.pi ^ 2) / δ₁ ^ 2) := Real.log_le_log (by positivity) <| by
      calc _ ≤ (lam ^ 2 * (1 + Real.pi ^ 2)) / (lam ^ 2 * δ₁ ^ 2) := div_le_div₀ (by positivity)
            (by rw [mul_pow]; nlinarith [one_le_pow₀ (n := 2) hlam1, sq_nonneg Real.pi])
            (by positivity) (le_add_of_nonneg_of_le zero_le_one (by rw [mul_pow]))
        _ = _ := by field_simp [hlp.ne']
    exact (hind_le (measurableSet_Icc.diff measurableSet_Ioo)
      (cont_abs_mul_inv_one_add_sq.continuousOn.integrableOn_Icc.mono_set
        Set.sdiff_subset)).trans (by
      rw [hD_val]; exact mul_le_mul_of_nonneg_left hlog_dom (by positivity))
  have hA3_le : J₃ ≤ 2 * M_W *
      ∫ s : ℝ, (Set.Icc (-R) R)ᶜ.indicator (fun t ↦ (1 + t ^ 2)⁻¹) s := by
    change ∫ s in I₂, A₃ s * φ₂ s ≤ _
    rw [show (fun s ↦ A₃ s * φ₂ s) = fun s ↦ (2 * M_W) * (Set.Icc (-R) R)ᶜ.indicator
      (fun t ↦ (1 + t ^ 2)⁻¹) s by ext s; by_cases hs : s ∈ (Set.Icc (-R) R)ᶜ <;> simp [A₃, φ₂, hs],
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_inv_one_add_sq.mono'
      (cont_inv_one_add_sq.measurable.indicator measurableSet_Icc.compl).aestronglyMeasurable
      (.of_forall fun s ↦ indicator_norm_le_self (fun _ ↦ by positivity) s))
      (.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _)) (by positivity)
  have hX1_eq : J_X = (∫ t in I₁, A₁ t * φ₁ t) + (∫ t in I₁, A₂ t * φ₁ t) + η * J₁ := calc
    J_X = ∫ t in I₁, (A₁ t * φ₁ t + A₂ t * φ₁ t) + η * φ₁ t :=
        setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by dsimp only [X₁]; ring
    _ = (∫ t in I₁, A₁ t * φ₁ t + A₂ t * φ₁ t) + ∫ t in I₁, η * φ₁ t :=
        integral_add (hA₁_int.add hA₂_int) (hφ₁_int.const_mul η)
    _ = _ := by rw [integral_add hA₁_int hA₂_int, integral_const_mul]
  have hmaj_val : (Real.log lam)⁻¹ * ∫ u in I₁ ×ˢ I₂, maj u = (C₁ * C₂) *
      (((Real.log lam)⁻¹ * J_X) * J₂ + ((Real.log lam)⁻¹ * J₁) * J₃) := by
    rw [show ∫ u in I₁ ×ˢ I₂, maj u = (C₁ * C₂) * (J_X * J₂ + J₁ * J₃) by
      dsimp only [maj, J_X, J₂, J₁, J₃]; rw [integral_const_mul, integral_add ht1 ht2,
        Measure.volume_eq_prod, ← setIntegral_prod_mul, ← setIntegral_prod_mul]]; ring
  have hJX_bd : (Real.log lam)⁻¹ * J_X ≤ (Real.log lam)⁻¹ * (2 * M_W * Real.log (1 + K ^ 2) +
      2 * M_W * Real.log ((1 + Real.pi ^ 2) / δ₁ ^ 2)) + 3 * η := by
    rw [hX1_eq, mul_add, mul_left_comm _ η]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hA1_le hA2_le)
      (inv_nonneg.mpr hlog_pos.le)) ((mul_le_mul_of_nonneg_left hlog_bd hη).trans_eq (mul_comm _ _))
  have hlogK : 0 ≤ Real.log (1 + K ^ 2) := Real.log_nonneg (by nlinarith)
  have hlogD : 0 ≤ Real.log ((1 + Real.pi ^ 2) / δ₁ ^ 2) := Real.log_nonneg (by
    rw [le_div_iff₀ (sq_pos_of_pos hδ₁), one_mul]; nlinarith [hδ₁_lt])
  calc _ ≤ (Real.log lam)⁻¹ * ∫ u in I₁ ×ˢ I₂, maj u :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hlog_pos.le)
    _ = _ := hmaj_val
    _ ≤ (C₁ * C₂) * (((Real.log lam)⁻¹ * (2 * M_W * Real.log (1 + K ^ 2) +
          2 * M_W * Real.log ((1 + Real.pi ^ 2) / δ₁ ^ 2)) + 3 * η) * M_I₂ +
        3 * (2 * M_W * ∫ s : ℝ, (Set.Icc (-R) R)ᶜ.indicator (fun t ↦ (1 + t ^ 2)⁻¹) s)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul hJX_bd hI₂_le (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity)
            (by positivity))
          (mul_le_mul hlog_bd hA3_le (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
            mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _) (by positivity))
            (by positivity))) (by positivity)
    _ = _ := by ring

/-- Shared horizontal-axis logarithmic remainder decay when $\upsilon_1 = 1$ and
$1 / \upsilon_2 \le \gamma$. -/
theorem tendsto_nd_remainder_sub_fst_eq_one_div_log {v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND 1 v₂ L f) (hgamma : 1 / v₂ ≤ gamma) (z : PosQuad) :
    Tendsto (fun lam : ℝ ↦ (lam ^ gamma * Real.log lam)⁻¹ * ∫ u in piBox,
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 *
          (|u.1| * |ndWeight 1 v₂ L f u - ndWeight 1 v₂ L f (u.1, 0)|))
      atTop (𝓝 0) := by
  have hgp : 0 < gamma := lt_of_lt_of_le (one_div_pos.mpr hF.v₂_pos) hgamma
  obtain ⟨M_W, hMW, hW_bd⟩ := ndWeight_bdd hF
  obtain ⟨C₁, hC₁, hb₁⟩ := norm_pair_dirichlet_le z.2.1 z.2.1
  obtain ⟨C₂, hC₂, hb₂⟩ := norm_pair_dirichlet_le z.2.2 z.2.2
  obtain ⟨M_I₂, hMI_le, hMI_pos⟩ : ∃ M : ℝ, (∫ t : ℝ, (1 + t ^ 2)⁻¹) ≤ M ∧ 0 < M :=
    ⟨max (∫ t : ℝ, (1 + t ^ 2)⁻¹) 1, le_max_left _ _, by positivity⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := ε / (16 * C₁ * C₂ * M_I₂)
  obtain ⟨R, hR1, hR_tail⟩ := exists_tail_inv_one_add_sq_lt
    (by positivity : 0 < ε / (16 * C₁ * C₂ * (2 * M_W) * 3))
  obtain ⟨K, _, δ₁, hδ₁_pos, hδ₁_lt, Λ₀, hΛ₀2, happrox⟩ :=
    exists_ndWeight_fst_approx hF hgamma hW_bd hR1 (by positivity : 0 < η)
  let L₁ := max 1 (max (2 / z.1.1) (2 / z.1.1))
  let L₂ := (max 1 (max (2 / z.1.2) (2 / z.1.2))) ^ gamma⁻¹
  let C_log := C₁ * C₂ * (2 * M_W * Real.log (1 + K ^ 2) +
    2 * M_W * Real.log ((1 + Real.pi ^ 2) / δ₁ ^ 2)) * M_I₂
  have ht_log3 : Tendsto (fun lam ↦ (Real.log lam)⁻¹ * Real.log (1 + Real.pi ^ 2) + 2)
      atTop (𝓝 2) := by
    simpa using ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).mul_const
      (Real.log (1 + Real.pi ^ 2))).add (tendsto_const_nhds (x := (2 : ℝ)))
  have ht_c : Tendsto (fun lam : ℝ ↦ (Real.log lam)⁻¹ * C_log) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).mul_const C_log
  obtain ⟨lam₀, hlam₀⟩ := ((eventually_ge_atTop (max Λ₀ (max L₁ L₂))).and
    ((ht_log3.eventually (eventually_lt_nhds (by norm_num : (2 : ℝ) < 3))).and
      (ht_c.eventually (eventually_lt_nhds (by linarith : 0 < ε / 2))))).exists_forall_of_atTop
  refine ⟨lam₀, fun lam hlam ↦ ?_⟩
  rcases hlam₀ lam hlam with ⟨hlam_ge, h_log3, h_c⟩
  have hlamΛ₀ : Λ₀ ≤ lam := (le_max_left _ _).trans hlam_ge
  have hlam1 : 1 ≤ lam := by linarith [hΛ₀2.trans hlamΛ₀]
  have hlp : 0 < lam := by linarith
  have hlg : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlp gamma
  have hlog_pos : 0 < Real.log lam := Real.log_pos (by linarith [hΛ₀2.trans hlamΛ₀])
  have hL1 : L₁ ≤ lam ^ (1 : ℝ) := by
    rw [Real.rpow_one]; exact (le_max_left L₁ L₂).trans ((le_max_right Λ₀ _).trans hlam_ge)
  have hL2 : max 1 (max (2 / z.1.2) (2 / z.1.2)) ≤ lam ^ gamma := by
    rw [show max 1 (max (2 / z.1.2) (2 / z.1.2)) = L₂ ^ gamma by
      dsimp only [L₂]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hgp.ne', Real.rpow_one]]
    exact Real.rpow_le_rpow (by positivity)
      ((le_max_right L₁ L₂).trans ((le_max_right Λ₀ _).trans hlam_ge)) hgp.le
  let F : ℝ × ℝ → ℝ := fun u ↦ ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u.1 / lam)‖ ^ 2 *
    ‖((lam ^ gamma : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat (u.2 / lam ^ gamma)‖ ^ 2 *
    (|u.1| * |ndWeight 1 v₂ L f (u.1 / lam, u.2 / lam ^ gamma) - ndWeight 1 v₂ L f (u.1 / lam, 0)|)
  have hF_meas : AEStronglyMeasurable F (volume.restrict
      (Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ
        Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi))) :=
    ((show Continuous fun u : ℝ × ℝ ↦
        ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u.1 / lam)‖ ^ 2 by
      simp only [dirichletSum_def]; fun_prop).mul (show Continuous fun u : ℝ × ℝ ↦
        ‖((lam ^ gamma : ℝ) : ℂ)⁻¹ *
          dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat (u.2 / lam ^ gamma)‖ ^ 2 by
      simp only [dirichletSum_def]; fun_prop)).aestronglyMeasurable.mul
      ((continuous_abs.comp continuous_fst).aestronglyMeasurable.mul
        (continuous_abs.comp_aestronglyMeasurable ((aestronglyMeasurable_ndWeight_rescaled
          hF hlp hlg).sub (aestronglyMeasurable_ndWeight_fst_rescaled hF (s₂ := lam ^ gamma) hlp))))
  have hF_bd := ndLogMaj_bound M_W C₁ C₂ M_I₂ K R δ₁ lam gamma η hMW.le hC₁.le hC₂.le
    hMI_le (by positivity) hδ₁_pos hδ₁_lt hlam1 (by positivity) hlog_pos h_log3.le hF_meas
    (fun _ ↦ by positivity) (fun u hu ↦ mul_le_mul (mul_le_mul
      (by
        simpa [Real.rpow_one, sq] using hb₁ zero_lt_one hL1
          (by rw [Real.rpow_one, abs_le]; exact ⟨by linarith [hu.1.1], hu.1.2⟩))
      (by simpa [sq] using hb₂ hgp hL2 (abs_le.mpr ⟨by linarith [hu.2.1], hu.2.2⟩))
      (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left (happrox lam hlamΛ₀ u hu) (abs_nonneg _))
      (by positivity) (by positivity))
  have hη_eq : 3 * (C₁ * C₂ * η * M_I₂) = 3 * ε / 16 := by
    dsimp only [η]; field_simp [hC₁.ne', hC₂.ne', hMI_pos.ne']
  have hR_bd : 3 * (C₁ * C₂ * (2 * M_W)) *
      ∫ s : ℝ, (Set.Icc (-R) R)ᶜ.indicator (fun t ↦ (1 + t ^ 2)⁻¹) s < ε / 16 :=
    (mul_lt_mul_of_pos_left hR_tail (by positivity)).trans_eq
      (by field_simp [hC₁.ne', hC₂.ne', hMW.ne'])
  have hnn : 0 ≤ (lam ^ gamma * Real.log lam)⁻¹ * ∫ u in piBox,
      ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
        ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 *
        (|u.1| * |ndWeight 1 v₂ L f u - ndWeight 1 v₂ L f (u.1, 0)|) :=
    mul_nonneg (inv_nonneg.mpr (mul_pos hlg hlog_pos).le)
      (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun _ _ ↦ by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn,
    rescale_piBox_abs_fst_mul hlp z (fun u ↦ ndWeight 1 v₂ L f u - ndWeight 1 v₂ L f (u.1, 0))]
  change (Real.log lam)⁻¹ * ∫ u in _, F u < ε; linarith

/-! ### 2. Shared Helpers and Upper/Lower Regimes for $\upsilon_1 = 1$ -/

private lemma ite_of_pos {P : Prop} {d : Decidable P} {α : Type*} (h : P) (a b : α) :
    (@ite α P d a b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_of_neg {P : Prop} {d : Decidable P} {α : Type*} (h : ¬P) (a b : α) :
    (@ite α P d a b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma ite_ge_ndGamma0 {α : Type*} {v₂ gamma : ℝ} (h : ndGamma0 1 v₂ ≤ gamma) (a b : α) :
    (if gamma = ndGamma0 1 v₂ then a else if ndGamma0 1 v₂ < gamma then a else b) = a := by
  split_ifs with h1 h2 <;> [rfl; rfl; exact absurd h (not_le.mpr ((not_lt.mp h2).lt_of_ne h1))]

private lemma rpow_neg_two_zpow {a : ℝ} (ha : 0 ≤ a) (p : ℝ) :
    (a ^ p) ^ (-2 : ℤ) = a ^ (-2 * p) := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul ha, Int.cast_neg, Int.cast_ofNat]; ring_nf

private lemma not_ndEff_cond {v₂ gamma : ℝ} (hv₂ : v₂ ≠ 1) (hlt : gamma < ndGamma0 1 v₂) :
    ¬ (ndGamma0 1 v₂ ≤ gamma ∧ (1 : ℝ) = 1 ∨ gamma ≤ ndGamma0 1 v₂ ∧ v₂ = 1) := by
  rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact hlt.not_ge h1; exact hv₂ h2]

private lemma integral_piBox_dirichlet_sq_const_mul (lam gamma c : ℝ) (z : PosQuad)
    (g : ℝ × ℝ → ℝ) :
    ∫ u in piBox, ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
        ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * (c * g u) =
      c * ∫ u in piBox, ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
        ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * g u := by
  rw [← integral_const_mul]
  exact setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun _ _ ↦ by ring

private lemma ndWeight_swap (v₁ v₂ : ℝ) (L f : ℝ × ℝ → ℝ) (a b : ℝ) :
    ndWeight v₂ v₁ (fun x ↦ L x.swap) (fun x ↦ f x.swap) (a, b) = ndWeight v₁ v₂ L f (b, a) := by
  by_cases h0 : (a, b) = (0, 0)
  · have h0' : (b, a) = (0, 0) := Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0)
    simp [ndWeight_def, h0, h0']
  · have h0' : (b, a) ≠ (0, 0) := fun h ↦ h0 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    simp [ndWeight_def, ndQuot_def, h0, h0', anisoRadial_apply, add_comm]

private lemma integral_piBox_dirichlet_sq_swap {v₁ v₂ lam gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hlam : 0 < lam) (hgamma : 0 < gamma) (z : PosQuad) :
    ∫ u in piBox, ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
        ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 *
        (|u.2| ^ v₂ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (0, u.2)|) =
      ∫ u in piBox, ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.1‖ ^ 2 *
        ‖dirichletSum ⌊(lam ^ gamma) ^ gamma⁻¹ * z.1.1⌋.toNat u.2‖ ^ 2 *
        (|u.1| ^ v₂ * |ndWeight v₂ v₁ (fun x ↦ L x.swap) (fun x ↦ f x.swap) u -
          ndWeight v₂ v₁ (fun x ↦ L x.swap) (fun x ↦ f x.swap) (u.1, 0)|) := by
  have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    simpa [Measure.volume_eq_prod] using
      Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have hint := hmp.setIntegral_preimage_emb
    (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding (fun u : ℝ × ℝ ↦
      ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.1‖ ^ 2 *
        ‖dirichletSum ⌊(lam ^ gamma) ^ gamma⁻¹ * z.1.1⌋.toNat u.2‖ ^ 2 *
        (|u.1| ^ v₂ * |ndWeight v₂ v₁ (fun x ↦ L x.swap) (fun x ↦ f x.swap) u -
          ndWeight v₂ v₁ (fun x ↦ L x.swap) (fun x ↦ f x.swap) (u.1, 0)|)) piBox
  rw [show (Prod.swap : ℝ × ℝ → ℝ × ℝ) ⁻¹' piBox = piBox by
    ext u; simp only [Set.mem_preimage, mem_piBox_iff, Prod.fst_swap, Prod.snd_swap, and_comm]]
    at hint
  rw [← hint]; refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ ?_
  rw [show (lam ^ gamma) ^ gamma⁻¹ = lam by
    rw [← Real.rpow_mul hlam.le, mul_inv_cancel₀ hgamma.ne', Real.rpow_one]]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [show u.swap = (u.2, u.1) from rfl, ndWeight_swap v₁ v₂ L f u.2 u.1,
    ndWeight_swap v₁ v₂ L f u.2 0, show (u.1, u.2) = u from rfl]; ring

private lemma ndEffNorm_fst_eq_one_of_ge {v₂ gamma : ℝ} (hge : ndGamma0 1 v₂ ≤ gamma) (lam : ℝ) :
    ndEffNorm 1 v₂ gamma lam = lam ^ (gamma / 2) * Real.sqrt (max (Real.log lam) 1) := by
  rw [ndEffNorm_def, ndNorm_def, ndH_of_ge hge, ndHp1_eq_zero_of_one_le le_rfl, zero_add,
    ite_of_pos (Or.inl ⟨hge, rfl⟩)]
  by_cases hc : v₂ = 1 ∧ gamma ≤ ndGamma0 1 v₂
  · rw [ite_of_pos hc, show gamma = 1 from le_antisymm (by simpa [hc.1, ndGamma0_def] using hc.2)
      (by simpa [hc.1, ndGamma0_def] using hge), Real.sqrt_one, one_mul]
  · rw [ite_of_neg hc, one_mul]

private lemma tendsto_log_mul_rpow_neg {p a c : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hc : 0 < c) :
    Tendsto (fun lam : ℝ ↦ Real.log (lam ^ p * a + 2) * lam ^ (-c)) atTop (𝓝 0) := by
  have ht := ((tendsto_rpow_neg_atTop hc).const_mul (Real.log (a + 2))).add
    ((tendsto_rpow_neg_atTop (half_pos hc)).const_mul (2 * p / c))
  simp only [mul_zero, add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (eventually_ge_atTop (1 : ℝ) |>.mono fun lam hlam1 ↦ mul_nonneg
      (Real.log_nonneg (by nlinarith [Real.one_le_rpow hlam1 hp.le]))
      (Real.rpow_nonneg (by linarith : 0 ≤ lam) _)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam1
  have hlp : 0 < lam := by linarith
  have hp1 : 1 ≤ lam ^ p := Real.one_le_rpow hlam1 hp.le
  have hlog1 : Real.log (lam ^ p * a + 2) ≤ Real.log (a + 2) + p * Real.log lam :=
    (Real.log_le_log (by positivity) (show lam ^ p * a + 2 ≤ (a + 2) * lam ^ p by
      nlinarith)).trans_eq (by rw [Real.log_mul (by positivity)
      (Real.rpow_pos_of_pos hlp p).ne', Real.log_rpow hlp])
  have hlog2 : Real.log lam ≤ (2 / c) * lam ^ (c / 2) := by
    have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlp (c / 2))
    rw [Real.log_rpow hlp] at hle
    exact (show Real.log lam = (2 / c) * ((c / 2) * Real.log lam) by field_simp [hc.ne']).trans_le
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  calc Real.log (lam ^ p * a + 2) * lam ^ (-c)
      ≤ (Real.log (a + 2) + p * ((2 / c) * lam ^ (c / 2))) * lam ^ (-c) :=
        mul_le_mul_of_nonneg_right (hlog1.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hlog2 hp.le))) (Real.rpow_nonneg hlp.le _)
    _ = Real.log (a + 2) * lam ^ (-c) + (2 * p / c) * lam ^ (-(c / 2)) := by
        rw [show lam ^ (-(c / 2)) = lam ^ (c / 2) * lam ^ (-c) by
          rw [← Real.rpow_add hlp]; congr 1; ring]; ring

private lemma tendsto_nd_remainder_fst_abs_log_div_rpow {gamma c M_W : ℝ} (hgamma : 0 < gamma)
    (hc : 0 < c) (hMW : 0 ≤ M_W) (z : PosQuad) :
    Tendsto (fun lam : ℝ ↦ lam ^ (-c) * (lam ^ gamma)⁻¹ * ∫ u in piBox,
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * (M_W * |u.1| ^ (1 : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hb⟩ := integral_piBox_dirichlet_sq_mul_abs_fst_le z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_log_mul_rpow_neg one_pos z.2.1.le hc).const_mul (M_W * C))
    (eventually_gt_atTop (0 : ℝ) |>.mono fun _ _ ↦ mul_nonneg (by positivity)
      (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun _ _ ↦ by positivity)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  simp_rw [Real.rpow_one]
  rw [integral_piBox_dirichlet_sq_const_mul lam gamma M_W z (fun u ↦ |u.1|)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb hlam hgamma) hMW)
    (by positivity)).trans_eq (by field_simp [(Real.rpow_pos_of_pos hlam gamma).ne'])

private lemma tendsto_div_rpow_log_zero_of_bound {v₂ gamma C : ℝ} (z : PosQuad)
    (hb : ∀ᶠ lam : ℝ in atTop, ∫ u in piBox,
      ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
        ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |u.2| ^ v₂ ≤ C * lam ^ gamma) :
    Tendsto (fun lam : ℝ ↦ (lam ^ gamma * Real.log lam)⁻¹ * ∫ u in piBox,
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |u.2| ^ v₂) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul C)
    (eventually_nonneg_div_rpow_log (fun u ↦ |u.2| ^ v₂) (fun _ ↦ by positivity) z) ?_
  filter_upwards [eventually_gt_atTop (Real.exp 1), hb] with lam hlam hbd
  have hlp : 0 < lam := lt_trans (Real.exp_pos 1) hlam
  have hlog : 1 < Real.log lam := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlam
  rw [mul_inv]; exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq
    (by field_simp [(Real.rpow_pos_of_pos hlp gamma).ne'])

private lemma tendsto_scaledCov_nd_eff_fst_eq_one_ge {v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND 1 v₂ L f) (hge : ndGamma0 1 v₂ ≤ gamma)
    (htB : ∀ z : PosQuad, Tendsto (fun lam : ℝ ↦ (lam ^ gamma * Real.log lam)⁻¹ * ∫ u in piBox,
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |u.2| ^ v₂) atTop (𝓝 0))
    (x y : PosQuad) :
    Tendsto (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndEffNorm 1 v₂ g l) lam gamma x y) atTop
      (𝓝 (ndKappaPlusSq 1 L f * fbsKernel2D (ndHp1 1) (1 / 2) x y)) := by
  have hinv_le : 1 / v₂ ≤ gamma := le_trans (by
    rw [ndGamma0_def, min_self]
    exact one_div_le_one_div_of_le (lt_min hF.v₂_pos zero_lt_one) (min_le_left _ _)) hge
  obtain ⟨M_W, _, hW_bd⟩ := ndWeight_bdd hF
  let d : ℝ → ℝ → ℝ := fun l g ↦ l ^ (g / 2) * Real.sqrt (max (Real.log l) 1)
  have hmain : Tendsto (fun lam : ℝ ↦ scaledCov (fun u ↦ f (u.1, 0)) d lam gamma x y) atTop
      (𝓝 (ndKappaPlusSq 1 L f * fbsKernel2D (ndHp1 1) (1 / 2) x y)) := by
    simpa only [ndHp1_eq_zero_of_one_le le_rfl] using tendsto_scaledCov_f_fst_eq_one_log hF
      (lt_of_lt_of_le (one_div_pos.mpr hF.v₂_pos) hinv_le) x y
  have hrem : Tendsto (fun lam : ℝ ↦ scaledCov (fun u ↦ f u - f (u.1, 0)) d lam gamma x y)
      atTop (𝓝 0) := by
    refine tendsto_scaledCov_zero_of_add_bound (hF.integrableOn_f.sub (integrableOn_f_fst_piBox hF))
      (by simpa only [Real.rpow_one] using integrableOn_piBox_rpow_fst_mul_ndWeight_sub_fst hF)
      ((integrableOn_piBox_abs_pow_snd hF.v₂_pos.le).const_mul M_W)
      (fun u hu ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_) x y
    · simp only [Pi.sub_apply]; rw [f_sub_fst_eq hF hu, Real.rpow_one]
      refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_abs]) ?_)
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hW_bd u hu) (Real.rpow_nonneg (abs_nonneg _) _)
    · exact (tendsto_nd_remainder_sub_fst_eq_one_div_log hF hinv_le z).congr'
        (eventually_gt_atTop (Real.exp 1) |>.mono fun lam hlam ↦ by
          dsimp only [d]; rw [log_ndNorm_sq_eq hlam])
    · simpa only [mul_zero] using ((htB z).const_mul M_W).congr'
        (eventually_gt_atTop (Real.exp 1) |>.mono fun lam hlam ↦ by
          dsimp only [d]; rw [log_ndNorm_sq_eq hlam,
            integral_piBox_dirichlet_sq_const_mul lam gamma M_W z (fun u ↦ |u.2| ^ v₂)]; ring)
  have hcon : (fun lam ↦ scaledCov f (fun l g ↦ ndEffNorm 1 v₂ g l) lam gamma x y) =ᶠ[atTop]
      fun lam ↦ scaledCov (fun u ↦ f (u.1, 0)) d lam gamma x y +
        scaledCov (fun u ↦ f u - f (u.1, 0)) d lam gamma x y := .of_forall fun lam ↦ by
    dsimp only
    rw [show scaledCov f (fun l g ↦ ndEffNorm 1 v₂ g l) lam gamma x y = scaledCov f d lam gamma x y
      by simp only [scaledCov_def, ndEffNorm_fst_eq_one_of_ge hge, d]]
    exact scaledCov_eq_add_of_eq_on_piBox (integrableOn_f_fst_piBox hF)
      (hF.integrableOn_f.sub (integrableOn_f_fst_piBox hF))
      (fun u _ ↦ by simp only [Pi.sub_apply]; ring) d lam gamma x y
  simpa only [add_zero] using (hmain.add hrem).congr' hcon.symm

private lemma tendsto_scaledCov_nd_eff_fst_eq_one_lt_aux {v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND 1 v₂ L f) (d : ℝ → ℝ → ℝ)
    (hnd : ∀ lam : ℝ, ndEffNorm 1 v₂ gamma lam = d lam gamma) (x y : PosQuad)
    (hmain : Tendsto (fun lam : ℝ ↦ scaledCov (fun u ↦ f (0, u.2)) d lam gamma x y) atTop
      (𝓝 (ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y)))
    (htA : ∀ z : PosQuad, Tendsto (fun lam : ℝ ↦ (d lam gamma) ^ (-2 : ℤ) * ∫ u in piBox,
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |u.1| ^ (1 : ℝ)) atTop (𝓝 0))
    (htB : ∀ z : PosQuad, Tendsto (fun lam : ℝ ↦ (d lam gamma) ^ (-2 : ℤ) * ∫ u in piBox,
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 *
          (|u.2| ^ v₂ * |ndWeight 1 v₂ L f u - ndWeight 1 v₂ L f (0, u.2)|)) atTop (𝓝 0)) :
    Tendsto (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndEffNorm 1 v₂ g l) lam gamma x y) atTop
      (𝓝 (ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y)) := by
  obtain ⟨M_W, _, hW_bd⟩ := ndWeight_bdd hF
  have hrem : Tendsto (fun lam : ℝ ↦ scaledCov (fun u ↦ f u - f (0, u.2)) d lam gamma x y)
      atTop (𝓝 0) := by
    refine tendsto_scaledCov_zero_of_add_bound (hF.integrableOn_f.sub (integrableOn_f_snd_piBox hF))
      ((integrableOn_piBox_abs_pow_fst zero_le_one).const_mul M_W)
      (integrableOn_piBox_rpow_snd_mul_ndWeight_sub_snd hF) (fun u hu ↦ ?_) (fun z ↦ ?_) htB x y
    · simp only [Pi.sub_apply]; rw [f_sub_snd_eq hF hu, Real.rpow_one]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hW_bd u hu) (abs_nonneg _)
      · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    · simpa only [mul_zero] using ((htA z).const_mul M_W).congr' (.of_forall fun lam ↦ by
        rw [integral_piBox_dirichlet_sq_const_mul lam gamma M_W z (fun u ↦ |u.1| ^ (1 : ℝ))]; ring)
  have hcon : (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndEffNorm 1 v₂ g l) lam gamma x y) =ᶠ[atTop]
      fun lam : ℝ ↦ scaledCov (fun u ↦ f (0, u.2)) d lam gamma x y +
        scaledCov (fun u ↦ f u - f (0, u.2)) d lam gamma x y := .of_forall fun lam ↦ by
    dsimp only
    rw [show scaledCov f (fun l g ↦ ndEffNorm 1 v₂ g l) lam gamma x y = scaledCov f d lam gamma x y
      by simp only [scaledCov_def, hnd lam]]
    exact scaledCov_eq_add_of_eq_on_piBox (integrableOn_f_snd_piBox hF)
      (hF.integrableOn_f.sub (integrableOn_f_snd_piBox hF))
      (fun u _ ↦ by simp only [Pi.sub_apply]; ring) d lam gamma x y
  simpa only [add_zero] using (hmain.add hrem).congr' hcon.symm

/-! ### 3. Boundary Regimes for $\upsilon_1 = 1$ -/

private lemma integral_Icc_dirichlet_sq_mul_rpow_lt_one_le {v beta z : ℝ} (hv0 : 0 < v)
    (hv1 : v < 1) (hbeta : 0 < beta) (hz : 0 < z) :
    ∃ C L₀ : ℝ, 0 < C ∧ ∀ {lam : ℝ}, L₀ ≤ lam → ∫ u in Set.Icc (-Real.pi) Real.pi,
      ‖dirichletSum ⌊lam ^ beta * z⌋.toNat u‖ ^ 2 * |u| ^ v ≤ C * (lam ^ beta) ^ (1 - v) := by
  obtain ⟨C₂, hC₂, hb₂⟩ := norm_pair_dirichlet_le hz hz
  have hI₂_int : Integrable (fun u : ℝ ↦ |u| ^ v * (1 + u ^ 2)⁻¹) volume :=
    integrable_rpow_mul_one_add_sq_inv (lt_trans (by norm_num) hv0) hv1
  let I₂ := ∫ u : ℝ, |u| ^ v * (1 + u ^ 2)⁻¹; let L₂ := (max 1 (max (2 / z) (2 / z))) ^ beta⁻¹
  refine ⟨C₂ * (I₂ + 1), max 1 L₂, by positivity, fun {lam} hlam ↦ ?_⟩
  have hlp : 0 < lam := by linarith [le_trans (le_max_left 1 L₂) hlam]
  have hlb : 0 < lam ^ beta := Real.rpow_pos_of_pos hlp beta
  have hL2 : max 1 (max (2 / z) (2 / z)) ≤ lam ^ beta := by
    rw [show max 1 (max (2 / z) (2 / z)) = L₂ ^ beta by
      dsimp only [L₂]
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hbeta.ne', Real.rpow_one]]
    exact Real.rpow_le_rpow (by positivity) ((le_max_right 1 L₂).trans hlam) hbeta.le
  have hlhs : ∫ u in Set.Icc (-Real.pi) Real.pi,
        ‖dirichletSum ⌊lam ^ beta * z⌋.toNat u‖ ^ 2 * |u| ^ v =
      (lam ^ beta) ^ (1 - v) * ∫ u in Set.Icc (-lam ^ beta * Real.pi) (lam ^ beta * Real.pi),
        ‖((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * z⌋.toNat (u / lam ^ beta)‖ ^ 2 *
          |u| ^ v := by
    rw [(eq_inv_mul_iff_mul_eq₀ hlb.ne').mpr (integral_Icc_pi_rescale hlb fun u ↦
      ‖dirichletSum ⌊lam ^ beta * z⌋.toNat u‖ ^ 2 * |u| ^ v)]
    simp_rw [show ∀ u : ℝ, ‖dirichletSum ⌊lam ^ beta * z⌋.toNat (u / lam ^ beta)‖ ^ 2 *
        |u / lam ^ beta| ^ v = (lam ^ beta) ^ (2 - v) * (‖((lam ^ beta : ℝ) : ℂ)⁻¹ *
        dirichletSum ⌊lam ^ beta * z⌋.toNat (u / lam ^ beta)‖ ^ 2 * |u| ^ v) from fun u ↦ by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlb, mul_pow,
        inv_pow, abs_div, abs_of_pos hlb, Real.div_rpow (abs_nonneg _) hlb.le, Real.rpow_sub hlb,
        Real.rpow_two]; field_simp [hlb.ne', (Real.rpow_pos_of_pos hlb v).ne'], integral_const_mul]
    rw [← mul_assoc, show (lam ^ beta)⁻¹ * (lam ^ beta) ^ (2 - v) = (lam ^ beta) ^ (1 - v) by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hlb]; congr 1; ring]
  have hcont : Continuous fun u : ℝ ↦
      ‖((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * z⌋.toNat (u / lam ^ beta)‖ ^ 2 *
        |u| ^ v := (show Continuous fun u : ℝ ↦ ‖((lam ^ beta : ℝ) : ℂ)⁻¹ *
      dirichletSum ⌊lam ^ beta * z⌋.toNat (u / lam ^ beta)‖ ^ 2 by
    simp only [dirichletSum_def]; fun_prop).mul (continuous_abs.rpow_const fun _ ↦ Or.inr hv0.le)
  have hbd_int : ∫ u in Set.Icc (-lam ^ beta * Real.pi) (lam ^ beta * Real.pi),
        ‖((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * z⌋.toNat (u / lam ^ beta)‖ ^ 2 *
          |u| ^ v ≤ C₂ * (I₂ + 1) := calc
    _ ≤ ∫ u in Set.Icc (-lam ^ beta * Real.pi) (lam ^ beta * Real.pi),
          C₂ * (|u| ^ v * (1 + u ^ 2)⁻¹) :=
        setIntegral_mono_on hcont.continuousOn.integrableOn_Icc (hI₂_int.integrableOn.const_mul C₂)
          measurableSet_Icc fun u hu ↦ by
            have hD := hb₂ hbeta hL2 (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩); rw [← sq] at hD
            exact (mul_le_mul_of_nonneg_right hD (by positivity)).trans_eq (by ring)
    _ ≤ C₂ * I₂ := (setIntegral_le_integral (hI₂_int.const_mul C₂)
        (.of_forall fun _ ↦ by positivity)).trans_eq (integral_const_mul _ _)
    _ ≤ C₂ * (I₂ + 1) := mul_le_mul_of_nonneg_left (by linarith) hC₂.le
  rw [hlhs, mul_comm (C₂ * (I₂ + 1))]; exact mul_le_mul_of_nonneg_left hbd_int (by positivity)

private lemma tendsto_scaledCov_nd_eff_fst_eq_one_snd_lt {v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND 1 v₂ L f) (hv₂ : v₂ < 1) (hgamma : 0 < gamma) (x y : PosQuad) :
    Tendsto (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndEffNorm 1 v₂ g l) lam gamma x y) atTop
      (𝓝 (if gamma = ndGamma0 1 v₂ then
            ndKappaPlusSq 1 L f * fbsKernel2D (ndHp1 1) (1 / 2) x y
          else if ndGamma0 1 v₂ < gamma then
            ndKappaPlusSq 1 L f * fbsKernel2D (ndHp1 1) (1 / 2) x y
          else ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y)) := by
  have hg₀ : ndGamma0 1 v₂ = 1 / v₂ := by rw [ndGamma0_def, min_self, min_eq_left hv₂.le]
  rcases le_or_gt (1 / v₂) gamma with hge | hlt
  · rw [ite_ge_ndGamma0 (by rw [hg₀]; exact hge)]
    refine tendsto_scaledCov_nd_eff_fst_eq_one_ge hF (by rw [hg₀]; exact hge) (fun z ↦ ?_) x y
    obtain ⟨C₁, hC₁, hb₁⟩ := integral_norm_dirichletSum_sq_le
    obtain ⟨C₂, L₀, hC₂, hb₂⟩ :=
      integral_Icc_dirichlet_sq_mul_rpow_lt_one_le hF.v₂_pos hv₂ hgamma z.2.2
    refine tendsto_div_rpow_log_zero_of_bound (C := C₁ * z.1.1 * C₂) z ?_
    filter_upwards [eventually_ge_atTop (max 1 L₀)] with lam hlam
    have hlam1 : 1 ≤ lam := (le_max_left _ _).trans hlam; have hlp : 0 < lam := by linarith
    have hprod : ∫ u in piBox, ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |u.2| ^ v₂ =
        (∫ u₁ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum ⌊lam * z.1.1⌋.toNat u₁‖ ^ 2) *
        (∫ u₂ in Set.Icc (-Real.pi) Real.pi,
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u₂‖ ^ 2 * |u₂| ^ v₂) := by
      rw [piBox_def, Measure.volume_eq_prod, ← setIntegral_prod_mul]
      exact setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun _ _ ↦ by ring
    have hexp_le : lam ^ (1 - gamma * v₂) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlam1 (by linarith [(div_le_iff₀ hF.v₂_pos).mp hge])
    have hpow_simp : lam * (lam ^ gamma) ^ (1 - v₂) = lam ^ (1 - gamma * v₂) * lam ^ gamma := by
      rw [← Real.rpow_mul hlp.le]; conv_lhs => lhs; rw [← Real.rpow_one lam]
      rw [← Real.rpow_add hlp, ← Real.rpow_add hlp]; congr 1; ring
    rw [hprod]
    calc _ ≤ (C₁ * (lam * z.1.1)) * (C₂ * (lam ^ gamma) ^ (1 - v₂)) := mul_le_mul ((hb₁ _).trans
            (mul_le_mul_of_nonneg_left (nat_floor_toNat_le (mul_pos hlp z.2.1).le) hC₁.le))
          (hb₂ ((le_max_right _ _).trans hlam))
          (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity)
          (mul_nonneg hC₁.le (mul_nonneg hlp.le z.2.1.le))
      _ = (C₁ * z.1.1 * C₂) * lam ^ (1 - gamma * v₂) * lam ^ gamma := by
          rw [show (C₁ * (lam * z.1.1)) * (C₂ * (lam ^ gamma) ^ (1 - v₂)) =
            (C₁ * z.1.1 * C₂) * (lam * (lam ^ gamma) ^ (1 - v₂)) by ring, hpow_simp]; ring
      _ ≤ (C₁ * z.1.1 * C₂) * lam ^ gamma := by
          simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le
            (mul_nonneg (mul_nonneg hC₁.le z.2.1.le) hC₂.le)) (by positivity : 0 ≤ lam ^ gamma)
  · rw [hg₀, ite_of_neg hlt.ne, ite_of_neg hlt.not_gt]
    let d : ℝ → ℝ → ℝ := fun l g ↦ l ^ ((1 + g * (1 - v₂)) / 2)
    refine tendsto_scaledCov_nd_eff_fst_eq_one_lt_aux hF d (fun lam ↦ ?_) x y ?_ (fun z ↦ ?_)
      (fun z ↦ ?_)
    · rw [ndEffNorm_def, ndNorm_def, ndH_of_le hF.v₂_pos (by rw [hg₀]; exact hlt.le), ndHm2_def,
        min_eq_left hv₂.le, ite_of_neg (fun h ↦ hv₂.ne h.1),
        ite_of_neg (not_ndEff_cond hv₂.ne (by rw [hg₀]; exact hlt)), one_mul, mul_one]
      dsimp only [d]; congr 1; ring
    · have h1 := tendsto_dirichlet_one_scaled zero_lt_one x.2.1 y.2.1
      simp only [Real.rpow_one] at h1
      have h2 := tendsto_dirichlet_rpow_axis hF.swap hv₂ hgamma x.2.2 y.2.2
      simp only [Prod.swap_prod_mk] at h2; have hprod := h1.mul h2
      rw [show (2 * Real.pi * fbsKernel1D (1 / 2) x.1.1 y.1.1) * (L (0, 1) *
          fbmSpectralConst ((1 - v₂) / 2) * fbsKernel1D ((1 - v₂) / 2) x.1.2 y.1.2) =
        ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y by
          rw [ndKappaMinusSq_lt_one hv₂, ndHm2_def, min_eq_left hv₂.le, fbsKernel2D_def]; ring]
        at hprod
      refine hprod.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun lam hlam ↦ ?_)
      dsimp only; rw [scaledCov_prod_one_right (integrableOn_f_snd_Icc hF),
        show (d lam gamma) ^ (-2 : ℤ) = lam⁻¹ * (lam ^ gamma) ^ (v₂ - 1) by
          dsimp only [d]; rw [rpow_neg_two_zpow hlam.le, ← Real.rpow_mul hlam.le,
            ← Real.rpow_neg_one, ← Real.rpow_add hlam]; congr 1; ring]; ring
    · have hpos : 0 < 1 - gamma * v₂ := by linarith [(lt_div_iff₀ hF.v₂_pos).mp hlt]
      refine (tendsto_nd_remainder_fst_abs_log_div_rpow hgamma hpos zero_le_one z).congr'
        (eventually_gt_atTop (0 : ℝ) |>.mono fun lam hlam ↦ by
          dsimp only
          rw [show (d lam gamma) ^ (-2 : ℤ) = lam ^ (-(1 - gamma * v₂)) * (lam ^ gamma)⁻¹ by
            dsimp only [d]; rw [rpow_neg_two_zpow hlam.le, ← Real.rpow_neg hlam.le,
              ← Real.rpow_add hlam]; congr 1; ring]; simp_rw [one_mul])
    · have hgt_inv : v₂ / 1 < gamma⁻¹ := by
        rw [div_one, lt_inv_comm₀ hF.v₂_pos hgamma]; simpa only [one_div] using hlt
      refine ((tendsto_nd_remainder_sub_fst_rpow hF.swap hv₂ hgt_inv
        (mkPosQuad z.1.2 z.1.1 z.2.2 z.2.1)).comp (tendsto_rpow_atTop hgamma)).congr'
        (eventually_gt_atTop (0 : ℝ) |>.mono fun lam hlam ↦ ?_)
      dsimp only [Function.comp_apply, mkPosQuad_fst, mkPosQuad_snd, d]
      rw [← integral_piBox_dirichlet_sq_swap hlam hgamma z, ← Real.rpow_mul hlam.le,
        rpow_neg_two_zpow hlam.le]; congr 2; field_simp [hgamma.ne']; ring

private lemma tendsto_scaledCov_nd_eff_fst_eq_one_snd_gt {v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND 1 v₂ L f) (hv₂ : 1 < v₂) (hgamma : 0 < gamma) (x y : PosQuad) :
    Tendsto (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndEffNorm 1 v₂ g l) lam gamma x y) atTop
      (𝓝 (if gamma = ndGamma0 1 v₂ then
            ndKappaPlusSq 1 L f * fbsKernel2D (ndHp1 1) (1 / 2) x y
          else if ndGamma0 1 v₂ < gamma then
            ndKappaPlusSq 1 L f * fbsKernel2D (ndHp1 1) (1 / 2) x y
          else ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y)) := by
  have hg₀ : ndGamma0 1 v₂ = 1 := by rw [ndGamma0_def, min_self, min_eq_right hv₂.le, div_one]
  rcases le_or_gt 1 gamma with hge | hlt
  · rw [ite_ge_ndGamma0 (by rw [hg₀]; exact hge)]
    refine tendsto_scaledCov_nd_eff_fst_eq_one_ge hF (by rw [hg₀]; exact hge) (fun z ↦ ?_) x y
    obtain ⟨C, _, hb⟩ := integral_piBox_dirichlet_sq_mul_rpow_snd_le hv₂ z
    exact tendsto_div_rpow_log_zero_of_bound (C := C) z (eventually_ge_atTop (1 : ℝ) |>.mono
      fun lam hlam1 ↦ (hb (by linarith) hgamma).trans (mul_le_mul_of_nonneg_left
        (by simpa using Real.rpow_le_rpow_of_exponent_le hlam1 hge) (by positivity)))
  · have hHm2 : ndHm2 v₂ = 0 := ndHm2_eq_zero_of_one_le hv₂.le
    rw [hg₀, ite_of_neg hlt.ne, ite_of_neg hlt.not_gt]
    refine tendsto_scaledCov_nd_eff_fst_eq_one_lt_aux hF (fun l _ ↦ l ^ (1 / 2 : ℝ))
      (fun lam ↦ ?_) x y (by rw [hHm2]; exact tendsto_scaledCov_f_snd_gt_one hF hv₂ hgamma x y)
      (fun z ↦ (tendsto_nd_remainder_fst_abs_log_div_rpow
        hgamma (sub_pos.mpr hlt) zero_le_one z).congr' (eventually_gt_atTop (0 : ℝ) |>.mono
        fun lam hlam ↦ by
          dsimp only; rw [rpow_neg_two_zpow hlam.le, ← Real.rpow_neg hlam.le, ← Real.rpow_add hlam]
          simp_rw [one_mul]; congr 2; ring))
      (fun z ↦ (tendsto_nd_remainder_sub_snd_fixed hF hv₂ hgamma z).congr'
        (eventually_gt_atTop (0 : ℝ) |>.mono fun lam hlam ↦ by
          dsimp only; rw [rpow_neg_two_zpow hlam.le, show -2 * (1 / 2 : ℝ) = -1 by norm_num,
            Real.rpow_neg_one]))
    rw [ndEffNorm_def, ndNorm_def, ndH_of_le hF.v₂_pos (by rw [hg₀]; exact hlt.le), hHm2,
      mul_zero, add_zero, ite_of_neg (fun h ↦ hv₂.ne' h.1),
      ite_of_neg (not_ndEff_cond hv₂.ne' (by rw [hg₀]; exact hlt)), one_mul, mul_one]

private lemma tendsto_scaledCov_nd_eff_fst_eq_one_snd_eq_gt {gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND 1 1 L f) (hgt : 1 < gamma) (x y : PosQuad) :
    Tendsto (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndEffNorm 1 1 g l) lam gamma x y) atTop
      (𝓝 (ndKappaPlusSq 1 L f * fbsKernel2D (ndHp1 1) (1 / 2) x y)) := by
  have hg₀ : ndGamma0 1 1 = 1 := by rw [ndGamma0_def, min_self, div_one]
  have hgp : 0 < gamma := lt_trans zero_lt_one hgt
  refine tendsto_scaledCov_nd_eff_fst_eq_one_ge hF (by rw [hg₀]; exact hgt.le) (fun z ↦ ?_) x y
  obtain ⟨C, hC, hb⟩ := integral_piBox_dirichlet_sq_mul_abs_snd_le z
  have hmaj : Tendsto (fun lam : ℝ ↦
      C * (Real.log (lam ^ gamma * z.1.2 + 2) * lam ^ (-(gamma - 1)))) atTop (𝓝 0) := by
    simpa using (tendsto_log_mul_rpow_neg hgp z.2.2.le (sub_pos.mpr hgt)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
    (eventually_nonneg_div_rpow_log (fun u ↦ |u.2| ^ (1 : ℝ)) (fun _ ↦ by positivity) z) ?_
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with lam hlam
  have hlp : 0 < lam := lt_trans (Real.exp_pos 1) hlam
  have hlog : 1 < Real.log lam := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlam
  have hpow_eq : (lam ^ gamma)⁻¹ * lam = lam ^ (-(gamma - 1)) := by
    rw [← Real.rpow_neg hlp.le]; conv_lhs => rhs; rw [← Real.rpow_one lam]
    rw [← Real.rpow_add hlp]; congr 1; ring
  have harg_nn : 0 ≤ lam ^ gamma * z.1.2 := mul_nonneg (Real.rpow_nonneg hlp.le gamma) z.2.2.le
  rw [mul_inv]
  calc _ ≤ (lam ^ gamma)⁻¹ * (Real.log lam)⁻¹ * (C * (lam * Real.log (lam ^ gamma * z.1.2 + 2))) :=
        mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_one] using hb hlp hgp) (by positivity)
    _ = C * (Real.log (lam ^ gamma * z.1.2 + 2) * lam ^ (-(gamma - 1))) * (Real.log lam)⁻¹ := by
        rw [← hpow_eq]; ring
    _ ≤ C * (Real.log (lam ^ gamma * z.1.2 + 2) * lam ^ (-(gamma - 1))) * 1 :=
        mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hlog.le)
          (mul_nonneg hC.le (mul_nonneg (Real.log_nonneg (by linarith)) (by positivity)))
    _ = _ := mul_one _

private lemma tendsto_scaledCov_nd_eff_fst_eq_one_snd_eq_one {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND 1 1 L f) (x y : PosQuad) :
    Tendsto (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndEffNorm 1 1 g l) lam 1 x y) atTop
      (𝓝 (ndKappaPlusSq 1 L f * fbsKernel2D (ndHp1 1) (1 / 2) x y +
        ndKappaMinusSq 1 L f * fbsKernel2D (1 / 2) (ndHm2 1) x y)) := by
  have hg₀ : ndGamma0 1 1 = 1 := by rw [ndGamma0_def, min_self, div_one]
  let d : ℝ → ℝ → ℝ := fun l g ↦ l ^ (g / 2) * Real.sqrt (max (Real.log l) 1)
  have hmain1 : Tendsto (fun lam : ℝ ↦ scaledCov (fun u ↦ f (u.1, 0)) d lam 1 x y) atTop
      (𝓝 (ndKappaPlusSq 1 L f * fbsKernel2D (ndHp1 1) (1 / 2) x y)) := by
    simpa only [ndHp1_eq_zero_of_one_le le_rfl] using
      tendsto_scaledCov_f_fst_eq_one_log hF one_pos x y
  have hmain2 : Tendsto (fun lam : ℝ ↦ scaledCov (fun u ↦ f (0, u.2)) d lam 1 x y) atTop
      (𝓝 (ndKappaMinusSq 1 L f * fbsKernel2D (1 / 2) (ndHm2 1) x y)) := by
    have hsw := tendsto_scaledCov_f_fst_eq_one_log hF.swap one_pos
      (mkPosQuad x.1.2 x.1.1 x.2.2 x.2.1) (mkPosQuad y.1.2 y.1.1 y.2.2 y.2.1)
    rw [ndKappaPlusSq_swap, fbsKernel2D_swap] at hsw; rw [ndHm2_eq_zero_of_one_le le_rfl]
    exact hsw.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun lam hlam ↦ by
      simpa only [Real.rpow_one, inv_one, Prod.swap_prod_mk, Prod.snd_swap] using
        scaledCov_swap (fun u : ℝ × ℝ ↦ f (0, u.2)) d d hlam one_pos (by simp [d]) x y)
  have hrem : Tendsto (fun lam : ℝ ↦ scaledCov (fun u ↦ f u - f (u.1, 0) - f (0, u.2))
      d lam 1 x y) atTop (𝓝 0) :=
    tendsto_scaledCov_zero_of_add_bound
      ((hF.integrableOn_f.sub (integrableOn_f_fst_piBox hF)).sub (integrableOn_f_snd_piBox hF))
      (by simpa only [Real.rpow_one] using integrableOn_piBox_rpow_fst_mul_ndWeight_sub_fst hF)
      (by simpa only [Real.rpow_one] using integrableOn_piBox_rpow_snd_mul_ndWeight_sub_snd hF)
      (fun u hu ↦ by
        simp only [Pi.sub_apply]; rw [f_sub_axes_eq hF hu, Real.rpow_one, Real.rpow_one]
        exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_abs])
          (by rw [abs_mul, abs_abs])))
      (fun z ↦ (tendsto_nd_remainder_sub_fst_eq_one_div_log hF le_rfl z).congr'
        (eventually_gt_atTop (Real.exp 1) |>.mono fun lam hlam ↦ by
          dsimp only [d]; rw [log_ndNorm_sq_eq hlam, div_one, Real.rpow_one]))
      (fun z ↦ (tendsto_nd_remainder_sub_fst_eq_one_div_log hF.swap le_rfl
        (mkPosQuad z.1.2 z.1.1 z.2.2 z.2.1)).congr' (eventually_gt_atTop (Real.exp 1) |>.mono
        fun lam hlam ↦ by
          dsimp only [mkPosQuad_fst, mkPosQuad_snd, d]; rw [log_ndNorm_sq_eq hlam]
          have hswap := integral_piBox_dirichlet_sq_swap (v₁ := 1) (v₂ := 1) (L := L) (f := f)
            (lt_trans (Real.exp_pos 1) hlam) one_pos z
          simp only [Real.rpow_one, inv_one] at hswap; rw [div_one, Real.rpow_one, ← hswap])) x y
  have hcon : (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndEffNorm 1 1 g l) lam 1 x y) =ᶠ[atTop]
      fun lam : ℝ ↦ (scaledCov (fun u ↦ f (u.1, 0)) d lam 1 x y +
        scaledCov (fun u ↦ f (0, u.2)) d lam 1 x y) +
        scaledCov (fun u ↦ f u - f (u.1, 0) - f (0, u.2)) d lam 1 x y := .of_forall fun lam ↦ by
    dsimp only
    rw [show scaledCov f (fun l g ↦ ndEffNorm 1 1 g l) lam 1 x y = scaledCov f d lam 1 x y by
        simp only [scaledCov_def, ndEffNorm_fst_eq_one_of_ge (by rw [hg₀]) lam, d],
      scaledCov_eq_add_of_eq_on_piBox
        ((integrableOn_f_fst_piBox hF).add (integrableOn_f_snd_piBox hF))
        ((hF.integrableOn_f.sub (integrableOn_f_fst_piBox hF)).sub (integrableOn_f_snd_piBox hF))
        (fun _ _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring),
      scaledCov_eq_add_of_eq_on_piBox (integrableOn_f_fst_piBox hF) (integrableOn_f_snd_piBox hF)
        (fun _ _ ↦ by simp only [Pi.add_apply])]; rfl
  simpa only [add_zero] using ((hmain1.add hmain2).add hrem).congr' hcon.symm

private lemma tendsto_scaledCov_nd_eff_fst_eq_one {v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND 1 v₂ L f) (hgamma : 0 < gamma) (x y : PosQuad) :
    Tendsto (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndEffNorm 1 v₂ g l) lam gamma x y) atTop
      (𝓝 (if gamma = ndGamma0 1 v₂ then
            if (1 : ℝ) = 1 ∧ v₂ ≠ 1 then
              ndKappaPlusSq 1 L f * fbsKernel2D (ndHp1 1) (1 / 2) x y
            else ndKappaPlusSq 1 L f * fbsKernel2D (ndHp1 1) (1 / 2) x y +
              ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y
          else if ndGamma0 1 v₂ < gamma then
            ndKappaPlusSq 1 L f * fbsKernel2D (ndHp1 1) (1 / 2) x y
          else ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y)) := by
  rcases lt_trichotomy v₂ 1 with hv₂_lt | rfl | hv₂_gt
  · simpa only [hv₂_lt.ne, ne_eq, not_false_eq_true, and_self, ↓reduceIte] using
      tendsto_scaledCov_nd_eff_fst_eq_one_snd_lt hF hv₂_lt hgamma x y
  · have hg₀ : ndGamma0 1 1 = 1 := by rw [ndGamma0_def, min_self, div_one]
    rcases lt_trichotomy gamma 1 with hlt | rfl | hgt
    · rw [hg₀, ite_of_neg hlt.ne, ite_of_neg hlt.not_gt, ndHm2_eq_zero_of_one_le le_rfl]
      have hsw := (tendsto_scaledCov_nd_eff_fst_eq_one_snd_eq_gt hF.swap
        (one_lt_inv₀ hgamma |>.mpr hlt) (mkPosQuad x.1.2 x.1.1 x.2.2 x.2.1)
        (mkPosQuad y.1.2 y.1.1 y.2.2 y.2.1)).comp (tendsto_rpow_atTop hgamma)
      rw [ndKappaPlusSq_swap, fbsKernel2D_swap, ndHp1_eq_zero_of_one_le le_rfl] at hsw
      refine hsw.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), ndEffNorm_swap zero_lt_one zero_lt_one hgamma]
        with lam hlam hd
      exact scaledCov_swap f (fun l g ↦ ndEffNorm 1 1 g l) (fun l g ↦ ndEffNorm 1 1 g l)
        hlam hgamma hd x y
    · simpa only [hg₀, ne_eq, not_true_eq_false, and_false, ↓reduceIte] using
        tendsto_scaledCov_nd_eff_fst_eq_one_snd_eq_one hF x y
    · simpa only [hg₀, hgt.ne', hgt, ↓reduceIte] using
        tendsto_scaledCov_nd_eff_fst_eq_one_snd_eq_gt hF hgt x y
  · simpa only [hv₂_gt.ne', ne_eq, not_false_eq_true, and_self, ↓reduceIte] using
      tendsto_scaledCov_nd_eff_fst_eq_one_snd_gt hF hv₂_gt hgamma x y

/-! ### 4. Symmetry Reduction for $\upsilon_1 \ne 1, \upsilon_2 = 1$ -/

private lemma tendsto_scaledCov_nd_eff_snd_eq_one {v₁ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ 1 L f) (hv₁ : v₁ ≠ 1) (hgamma : 0 < gamma) (x y : PosQuad) :
    Tendsto (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndEffNorm v₁ 1 g l) lam gamma x y) atTop
      (𝓝 (if gamma = ndGamma0 v₁ 1 then
            ndKappaMinusSq 1 L f * fbsKernel2D (1 / 2) (ndHm2 1) x y
          else if ndGamma0 v₁ 1 < gamma then
            ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y
          else ndKappaMinusSq 1 L f * fbsKernel2D (1 / 2) (ndHm2 1) x y)) := by
  have hsw := (tendsto_scaledCov_nd_eff_fst_eq_one hF.swap (inv_pos.mpr hgamma)
    (mkPosQuad x.1.2 x.1.1 x.2.2 x.2.1) (mkPosQuad y.1.2 y.1.1 y.2.2 y.2.1)).comp
    (tendsto_rpow_atTop hgamma)
  simp only [hv₁, ne_eq, not_false_eq_true, and_self, ndKappaPlusSq_swap, ndKappaMinusSq_swap,
    fbsKernel2D_swap, ↓reduceIte] at hsw
  have heq_iff : gamma⁻¹ = ndGamma0 1 v₁ ↔ gamma = ndGamma0 v₁ 1 := by
    rw [ndGamma0_swap]; exact inv_inj
  have hlt_iff : ndGamma0 1 v₁ < gamma⁻¹ ↔ gamma < ndGamma0 v₁ 1 := by
    rw [ndGamma0_swap]; exact inv_lt_inv₀ (ndGamma0_pos hF.v₁_pos zero_lt_one) hgamma
  convert hsw.congr' ?_ using 2
  · rcases lt_trichotomy gamma (ndGamma0 v₁ 1) with hlt | rfl | hgt
    · simp only [mt heq_iff.mp hlt.ne, hlt_iff.mpr hlt, hlt.ne, hlt.not_gt, ↓reduceIte,
        ndHp1_def, ndHm2_def]
    · simp only [← ndGamma0_swap v₁ 1, ↓reduceIte, ndHp1_def, ndHm2_def]
    · simp only [mt heq_iff.mp hgt.ne', mt hlt_iff.mp hgt.not_gt, hgt.ne', hgt, ↓reduceIte,
        ndHp1_def, ndHm2_def]
  · filter_upwards [eventually_gt_atTop (0 : ℝ), ndEffNorm_swap hF.v₁_pos zero_lt_one hgamma]
      with lam hlam hd
    exact scaledCov_swap f (fun l g ↦ ndEffNorm v₁ 1 g l) (fun l g ↦ ndEffNorm 1 v₁ g l)
      hlam hgamma hd x y

/-! ### 5. Unified Part I–II Covariance Limits (`ndEffNorm` and `ndNorm`) -/

/-- Unified Theorem 2 (`\ref{thmGaussND}`) covariance limit across all $\upsilon_1, \upsilon_2 > 0$
and $\gamma > 0$ under the symmetry-adjusted normalization `ndEffNorm`. -/
theorem tendsto_scaledCov_nd_eff {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (hgamma : 0 < gamma) (x y : PosQuad) :
    Tendsto (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndEffNorm v₁ v₂ g l) lam gamma x y) atTop
      (𝓝 (if gamma = ndGamma0 v₁ v₂ then
            if v₁ < 1 ∧ v₂ < 1 then spectralKernel2D (fun u ↦ L u * anisoRadial v₁ v₂ u) x y
            else if v₁ = 1 ∧ v₂ ≠ 1 then ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y
            else if v₂ = 1 ∧ v₁ ≠ 1 then ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y
            else ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y +
              ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y
          else if ndGamma0 v₁ v₂ < gamma then
            ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y
          else ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y)) := by
  by_cases hv₁ : v₁ = 1
  · subst hv₁; simpa only [show ¬((1 : ℝ) < 1 ∧ v₂ < 1) from fun h ↦ lt_irrefl _ h.1,
      show ¬(v₂ = 1 ∧ (1 : ℝ) ≠ 1) from fun h ↦ h.2 rfl, ↓reduceIte] using
      tendsto_scaledCov_nd_eff_fst_eq_one hF hgamma x y
  · by_cases hv₂ : v₂ = 1
    · subst hv₂; simpa only [show ¬(v₁ < 1 ∧ (1 : ℝ) < 1) from fun h ↦ lt_irrefl _ h.2,
        show ¬(v₁ = 1 ∧ (1 : ℝ) ≠ 1) from fun h ↦ hv₁ h.1, hv₁, ne_eq, not_false_eq_true,
        and_self, false_and, not_true_eq_false, ↓reduceIte] using
        tendsto_scaledCov_nd_eff_snd_eq_one hF hv₁ hgamma x y
    · rw [show (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndEffNorm v₁ v₂ g l) lam gamma x y) =
        fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndNorm v₁ v₂ g l) lam gamma x y by
        ext lam; simp only [scaledCov_def, ndEffNorm_def, hv₂, false_and, ↓reduceIte, one_mul]]
      simpa only [hv₁, hv₂, false_and, ↓reduceIte] using
        tendsto_scaledCov_nd_partI hF hv₁ hv₂ hgamma x y

/-- Unified Theorem 2 (`\ref{thmGaussND}`) covariance limit across all $\upsilon_1, \upsilon_2 > 0$
and $\gamma > 0$ under the sharp repaired normalization `ndNorm` (`\eqref{VgammaD}`). -/
theorem tendsto_scaledCov_nd {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (hgamma : 0 < gamma) (x y : PosQuad) :
    Tendsto (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndNorm v₁ v₂ g l) lam gamma x y) atTop
      (𝓝 (if gamma = ndGamma0 v₁ v₂ then
            if v₁ < 1 ∧ v₂ < 1 then spectralKernel2D (fun u ↦ L u * anisoRadial v₁ v₂ u) x y
            else if v₁ = 1 ∧ v₂ ≠ 1 then ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y
            else if v₂ = 1 ∧ v₁ ≠ 1 then
              (if v₂ = 1 then gamma else 1) * ndKappaMinusSq v₂ L f *
                fbsKernel2D (1 / 2) (ndHm2 v₂) x y
            else ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y +
              ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y
          else if ndGamma0 v₁ v₂ < gamma then
            ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y
          else (if v₂ = 1 then gamma else 1) * ndKappaMinusSq v₂ L f *
            fbsKernel2D (1 / 2) (ndHm2 v₂) x y)) := by
  let c : ℝ := if v₂ = 1 ∧ gamma ≤ ndGamma0 v₁ v₂ then gamma else 1
  have hcon : (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndNorm v₁ v₂ g l) lam gamma x y) =
      fun lam : ℝ ↦ c * scaledCov f (fun l g ↦ ndEffNorm v₁ v₂ g l) lam gamma x y := by
    ext lam; simp only [scaledCov_def, ndEffNorm_def]; dsimp only [c]
    by_cases h : v₂ = 1 ∧ gamma ≤ ndGamma0 v₁ v₂
    · simp_rw [ite_of_pos h]; rw [mul_zpow, show (Real.sqrt gamma) ^ (-2 : ℤ) = gamma⁻¹ by
        rw [zpow_neg, zpow_ofNat, Real.sq_sqrt hgamma.le], ← mul_assoc gamma, ← mul_assoc gamma,
        mul_inv_cancel₀ hgamma.ne', one_mul]
    · simp_rw [ite_of_neg h]; rw [one_mul, one_mul]
  rw [hcon]; convert (tendsto_scaledCov_nd_eff hF hgamma x y).const_mul c using 2
  dsimp only [c]; rcases lt_trichotomy gamma (ndGamma0 v₁ v₂) with hlt | rfl | hgt
  · simp_rw [ite_of_neg hlt.ne, ite_of_neg hlt.not_gt]
    by_cases hv₂ : v₂ = 1
    · rw [ite_of_pos hv₂, ite_of_pos ⟨hv₂, hlt.le⟩, mul_assoc]
    · rw [ite_of_neg hv₂, ite_of_neg (fun h ↦ hv₂ h.1), one_mul, one_mul]
  · simp only [↓reduceIte]
    by_cases hv₂ : v₂ = 1
    · simp_rw [ite_of_neg (fun h : v₁ < 1 ∧ v₂ < 1 ↦ h.2.ne hv₂),
        ite_of_neg (fun h : v₁ = 1 ∧ v₂ ≠ 1 ↦ h.2 hv₂)]
      by_cases hv₁ : v₁ = 1
      · simp_rw [ite_of_neg (fun h : v₂ = 1 ∧ v₁ ≠ 1 ↦ h.2 hv₁),
          ite_of_pos (⟨hv₂, le_rfl⟩ : v₂ = 1 ∧ ndGamma0 v₁ v₂ ≤ ndGamma0 v₁ v₂),
          show ndGamma0 v₁ v₂ = 1 by rw [hv₁, hv₂, ndGamma0_def, min_self, div_one], one_mul]
      · simp_rw [ite_of_pos (⟨hv₂, hv₁⟩ : v₂ = 1 ∧ v₁ ≠ 1), ite_of_pos hv₂,
          ite_of_pos (⟨hv₂, le_rfl⟩ : v₂ = 1 ∧ ndGamma0 v₁ v₂ ≤ ndGamma0 v₁ v₂), mul_assoc]
    · simp_rw [ite_of_neg (fun h : v₂ = 1 ∧ ndGamma0 v₁ v₂ ≤ ndGamma0 v₁ v₂ ↦ hv₂ h.1),
        ite_of_neg (fun h : v₂ = 1 ∧ v₁ ≠ 1 ↦ hv₂ h.1), one_mul]
  · simp_rw [ite_of_neg hgt.ne', ite_of_pos hgt]
    rw [ite_of_neg (fun h ↦ hgt.not_ge h.2), one_mul]

end Papers.arxiv_2301_02015
