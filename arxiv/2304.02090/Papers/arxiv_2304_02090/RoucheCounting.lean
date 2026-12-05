module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Kuznetsova, "Uniform stability of
   recovering the Sturm-Liouville operators with frozen argument", arXiv:2304.02090,
   https://arxiv.org/abs/2304.02090v1, DOI: https://doi.org/10.1007/s00025-023-01945-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02090.Defs
public import Papers.arxiv_2304_02090.CharFunDefs
public import Papers.arxiv_2304_02090.FourierParseval
public import Papers.arxiv_2304_02090.CanonicalProduct
public import Papers.arxiv_2304_02090.CharacteristicRep
public import Papers.arxiv_2304_02090.OperatorMultiplicity
public import Papers.arxiv_2304_02090.HadamardFactorization

import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FinCases

/-!
# Rouché Counting and Isolating-Disk Localization for the Characteristic Function

Unconditional existence of the spectral square-root sequence $\{\rho_n\}_{n \in \mathbb{N}_+}$ and
spectrum sequence $\{\Lambda_n\}_{n \in \mathbb{N}_+}$ satisfying `\eqref{main asymp}` (`main.tex`
lines 79–86) in Lean with standard Lean axioms for Maria Kuznetsova,
*Uniform stability of recovering the Sturm-Liouville operators with frozen argument*
(`arXiv:2304.02090v1`, `main.tex`).

## Main declarations

* **Rouché counting theorem for entire functions**:
  `Papers.arxiv_2304_02090.rouche_analyticOrderNatAt_sum`.
* **Unconditional existence of spectral root and spectrum sequences (`\eqref{main asymp}`)**:
  `Papers.arxiv_2304_02090.contourCount`,
  `Papers.arxiv_2304_02090.isolBall`,
  `Papers.arxiv_2304_02090.exists_rouche_isolating_threshold`.

## Source correspondence

* `main.tex` (`arXiv:2304.02090v1`):
  - Section 1, `\eqref{main asymp}` (`lines 79–86`): `rouche_analyticOrderNatAt_sum`,
    `exists_rouche_isolating_threshold`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02090

open Filter MeasureTheory MeromorphicOn Metric Real Set
open scoped ENNReal Interval Topology lp

/-! ### 1. Homotopy-Jensen Rouché theorem for entire functions on disks -/

private lemma divisor_entire_eq_indicator_ball {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {c : ℂ} {R r : ℝ} (hR : 0 < R) (hRr : R ≤ r)
    (hne : ∀ z : ℂ, R ≤ ‖z - c‖ → ‖z - c‖ ≤ r → F z ≠ 0) (u : ℂ) :
    MeromorphicOn.divisor F (closedBall c |r|) u =
      (ball c R).indicator (fun w ↦ (analyticOrderNatAt F w : ℤ)) u := by
  have hr_pos : 0 < r := lt_of_lt_of_le hR hRr
  rw [abs_of_pos hr_pos]
  have hF_ana : AnalyticOnNhd ℂ F univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hF
  have hcR_ne : F (c + R) ≠ 0 := by
    refine hne (c + R) ?_ ?_ <;> simp [abs_of_pos hR, hRr]
  have hnot_top : analyticOrderAt F u ≠ ⊤ := fun htop ↦
    hcR_ne ((hF_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ u) (analyticOrderAt_eq_top.mp htop)) (mem_univ _))
  by_cases hub : u ∈ closedBall c r
  · rw [(hF_ana.mono (subset_univ _)).divisor_apply hub, ← Nat.cast_analyticOrderNatAt hnot_top]
    simp only [ENat.map_natCast, WithTop.untop₀_coe]
    by_cases hball : u ∈ ball c R
    · rw [Set.indicator_of_mem hball]
    · rw [Set.indicator_of_notMem hball, Int.natCast_eq_zero]
      have hge : R ≤ ‖u - c‖ := by simpa [mem_ball, dist_eq_norm] using hball
      have hle : ‖u - c‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hub
      have hu_ne : F u ≠ 0 := hne u hge hle
      have h0 : analyticOrderAt F u = 0 := (hF_ana u trivial).analyticOrderAt_eq_zero.mpr hu_ne
      simp [analyticOrderNatAt, h0]
  · have hnot_ball : u ∉ ball c R := fun hb ↦
      hub (ball_subset_closedBall (ball_subset_ball hRr hb))
    rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hub,
      Set.indicator_of_notMem hnot_ball]

private lemma circleAverage_annulus_eq_finsum {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {c : ℂ} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hne : ∀ z : ℂ, R ≤ ‖z - c‖ → ‖z - c‖ ≤ R + ε → F z ≠ 0) :
    circleAverage (fun z ↦ Real.log ‖F z‖) c (R + ε) -
        circleAverage (fun z ↦ Real.log ‖F z‖) c R =
      ((∑ᶠ u : ℂ, (ball c R).indicator (fun w ↦ analyticOrderNatAt F w) u : ℕ) : ℝ) *
        Real.log ((R + ε) / R) := by
  have hRε : 0 < R + ε := by linarith
  have hF_ana : AnalyticOnNhd ℂ F univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hF
  have hj1 := (hF_ana.mono (subset_univ (closedBall c |R|))).meromorphicOn.circleAverage_log_norm
    hR.ne'
  have hj2 := (hF_ana.mono (subset_univ (closedBall c |R + ε|))
    ).meromorphicOn.circleAverage_log_norm hRε.ne'
  let D : ℂ → ℤ := (ball c R).indicator (fun w ↦ (analyticOrderNatAt F w : ℤ))
  have hD1 : (MeromorphicOn.divisor F (closedBall c |R|) : ℂ → ℤ) = D := funext fun u ↦
    divisor_entire_eq_indicator_ball hF hR le_rfl
      (fun z h1 h2 ↦ hne z h1 (h2.trans (by linarith))) u
  have hD2 : (MeromorphicOn.divisor F (closedBall c |R + ε|) : ℂ → ℤ) = D := funext fun u ↦
    divisor_entire_eq_indicator_ball hF hR (by linarith) hne u
  have hD_fin : D.HasFiniteSupport := by
    rw [← hD1]
    exact (MeromorphicOn.divisor F (closedBall c |R|)).finiteSupport (isCompact_closedBall c |R|)
  rw [hj1, hj2, hD1, hD2]
  set S : Finset ℂ := insert c hD_fin.toFinset
  have hsupp_sub : ∀ g : ℂ → ℝ, (fun u ↦ (D u : ℝ) * g u).support ⊆ (S : Set ℂ) := fun g u hu ↦ by
    have hDu : u ∈ D.support := by
      rw [Function.mem_support] at hu ⊢
      intro h0; apply hu; simp [h0]
    exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hD_fin.mem_toFinset.mpr hDu))
  rw [finsum_eq_sum_of_support_subset _ (hsupp_sub _),
    finsum_eq_sum_of_support_subset _ (hsupp_sub _)]
  have hcS : c ∈ S := Finset.mem_insert_self c _
  rw [← Finset.sum_erase_add S (fun u ↦ (D u : ℝ) * Real.log ((R + ε) * ‖c - u‖⁻¹)) hcS,
    ← Finset.sum_erase_add S (fun u ↦ (D u : ℝ) * Real.log (R * ‖c - u‖⁻¹)) hcS]
  simp only [sub_self, norm_zero, inv_zero, mul_zero, Real.log_zero]
  have hsum_diff :
      (∑ u ∈ S.erase c, (D u : ℝ) * Real.log ((R + ε) * ‖c - u‖⁻¹)) -
        (∑ u ∈ S.erase c, (D u : ℝ) * Real.log (R * ‖c - u‖⁻¹)) =
      (∑ u ∈ S.erase c, (D u : ℝ)) * Real.log ((R + ε) / R) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huc : c - u ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hu))
    have hinv_pos : 0 < ‖c - u‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr huc)
    rw [← mul_sub, Real.log_mul hRε.ne' hinv_pos.ne', Real.log_mul hR.ne' hinv_pos.ne',
      Real.log_div hRε.ne' hR.ne']
    ring
  have hDc_diff : (D c : ℝ) * Real.log (R + ε) - (D c : ℝ) * Real.log R =
      (D c : ℝ) * Real.log ((R + ε) / R) := by
    rw [Real.log_div hRε.ne' hR.ne']; ring
  have hsum_nat : (∑ u ∈ S, (D u : ℝ)) =
      ((∑ᶠ u : ℂ, (ball c R).indicator (fun w ↦ analyticOrderNatAt F w) u : ℕ) : ℝ) := by
    let Dnat : ℂ → ℕ := (ball c R).indicator (fun w ↦ analyticOrderNatAt F w)
    have hsub_nat : Dnat.support ⊆ (S : Set ℂ) := fun u hu ↦ by
      have hDu : u ∈ D.support := by
        rw [Function.mem_support] at hu ⊢
        by_cases hb : u ∈ ball c R
        · simpa [D, Dnat, hb] using hu
        · simp [Dnat, hb] at hu
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hD_fin.mem_toFinset.mpr hDu))
    rw [finsum_eq_sum_of_support_subset Dnat hsub_nat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hb : u ∈ ball c R <;> simp [D, Dnat, hb]
  have hlin :
      ((∑ u ∈ S.erase c, (D u : ℝ) * Real.log ((R + ε) * ‖c - u‖⁻¹) + 0) +
        (D c : ℝ) * Real.log (R + ε) + Real.log ‖meromorphicTrailingCoeffAt F c‖) -
      ((∑ u ∈ S.erase c, (D u : ℝ) * Real.log (R * ‖c - u‖⁻¹) + 0) +
        (D c : ℝ) * Real.log R + Real.log ‖meromorphicTrailingCoeffAt F c‖) =
      ((∑ u ∈ S.erase c, (D u : ℝ)) + (D c : ℝ)) * Real.log ((R + ε) / R) := by
    linarith [hsum_diff, hDc_diff]
  rw [hlin, Finset.sum_erase_add S (fun u ↦ (D u : ℝ)) hcS, hsum_nat]

/-- **Rouché's theorem** for entire functions on `Metric.ball c R`: if `‖f z - g z‖ < ‖g z‖` for all
`z ∈ Metric.sphere c R` (`R > 0`), then `f` and `g` have the same total multiplicity of zeros in
`Metric.ball c R`, and `f` has only finitely many zeros in `Metric.ball c R`. -/
theorem rouche_analyticOrderNatAt_sum {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hstrict : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖g z‖) :
    {u ∈ ball c R | f u = 0}.Finite ∧
    (∑ᶠ u : ℂ, (ball c R).indicator (fun w ↦ analyticOrderNatAt f w) u) =
      (∑ᶠ u : ℂ, (ball c R).indicator (fun w ↦ analyticOrderNatAt g w) u) := by
  have hf_cont : Continuous f := hf.continuous
  have hg_cont : Continuous g := hg.continuous
  let H : ℝ × ℂ → ℝ := fun p ↦ ‖g p.2 + (p.1 : ℂ) * (f p.2 - g p.2)‖
  have hH_cont : Continuous H := by
    dsimp [H]; fun_prop
  let K : Set (ℝ × ℂ) := Icc (0 : ℝ) 1 ×ˢ sphere c R
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_sphere c R)
  have hcR_mem : c + R ∈ sphere c R := by simp [abs_of_pos hR]
  have hK_ne : K.Nonempty := ⟨(0, c + R), ⟨left_mem_Icc.mpr zero_le_one, hcR_mem⟩⟩
  have hH_pos : ∀ p ∈ K, 0 < H p := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    dsimp [H]
    have hlt := hstrict z hz
    have hgz_pos : 0 < ‖g z‖ := lt_of_le_of_lt (norm_nonneg _) hlt
    have htri : ‖g z‖ - ‖(t : ℂ) * (f z - g z)‖ ≤ ‖g z + (t : ℂ) * (f z - g z)‖ := by
      have h := norm_sub_norm_le (g z) (-(t : ℂ) * (f z - g z))
      simpa [sub_eq_add_neg] using h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at htri
    have ht1 : t * ‖f z - g z‖ < ‖g z‖ := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simpa using hgz_pos
      · calc t * ‖f z - g z‖ < t * ‖g z‖ := mul_lt_mul_of_pos_left hlt ht_pos
          _ ≤ 1 * ‖g z‖ := mul_le_mul_of_nonneg_right ht.2 hgz_pos.le
          _ = ‖g z‖ := one_mul _
    linarith
  obtain ⟨p₀, hp₀K, hp₀_min⟩ := hK_comp.exists_isMinOn hK_ne hH_cont.continuousOn
  let δ₀ : ℝ := H p₀
  have hδ₀_pos : 0 < δ₀ := hH_pos p₀ hp₀K
  let B : Set (ℝ × ℂ) := Icc (0 : ℝ) 1 ×ˢ closedBall c (R + 1)
  have hB_uc : UniformContinuousOn H B :=
    (isCompact_Icc.prod (isCompact_closedBall c (R + 1))).uniformContinuousOn_of_continuous
      hH_cont.continuousOn
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hB_uc (δ₀ / 2) (by positivity)
  let ε : ℝ := min (η / 2) (1 / 2)
  have hε_pos : 0 < ε := by positivity
  have hε_lt_η : ε < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_le_one : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let φ : ℝ → ℂ → ℂ := fun s z ↦
    g z + ((Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ) : ℂ) * (f z - g z)
  have hφ_diff : ∀ s : ℝ, Differentiable ℂ (φ s) := fun s ↦
    hg.add ((hf.sub hg).const_mul _)
  have hφ_lb : ∀ (s : ℝ) (w : ℂ), R ≤ ‖w - c‖ → ‖w - c‖ ≤ R + ε → δ₀ / 2 ≤ ‖φ s w‖ := by
    intro s w hw1 hw2
    let t : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one s
    have ht : t ∈ Icc (0 : ℝ) 1 := (Set.projIcc (0 : ℝ) 1 zero_le_one s).2
    have hwc_pos : 0 < ‖w - c‖ := lt_of_lt_of_le hR hw1
    let z : ℂ := c + ((R / ‖w - c‖ : ℝ) : ℂ) * (w - c)
    have hz_sph : z ∈ sphere c R := by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact div_mul_cancel₀ R hwc_pos.ne'
    have hwz : dist (t, w) (t, z) < η := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
      have hdiff : w - z = ((1 - R / ‖w - c‖ : ℝ) : ℂ) * (w - c) := by
        dsimp [z]; push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hnonneg : 0 ≤ 1 - R / ‖w - c‖ := sub_nonneg.mpr ((div_le_one hwc_pos).mpr hw1)
      rw [abs_of_nonneg hnonneg, sub_mul, one_mul, div_mul_cancel₀ R hwc_pos.ne']
      linarith
    have hwB : (t, w) ∈ B := ⟨ht, mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)⟩
    have hzB : (t, z) ∈ B := ⟨ht, sphere_subset_closedBall hz_sph |>
      closedBall_subset_closedBall (by linarith)⟩
    have hclose := Real.dist_eq _ _ ▸ hη (t, w) hwB (t, z) hzB hwz
    have hz_ge : δ₀ ≤ H (t, z) := hp₀_min ⟨ht, hz_sph⟩
    have hval : ‖φ s w‖ = H (t, w) := rfl
    rw [hval]; linarith [abs_lt.mp hclose]
  have hφ_ne : ∀ (s : ℝ) (w : ℂ), R ≤ ‖w - c‖ → ‖w - c‖ ≤ R + ε → φ s w ≠ 0 :=
    fun s w h1 h2 h0 ↦ by
      have hlb := hφ_lb s w h1 h2
      rw [h0, norm_zero] at hlb; linarith
  have hcont_ca : ∀ r : ℝ, R ≤ r → r ≤ R + ε →
      Continuous (fun s : ℝ ↦ circleAverage (fun z ↦ Real.log ‖φ s z‖) c r) := by
    intro r hr1 hr2
    have hr_pos : 0 < r := lt_of_lt_of_le hR hr1
    simp_rw [circleAverage_def]
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun s θ ↦ Real.log ‖φ s (circleMap c r θ)‖) ?_ 0 (2 * Real.pi)).const_smul
        ((2 * Real.pi)⁻¹ : ℝ)
    have harg_cont : Continuous (fun p : ℝ × ℝ ↦ ‖φ p.1 (circleMap c r p.2)‖) := by
      dsimp [φ]; fun_prop
    refine Continuous.log harg_cont fun p ↦ ?_
    have hsp : ‖circleMap c r p.2 - c‖ = r := by simp [abs_of_pos hr_pos]
    exact norm_ne_zero_iff.mpr (hφ_ne p.1 (circleMap c r p.2) (by linarith) (by linarith))
  let N : ℝ → ℕ := fun s ↦
    ∑ᶠ u : ℂ, (ball c R).indicator (fun w ↦ analyticOrderNatAt (φ s) w) u
  have hlog_pos : 0 < Real.log ((R + ε) / R) :=
    Real.log_pos ((one_lt_div hR).mpr (by linarith))
  have hN_cont : Continuous (fun s : ℝ ↦ (N s : ℝ)) := by
    have heq : (fun s : ℝ ↦ (N s : ℝ)) = fun s : ℝ ↦
        (circleAverage (fun z ↦ Real.log ‖φ s z‖) c (R + ε) -
          circleAverage (fun z ↦ Real.log ‖φ s z‖) c R) / Real.log ((R + ε) / R) := by
      ext s
      rw [circleAverage_annulus_eq_finsum (hφ_diff s) hR hε_pos (hφ_ne s),
        mul_div_cancel_right₀ _ hlog_pos.ne']
    rw [heq]
    exact ((hcont_ca (R + ε) (by linarith) le_rfl).sub
      (hcont_ca R le_rfl (by linarith))).div_const _
  have hN_loc : IsLocallyConstant N := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s₀
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hN_cont.continuousAt (1 / 2) (by norm_num)
    filter_upwards [Metric.ball_mem_nhds s₀ hδ_pos] with s hs
    have hd : |(N s : ℝ) - (N s₀ : ℝ)| < 1 / 2 := by simpa [Real.dist_eq] using hδ hs
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (N s : ℝ) + 1 ≤ (N s₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [abs_lt.mp hd]
    · have hle : (N s₀ : ℝ) + 1 ≤ (N s : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [abs_lt.mp hd]
  have hN_eq : N 1 = N 0 := by
    have hclopen : IsClopen (N ⁻¹' {N 0}) :=
      ⟨isOpen_compl_iff.mp (hN_loc {N 0}ᶜ), hN_loc {N 0}⟩
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · exfalso; exact Set.notMem_empty (0 : ℝ) (hemp ▸ rfl)
    · have h1 : (1 : ℝ) ∈ N ⁻¹' {N 0} := huniv ▸ trivial
      exact h1
  have hφ1 : φ 1 = f := funext fun z ↦ by simp [φ]
  have hφ0 : φ 0 = g := funext fun z ↦ by simp [φ]
  have hfin_f : {u ∈ ball c R | f u = 0}.Finite := by
    have hdiv_eq := funext (divisor_entire_eq_indicator_ball hf hR le_rfl fun z h1 h2 ↦ by
      have hm : z ∈ sphere c R := mem_sphere.mpr (by rw [dist_eq_norm]; linarith)
      intro hfz; have h := hstrict z hm; rw [hfz, zero_sub, norm_neg] at h; exact lt_irrefl _ h)
    have hfin_supp := (MeromorphicOn.divisor f (closedBall c |R|)).finiteSupport
      (isCompact_closedBall c |R|)
    refine hfin_supp.subset fun u ⟨hub, hfu⟩ ↦ ?_
    rw [Function.mem_support, hdiv_eq, Set.indicator_of_mem hub, ne_eq, Int.natCast_eq_zero]
    have hf_ana : AnalyticOnNhd ℂ f univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
    have hcR_ne : f (c + R) ≠ 0 := fun hfz ↦ by
      have h := hstrict (c + R) hcR_mem
      rw [hfz, zero_sub, norm_neg] at h; exact lt_irrefl _ h
    have hntop : analyticOrderAt f u ≠ ⊤ := fun ht ↦
      hcR_ne ((hf_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (mem_univ u) (analyticOrderAt_eq_top.mp ht)) (mem_univ _))
    intro h0
    have ha0 : analyticOrderAt f u = 0 := by
      rw [← Nat.cast_analyticOrderNatAt hntop, h0, Nat.cast_zero]
    exact ((hf_ana u trivial).analyticOrderAt_eq_zero.mp ha0) hfu
  refine ⟨hfin_f, ?_⟩
  dsimp [N] at hN_eq
  rwa [hφ1, hφ0] at hN_eq

/-! ### 2. Trigonometric shift identities and isolating-disk Rouché localization -/

private lemma norm_sin_sq_eq' (z : ℂ) :
    ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.sin_eq, Complex.normSq_apply]
  have hre : (Complex.sin (z.re : ℂ) * Complex.cosh (z.im : ℂ) +
      Complex.cos (z.re : ℂ) * Complex.sinh (z.im : ℂ) * Complex.I).re =
      Real.sin z.re * Real.cosh z.im := by
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
  have him : (Complex.sin (z.re : ℂ) * Complex.cosh (z.im : ℂ) +
      Complex.cos (z.re : ℂ) * Complex.sinh (z.im : ℂ) * Complex.I).im =
      Real.cos z.re * Real.sinh z.im := by
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
  rw [hre, him]
  have htrig := Real.sin_sq_add_cos_sq z.re
  have hhyp := Real.cosh_sq_sub_sinh_sq z.im
  nlinarith

/-- Complex sine lower bound `(2 / π) * ‖z‖ ≤ ‖Complex.sin z‖` on `‖z‖ ≤ π / 2`. -/
theorem norm_sin_ge_two_div_pi_mul_norm {z : ℂ} (hz : ‖z‖ ≤ Real.pi / 2) :
    (2 / Real.pi) * ‖z‖ ≤ ‖Complex.sin z‖ := by
  have hre_le : |z.re| ≤ Real.pi / 2 := (Complex.abs_re_le_norm z).trans hz
  have hsin_lb : (2 / Real.pi) * |z.re| ≤ |Real.sin z.re| := by
    have habs : |(Real.sin |z.re|)| = |Real.sin z.re| := by
      rcases le_or_gt 0 z.re with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, Real.sin_neg, abs_neg]
    rw [← habs]
    exact (Real.mul_le_sin (abs_nonneg z.re) hre_le).trans (le_abs_self _)
  have hsinh_lb : (2 / Real.pi) * |z.im| ≤ |Real.sinh z.im| := by
    have h2pi : (2 / Real.pi : ℝ) ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
    have habs : |(Real.sinh |z.im|)| = |Real.sinh z.im| := by
      rcases le_or_gt 0 z.im with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, Real.sinh_neg, abs_neg]
    have hsh : |z.im| ≤ |Real.sinh z.im| := by
      rw [← habs]
      exact (Real.self_le_sinh_iff.mpr (abs_nonneg z.im)).trans (le_abs_self _)
    exact (mul_le_of_le_one_left (abs_nonneg _) h2pi).trans hsh
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sin_sq_eq', mul_pow, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  have hsq1 : ((2 / Real.pi) * |z.re|) ^ 2 ≤ Real.sin z.re ^ 2 := by
    rw [← sq_abs (Real.sin z.re)]
    exact pow_le_pow_left₀ (by positivity) hsin_lb 2
  have hsq2 : ((2 / Real.pi) * |z.im|) ^ 2 ≤ Real.sinh z.im ^ 2 := by
    rw [← sq_abs (Real.sinh z.im)]
    exact pow_le_pow_left₀ (by positivity) hsinh_lb 2
  rw [mul_pow, sq_abs] at hsq1 hsq2
  linarith

private lemma complex_sin_cos_add_nat_mul_pi (z : ℂ) (k : ℕ) :
    Complex.sin (z + (k : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ k * Complex.sin z ∧
    Complex.cos (z + (k : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ k * Complex.cos z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsin_pi : Complex.sin (Real.pi : ℂ) = 0 := by exact_mod_cast Real.sin_pi
    have hcos_pi : Complex.cos (Real.pi : ℂ) = -1 := by exact_mod_cast Real.cos_pi
    push_cast
    rw [show z + ((k : ℂ) + 1) * (Real.pi : ℂ) =
        (z + (k : ℂ) * (Real.pi : ℂ)) + (Real.pi : ℂ) by ring,
      Complex.sin_add _ (Real.pi : ℂ), Complex.cos_add _ (Real.pi : ℂ),
      hsin_pi, hcos_pi, ih.1, ih.2, pow_succ]
    constructor <;> ring

/-- Shift identity for `‖trigMode (modeDiff α β) (π * (z_n + w))‖`. -/
theorem norm_trigMode_modeDiff_pi_add (α β : Fin 2) (n : ℕ+) (w : ℂ) :
    ‖trigMode (modeDiff α β) ((Real.pi : ℂ) * ((asympNode α β n : ℂ) + w))‖ =
      ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  have hcos_shift : ∀ u : ℂ, Complex.cos (u - (Real.pi : ℂ) / 2) = Complex.sin u := fun u ↦ by
    rw [sub_eq_add_neg, Complex.cos_add]
    have h1 : Complex.cos (-((Real.pi : ℂ) / 2)) = 0 := by
      rw [Complex.cos_neg]; exact_mod_cast Real.cos_pi_div_two
    have h2 : Complex.sin (-((Real.pi : ℂ) / 2)) = -1 := by
      rw [Complex.sin_neg]; exact_mod_cast neg_inj.mpr Real.sin_pi_div_two
    rw [h1, h2]; ring
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
  · rw [modeDiff_zero_zero, trigMode_zero, asympNode_zero_zero, Complex.ofReal_natCast,
      show (Real.pi : ℂ) * ((n : ℂ) + w) =
        (Real.pi : ℂ) * w + ((n : ℕ) : ℂ) * (Real.pi : ℂ) by ring,
      (complex_sin_cos_add_nat_mul_pi _ (n : ℕ)).1,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  · rw [modeDiff_zero_one, trigMode_one, asympNode_zero_one]
    push_cast
    rw [show (Real.pi : ℂ) * (((n : ℕ) : ℂ) - 1 / 2 + w) =
        ((Real.pi : ℂ) * w - (Real.pi : ℂ) / 2) + ((n : ℕ) : ℂ) * (Real.pi : ℂ) by ring,
      (complex_sin_cos_add_nat_mul_pi _ (n : ℕ)).2, hcos_shift,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  · rw [modeDiff_one_zero, trigMode_one, asympNode_one_zero]
    push_cast
    rw [show (Real.pi : ℂ) * (((n : ℕ) : ℂ) - 1 / 2 + w) =
        ((Real.pi : ℂ) * w - (Real.pi : ℂ) / 2) + ((n : ℕ) : ℂ) * (Real.pi : ℂ) by ring,
      (complex_sin_cos_add_nat_mul_pi _ (n : ℕ)).2, hcos_shift,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  · rw [modeDiff_one_one, trigMode_zero, asympNode_one_one]
    have hn_eq : ((n : ℕ) : ℝ) - 1 = (((n : ℕ) - 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.cast_sub n.pos).symm
    rw [hn_eq, Complex.ofReal_natCast,
      show (Real.pi : ℂ) * ((((n : ℕ) - 1 : ℕ) : ℂ) + w) =
        (Real.pi : ℂ) * w + (((n : ℕ) - 1 : ℕ) : ℂ) * (Real.pi : ℂ) by ring,
      (complex_sin_cos_add_nat_mul_pi _ ((n : ℕ) - 1)).1,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Reflection sign relation between `trigMode β ((π - t) z_n)` and `trigMode α (t z_n)`. -/
theorem trigMode_pi_sub_mul_asympNode (α β : Fin 2) (n : ℕ+) :
    ∃ s : ℂ, ‖s‖ = 1 ∧ ∀ t : ℝ,
      trigMode β (((Real.pi - t) * asympNode α β n : ℝ) : ℂ) =
        s * trigMode α ((t * asympNode α β n : ℝ) : ℂ) := by
  have hcos_neg_half : Complex.cos (-((Real.pi : ℂ) / 2)) = 0 := by
    rw [Complex.cos_neg]; exact_mod_cast Real.cos_pi_div_two
  have hsin_neg_half : Complex.sin (-((Real.pi : ℂ) / 2)) = -1 := by
    rw [Complex.sin_neg]; exact_mod_cast neg_inj.mpr Real.sin_pi_div_two
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
  · refine ⟨(-1 : ℂ) ^ ((n : ℕ) + 1), by simp, fun t ↦ ?_⟩
    simp only [trigMode_zero, asympNode_zero_zero]
    push_cast
    rw [show ((Real.pi : ℂ) - (t : ℂ)) * ((n : ℕ) : ℂ) =
        -((t : ℂ) * ((n : ℕ) : ℂ)) + ((n : ℕ) : ℂ) * (Real.pi : ℂ) by ring,
      (complex_sin_cos_add_nat_mul_pi _ (n : ℕ)).1, Complex.sin_neg, pow_succ]
    ring
  · refine ⟨(-1 : ℂ) ^ ((n : ℕ) + 1), by simp, fun t ↦ ?_⟩
    simp only [trigMode_zero, trigMode_one, asympNode_zero_one]
    push_cast
    rw [show ((Real.pi : ℂ) - (t : ℂ)) * (((n : ℕ) : ℂ) - 1 / 2) =
        (-((t : ℂ) * (((n : ℕ) : ℂ) - 1 / 2)) + -((Real.pi : ℂ) / 2)) +
          ((n : ℕ) : ℂ) * (Real.pi : ℂ) by ring,
      (complex_sin_cos_add_nat_mul_pi _ (n : ℕ)).2, Complex.cos_add, hcos_neg_half, hsin_neg_half,
      Complex.sin_neg, pow_succ]
    ring
  · refine ⟨(-1 : ℂ) ^ ((n : ℕ) + 1), by simp, fun t ↦ ?_⟩
    simp only [trigMode_zero, trigMode_one, asympNode_one_zero]
    push_cast
    rw [show ((Real.pi : ℂ) - (t : ℂ)) * (((n : ℕ) : ℂ) - 1 / 2) =
        (-((t : ℂ) * (((n : ℕ) : ℂ) - 1 / 2)) + -((Real.pi : ℂ) / 2)) +
          ((n : ℕ) : ℂ) * (Real.pi : ℂ) by ring,
      (complex_sin_cos_add_nat_mul_pi _ (n : ℕ)).1, Complex.sin_add, hcos_neg_half, hsin_neg_half,
      Complex.cos_neg, pow_succ]
    ring
  · refine ⟨(-1 : ℂ) ^ ((n : ℕ) - 1), by simp, fun t ↦ ?_⟩
    simp only [trigMode_one, asympNode_one_one]
    have hn_eq : ((n : ℕ) : ℝ) - 1 = (((n : ℕ) - 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.cast_sub n.pos).symm
    rw [hn_eq]
    push_cast
    rw [show ((Real.pi : ℂ) - (t : ℂ)) * (((n : ℕ) - 1 : ℕ) : ℂ) =
        -((t : ℂ) * (((n : ℕ) - 1 : ℕ) : ℂ)) + (((n : ℕ) - 1 : ℕ) : ℂ) * (Real.pi : ℂ) by ring,
      (complex_sin_cos_add_nat_mul_pi _ ((n : ℕ) - 1)).2, Complex.cos_neg]

private lemma finsum_analyticOrderNatAt_unperturbed (α β : Fin 2) (c : ℂ) (R : ℝ) :
    (∑ᶠ u : ℂ, (ball c R).indicator (fun w ↦ analyticOrderNatAt (unperturbedCharFun α β) w) u) =
      {n : ℕ+ | ((asympNode α β n : ℝ) : ℂ) ^ 2 ∈ ball c R}.ncard := by
  let g : ℕ+ → ℂ := fun n ↦ ((asympNode α β n : ℝ) : ℂ) ^ 2
  have hg_inj : Function.Injective g := fun m n hmn ↦ by
    have hre : asympNode α β m ^ 2 = asympNode α β n ^ 2 := by
      have hc : (((asympNode α β m ^ 2 : ℝ) : ℂ)) = (((asympNode α β n ^ 2 : ℝ) : ℂ)) := by
        simpa [g] using hmn
      exact Complex.ofReal_injective hc
    exact asympNode_sq_injective.mp hre
  have h0_mem : Memℓp (fun n : ℕ+ ↦ g n - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2 := by
    simp only [g, sub_self]; exact zero_memℓp
  have hunp_eq : unperturbedCharFun α β = canonicalSpecProd α β g :=
    funext fun z ↦ (canonicalSpecProd_asympNodes α β z).symm
  have hord : ∀ w : ℂ, analyticOrderNatAt (unperturbedCharFun α β) w =
      {n : ℕ+ | g n = w}.ncard := fun w ↦ by
    rw [hunp_eq, analyticOrderNatAt_canonicalSpecProd h0_mem w]
  let A : Set ℕ+ := {n : ℕ+ | g n ∈ ball c R}
  have hA_fin : A.Finite := by
    by_cases hR : R ≤ 0
    · simp [A, Metric.ball_eq_empty.mpr hR]
    · push Not at hR
      let M : ℕ := Nat.ceil (Real.sqrt (‖c‖ + R) + 2)
      refine Set.Finite.of_finite_image (f := fun n : ℕ+ ↦ (n : ℕ))
        ((Finset.finite_toSet (Finset.range (M + 1))).subset ?_) PNat.coe_injective.injOn
      rintro _ ⟨n, hn, rfl⟩
      rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
      have hnorm : ‖g n‖ < ‖c‖ + R := by
        have hd : ‖g n - c‖ < R := by simpa [A, mem_ball, dist_eq_norm] using hn
        linarith [norm_sub_norm_le (g n) c]
      have hzn_sq : asympNode α β n ^ 2 < ‖c‖ + R := by
        have hgn : ‖g n‖ = asympNode α β n ^ 2 := by
          simp [g, Complex.norm_real, abs_of_nonneg (asympNode_nonneg α β n)]
        rwa [hgn] at hnorm
      have hzn_le : asympNode α β n ≤ Real.sqrt (‖c‖ + R) := by
        rw [← Real.sqrt_sq (asympNode_nonneg α β n)]
        exact Real.sqrt_le_sqrt hzn_sq.le
      have hn_sub : ((n : ℕ) : ℝ) - 1 ≤ asympNode α β n := by
        rw [asympNode_def]
        have hα : ((α : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp α.isLt
        have hβ : ((β : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp β.isLt
        linarith
      have hn_le_M : ((n : ℕ) : ℝ) ≤ (M : ℝ) :=
        (by linarith : ((n : ℕ) : ℝ) ≤ Real.sqrt (‖c‖ + R) + 2).trans (Nat.le_ceil _)
      exact_mod_cast hn_le_M
  let FA : Finset ℕ+ := hA_fin.toFinset
  let FU : Finset ℂ := FA.image g
  have hsupp : ((ball c R).indicator (fun w ↦ analyticOrderNatAt (unperturbedCharFun α β) w)
      ).support ⊆ (FU : Set ℂ) := by
    intro u hu
    rw [Function.mem_support] at hu
    by_cases hb : u ∈ ball c R
    · rw [Set.indicator_of_mem hb, hord u, ne_eq] at hu
      have hne : {n : ℕ+ | g n = u}.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.ncard_empty] at hu
        exact hu rfl
      obtain ⟨n, hn⟩ := hne
      have hgn : g n = u := hn
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨n, hA_fin.mem_toFinset.mpr (show g n ∈ ball c R by rwa [hgn]), hgn⟩
    · rw [Set.indicator_of_notMem hb] at hu; exact (hu rfl).elim
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hsum_one : ∀ u ∈ FU,
      (ball c R).indicator (fun w ↦ analyticOrderNatAt (unperturbedCharFun α β) w) u = 1 := by
    intro u hu
    obtain ⟨n, hnFA, rfl⟩ := Finset.mem_image.mp hu
    have hnb : g n ∈ ball c R := hA_fin.mem_toFinset.mp hnFA
    rw [Set.indicator_of_mem hnb, hord (g n)]
    have hset : {k : ℕ+ | g k = g n} = {n} := by
      ext k; simp [hg_inj.eq_iff]
    rw [hset, Set.ncard_singleton]
  rw [Finset.sum_congr rfl hsum_one, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_image_of_injective FA hg_inj, ← Set.ncard_coe_finset FA]
  congr 1; exact hA_fin.coe_toFinset

/-! ### 3. Isolating disks and large-contour Rouché localization -/

/-- Number of unperturbed roots inside `ball 0 (contourRadius α β N ^ 2)`. -/
def contourCount (α β : Fin 2) (N : ℕ+) : ℕ+ :=
  if α = 1 ∧ β = 1 then N + 1 else N

theorem contourCount_def (α β : Fin 2) (N : ℕ+) :
    contourCount α β N = if α = 1 ∧ β = 1 then N + 1 else N := by rfl

/-- Isolating disk `ball (z_n^2) (z_n / 2)` around the $n$-th unperturbed root. -/
noncomputable def isolBall (α β : Fin 2) (n : ℕ+) : Set ℂ :=
  ball (((asympNode α β n : ℝ) : ℂ) ^ 2) (asympNode α β n / 2)

theorem isolBall_def (α β : Fin 2) (n : ℕ+) :
    isolBall α β n = ball (((asympNode α β n : ℝ) : ℂ) ^ 2) (asympNode α β n / 2) := by rfl

/-- Characterization `n ≤ contourCount α β N ↔ z_n ≤ R_N - 1 / 2`. -/
theorem asympNode_le_contourRadius_sub_half {α β : Fin 2} {N n : ℕ+} :
    n ≤ contourCount α β N ↔ asympNode α β n ≤ contourRadius α β N - 1 / 2 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl <;>
    simp only [contourCount, contourRadius_def, asympNode_zero_zero, asympNode_zero_one,
      asympNode_one_zero, asympNode_one_one, h01, h10, and_self, and_false, false_and,
      ↓reduceIte, ← PNat.coe_le_coe, PNat.add_coe, PNat.val_ofNat]
  · constructor <;> intro h
    · have hc : ((n : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    · exact_mod_cast (by linarith : ((n : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ))
  · constructor <;> intro h
    · have hc : ((n : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    · exact_mod_cast (by linarith : ((n : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ))
  · constructor <;> intro h
    · have hc : ((n : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    · exact_mod_cast (by linarith : ((n : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ))
  · constructor <;> intro h
    · have hc : ((n : ℕ) : ℝ) ≤ (((N : ℕ) + 1 : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at hc; linarith
    · have hc : ((n : ℕ) : ℝ) ≤ (((N : ℕ) + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast hc

/-- Characterization `contourCount α β N < n ↔ R_N + 1 / 2 ≤ z_n`. -/
theorem contourRadius_add_half_le_asympNode {α β : Fin 2} {N n : ℕ+} :
    contourCount α β N < n ↔ contourRadius α β N + 1 / 2 ≤ asympNode α β n := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl <;>
    simp only [contourCount, contourRadius_def, asympNode_zero_zero, asympNode_zero_one,
      asympNode_one_zero, asympNode_one_one, h01, h10, and_self, and_false, false_and,
      ↓reduceIte, ← PNat.coe_lt_coe, PNat.add_coe, PNat.val_ofNat]
  · constructor <;> intro h
    · have hc : ((N : ℕ) : ℝ) + 1 ≤ ((n : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      linarith
    · exact Nat.lt_of_succ_le
        (by exact_mod_cast (by push_cast; linarith : (((N : ℕ) + 1 : ℕ) : ℝ) ≤ (n : ℝ)))
  · constructor <;> intro h
    · have hc : ((N : ℕ) : ℝ) + 1 ≤ ((n : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      linarith
    · exact Nat.lt_of_succ_le
        (by exact_mod_cast (by push_cast; linarith : (((N : ℕ) + 1 : ℕ) : ℝ) ≤ (n : ℝ)))
  · constructor <;> intro h
    · have hc : ((N : ℕ) : ℝ) + 1 ≤ ((n : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      linarith
    · exact Nat.lt_of_succ_le
        (by exact_mod_cast (by push_cast; linarith : (((N : ℕ) + 1 : ℕ) : ℝ) ≤ (n : ℝ)))
  · constructor <;> intro h
    · have hc : ((N : ℕ) : ℝ) + 2 ≤ ((n : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      linarith
    · exact Nat.lt_of_succ_le
        (by exact_mod_cast (by push_cast; linarith : (((N : ℕ) + 1 + 1 : ℕ) : ℝ) ≤ (n : ℝ)))

private lemma ncard_asympNode_sq_mem_contourBall (α β : Fin 2) (N : ℕ+) :
    {n : ℕ+ | ((asympNode α β n : ℝ) : ℂ) ^ 2 ∈ ball 0 (contourRadius α β N ^ 2)}.ncard =
      (contourCount α β N : ℕ) := by
  have hR_pos : 0 < contourRadius α β N := lt_of_lt_of_le zero_lt_one (one_le_contourRadius α β N)
  have hset : {n : ℕ+ | ((asympNode α β n : ℝ) : ℂ) ^ 2 ∈ ball 0 (contourRadius α β N ^ 2)} =
      {n : ℕ+ | n ≤ contourCount α β N} := by
    ext n
    simp only [Set.mem_ofPred_eq, mem_ball, dist_zero_right, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (asympNode_nonneg α β n)]
    constructor
    · intro hlt
      by_contra hnot
      have hge := contourRadius_add_half_le_asympNode.mp (lt_of_not_ge hnot)
      nlinarith [asympNode_nonneg α β n]
    · intro hle
      have h1 := asympNode_le_contourRadius_sub_half.mp hle
      nlinarith [asympNode_nonneg α β n]
  rw [hset]
  let M : ℕ := (contourCount α β N : ℕ)
  let S : Finset ℕ := (Finset.range M).image Nat.succ
  have himg : ((fun n : ℕ+ ↦ (n : ℕ)) '' {n : ℕ+ | n ≤ contourCount α β N}) = (S : Set ℕ) := by
    ext k; simp only [S, Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image,
      Finset.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, hn, rfl⟩
      have hnM : (n : ℕ) ≤ M := hn
      have hpos := n.pos
      exact ⟨(n : ℕ) - 1, by omega, Nat.sub_add_cancel hpos⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j + 1, Nat.succ_pos j⟩, Nat.succ_le_of_lt hj, rfl⟩
  rw [← Set.ncard_image_of_injective _ PNat.coe_injective, himg, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ Nat.succ_injective, Finset.card_range]

private lemma ncard_asympNode_sq_mem_isolBall (α β : Fin 2) {n : ℕ+} (hn : 3 ≤ (n : ℕ)) :
    {k : ℕ+ | ((asympNode α β k : ℝ) : ℂ) ^ 2 ∈ isolBall α β n}.ncard = 1 := by
  have hzn2 : (2 : ℝ) ≤ asympNode α β n := by
    rw [asympNode_def]
    have hnR : (3 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast hn
    have hα : ((α : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp α.isLt
    have hβ : ((β : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp β.isLt
    linarith
  have hset : {k : ℕ+ | ((asympNode α β k : ℝ) : ℂ) ^ 2 ∈ isolBall α β n} = {n} := by
    ext k
    simp only [isolBall, Set.mem_ofPred_eq, mem_ball, dist_eq_norm, Set.mem_singleton_iff]
    constructor
    · intro hlt
      by_contra hne
      have hdiff1 : 1 ≤ |asympNode α β k - asympNode α β n| := by
        rw [asympNode_def, asympNode_def,
          show ((k : ℕ) : ℝ) - (((α : ℕ) : ℝ) + ((β : ℕ) : ℝ)) / 2 -
            (((n : ℕ) : ℝ) - (((α : ℕ) : ℝ) + ((β : ℕ) : ℝ)) / 2) =
            ((k : ℕ) : ℝ) - ((n : ℕ) : ℝ) by ring]
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have hc : ((k : ℕ) : ℝ) + 1 ≤ ((n : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hlt'
          rw [abs_of_neg (by linarith)]; linarith
        · have hc : ((n : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hgt'
          rw [abs_of_pos (by linarith)]; linarith
      have hnorm : ‖((asympNode α β k : ℝ) : ℂ) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2‖ =
          |asympNode α β k - asympNode α β n| * (asympNode α β k + asympNode α β n) := by
        have hc : ((asympNode α β k : ℝ) : ℂ) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2 =
            (((asympNode α β k ^ 2 - asympNode α β n ^ 2 : ℝ)) : ℂ) := by push_cast; ring
        rw [hc, Complex.norm_real, Real.norm_eq_abs,
          show asympNode α β k ^ 2 - asympNode α β n ^ 2 =
            (asympNode α β k - asympNode α β n) * (asympNode α β k + asympNode α β n) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (asympNode_nonneg α β k) (asympNode_nonneg α β n))]
      rw [hnorm] at hlt
      nlinarith [asympNode_nonneg α β k]
    · rintro rfl; simp; linarith
  rw [hset, Set.ncard_singleton]

/-- Inclusion, exterior separation, and pairwise disjointness of `isolBall α β n`. -/
theorem isolBall_geometry (α β : Fin 2) :
    (∀ {N n : ℕ+}, 3 ≤ (n : ℕ) → n ≤ contourCount α β N →
      isolBall α β n ⊆ ball 0 (contourRadius α β N ^ 2)) ∧
    (∀ {N n : ℕ+}, contourCount α β N < n →
      ∀ μ ∈ isolBall α β n, contourRadius α β N ^ 2 < ‖μ‖) ∧
    (∀ {m n : ℕ+}, 3 ≤ (m : ℕ) → 3 ≤ (n : ℕ) → m ≠ n →
      Disjoint (isolBall α β m) (isolBall α β n)) := by
  refine ⟨fun {N n} _ hle μ hμ ↦ ?_, fun {N n} hgt μ hμ ↦ ?_,
    fun {m n} hm hn hne ↦ Set.disjoint_left.mpr fun μ hμm hμn ↦ ?_⟩
  · have h1 := asympNode_le_contourRadius_sub_half.mp hle
    have hR := one_le_contourRadius α β N
    have hd : ‖μ - ((asympNode α β n : ℝ) : ℂ) ^ 2‖ < asympNode α β n / 2 := by
      simpa [isolBall, mem_ball, dist_eq_norm] using hμ
    have hc_norm : ‖((asympNode α β n : ℝ) : ℂ) ^ 2‖ = asympNode α β n ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (asympNode_nonneg α β n)]
    have htri := norm_le_norm_sub_add μ (((asympNode α β n : ℝ) : ℂ) ^ 2)
    rw [hc_norm] at htri
    rw [mem_ball, dist_zero_right]
    nlinarith [asympNode_nonneg α β n]
  · have h1 := contourRadius_add_half_le_asympNode.mp hgt
    have hR := one_le_contourRadius α β N
    have hd : ‖μ - ((asympNode α β n : ℝ) : ℂ) ^ 2‖ < asympNode α β n / 2 := by
      simpa [isolBall, mem_ball, dist_eq_norm] using hμ
    have hc_norm : ‖((asympNode α β n : ℝ) : ℂ) ^ 2‖ = asympNode α β n ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (asympNode_nonneg α β n)]
    have htri := norm_le_norm_sub_add (((asympNode α β n : ℝ) : ℂ) ^ 2) μ
    rw [hc_norm, norm_sub_rev] at htri
    nlinarith
  · have hdm : ‖μ - ((asympNode α β m : ℝ) : ℂ) ^ 2‖ < asympNode α β m / 2 := by
      simpa [isolBall, mem_ball, dist_eq_norm] using hμm
    have hdn : ‖μ - ((asympNode α β n : ℝ) : ℂ) ^ 2‖ < asympNode α β n / 2 := by
      simpa [isolBall, mem_ball, dist_eq_norm] using hμn
    have hsep : asympNode α β m + asympNode α β n ≤
        ‖((asympNode α β m : ℝ) : ℂ) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2‖ := by
      have hc : ((asympNode α β m : ℝ) : ℂ) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2 =
          (((asympNode α β m ^ 2 - asympNode α β n ^ 2 : ℝ)) : ℂ) := by push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_eq_abs,
        show asympNode α β m ^ 2 - asympNode α β n ^ 2 =
          (asympNode α β m - asympNode α β n) * (asympNode α β m + asympNode α β n) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (asympNode_nonneg α β m) (asympNode_nonneg α β n))]
      have hd1 : 1 ≤ |asympNode α β m - asympNode α β n| := by
        rw [asympNode_def, asympNode_def,
          show ((m : ℕ) : ℝ) - (((α : ℕ) : ℝ) + ((β : ℕ) : ℝ)) / 2 -
            (((n : ℕ) : ℝ) - (((α : ℕ) : ℝ) + ((β : ℕ) : ℝ)) / 2) =
            ((m : ℕ) : ℝ) - ((n : ℕ) : ℝ) by ring]
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have hc' : ((m : ℕ) : ℝ) + 1 ≤ ((n : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hlt'
          rw [abs_of_neg (by linarith)]; linarith
        · have hc' : ((n : ℕ) : ℝ) + 1 ≤ ((m : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hgt'
          rw [abs_of_pos (by linarith)]; linarith
      nlinarith [asympNode_nonneg α β m, asympNode_nonneg α β n]
    have htri : ‖((asympNode α β m : ℝ) : ℂ) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2‖ ≤
        ‖μ - ((asympNode α β m : ℝ) : ℂ) ^ 2‖ + ‖μ - ((asympNode α β n : ℝ) : ℂ) ^ 2‖ := by
      have hid : ((asympNode α β m : ℝ) : ℂ) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2 =
          (μ - ((asympNode α β n : ℝ) : ℂ) ^ 2) - (μ - ((asympNode α β m : ℝ) : ℂ) ^ 2) := by ring
      rw [hid]; exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    linarith [asympNode_nonneg α β m, asympNode_nonneg α β n]

/-- Every `μ : ℂ` admits a square root `ρ` with `0 ≤ ρ.re`. -/
theorem exists_sq_re_nonneg (μ : ℂ) : ∃ ρ : ℂ, ρ ^ 2 = μ ∧ 0 ≤ ρ.re := by
  by_cases h0 : μ = 0
  · subst h0; exact ⟨0, by simp, le_rfl⟩
  · let ρ₀ : ℂ := Complex.exp (Complex.log μ / 2)
    have hsq : ρ₀ ^ 2 = μ := by
      rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log μ / 2) = Complex.log μ by ring,
        Complex.exp_log h0]
    rcases le_or_gt 0 ρ₀.re with hre | hre
    · exact ⟨ρ₀, hsq, hre⟩
    · exact ⟨-ρ₀, by rw [neg_sq, hsq], by simp [hre.le]⟩

private lemma unique_simple_zero_of_finsum_eq_one {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf_nzero : f ≠ 0) {B : Set ℂ} (hfin : {u ∈ B | f u = 0}.Finite)
    (hsum : (∑ᶠ u : ℂ, B.indicator (fun w ↦ analyticOrderNatAt f w) u) = 1) :
    (∃! μ : ℂ, μ ∈ B ∧ f μ = 0) ∧
    (∀ μ ∈ B, f μ = 0 → analyticOrderNatAt f μ = 1) := by
  have hf_ana : AnalyticOnNhd ℂ f univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
  have hntop : ∀ u : ℂ, analyticOrderAt f u ≠ ⊤ := fun u ht ↦ by
    have hzero : f = 0 := funext fun z ↦
      (hf_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (mem_univ u) (analyticOrderAt_eq_top.mp ht)) (mem_univ z)
    exact hf_nzero hzero
  have hpos_iff : ∀ u : ℂ, f u = 0 ↔ 1 ≤ analyticOrderNatAt f u := fun u ↦ by
    constructor
    · intro hfu
      by_contra hlt
      have h0 : analyticOrderNatAt f u = 0 := by omega
      have ha0 : analyticOrderAt f u = 0 := by
        rw [← Nat.cast_analyticOrderNatAt (hntop u), h0, Nat.cast_zero]
      exact ((hf_ana u trivial).analyticOrderAt_eq_zero.mp ha0) hfu
    · intro h1
      exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (by omega)
  let FS : Finset ℂ := hfin.toFinset
  have hsupp : (B.indicator (fun w ↦ analyticOrderNatAt f w)).support ⊆ (FS : Set ℂ) := by
    intro u hu
    rw [Function.mem_support] at hu
    by_cases hb : u ∈ B
    · rw [Set.indicator_of_mem hb] at hu
      exact Finset.mem_coe.mpr (hfin.mem_toFinset.mpr ⟨hb, (hpos_iff u).mpr (by omega)⟩)
    · rw [Set.indicator_of_notMem hb] at hu; exact (hu rfl).elim
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hsum
  have hind_eq : ∀ u ∈ FS, B.indicator (fun w ↦ analyticOrderNatAt f w) u =
      analyticOrderNatAt f u := fun u hu ↦
    Set.indicator_of_mem (hfin.mem_toFinset.mp hu).1 _
  rw [Finset.sum_congr rfl hind_eq] at hsum
  have hFS_ne : FS.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum
    omega
  obtain ⟨μ₀, hμ₀FS⟩ := hFS_ne
  have huniq : ∀ μ ∈ FS, μ = μ₀ := fun μ hμFS ↦ by
    by_contra hne
    have hpair : ({μ, μ₀} : Finset ℂ) ⊆ FS := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hμFS
      · exact (Finset.mem_singleton.mp hx') ▸ hμ₀FS
    have hle := Finset.sum_le_sum_of_subset (f := fun u ↦ analyticOrderNatAt f u) hpair
    rw [Finset.sum_pair hne, hsum] at hle
    have h1 := (hpos_iff μ).mp (hfin.mem_toFinset.mp hμFS).2
    have h2 := (hpos_iff μ₀).mp (hfin.mem_toFinset.mp hμ₀FS).2
    omega
  have hFS_eq : FS = {μ₀} := by
    ext x; simp only [Finset.mem_singleton]
    exact ⟨fun hx ↦ huniq x hx, fun h ↦ h ▸ hμ₀FS⟩
  rw [hFS_eq, Finset.sum_singleton] at hsum
  refine ⟨⟨μ₀, hfin.mem_toFinset.mp hμ₀FS, fun μ hμ ↦ huniq μ (hfin.mem_toFinset.mpr hμ)⟩,
    fun μ hμB hμ0 ↦ ?_⟩
  have heq : μ = μ₀ := huniq μ (hfin.mem_toFinset.mpr ⟨hμB, hμ0⟩)
  rwa [heq]

/-- Rouché threshold simultaneously localizing large contours and isolating disks. -/
theorem exists_rouche_isolating_threshold (q : PotentialL2) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) (α β : Fin 2) :
    ∃ N₀ : ℕ+, 4 ≤ (N₀ : ℕ) ∧
      (∀ N : ℕ+, N₀ ≤ N →
        {u ∈ ball 0 (contourRadius α β N ^ 2) | charFun q a α β u = 0}.Finite ∧
        (∀ z ∈ sphere 0 (contourRadius α β N ^ 2), charFun q a α β z ≠ 0) ∧
        (∑ᶠ u : ℂ, (ball 0 (contourRadius α β N ^ 2)).indicator
          (fun w ↦ analyticOrderNatAt (charFun q a α β) w) u) = (contourCount α β N : ℕ)) ∧
      (∀ n : ℕ+, contourCount α β N₀ < n →
        ∃! μ : ℂ, μ ∈ isolBall α β n ∧ charFun q a α β μ = 0) ∧
      (∀ n : ℕ+, contourCount α β N₀ < n →
        ∀ μ ∈ isolBall α β n, charFun q a α β μ = 0 →
          analyticOrderNatAt (charFun q a α β) μ = 1) := by
  let W : PotentialL2 := kernelW q a α β
  have hW0 : α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t = 0 :=
    fun hα hβ ↦ by subst hα hβ; exact integral_kernelW_eq_zero ha q
  have hf_eq : charFun q a α β = charFunFromW α β W :=
    funext fun μ ↦ charFun_eq_charFunFromW q ha α β μ
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_charFunFromW_div_unperturbed_contour_bound α β
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_charFunFromW_sub_bound (1 / 2) α β
  let K : ℕ := Nat.ceil (max (C₁ * ‖W‖) (6 * C₂ * ‖W‖)) + 4
  let N₀ : ℕ+ := ⟨K, by dsimp [K]; omega⟩
  have hN₀_ge4 : 4 ≤ (N₀ : ℕ) := by dsimp [N₀, K]; omega
  refine ⟨N₀, hN₀_ge4, fun N hN ↦ ?_, ?_⟩
  · have hRN_gt : C₁ * ‖W‖ < contourRadius α β N := by
      have h1 : C₁ * ‖W‖ ≤ max (C₁ * ‖W‖) (6 * C₂ * ‖W‖) := le_max_left _ _
      have h2 : max (C₁ * ‖W‖) (6 * C₂ * ‖W‖) < ((N₀ : ℕ) : ℝ) := by
        dsimp [N₀, K]; push_cast
        linarith [Nat.le_ceil (max (C₁ * ‖W‖) (6 * C₂ * ‖W‖))]
      have h3 : ((N₀ : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast hN
      have h4 : ((N : ℕ) : ℝ) ≤ contourRadius α β N := by
        rw [contourRadius_def]; split_ifs <;> linarith
      linarith
    have hR_pos : 0 < contourRadius α β N ^ 2 := by
      have := one_le_contourRadius α β N; positivity
    have hstrict : ∀ z ∈ sphere (0 : ℂ) (contourRadius α β N ^ 2),
        ‖charFun q a α β z - unperturbedCharFun α β z‖ < ‖unperturbedCharFun α β z‖ := by
      intro z hz
      obtain ⟨hunp_ne, hdiv⟩ := hC₁ W hW0 N z hz
      have hunp_pos : 0 < ‖unperturbedCharFun α β z‖ := norm_pos_iff.mpr hunp_ne
      have hid : charFun q a α β z - unperturbedCharFun α β z =
          (charFunFromW α β W z / unperturbedCharFun α β z - 1) * unperturbedCharFun α β z := by
        rw [hf_eq]; field_simp [hunp_ne]
      rw [hid, norm_mul]
      have hlt1 : ‖charFunFromW α β W z / unperturbedCharFun α β z - 1‖ < 1 :=
        hdiv.trans_lt ((div_lt_one (lt_of_le_of_lt (by positivity) hRN_gt)).mpr hRN_gt)
      calc ‖charFunFromW α β W z / unperturbedCharFun α β z - 1‖ * ‖unperturbedCharFun α β z‖
          < 1 * ‖unperturbedCharFun α β z‖ := mul_lt_mul_of_pos_right hlt1 hunp_pos
        _ = ‖unperturbedCharFun α β z‖ := one_mul _
    have hrouche := rouche_analyticOrderNatAt_sum (differentiable_charFun q ha α β)
      (differentiable_unperturbedCharFun α β) hR_pos hstrict
    refine ⟨hrouche.1, fun z hz hfz ↦ ?_, ?_⟩
    · have h := hstrict z hz; rw [hfz, zero_sub, norm_neg] at h; exact lt_irrefl _ h
    · rw [hrouche.2, finsum_analyticOrderNatAt_unperturbed, ncard_asympNode_sq_mem_contourBall]
  · have hisol_strict : ∀ n : ℕ+, contourCount α β N₀ < n →
        ∀ μ ∈ sphere (((asympNode α β n : ℝ) : ℂ) ^ 2) (asympNode α β n / 2),
          ‖charFun q a α β μ - unperturbedCharFun α β μ‖ < ‖unperturbedCharFun α β μ‖ := by
      intro n hn μ hμ
      have hn_ge4 : 4 ≤ (n : ℕ) := by
        have hcc : (N₀ : ℕ) ≤ (contourCount α β N₀ : ℕ) := by
          dsimp [contourCount]; split_ifs <;> [simp; exact le_rfl]
        have hlt : (contourCount α β N₀ : ℕ) < (n : ℕ) := hn
        omega
      have hnR_ge4 : (4 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast hn_ge4
      have hzn_lb : ((n : ℕ) : ℝ) - 1 ≤ asympNode α β n := by
        rw [asympNode_def]
        have hα : ((α : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp α.isLt
        have hβ : ((β : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp β.isLt
        linarith
      have hzn_pos : 0 < asympNode α β n := by linarith
      obtain ⟨ρ, rfl, hρ_re⟩ := exists_sq_re_nonneg μ
      have hd_sph : ‖ρ ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2‖ = asympNode α β n / 2 := by
        simpa [mem_sphere, dist_eq_norm] using hμ
      have hsum_lb : asympNode α β n ≤ ‖ρ + (asympNode α β n : ℂ)‖ := by
        have hre : (ρ + (asympNode α β n : ℂ)).re = ρ.re + asympNode α β n := by simp
        calc asympNode α β n ≤ ρ.re + asympNode α β n := by linarith
          _ ≤ |ρ.re + asympNode α β n| := le_abs_self _
          _ ≤ ‖ρ + (asympNode α β n : ℂ)‖ := hre ▸ Complex.abs_re_le_norm _
      have hsum_pos : 0 < ‖ρ + (asympNode α β n : ℂ)‖ := lt_of_lt_of_le hzn_pos hsum_lb
      have hprod : ‖ρ - (asympNode α β n : ℂ)‖ * ‖ρ + (asympNode α β n : ℂ)‖ =
          asympNode α β n / 2 := by
        rw [← norm_mul, show (ρ - (asympNode α β n : ℂ)) * (ρ + (asympNode α β n : ℂ)) =
          ρ ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2 by ring, hd_sph]
      have hw_ub : ‖ρ - (asympNode α β n : ℂ)‖ ≤ 1 / 2 := by
        have h1 : ‖ρ - (asympNode α β n : ℂ)‖ * asympNode α β n ≤ asympNode α β n / 2 :=
          (mul_le_mul_of_nonneg_left hsum_lb (norm_nonneg _)).trans_eq hprod
        nlinarith
      have hρ_ub : ‖ρ‖ ≤ 2 * asympNode α β n := by
        have hz_norm : ‖(asympNode α β n : ℂ)‖ = asympNode α β n := by
          rw [Complex.norm_real, Real.norm_of_nonneg hzn_pos.le]
        have htri := norm_le_norm_sub_add ρ (asympNode α β n : ℂ)
        linarith
      have hρ_lb : ((n : ℕ) : ℝ) / 2 ≤ ‖ρ‖ := by
        have hz_norm : ‖(asympNode α β n : ℂ)‖ = asympNode α β n := by
          rw [Complex.norm_real, Real.norm_of_nonneg hzn_pos.le]
        have htri := norm_le_norm_sub_add (asympNode α β n : ℂ) ρ
        rw [norm_sub_rev, hz_norm] at htri
        linarith
      have hρ_ne : ρ ≠ 0 := norm_ne_zero_iff.mp (by linarith : (0 : ℝ) < ‖ρ‖).ne'
      have hsum_ub : ‖ρ + (asympNode α β n : ℂ)‖ ≤ 3 * asympNode α β n := by
        have hz_norm : ‖(asympNode α β n : ℂ)‖ = asympNode α β n := by
          rw [Complex.norm_real, Real.norm_of_nonneg hzn_pos.le]
        have htri := norm_add_le ρ (asympNode α β n : ℂ)
        linarith
      have hw_lb : 1 / 6 ≤ ‖ρ - (asympNode α β n : ℂ)‖ := by
        have h1 : asympNode α β n / 2 ≤ ‖ρ - (asympNode α β n : ℂ)‖ * (3 * asympNode α β n) :=
          hprod.symm.trans_le (mul_le_mul_of_nonneg_left hsum_ub (norm_nonneg _))
        nlinarith
      set w : ℂ := ρ - (asympNode α β n : ℂ)
      have htrig_lb : 1 / 3 ≤ ‖trigMode (modeDiff α β) ((Real.pi : ℂ) * ρ)‖ := by
        rw [show ρ = (asympNode α β n : ℂ) + w by simp [w], norm_trigMode_modeDiff_pi_add]
        have hπw : ‖(Real.pi : ℂ) * w‖ ≤ Real.pi / 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
          nlinarith [Real.pi_pos]
        have hsin := norm_sin_ge_two_div_pi_mul_norm hπw
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hsin
        have h2w : 2 * ‖w‖ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
          calc 2 * ‖w‖ = (2 / Real.pi) * (Real.pi * ‖w‖) := by
                field_simp [Real.pi_pos.ne']
            _ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := hsin
        linarith
      have hunp_scaled : (1 / 6) * ((n : ℕ) : ℝ) ≤
          (((n : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ))) * ‖unperturbedCharFun α β (ρ ^ 2)‖ := by
        rw [unperturbedCharFun_sq_of_ne_zero α β hρ_ne, norm_div, norm_mul, norm_pow, norm_neg,
          norm_one, one_pow, one_mul]
        have hρ_ub_n : ‖ρ‖ ≤ 2 * ((n : ℕ) : ℝ) := hρ_ub.trans (by linarith [asympNode_le_nat α β n])
        have hρ_pos : 0 < ‖ρ‖ := by linarith
        rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
        · rw [show (2 - ((0 : Fin 2) : ℕ) - ((0 : Fin 2) : ℕ)) = 2 by decide,
            show (1 : ℤ) - (((0 : Fin 2) : ℕ) : ℤ) - (((0 : Fin 2) : ℕ) : ℤ) = 1 by decide,
            zpow_one]
          calc (1 / 6) * ((n : ℕ) : ℝ)
              = ((n : ℕ) : ℝ) ^ 2 * ((1 / 3) / (2 * ((n : ℕ) : ℝ))) := by
                field_simp; ring
            _ ≤ ((n : ℕ) : ℝ) ^ 2 *
                  (‖trigMode (modeDiff 0 0) ((Real.pi : ℂ) * ρ)‖ / ‖ρ‖) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div₀ (by positivity) htrig_lb hρ_pos hρ_ub_n) (by positivity)
        · rw [show (2 - ((0 : Fin 2) : ℕ) - ((1 : Fin 2) : ℕ)) = 1 by decide,
            show (1 : ℤ) - (((0 : Fin 2) : ℕ) : ℤ) - (((1 : Fin 2) : ℕ) : ℤ) = 0 by decide,
            pow_one, zpow_zero, norm_one, div_one]
          nlinarith
        · rw [show (2 - ((1 : Fin 2) : ℕ) - ((0 : Fin 2) : ℕ)) = 1 by decide,
            show (1 : ℤ) - (((1 : Fin 2) : ℕ) : ℤ) - (((0 : Fin 2) : ℕ) : ℤ) = 0 by decide,
            pow_one, zpow_zero, norm_one, div_one]
          nlinarith
        · rw [show (2 - ((1 : Fin 2) : ℕ) - ((1 : Fin 2) : ℕ)) = 0 by decide,
            show (1 : ℤ) - (((1 : Fin 2) : ℕ) : ℤ) - (((1 : Fin 2) : ℕ) : ℤ) = -1 by decide,
            pow_zero, one_mul, zpow_neg_one, norm_inv, div_inv_eq_mul]
          nlinarith
      have h0_mean : α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, ((0 : PotentialL2) : ℝ → ℂ) t = 0 :=
        fun _ _ ↦ by
          simpa using integral_potentialL2_zero_mul (left_mem_Icc.mpr Real.pi_pos.le)
            (right_mem_Icc.mpr Real.pi_pos.le) (fun _ ↦ 1)
      have hpert := hC₂ W 0 hW0 h0_mean n ρ hw_ub
      rw [sub_zero, charFunFromW_zero, ← hf_eq] at hpert
      have hpow_pos : (0 : ℝ) < (((n : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ))) := by positivity
      have hpert_scaled : (((n : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ))) *
          ‖charFun q a α β (ρ ^ 2) - unperturbedCharFun α β (ρ ^ 2)‖ ≤ C₂ * ‖W‖ := by
        calc (((n : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ))) *
              ‖charFun q a α β (ρ ^ 2) - unperturbedCharFun α β (ρ ^ 2)‖
            ≤ (((n : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ))) *
                (C₂ / (((n : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ))) * ‖W‖) :=
              mul_le_mul_of_nonneg_left hpert hpow_pos.le
          _ = C₂ * ‖W‖ := by field_simp [hpow_pos.ne']
      have hCW_lt : C₂ * ‖W‖ < (1 / 6) * ((n : ℕ) : ℝ) := by
        have h1 : 6 * C₂ * ‖W‖ ≤ max (C₁ * ‖W‖) (6 * C₂ * ‖W‖) := le_max_right _ _
        have h2 : max (C₁ * ‖W‖) (6 * C₂ * ‖W‖) < ((N₀ : ℕ) : ℝ) := by
          dsimp [N₀, K]; push_cast
          linarith [Nat.le_ceil (max (C₁ * ‖W‖) (6 * C₂ * ‖W‖))]
        have hcc : ((N₀ : ℕ) : ℝ) < ((n : ℕ) : ℝ) := by
          have hle_cc : (N₀ : ℕ) ≤ (contourCount α β N₀ : ℕ) := by
            dsimp [contourCount]; split_ifs <;> [simp; exact le_rfl]
          exact_mod_cast lt_of_le_of_lt hle_cc hn
        linarith
      exact lt_of_mul_lt_mul_left (hpert_scaled.trans_lt (hCW_lt.trans_le hunp_scaled)) hpow_pos.le
    have hboth : ∀ n : ℕ+, contourCount α β N₀ < n →
        (∃! μ : ℂ, μ ∈ isolBall α β n ∧ charFun q a α β μ = 0) ∧
        (∀ μ ∈ isolBall α β n, charFun q a α β μ = 0 →
          analyticOrderNatAt (charFun q a α β) μ = 1) := by
      intro n hn
      have hn_ge3 : 3 ≤ (n : ℕ) := by
        have hle_cc : (N₀ : ℕ) ≤ (contourCount α β N₀ : ℕ) := by
          dsimp [contourCount]; split_ifs <;> [simp; exact le_rfl]
        have hlt : (contourCount α β N₀ : ℕ) < (n : ℕ) := hn
        omega
      have hrad_pos : 0 < asympNode α β n / 2 := by
        rw [asympNode_def]
        have hnR : (3 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast hn_ge3
        have hα : ((α : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp α.isLt
        have hβ : ((β : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp β.isLt
        linarith
      obtain ⟨hfin, hsum⟩ := rouche_analyticOrderNatAt_sum (differentiable_charFun q ha α β)
        (differentiable_unperturbedCharFun α β) hrad_pos (hisol_strict n hn)
      rw [finsum_analyticOrderNatAt_unperturbed,
        show ball (((asympNode α β n : ℝ) : ℂ) ^ 2) (asympNode α β n / 2) = isolBall α β n from rfl,
        ncard_asympNode_sq_mem_isolBall α β hn_ge3] at hsum
      exact unique_simple_zero_of_finsum_eq_one (differentiable_charFun q ha α β)
        (charFun_ne_zero q ha α β) hfin hsum
    exact ⟨fun n hn ↦ (hboth n hn).1, fun n hn ↦ (hboth n hn).2⟩

end Papers.arxiv_2304_02090
end
