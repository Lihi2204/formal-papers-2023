module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v1), https://arxiv.org/abs/2305.18155v1, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.CriticalAsymptoticsComplex
import PaperLib.Analysis.LaplaceTransform.Quadrant.Monomial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Complex Half-Plane Laplace Estimates for `auxF` and `auxA` (`arXiv:2305.18155v1`)

Complex right half-plane $\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$ holomorphicity, small-`z`
singularity expansions with derivative bounds, and large-`z` integration-by-parts asymptotics:

- `differentiableOn_laplaceTransform_auxF`, `differentiableOn_laplaceTransform_auxA`
- `laplaceTransform_auxF_small_z_asymp`, `laplaceTransform_auxA_small_z_asymp_low`,
  `laplaceTransform_auxA_small_z_asymp_mid`
- `laplaceTransform_auxF_large_z_bounds`, `laplaceTransform_auxA_large_z_asymp`
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology

private lemma integrableOn_auxF_zero {d : ℝ} (hd2 : 2 < d) :
    IntegrableOn (auxF d) (Set.Ioi 0) := by
  simpa using integrableOn_pow_mul_auxF (d := d) (i := 0) (by norm_num; linarith)

private lemma integrableOn_auxA_zero {d α : ℝ} (hd_lo : 2 - α < d) (hα1 : -1 < α)
    (hα0 : α < 0) : IntegrableOn (auxA d α) (Set.Ioi 0) := by
  simpa using integrableOn_pow_mul_auxA (d := d) (i := 0) hα1 hα0 (by norm_num; linarith)

private lemma norm_laplace_integral_le_integral_abs {ψ : ℝ → ℝ}
    (hψ_int : IntegrableOn ψ (Set.Ioi 0)) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (ψ t : ℂ)‖ ≤
      ∫ t in Set.Ioi (0 : ℝ), |ψ t| := by
  refine (norm_integral_le_integral_norm _).trans ?_
  refine setIntegral_mono_on (integrableOn_cexp_neg_mul_of_integrableOn hz hψ_int).norm
    hψ_int.norm measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (norm_cexp_neg_mul_le_one hz ht.le)

/-- Holomorphicity of $\mathcal{L}\{f\}(z)$ on $\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$. -/
theorem differentiableOn_laplaceTransform_auxF {d : ℝ} (hd : 0 ≤ d) :
    DifferentiableOn ℂ (LaplaceTransform.laplaceTransform (auxF d)) {z : ℂ | 0 < z.re} :=
  differentiableOn_laplaceTransform_of_bdd (continuous_auxF d)
    ⟨1, one_pos, fun t ht => by rw [abs_of_pos (auxF_pos d t)]; exact auxF_le_one hd ht⟩

/-- Holomorphicity of $\mathcal{L}\{A\}(z)$ on $\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$. -/
theorem differentiableOn_laplaceTransform_auxA {d α : ℝ} (hd : 1 ≤ d) (hα1 : -1 < α)
    (hα0 : α < 0) :
    DifferentiableOn ℂ (LaplaceTransform.laplaceTransform (auxA d α)) {z : ℂ | 0 < z.re} :=
  differentiableOn_laplaceTransform_of_bdd (continuous_auxA d hα1)
    ⟨1, one_pos, fun t ht => by
      rw [abs_of_pos (auxA_pos d hα1 hα0 t)]; exact auxA_le_one hd hα1 hα0 ht⟩

/-- Small-`z` expansion and derivative bound for $\mathcal{L}\{f\}(z)$ when $2 < d < 4$. -/
theorem laplaceTransform_auxF_small_z_asymp {d : ℝ} (hd2 : 2 < d) (hd4 : d < 4) :
    ∃ C > 0, ∀ z : ℂ, 0 < z.re →
      ‖LaplaceTransform.laplaceTransform (auxF d) z -
        ((momentF d 0 : ℂ) + (algebraicAmpF d : ℂ) * z ^ ((d / 2 - 1 : ℝ) : ℂ))‖ ≤ C * ‖z‖ ∧
      ‖deriv (LaplaceTransform.laplaceTransform (auxF d)) z -
        ((algebraicAmpF d * (d / 2 - 1) : ℝ) : ℂ) * z ^ ((d / 2 - 2 : ℝ) : ℂ)‖ ≤ C := by
  obtain ⟨_, _, _, _, C, hC, hasymp⟩ := exists_auxF_asymptotic_and_deriv (d := d) (by linarith)
  obtain ⟨C₁, hC₁, hres⟩ := laplaceTransform_sub_moment_gamma_two_four hd2 hd4 (continuous_auxF d)
    (fun t ht => by rw [abs_of_pos (auxF_pos d t)]; exact auxF_le_one (by linarith) ht)
    (integrableOn_auxF_zero hd2) hasymp
  refine ⟨C₁, hC₁, fun z hz => ?_⟩
  have hm0 : ∫ t in Set.Ioi (0 : ℝ), auxF d t = momentF d 0 := by rw [momentF_def]; simp
  have ha1 : (((8 * Real.pi) ^ (-d / 2) : ℝ) : ℂ) * (Real.Gamma (1 - d / 2) : ℂ) =
      (algebraicAmpF d : ℂ) := by
    rw [← Complex.ofReal_mul, ← algebraicAmpF_def]
  have ha2 : (8 * Real.pi) ^ (-d / 2) * Real.Gamma (1 - d / 2) = algebraicAmpF d :=
    (algebraicAmpF_def d).symm
  rw [hm0, ha1, ha2] at hres
  exact hres z hz

/-- Small-`z` expansion and derivative bound for $\mathcal{L}\{A\}(z)$ in the low-dimension case
$2 < d < 2 - \alpha$, $-1 < \alpha < 0$. -/
theorem laplaceTransform_auxA_small_z_asymp_low {d α : ℝ} (hd2 : 2 < d) (hd_hi : d < 2 - α)
    (hα1 : -1 < α) (hα0 : α < 0) :
    ∃ C > 0, ∀ z : ℂ, 0 < z.re →
      ‖LaplaceTransform.laplaceTransform (auxA d α) z -
        (algebraicAmpA d α : ℂ) * z ^ (((d + α) / 2 - 1 : ℝ) : ℂ)‖ ≤ C ∧
      ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z -
        ((algebraicAmpA d α * ((d + α) / 2 - 1) : ℝ) : ℂ) *
          z ^ (((d + α) / 2 - 2 : ℝ) : ℂ)‖ ≤ C / ‖z‖ := by
  obtain ⟨A', _, hA'_cont, _, hderiv1, _, _, _, ⟨CA, hCA, hA_as⟩, ⟨CA', hCA', hA'_as⟩⟩ :=
    exists_auxA_asymptotic_and_deriv2 (d := d) hα1 hα0
  let LA : ℝ := (8 * Real.pi) ^ (-(d + α) / 2) * Real.pi ^ (α / 2) * Real.Gamma ((2 + α) / 2)
  let sA : ℝ := 1 - (d + α) / 2
  have hsA0 : 0 < sA := by dsimp only [sA]; linarith
  have hsA1 : sA < 1 := by dsimp only [sA]; linarith
  have hLA_eq : LA * Real.Gamma sA = algebraicAmpA d α := by rw [algebraicAmpA_def]
  let hA : ℝ → ℝ := fun t => auxA d α t - LA * t ^ (-(d + α) / 2)
  have hhA_meas : AEStronglyMeasurable hA (volume.restrict (Set.Ioi 0)) :=
    ((continuous_auxA d hα1).continuousOn.aestronglyMeasurable measurableSet_Ioi).sub
      ((ContinuousOn.rpow_const continuousOn_id fun _ ht =>
        Or.inl (Set.mem_Ioi.mp ht).ne').const_mul LA |>.aestronglyMeasurable measurableSet_Ioi)
  have hhA_int : IntegrableOn hA (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    refine IntegrableOn.union ?_ ?_
    · have hb1 : IntegrableOn (fun t : ℝ => 1 + |LA| * t ^ (sA - 1)) (Set.Ioc 0 1) :=
        intervalIntegrable_const.1.add
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < sA - 1)).1.const_mul
            |LA|)
      refine hb1.mono' (hhA_meas.mono_set Set.Ioc_subset_Ioi_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
          dsimp only [hA, sA]; rw [Real.norm_eq_abs]
          calc |auxA d α t - LA * t ^ (-(d + α) / 2)|
              ≤ |auxA d α t| + |LA * t ^ (-(d + α) / 2)| := abs_sub _ _
            _ ≤ 1 + |LA| * t ^ ((1 - (d + α) / 2) - 1) := by
                rw [abs_of_pos (auxA_pos d hα1 hα0 t), abs_mul,
                  abs_of_pos (Real.rpow_pos_of_pos ht.1 _),
                  show (1 - (d + α) / 2 : ℝ) - 1 = -(d + α) / 2 by ring]
                exact add_le_add (auxA_le_one (by linarith) hα1 hα0 ht.1.le) le_rfl)
    · have hb2 : IntegrableOn (fun t : ℝ => CA * t ^ (-(d + α) / 2 - 1)) (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (a := -(d + α) / 2 - 1) (c := 1) (by linarith)
          one_pos).const_mul CA
      refine hb2.mono' (hhA_meas.mono_set (Set.Ioi_subset_Ioi zero_le_one))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) => by
          rw [Real.norm_eq_abs]; exact hA_as t ht.le)
  let wA : ℝ → ℝ := fun t => t * hA t
  let wA' : ℝ → ℝ := fun t =>
    hA t + t * (A' t + ((d + α) / 2) * LA * t ^ (-(d + α) / 2 - 1))
  have hwA_bd : ∃ Cw > 0, ∀ t : ℝ, 0 ≤ t → |wA t| ≤ Cw * (1 + t) := by
    refine ⟨max (1 + |LA|) CA + 1, by positivity, fun t ht => ?_⟩
    by_cases ht0 : t = 0
    · subst ht0; simp only [wA, zero_mul, abs_zero]; positivity
    · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      by_cases ht1 : t ≤ 1
      · have : |wA t| ≤ 1 + |LA| := by
          dsimp only [wA, hA]; rw [abs_mul, abs_of_pos htp]
          calc t * |auxA d α t - LA * t ^ (-(d + α) / 2)|
              ≤ t * (1 + |LA| * t ^ (-(d + α) / 2)) := by
                refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) htp.le
                rw [abs_of_pos (auxA_pos d hα1 hα0 t), abs_mul,
                  abs_of_pos (Real.rpow_pos_of_pos htp _)]
                exact add_le_add (auxA_le_one (by linarith) hα1 hα0 ht) le_rfl
            _ = t + |LA| * t ^ sA := by
                have hexp : t * t ^ (-(d + α) / 2) = t ^ sA := by
                  rw [← Real.rpow_one_add' htp.le (by linarith : 1 + -(d + α) / 2 ≠ 0)]
                  congr 1; dsimp only [sA]; ring
                rw [mul_add, mul_one, mul_left_comm, hexp]
            _ ≤ 1 + |LA| := add_le_add ht1 (mul_le_of_le_one_right (abs_nonneg _)
                (Real.rpow_le_one htp.le ht1 hsA0.le))
        exact this.trans (le_trans (le_add_of_le_of_nonneg (le_max_left _ _) zero_le_one)
          (le_mul_of_one_le_right (by positivity) (by linarith)))
      · push Not at ht1
        have : |wA t| ≤ CA := by
          dsimp only [wA, hA]; rw [abs_mul, abs_of_pos htp]
          calc t * |auxA d α t - LA * t ^ (-(d + α) / 2)| ≤ t * (CA * t ^ (-(d + α) / 2 - 1)) :=
                mul_le_mul_of_nonneg_left (hA_as t ht1.le) htp.le
            _ = CA * t ^ (-(d + α) / 2) := by
                rw [mul_left_comm, ← Real.rpow_one_add' htp.le (by linarith :
                  1 + (-(d + α) / 2 - 1) ≠ 0)]; congr 2; ring
            _ ≤ CA := mul_le_of_le_one_right hCA.le
                (Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith))
        exact this.trans (le_trans (le_add_of_le_of_nonneg (le_max_right _ _) zero_le_one)
          (le_mul_of_one_le_right (by positivity) (by linarith)))
  have hwA'_int : IntegrableOn wA' (Set.Ioi 0) := by
    have ht_cont : ContinuousOn (fun t : ℝ => t * A' t) (Set.Icc 0 1) :=
      (continuous_id.mul hA'_cont).continuousOn
    obtain ⟨MA, hMA⟩ := isCompact_Icc.exists_bound_of_continuousOn ht_cont
    have ht_diff_int : IntegrableOn (fun t : ℝ =>
        t * (A' t + ((d + α) / 2) * LA * t ^ (-(d + α) / 2 - 1))) (Set.Ioi 0) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
      refine IntegrableOn.union ?_ ?_
      · have hmeas2 : AEStronglyMeasurable
            (fun t : ℝ => t * (A' t + ((d + α) / 2) * LA * t ^ (-(d + α) / 2 - 1)))
            (volume.restrict (Set.Ioc 0 1)) :=
          (continuousOn_id.aestronglyMeasurable measurableSet_Ioc).mul
            ((hA'_cont.continuousOn.aestronglyMeasurable measurableSet_Ioc).add
              ((ContinuousOn.rpow_const continuousOn_id fun _ ht =>
                Or.inl (Set.mem_Ioc.mp ht).1.ne').const_mul _ |>.aestronglyMeasurable
                measurableSet_Ioc))
        have hb1 : IntegrableOn
            (fun t : ℝ => MA + ((d + α) / 2) * |LA| * t ^ (sA - 1)) (Set.Ioc 0 1) :=
          intervalIntegrable_const.1.add
            ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < sA - 1)).1.const_mul
              (((d + α) / 2) * |LA|))
        refine hb1.mono' hmeas2 (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
          have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
          have htp : t * t ^ (-(d + α) / 2 - 1) = t ^ (sA - 1) := by
            rw [← Real.rpow_one_add' ht.1.le (by linarith : 1 + (-(d + α) / 2 - 1) ≠ 0)]
            congr 1; dsimp only [sA]; ring
          have hterm : t * (A' t + ((d + α) / 2) * LA * t ^ (-(d + α) / 2 - 1)) =
              t * A' t + ((d + α) / 2) * LA * t ^ (sA - 1) := by
            rw [mul_add, ← htp]; ring
          rw [Real.norm_eq_abs, hterm]
          calc |t * A' t + ((d + α) / 2) * LA * t ^ (sA - 1)|
              ≤ |t * A' t| + |((d + α) / 2) * LA * t ^ (sA - 1)| := abs_add_le _ _
            _ ≤ MA + ((d + α) / 2) * |LA| * t ^ (sA - 1) := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < (d + α) / 2),
                  abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
                exact add_le_add (by simpa [Real.norm_eq_abs] using hMA t htIcc) le_rfl)
      · have hmeas2 : AEStronglyMeasurable
            (fun t : ℝ => t * (A' t + ((d + α) / 2) * LA * t ^ (-(d + α) / 2 - 1)))
            (volume.restrict (Set.Ioi 1)) :=
          (continuousOn_id.aestronglyMeasurable measurableSet_Ioi).mul
            ((hA'_cont.continuousOn.aestronglyMeasurable measurableSet_Ioi).add
              ((ContinuousOn.rpow_const continuousOn_id fun _ ht =>
                Or.inl (zero_lt_one.trans (Set.mem_Ioi.mp ht)).ne').const_mul _
                  |>.aestronglyMeasurable measurableSet_Ioi))
        have hb2 : IntegrableOn (fun t : ℝ => CA' * t ^ (-(d + α) / 2 - 1)) (Set.Ioi 1) :=
          (integrableOn_Ioi_rpow_of_lt (a := -(d + α) / 2 - 1) (c := 1) (by linarith)
            one_pos).const_mul CA'
        refine hb2.mono' hmeas2 (ae_restrict_of_forall_mem measurableSet_Ioi
          fun t (ht : 1 < t) => by
          have ht0 : 0 < t := zero_lt_one.trans ht
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht0]
          calc t * |A' t + ((d + α) / 2) * LA * t ^ (-(d + α) / 2 - 1)|
              ≤ t * (CA' * t ^ (-(d + α) / 2 - 2)) :=
                mul_le_mul_of_nonneg_left (hA'_as t ht.le) ht0.le
            _ = CA' * t ^ (-(d + α) / 2 - 1) := by
                rw [mul_left_comm, ← Real.rpow_one_add' ht0.le (by linarith :
                  1 + (-(d + α) / 2 - 2) ≠ 0)]; congr 2; ring)
    exact hhA_int.add ht_diff_int
  have hwA_cont0 : ContinuousWithinAt wA (Set.Ici 0) 0 := by
    have hlim : Tendsto wA (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => t * auxA d α t) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ => t * auxA d α t) :=
          continuous_id.mul (continuous_auxA d hα1)
        simpa [auxA_zero d hα1] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun t : ℝ => LA * t ^ sA) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hsA0.ne'] using
          (((Continuous.rpow_const continuous_id fun _ => Or.inr hsA0.le).const_mul LA).tendsto
            0).mono_left nhdsWithin_le_nhds
      refine (by simpa using h1.sub h2 :
        Tendsto (fun t : ℝ => t * auxA d α t - LA * t ^ sA) (𝓝[>] 0) (𝓝 0)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only [wA, hA, sA]
      have htp : t * t ^ (-(d + α) / 2) = t ^ (1 - (d + α) / 2) := by
        rw [← Real.rpow_one_add' ht.le (by linarith : 1 + -(d + α) / 2 ≠ 0)]; congr 1; ring
      rw [mul_sub, mul_left_comm, htp]
    rw [ContinuousWithinAt, show wA 0 = 0 by simp [wA], ← Set.insert_Ioi, nhdsWithin_insert,
      tendsto_sup]
    exact ⟨by simpa [wA] using tendsto_pure_nhds wA 0, hlim⟩
  have hwA_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt wA (wA' t) t := fun t (ht : 0 < t) => by
    have hd_rpow : HasDerivAt (fun s : ℝ => LA * s ^ (-(d + α) / 2))
        (LA * ((-(d + α) / 2) * t ^ (-(d + α) / 2 - 1))) t :=
      (Real.hasDerivAt_rpow_const (p := -(d + α) / 2) (Or.inl ht.ne')).const_mul LA
    have hd_hA : HasDerivAt hA (A' t + ((d + α) / 2) * LA * t ^ (-(d + α) / 2 - 1)) t :=
      ((hderiv1 t).sub hd_rpow).congr_deriv (by ring)
    exact ((hasDerivAt_id t).mul hd_hA).congr_deriv (by dsimp only [wA', hA, id_eq]; ring)
  let R : ℂ → ℂ := fun w => ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * (hA t : ℂ)
  have hR_hasDeriv : ∀ w : ℂ, 0 < w.re →
      HasDerivAt R (- ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * (wA t : ℂ)) w :=
    fun w hw => by
      have hhA_exp_int : ∀ δ : ℝ, 0 < δ →
          IntegrableOn (fun t : ℝ => Real.exp (-δ * t) * (1 + t) * |hA t|) (Set.Ioi 0) :=
        fun δ hδ => by
          obtain ⟨Cw, _, hCw⟩ := hwA_bd
          have h1 : IntegrableOn (fun t : ℝ => Real.exp (-δ * t) * |hA t|) (Set.Ioi 0) :=
            hhA_int.norm.mono' (((Real.continuous_exp.comp
              (continuous_const.mul continuous_id)).continuousOn.aestronglyMeasurable
              measurableSet_Ioi).mul hhA_meas.norm)
              (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
                exact mul_le_of_le_one_left (abs_nonneg _)
                  (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
                    (neg_nonpos.mpr hδ.le) ht.le)))
          have h2 : IntegrableOn (fun t : ℝ => Real.exp (-δ * t) * |wA t|) (Set.Ioi 0) :=
            ((integrableOn_one_add_mul_exp_neg hδ).const_mul Cw).mono'
              (((Real.continuous_exp.comp
                (continuous_const.mul continuous_id)).continuousOn.aestronglyMeasurable
                measurableSet_Ioi).mul ((continuousOn_id.aestronglyMeasurable
                measurableSet_Ioi).mul hhA_meas).norm)
              (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
                exact (mul_le_mul_of_nonneg_left (hCw t ht.le) (Real.exp_pos _).le).trans_eq
                  (by ring))
          exact (h1.add h2).congr_fun (fun t (ht : 0 < t) => by
            simp only [Pi.add_apply]; dsimp only [wA]
            rw [abs_mul, abs_of_pos ht]; ring) measurableSet_Ioi
      exact (hasDerivAt_integral_cexp_neg_mul hhA_meas hhA_exp_int hw).congr_deriv (by rfl)
  let M : ℝ := max (∫ t in Set.Ioi (0 : ℝ), |hA t|) (∫ t in Set.Ioi (0 : ℝ), |wA' t|) + 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (le_max_of_le_left
    (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _)))
  refine ⟨M, hM, fun z hz => ?_⟩
  have hsplit : ∀ w : ℂ, 0 < w.re →
      LaplaceTransform.laplaceTransform (auxA d α) w =
        (algebraicAmpA d α : ℂ) * w ^ (((d + α) / 2 - 1 : ℝ) : ℂ) + R w := fun w hw => by
    have hL_int : IntegrableOn (fun t : ℝ =>
        (LA : ℂ) * (Complex.exp (-w * (t : ℂ)) * ((t ^ (sA - 1) : ℝ) : ℂ))) (Set.Ioi 0) := by
      have hgam : IntegrableOn (fun t : ℝ => Real.exp (-w.re * t) * t ^ (sA - 1)) (Set.Ioi 0) :=
        (integrableOn_exp_neg_mul_rpow_Ioi (α := sA - 1) (x := w.re) (by linarith) hw).congr_fun
          (fun _ _ => by rw [neg_mul]) measurableSet_Ioi
      exact (hgam.const_mul |LA|).mono'
        ((((Continuous.cexp (continuous_const.mul
          Complex.continuous_ofReal)).continuousOn.aestronglyMeasurable
          measurableSet_Ioi).mul (Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.rpow_const continuousOn_id fun _ ht =>
            Or.inl (Set.mem_Ioi.mp ht).ne') |>.aestronglyMeasurable
            measurableSet_Ioi)).const_mul (LA : ℂ))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_cexp_neg_mul_ofReal,
            Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)])
    have hgam_eq := (integral_cexp_neg_mul_rpow_eq_gamma hsA0 hsA1 hw).1
    have hsum : (algebraicAmpA d α : ℂ) * w ^ (((d + α) / 2 - 1 : ℝ) : ℂ) =
        ∫ t in Set.Ioi (0 : ℝ),
          (LA : ℂ) * (Complex.exp (-w * (t : ℂ)) * ((t ^ (sA - 1) : ℝ) : ℂ)) := by
      rw [integral_const_mul, hgam_eq,
        show -(sA : ℂ) = (((d + α) / 2 - 1 : ℝ) : ℂ) by dsimp only [sA]; push_cast; ring,
        ← mul_assoc, ← Complex.ofReal_mul, hLA_eq]
    rw [hsum, LaplaceTransform.laplaceTransform_def,
      ← integral_add hL_int (integrableOn_cexp_neg_mul_of_integrableOn hw.le hhA_int)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      dsimp only [hA, sA]; rw [show 1 - (d + α) / 2 - 1 = -(d + α) / 2 by ring]; push_cast; ring
  have h1 : ‖LaplaceTransform.laplaceTransform (auxA d α) z -
      (algebraicAmpA d α : ℂ) * z ^ (((d + α) / 2 - 1 : ℝ) : ℂ)‖ ≤ M := by
    rw [hsplit z hz, add_sub_cancel_left]
    exact (norm_laplace_integral_le_integral_abs hhA_int hz.le).trans
      (le_trans (le_max_left _ _) (by linarith))
  have hd_lead : HasDerivAt
      (fun w : ℂ => (algebraicAmpA d α : ℂ) * w ^ (((d + α) / 2 - 1 : ℝ) : ℂ))
      (((algebraicAmpA d α * ((d + α) / 2 - 1) : ℝ) : ℂ) *
        z ^ (((d + α) / 2 - 2 : ℝ) : ℂ)) z := by
    have hd := (Complex.hasStrictDerivAt_cpow_const (c := (((d + α) / 2 - 1 : ℝ) : ℂ))
      (Complex.mem_slitPlane_iff.mpr (Or.inl hz))).hasDerivAt.const_mul
      (algebraicAmpA d α : ℂ)
    refine hd.congr_deriv ?_
    rw [show (((d + α) / 2 - 1 : ℝ) : ℂ) - 1 = (((d + α) / 2 - 2 : ℝ) : ℂ) by push_cast; ring,
      ← mul_assoc, ← Complex.ofReal_mul]
  have h2 : ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z -
      ((algebraicAmpA d α * ((d + α) / 2 - 1) : ℝ) : ℂ) *
        z ^ (((d + α) / 2 - 2 : ℝ) : ℂ)‖ ≤ M / ‖z‖ := by
    have heq_nhds : LaplaceTransform.laplaceTransform (auxA d α) =ᶠ[𝓝 z]
        fun w => (algebraicAmpA d α : ℂ) * w ^ (((d + α) / 2 - 1 : ℝ) : ℂ) + R w :=
      (isOpen_rightHalfPlane.eventually_mem hz).mono fun w hw => hsplit w hw
    have hderiv_eq : deriv (LaplaceTransform.laplaceTransform (auxA d α)) z =
        ((algebraicAmpA d α * ((d + α) / 2 - 1) : ℝ) : ℂ) *
          z ^ (((d + α) / 2 - 2 : ℝ) : ℂ) + deriv R z := by
      rw [Filter.EventuallyEq.deriv_eq heq_nhds, (hd_lead.fun_add (hR_hasDeriv z hz)).deriv,
        (hR_hasDeriv z hz).deriv]
    rw [hderiv_eq, add_sub_cancel_left, (hR_hasDeriv z hz).deriv, norm_neg]
    have hibp := ibp_laplace_first hwA_cont0 hwA_deriv hwA'_int hwA_bd hz
    have hz0 : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
    rw [show wA 0 = 0 by simp [wA], Complex.ofReal_zero, zero_add] at hibp
    have hmul : ‖z‖ * ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (wA t : ℂ)‖ ≤
        ∫ t in Set.Ioi (0 : ℝ), |wA' t| := by
      rw [← norm_mul, hibp]
      exact norm_laplace_integral_le_integral_abs hwA'_int hz.le
    exact (le_div_iff₀ (norm_pos_iff.mpr hz0)).mpr <| by
      rw [mul_comm]; exact hmul.trans (le_trans (le_max_right _ _) (by linarith))
  exact ⟨h1, h2⟩

/-- Small-`z` expansion and derivative bound for $\mathcal{L}\{A\}(z)$ in the intermediate case
$2 - \alpha < d < 4$, $-1 < \alpha < 0$. -/
theorem laplaceTransform_auxA_small_z_asymp_mid {d α : ℝ} (hd_lo : 2 - α < d) (hd4 : d < 4)
    (hα1 : -1 < α) (hα0 : α < 0) :
    ∃ C > 0, ∀ z : ℂ, 0 < z.re →
      ‖LaplaceTransform.laplaceTransform (auxA d α) z -
        ((momentA d α 0 : ℂ) +
          (algebraicAmpA d α : ℂ) * z ^ (((d + α) / 2 - 1 : ℝ) : ℂ))‖ ≤ C * ‖z‖ ∧
      ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z -
        ((algebraicAmpA d α * ((d + α) / 2 - 1) : ℝ) : ℂ) *
          z ^ (((d + α) / 2 - 2 : ℝ) : ℂ)‖ ≤ C := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨C, hC, hasymp⟩, _⟩ :=
    exists_auxA_asymptotic_and_deriv2 (d := d) hα1 hα0
  obtain ⟨C₁, hC₁, hres⟩ := laplaceTransform_sub_moment_gamma_two_four (by linarith) (by linarith)
    (continuous_auxA d hα1)
    (fun t ht => by
      rw [abs_of_pos (auxA_pos d hα1 hα0 t)]; exact auxA_le_one (by linarith) hα1 hα0 ht)
    (integrableOn_auxA_zero hd_lo hα1 hα0) hasymp
  refine ⟨C₁, hC₁, fun z hz => ?_⟩
  have hm0 : ∫ t in Set.Ioi (0 : ℝ), auxA d α t = momentA d α 0 := by rw [momentA_def]; simp
  have ha1 : (((8 * Real.pi) ^ (-(d + α) / 2) * Real.pi ^ (α / 2) *
      Real.Gamma ((2 + α) / 2) : ℝ) : ℂ) * (Real.Gamma (1 - (d + α) / 2) : ℂ) =
      (algebraicAmpA d α : ℂ) := by
    rw [← Complex.ofReal_mul, ← algebraicAmpA_def]
  have ha2 : (8 * Real.pi) ^ (-(d + α) / 2) * Real.pi ^ (α / 2) *
      Real.Gamma ((2 + α) / 2) * Real.Gamma (1 - (d + α) / 2) = algebraicAmpA d α :=
    (algebraicAmpA_def d α).symm
  rw [hm0, ha1, ha2] at hres
  exact hres z hz

/-- Large-`z` $O(1 / \|z\|)$ bounds for $\mathcal{L}\{f\}(z)$ and its derivative when $d > 2$. -/
theorem laplaceTransform_auxF_large_z_bounds {d : ℝ} (hd2 : 2 < d) :
    ∃ C > 0, ∀ z : ℂ, 0 < z.re →
      ‖LaplaceTransform.laplaceTransform (auxF d) z‖ ≤ C / ‖z‖ ∧
      ‖deriv (LaplaceTransform.laplaceTransform (auxF d)) z‖ ≤ C / ‖z‖ := by
  obtain ⟨f', hf'_cont, hf'_deriv, ⟨Cf', hCf', hf'_bd⟩, _⟩ :=
    exists_auxF_asymptotic_and_deriv (d := d) (by linarith)
  have hf'_int : IntegrableOn f' (Set.Ioi 0) :=
    ((integrableOn_add_rpow_Ioi_of_lt (a := -d / 2 - 1) (c := 0) (m := 1)
      (by linarith) (by norm_num)).const_mul Cf').mono'
      (hf'_cont.continuousOn.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
        rw [Real.norm_eq_abs]; exact (hf'_bd t ht.le).trans_eq (by rw [add_comm (1 : ℝ) t]))
  let wF : ℝ → ℝ := fun t => t * auxF d t
  let wF' : ℝ → ℝ := fun t => auxF d t + t * f' t
  have hwF'_int : IntegrableOn wF' (Set.Ioi 0) := by
    have h2 : IntegrableOn (fun t : ℝ => t * f' t) (Set.Ioi 0) :=
      ((integrableOn_add_rpow_Ioi_of_lt (a := -d / 2) (c := 0) (m := 1)
        (by linarith) (by norm_num)).const_mul Cf').mono'
        ((continuous_id.mul hf'_cont).continuousOn.aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht]
          calc t * |f' t| ≤ (1 + t) * (Cf' * (1 + t) ^ (-d / 2 - 1)) :=
                mul_le_mul (by linarith) (hf'_bd t ht.le) (abs_nonneg _) (by linarith)
            _ = Cf' * (t + 1) ^ (-d / 2) := by
                rw [add_comm 1 t, mul_left_comm, ← Real.rpow_one_add' (by linarith)
                  (by linarith : 1 + (-d / 2 - 1) ≠ 0)]; congr 2; ring)
    exact (integrableOn_auxF_zero hd2).add h2
  have hf_int_w : ∀ δ : ℝ, 0 < δ →
      IntegrableOn (fun t : ℝ => Real.exp (-δ * t) * (1 + t) * |auxF d t|) (Set.Ioi 0) :=
    fun δ hδ => (integrableOn_one_add_mul_exp_neg hδ).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.add continuous_id)).mul (continuous_auxF d).abs
          |>.continuousOn.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (by linarith : 0 < 1 + t), abs_abs, abs_of_pos (auxF_pos d t)]
        exact (mul_le_of_le_one_right (by positivity) (auxF_le_one (by linarith) ht.le)).trans_eq
          (by ring))
  let C := max (1 + ∫ t in Set.Ioi (0 : ℝ), |f' t|) (∫ t in Set.Ioi (0 : ℝ), |wF' t|)
  have hnn : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), |f' t| :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _
  refine ⟨C, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun z hz => ?_⟩
  have hz0 : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hibp1 := ibp_laplace_first (continuous_auxF d).continuousAt.continuousWithinAt
    (fun t _ => hf'_deriv t) hf'_int ⟨1, one_pos, fun t ht => by
      rw [abs_of_pos (auxF_pos d t)]
      exact (auxF_le_one (by linarith) ht).trans (by linarith)⟩ hz
  rw [← LaplaceTransform.laplaceTransform_def, auxF_zero] at hibp1
  have hF_bd : ‖LaplaceTransform.laplaceTransform (auxF d) z‖ ≤ C / ‖z‖ := by
    refine (le_div_iff₀ (norm_pos_iff.mpr hz0)).mpr ?_
    rw [mul_comm, ← norm_mul, hibp1]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.ofReal_one, norm_one]
    exact (add_le_add le_rfl (norm_laplace_integral_le_integral_abs hf'_int hz.le)).trans
      (le_max_left _ _)
  have hwF_cont0 : ContinuousWithinAt wF (Set.Ici 0) 0 :=
    ((continuous_id.mul (continuous_auxF d)).continuousAt.continuousWithinAt :
      ContinuousWithinAt (fun t : ℝ => t * auxF d t) (Set.Ici 0) 0)
  have hibp2 := ibp_laplace_first hwF_cont0
    (fun t _ => ((hasDerivAt_id t).mul (hf'_deriv t)).congr_deriv
      (by dsimp only [wF', id_eq]; ring))
    hwF'_int ⟨1, one_pos, fun t ht => by
      dsimp only [wF]; rw [abs_mul, abs_of_nonneg ht, abs_of_pos (auxF_pos d t)]
      exact (mul_le_of_le_one_right ht (auxF_le_one (by linarith) ht)).trans (by linarith)⟩ hz
  have hwF0 : wF 0 = 0 := by simp only [wF, zero_mul]
  rw [hwF0, Complex.ofReal_zero, zero_add] at hibp2
  have hderivF : HasDerivAt (LaplaceTransform.laplaceTransform (auxF d))
      (- ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * ((t * auxF d t : ℝ) : ℂ)) z :=
    (hasDerivAt_integral_cexp_neg_mul
      ((continuous_auxF d).continuousOn.aestronglyMeasurable measurableSet_Ioi) hf_int_w
      hz).congr_of_eventuallyEq (Eventually.of_forall fun w =>
        (LaplaceTransform.laplaceTransform_def (auxF d) w).symm)
  have hF'_bd : ‖deriv (LaplaceTransform.laplaceTransform (auxF d)) z‖ ≤ C / ‖z‖ := by
    rw [hderivF.deriv, norm_neg]
    refine (le_div_iff₀ (norm_pos_iff.mpr hz0)).mpr ?_
    have hibp2' : z * ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-z * (t : ℂ)) * ((t * auxF d t : ℝ) : ℂ) =
        ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (wF' t : ℂ) := hibp2
    rw [mul_comm, ← norm_mul, hibp2']
    exact (norm_laplace_integral_le_integral_abs hwF'_int hz.le).trans (le_max_right _ _)
  exact ⟨hF_bd, hF'_bd⟩

/-- Large-`z` second-order expansion for $\mathcal{L}\{A\}(z)$ and its derivative when $d > 2$,
$-1 < \alpha < 0$, and $\|z\| \ge 1$. -/
theorem laplaceTransform_auxA_large_z_asymp {d α : ℝ} (hd2 : 2 < d) (hα1 : -1 < α)
    (hα0 : α < 0) :
    ∃ C > 0, ∀ z : ℂ, 0 < z.re → 1 ≤ ‖z‖ →
      ‖LaplaceTransform.laplaceTransform (auxA d α) z - z⁻¹‖ ≤ C / ‖z‖ ^ 2 ∧
      ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z + z ^ (-2 : ℤ)‖ ≤ C / ‖z‖ ^ 2 := by
  obtain ⟨A', A'', hA'_cont, hA''_cont, hderiv1, hderiv2, ⟨CA', hCA', hA'_bd⟩,
    ⟨CA'', hCA'', hA''_bd⟩, _, _⟩ := exists_auxA_asymptotic_and_deriv2 (d := d) hα1 hα0
  have hda1 : 1 < d + α := by linarith
  have hA'_int : IntegrableOn A' (Set.Ioi 0) :=
    ((integrableOn_add_rpow_Ioi_of_lt (a := -(d + α) / 2 - 1) (c := 0) (m := 1)
      (by linarith) (by norm_num)).const_mul CA').mono'
      (hA'_cont.continuousOn.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
        rw [Real.norm_eq_abs]; exact (hA'_bd t ht.le).trans_eq (by rw [add_comm (1 : ℝ) t]))
  have hA''_int : IntegrableOn A'' (Set.Ioi 0) :=
    ((integrableOn_add_rpow_Ioi_of_lt (a := -(d + α) / 2 - 2) (c := 0) (m := 1)
      (by linarith) (by norm_num)).const_mul CA'').mono'
      (hA''_cont.continuousOn.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
        rw [Real.norm_eq_abs]; exact (hA''_bd t ht.le).trans_eq (by rw [add_comm (1 : ℝ) t]))
  have htA''_int : IntegrableOn (fun t : ℝ => (1 + t) * |A'' t|) (Set.Ioi 0) :=
    ((integrableOn_add_rpow_Ioi_of_lt (a := -(d + α) / 2 - 1) (c := 0) (m := 1)
      (by linarith) (by norm_num)).const_mul CA'').mono'
      (((continuous_const.add continuous_id).mul hA''_cont.abs).continuousOn.aestronglyMeasurable
        measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < 1 + t), abs_abs]
        calc (1 + t) * |A'' t| ≤ (1 + t) * (CA'' * (1 + t) ^ (-(d + α) / 2 - 2)) :=
              mul_le_mul_of_nonneg_left (hA''_bd t ht.le) (by linarith)
          _ = CA'' * (t + 1) ^ (-(d + α) / 2 - 1) := by
              rw [add_comm 1 t, mul_left_comm, ← Real.rpow_one_add' (by linarith)
                (by linarith : 1 + (-(d + α) / 2 - 2) ≠ 0)]; congr 2; ring)
  have htA''_int_signed : IntegrableOn (fun t : ℝ => t * A'' t) (Set.Ioi 0) :=
    htA''_int.mono' ((continuous_id.mul hA''_cont).continuousOn.aestronglyMeasurable
      measurableSet_Ioi) (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have hA''_exp_int : ∀ δ : ℝ, 0 < δ →
      IntegrableOn (fun t : ℝ => Real.exp (-δ * t) * (1 + t) * |A'' t|) (Set.Ioi 0) :=
    fun δ hδ => htA''_int.mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.add continuous_id)).mul hA''_cont.abs
          |>.continuousOn.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (by linarith : 0 < 1 + t), abs_abs, mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg (by linarith) (abs_nonneg _))
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) ht.le)))
  let M₁ : ℝ := |A' 0| + ∫ t in Set.Ioi (0 : ℝ), |A'' t|
  let M₂ : ℝ := ∫ t in Set.Ioi (0 : ℝ), |t * A'' t|
  have hM₁ : 0 ≤ M₁ := add_nonneg (abs_nonneg _)
    (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _)
  have hM₂ : 0 ≤ M₂ := setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _
  let C : ℝ := 2 * M₁ + M₂ + 1
  refine ⟨C, by linarith, fun z hz hz1 => ?_⟩
  have hsplit : ∀ w : ℂ, 0 < w.re →
      LaplaceTransform.laplaceTransform (auxA d α) w = w⁻¹ +
        w ^ (-2 : ℤ) * ((A' 0 : ℂ) + LaplaceTransform.laplaceTransform A'' w) := fun w hw => by
    have hw0 : w ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hw; exact lt_irrefl 0 hw
    have hibpA1 := ibp_laplace_first (continuous_auxA d hα1).continuousAt.continuousWithinAt
      (fun t _ => hderiv1 t) hA'_int ⟨1, one_pos, fun t ht => by
        rw [abs_of_pos (auxA_pos d hα1 hα0 t)]
        exact (auxA_le_one (by linarith) hα1 hα0 ht).trans (by linarith)⟩ hw
    have hibpA2 := ibp_laplace_first hA'_cont.continuousAt.continuousWithinAt
      (fun t _ => hderiv2 t) hA''_int ⟨CA', hCA', fun t ht =>
        (hA'_bd t ht).trans ((mul_le_of_le_one_right hCA'.le
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))).trans
          (le_mul_of_one_le_right hCA'.le (by linarith)))⟩ hw
    rw [← LaplaceTransform.laplaceTransform_def, auxA_zero d hα1] at hibpA1
    rw [← LaplaceTransform.laplaceTransform_def] at hibpA2
    have hpow2 : w ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 hw0
    have hz2 : w ^ (2 : ℕ) * (LaplaceTransform.laplaceTransform (auxA d α) w - w⁻¹) =
        (A' 0 : ℂ) + LaplaceTransform.laplaceTransform A'' w := by
      calc w ^ (2 : ℕ) * (LaplaceTransform.laplaceTransform (auxA d α) w - w⁻¹)
          = w * (w * LaplaceTransform.laplaceTransform (auxA d α) w - 1) := by
            field_simp [hw0]
        _ = w * ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * (A' t : ℂ) := by
            rw [hibpA1, Complex.ofReal_one, add_sub_cancel_left]
        _ = (A' 0 : ℂ) + LaplaceTransform.laplaceTransform A'' w := hibpA2
    rw [show w ^ (-2 : ℤ) = (w ^ (2 : ℕ))⁻¹ by rw [zpow_neg]; norm_cast, ← hz2,
      inv_mul_cancel_left₀ hpow2, add_sub_cancel]
  have h1 : ‖LaplaceTransform.laplaceTransform (auxA d α) z - z⁻¹‖ ≤ C / ‖z‖ ^ 2 := by
    rw [hsplit z hz, add_sub_cancel_left, norm_mul, norm_zpow,
      show ‖z‖ ^ (-2 : ℤ) = (‖z‖ ^ (2 : ℕ))⁻¹ by rw [zpow_neg]; norm_cast, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc ‖(A' 0 : ℂ) + LaplaceTransform.laplaceTransform A'' z‖
        ≤ ‖(A' 0 : ℂ)‖ + ‖LaplaceTransform.laplaceTransform A'' z‖ := norm_add_le _ _
      _ ≤ M₁ := by
          rw [Complex.norm_real, Real.norm_eq_abs, LaplaceTransform.laplaceTransform_def]
          exact add_le_add le_rfl (norm_laplace_integral_le_integral_abs hA''_int hz.le)
      _ ≤ C := by dsimp only [C]; linarith
  have hz0 : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hd_A'' := (hasDerivAt_integral_cexp_neg_mul
    (hA''_cont.continuousOn.aestronglyMeasurable measurableSet_Ioi) hA''_exp_int
    hz).congr_of_eventuallyEq (Eventually.of_forall fun w =>
      (LaplaceTransform.laplaceTransform_def A'' w).symm)
  have hd_rhs : HasDerivAt
      (fun w : ℂ => w⁻¹ + w ^ (-2 : ℤ) * ((A' 0 : ℂ) + LaplaceTransform.laplaceTransform A'' w))
      (-(z ^ (-2 : ℤ)) + ((-2 * z ^ (-3 : ℤ)) *
        ((A' 0 : ℂ) + LaplaceTransform.laplaceTransform A'' z) + z ^ (-2 : ℤ) *
        (- ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * ((t * A'' t : ℝ) : ℂ)))) z := by
    have hinv : HasDerivAt (fun w : ℂ => w⁻¹) (-(z ^ (-2 : ℤ))) z :=
      (hasDerivAt_inv hz0).congr_deriv (by rw [zpow_neg]; norm_cast)
    have hzpow : HasDerivAt (fun w : ℂ => w ^ (-2 : ℤ)) (-2 * z ^ (-3 : ℤ)) z :=
      (hasDerivAt_zpow (-2 : ℤ) z (Or.inl hz0)).congr_deriv (by norm_num)
    exact hinv.fun_add (hzpow.fun_mul (hd_A''.const_add (A' 0 : ℂ)))
  have hderiv_eq : deriv (LaplaceTransform.laplaceTransform (auxA d α)) z + z ^ (-2 : ℤ) =
      (-2 * z ^ (-3 : ℤ)) * ((A' 0 : ℂ) + LaplaceTransform.laplaceTransform A'' z) +
        z ^ (-2 : ℤ) *
          (- ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * ((t * A'' t : ℝ) : ℂ)) := by
    have heq_nhds : LaplaceTransform.laplaceTransform (auxA d α) =ᶠ[𝓝 z]
        fun w => w⁻¹ + w ^ (-2 : ℤ) * ((A' 0 : ℂ) + LaplaceTransform.laplaceTransform A'' w) :=
      (isOpen_rightHalfPlane.eventually_mem hz).mono fun w hw => hsplit w hw
    rw [Filter.EventuallyEq.deriv_eq heq_nhds, hd_rhs.deriv]
    ring
  have h2 : ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z + z ^ (-2 : ℤ)‖ ≤
      C / ‖z‖ ^ 2 := by
    rw [hderiv_eq]
    have hm1_bd : ‖(A' 0 : ℂ) + LaplaceTransform.laplaceTransform A'' z‖ ≤ M₁ := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, LaplaceTransform.laplaceTransform_def]
      exact add_le_add le_rfl (norm_laplace_integral_le_integral_abs hA''_int hz.le)
    have hm2_bd : ‖- ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-z * (t : ℂ)) * ((t * A'' t : ℝ) : ℂ)‖ ≤ M₂ := by
      rw [norm_neg]; exact norm_laplace_integral_le_integral_abs htA''_int_signed hz.le
    have hz_pow3 : ‖z ^ (-3 : ℤ)‖ ≤ (‖z‖ ^ 2)⁻¹ := by
      rw [norm_zpow, show ‖z‖ ^ (-3 : ℤ) = (‖z‖ ^ (3 : ℕ))⁻¹ by rw [zpow_neg]; norm_cast]
      exact inv_anti₀ (by positivity) (by nlinarith)
    have hzn2 : ‖z ^ (-2 : ℤ)‖ = (‖z‖ ^ 2)⁻¹ := by
      rw [norm_zpow, zpow_neg]; norm_cast
    calc ‖(-2 * z ^ (-3 : ℤ)) * ((A' 0 : ℂ) + LaplaceTransform.laplaceTransform A'' z) +
          z ^ (-2 : ℤ) *
            (- ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * ((t * A'' t : ℝ) : ℂ))‖
        ≤ ‖(-2 * z ^ (-3 : ℤ)) * ((A' 0 : ℂ) + LaplaceTransform.laplaceTransform A'' z)‖ +
          ‖z ^ (-2 : ℤ) *
            (- ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * ((t * A'' t : ℝ) : ℂ))‖ :=
          norm_add_le _ _
      _ ≤ 2 * (‖z‖ ^ 2)⁻¹ * M₁ + (‖z‖ ^ 2)⁻¹ * M₂ := by
          rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, hzn2]
          exact add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left hz_pow3 (by norm_num)) hm1_bd (norm_nonneg _)
              (by positivity))
            (mul_le_mul le_rfl hm2_bd (norm_nonneg _) (by positivity))
      _ = (2 * M₁ + M₂) / ‖z‖ ^ 2 := by ring
      _ ≤ C / ‖z‖ ^ 2 := div_le_div_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)
  exact ⟨h1, h2⟩

end Papers.arxiv_2305_18155

end
