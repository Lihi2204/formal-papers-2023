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

public import Papers.arxiv_2305_18155.SmallPLaplace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Supercritical Pole & Laplace Residue (`arXiv:2305.18155v1`)

Formalization of Appendix Parts 5–6 Laplace-domain pole results of Henkel and Stoimenov,
*Dynamical symmetries in the non-equilibrium dynamics of the directed spherical model*
(`arXiv:2305.18155v1`, *Nucl. Phys. B* **997**, 116379 (2023)):
1. Continuity, strict monotonicity, differentiability, and asymptotic limits of `\bar{f}(p)` and
   `\bar{A}(p)` (`eqs. (A.1), (A.10)`).
2. Uniqueness of the supercritical pole `p_0 > 0` (`1 - 2 T \bar{f}(p_0) = 0`) and simple-pole
   residue limit of `\bar{g}(p)` for `T > T_c(d)` (`eqs. (A.8)–(A.9)`).
3. Critical high-dimensional Laplace pole `p \bar{g}(p) -> \mathscr{A}_0 / (2 T_c A_1)` at
   `T = T_c(d), d > 4` (`eq. (A.12)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology

section LaplaceAuxProperties

private lemma integrableOn_mul_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-r * t)) (Set.Ioi 0) := by
  refine ((exp_neg_integrableOn_Ioi 0 (half_pos hr)).const_mul (2 / r)).mono'
    ((by fun_prop : Continuous fun t : ℝ => t * Real.exp (-r * t)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.le (Real.exp_pos _).le)]
  have hexp : r / 2 * t ≤ Real.exp (r / 2 * t) := by linarith [Real.add_one_le_exp (r / 2 * t)]
  have hle : t ≤ (2 / r) * Real.exp (r / 2 * t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]; nlinarith
  calc t * Real.exp (-r * t)
      ≤ ((2 / r) * Real.exp (r / 2 * t)) * Real.exp (-r * t) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = (2 / r) * Real.exp (-(r / 2) * t) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma setIntegral_Ioi_pos_of_pos_on {a : ℝ} {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Set.Ioi a)) (hpos : ∀ t ∈ Set.Ioi a, 0 < φ t) :
    0 < ∫ t in Set.Ioi a, φ t :=
  (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (hpos t ht).le) hφ).mpr <| by
    rw [Set.inter_eq_right.mpr fun t ht => (hpos t ht).ne', Real.volume_Ioi]; simp

/-- Value of $\bar{f}(0) = A_0$ at $p = 0$. -/
theorem realLaplaceTransform_auxF_zero (d : ℝ) :
    LaplaceTransform.realLaplaceTransform (auxF d) 0 = momentF d 0 := by
  rw [LaplaceTransform.realLaplaceTransform_def, momentF_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp

/-- Continuity of $\bar{f}(p)$ on $[0, \infty)$ for $d > 2$. -/
theorem continuousOn_realLaplaceTransform_auxF {d : ℝ} (hd : 2 < d) :
    ContinuousOn (LaplaceTransform.realLaplaceTransform (auxF d)) (Set.Ici 0) := by
  intro p₀ _
  have hf0 : IntegrableOn (auxF d) (Set.Ioi 0) := by
    simpa using integrableOn_pow_mul_auxF (d := d) (i := 0) (by norm_num; linarith)
  refine tendsto_integral_filter_of_dominated_convergence (F := fun p t =>
      Real.exp (-p * t) * auxF d t) (auxF d)
    (Eventually.of_forall fun p =>
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-p * t)).mul
        (continuous_auxF d)).aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun p (hp : 0 ≤ p) =>
      ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (auxF_pos d t))]
        exact mul_le_of_le_one_left (auxF_pos d t).le (Real.exp_le_one_iff.mpr (by nlinarith)))
    hf0 (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ =>
      ((Real.continuous_exp.comp ((continuous_id.neg).mul continuous_const)).mul
        continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- Strict monotonicity of $\bar{f}(p)$ on $[0, \infty)$ for $d > 2$. -/
theorem strictAntiOn_realLaplaceTransform_auxF {d : ℝ} (hd : 2 < d) :
    StrictAntiOn (LaplaceTransform.realLaplaceTransform (auxF d)) (Set.Ici 0) := by
  intro p₁ hp₁ p₂ hp₂ hp
  have hf0 : IntegrableOn (auxF d) (Set.Ioi 0) := by
    simpa using integrableOn_pow_mul_auxF (d := d) (i := 0) (by norm_num; linarith)
  have hint (q : ℝ) (hq : 0 ≤ q) :
      IntegrableOn (fun t => Real.exp (-q * t) * auxF d t) (Set.Ioi 0) :=
    hf0.mono' (((by fun_prop : Continuous fun t : ℝ => Real.exp (-q * t)).mul
        (continuous_auxF d)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (auxF_pos d t))]
        exact mul_le_of_le_one_left (auxF_pos d t).le (Real.exp_le_one_iff.mpr (by nlinarith)))
  rw [LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def,
    ← sub_pos, ← integral_sub (hint p₁ hp₁) (hint p₂ hp₂)]
  refine setIntegral_Ioi_pos_of_pos_on ((hint p₁ hp₁).sub (hint p₂ hp₂)) fun t (ht : 0 < t) => ?_
  have hexp : Real.exp (-p₂ * t) < Real.exp (-p₁ * t) := Real.exp_lt_exp.mpr (by nlinarith)
  nlinarith [auxF_pos d t]

/-- Differentiability of $\bar{f}(p)$ on $(0, \infty)$ for $d > 2$ with derivative
$-\int_0^\infty t e^{-p t} f(t)\,dt$. -/
theorem hasDerivAt_realLaplaceTransform_auxF {d p : ℝ} (hd : 2 < d) (hp : 0 < p) :
    HasDerivAt (LaplaceTransform.realLaplaceTransform (auxF d))
      (-∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-p * t) * auxF d t) p := by
  let F : ℝ → ℝ → ℝ := fun q t => Real.exp (-q * t) * auxF d t
  let F' : ℝ → ℝ → ℝ := fun q t => -(t * Real.exp (-q * t) * auxF d t)
  have hs : Set.Ioo (p / 2) (3 * p / 2) ∈ 𝓝 p := Ioo_mem_nhds (by linarith) (by linarith)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi 0))
    (F := F) (F' := F') (bound := fun t => t * Real.exp (-(p / 2) * t)) hs
    (Eventually.of_forall fun q =>
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-q * t)).mul
        (continuous_auxF d)).aestronglyMeasurable)
    (integrableOn_exp_neg_mul_auxF (by linarith) hp)
    (((continuous_id.mul (by fun_prop : Continuous fun t : ℝ => Real.exp (-p * t))).mul
      (continuous_auxF d)).neg.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) q hq => by
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (mul_pos (mul_pos ht (Real.exp_pos _))
        (auxF_pos d t)), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right (Real.exp_pos _).le (auxF_le_one (by linarith) ht.le)).trans
          (Real.exp_le_exp.mpr (by nlinarith [hq.1]))) ht.le)
    (integrableOn_mul_exp_neg_mul_Ioi (half_pos hp))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ q _ => by
      have h1 : HasDerivAt (fun r : ℝ => -r * t) (-t) q :=
        (((hasDerivAt_id q).const_mul (-t)).congr_of_eventuallyEq
          (Eventually.of_forall fun r => by simp; ring)).congr_deriv (by simp)
      exact ((h1.exp.mul_const (auxF d t)).congr_of_eventuallyEq
        (Eventually.of_forall fun r => rfl)).congr_deriv (by dsimp only [F']; ring))
  rw [← integral_neg]
  exact hmain.2.congr_of_eventuallyEq (Eventually.of_forall fun q =>
    (LaplaceTransform.realLaplaceTransform_def (auxF d) q).symm)

/-- Strict negativity of $\bar{f}'(p)$ for $d > 2$ and $p > 0$. -/
theorem deriv_realLaplaceTransform_auxF_neg {d p : ℝ} (hd : 2 < d) (hp : 0 < p) :
    deriv (LaplaceTransform.realLaplaceTransform (auxF d)) p < 0 := by
  rw [(hasDerivAt_realLaplaceTransform_auxF hd hp).deriv, neg_lt_zero]
  have hint : IntegrableOn (fun t : ℝ => t * Real.exp (-p * t) * auxF d t) (Set.Ioi 0) := by
    refine (integrableOn_mul_exp_neg_mul_Ioi hp).mono'
      (((continuous_id.mul (by fun_prop : Continuous fun t : ℝ => Real.exp (-p * t))).mul
        (continuous_auxF d)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (mul_pos ht (Real.exp_pos _)) (auxF_pos d t))]
        exact mul_le_of_le_one_right (mul_nonneg ht.le (Real.exp_pos _).le)
          (auxF_le_one (by linarith) ht.le))
  exact setIntegral_Ioi_pos_of_pos_on hint fun t (ht : 0 < t) =>
    mul_pos (mul_pos ht (Real.exp_pos _)) (auxF_pos d t)

/-- Right-hand limit $\bar{f}(p) \to A_0$ as $p \to 0^+$ for $d > 2$. -/
theorem tendsto_realLaplaceTransform_auxF_nhdsGT_zero {d : ℝ} (hd : 2 < d) :
    Tendsto (LaplaceTransform.realLaplaceTransform (auxF d)) (𝓝[>] 0) (𝓝 (momentF d 0)) := by
  rw [← realLaplaceTransform_auxF_zero d]
  exact (continuousOn_realLaplaceTransform_auxF hd 0 (Set.mem_Ici.mpr le_rfl)).mono_left
    (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-- Positivity and $1/p$ upper bound $0 < \bar{f}(p) \le p^{-1}$ for $d \ge 0$ and $p > 0$. -/
theorem realLaplaceTransform_auxF_pos_and_le_inv {d p : ℝ} (hd : 0 ≤ d) (hp : 0 < p) :
    0 < LaplaceTransform.realLaplaceTransform (auxF d) p ∧
      LaplaceTransform.realLaplaceTransform (auxF d) p ≤ p⁻¹ := by
  refine ⟨setIntegral_Ioi_pos_of_pos_on (integrableOn_exp_neg_mul_auxF hd hp) fun t _ =>
    mul_pos (Real.exp_pos _) (auxF_pos d t), ?_⟩
  rw [← LaplaceTransform.realLaplaceTransform_one hp, LaplaceTransform.realLaplaceTransform_def,
    LaplaceTransform.realLaplaceTransform_def]
  exact setIntegral_mono_on (integrableOn_exp_neg_mul_auxF hd hp)
    ((exp_neg_integrableOn_Ioi 0 hp).congr_fun (fun _ _ => (mul_one _).symm) measurableSet_Ioi)
    measurableSet_Ioi fun t (ht : 0 < t) => by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (auxF_le_one hd ht.le)
        (Real.exp_pos _).le

/-- Asymptotic decay $\bar{f}(p) \to 0$ as $p \to +\infty$ for $d \ge 0$. -/
theorem tendsto_realLaplaceTransform_auxF_atTop {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (LaplaceTransform.realLaplaceTransform (auxF d)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
    ((eventually_gt_atTop 0).mono fun _ hp =>
      (realLaplaceTransform_auxF_pos_and_le_inv hd hp).1.le)
    ((eventually_gt_atTop 0).mono fun _ hp =>
      (realLaplaceTransform_auxF_pos_and_le_inv hd hp).2)

/-- Continuity of $\bar{A}(p)$ on $(0, \infty)$ for $d \ge 1$ and $-1 < \alpha < 0$. -/
theorem continuousOn_realLaplaceTransform_auxA {d α : ℝ} (hd : 1 ≤ d) (hα1 : -1 < α)
    (hα0 : α < 0) :
    ContinuousOn (LaplaceTransform.realLaplaceTransform (auxA d α)) (Set.Ioi 0) := by
  intro p₀ (hp₀ : 0 < p₀)
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun p t => Real.exp (-p * t) * auxA d α t)
    (fun t => Real.exp (-(p₀ / 2) * t) * auxA d α t)
    (Eventually.of_forall fun p =>
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-p * t)).mul
        (continuous_auxA d hα1)).aestronglyMeasurable)
    (eventually_nhdsWithin_of_eventually_nhds <|
      (eventually_ge_nhds (by linarith : p₀ / 2 < p₀)).mono fun p hp =>
        ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
          rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (auxA_pos d hα1 hα0 t))]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
            (auxA_pos d hα1 hα0 t).le)
    (integrableOn_exp_neg_mul_auxA hd hα1 hα0 (half_pos hp₀))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ =>
      ((Real.continuous_exp.comp ((continuous_id.neg).mul continuous_const)).mul
        continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- Value of $\bar{A}(0) = \mathscr{A}_0$ at $p = 0$. -/
theorem realLaplaceTransform_auxA_zero (d α : ℝ) :
    LaplaceTransform.realLaplaceTransform (auxA d α) 0 = momentA d α 0 := by
  rw [LaplaceTransform.realLaplaceTransform_def, momentA_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp

/-- Continuity of $\bar{A}(p)$ on $[0, \infty)$ when $d + \alpha > 2$. -/
theorem continuousOn_realLaplaceTransform_auxA_Ici {d α : ℝ} (hα1 : -1 < α) (hα0 : α < 0)
    (hd : 2 < d + α) :
    ContinuousOn (LaplaceTransform.realLaplaceTransform (auxA d α)) (Set.Ici 0) := by
  intro p₀ _
  have hA0 : IntegrableOn (auxA d α) (Set.Ioi 0) := by
    simpa using integrableOn_pow_mul_auxA (d := d) (i := 0) hα1 hα0 (by norm_num; linarith)
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun p t => Real.exp (-p * t) * auxA d α t) (auxA d α)
    (Eventually.of_forall fun p =>
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-p * t)).mul
        (continuous_auxA d hα1)).aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun p (hp : 0 ≤ p) =>
      ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (auxA_pos d hα1 hα0 t))]
        exact mul_le_of_le_one_left (auxA_pos d hα1 hα0 t).le
          (Real.exp_le_one_iff.mpr (by nlinarith)))
    hA0 (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ =>
      ((Real.continuous_exp.comp ((continuous_id.neg).mul continuous_const)).mul
        continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

end LaplaceAuxProperties

section SupercriticalAndCriticalPoles

/-- Existence and uniqueness of the supercritical pole $p_0 > 0$ solving $1 - 2 T \bar{f}(p_0) = 0$
for $d > 2$ and $T > T_c(d)$ (eq. (A.8)). Note $p_0$ is independent of $\alpha$. -/
theorem existsUnique_supercritical_pole {d T : ℝ} (hd : 2 < d) (hT : criticalTemp d < T) :
    ∃! p₀ : ℝ, 0 < p₀ ∧ 1 - 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p₀ = 0 := by
  have hTc_pos := criticalTemp_pos hd
  have hT_pos : 0 < T := hTc_pos.trans hT
  have hTc_eq : momentF d 0 = (2 * criticalTemp d)⁻¹ := by
    rw [criticalTemp_def]
    field_simp [(momentF_pos (d := d) (i := 0) (by norm_num; linarith)).ne']
  let b : ℝ := 4 * T
  have hb_pos : 0 < b := by positivity
  have h0 : (2 * T)⁻¹ < LaplaceTransform.realLaplaceTransform (auxF d) 0 := by
    rw [realLaplaceTransform_auxF_zero, hTc_eq]
    exact inv_strictAnti₀ (by positivity) (by linarith)
  have hb : LaplaceTransform.realLaplaceTransform (auxF d) b < (2 * T)⁻¹ :=
    (realLaplaceTransform_auxF_pos_and_le_inv (by linarith) hb_pos).2.trans_lt
      (inv_strictAnti₀ (by positivity) (by dsimp [b]; linarith))
  have hcont : ContinuousOn (LaplaceTransform.realLaplaceTransform (auxF d)) (Set.Icc 0 b) :=
    (continuousOn_realLaplaceTransform_auxF hd).mono Set.Icc_subset_Ici_self
  obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := intermediate_value_Icc' hb_pos.le hcont ⟨hb.le, h0.le⟩
  have hp₀_pos : 0 < p₀ := lt_of_le_of_ne hp₀_mem.1 fun h => by
    rw [h, hp₀_eq] at h0; exact lt_irrefl _ h0
  refine ⟨p₀, ⟨hp₀_pos, ?_⟩, fun q ⟨hq_pos, hq_eq⟩ => ?_⟩
  · rw [hp₀_eq]; field_simp [hT_pos.ne']; ring
  · have hf_eq : LaplaceTransform.realLaplaceTransform (auxF d) q =
        LaplaceTransform.realLaplaceTransform (auxF d) p₀ := by
      rw [hp₀_eq]; exact eq_inv_of_mul_eq_one_right (by linarith)
    exact (strictAntiOn_realLaplaceTransform_auxF hd).injOn hq_pos.le hp₀_pos.le hf_eq

/-- For $p > p_0$ above the supercritical pole, $t \mapsto e^{-p t} g(t)$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_exp_neg_mul_volterra_gt_pole {d α T p₀ p : ℝ} {g : ℝ → ℝ} (hd : 2 < d)
    (hα1 : -1 < α) (hα0 : α < 0) (hT : criticalTemp d < T) (hg : IsVolterraSol d α T g)
    (hp₀ : 0 < p₀) (hp₀_pole : 1 - 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p₀ = 0)
    (hp : p₀ < p) : IntegrableOn (fun t : ℝ => Real.exp (-p * t) * g t) (Set.Ioi 0) := by
  have hT_pos : 0 < T := (criticalTemp_pos hd).trans hT
  have hlt := strictAntiOn_realLaplaceTransform_auxF hd hp₀.le (hp₀.trans hp).le hp
  have hθ : 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p < 1 := by
    have := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 * T)
    linarith
  exact integrableOn_exp_neg_mul_of_volterraSol (by linarith) hα1 hα0 hT_pos.le hg
    (hp₀.trans hp) hθ

/-- Simple-pole residue limit $(p - p_0)\bar{g}(p) \to -\bar{A}(p_0) / (2 T \bar{f}'(p_0))$ as
$p \to p_0^+$ in the supercritical regime $T > T_c(d)$ (eq. (A.9)). -/
theorem tendsto_supercritical_pole_residue {d α T p₀ : ℝ} {g : ℝ → ℝ} (hd : 2 < d)
    (hα1 : -1 < α) (hα0 : α < 0) (hT : criticalTemp d < T) (hg : IsVolterraSol d α T g)
    (hp₀ : 0 < p₀) (hp₀_pole : 1 - 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p₀ = 0) :
    Tendsto (fun p : ℝ => (p - p₀) * LaplaceTransform.realLaplaceTransform g p) (𝓝[>] p₀)
      (𝓝 (-LaplaceTransform.realLaplaceTransform (auxA d α) p₀ /
        (2 * T * deriv (LaplaceTransform.realLaplaceTransform (auxF d)) p₀))) := by
  have hT_pos : 0 < T := (criticalTemp_pos hd).trans hT
  have hf_deriv := (hasDerivAt_realLaplaceTransform_auxF hd hp₀).deriv
  have hf_slope : Tendsto (fun p : ℝ =>
      (LaplaceTransform.realLaplaceTransform (auxF d) p -
        LaplaceTransform.realLaplaceTransform (auxF d) p₀) / (p - p₀)) (𝓝[>] p₀)
      (𝓝 (deriv (LaplaceTransform.realLaplaceTransform (auxF d)) p₀)) := by
    rw [hf_deriv]
    have ht := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_realLaplaceTransform_auxF hd hp₀)
    refine (ht.mono_left (nhdsWithin_mono p₀ fun _ hx => ne_of_gt hx)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p _
    simp [slope_def_field]
  have hA_cont : Tendsto (LaplaceTransform.realLaplaceTransform (auxA d α)) (𝓝[>] p₀)
      (𝓝 (LaplaceTransform.realLaplaceTransform (auxA d α) p₀)) :=
    (continuousOn_realLaplaceTransform_auxA (by linarith) hα1 hα0 p₀ hp₀).mono_left
      (nhdsWithin_mono p₀ fun _ hp => hp₀.trans hp)
  have hden_ne : -(2 * T * deriv (LaplaceTransform.realLaplaceTransform (auxF d)) p₀) ≠ 0 := by
    have := deriv_realLaplaceTransform_auxF_neg hd hp₀
    nlinarith
  have hdiv : Tendsto (fun p : ℝ =>
      LaplaceTransform.realLaplaceTransform (auxA d α) p /
        (-(2 * T * ((LaplaceTransform.realLaplaceTransform (auxF d) p -
          LaplaceTransform.realLaplaceTransform (auxF d) p₀) / (p - p₀))))) (𝓝[>] p₀)
      (𝓝 (-LaplaceTransform.realLaplaceTransform (auxA d α) p₀ /
        (2 * T * deriv (LaplaceTransform.realLaplaceTransform (auxF d)) p₀))) := by
    rw [show -LaplaceTransform.realLaplaceTransform (auxA d α) p₀ /
        (2 * T * deriv (LaplaceTransform.realLaplaceTransform (auxF d)) p₀) =
      LaplaceTransform.realLaplaceTransform (auxA d α) p₀ /
        (-(2 * T * deriv (LaplaceTransform.realLaplaceTransform (auxF d)) p₀)) by ring]
    exact hA_cont.div ((hf_slope.const_mul (2 * T)).neg) hden_ne
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : p₀ < p)
  have hlt := strictAntiOn_realLaplaceTransform_auxF hd hp₀.le (hp₀.trans hp).le hp
  have hden : 1 - 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p ≠ 0 := by
    have := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 * T)
    linarith
  rw [realLaplaceTransform_volterra hg (integrableOn_exp_neg_mul_auxF (by linarith) (hp₀.trans hp))
      (integrableOn_exp_neg_mul_auxA (by linarith) hα1 hα0 (hp₀.trans hp))
      (integrableOn_exp_neg_mul_volterra_gt_pole hd hα1 hα0 hT hg hp₀ hp₀_pole hp) hden]
  have hp_ne : p - p₀ ≠ 0 := sub_ne_zero.mpr hp.ne'
  have h1_sub : 1 - 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p =
      -(2 * T * (LaplaceTransform.realLaplaceTransform (auxF d) p -
        LaplaceTransform.realLaplaceTransform (auxF d) p₀)) := by linarith
  rw [h1_sub]
  field_simp [hp_ne]

/-- Small-$p$ pole asymptotic $p \bar{g}(p) \to \mathscr{A}_0 / (2 T_c(d) A_1)$ as $p \to 0^+$
at $T = T_c(d)$ for $d > 4$ (eq. (A.12)). -/
theorem tendsto_laplace_volterra_tc_high_dim {d α : ℝ} {g : ℝ → ℝ} (hd : 4 < d)
    (hα1 : -1 < α) (hα0 : α < 0) (hg : IsVolterraSol d α (criticalTemp d) g) :
    Tendsto (fun p : ℝ => p * LaplaceTransform.realLaplaceTransform g p) (𝓝[>] 0)
      (𝓝 (momentA d α 0 / (2 * criticalTemp d * momentF d 1))) := by
  have hTc_pos := criticalTemp_pos (by linarith : 2 < d)
  have hTc_eq : 2 * criticalTemp d * momentF d 0 = 1 := by
    rw [criticalTemp_def]
    field_simp [(momentF_pos (d := d) (i := 0) (by norm_num; linarith)).ne']
  have hA_lim : Tendsto (LaplaceTransform.realLaplaceTransform (auxA d α)) (𝓝[>] 0)
      (𝓝 (momentA d α 0)) := by
    rw [← realLaplaceTransform_auxA_zero d α]
    exact (continuousOn_realLaplaceTransform_auxA_Ici hα1 hα0 (by linarith) 0
      (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have hf_slope := tendsto_momentF_sub_laplace_auxF_high hd
  have hm1_pos := momentF_pos (d := d) (i := 1) (by norm_num; linarith)
  have hden_ne : 2 * criticalTemp d * momentF d 1 ≠ 0 := by positivity
  refine (hA_lim.div (hf_slope.const_mul (2 * criticalTemp d)) hden_ne).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
  rw [realLaplaceTransform_volterra_of_le_criticalTemp (by linarith) hα1 hα0 hTc_pos.le le_rfl
    hg hp]
  have hsub : 1 - 2 * criticalTemp d * LaplaceTransform.realLaplaceTransform (auxF d) p =
      2 * criticalTemp d * (momentF d 0 - LaplaceTransform.realLaplaceTransform (auxF d) p) := by
    linarith
  simp only [Pi.div_apply, hsub]
  field_simp [hp.ne', hTc_pos.ne']

end SupercriticalAndCriticalPoles

end Papers.arxiv_2305_18155

end
