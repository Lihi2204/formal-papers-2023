module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On blow-up
   conditions for nonlinear higher order evolution inequalities", arXiv:2309.00574,
   https://arxiv.org/abs/2309.00574, DOI: https://doi.org/10.1007/s00028-024-01027-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00574.WeakSolutions

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Power-Law and Critical Logarithmic Nonlinearities and Sharpness Witnesses

Minorant comparison for global weak solutions, admissibility and improper integral characterizations
for power-law and critical logarithmic nonlinearities, $p$-diffusion Carathéodory operators,
spatial derivative integral cancellation, spatially homogeneous ODE-to-PDE weak-solution lifting,
and exponential sharpness witnesses for the semilinear wave inequality for A. A. Kon'kov and
A. E. Shishkov, *On blow-up conditions for nonlinear higher order evolution inequalities*
(`sn-konkov-shishkov.tex`, arXiv:2309.00574).

## Main declarations
- **Minorant comparison & power-law nonlinearities**: `IsGlobalWeakSolution.of_le_on_nonneg`,
  `isAdmissibleNonlinearity_rpow`, `hasFiniteUpperTimeIntegral_rpow`,
  `hasFiniteUpperSpaceIntegral_rpow`, `hasInfiniteLowerIntegral_rpow`,
  `hasFiniteWaveUpperIntegral_rpow`, `not_hasFiniteWaveUpperIntegral_rpow_of_le_one`,
  `hasInfiniteWaveLowerIntegral_rpow`.
- **Critical logarithmic nonlinearities**: `criticalLogNonlinearity_nonneg`,
  `criticalLogNonlinearity_neg_one_le`, `continuousOn_criticalLogNonlinearity`,
  `isAdmissibleNonlinearity_criticalLogNonlinearity_neg_one`, `criticalExponent_time_one`,
  `hasFiniteUpperTimeIntegral_criticalLogNonlinearity_neg_one`,
  `hasFiniteUpperSpaceIntegral_criticalLogNonlinearity_neg_one`,
  `hasInfiniteLowerIntegral_criticalLogNonlinearity_neg_one`.
- **Nonlinear $p$-diffusion operator, spatial cancellation, and ODE/wave witnesses**:
  `porousMediumCoeff`, `isAdmissibleOperator_porousMediumCoeff`, `criticalExponent_heat`,
  `sum_multiIndexFinset_porousMediumCoeff`, `integral_spatialPartialDeriv_eq_zero`,
  `isGlobalWeakSolution_const_space_of_ode`, `not_isTrivialOnHalfSpace_const_space_of_pos`,
  `isGlobalWeakEquationSolution_wave_exp`, `isGlobalWeakSolution_wave_exp_of_le_one`,
  `not_isTrivialOnHalfSpace_exp`.

## Source correspondence (`sn-konkov-shishkov.tex`)
- Section 1 (`\label{sec1}`, lines 166–365):
  `IsGlobalWeakSolution.of_le_on_nonneg`, `porousMediumCoeff`,
  `isAdmissibleOperator_porousMediumCoeff`, `sum_multiIndexFinset_porousMediumCoeff`.
- Section 2, Remark 1 (`\label{R2.1}`, lines 557–610): `criticalExponent_heat`,
  `integral_spatialPartialDeriv_eq_zero`, `isGlobalWeakSolution_const_space_of_ode`,
  `not_isTrivialOnHalfSpace_const_space_of_pos`.
- Section 2, Remark 2 (`\label{R2.2}`, lines 659–696):
  `hasFiniteWaveUpperIntegral_rpow`, `not_hasFiniteWaveUpperIntegral_rpow_of_le_one`,
  `hasInfiniteWaveLowerIntegral_rpow`, `isGlobalWeakEquationSolution_wave_exp`,
  `isGlobalWeakSolution_wave_exp_of_le_one`, `not_isTrivialOnHalfSpace_exp`.
- Section 2, Example 1 (`\label{E2.1}`, lines 698–717):
  `isAdmissibleNonlinearity_rpow`, `hasFiniteUpperTimeIntegral_rpow`,
  `hasFiniteUpperSpaceIntegral_rpow`, `hasInfiniteLowerIntegral_rpow`.
- Section 2, Example 2 (`\label{E2.2}`, lines 719–746):
  `criticalLogNonlinearity_nonneg`, `criticalLogNonlinearity_neg_one_le`,
  `continuousOn_criticalLogNonlinearity`, `criticalExponent_time_one`,
  `isAdmissibleNonlinearity_criticalLogNonlinearity_neg_one`,
  `hasFiniteUpperTimeIntegral_criticalLogNonlinearity_neg_one`,
  `hasFiniteUpperSpaceIntegral_criticalLogNonlinearity_neg_one`,
  `hasInfiniteLowerIntegral_criticalLogNonlinearity_neg_one`.

## Formalization Notes
None.
-/

public section

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ContDiff
namespace Papers.arxiv_2309_00574

/-! ### 1. Nonlinearity Minorant Comparison for Global Weak Solutions -/
section MinorantComparison
/-- Pointwise minorant comparison: if $u$ is a global weak solution with nonlinearity $g$, and $f$
is continuous and nonnegative on $[0, \infty)$ with $f \le g$ on $[0, \infty)$, then $u$ is also a
global weak solution with nonlinearity $f$. -/
lemma IsGlobalWeakSolution.of_le_on_nonneg {n k m : ℕ} {p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f g : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hu : IsGlobalWeakSolution n k m p a uInit g u)
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_nn : ∀ ζ : ℝ, 0 ≤ ζ → 0 ≤ f ζ)
    (hfg : ∀ ζ : ℝ, 0 ≤ ζ → f ζ ≤ g ζ) : IsGlobalWeakSolution n k m p a uInit f u := by
  rcases isGlobalWeakSolution_iff.mp hu with ⟨hu1, hup, hug, hineq⟩
  have hf_abs : Continuous (fun ζ : ℝ ↦ f |ζ|) :=
    hf_cont.comp_continuous continuous_abs fun ζ ↦ abs_nonneg ζ
  have huf : MemLocLpHalfSpace n 1 (fun z ↦ f |u z|) :=
    memLocLpHalfSpace_one_iff_integrableOn.mpr fun r hr ↦
      (memLocLpHalfSpace_one_iff_integrableOn.mp hug r hr).mono'
        (hf_abs.comp_aestronglyMeasurable (memLocLpHalfSpace_iff.mp hu1 r hr).aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn |u z| (abs_nonneg (u z)))]
          exact hfg |u z| (abs_nonneg (u z)))
  refine isGlobalWeakSolution_iff.mpr ⟨hu1, hup, huf, fun φ hφ_cd hφ_supp hφ_nn ↦ ?_⟩
  have hmono : (∫ z in upperHalfSpace n, f |u z| * φ z) ≤ ∫ z in upperHalfSpace n, g |u z| * φ z :=
    setIntegral_mono (huf.integrableOn_mul_of_hasCompactSupport hφ_cd.continuous hφ_supp)
      (hug.integrableOn_mul_of_hasCompactSupport hφ_cd.continuous hφ_supp)
      fun z ↦ mul_le_mul_of_nonneg_right (hfg |u z| (abs_nonneg (u z))) (hφ_nn z)
  linarith [hineq φ hφ_cd hφ_supp hφ_nn]
end MinorantComparison

/-! ### 2. Power-Law Nonlinearities -/
section PowerLaw

/-- For $0 < p \le q$ and $1 \le q$, $\zeta \mapsto \zeta^q$ is an admissible nonlinearity. -/
lemma isAdmissibleNonlinearity_rpow {p q : ℝ} (hp : 0 < p) (hq1 : 1 ≤ q) (hqp : p ≤ q) :
    IsAdmissibleNonlinearity p (fun ζ : ℝ ↦ ζ ^ q) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq1; have hqp1 : 1 ≤ q / p := (one_le_div hp).mpr hqp
  have heq : Set.EqOn (fun ζ : ℝ ↦ (ζ ^ (1 / p)) ^ q) (fun ζ : ℝ ↦ ζ ^ (q / p)) (Set.Ici 0) :=
    fun ζ hζ ↦ by dsimp only; rw [← Real.rpow_mul hζ, one_div_mul_eq_div]
  refine isAdmissibleNonlinearity_iff.mpr ⟨fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx hxy hq0,
    convexOn_rpow hq1, fun _ hx _ hy hxy ↦ ?_, (convexOn_rpow hqp1).congr heq.symm,
    fun _ hζ ↦ Real.rpow_pos_of_pos hζ q⟩
  rw [heq hx, heq hy]; exact Real.rpow_le_rpow hx hxy (zero_le_one.trans hqp1)
private lemma lintegral_ofReal_lt_top_of_integrableOn {s : Set ℝ} {g : ℝ → ℝ}
    (hs : MeasurableSet s) (hnn : ∀ x ∈ s, 0 ≤ g x) (hg : IntegrableOn g s volume) :
    (∫⁻ x in s, ENNReal.ofReal (g x)) < ⊤ :=
  (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem hs hnn)).mp hg.2
private lemma lintegral_Ioi_rpow_eq_top_of_ge {a c : ℝ} (ha : -1 ≤ a) (hc : 0 < c) :
    (∫⁻ x in Set.Ioi c, ENNReal.ofReal (x ^ a)) = ⊤ := by
  by_contra hlt; have hcont : ContinuousOn (fun x : ℝ ↦ x ^ a) (Set.Ioi c) :=
    continuousOn_id.rpow_const fun _ hx ↦ Or.inl (hc.trans hx).ne'
  exact not_integrableOn_Ioi_rpow_of_neg_one_le ha ⟨hcont.aestronglyMeasurable measurableSet_Ioi,
    (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx ↦
      Real.rpow_nonneg (hc.trans hx).le a)).mpr (lt_top_iff_ne_top.mpr hlt)⟩
private lemma lintegral_Ioo_rpow_eq_top_of_le {a c : ℝ} (ha : a ≤ -1) (hc : 0 < c) :
    (∫⁻ x in Set.Ioo (0 : ℝ) c, ENNReal.ofReal (x ^ a)) = ⊤ := by
  by_contra hlt; have hcont : ContinuousOn (fun x : ℝ ↦ x ^ a) (Set.Ioo (0 : ℝ) c) :=
    continuousOn_id.rpow_const fun _ hx ↦ Or.inl hx.1.ne'
  exact ha.not_gt ((intervalIntegral.integrableOn_Ioo_rpow_iff hc).mp
    ⟨hcont.aestronglyMeasurable measurableSet_Ioo,
      (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hx ↦
        Real.rpow_nonneg hx.1.le a)).mpr (lt_top_iff_ne_top.mpr hlt)⟩)
private lemma lintegral_upper_rpow_lt_top {d : ℕ} {r q : ℝ} (hd : 1 ≤ d) (hrq : r < q) :
    (∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal (ζ ^ (r / d - 1) / (ζ ^ q) ^ ((1 : ℝ) / d))) < ⊤ := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.succ_le_iff.mp hd)
  have hexp : (r - q) / (d : ℝ) - 1 < -1 := by
    linarith [div_neg_of_neg_of_pos (sub_neg.mpr hrq) hd_pos]
  have heq : (∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal (ζ ^ (r / d - 1) / (ζ ^ q) ^ ((1 : ℝ) / d))) =
      ∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal (ζ ^ ((r - q) / (d : ℝ) - 1)) :=
    setLIntegral_congr_fun measurableSet_Ioi fun ζ hζ ↦ by
      have hζ0 : 0 < ζ := zero_lt_one.trans hζ
      rw [← Real.rpow_mul hζ0.le, ← Real.rpow_sub hζ0]; congr 2; ring
  rw [heq]; exact lintegral_ofReal_lt_top_of_integrableOn measurableSet_Ioi
    (fun _ hζ ↦ Real.rpow_nonneg (zero_lt_one.trans hζ).le _)
    (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one)

/-- For $k \ge 1$ and $q > 1$, $\zeta \mapsto \zeta^q$ satisfies `HasFiniteUpperTimeIntegral`. -/
lemma hasFiniteUpperTimeIntegral_rpow {k : ℕ} {q : ℝ} (hk : 1 ≤ k) (hq : 1 < q) :
    HasFiniteUpperTimeIntegral k (fun ζ : ℝ ↦ ζ ^ q) :=
  hasFiniteUpperTimeIntegral_iff.mpr (lintegral_upper_rpow_lt_top hk hq)
/-- For $m \ge 1$ and $p < q$, $\zeta \mapsto \zeta^q$ satisfies `HasFiniteUpperSpaceIntegral`. -/
lemma hasFiniteUpperSpaceIntegral_rpow {m : ℕ} {p q : ℝ} (hm : 1 ≤ m) (hpq : p < q) :
    HasFiniteUpperSpaceIntegral m p (fun ζ : ℝ ↦ ζ ^ q) :=
  hasFiniteUpperSpaceIntegral_iff.mpr (lintegral_upper_rpow_lt_top hm hpq)
/-- For $q \le \gamma$, $\zeta \mapsto \zeta^q$ satisfies `HasInfiniteLowerIntegral`. -/
lemma hasInfiniteLowerIntegral_rpow {q γ : ℝ} (hq : q ≤ γ) :
    HasInfiniteLowerIntegral γ (fun ζ : ℝ ↦ ζ ^ q) := by
  have heq : (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ q / r ^ (1 + γ))) =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (q - (1 + γ))) :=
    setLIntegral_congr_fun measurableSet_Ioo fun _ hr ↦ by rw [← Real.rpow_sub hr.1]
  rw [hasInfiniteLowerIntegral_iff, heq]
  exact lintegral_Ioo_rpow_eq_top_of_le (by linarith) zero_lt_one
/-- For $q > 1$, $\zeta \mapsto \zeta^q$ satisfies `HasFiniteWaveUpperIntegral`. -/
lemma hasFiniteWaveUpperIntegral_rpow {q : ℝ} (hq : 1 < q) :
    HasFiniteWaveUpperIntegral (fun ζ : ℝ ↦ ζ ^ q) :=
  (hasFiniteWaveUpperIntegral_iff_time_and_space
    (fun _ hζ ↦ Real.rpow_nonneg (zero_lt_one.trans hζ).le q)).mpr
    ⟨hasFiniteUpperTimeIntegral_rpow (by norm_num) hq,
      hasFiniteUpperSpaceIntegral_rpow (by norm_num) hq⟩
/-- For $q \le 1$, $\zeta \mapsto \zeta^q$ fails `HasFiniteWaveUpperIntegral`. -/
lemma not_hasFiniteWaveUpperIntegral_rpow_of_le_one {q : ℝ} (hq : q ≤ 1) :
    ¬ HasFiniteWaveUpperIntegral (fun ζ : ℝ ↦ ζ ^ q) := by
  have heq : (∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal ((ζ ^ q * ζ) ^ (-(1 / 2 : ℝ)))) =
      ∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal (ζ ^ (-(q + 1) / 2)) :=
    setLIntegral_congr_fun measurableSet_Ioi fun ζ hζ ↦ by
      have hζ0 : 0 < ζ := zero_lt_one.trans hζ
      rw [← Real.rpow_add_one hζ0.ne', ← Real.rpow_mul hζ0.le]; congr 2; ring
  rw [hasFiniteWaveUpperIntegral_iff, heq,
    lintegral_Ioi_rpow_eq_top_of_ge (by linarith) zero_lt_one]; exact lt_irrefl ⊤
/-- For $n \ge 2$ and $q \le 1 + 2 / (n - 1)$, $\zeta \mapsto \zeta^q$ satisfies
`HasInfiniteWaveLowerIntegral`. -/
lemma hasInfiniteWaveLowerIntegral_rpow {n : ℕ} {q : ℝ} (hn : 2 ≤ n)
    (hq : q ≤ 1 + 2 / ((n : ℝ) - 1)) : HasInfiniteWaveLowerIntegral n (fun ζ : ℝ ↦ ζ ^ q) := by
  rw [hasInfiniteWaveLowerIntegral_iff_critical hn, criticalExponent_wave hn]
  exact hasInfiniteLowerIntegral_rpow hq

end PowerLaw

/-! ### 3. Critical Logarithmic Nonlinearity -/

section CriticalLog

private noncomputable def logPowerGen (a b μ z : ℝ) : ℝ :=
  if 0 < z then z ^ a * (Real.log (Real.exp 1 + z ^ (-b))) ^ μ else 0
private noncomputable def logPowerAux (a b z : ℝ) : ℝ :=
  if 0 < z then z ^ a / Real.log (Real.exp 1 + z ^ (-b)) else 0
private lemma logPowerAux_of_pos {a b z : ℝ} (hz : 0 < z) :
    logPowerAux a b z = z ^ a / Real.log (Real.exp 1 + z ^ (-b)) := by simp [logPowerAux, hz]
private lemma one_lt_log_exp_add_rpow {b z : ℝ} (hz : 0 < z) :
    1 < Real.log (Real.exp 1 + z ^ (-b)) := by
  simpa only [Real.log_exp] using
    Real.log_lt_log (Real.exp_pos 1) (lt_add_of_pos_right _ (Real.rpow_pos_of_pos hz (-b)))
private lemma one_lt_log_exp_add_one_div {ζ : ℝ} (hζ : 0 < ζ) :
    1 < Real.log (Real.exp 1 + 1 / ζ) := by
  simpa only [Real.rpow_neg_one, one_div] using one_lt_log_exp_add_rpow (b := 1) hζ
private lemma continuousOn_logPowerGen {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (logPowerGen a b μ) (Set.Ici 0) := by
  have hopen : ContinuousOn (fun z : ℝ ↦ z ^ a * (Real.log (Real.exp 1 + z ^ (-b))) ^ μ)
      (Set.Ioi 0) :=
    (continuousOn_id.rpow_const fun _ hz ↦ Or.inl (Set.mem_Ioi.mp hz).ne').mul
      (((continuousOn_const.add
        (continuousOn_id.rpow_const fun _ hz ↦ Or.inl (Set.mem_Ioi.mp hz).ne')).log fun _ hz ↦
          (add_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hz) (-b))).ne').rpow_const
        fun _ hz ↦ Or.inl (zero_lt_one.trans (one_lt_log_exp_add_rpow hz)).ne')
  intro z hz; rcases eq_or_lt_of_le (Set.mem_Ici.mp hz) with rfl | hz_pos
  · rw [← continuousWithinAt_Ioi_iff_Ici]
    change Tendsto (logPowerGen a b μ) (𝓝[>] 0) (𝓝 (logPowerGen a b μ 0))
    rw [show logPowerGen a b μ 0 = 0 by simp [logPowerGen]]
    let u : ℝ → ℝ := fun y ↦ Real.log (Real.exp 1 + y ^ (-b))
    have hu_top : Tendsto u (𝓝[>] 0) Filter.atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ (Real.exp 1)
        (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hb)))
    have hlim_zero : Tendsto (fun y : ℝ ↦ (Real.exp 1 + 1) ^ (a / b) *
        (u y ^ μ * Real.exp (-(a / b) * u y))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero μ (a / b) (div_pos ha hb)).comp
          hu_top).const_mul ((Real.exp 1 + 1) ^ (a / b))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [logPowerGen, Set.mem_Ioi.mp hy, ↓reduceIte]
      exact mul_nonneg (Real.rpow_nonneg hy.out.le a)
        (Real.rpow_nonneg (zero_lt_one.trans (one_lt_log_exp_add_rpow hy)).le μ)
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with y hy0 hy1
      simp only [logPowerGen, Set.mem_Ioi.mp hy0, ↓reduceIte]
      have hyb_lt : y ^ b < 1 := by
        simpa only [Real.one_rpow] using Real.rpow_lt_rpow hy0.out.le (Set.mem_Iio.mp hy1) hb
      have hyb_le : y ^ b ≤ (Real.exp 1 + 1) * Real.exp (-u y) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos (u y)),
          Real.exp_log (add_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos hy0 (-b))), mul_add,
          ← Real.rpow_add hy0, add_neg_cancel, Real.rpow_zero]; nlinarith [Real.exp_pos 1]
      have hy_rpow : y ^ a ≤ (Real.exp 1 + 1) ^ (a / b) * Real.exp (-(a / b) * u y) := by
        calc y ^ a = (y ^ b) ^ (a / b) := by
              rw [← Real.rpow_mul hy0.out.le, mul_div_cancel₀ _ hb.ne']
          _ ≤ ((Real.exp 1 + 1) * Real.exp (-u y)) ^ (a / b) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hy0.out.le b) hyb_le (div_pos ha hb).le
          _ = (Real.exp 1 + 1) ^ (a / b) * Real.exp (-(a / b) * u y) := by
              rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
      calc y ^ a * u y ^ μ
        _ ≤ ((Real.exp 1 + 1) ^ (a / b) * Real.exp (-(a / b) * u y)) * u y ^ μ :=
          mul_le_mul_of_nonneg_right hy_rpow
            (Real.rpow_nonneg (zero_lt_one.trans (one_lt_log_exp_add_rpow hy0)).le μ)
        _ = (Real.exp 1 + 1) ^ (a / b) * (u y ^ μ * Real.exp (-(a / b) * u y)) := by ring
  · refine ((hopen.continuousAt (Ioi_mem_nhds hz_pos)).congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hz_pos] with y hy; simp [logPowerGen, Set.mem_Ioi.mp hy]
private lemma continuousOn_logPowerAux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (logPowerAux a b) (Set.Ici 0) := by
  have heq : logPowerAux a b = logPowerGen a b (-1) := by
    ext z; by_cases hz : 0 < z <;>
      simp [logPowerAux, logPowerGen, hz, Real.rpow_neg_one, ← div_eq_mul_inv]
  exact heq ▸ continuousOn_logPowerGen ha hb
private noncomputable def logPowerDeriv1 (a b z : ℝ) : ℝ :=
  (z ^ a / (z * Real.log (Real.exp 1 + z ^ (-b)))) *
    (a + b * ((z ^ (-b) / (Real.exp 1 + z ^ (-b))) / Real.log (Real.exp 1 + z ^ (-b))))
private noncomputable def logPowerDeriv2 (a b z : ℝ) : ℝ :=
  let y := z ^ (-b); let L := Real.log (Real.exp 1 + y); let s := y / (Real.exp 1 + y)
  let u := b * (s / L)
  (z ^ a / (z ^ 2 * L)) * (a * (a - 1) + 2 * u ^ 2 + u * ((a - 1) + (a - b * (1 - s))))
private lemma hasDerivAt_rpow_div_self {c z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun w : ℝ ↦ w ^ c) (c * z ^ c / z) z := by
  convert Real.hasDerivAt_rpow_const (x := z) (p := c) (Or.inl hz.ne') using 1
  rw [Real.rpow_sub hz c 1, Real.rpow_one]; ring
private lemma hasDerivAt_logPowerAux {a b z : ℝ} (hz : 0 < z) :
    HasDerivAt (logPowerAux a b) (logPowerDeriv1 a b z) z := by
  have hE_pos : 0 < Real.exp 1 + z ^ (-b) := add_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos hz (-b))
  have hL_pos : 0 < Real.log (Real.exp 1 + z ^ (-b)) :=
    zero_lt_one.trans (one_lt_log_exp_add_rpow hz)
  have hL_d := ((hasDerivAt_rpow_div_self (c := -b) hz).const_add (Real.exp 1)).log hE_pos.ne'
  have hg_d : HasDerivAt (fun w : ℝ ↦ w ^ a / Real.log (Real.exp 1 + w ^ (-b)))
      (logPowerDeriv1 a b z) z := by
    refine ((hasDerivAt_rpow_div_self (c := a) hz).fun_div hL_d hL_pos.ne').congr_deriv ?_
    dsimp [logPowerDeriv1]; have hz_ne := hz.ne'; have hE_ne := hE_pos.ne'; have hL_ne := hL_pos.ne'
    field_simp [hz_ne, hE_ne, hL_ne]; ring
  refine hg_d.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hz] with w hw using logPowerAux_of_pos hw
private lemma hasDerivAt_logPowerDeriv1 {a b z : ℝ} (hz : 0 < z) :
    HasDerivAt (logPowerDeriv1 a b) (logPowerDeriv2 a b z) z := by
  have hE_pos : 0 < Real.exp 1 + z ^ (-b) := add_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos hz (-b))
  have hL_pos : 0 < Real.log (Real.exp 1 + z ^ (-b)) :=
    zero_lt_one.trans (one_lt_log_exp_add_rpow hz)
  have hy_d := hasDerivAt_rpow_div_self (c := -b) hz
  have hE_d := hy_d.const_add (Real.exp 1); have hL_d := hE_d.log hE_pos.ne'
  have hzL_d : HasDerivAt (fun w : ℝ ↦ w * Real.log (Real.exp 1 + w ^ (-b)))
      (Real.log (Real.exp 1 + z ^ (-b)) - b * z ^ (-b) / (Real.exp 1 + z ^ (-b))) z := by
    refine ((hasDerivAt_id' z).fun_mul hL_d).congr_deriv ?_
    have hz_ne := hz.ne'; have hE_ne := hE_pos.ne'; field_simp [hz_ne, hE_ne]; ring
  have hq1_d := (hasDerivAt_rpow_div_self (c := a) hz).fun_div hzL_d (mul_pos hz hL_pos).ne'
  have hq2_d := (((hy_d.fun_div hE_d hE_pos.ne').fun_div hL_d hL_pos.ne').const_mul b).const_add a
  refine (hq1_d.fun_mul hq2_d).congr_deriv ?_
  dsimp [logPowerDeriv2]; have hz_ne := hz.ne'; have hE_ne := hE_pos.ne'; have hL_ne := hL_pos.ne'
  field_simp [hz_ne, hE_ne, hL_ne]; ring
private lemma logPowerDeriv1_pos {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    0 < logPowerDeriv1 a b z := by
  dsimp [logPowerDeriv1]; have hy_pos : 0 < z ^ (-b) := Real.rpow_pos_of_pos hz (-b)
  have hL_pos : 0 < Real.log (Real.exp 1 + z ^ (-b)) :=
    zero_lt_one.trans (one_lt_log_exp_add_rpow hz)
  exact mul_pos (div_pos (Real.rpow_pos_of_pos hz a) (mul_pos hz hL_pos))
    (add_pos ha (mul_pos hb (div_pos (div_pos hy_pos (add_pos (Real.exp_pos 1) hy_pos)) hL_pos)))
private lemma logPowerDeriv2_pos {a b z : ℝ} (ha : 1 < a) (hb : 0 < b) (hba : b < a)
    (hz : 0 < z) : 0 < logPowerDeriv2 a b z := by
  dsimp [logPowerDeriv2]; have hy_pos : 0 < z ^ (-b) := Real.rpow_pos_of_pos hz (-b)
  have hE_pos : 0 < Real.exp 1 + z ^ (-b) := add_pos (Real.exp_pos 1) hy_pos
  have hL_pos : 0 < Real.log (Real.exp 1 + z ^ (-b)) :=
    zero_lt_one.trans (one_lt_log_exp_add_rpow hz)
  set s := z ^ (-b) / (Real.exp 1 + z ^ (-b)); have hs_pos : 0 < s := div_pos hy_pos hE_pos
  have hs_lt_one : s < 1 := (div_lt_one hE_pos).mpr (lt_add_of_pos_left _ (Real.exp_pos 1))
  have hu_pos : 0 < b * (s / Real.log (Real.exp 1 + z ^ (-b))) := mul_pos hb (div_pos hs_pos hL_pos)
  have h1s_lt : b * (1 - s) < a := by linarith [mul_lt_mul_of_pos_left (by linarith : 1 - s < 1) hb]
  have ha1 : 0 < a * (a - 1) := mul_pos (zero_lt_one.trans ha) (by linarith)
  have ha2 : 0 ≤ 2 * (b * (s / Real.log (Real.exp 1 + z ^ (-b)))) ^ 2 := by positivity
  have ha3 : 0 < b * (s / Real.log (Real.exp 1 + z ^ (-b))) * ((a - 1) + (a - b * (1 - s))) :=
    mul_pos hu_pos (by linarith)
  exact mul_pos (div_pos (Real.rpow_pos_of_pos hz a) (mul_pos (sq_pos_of_pos hz) hL_pos))
    (by linarith)
private lemma strictMonoOn_logPowerAux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (logPowerAux a b) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_logPowerAux ha hb) fun z hz ↦ ?_
  rw [interior_Ici] at hz; rw [(hasDerivAt_logPowerAux hz).deriv]; exact logPowerDeriv1_pos ha hb hz
private lemma convexOn_logPowerAux {a b : ℝ} (ha : 1 < a) (hb : 0 < b) (hba : b < a) :
    ConvexOn ℝ (Set.Ici 0) (logPowerAux a b) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := logPowerDeriv1 a b)
    (f'' := logPowerDeriv2 a b) (convex_Ici 0) (continuousOn_logPowerAux (zero_lt_one.trans ha) hb)
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · rw [interior_Ici] at hz; exact (hasDerivAt_logPowerAux hz).hasDerivWithinAt
  · rw [interior_Ici] at hz; exact (hasDerivAt_logPowerDeriv1 hz).hasDerivWithinAt
  · rw [interior_Ici] at hz; exact (logPowerDeriv2_pos ha hb hba hz).le

/-- Nonnegativity of `criticalLogNonlinearity` on $\mathbb{R}$. -/
lemma criticalLogNonlinearity_nonneg (n m : ℕ) (p μ ζ : ℝ) :
    0 ≤ criticalLogNonlinearity n m p μ ζ := by
  rcases lt_or_ge 0 ζ with hζ | hζ
  · exact (criticalLogNonlinearity_pos hζ).le
  · rw [criticalLogNonlinearity_of_nonpos hζ]
/-- Pointwise dominance `criticalLogNonlinearity n m p (-1) ζ ≤ criticalLogNonlinearity n m p μ ζ`
for $\mu \ge -1$. -/
lemma criticalLogNonlinearity_neg_one_le {n m : ℕ} {p μ : ℝ} (hμ : -1 ≤ μ) (ζ : ℝ) :
    criticalLogNonlinearity n m p (-1) ζ ≤ criticalLogNonlinearity n m p μ ζ := by
  rcases lt_or_ge 0 ζ with hζ | hζ
  · rw [criticalLogNonlinearity_of_pos hζ, criticalLogNonlinearity_of_pos hζ]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_lt_log_exp_add_one_div hζ).le hμ)
      (Real.rpow_nonneg hζ.le _)
  · rw [criticalLogNonlinearity_of_nonpos hζ, criticalLogNonlinearity_of_nonpos hζ]
/-- Continuity of `criticalLogNonlinearity` on $[0, \infty)$ for $p > 0$. -/
lemma continuousOn_criticalLogNonlinearity {n m : ℕ} {p μ : ℝ} (hp : 0 < p) :
    ContinuousOn (criticalLogNonlinearity n m p μ) (Set.Ici 0) := by
  have heq : criticalLogNonlinearity n m p μ = logPowerGen (p + (m : ℝ) / n) 1 μ := by
    ext ζ; by_cases hζ : 0 < ζ
    · rw [criticalLogNonlinearity_of_pos hζ]; simp [logPowerGen, hζ, Real.rpow_neg_one, one_div]
    · rw [criticalLogNonlinearity_of_nonpos (not_lt.mp hζ)]; simp [logPowerGen, hζ]
  exact heq ▸ continuousOn_logPowerGen (add_pos_of_pos_of_nonneg hp (by positivity)) zero_lt_one
private lemma criticalLogNonlinearity_neg_one_eq_logPowerAux (n m : ℕ) (p : ℝ) :
    criticalLogNonlinearity n m p (-1) = logPowerAux (p + (m : ℝ) / n) 1 := by
  ext ζ; by_cases hζ : 0 < ζ
  · rw [criticalLogNonlinearity_of_pos hζ, logPowerAux_of_pos hζ, Real.rpow_neg_one,
      Real.rpow_neg_one, one_div, ← div_eq_mul_inv]
  · rw [criticalLogNonlinearity_of_nonpos (not_lt.mp hζ)]; simp [logPowerAux, hζ]
/-- For $n, m \ge 1$, $p > 0$, and $1 < p + m / n$, `criticalLogNonlinearity n m p (-1)` is an
admissible nonlinearity with exponent $p$. -/
lemma isAdmissibleNonlinearity_criticalLogNonlinearity_neg_one {n m : ℕ} {p : ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : 0 < p) (hcrit : 1 < p + (m : ℝ) / n) :
    IsAdmissibleNonlinearity p (criticalLogNonlinearity n m p (-1)) := by
  let a : ℝ := p + (m : ℝ) / n; have hf_eq := criticalLogNonlinearity_neg_one_eq_logPowerAux n m p
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  have ha'_gt_one : 1 < a / p := (one_lt_div hp).mpr (lt_add_of_pos_right p (div_pos hm_pos hn_pos))
  have hb'_pos : 0 < 1 / p := one_div_pos.mpr hp
  have hcomp_eq : Set.EqOn (fun ζ : ℝ ↦ criticalLogNonlinearity n m p (-1) (ζ ^ (1 / p)))
      (logPowerAux (a / p) (1 / p)) (Set.Ici 0) := fun ζ hζ ↦ by
    dsimp only; rcases eq_or_lt_of_le (Set.mem_Ici.mp hζ) with rfl | hζ_pos
    · rw [Real.zero_rpow hb'_pos.ne', criticalLogNonlinearity_zero]; simp [logPowerAux]
    · rw [hf_eq, logPowerAux_of_pos (Real.rpow_pos_of_pos hζ_pos (1 / p)),
        logPowerAux_of_pos hζ_pos, ← Real.rpow_mul hζ_pos.le, ← Real.rpow_mul hζ_pos.le,
        one_div_mul_eq_div, mul_neg_one]
  refine isAdmissibleNonlinearity_iff.mpr
    ⟨?_, ?_, ?_, ?_, fun _ hζ ↦ criticalLogNonlinearity_pos hζ⟩
  · rw [hf_eq]; exact (strictMonoOn_logPowerAux (zero_lt_one.trans hcrit) zero_lt_one).monotoneOn
  · rw [hf_eq]; exact convexOn_logPowerAux hcrit zero_lt_one hcrit
  · exact ((strictMonoOn_logPowerAux (zero_lt_one.trans ha'_gt_one) hb'_pos).monotoneOn).congr
      hcomp_eq.symm
  · exact (convexOn_logPowerAux ha'_gt_one hb'_pos (div_lt_div_of_pos_right hcrit hp)).congr
      hcomp_eq.symm
private lemma lintegral_Ioi_lt_top_of_le_const_rpow {g : ℝ → ℝ} {C β : ℝ} (hC : 0 ≤ C)
    (hβ : 1 < β) (hle : ∀ ζ : ℝ, 1 < ζ → g ζ ≤ C * ζ ^ (-β)) :
    (∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal (g ζ)) < ⊤ :=
  lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun ζ hζ ↦
    ENNReal.ofReal_le_ofReal (hle ζ hζ)) (lintegral_ofReal_lt_top_of_integrableOn measurableSet_Ioi
      (fun _ hζ ↦ mul_nonneg hC (Real.rpow_nonneg (zero_lt_one.trans hζ).le _))
      ((integrableOn_Ioi_rpow_of_lt (by linarith : -β < -1) zero_lt_one).const_mul C))
/-- For $1 < p + m / n$, `criticalLogNonlinearity n m p (-1)` satisfies
`HasFiniteUpperTimeIntegral` at $k = 1$. -/
lemma hasFiniteUpperTimeIntegral_criticalLogNonlinearity_neg_one {n m : ℕ} {p : ℝ}
    (hcrit : 1 < p + (m : ℝ) / n) :
    HasFiniteUpperTimeIntegral 1 (criticalLogNonlinearity n m p (-1)) := by
  rw [hasFiniteUpperTimeIntegral_iff]
  have hC : 0 ≤ Real.log (Real.exp 1 + 1) := (zero_lt_one.trans
    (by simpa only [div_one] using one_lt_log_exp_add_one_div zero_lt_one)).le
  refine lintegral_Ioi_lt_top_of_le_const_rpow hC hcrit fun ζ hζ ↦ ?_
  have hζ0 : 0 < ζ := zero_lt_one.trans hζ
  rw [Nat.cast_one, div_one, sub_self, Real.rpow_zero, Real.rpow_one,
    criticalLogNonlinearity_of_pos hζ0, Real.rpow_neg_one, ← div_eq_mul_inv, one_div_div,
    div_eq_mul_inv, ← Real.rpow_neg hζ0.le]
  exact mul_le_mul_of_nonneg_right
    (Real.log_le_log (add_pos (Real.exp_pos 1) (one_div_pos.mpr hζ0))
      (by linarith [(div_le_one hζ0).mpr hζ.le])) (Real.rpow_nonneg hζ0.le _)
/-- For $n, m \ge 1$, `criticalLogNonlinearity` at $\mu = -1$ satisfies
`HasFiniteUpperSpaceIntegral`. -/
lemma hasFiniteUpperSpaceIntegral_criticalLogNonlinearity_neg_one {n m : ℕ} {p : ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    HasFiniteUpperSpaceIntegral m p (criticalLogNonlinearity n m p (-1)) := by
  rw [hasFiniteUpperSpaceIntegral_iff]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  have hlog1_pos : 0 < Real.log (Real.exp 1 + 1) := by
    simpa only [div_one] using zero_lt_one.trans (one_lt_log_exp_add_one_div zero_lt_one)
  refine lintegral_Ioi_lt_top_of_le_const_rpow (Real.rpow_nonneg hlog1_pos.le ((1 : ℝ) / m))
    (by linarith [one_div_pos.mpr hn_pos] : 1 < 1 + 1 / (n : ℝ)) fun ζ hζ ↦ ?_
  have hζ0 : 0 < ζ := zero_lt_one.trans hζ
  have hlog_pos : 0 < Real.log (Real.exp 1 + 1 / ζ) :=
    zero_lt_one.trans (one_lt_log_exp_add_one_div hζ0)
  rw [criticalLogNonlinearity_of_pos hζ0,
    Real.mul_rpow (Real.rpow_nonneg hζ0.le _) (Real.rpow_nonneg hlog_pos.le _),
    ← Real.rpow_mul hζ0.le, ← Real.rpow_mul hlog_pos.le, neg_one_mul,
    Real.rpow_neg hlog_pos.le, ← div_eq_mul_inv, div_div_eq_mul_div, mul_comm (ζ ^ _),
    mul_div_assoc, ← Real.rpow_sub hζ0]
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  rw [show p / (m : ℝ) - 1 - (p + (m : ℝ) / n) * (1 / (m : ℝ)) = -(1 + 1 / (n : ℝ)) by
    field_simp [hm_ne]; ring]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hlog_pos.le (Real.log_le_log (add_pos (Real.exp_pos 1) (one_div_pos.mpr hζ0))
      (by linarith [(div_le_one hζ0).mpr hζ.le])) (one_div_pos.mpr hm_pos).le)
    (Real.rpow_nonneg hζ0.le _)
/-- For $n \ge 1$ and $k = 1$, `criticalExponent n 1 m p` simplifies to $p + m / n$. -/
lemma criticalExponent_time_one {n m : ℕ} {p : ℝ} (hn : 1 ≤ n) :
    criticalExponent n 1 m p = p + (m : ℝ) / n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [criticalExponent_def]; push_cast; field_simp [hn_ne]; ring
private lemma lintegral_Ioo_inv_mul_log_eq_top :
    (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (r * Real.log (Real.exp 1 + 1 / r)))) = ⊤ := by
  let C : ℝ := Real.log (Real.exp 1 + 1)
  have hC_gt_one : 1 < C := by simpa only [C, div_one] using one_lt_log_exp_add_one_div zero_lt_one
  let g : ℝ → ℝ := fun r ↦ 1 / (r * (C - Real.log r))
  have hg_le : ∀ r ∈ Set.Ioo (0 : ℝ) 1, g r ≤ 1 / (r * Real.log (Real.exp 1 + 1 / r)) := by
    rintro r ⟨hr0, _⟩
    have hlog_pos : 0 < Real.log (Real.exp 1 + 1 / r) :=
      zero_lt_one.trans (one_lt_log_exp_add_one_div hr0)
    have hsum_le : Real.exp 1 + 1 / r ≤ (Real.exp 1 + 1) / r := by
      rw [le_div_iff₀ hr0, add_mul, one_div_mul_cancel hr0.ne']; nlinarith [Real.exp_pos 1]
    exact one_div_le_one_div_of_le (mul_pos hr0 hlog_pos) (mul_le_mul_of_nonneg_left
      ((Real.log_le_log (add_pos (Real.exp_pos 1) (one_div_pos.mpr hr0)) hsum_le).trans_eq
        (Real.log_div (by positivity) hr0.ne')) hr0.le)
  have hg_top : (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (g r)) = ⊤ := by
    by_contra hlt; have hg_cont : ContinuousOn g (Set.Ioo (0 : ℝ) 1) :=
      continuousOn_const.div (continuousOn_id.mul
        (continuousOn_const.sub (Real.continuousOn_log.mono fun _ hr ↦ hr.1.ne')))
        fun _ hr ↦ (mul_pos hr.1 (by linarith [Real.log_neg hr.1 hr.2])).ne'
    have hg_nn : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g r := fun _ hr ↦
      one_div_nonneg.mpr (mul_pos hr.1 (by linarith [Real.log_neg hr.1 hr.2])).le
    have hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume :=
      ⟨hg_cont.aestronglyMeasurable measurableSet_Ioo,
        (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioo hg_nn)).mpr
          (lt_top_iff_ne_top.mpr hlt)⟩
    let I : ℝ := ∫ r in Set.Ioo (0 : ℝ) 1, g r; let b : ℝ := Real.exp (-1)
    have hb_lt_one : b < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    let M : ℝ := max 1 (I + |Real.log (C - Real.log b)| + 1); let ε : ℝ := Real.exp (-Real.exp M)
    have hε_lt_b : ε < b := Real.exp_lt_exp.mpr (neg_lt_neg
      (Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le (le_max_left _ _))))
    have hsub : Set.Ioc ε b ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hr ↦
      ⟨(Real.exp_pos _).trans hr.1, hr.2.trans_lt hb_lt_one⟩
    have hint_le : (∫ r in ε..b, g r) ≤ I := by
      rw [intervalIntegral.integral_of_le hε_lt_b.le]
      exact setIntegral_mono_set hg_int
        (ae_restrict_of_forall_mem measurableSet_Ioo hg_nn) (Eventually.of_forall hsub)
    let G : ℝ → ℝ := fun r ↦ -Real.log (C - Real.log r)
    have hftc : (∫ r in ε..b, g r) = G b - G ε := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦ ?_)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε_lt_b.le).mpr (hg_int.mono_set hsub))
      rw [Set.uIcc_of_le hε_lt_b.le] at hr; have hr0 : 0 < r := (Real.exp_pos _).trans_le hr.1
      have hCr_pos : 0 < C - Real.log r := by linarith [Real.log_neg hr0 (hr.2.trans_lt hb_lt_one)]
      have hd_inner : HasDerivAt (fun s : ℝ ↦ C - Real.log s) (-(r⁻¹)) r := by
        simpa using (Real.hasDerivAt_log hr0.ne').const_sub C
      convert (hd_inner.log hCr_pos.ne').neg using 1; dsimp [g]; field_simp [hr0.ne', hCr_pos.ne']
    have hGε : M < -G ε := by
      dsimp [G, ε]; rw [neg_neg, Real.log_exp, sub_neg_eq_add]
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos M)
        (lt_add_of_pos_left _ (zero_lt_one.trans hC_gt_one))
    have hGb : -|Real.log (C - Real.log b)| ≤ G b := neg_le_neg (le_abs_self _)
    linarith [le_max_right 1 (I + |Real.log (C - Real.log b)| + 1)]
  exact top_unique (hg_top ▸ setLIntegral_mono' measurableSet_Ioo fun r hr ↦
    ENNReal.ofReal_le_ofReal (hg_le r hr))
/-- For $n \ge 1$, `criticalLogNonlinearity n m p (-1)` satisfies `HasInfiniteLowerIntegral` at
`criticalExponent n 1 m p`. -/
lemma hasInfiniteLowerIntegral_criticalLogNonlinearity_neg_one {n m : ℕ} {p : ℝ} (hn : 1 ≤ n) :
    HasInfiniteLowerIntegral (criticalExponent n 1 m p) (criticalLogNonlinearity n m p (-1)) := by
  have heq : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (criticalLogNonlinearity n m p (-1) r / r ^ (1 + (p + (m : ℝ) / n)))) =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (r * Real.log (Real.exp 1 + 1 / r))) :=
    setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      have hr0 : 0 < r := hr.1
      have hpow_ne : r ^ (p + (m : ℝ) / n) ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
      rw [criticalLogNonlinearity_of_pos hr0, Real.rpow_neg_one, Real.rpow_add hr0 1 _,
        Real.rpow_one]; congr 1; field_simp [hr0.ne', hpow_ne]
  rw [criticalExponent_time_one hn, hasInfiniteLowerIntegral_iff, heq]
  exact lintegral_Ioo_inv_mul_log_eq_top
end CriticalLog

/-! ### 4. Nonlinear $p$-Diffusion Operator, Spatial Cancellation, Remark 1, and Remark 2 -/
section PorousMediumAndSharpness
/-- Principal $m$-th order power-diffusion Carathéodory coefficient
$a_\alpha(x, t, \zeta) = |\zeta|^{p - 1} \zeta$ on $\alpha = m e_j$ and $0$ otherwise. -/
noncomputable def porousMediumCoeff (n m : ℕ) (p : ℝ) (α : Fin n → ℕ) :
    EuclideanSpace ℝ (Fin n) × ℝ → ℝ → ℝ :=
  fun _ ζ ↦ if ∃ j : Fin n, α = Pi.single j m then |ζ| ^ (p - 1) * ζ else 0
lemma porousMediumCoeff_def (n m : ℕ) (p : ℝ) (α : Fin n → ℕ) : porousMediumCoeff n m p α =
    fun _ ζ ↦ if ∃ j : Fin n, α = Pi.single j m then |ζ| ^ (p - 1) * ζ else 0 := by rfl
@[grind =] lemma porousMediumCoeff_apply (n m : ℕ) (p : ℝ) (α : Fin n → ℕ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) (ζ : ℝ) : porousMediumCoeff n m p α z ζ =
      if ∃ j : Fin n, α = Pi.single j m then |ζ| ^ (p - 1) * ζ else 0 := by rfl
@[simp, grind =] lemma porousMediumCoeff_single {n m : ℕ} (p : ℝ) (j : Fin n)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) (ζ : ℝ) :
    porousMediumCoeff n m p (Pi.single j m) z ζ = |ζ| ^ (p - 1) * ζ := by
  have hex : ∃ i : Fin n, (Pi.single j m : Fin n → ℕ) = Pi.single i m := ⟨j, rfl⟩
  rw [porousMediumCoeff_apply]; simp [hex]
private lemma abs_signed_rpow_eq {p : ℝ} (hp : 0 < p) (ζ : ℝ) :
    |(|ζ| ^ (p - 1) * ζ)| = |ζ| ^ p := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · simp [Real.zero_rpow hp.ne']
  · have hpos : 0 < |ζ| := abs_pos.mpr hζ
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos (p - 1)), ← Real.rpow_add_one hpos.ne',
      sub_add_cancel]
private lemma continuous_signed_rpow {p : ℝ} (hp : 0 < p) :
    Continuous (fun ζ : ℝ ↦ |ζ| ^ (p - 1) * ζ) := by
  rw [continuous_iff_continuousAt]; intro ζ; rcases eq_or_ne ζ 0 with rfl | hζ
  · rw [ContinuousAt, mul_zero, tendsto_zero_iff_norm_tendsto_zero,
      show (fun y : ℝ ↦ ‖|y| ^ (p - 1) * y‖) = fun y : ℝ ↦ |y| ^ p from
        funext fun y ↦ by rw [Real.norm_eq_abs, abs_signed_rpow_eq hp y]]
    have hc : Continuous (fun y : ℝ ↦ |y| ^ p) := continuous_abs.rpow_const fun _ ↦ Or.inr hp.le
    simpa only [abs_zero, Real.zero_rpow hp.ne'] using (hc.continuousAt (x := 0)).tendsto
  · exact (continuous_abs.continuousAt.rpow_const
      (Or.inl (abs_pos.mpr hζ).ne')).mul continuousAt_id
/-- For $p > 0$, `porousMediumCoeff` is an admissible $m$-th order Carathéodory operator with
$A = 1$ and exponent $p$ (covering both slow and fast diffusion). -/
lemma isAdmissibleOperator_porousMediumCoeff {n m : ℕ} {p : ℝ} (hp : 0 < p) :
    IsAdmissibleOperator n m 1 p (porousMediumCoeff n m p) := by
  rw [isAdmissibleOperator_iff]; intro α _
  refine ⟨fun _ ↦ aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ ?_,
    Eventually.of_forall fun _ ζ ↦ ?_⟩
  · by_cases h : ∃ j : Fin n, α = Pi.single j m <;>
      simp [porousMediumCoeff_def, h, continuous_signed_rpow hp, continuous_const]
  · rw [one_mul, porousMediumCoeff_apply]; by_cases h : ∃ j : Fin n, α = Pi.single j m
    · simp only [h, ↓reduceIte, abs_signed_rpow_eq hp ζ, le_rfl]
    · simp [h, Real.rpow_nonneg (abs_nonneg ζ) p]
/-- For $m \ge 1$, summing `porousMediumCoeff` over $|\alpha| = m$ collapses to coordinate axes. -/
lemma sum_multiIndexFinset_porousMediumCoeff {n m : ℕ} (hm : 1 ≤ m) (p : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) (ζ : ℝ) (φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    ∑ α ∈ multiIndexFinset n m,
        (-1 : ℝ) ^ m * porousMediumCoeff n m p α z ζ * spatialMultiDeriv α φ z =
      ∑ j : Fin n, (-1 : ℝ) ^ m * (|ζ| ^ (p - 1) * ζ) * spatialMultiDeriv (Pi.single j m) φ z := by
  classical
  have hm_ne : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have hsub : (Finset.univ.image fun j : Fin n ↦ (Pi.single j m : Fin n → ℕ)) ⊆
      multiIndexFinset n m := fun α hα ↦ by
    rcases Finset.mem_image.mp hα with ⟨j, _, rfl⟩; exact single_mem_multiIndexFinset j m
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun i _ j _ hij ↦ by
      by_contra hne; have hval := congr_fun hij i; simp [hne, hm_ne] at hval)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [porousMediumCoeff_single]
  · intro α _ hnot
    simp [porousMediumCoeff_apply, show ¬ ∃ j : Fin n, α = Pi.single j m from fun ⟨j, hj⟩ ↦
      hnot (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))]
/-- For $n \ge 1$, the critical Fujita--Hayakawa heat exponent `criticalExponent n 1 2 1` equals
$1 + 2 / n$. -/
lemma criticalExponent_heat {n : ℕ} (hn : 1 ≤ n) : criticalExponent n 1 2 1 = 1 + 2 / (n : ℝ) := by
  simpa using criticalExponent_time_one (m := 2) (p := 1) hn
private lemma contDiff_lineDeriv_vec {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ lineDeriv ℝ g x v) := by
  rw [show (fun x ↦ lineDeriv ℝ g x v) = fun x ↦ fderiv ℝ g x v from
    funext fun x ↦ (hg.differentiable (by simp) x).lineDeriv_eq_fderiv]
  exact ((ContinuousLinearMap.apply ℝ ℝ v).contDiff (n := (⊤ : ℕ∞))).comp
    (hg.fderiv_right (by simp))
private lemma contDiff_foldr_lineDeriv {n : ℕ} :
    ∀ (l : List (Fin n)) {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g →
      ContDiff ℝ (⊤ : ℕ∞)
        (l.foldr (fun j h x ↦ lineDeriv ℝ h x (EuclideanSpace.single j (1 : ℝ))) g)
  | [], _, hg => hg
  | j :: l, _, hg =>
    contDiff_lineDeriv_vec (EuclideanSpace.single j (1 : ℝ)) (contDiff_foldr_lineDeriv l hg)
private lemma hasCompactSupport_lineDeriv_const {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) {g : E → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x ↦ lineDeriv ℝ g x v) := by
  refine HasCompactSupport.of_support_subset_isCompact hg fun x hx ↦ ?_
  by_contra hx_not; rw [notMem_tsupport_iff_eventuallyEq] at hx_not
  have hev : (fun t : ℝ ↦ g (x + t • v)) =ᶠ[𝓝 0] (fun _ : ℝ ↦ (0 : ℝ)) :=
    hx_not.comp_tendsto (by simpa using (show ContinuousAt (fun t : ℝ ↦ x + t • v) 0 by
      fun_prop).tendsto)
  exact Function.mem_support.mp hx (by
    change deriv (fun t : ℝ ↦ g (x + t • v)) 0 = 0; rw [hev.deriv_eq, deriv_const])
private lemma hasCompactSupport_foldr_lineDeriv {n : ℕ} :
    ∀ (l : List (Fin n)) {g : EuclideanSpace ℝ (Fin n) → ℝ}, HasCompactSupport g →
      HasCompactSupport
        (l.foldr (fun j h x ↦ lineDeriv ℝ h x (EuclideanSpace.single j (1 : ℝ))) g)
  | [], _, hg => hg
  | _ :: l, _, hg =>
    hasCompactSupport_lineDeriv_const _ (hasCompactSupport_foldr_lineDeriv l hg)
private lemma integral_lineDeriv_eq_zero {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_supp : HasCompactSupport g) : ∫ x, lineDeriv ℝ g x v = 0 := by
  let dg : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ lineDeriv ℝ g x v
  have hdg_cont : Continuous dg := (contDiff_lineDeriv_vec v hg_cd).continuous
  have hdg_supp : HasCompactSupport dg := hasCompactSupport_lineDeriv_const v hg_supp
  obtain ⟨R, hR⟩ := hdg_supp.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨M, hM⟩ := hdg_supp.exists_bound_of_continuous hdg_cont
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (max R 0 + ‖v‖)
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := K.indicator fun _ ↦ max M 0
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hF_meas : ∀ᶠ s : ℝ in 𝓝 0, AEStronglyMeasurable (fun x ↦ g (x + s • v)) volume :=
    Eventually.of_forall fun _ ↦
      (hg_cd.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hF0_int : Integrable (fun x ↦ g (x + (0 : ℝ) • v)) volume := by
    simpa only [zero_smul, add_zero] using hg_cd.continuous.integrable_of_hasCompactSupport hg_supp
  have hF'0_meas : AEStronglyMeasurable (fun x ↦ dg (x + (0 : ℝ) • v)) volume := by
    simpa only [zero_smul, add_zero] using hdg_cont.aestronglyMeasurable
  have hdom : ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball (0 : ℝ) 1, ‖dg (x + s • v)‖ ≤ bound x :=
    Eventually.of_forall fun x s hs ↦ by
      by_cases hxK : x ∈ K
      · simp only [bound, Set.indicator_of_mem hxK]; exact (hM (x + s • v)).trans (le_max_left M 0)
      · simp only [bound, Set.indicator_of_notMem hxK]
        have hx_gt : max R 0 + ‖v‖ < ‖x‖ := by
          simpa only [K, Metric.mem_closedBall, dist_zero_right, not_le] using hxK
        have hs_lt : |s| < 1 := by
          simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hs
        have hsv_le : ‖s • v‖ ≤ ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg v) hs_lt.le
        have hy_not_ball : x + s • v ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
          rw [Metric.mem_ball, dist_zero_right, not_lt]
          have htri : ‖x‖ ≤ ‖x + s • v‖ + ‖s • v‖ := by
            simpa only [add_neg_cancel_right, norm_neg] using norm_add_le (x + s • v) (-(s • v))
          linarith [le_max_left R 0]
        simp [image_eq_zero_of_notMem_tsupport fun hyt ↦ hy_not_ball (hR hyt)]
  have hdiff : ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ g (x + t • v)) (dg (x + s • v)) s :=
    Eventually.of_forall fun x s _ ↦ by
      have hcd_line : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ g (x + t • v)) :=
        hg_cd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
      have hshift : deriv (fun t : ℝ ↦ g (x + t • v)) s = dg (x + s • v) := by
        change deriv (fun t : ℝ ↦ g (x + t • v)) s =
          deriv (fun u : ℝ ↦ g ((x + s • v) + u • v)) 0
        rw [show (fun u : ℝ ↦ g ((x + s • v) + u • v)) = fun u : ℝ ↦ g (x + (s + u) • v) from
          funext fun _ ↦ by rw [add_assoc, ← add_smul],
          deriv_comp_const_add (fun u : ℝ ↦ g (x + u • v)) s 0, add_zero]
      exact hshift ▸ (hcd_line.differentiable (by simp) s).hasDerivAt
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hF_meas hF0_int hF'0_meas hdom hbound_int hdiff).2
  have hconst_d : HasDerivAt (fun s : ℝ ↦ ∫ x, g (x + s • v)) 0 0 := by
    rw [show (fun s : ℝ ↦ ∫ x, g (x + s • v)) = fun _ : ℝ ↦ ∫ x, g x from
      funext fun s ↦ integral_add_right_eq_self g (s • v)]; exact hasDerivAt_const 0 (∫ x, g x)
  simpa only [dg, zero_smul, add_zero] using hparam.unique hconst_d
/-- Every nontrivial spatial partial derivative ($|\alpha| \ge 1$) of $\psi \in C_c^\infty$ has
zero integral over $\mathbb{R}^n$. -/
lemma integral_spatialPartialDeriv_eq_zero {n : ℕ} {α : Fin n → ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hα : 1 ≤ ∑ j, α j) (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_supp : HasCompactSupport ψ) : ∫ x, spatialPartialDeriv α ψ x = 0 := by
  let l := (List.ofFn fun j : Fin n ↦ List.replicate (α j) j).flatten
  have hlen : l.length = ∑ j, α j := by
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [spatialPartialDeriv_def]
  change ∫ x, l.foldr (fun j h y ↦ lineDeriv ℝ h y (EuclideanSpace.single j (1 : ℝ))) ψ x = 0
  cases hl : l with
  | nil => have hzero : ∑ j, α j = 0 := by simpa [hl] using hlen.symm
           omega
  | cons j l' =>
    exact integral_lineDeriv_eq_zero (EuclideanSpace.single j (1 : ℝ))
      (contDiff_foldr_lineDeriv l' hψ_cd) (hasCompactSupport_foldr_lineDeriv l' hψ_supp)
private lemma restrict_upperHalfSpace_eq_prod (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).restrict (upperHalfSpace n) =
      volume.prod (volume.restrict (Set.Ioi (0 : ℝ))) := by
  rw [upperHalfSpace_def, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
private lemma memLocLpHalfSpace_of_continuous (n : ℕ) (q : ℝ≥0∞)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hu : Continuous u) : MemLocLpHalfSpace n q u := by
  rw [memLocLpHalfSpace_iff]; intro r _
  let K : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    Metric.closedBall 0 (max r 0) ×ˢ Set.Icc 0 (max (r ^ (1 : ℝ)) 0)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (max r 0)).prod
    isCompact_Icc).exists_bound_of_continuousOn hu.continuousOn
  have hsub : scaledCylinder n r 1 ⊆ K := fun z hz ↦ by
    rcases mem_scaledCylinder.mp hz with ⟨hz1, hz2_pos, hz2_lt⟩
    exact ⟨Metric.mem_closedBall.mpr ((dist_zero_right z.1).trans_le
      (hz1.le.trans (le_max_left r 0))), hz2_pos.le, hz2_lt.le.trans (le_max_left _ 0)⟩
  have : IsFiniteMeasure (volume.restrict (scaledCylinder n r 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_scaledCylinder_lt_top n r 1⟩
  exact (memLp_top_of_bound hu.aestronglyMeasurable C (ae_restrict_of_forall_mem
    (measurableSet_scaledCylinder n r 1) fun z hz ↦ hC z (hsub hz))).mono_exponent le_top
private lemma contDiff_iteratedDeriv_top (k : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k g) :=
  contDiff_of_differentiable_iteratedDeriv fun m _ ↦ by
    rw [show iteratedDeriv m (iteratedDeriv k g) = iteratedDeriv (m + k) g from
      funext fun _ ↦ by simp [iteratedDeriv_eq_iterate, Function.iterate_add_apply]]
    exact hg.differentiable_iteratedDeriv (m + k) (mod_cast ENat.natCast_lt_top (m + k))
private lemma hasCompactSupport_iteratedDeriv :
    ∀ (k : ℕ) {g : ℝ → ℝ}, HasCompactSupport g → HasCompactSupport (iteratedDeriv k g)
  | 0, _, hg => by simpa only [iteratedDeriv_zero] using hg
  | k + 1, _, hg => by rw [iteratedDeriv_succ]; exact (hasCompactSupport_iteratedDeriv k hg).deriv
private lemma ibp_time_Ioi_one {w g : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g) (hg_supp : HasCompactSupport g) :
    (∫ t in Set.Ioi (0 : ℝ), -(w t * deriv g t)) =
      w 0 * g 0 + ∫ t in Set.Ioi (0 : ℝ), deriv w t * g t := by
  let P : ℝ → ℝ := fun t ↦ w t * g t
  have hP_cd : ContDiff ℝ 1 P :=
    (hw.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).mul (hg_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞)))
  have hftc := (hg_supp.mul_left : HasCompactSupport P).integral_Ioi_deriv_eq hP_cd 0
  have hdw_cont : Continuous (deriv w) := by
    simpa only [iteratedDeriv_one] using (contDiff_iteratedDeriv_top 1 hw).continuous
  have hdg_cont : Continuous (deriv g) := by
    simpa only [iteratedDeriv_one] using (contDiff_iteratedDeriv_top 1 hg_cd).continuous
  have hint1 : IntegrableOn (fun t ↦ deriv w t * g t) (Set.Ioi (0 : ℝ)) volume :=
    ((hdw_cont.mul hg_cd.continuous).integrable_of_hasCompactSupport hg_supp.mul_left).integrableOn
  have hint2 : IntegrableOn (fun t ↦ w t * deriv g t) (Set.Ioi (0 : ℝ)) volume :=
    ((hw.continuous.mul hdg_cont).integrable_of_hasCompactSupport
      hg_supp.deriv.mul_left).integrableOn
  have hderiv_eq : ∀ t : ℝ, deriv P t = deriv w t * g t + w t * deriv g t := fun t ↦
    deriv_mul (hw.differentiable (by simp) t) (hg_cd.differentiable (by simp) t)
  have hsum : (∫ t in Set.Ioi (0 : ℝ), deriv P t) =
      (∫ t in Set.Ioi (0 : ℝ), deriv w t * g t) + ∫ t in Set.Ioi (0 : ℝ), w t * deriv g t := by
    simp_rw [hderiv_eq]; exact integral_add hint1 hint2
  dsimp [P] at hftc
  linarith [integral_neg (μ := volume.restrict (Set.Ioi (0 : ℝ))) (fun t ↦ w t * deriv g t)]
private lemma ibp_time_Ioi :
    ∀ (k : ℕ) {w g : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) w → ContDiff ℝ (⊤ : ℕ∞) g →
      HasCompactSupport g → (∫ t in Set.Ioi (0 : ℝ), (-1 : ℝ) ^ k * w t * iteratedDeriv k g t) =
        (∑ i : Fin k,
          (-1 : ℝ) ^ (i : ℕ) * iteratedDeriv (k - 1 - (i : ℕ)) w 0 * iteratedDeriv (i : ℕ) g 0) +
        ∫ t in Set.Ioi (0 : ℝ), iteratedDeriv k w t * g t
  | 0, _, _, _, _, _ => by simp
  | k + 1, w, g, hw, hg_cd, hg_supp => by
    have h1 := ibp_time_Ioi_one hw (contDiff_iteratedDeriv_top k hg_cd)
      (hasCompactSupport_iteratedDeriv k hg_supp)
    have hlhs : (∫ t in Set.Ioi (0 : ℝ), (-1 : ℝ) ^ (k + 1) * w t * iteratedDeriv (k + 1) g t) =
        (-1 : ℝ) ^ k * ∫ t in Set.Ioi (0 : ℝ), -(w t * deriv (iteratedDeriv k g) t) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        rw [iteratedDeriv_succ, pow_succ]; ring
    have hmul : (-1 : ℝ) ^ k * (∫ t in Set.Ioi (0 : ℝ), deriv w t * iteratedDeriv k g t) =
        ∫ t in Set.Ioi (0 : ℝ), (-1 : ℝ) ^ k * deriv w t * iteratedDeriv k g t := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    have hdw : ContDiff ℝ (⊤ : ℕ∞) (deriv w) := by
      simpa only [iteratedDeriv_one] using contDiff_iteratedDeriv_top 1 hw
    rw [hlhs, h1, mul_add, hmul, ibp_time_Ioi k hdw hg_cd hg_supp, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self,
      iteratedDeriv_zero, ← iteratedDeriv_succ']
    rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ by
      rw [show k - 1 - (i : ℕ) + 1 = k - (i : ℕ) by omega]]; ring
private lemma weak_form_const_space_identity {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ} {w : ℝ → ℝ} (hm : 1 ≤ m)
    (hp : 0 < p) (ha : IsAdmissibleOperator n m A p a)
    (ha_space : ∀ α ∈ multiIndexFinset n m, ∀ x y t ζ, a α (x, t) ζ = a α (y, t) ζ)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    (∫ z in upperHalfSpace n, (-1 : ℝ) ^ k * w z.2 * timeIteratedDeriv k φ z) -
      (∫ z in upperHalfSpace n,
        ∑ α ∈ multiIndexFinset n m, (-1 : ℝ) ^ m * a α z (w z.2) * spatialMultiDeriv α φ z) =
    (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin k, (-1 : ℝ) ^ (i : ℕ) *
      iteratedDeriv (k - 1 - (i : ℕ)) w 0 * timeIteratedDeriv (i : ℕ) φ (x, 0)) +
      ∫ z in upperHalfSpace n, iteratedDeriv k w z.2 * φ z := by
  let u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦ w z.2
  have hu_cont : Continuous u := hw.continuous.comp continuous_snd
  have hu1 := memLocLpHalfSpace_of_continuous n 1 hu_cont
  have hup := memLocLpHalfSpace_of_continuous n (ENNReal.ofReal p) hu_cont
  have hspatial_zero : (∫ z in upperHalfSpace n,
      ∑ α ∈ multiIndexFinset n m, (-1 : ℝ) ^ m * a α z (w z.2) * spatialMultiDeriv α φ z) = 0 := by
    have hint_α : ∀ α ∈ multiIndexFinset n m, IntegrableOn
        (fun z ↦ (-1 : ℝ) ^ m * a α z (w z.2) * spatialMultiDeriv α φ z)
        (upperHalfSpace n) volume := fun α hα ↦
      ((ha.integrableOn_mul_of_hasCompactSupport hp hα hup (continuous_spatialMultiDeriv α hφ_cd)
        (hasCompactSupport_spatialMultiDeriv α hφ_supp)).const_mul ((-1 : ℝ) ^ m)).congr
        (Eventually.of_forall fun _ ↦ by dsimp [u]; ring)
    rw [integral_finsetSum _ hint_α]; refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hα_sum : 1 ≤ ∑ j, α j := (mem_multiIndexFinset.mp hα).symm ▸ hm
    rw [restrict_upperHalfSpace_eq_prod n,
      integral_prod_symm _ (by rw [← restrict_upperHalfSpace_eq_prod n]; exact hint_α α hα)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦
          (-1 : ℝ) ^ m * a α (x, t) (w t) * spatialMultiDeriv α φ (x, t)) =
        fun x ↦ ((-1 : ℝ) ^ m * a α (0, t) (w t)) * spatialPartialDeriv α (fun y ↦ φ (y, t)) x from
      funext fun x ↦ by rw [ha_space α hα x 0 t (w t), spatialMultiDeriv_def], integral_const_mul]
    have hslice_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (y, t)) :=
      hφ_cd.comp (contDiff_id.prodMk contDiff_const)
    have hslice_supp : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (y, t)) :=
      HasCompactSupport.of_support_subset_isCompact (hφ_supp.image continuous_fst) fun x hx ↦
        ⟨(x, t), subset_tsupport _ hx, rfl⟩
    rw [integral_spatialPartialDeriv_eq_zero hα_sum hslice_cd hslice_supp, mul_zero]; rfl
  rw [hspatial_zero, sub_zero]
  have hint_lhs : IntegrableOn (fun z ↦ (-1 : ℝ) ^ k * w z.2 * timeIteratedDeriv k φ z)
      (upperHalfSpace n) volume :=
    ((hu1.integrableOn_mul_of_hasCompactSupport (continuous_timeIteratedDeriv k hφ_cd)
      (hasCompactSupport_timeIteratedDeriv k hφ_supp)).const_mul ((-1 : ℝ) ^ k)).congr
      (Eventually.of_forall fun _ ↦ by dsimp [u]; ring)
  have hwk_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ iteratedDeriv k w z.2) :=
    (contDiff_iteratedDeriv_top k hw).continuous.comp continuous_snd
  have hint_rhs : IntegrableOn (fun z ↦ iteratedDeriv k w z.2 * φ z) (upperHalfSpace n) volume :=
    (memLocLpHalfSpace_of_continuous n 1 hwk_cont).integrableOn_mul_of_hasCompactSupport
      hφ_cd.continuous hφ_supp
  have hlhs_prod : (∫ z in upperHalfSpace n, (-1 : ℝ) ^ k * w z.2 * timeIteratedDeriv k φ z) =
      ∫ x, ∫ t in Set.Ioi (0 : ℝ), (-1 : ℝ) ^ k * w t * iteratedDeriv k (fun s ↦ φ (x, s)) t := by
    rw [restrict_upperHalfSpace_eq_prod n,
      integral_prod _ (by rwa [← restrict_upperHalfSpace_eq_prod n])]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [timeIteratedDeriv_def])
  have hrhs_prod : (∫ z in upperHalfSpace n, iteratedDeriv k w z.2 * φ z) =
      ∫ x, ∫ t in Set.Ioi (0 : ℝ), iteratedDeriv k w t * φ (x, t) := by
    rw [restrict_upperHalfSpace_eq_prod n,
      integral_prod _ (by rwa [← restrict_upperHalfSpace_eq_prod n])]
  have hint_init : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin k, (-1 : ℝ) ^ (i : ℕ) *
      iteratedDeriv (k - 1 - (i : ℕ)) w 0 * timeIteratedDeriv (i : ℕ) φ (x, 0)) volume :=
    integrable_finsetSum _ fun i _ ↦
      ((continuous_timeIteratedDeriv_zero_slice (i : ℕ) hφ_cd).integrable_of_hasCompactSupport
        (hasCompactSupport_timeIteratedDeriv_zero_slice (i : ℕ) hφ_supp)).const_mul _
  have hint_wk_x : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∫ t in Set.Ioi (0 : ℝ), iteratedDeriv k w t * φ (x, t)) volume :=
    (show Integrable (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ iteratedDeriv k w z.2 * φ z)
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) by
        rwa [← restrict_upperHalfSpace_eq_prod n]).integral_prod_left
  rw [hlhs_prod, hrhs_prod, ← integral_add hint_init hint_wk_x]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  have htslice_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ φ (x, s)) :=
    hφ_cd.comp (contDiff_const.prodMk contDiff_id)
  have htslice_supp : HasCompactSupport (fun s : ℝ ↦ φ (x, s)) :=
    HasCompactSupport.of_support_subset_isCompact (hφ_supp.image continuous_snd) fun t ht ↦
      ⟨(x, t), subset_tsupport _ ht, rfl⟩
  rw [ibp_time_Ioi k hw htslice_cd htslice_supp]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [timeIteratedDeriv_def]
/-- Spatially homogeneous ODE-to-PDE weak-solution lifting: if $a$ is an $m$-th order admissible
operator ($m \ge 1$, $p > 0$) with $x$-independent coefficients and $w \in C^\infty(\mathbb{R})$
satisfies $w^{(k)}(t) \ge f(|w(t)|)$ for $t > 0$ with $f$ continuous on $[0, \infty)$, then
$u(x, t) = w(t)$ is a global weak solution with initial traces $u_i(x) = w^{(i)}(0)$. -/
lemma isGlobalWeakSolution_const_space_of_ode {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ} {w f : ℝ → ℝ} (hm : 1 ≤ m)
    (hp : 0 < p) (ha : IsAdmissibleOperator n m A p a)
    (ha_space : ∀ α ∈ multiIndexFinset n m, ∀ x y t ζ, a α (x, t) ζ = a α (y, t) ζ)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hode : ∀ t : ℝ, 0 < t → f |w t| ≤ iteratedDeriv k w t) :
    IsGlobalWeakSolution n k m p a (fun i _ ↦ iteratedDeriv (i : ℕ) w 0) f (fun z ↦ w z.2) := by
  have hu_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ w z.2) :=
    hw.continuous.comp continuous_snd
  have huf := memLocLpHalfSpace_of_continuous n 1
    (hf_cont.comp_continuous hu_cont.abs fun z ↦ abs_nonneg (w z.2))
  refine isGlobalWeakSolution_iff.mpr ⟨memLocLpHalfSpace_of_continuous n 1 hu_cont,
    memLocLpHalfSpace_of_continuous n (ENNReal.ofReal p) hu_cont, huf,
    fun φ hφ_cd hφ_supp hφ_nn ↦ ?_⟩
  rw [weak_form_const_space_identity hm hp ha ha_space hw hφ_cd hφ_supp]
  have hwk_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ iteratedDeriv k w z.2) :=
    (contDiff_iteratedDeriv_top k hw).continuous.comp continuous_snd
  have hmono : (∫ z in upperHalfSpace n, f |w z.2| * φ z) ≤
      ∫ z in upperHalfSpace n, iteratedDeriv k w z.2 * φ z :=
    setIntegral_mono_on (huf.integrableOn_mul_of_hasCompactSupport hφ_cd.continuous hφ_supp)
      ((memLocLpHalfSpace_of_continuous n 1 hwk_cont).integrableOn_mul_of_hasCompactSupport
        hφ_cd.continuous hφ_supp) (measurableSet_upperHalfSpace n) fun z hz ↦
        mul_le_mul_of_nonneg_right (hode z.2 (mem_upperHalfSpace.mp hz)) (hφ_nn z)
  linarith
/-- Any continuous temporal profile $w$ not vanishing on $(0, \infty)$ lifts to a non-trivial
function $(x, t) \mapsto w(t)$ on $\mathbb{R}_+^{n+1}$. -/
lemma not_isTrivialOnHalfSpace_const_space_of_pos {n : ℕ} {w : ℝ → ℝ} (hw : Continuous w)
    (hne : ∃ t : ℝ, 0 < t ∧ w t ≠ 0) : ¬ IsTrivialOnHalfSpace n (fun z ↦ w z.2) := by
  rcases hne with ⟨t₀, ht₀, hwt₀⟩; intro htriv
  rw [isTrivialOnHalfSpace_iff, Filter.EventuallyEq,
    ae_restrict_iff' (measurableSet_upperHalfSpace n)] at htriv
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp (isOpen_ne.preimage hw) t₀ hwt₀
  let δ : ℝ := min (ε / 2) (t₀ / 2); have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (half_pos ht₀)
  let S : Set (EuclideanSpace ℝ (Fin n) × ℝ) := Metric.ball 0 1 ×ˢ Set.Ioo (t₀ - δ) (t₀ + δ)
  have hS_sub_half : S ⊆ upperHalfSpace n := fun z hz ↦ by
    rw [mem_upperHalfSpace]; linarith [hz.2.1, min_le_right (ε / 2) (t₀ / 2)]
  have hS_nonzero : ∀ z ∈ S, w z.2 ≠ 0 := fun z hz ↦ by
    apply hε_sub; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.2.1, hz.2.2, min_le_left (ε / 2) (t₀ / 2)]
  let N : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {z | ¬(z ∈ upperHalfSpace n → w z.2 = 0)}
  have hS_zero : volume S = 0 :=
    measure_mono_null (show S ⊆ N from fun z hz h ↦ hS_nonzero z hz (h (hS_sub_half hz)))
      (ae_iff.mp htriv)
  have hS_pos : 0 < volume S := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_pos (measure_ball_pos volume _ zero_lt_one).ne'
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  exact hS_pos.ne' hS_zero
private lemma iteratedDeriv_exp_eq (i : ℕ) : iteratedDeriv i Real.exp = Real.exp := by
  rw [iteratedDeriv_eq_iterate]; induction i with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply', ih, Real.deriv_exp]
/-- The exponential profile $u(x, t) = e^t$ is a global weak solution of $u_{tt} - \Delta u = |u|$
on $\mathbb{R}_+^{n+1}$ with initial data $u(x, 0) = u_t(x, 0) = 1$. -/
lemma isGlobalWeakEquationSolution_wave_exp (n : ℕ) :
    IsGlobalWeakEquationSolution n 2 2 1 (waveCoeff n) (fun _ _ ↦ 1) id (fun z ↦ Real.exp z.2) := by
  let u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦ Real.exp z.2
  have hu_cont : Continuous u := Real.continuous_exp.comp continuous_snd
  have hu1 := memLocLpHalfSpace_of_continuous n 1 hu_cont
  have huid : (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ id |u z|) = u :=
    funext fun z ↦ by simp [u, abs_of_pos (Real.exp_pos z.2)]
  refine isGlobalWeakEquationSolution_iff.mpr ⟨hu1,
    memLocLpHalfSpace_of_continuous n (ENNReal.ofReal 1) hu_cont, huid ▸ hu1,
    fun φ hφ_cd hφ_supp ↦ ?_⟩
  have hid := weak_form_const_space_identity (n := n) (k := 2) (m := 2) (A := 1) (p := 1)
    (by norm_num) zero_lt_one (isAdmissibleOperator_waveCoeff n)
    (fun α _ _ _ _ ζ ↦ by simp [waveCoeff_apply]) Real.contDiff_exp hφ_cd hφ_supp
  rw [show (∫ z : EuclideanSpace ℝ (Fin n) × ℝ in upperHalfSpace n, id |Real.exp z.2| * φ z) =
    ∫ z : EuclideanSpace ℝ (Fin n) × ℝ in upperHalfSpace n, Real.exp z.2 * φ z from
    setIntegral_congr_fun (measurableSet_upperHalfSpace n) fun z _ ↦ by
      rw [id_eq, abs_of_pos (Real.exp_pos z.2)]]
  simpa only [iteratedDeriv_exp_eq, Real.exp_zero] using hid
/-- For $q \le 1$, $u(x, t) = e^t$ is a global weak solution of $u_{tt} - \Delta u \ge |u|^q$ on
$\mathbb{R}_+^{n+1}$ with initial data $u(x, 0) = u_t(x, 0) = 1$. -/
lemma isGlobalWeakSolution_wave_exp_of_le_one {n : ℕ} {q : ℝ} (hq : q ≤ 1) :
    IsGlobalWeakSolution n 2 2 1 (waveCoeff n) (fun _ _ ↦ 1) (fun ζ ↦ ζ ^ q)
      (fun z ↦ Real.exp z.2) := by
  rcases isGlobalWeakEquationSolution_iff.mp (isGlobalWeakEquationSolution_wave_exp n) with
    ⟨hu1, hup, hu_id, heq_form⟩
  have huf : MemLocLpHalfSpace n 1 (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ |Real.exp z.2| ^ q) := by
    rw [show (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ |Real.exp z.2| ^ q) =
      fun z ↦ Real.exp (z.2 * q) from
      funext fun z ↦ by rw [abs_of_pos (Real.exp_pos z.2), ← Real.exp_mul]]
    exact memLocLpHalfSpace_of_continuous n 1
      (Real.continuous_exp.comp (continuous_snd.mul continuous_const))
  refine isGlobalWeakSolution_iff.mpr ⟨hu1, hup, huf, fun φ hφ_cd hφ_supp hφ_nn ↦ ?_⟩
  rw [heq_form φ hφ_cd hφ_supp]
  have hmono : (∫ z in upperHalfSpace n, |Real.exp z.2| ^ q * φ z) ≤
      ∫ z in upperHalfSpace n, id |Real.exp z.2| * φ z :=
    setIntegral_mono_on (huf.integrableOn_mul_of_hasCompactSupport hφ_cd.continuous hφ_supp)
      (hu_id.integrableOn_mul_of_hasCompactSupport hφ_cd.continuous hφ_supp)
      (measurableSet_upperHalfSpace n) fun z hz ↦ mul_le_mul_of_nonneg_right (by
        rw [id_eq, abs_of_pos (Real.exp_pos z.2)]
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (Real.one_le_exp (mem_upperHalfSpace.mp hz).le) hq) (hφ_nn z)
  linarith
/-- The exponential profile $(x, t) \mapsto e^t$ is not trivial on $\mathbb{R}_+^{n+1}$. -/
lemma not_isTrivialOnHalfSpace_exp (n : ℕ) : ¬ IsTrivialOnHalfSpace n (fun z ↦ Real.exp z.2) :=
  not_isTrivialOnHalfSpace_const_space_of_pos Real.continuous_exp
    ⟨1, zero_lt_one, (Real.exp_pos 1).ne'⟩
end PorousMediumAndSharpness
end Papers.arxiv_2309_00574
