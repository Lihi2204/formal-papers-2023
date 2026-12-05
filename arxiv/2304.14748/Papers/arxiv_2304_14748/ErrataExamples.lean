module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Geng, Heping Wang, "On the power of
   standard information for tractability for $L_\infty$ approximation of periodic functions in
   the worst case setting", arXiv:2304.14748, https://arxiv.org/abs/2304.14748. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14748.WeightedKorobov

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Genuine-Carrier Counterexamples to Printed Errata in `arXiv:2304.14748`

Constructs and verifies genuine-carrier counterexamples demonstrating the exact sharpness of
three errata in the compiled preprint `arXiv:2304.14748`
(`main.tex`):

1. **Theorem 5.2(4) (`main.tex:1490`)**: the printed condition
   $\liminf_{j \to \infty} \ln(1/g_j) / \ln j > 1$ omits the boundary $= 1$. With
   $r_j = 1$ and $g_j = 1 / (j + 1)$, the parameter hypotheses hold and
   $\liminf_{j \to \infty} \ln(1/g_j)/\ln j = 1$, yet `IsAlgUWT` holds on `KorobovSpace d rEx gEx`
   for both $\Lambda^{\mathrm{all}}$ and $\Lambda^{\mathrm{std}}$ and both `abs` and `nor` (matching
   Theorem 5.1(4) and our repaired `thm5_2_korobov_worst`).
2. **Trace bound (`main.tex:421`)**: the printed inequality $\mathrm{Tr}(K_d) \le \|K_d\|_\infty$
   omits the square on $\|K_d\|_\infty$. For `KorobovSpace 1 (fun _ ↦ 1) (fun _ ↦ 1)` on
   `UnitAddTorus (Fin 1)` with Haar probability measure, $\mathrm{Tr}(K_1) \ge 3 > 1$, so
   $\|K_1\|_\infty = \sqrt{\mathrm{Tr}(K_1)} < \mathrm{Tr}(K_1)$, whereas the sharp bound
   $\mathrm{Tr}(K_1) \le \|K_1\|_\infty^2$ (`rkhs_integral_diag_le`) holds.
3. **Initial error notation (`main.tex:394`)**: the printed definition
   $e(0, S_d) := e(n, S_d; \Lambda)$ uses a free $n$ on the right instead of $n = 0$. For
   `KorobovSpace 1 (fun _ ↦ 1) (fun _ ↦ 1)`, $e(1, S_1; \Lambda^{\mathrm{all}}) < e(0, S_1;
   \Lambda^{\mathrm{all}}) = e(0, S_1)$.

## Main declarations

* `Papers.arxiv_2304_14748.rEx`, `gEx`, `rEx_def`, `gEx_def`: boundary Korobov parameters
  $r_j = 1$, $g_j = (j + 1)^{-1}$.
* `Papers.arxiv_2304_14748.erratum_thm5_2_part4_counterexample`: counterexample refuting the
  strict $> 1$ printed in `main.tex:1490`.
* `Papers.arxiv_2304_14748.erratum_trace_kernelSupNorm_sq_counterexample`: counterexample
  refuting $\mathrm{Tr}(K_d) \le \|K_d\|_\infty$ in `main.tex:421`.
* `Papers.arxiv_2304_14748.erratum_initialErr_zero_counterexample`: counterexample refuting
  $e(0, S_d) = e(n, S_d; \Lambda)$ for $n = 1$ (`main.tex:394`).

## Source correspondence

From `main.tex` (`arXiv:2304.14748`):
* `main.tex:1490` (Theorem 5.2, Part 4): `erratum_thm5_2_part4_counterexample`.
* `main.tex:421` (Subsection 2.1, kernel trace inequality):
  `erratum_trace_kernelSupNorm_sq_counterexample`.
* `main.tex:394` (Subsection 2.1, initial error $e(0, S_d)$):
  `erratum_initialErr_zero_counterexample`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2304_14748

/-! ### 1. Theorem 5.2(4) Counterexample (`main.tex:1490`) -/

section ErratumThm52Part4

/-- Constant smoothness sequence `rEx j = 1` for the Theorem 5.2(4) boundary counterexample. -/
def rEx (_j : ℕ) : ℝ := 1

/-- Definitional unfolding of `rEx`. -/
theorem rEx_def (j : ℕ) : rEx j = 1 := by rfl

/-- Boundary decay sequence `gEx j = 1 / (j + 1)` attaining `liminf ln(1/g_j)/ln j = 1`. -/
noncomputable def gEx (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

/-- Definitional unfolding of `gEx`. -/
theorem gEx_def (j : ℕ) : gEx j = 1 / ((j : ℝ) + 1) := by rfl

/-- Strict positivity `0 < gEx j` for all `j : ℕ`. -/
theorem gEx_pos (j : ℕ) : 0 < gEx j := by
  rw [gEx_def]
  positivity

private lemma gEx_zero_le_one : gEx 0 ≤ 1 := by
  rw [gEx_def]
  norm_num

private lemma gEx_anti : Antitone gEx := by
  intro m n hmn
  rw [gEx_def, gEx_def]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)

/-- Summability of `(korobovWeight d rEx gEx h ^ 2)⁻¹` for every `d : ℕ`. -/
theorem summable_korobovWeight_rEx_gEx (d : ℕ) :
    Summable fun h : Fin d → ℤ ↦ (korobovWeight d rEx gEx h ^ 2)⁻¹ := by
  have heq : (fun h : Fin d → ℤ ↦ (korobovWeight d rEx gEx h ^ 2)⁻¹) =
      fun h ↦ (kwwKorobovWeight d 2 (fun j ↦ gEx j.1) h ^ 2)⁻¹ := by
    ext h
    rw [kwwKorobovWeight_eq_korobovWeight d 2 gEx h]
    have hr : (fun _ : ℕ ↦ (2 : ℝ) / 2) = rEx := funext fun j ↦ by
      rw [rEx_def]; norm_num
    rw [hr]
  rw [heq]
  exact summable_kwwKorobovWeight_inv_sq (by norm_num : (1 : ℝ) < 2) fun j ↦ gEx_pos j.1

private lemma tendsto_log_gEx_inv_div :
    Tendsto (fun j : ℕ ↦ Real.log (gEx j)⁻¹ / Real.log (j : ℝ)) atTop (𝓝 1) := by
  have hev_ge : ∀ᶠ j : ℕ in atTop,
      (1 : ℝ) ≤ Real.log (gEx j)⁻¹ / Real.log (j : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hlog_gt1 : 1 < Real.log (j : ℝ) := by
      have hexp : Real.exp 1 < (j : ℝ) :=
        lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < (3 : ℝ)))
          (by exact_mod_cast hj)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (j : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp
    have hinv : (gEx j)⁻¹ = (j : ℝ) + 1 := by rw [gEx_def, one_div, inv_inv]
    have hle : (j : ℝ) ≤ (j : ℝ) + 1 := by linarith
    rw [hinv, le_div_iff₀ (zero_lt_one.trans hlog_gt1), one_mul]
    exact Real.log_le_log hj_pos hle
  have hev_le : ∀ᶠ j : ℕ in atTop,
      Real.log (gEx j)⁻¹ / Real.log (j : ℝ) ≤ 1 + 1 / (j : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hlog_gt1 : 1 < Real.log (j : ℝ) := by
      have hexp : Real.exp 1 < (j : ℝ) :=
        lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < (3 : ℝ)))
          (by exact_mod_cast hj)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (j : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp
    have hinv : (gEx j)⁻¹ = (j : ℝ) * (1 + 1 / (j : ℝ)) := by
      rw [gEx_def, one_div, inv_inv]
      field_simp [hj_pos.ne']
    have hlog_eq : Real.log (gEx j)⁻¹ = Real.log (j : ℝ) + Real.log (1 + 1 / (j : ℝ)) := by
      rw [hinv, Real.log_mul hj_pos.ne' (by positivity)]
    have hlog1_nn : 0 ≤ Real.log (1 + 1 / (j : ℝ)) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hlog1_le : Real.log (1 + 1 / (j : ℝ)) ≤ 1 / (j : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (j : ℝ))
      linarith
    have hdiv_le : Real.log (1 + 1 / (j : ℝ)) / Real.log (j : ℝ) ≤ 1 / (j : ℝ) :=
      (div_le_self hlog1_nn hlog_gt1.le).trans hlog1_le
    rw [hlog_eq, add_div, div_self (zero_lt_one.trans hlog_gt1).ne']
    linarith
  have h1_tend : Tendsto (fun j : ℕ ↦ (1 : ℝ) + 1 / (j : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1_tend hev_ge hev_le

/-- **Counterexample to the printed strict $> 1$ condition in Theorem 5.2(4) (`main.tex:1490`)**:
for `rEx j = 1` and `gEx j = (j + 1)⁻¹`, all Korobov parameter conditions hold and
`liminf_{j → ∞} ln(1 / gEx j) / ln j = 1` (so strict `> 1` fails), yet `KorobovSpace d rEx gEx`
is algebraically uniformly weakly tractable (`IsAlgUWT`) under both $\Lambda^{\mathrm{all}}$ and
$\Lambda^{\mathrm{std}}$ and both `abs` and `nor`. -/
theorem erratum_thm5_2_part4_counterexample :
    IsKorobovParams rEx gEx ∧
    Filter.liminf
      (fun j : ℕ ↦ ((Real.log (gEx j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop = 1 ∧
    ¬ ((1 : EReal) < Filter.liminf
      (fun j : ℕ ↦ ((Real.log (gEx j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop) ∧
    ∀ (Λ : InfoClass) (star : ErrorCriterion),
      IsAlgUWT (fun d ε ↦
        let _ : Fact (∀ h : Fin d → ℤ, 0 < korobovWeight d rEx gEx h ^ 2) :=
          ⟨fun h ↦ korobovWeight_sq_pos gEx_pos d h⟩
        let _ : Fact (Summable fun h : Fin d → ℤ ↦ (korobovWeight d rEx gEx h ^ 2)⁻¹) :=
          ⟨summable_korobovWeight_rEx_gEx d⟩
        infoComplexity
          (fun n ↦ minWorstCaseErr ℂ (KorobovSpace d rEx gEx) (UnitAddTorus (Fin d))
            (periodicEmbeddingInfty d (korobovWeight d rEx gEx)) n Λ)
          star (initialErr ℂ (periodicEmbeddingInfty d (korobovWeight d rEx gEx))) ε) := by
  have hr0 : 1 / 2 < rEx 0 := by rw [rEx_def]; norm_num
  have hr_mono : Monotone rEx := fun _ _ _ ↦ by rw [rEx_def, rEx_def]
  have hp : IsKorobovParams rEx gEx :=
    (isKorobovParams_iff rEx gEx).mpr ⟨gEx_zero_le_one, gEx_anti, gEx_pos, hr0, hr_mono⟩
  have h1_le_lim : (1 : EReal) ≤ Filter.liminf
      (fun j : ℕ ↦ ((Real.log (gEx j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop := by
    rw [ereal_one_le_liminf_log_div_iff gEx]
    intro α hα
    have hev := tendsto_log_gEx_inv_div.eventually (Ioi_mem_nhds hα)
    filter_upwards [hev, Filter.eventually_ge_atTop 2] with j hj_gt hj2
    have hlog_pos : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast hj2)
    exact ((lt_div_iff₀ hlog_pos).mp hj_gt).le
  have hnot_gt : ¬ ((1 : EReal) < Filter.liminf
      (fun j : ℕ ↦ ((Real.log (gEx j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop) := by
    rw [ereal_one_lt_liminf_log_div_iff gEx]
    rintro ⟨α, hα, hev⟩
    have hev_lt := tendsto_log_gEx_inv_div.eventually (Iio_mem_nhds hα)
    obtain ⟨j, hj_le, hj_lt, hj2⟩ :=
      (hev.and (hev_lt.and (Filter.eventually_ge_atTop 2))).exists
    have hlog_pos : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast hj2)
    exact not_lt_of_ge ((le_div_iff₀ hlog_pos).mpr hj_le) hj_lt
  have hlim_eq : Filter.liminf
      (fun j : ℕ ↦ ((Real.log (gEx j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop = 1 :=
    le_antisymm (not_lt.mp hnot_gt) h1_le_lim
  refine ⟨hp, hlim_eq, hnot_gt, fun Λ star ↦ ?_⟩
  have huwt := (thm5_2_korobov_worst hp).2.2.1 Λ star
  exact huwt.mpr h1_le_lim

end ErratumThm52Part4

/-! ### 2. Kernel Trace vs. `kernelSupNorm` Counterexample (`main.tex:421`) -/

section ErratumTraceSq

private lemma isProbabilityMeasure_volume_periodic (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
  refine ⟨?_⟩
  have hfin : (volume (Set.univ : Set (UnitAddTorus (Fin d)))) ≠ ⊤ :=
    (measure_lt_top (volume : Measure (UnitAddTorus (Fin d))) Set.univ).ne
  let f0 : PeriodicSobolevSpace d ω := UnitAddTorus.WeightedFourierSpace.fourierMode 0
  have hae := UnitAddTorus.WeightedFourierSpace.toL2_eq_ae_evalFun f0
  have h_inner_eq :
      ⟪UnitAddTorus.WeightedFourierSpace.toL2 f0,
        UnitAddTorus.WeightedFourierSpace.toL2 f0⟫_ℂ = 1 := by
    rw [UnitAddTorus.WeightedFourierSpace.inner_toL2_eq_tsum, tsum_eq_single (0 : Fin d → ℤ)]
    · simp [f0, UnitAddTorus.WeightedFourierSpace.coeff_fourierMode]
    · intro h hh
      simp [f0, UnitAddTorus.WeightedFourierSpace.coeff_fourierMode, hh]
  have h_int_eq :
      ⟪UnitAddTorus.WeightedFourierSpace.toL2 f0,
        UnitAddTorus.WeightedFourierSpace.toL2 f0⟫_ℂ =
        ((volume (Set.univ : Set (UnitAddTorus (Fin d)))).toReal : ℂ) := by
    rw [L2.inner_def]
    have hcongr : ∫ x : UnitAddTorus (Fin d),
        inner ℂ ((UnitAddTorus.WeightedFourierSpace.toL2 f0 : UnitAddTorus (Fin d) → ℂ) x)
          ((UnitAddTorus.WeightedFourierSpace.toL2 f0 : UnitAddTorus (Fin d) → ℂ) x) ∂volume =
        ∫ _ : UnitAddTorus (Fin d), (1 : ℂ) ∂volume := by
      refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx]
      dsimp only [f0]
      rw [UnitAddTorus.WeightedFourierSpace.evalFun_apply, tsum_eq_single (0 : Fin d → ℤ)]
      · simp only [UnitAddTorus.WeightedFourierSpace.coeff_fourierMode, ↓reduceIte, one_mul,
          RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mFourier_apply]
        norm_num
      · intro h hh
        simp [UnitAddTorus.WeightedFourierSpace.coeff_fourierMode, hh]
    rw [hcongr, integral_const, Measure.real, Complex.real_smul, mul_one]
  have hvol : (volume (Set.univ : Set (UnitAddTorus (Fin d)))).toReal = 1 := by
    have h1 : ((volume (Set.univ : Set (UnitAddTorus (Fin d)))).toReal : ℂ) = (1 : ℂ) :=
      h_int_eq.symm.trans h_inner_eq
    exact_mod_cast h1
  exact (ENNReal.toReal_eq_one_iff _).mp hvol

private lemma continuous_kernel_periodic (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    [hω_pos : Fact (∀ h, 0 < ω h ^ 2)] [hω_sum : Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    Continuous fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
      RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2 := by
  let scale : ℂ → (ℂ →L[ℂ] ℂ) := fun w ↦ ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) w
  have hscale_cont : Continuous scale := by
    refine Metric.continuous_iff.mpr fun w ε hε ↦ ⟨ε, hε, fun w' hww' ↦ ?_⟩
    rw [dist_eq_norm] at hww' ⊢
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (w' - w)) fun z ↦ ?_).trans_lt ?_
    · simp only [scale, sub_apply, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, smul_eq_mul]
      rw [← mul_sub, norm_mul, mul_comm]
    · exact hww'
  have hker1_cont : Continuous fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
      RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2 1 := by
    have heq : (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
        RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2 1) =
        fun p ↦ ∑' h : Fin d → ℤ, (((ω h ^ 2 : ℝ) : ℂ))⁻¹ * UnitAddTorus.mFourier h (p.1 - p.2) :=
      funext fun p ↦ UnitAddTorus.WeightedFourierSpace.kernel_eq_tsum (r := fun h ↦ ω h ^ 2) p.1 p.2
    rw [heq]
    refine continuous_tsum
      (fun h ↦ continuous_const.mul
        ((UnitAddTorus.mFourier h).continuous.comp (continuous_fst.sub continuous_snd)))
      hω_sum.out fun h p ↦ ?_
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hω_pos.out h).le, norm_mFourier_apply, mul_one]
  have hker_eq : (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
      RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2) =
      fun p ↦ scale (RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2 1) := by
    ext p : 1
    refine ContinuousLinearMap.ext fun z ↦ ?_
    simp only [scale, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
    have h1 : RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2 z =
        z * RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2 1 := by
      calc RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2 z
          = RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2 (z • (1 : ℂ)) := by
              rw [smul_eq_mul, mul_one]
        _ = z • RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2 1 := map_smul _ z (1 : ℂ)
        _ = z * RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2 1 := smul_eq_mul _ _
    rw [h1]
  rw [hker_eq]
  exact hscale_cont.comp hker1_cont

/-- **Counterexample to the omitted square in the kernel trace bound (`main.tex:421`)**:
for `H = KorobovSpace 1 (fun _ ↦ 1) (fun _ ↦ 1)` on `UnitAddTorus (Fin 1)` with Haar probability
measure `ϱ = volume`, the reproducing kernel is continuous, its trace satisfies
$\mathrm{Tr}(K_1) = \int K_1(x, x)\,d\varrho(x) \ge 3$, and consequently
$\|K_1\|_\infty = \sqrt{\mathrm{Tr}(K_1)} < \mathrm{Tr}(K_1)$ (refuting $\mathrm{Tr}(K_d) \le
\|K_d\|_\infty$ printed in `main.tex:421`), while $\mathrm{Tr}(K_1) \le \|K_1\|_\infty^2$
(`rkhs_integral_diag_le`) holds. -/
theorem erratum_trace_kernelSupNorm_sq_counterexample :
    let ω : (Fin 1 → ℤ) → ℝ := korobovWeight 1 (fun _ ↦ 1) (fun _ ↦ 1)
    let _ : Fact (∀ h, 0 < ω h ^ 2) := ⟨fun h ↦ korobovWeight_sq_pos (fun _ ↦ zero_lt_one) 1 h⟩
    let _ : Fact (Summable fun h ↦ (ω h ^ 2)⁻¹) :=
      ⟨by
        have heq : (fun h : Fin 1 → ℤ ↦ (ω h ^ 2)⁻¹) =
            fun h ↦ (kwwKorobovWeight 1 2 (fun _ ↦ 1) h ^ 2)⁻¹ := by
          ext h
          dsimp [ω]
          rw [kwwKorobovWeight_eq_korobovWeight 1 2 (fun _ ↦ 1) h]
          have hr : (fun _ : ℕ ↦ (2 : ℝ) / 2) = fun _ ↦ (1 : ℝ) := funext fun _ ↦ by norm_num
          rw [hr]
        rw [heq]
        exact summable_kwwKorobovWeight_inv_sq (by norm_num : (1 : ℝ) < 2) fun _ ↦ zero_lt_one⟩
    let H := KorobovSpace 1 (fun _ ↦ 1) (fun _ ↦ 1)
    let D := UnitAddTorus (Fin 1)
    let ϱ : Measure D := volume
    IsProbabilityMeasure ϱ ∧
    (Continuous fun p : D × D ↦ RKHS.kernel H p.1 p.2) ∧
    (3 : ℝ) ≤ (∫ x : D, RCLike.re (RKHS.kernel H x x 1) ∂ϱ) ∧
    kernelSupNorm ℂ H D < (∫ x : D, RCLike.re (RKHS.kernel H x x 1) ∂ϱ) ∧
    (∫ x : D, RCLike.re (RKHS.kernel H x x 1) ∂ϱ) ≤ kernelSupNorm ℂ H D ^ 2 := by
  let ω : (Fin 1 → ℤ) → ℝ := korobovWeight 1 (fun _ ↦ 1) (fun _ ↦ 1)
  have hω_pos : Fact (∀ h, 0 < ω h ^ 2) :=
    ⟨fun h ↦ korobovWeight_sq_pos (fun _ ↦ zero_lt_one) 1 h⟩
  have hω_sum : Fact (Summable fun h ↦ (ω h ^ 2)⁻¹) :=
    ⟨by
      have heq : (fun h : Fin 1 → ℤ ↦ (ω h ^ 2)⁻¹) =
          fun h ↦ (kwwKorobovWeight 1 2 (fun _ ↦ 1) h ^ 2)⁻¹ := by
        ext h
        dsimp [ω]
        rw [kwwKorobovWeight_eq_korobovWeight 1 2 (fun _ ↦ 1) h]
        have hr : (fun _ : ℕ ↦ (2 : ℝ) / 2) = fun _ ↦ (1 : ℝ) := funext fun _ ↦ by norm_num
        rw [hr]
      rw [heq]
      exact summable_kwwKorobovWeight_inv_sq (by norm_num : (1 : ℝ) < 2) fun _ ↦ zero_lt_one⟩
  let _ := hω_pos
  let _ := hω_sum
  have hprob : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 1))) :=
    isProbabilityMeasure_volume_periodic 1 ω
  have hcont : Continuous fun p : UnitAddTorus (Fin 1) × UnitAddTorus (Fin 1) ↦
      RKHS.kernel (KorobovSpace 1 (fun _ ↦ 1) (fun _ ↦ 1)) p.1 p.2 :=
    continuous_kernel_periodic 1 ω
  let T : ℝ := ∑' h : Fin 1 → ℤ, (ω h ^ 2)⁻¹
  have hdiag : ∀ x : UnitAddTorus (Fin 1),
      RCLike.re (RKHS.kernel (KorobovSpace 1 (fun _ ↦ 1) (fun _ ↦ 1)) x x 1) = T := fun x ↦ by
    have hker1 : RKHS.kernel (KorobovSpace 1 (fun _ ↦ 1) (fun _ ↦ 1)) x x 1 = (T : ℂ) := by
      rw [UnitAddTorus.WeightedFourierSpace.kernel_eq_tsum x x, sub_self]
      have hm0 : ∀ h : Fin 1 → ℤ,
          (((ω h ^ 2 : ℝ) : ℂ)⁻¹) * UnitAddTorus.mFourier h 0 = (((ω h ^ 2)⁻¹ : ℝ) : ℂ) :=
        fun h ↦ by
          have h1 : UnitAddTorus.mFourier h (0 : UnitAddTorus (Fin 1)) = 1 := by
            change ∏ i : Fin 1, fourier (h i) ((0 : ℝ) : AddCircle (1 : ℝ)) = 1
            simp
          rw [h1, mul_one, Complex.ofReal_inv]
      exact (tsum_congr hm0).trans (Complex.ofReal_tsum (fun h ↦ (ω h ^ 2)⁻¹)).symm
    rw [hker1, RCLike.re_eq_complex_re, Complex.ofReal_re]
  have hint_eq :
      (∫ x : UnitAddTorus (Fin 1),
        RCLike.re (RKHS.kernel (KorobovSpace 1 (fun _ ↦ 1) (fun _ ↦ 1)) x x 1) ∂volume) = T := by
    simp_rw [hdiag]
    simp
  have hT_ge3 : (3 : ℝ) ≤ T := by
    let h0 : Fin 1 → ℤ := fun _ ↦ 0
    let h1 : Fin 1 → ℤ := fun _ ↦ 1
    let hm1 : Fin 1 → ℤ := fun _ ↦ -1
    have h01 : h0 ∉ ({h1, hm1} : Finset (Fin 1 → ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ by simpa [h0, h1] using congrFun h 0,
        fun h ↦ by simpa [h0, hm1] using congrFun h 0⟩
    have h1m : h1 ∉ ({hm1} : Finset (Fin 1 → ℤ)) := by
      simp only [Finset.mem_singleton]
      exact fun h ↦ by simpa [h1, hm1] using congrFun h 0
    have hval0 : (ω h0 ^ 2)⁻¹ = 1 := by
      dsimp [ω, h0]
      rw [korobovWeight_def, Fin.prod_univ_one, korobovUnivariateWeight_zero]
      norm_num
    have hval1 : (ω h1 ^ 2)⁻¹ = 1 := by
      dsimp [ω, h1]
      rw [korobovWeight_def, Fin.prod_univ_one, korobovUnivariateWeight_inv_sq zero_lt_one]
      simp
    have hvalm1 : (ω hm1 ^ 2)⁻¹ = 1 := by
      dsimp [ω, hm1]
      rw [korobovWeight_def, Fin.prod_univ_one, korobovUnivariateWeight_inv_sq zero_lt_one]
      simp
    have hs : ∑ h ∈ ({h0, h1, hm1} : Finset (Fin 1 → ℤ)), (ω h ^ 2)⁻¹ = 3 := by
      rw [Finset.sum_insert h01, Finset.sum_insert h1m, Finset.sum_singleton,
        hval0, hval1, hvalm1]
      norm_num
    rw [← hs]
    exact hω_sum.out.sum_le_tsum {h0, h1, hm1} fun h _ ↦ inv_nonneg.mpr (hω_pos.out h).le
  have hsup : kernelSupNorm ℂ (KorobovSpace 1 (fun _ ↦ 1) (fun _ ↦ 1)) (UnitAddTorus (Fin 1)) =
      Real.sqrt T :=
    kernelSupNorm_periodicSobolevSpace 1 ω
  have hlt : Real.sqrt T < T := by
    have hsq : Real.sqrt T ^ 2 < T ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]
      nlinarith
    nlinarith [Real.sqrt_nonneg T]
  refine ⟨hprob, hcont, hint_eq ▸ hT_ge3, ?_, ?_⟩
  · rw [hsup, hint_eq]
    exact hlt
  · exact rkhs_integral_diag_le volume hcont

end ErratumTraceSq

/-! ### 3. Initial Error `n = 0` vs. Arbitrary `n` Typo (`main.tex:394`) -/

section ErratumInitialErrZero

/-- **Counterexample to the free-`n` typo in `e(0, S_d) := e(n, S_d; Λ)` (`main.tex:394`)**:
for `H = KorobovSpace 1 (fun _ ↦ 1) (fun _ ↦ 1)` and `S = periodicEmbeddingInfty 1 ω`,
`e(1, S; Λ^all) < e(0, S; Λ^all) = initialErr ℂ S` (whereas `e(0, S; Λ) = initialErr ℂ S`
by `minWorstCaseErr_zero_eq_initialErr`). -/
theorem erratum_initialErr_zero_counterexample :
    let ω : (Fin 1 → ℤ) → ℝ := korobovWeight 1 (fun _ ↦ 1) (fun _ ↦ 1)
    let _ : Fact (∀ h, 0 < ω h ^ 2) := ⟨fun h ↦ korobovWeight_sq_pos (fun _ ↦ zero_lt_one) 1 h⟩
    let _ : Fact (Summable fun h ↦ (ω h ^ 2)⁻¹) :=
      ⟨by
        have heq : (fun h : Fin 1 → ℤ ↦ (ω h ^ 2)⁻¹) =
            fun h ↦ (kwwKorobovWeight 1 2 (fun _ ↦ 1) h ^ 2)⁻¹ := by
          ext h
          dsimp [ω]
          rw [kwwKorobovWeight_eq_korobovWeight 1 2 (fun _ ↦ 1) h]
          have hr : (fun _ : ℕ ↦ (2 : ℝ) / 2) = fun _ ↦ (1 : ℝ) := funext fun _ ↦ by norm_num
          rw [hr]
        rw [heq]
        exact summable_kwwKorobovWeight_inv_sq (by norm_num : (1 : ℝ) < 2) fun _ ↦ zero_lt_one⟩
    let S := periodicEmbeddingInfty 1 ω
    minWorstCaseErr ℂ (KorobovSpace 1 (fun _ ↦ 1) (fun _ ↦ 1)) (UnitAddTorus (Fin 1))
        S 1 InfoClass.all < initialErr ℂ S ∧
      ∀ Λ : InfoClass,
        minWorstCaseErr ℂ (KorobovSpace 1 (fun _ ↦ 1) (fun _ ↦ 1)) (UnitAddTorus (Fin 1))
          S 0 Λ = initialErr ℂ S := by
  let ω : (Fin 1 → ℤ) → ℝ := korobovWeight 1 (fun _ ↦ 1) (fun _ ↦ 1)
  have hω_pos : Fact (∀ h, 0 < ω h ^ 2) :=
    ⟨fun h ↦ korobovWeight_sq_pos (fun _ ↦ zero_lt_one) 1 h⟩
  have hω_sum : Fact (Summable fun h ↦ (ω h ^ 2)⁻¹) :=
    ⟨by
      have heq : (fun h : Fin 1 → ℤ ↦ (ω h ^ 2)⁻¹) =
          fun h ↦ (kwwKorobovWeight 1 2 (fun _ ↦ 1) h ^ 2)⁻¹ := by
        ext h
        dsimp [ω]
        rw [kwwKorobovWeight_eq_korobovWeight 1 2 (fun _ ↦ 1) h]
        have hr : (fun _ : ℕ ↦ (2 : ℝ) / 2) = fun _ ↦ (1 : ℝ) := funext fun _ ↦ by norm_num
        rw [hr]
      rw [heq]
      exact summable_kwwKorobovWeight_inv_sq (by norm_num : (1 : ℝ) < 2) fun _ ↦ zero_lt_one⟩
  let _ := hω_pos
  let _ := hω_sum
  have h0_pos : 0 < periodicEigenvalue 1 le_rfl ω 0 := periodicEigenvalue_pos 1 le_rfl ω 0
  have hsum : Summable (periodicEigenvalue 1 le_rfl ω) := summable_periodicEigenvalue 1 le_rfl ω
  have hsplit : periodicEigenvalue 1 le_rfl ω 0 +
      (∑' k : ℕ, if 1 ≤ k then periodicEigenvalue 1 le_rfl ω k else 0) =
      ∑' k : ℕ, periodicEigenvalue 1 le_rfl ω k := by
    have hite : (∑' k : ℕ, if 1 ≤ k then periodicEigenvalue 1 le_rfl ω k else 0) =
        ∑' k : ℕ, periodicEigenvalue 1 le_rfl ω (k + 1) := by
      have hinj :
          (∑' k : ℕ, if 1 ≤ k + 1 then periodicEigenvalue 1 le_rfl ω (k + 1) else 0) =
            ∑' k : ℕ, if 1 ≤ k then periodicEigenvalue 1 le_rfl ω k else 0 :=
        (add_left_injective 1).tsum_eq
          (f := fun k ↦ if 1 ≤ k then periodicEigenvalue 1 le_rfl ω k else 0) fun k hk ↦ by
            rw [Function.mem_support] at hk
            have hk1 : 1 ≤ k := by by_contra h; exact hk (ite_eq_right h)
            exact ⟨k - 1, Nat.sub_add_cancel hk1⟩
      rw [← hinj]
      exact tsum_congr fun k ↦ ite_eq_left (Nat.le_add_left 1 k)
    rw [hite, ← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have htail_lt : (∑' k : ℕ, if 1 ≤ k then periodicEigenvalue 1 le_rfl ω k else 0) <
      ∑' k : ℕ, periodicEigenvalue 1 le_rfl ω k := by linarith
  have hsq_lt : (∑' k : ℕ, if 1 ≤ k then periodicEigenvalue 1 le_rfl ω k else 0) <
      ∑' h : Fin 1 → ℤ, (ω h ^ 2)⁻¹ := by
    rwa [tsum_periodicEigenvalue 1 le_rfl ω] at htail_lt
  refine ⟨?_, fun Λ ↦ minWorstCaseErr_zero_eq_initialErr ℂ _ _ _ Λ⟩
  rw [minWorstCaseErr_all_periodicEmbeddingInfty 1 le_rfl ω 1,
    initialErr_periodicEmbeddingInfty 1 le_rfl ω]
  exact Real.sqrt_lt_sqrt (tsum_nonneg fun k ↦ by
    split_ifs <;> [exact (periodicEigenvalue_pos 1 le_rfl ω k).le; exact le_rfl]) hsq_lt

end ErratumInitialErrZero

end Papers.arxiv_2304_14748
