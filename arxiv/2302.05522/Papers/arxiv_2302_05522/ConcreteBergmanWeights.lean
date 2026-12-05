module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton D. Baranov, Ilgiz R. Kayumov, Diana
   M. Khammatova, Ramis Sh. Khasyanov, "Weissler and Bernoulli type inequalities in Bergman
   spaces", arXiv:2302.05522 (v1), https://arxiv.org/abs/2302.05522v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import Papers.arxiv_2302_05522.RadialBergman
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Classical and Power Radial Bergman Weights

Develops concrete realizations of radial Bergman weights on the unit disc for the classical weights
$w_\alpha(r) = 2(\alpha - 1)(1 - r^2)^{\alpha - 2}$ ($\alpha > 1$, together with measure and norm
bridges to canonical `Complex.DiskWeightedBergmanSpace`) and power weights
$w(\rho) = (m + 2)\rho^m$ ($m \ge 0$).

## Main declarations

* `classicalBergmanWeight`, `radialBergmanMeasure_classicalBergmanWeight`,
  `radialBergmanMeasure_classicalBergmanWeight_two`,
  `memWeightedBergman_classicalBergmanWeight_iff`,
  `memWeightedBergman_classicalBergmanWeight_of_diskWeightedBergmanSpace`,
  `weightedBergmanNorm_classicalBergmanWeight_eq_eLpNorm`,
  `weightedBergmanNorm_classicalBergmanWeight_eq_norm`,
  `isSummableBergmanWeight_classicalBergmanWeight`, `isBergmanWeight_classicalBergmanWeight`,
  `bergmanMoment_classicalBergmanWeight_even`, `classicalBergmanWeight_moment_identity`,
  `classicalBergmanWeight_moment_weakcond`:
  classical Bergman weights $w_\alpha$ ($\alpha > 1$) and canonical-space bridges.
* `powerBergmanWeight`, `isSummableBergmanWeight_powerBergmanWeight`,
  `isBergmanWeight_powerBergmanWeight`, `bergmanMoment_powerBergmanWeight_even`,
  `powerBergmanWeight_moment_diff`, `powerBergmanWeight_moment_cond`:
  power weights $(m + 2)\rho^m$ ($m \ge 0$).

## Source correspondence

* `weissler2.tex` (`arXiv:2302.05522v1`):
  - Section 2 (`\eqref{cond}`, `\eqref{weakcond}`): `classicalBergmanWeight`,
    `bergmanMoment_classicalBergmanWeight_even`, `classicalBergmanWeight_moment_identity`,
    `classicalBergmanWeight_moment_weakcond`.
  - Section 4 (power weights $(m + 2)\rho^m$): `powerBergmanWeight`,
    `isSummableBergmanWeight_powerBergmanWeight`, `isBergmanWeight_powerBergmanWeight`,
    `bergmanMoment_powerBergmanWeight_even`, `powerBergmanWeight_moment_diff`,
    `powerBergmanWeight_moment_cond`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Papers.arxiv_2302_05522

/-! ### Classical Weights $w_\alpha$ ($\alpha > 1$) and Canonical-Space Bridges -/

section ClassicalWeights

/-- The classical normalized Bergman weight $w_\alpha(r) = 2(\alpha - 1)(1 - r^2)^{\alpha - 2}$
($\alpha > 1$). -/
def classicalBergmanWeight (α : ℝ) (r : ℝ) : ℝ := 2 * (α - 1) * (1 - r ^ 2) ^ (α - 2)

/-- Definitional unfolding of `classicalBergmanWeight`. -/
theorem classicalBergmanWeight_def (α : ℝ) (r : ℝ) :
    classicalBergmanWeight α r = 2 * (α - 1) * (1 - r ^ 2) ^ (α - 2) := by
  rw [classicalBergmanWeight]

@[simp, grind =]
theorem classicalBergmanWeight_apply (α : ℝ) (r : ℝ) :
    classicalBergmanWeight α r = 2 * (α - 1) * (1 - r ^ 2) ^ (α - 2) := by
  rw [classicalBergmanWeight]

/-- For `1 < α`, `radialBergmanMeasure (classicalBergmanWeight α)` equals
`ENNReal.ofReal (α - 1) • weightedDiskAreaMeasure (α - 2)`. -/
theorem radialBergmanMeasure_classicalBergmanWeight {α : ℝ} (hα : 1 < α) :
    radialBergmanMeasure (classicalBergmanWeight α) =
      ENNReal.ofReal (α - 1) • weightedDiskAreaMeasure (α - 2) := by
  have hα1 : 0 ≤ α - 1 := (sub_pos.mpr hα).le
  ext s hs
  rw [radialBergmanMeasure_def, smul_apply, smul_eq_mul, weightedDiskAreaMeasure_def,
    withDensity_apply _ hs, withDensity_apply _ hs, diskAreaMeasure_def, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  exact lintegral_congr fun z ↦ by
    rw [← ENNReal.ofReal_mul hα1, ← ENNReal.ofReal_mul (mul_nonneg hα1
      (inv_nonneg.mpr Real.pi_pos.le))]; congr 1; rw [classicalBergmanWeight_def]; ring

/-- At `α = 2`, `radialBergmanMeasure (classicalBergmanWeight 2)` equals `diskAreaMeasure`. -/
@[simp]
theorem radialBergmanMeasure_classicalBergmanWeight_two :
    radialBergmanMeasure (classicalBergmanWeight 2) = diskAreaMeasure := by
  rw [radialBergmanMeasure_classicalBergmanWeight one_lt_two]; norm_num

/-- Membership in $A^p(w_\alpha)$ (`1 < α`) coincides with holomorphicity on the unit disc plus
`MemLp` with respect to the canonical weighted disc measure `weightedDiskAreaMeasure (α - 2)`. -/
theorem memWeightedBergman_classicalBergmanWeight_iff {α p : ℝ} (hα : 1 < α) {f : ℂ → ℂ} :
    MemWeightedBergman p (classicalBergmanWeight α) f ↔
      0 < p ∧ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
        MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure (α - 2)) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hc0 : ENNReal.ofReal (α - 1) ≠ 0 := (ENNReal.ofReal_pos.mpr hα1).ne'
  rw [memWeightedBergman_iff, radialBergmanMeasure_classicalBergmanWeight hα]
  refine and_congr_right fun hp ↦ and_congr_right fun hf ↦ ?_
  have hpow_ne_zero : ENNReal.ofReal (α - 1) ^ (1 / ENNReal.ofReal p).toReal ≠ 0 := by
    rw [ENNReal.ofReal_rpow_of_pos hα1]
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hα1 _)).ne'
  have hpow_ne_top : ENNReal.ofReal (α - 1) ^ (1 / ENNReal.ofReal p).toReal ≠ ⊤ := by
    rw [ENNReal.ofReal_rpow_of_pos hα1]; exact ENNReal.ofReal_ne_top
  rw [MemLp, MemLp, eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ENNReal.mul_lt_top hpow_ne_top.lt_top hlt⟩
  rcases ENNReal.mul_lt_top_iff.mp hlt with ⟨_, hlt'⟩ | h0 | h0
  · exact hlt'
  · exact (hpow_ne_zero h0).elim
  · rw [h0]; exact ENNReal.zero_lt_top

/-- Every element of canonical `Complex.DiskWeightedBergmanSpace p (α - 2)` belongs to
$A^p(w_\alpha)$ (`1 < α`, `0 < p`). -/
theorem memWeightedBergman_classicalBergmanWeight_of_diskWeightedBergmanSpace {p α : ℝ}
    (hα : 1 < α) (hp : 0 < p) (f : DiskWeightedBergmanSpace p (α - 2)) :
    MemWeightedBergman p (classicalBergmanWeight α) f :=
  (memWeightedBergman_classicalBergmanWeight_iff hα).mpr ⟨hp, f.differentiableOn, f.memLp⟩

/-- Scaling identity relating `weightedBergmanNorm p (classicalBergmanWeight α)` to `eLpNorm` with
respect to `weightedDiskAreaMeasure (α - 2)`. -/
theorem weightedBergmanNorm_classicalBergmanWeight_eq_eLpNorm {p α : ℝ} (hα : 1 < α) (hp : 0 < p)
    (f : ℂ → ℂ) :
    weightedBergmanNorm p (classicalBergmanWeight α) f =
      (α - 1) ^ (1 / p) *
        (eLpNorm f (ENNReal.ofReal p) (weightedDiskAreaMeasure (α - 2))).toReal := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  rw [weightedBergmanNorm_def, radialBergmanMeasure_classicalBergmanWeight hα,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hα1).ne', smul_eq_mul,
    ENNReal.toReal_mul, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le,
    ENNReal.ofReal_rpow_of_pos hα1, ENNReal.toReal_ofReal (Real.rpow_nonneg hα1.le _), one_div]

/-- Exact norm bridge between `weightedBergmanNorm p (classicalBergmanWeight α)` and the canonical
norm on `Complex.DiskWeightedBergmanSpace p (α - 2)` (`1 ≤ p`, `1 < α`). -/
theorem weightedBergmanNorm_classicalBergmanWeight_eq_norm {p α : ℝ} [Fact (1 ≤ p)] (hα : 1 < α)
    (f : DiskWeightedBergmanSpace p (α - 2)) :
    weightedBergmanNorm p (classicalBergmanWeight α) f = (α - 1) ^ (1 / p) * ‖f‖ := by
  rw [weightedBergmanNorm_classicalBergmanWeight_eq_eLpNorm hα
      (lt_of_lt_of_le zero_lt_one Fact.out), DiskWeightedBergmanSpace.norm_eq_eLpNorm]

/-- Every classical weight `classicalBergmanWeight α` (`1 < α`) is a summable radial Bergman
weight. -/
theorem isSummableBergmanWeight_classicalBergmanWeight {α : ℝ} (hα : 1 < α) :
    IsSummableBergmanWeight (classicalBergmanWeight α) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hnn : ∀ ρ ∈ Ico (0 : ℝ) 1, 0 ≤ classicalBergmanWeight α ρ := fun ρ hρ ↦ by
    rw [classicalBergmanWeight_def]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (by nlinarith [hρ.1, hρ.2]) _)
  have hint_Ico : IntegrableOn (classicalBergmanWeight α) (Ico (0 : ℝ) 1) volume := by
    have hint_Ioo : IntegrableOn (classicalBergmanWeight α) (Ioo (0 : ℝ) 1) volume := by
      by_cases hα2 : 2 ≤ α
      · have hcont : ContinuousOn (fun ρ : ℝ ↦ 2 * (α - 1) * (1 - ρ ^ 2) ^ (α - 2))
            (Icc (0 : ℝ) 1) :=
          continuousOn_const.mul ((continuousOn_const.sub
            (continuous_pow 2).continuousOn).rpow_const fun _ _ ↦ Or.inr (by linarith))
        exact ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).congr_fun
          (fun ρ _ ↦ (classicalBergmanWeight_def α ρ).symm) measurableSet_Ioo
      · push Not at hα2
        have hmeas : AEStronglyMeasurable (classicalBergmanWeight α)
            (volume.restrict (Ioo (0 : ℝ) 1)) :=
          (continuousOn_const.mul ((continuousOn_const.sub
            (continuous_pow 2).continuousOn).rpow_const fun ρ hρ ↦
              Or.inl (by nlinarith [hρ.1, hρ.2] : 0 < 1 - ρ ^ 2).ne')).aestronglyMeasurable
            measurableSet_Ioo
        have hdom : IntegrableOn (fun ρ : ℝ ↦ 2 * (α - 1) * (1 - ρ) ^ (α - 2)) (Ioo (0 : ℝ) 1)
            volume := by
          have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
            (by linarith : -1 < α - 2)).comp_sub_left 1
          simp only [sub_zero, sub_self] at hi
          exact (hi.symm.1.mono_set Ioo_subset_Ioc_self).const_mul (2 * (α - 1))
        refine Integrable.mono' hdom hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
        rw [Real.norm_of_nonneg (hnn ρ ⟨hρ.1.le, hρ.2⟩), classicalBergmanWeight_def]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith [hρ.2])
          (by nlinarith [hρ.1, hρ.2]) (by linarith)) (by linarith)
    rw [IntegrableOn, ← Measure.restrict_congr_set (Ioo_ae_eq_Ico (μ := volume))]
    exact hint_Ioo
  have hlin : ∫⁻ ρ in Ioo (0 : ℝ) 1, ENNReal.ofReal (ρ * classicalBergmanWeight α ρ) = 1 := by
    rw [setLIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ show
        ENNReal.ofReal (ρ * classicalBergmanWeight α ρ) =
          ENNReal.ofReal (α - 1) * ENNReal.ofReal (2 * ρ * (1 - ρ ^ 2) ^ (α - 2)) by
        rw [← ENNReal.ofReal_mul hα1.le]; congr 1; rw [classicalBergmanWeight_def]; ring,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_two_mul_r_mul_one_sub_sq_rpow (by linarith : -1 < α - 2),
      show α - 2 + 1 = α - 1 by ring, ← ENNReal.ofReal_mul hα1.le, mul_inv_cancel₀ hα1.ne',
      ENNReal.ofReal_one]
  have hint_mul : IntegrableOn (fun ρ : ℝ ↦ ρ * classicalBergmanWeight α ρ) (Ioo (0 : ℝ) 1)
      volume := by
    have h_ioo := hint_Ico.mono_set Ioo_subset_Ico_self
    refine Integrable.mono' h_ioo
      (measurable_id.aestronglyMeasurable.mul h_ioo.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    rw [norm_mul, Real.norm_of_nonneg hρ.1.le, Real.norm_of_nonneg (hnn ρ ⟨hρ.1.le, hρ.2⟩)]
    exact mul_le_of_le_one_left (hnn ρ ⟨hρ.1.le, hρ.2⟩) hρ.2.le
  refine isSummableBergmanWeight_iff.mpr ⟨hnn, hint_Ico, ?_⟩
  rw [bergmanMoment_def]
  have hof := ofReal_integral_eq_lintegral_ofReal hint_mul
    (ae_restrict_of_forall_mem measurableSet_Ioo
      fun ρ hρ ↦ mul_nonneg hρ.1.le (hnn ρ ⟨hρ.1.le, hρ.2⟩))
  rw [hlin, ← ENNReal.ofReal_one] at hof
  simpa using (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioo fun ρ hρ ↦
    mul_nonneg hρ.1.le (hnn ρ ⟨hρ.1.le, hρ.2⟩)) zero_le_one).mp hof

/-- Every classical weight `classicalBergmanWeight α` (`1 < α`) is a radial Bergman weight. -/
theorem isBergmanWeight_classicalBergmanWeight {α : ℝ} (hα : 1 < α) :
    IsBergmanWeight (classicalBergmanWeight α) :=
  (isSummableBergmanWeight_classicalBergmanWeight hα).isBergmanWeight

/-- Exact Gamma-function formula for even moments of `classicalBergmanWeight α` (`1 < α`):
$h_{2n} = \frac{\Gamma(\alpha)\Gamma(n + 1)}{\Gamma(\alpha + n)}$. -/
theorem bergmanMoment_classicalBergmanWeight_even {α : ℝ} (hα : 1 < α) (n : ℕ) :
    bergmanMoment (classicalBergmanWeight α) (2 * n) =
      Real.Gamma α * Real.Gamma ((n : ℝ) + 1) / Real.Gamma (α + n) := by
  let _ : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩
  let _ : Fact (-1 < α - 2) := ⟨by linarith⟩
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hmono_norm := DiskWeightedBergmanSpace.norm_monomial_rpow (p := 2) (α := α - 2) n
  rw [DiskWeightedBergmanSpace.norm_rpow_eq_integral,
    integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real
      (DiskWeightedBergmanSpace.monomial 2 (α - 2) n).integrable_norm_rpow] at hmono_norm
  have havg : ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ (α - 2) * Real.circleAverage
        (fun z ↦ ‖DiskWeightedBergmanSpace.monomial 2 (α - 2) n z‖ ^ (2 : ℝ)) 0 r =
      ∫ r in Ioo (0 : ℝ) 1, 2 * r ^ (2 * n + 1) * (1 - r ^ 2) ^ (α - 2) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hc : Real.circleAverage
        (fun z ↦ ‖DiskWeightedBergmanSpace.monomial 2 (α - 2) n z‖ ^ (2 : ℝ)) 0 r =
        r ^ (2 * n) := by
      rw [← Real.circleAverage_const (r ^ (2 * n)) 0 r]
      refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
      have hzn : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr.1] using hz
      rw [DiskWeightedBergmanSpace.monomial_apply_of_mem _ _ _
        (by rw [mem_ball_zero_iff, hzn]; exact hr.2), Real.rpow_two, norm_pow, hzn, ← pow_mul,
        mul_comm n 2]
    rw [hc, pow_succ]; ring
  rw [havg] at hmono_norm
  have hmom_eq : bergmanMoment (classicalBergmanWeight α) (2 * n) =
      (α - 1) * ∫ r in Ioo (0 : ℝ) 1, 2 * r ^ (2 * n + 1) * (1 - r ^ 2) ^ (α - 2) := by
    rw [bergmanMoment_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by rw [classicalBergmanWeight_def]; ring
  rw [hmom_eq, hmono_norm, show (n : ℝ) * 2 / 2 + 1 = (n : ℝ) + 1 by ring,
    show α - 2 + 1 = α - 1 by ring, show (n : ℝ) * 2 / 2 + (α - 2) + 2 = α + (n : ℝ) by ring,
    show Real.Gamma α = (α - 1) * Real.Gamma (α - 1) by
      conv_lhs => rw [show α = (α - 1) + 1 by ring]
      exact Real.Gamma_add_one hα1.ne']
  ring

private lemma classicalBergmanWeight_moment_ratio {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n) :
    bergmanMoment (classicalBergmanWeight α) (2 * n) /
      bergmanMoment (classicalBergmanWeight α) (2 * (n - 1)) = (n : ℝ) / ((n : ℝ) + α - 1) := by
  rcases n with _ | k; · omega
  simp only [add_tsub_cancel_right]
  rw [bergmanMoment_classicalBergmanWeight_even hα (k + 1),
    bergmanMoment_classicalBergmanWeight_even hα k]
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hαk_pos : (0 : ℝ) < α + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [show Real.Gamma (((k + 1 : ℕ) : ℝ) + 1) = ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1) by
      rw [show ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 by push_cast; ring]
      exact Real.Gamma_add_one hk1_pos.ne',
    show Real.Gamma (α + ((k + 1 : ℕ) : ℝ)) = (α + (k : ℝ)) * Real.Gamma (α + (k : ℝ)) by
      rw [show α + ((k + 1 : ℕ) : ℝ) = (α + (k : ℝ)) + 1 by push_cast; ring]
      exact Real.Gamma_add_one hαk_pos.ne']
  push_cast; rw [show (k : ℝ) + 1 + α - 1 = α + (k : ℝ) by ring]
  field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < α)).ne',
    (Real.Gamma_pos_of_pos hk1_pos).ne', (Real.Gamma_pos_of_pos hαk_pos).ne', hαk_pos.ne']

/-- **Exact three-term even-moment recurrence for classical Bergman weights $w_\alpha$**
(`1 < α`, `1 ≤ n`):
$\frac{h_{2(n+1)}}{(n+1) h_{2(n-1)}} + \frac{n}{n+1} \frac{h_{2(n+1)}}{h_{2n}} =
\frac{h_{2n}}{h_{2(n-1)}}$. -/
theorem classicalBergmanWeight_moment_identity {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n) :
    bergmanMoment (classicalBergmanWeight α) (2 * (n + 1)) /
          (((n : ℝ) + 1) * bergmanMoment (classicalBergmanWeight α) (2 * (n - 1))) +
        ((n : ℝ) / ((n : ℝ) + 1)) * (bergmanMoment (classicalBergmanWeight α) (2 * (n + 1)) /
          bergmanMoment (classicalBergmanWeight α) (2 * n)) =
      bergmanMoment (classicalBergmanWeight α) (2 * n) /
        bergmanMoment (classicalBergmanWeight α) (2 * (n - 1)) := by
  have hw := isBergmanWeight_classicalBergmanWeight hα
  have hr1 := classicalBergmanWeight_moment_ratio hα hn
  have hr2 := classicalBergmanWeight_moment_ratio hα (n := n + 1) (by omega)
  simp only [add_tsub_cancel_right] at hr2
  have hprod : bergmanMoment (classicalBergmanWeight α) (2 * (n + 1)) /
      (((n : ℝ) + 1) * bergmanMoment (classicalBergmanWeight α) (2 * (n - 1))) =
      ((1 : ℝ) / ((n : ℝ) + 1)) * (bergmanMoment (classicalBergmanWeight α) (2 * (n + 1)) /
        bergmanMoment (classicalBergmanWeight α) (2 * n)) *
        (bergmanMoment (classicalBergmanWeight α) (2 * n) /
          bergmanMoment (classicalBergmanWeight α) (2 * (n - 1))) := by
    field_simp [(hw.bergmanMoment_pos (2 * n)).ne', (hw.bergmanMoment_pos (2 * (n - 1))).ne',
      (by positivity : (n : ℝ) + 1 ≠ 0)]
  rw [hprod, hr1, hr2]
  have hd1 : (n : ℝ) + α - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd2 : ((n + 1 : ℕ) : ℝ) + α - 1 ≠ 0 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  push_cast at hd2 ⊢; field_simp [hd1, hd2, (by positivity : (n : ℝ) + 1 ≠ 0)]; ring

/-- Two-step even-moment ratio inequality
$\frac{n}{n+1} \frac{h_{2(n+1)}}{h_{2n}} \le \frac{h_{2n}}{h_{2(n-1)}}$ for classical Bergman
weights `classicalBergmanWeight α` (`1 < α`, `1 ≤ n`). -/
theorem classicalBergmanWeight_moment_weakcond {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / ((n : ℝ) + 1)) * (bergmanMoment (classicalBergmanWeight α) (2 * (n + 1)) /
        bergmanMoment (classicalBergmanWeight α) (2 * n)) ≤
      bergmanMoment (classicalBergmanWeight α) (2 * n) /
        bergmanMoment (classicalBergmanWeight α) (2 * (n - 1)) := by
  have hw := isBergmanWeight_classicalBergmanWeight hα
  rw [← classicalBergmanWeight_moment_identity hα hn]
  linarith [div_nonneg (hw.bergmanMoment_pos (2 * (n + 1))).le
    (mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (hw.bergmanMoment_pos (2 * (n - 1))).le)]

end ClassicalWeights

/-! ### Power Bergman Weights $w(\rho) = (m + 2)\rho^m$ ($m \ge 0$) -/

section PowerWeights

/-- The power Bergman weight $w(\rho) = (m + 2)\rho^m$ ($m \ge 0$). -/
def powerBergmanWeight (m : ℝ) (ρ : ℝ) : ℝ := (m + 2) * ρ ^ m

/-- Definitional unfolding of `powerBergmanWeight`. -/
theorem powerBergmanWeight_def (m : ℝ) (ρ : ℝ) : powerBergmanWeight m ρ = (m + 2) * ρ ^ m := by
  rw [powerBergmanWeight]

@[simp, grind =]
theorem powerBergmanWeight_apply (m : ℝ) (ρ : ℝ) : powerBergmanWeight m ρ = (m + 2) * ρ ^ m := by
  rw [powerBergmanWeight]

private lemma bergmanMoment_powerBergmanWeight_eq {m : ℝ} (hm : 0 ≤ m) (k : ℕ) :
    bergmanMoment (powerBergmanWeight m) k = (m + 2) / (m + (k : ℝ) + 2) := by
  rw [bergmanMoment_eq_intervalIntegral, show ∫ ρ in (0 : ℝ)..1, ρ ^ (k + 1) *
      powerBergmanWeight m ρ = (m + 2) * ∫ ρ in (0 : ℝ)..1, ρ ^ (m + (k : ℝ) + 1) by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hρ; rw [powerBergmanWeight_def]
    rcases eq_or_lt_of_le hρ.1 with rfl | hρ_pos
    · rw [zero_pow (Nat.succ_ne_zero k), zero_mul,
        Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]), mul_zero]
    · rw [← Real.rpow_natCast ρ (k + 1), show (ρ ^ ((k + 1 : ℕ) : ℝ)) * ((m + 2) * ρ ^ m) =
        (m + 2) * (ρ ^ m * ρ ^ ((k + 1 : ℕ) : ℝ)) by ring, ← Real.rpow_add hρ_pos]
      push_cast; ring_nf,
    integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) k]))]
  have hexp_pos : 0 < m + (k : ℝ) + 1 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [Real.one_rpow, Real.zero_rpow hexp_pos.ne', sub_zero]; field_simp [hexp_pos.ne']; ring

/-- Every power weight `powerBergmanWeight m` (`0 ≤ m`) is a summable radial Bergman weight. -/
theorem isSummableBergmanWeight_powerBergmanWeight {m : ℝ} (hm : 0 ≤ m) :
    IsSummableBergmanWeight (powerBergmanWeight m) := by
  have hcont : ContinuousOn (fun ρ : ℝ ↦ (m + 2) * ρ ^ m) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hm)
  have hint : IntegrableOn (powerBergmanWeight m) (Ico (0 : ℝ) 1) volume :=
    ((hcont.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self).congr_fun
      (fun ρ _ ↦ (powerBergmanWeight_def m ρ).symm) measurableSet_Ico
  refine isSummableBergmanWeight_iff.mpr ⟨fun ρ hρ ↦ ?_, hint, ?_⟩
  · rw [powerBergmanWeight_def]; exact mul_nonneg (by linarith) (Real.rpow_nonneg hρ.1 m)
  · rw [bergmanMoment_powerBergmanWeight_eq hm 0, Nat.cast_zero, add_zero, div_self (by linarith)]

/-- Every power weight `powerBergmanWeight m` (`0 ≤ m`) is a radial Bergman weight. -/
theorem isBergmanWeight_powerBergmanWeight {m : ℝ} (hm : 0 ≤ m) :
    IsBergmanWeight (powerBergmanWeight m) :=
  (isSummableBergmanWeight_powerBergmanWeight hm).isBergmanWeight

/-- Exact formula for even moments of `powerBergmanWeight m` (`0 ≤ m`):
$h_{2n} = \frac{2 + m}{2 + m + 2n}$. -/
theorem bergmanMoment_powerBergmanWeight_even {m : ℝ} (hm : 0 ≤ m) (n : ℕ) :
    bergmanMoment (powerBergmanWeight m) (2 * n) = (2 + m) / (2 + m + 2 * (n : ℝ)) := by
  rw [bergmanMoment_powerBergmanWeight_eq hm (2 * n)]; push_cast; ring

/-- **Exact moment-difference identity for power weights $(m + 2)\rho^m$** (`0 ≤ m`, `1 ≤ n`). -/
theorem powerBergmanWeight_moment_diff {m : ℝ} (hm : 0 ≤ m) {n : ℕ} (hn : 1 ≤ n) :
    bergmanMoment (powerBergmanWeight m) (2 * n) /
          bergmanMoment (powerBergmanWeight m) (2 * (n - 1)) -
        (bergmanMoment (powerBergmanWeight m) (2 * (n + 1)) /
            (((n : ℝ) + 1) * bergmanMoment (powerBergmanWeight m) (2 * (n - 1))) +
          ((n : ℝ) / ((n : ℝ) + 1)) *
            (bergmanMoment (powerBergmanWeight m) (2 * (n + 1)) /
              bergmanMoment (powerBergmanWeight m) (2 * n))) =
      2 * m / ((1 + (n : ℝ)) * (2 + m + 2 * (n : ℝ)) * (4 + m + 2 * (n : ℝ))) := by
  rcases n with _ | k; · omega
  simp only [add_tsub_cancel_right]
  rw [bergmanMoment_powerBergmanWeight_even hm (k + 1),
    bergmanMoment_powerBergmanWeight_even hm k,
    bergmanMoment_powerBergmanWeight_even hm (k + 1 + 1)]
  push_cast
  field_simp [(by linarith : (2 : ℝ) + m ≠ 0), (by positivity : (2 : ℝ) + m + 2 * (k : ℝ) ≠ 0),
    (by positivity : (2 : ℝ) + m + 2 * ((k : ℝ) + 1) ≠ 0),
    (by positivity : (2 : ℝ) + m + 2 * ((k : ℝ) + 1 + 1) ≠ 0),
    (by positivity : ((k : ℝ) + 1) + 1 ≠ 0), (by positivity : (1 : ℝ) + ((k : ℝ) + 1) ≠ 0),
    (by positivity : (4 : ℝ) + m + 2 * ((k : ℝ) + 1) ≠ 0)]
  ring

/-- Three-term even-moment recurrence inequality
$\frac{h_{2(n+1)}}{(n+1) h_{2(n-1)}} + \frac{n}{n+1} \frac{h_{2(n+1)}}{h_{2n}} \le
\frac{h_{2n}}{h_{2(n-1)}}$ for every power weight `powerBergmanWeight m` (`0 ≤ m`, `1 ≤ n`). -/
theorem powerBergmanWeight_moment_cond {m : ℝ} (hm : 0 ≤ m) {n : ℕ} (hn : 1 ≤ n) :
    bergmanMoment (powerBergmanWeight m) (2 * (n + 1)) /
          (((n : ℝ) + 1) * bergmanMoment (powerBergmanWeight m) (2 * (n - 1))) +
        ((n : ℝ) / ((n : ℝ) + 1)) *
          (bergmanMoment (powerBergmanWeight m) (2 * (n + 1)) /
            bergmanMoment (powerBergmanWeight m) (2 * n)) ≤
      bergmanMoment (powerBergmanWeight m) (2 * n) /
        bergmanMoment (powerBergmanWeight m) (2 * (n - 1)) := by
  linarith [powerBergmanWeight_moment_diff hm hn, div_nonneg (by linarith : 0 ≤ 2 * m)
    (by positivity : 0 ≤ (1 + (n : ℝ)) * (2 + m + 2 * (n : ℝ)) * (4 + m + 2 * (n : ℝ)))]

end PowerWeights

end Papers.arxiv_2302_05522
