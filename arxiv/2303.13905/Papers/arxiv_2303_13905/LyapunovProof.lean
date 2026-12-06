module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Ott, "A note on the
   renormalization group approach to the Central Limit Theorem", arXiv:2303.13905,
   https://arxiv.org/abs/2303.13905. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2303_13905.FourierMetric
public import Papers.arxiv_2303_13905.RenormalizationGroup

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable

/-!
# Lyapunov Proof of the Central Limit Theorem under a Second Moment

Formalization of Section 2 of Sébastien Ott, *"A note on the
renormalization group approach to the Central Limit Theorem"* (`arXiv:2303.13905`): the
Lyapunov function `V(ν) = d_2(ν, γ)` on `Q_2`, its strict decrease along non-Gaussian orbits,
an explicit counterexample showing that level sets of `V` in `(Q_2, d_2)` fail to be compact,
and a repaired proof of the dyadic `L^2` Central Limit Theorem via uniform integrability of
second moments and Prokhorov precompactness along renormalization orbits.

## Main declarations

* `Papers.arxiv_2303_13905.lyapunovV`: the Lyapunov function `V(ν) = d_2(ν, γ)` on `QSpace 2`.
* `Papers.arxiv_2303_13905.lyapunovV_stdGaussian`,
  `Papers.arxiv_2303_13905.lyapunovV_pos_of_ne`,
  `Papers.arxiv_2303_13905.lyapunovV_eq_zero_iff`: positivity and definiteness.
* `Papers.arxiv_2303_13905.continuous_lyapunovV`: continuity of `lyapunovV` on `QSpace 2`.
* `Papers.arxiv_2303_13905.lyapunovV_bounded_level_sets`: boundedness of sublevel sets of
  `lyapunovV`.
* `Papers.arxiv_2303_13905.tendsto_charFun_sub_quad_div_sq_zero`,
  `Papers.arxiv_2303_13905.lyapunovV_renorm_lt`: second-order Taylor remainder vanishing and
  strict Lyapunov decrease `V(T ν) < V(ν)` for `ν ≠ γ`.
* `Papers.arxiv_2303_13905.tailEscapeProb`, `Papers.arxiv_2303_13905.tailEscapeQTwo`,
  `Papers.arxiv_2303_13905.not_isCompact_lyapunovV_levelSet`: explicit family of centered
  unit-variance distributions demonstrating that `{μ ∈ Q_2 | 0 ≤ V(μ) ≤ V(ν)}` is not compact
  for any `ν ≠ γ`.
* `Papers.arxiv_2303_13905.isUniformlyIntegrable_sq_renormQTwo_iterate`,
  `Papers.arxiv_2303_13905.isCompact_closure_renormQTwo_iterate`,
  `Papers.arxiv_2303_13905.tendsto_lyapunovV_renormQTwo_iterate`,
  `Papers.arxiv_2303_13905.tendsto_renormQTwo_iterate`,
  `Papers.arxiv_2303_13905.iIndepFun.tendstoInDistribution_dyadic_sum_of_qSpaceTwo`: repaired
  proof of the dyadic `L^2` Central Limit Theorem.

## Source correspondence

* Section 2: `lyapunovV`, `lyapunovV_stdGaussian`,
  `lyapunovV_pos_of_ne`, `continuous_lyapunovV`, `lyapunovV_bounded_level_sets`,
  `tendsto_charFun_sub_quad_div_sq_zero`, `lyapunovV_renorm_lt`.
* Section 2 (Corollary 2.2 proof, level-set non-compactness): `atomMeasure`,
  `tailEscapeMeasure`, `tailEscapeProb`, `tailEscapeQTwo`, `diracLimitProb`,
  `lyapunovV_tailEscapeQTwo_le`, `tendsto_tailEscapeProb_atTop`,
  `not_isCompact_lyapunovV_levelSet`.
* Section 2 (Corollary 2.2, repaired proof and conclusion):
  `isUniformlyIntegrable_sq_renormQTwo_iterate`, `isCompact_closure_renormQTwo_iterate`,
  `tendsto_lyapunovV_renormQTwo_iterate`, `tendsto_renormQTwo_iterate`,
  `iIndepFun.tendstoInDistribution_dyadic_sum_of_qSpaceTwo`.

## Formalization Notes

* In Section 2, inside the proof of Corollary 2.2, the source defines the sublevel set
  `D = {μ ∈ Q_2 : 0 ≤ V(μ) ≤ V(ν)}` and asserts that `D` is compact from boundedness and
  continuity of `V`. Because `(Q_2, d_2)` is not proper (nor complete), bounded closed sets
  in `Q_2` need not be compact; `not_isCompact_lyapunovV_levelSet` formalizes an explicit
  counterexample showing `D` is not compact for any `ν ≠ γ`. The conclusion of Corollary 2.2
  remains valid and is proved here by establishing uniform integrability of `x^2` and Prokhorov
  precompactness along the orbit `(T^n ν)`.
* In equation (10) of Corollary 2.2, the sum `\sum_{k=0}^{2^n} X_i` has a typographical starting
  index `k = 0` (`2^n + 1` terms instead of `2^n`) and subscript `X_i`; the intended `2^n`-term
  dyadic normalized sum is formalized in `iIndepFun.tendstoInDistribution_dyadic_sum_of_qSpaceTwo`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal NNReal Topology

namespace Papers.arxiv_2303_13905

/-! ### 1. The Lyapunov Function `V` on `QSpace 2` -/

/-- The Lyapunov function `V : QSpace 2 → ℝ` given by `V(ν) = d_2(ν, γ)`, measuring the
`d_2`-distance to the standard normal distribution `𝒩(0, 1)`. -/
noncomputable def lyapunovV (ν : QSpace 2) : ℝ :=
  fourierDist 2 (ν.toProb : Measure ℝ) (stdGaussian : Measure ℝ)

/-- Unfolding equation for `lyapunovV`. -/
theorem lyapunovV_def (ν : QSpace 2) :
    lyapunovV ν = fourierDist 2 (ν.toProb : Measure ℝ) (stdGaussian : Measure ℝ) := by
  rw [lyapunovV]

/-- `lyapunovV ν` is the metric distance `dist ν γ` in `QSpace 2`. -/
theorem lyapunovV_eq_dist (ν : QSpace 2) :
    lyapunovV ν = dist ν (stdGaussianQ 2 (by norm_num)) := by
  rw [lyapunovV_def, dist_qSpaceTwo_eq, stdGaussianQ_toProb]

/-- Nonnegativity of `lyapunovV`. -/
theorem lyapunovV_nonneg (ν : QSpace 2) : 0 ≤ lyapunovV ν :=
  fourierDist_nonneg 2 _ _

/-- Global upper bound `lyapunovV ν ≤ 2` on `QSpace 2`. -/
theorem lyapunovV_le_two (ν : QSpace 2) : lyapunovV ν ≤ 2 := by
  rw [lyapunovV_def, ← stdGaussianQ_toProb 2 (by norm_num)]
  exact fourierDist_two_le_two ν (stdGaussianQ 2 (by norm_num))

/-- `lyapunovV` vanishes at the standard normal distribution. -/
@[simp]
theorem lyapunovV_stdGaussian : lyapunovV (stdGaussianQ 2 (by norm_num)) = 0 := by
  rw [lyapunovV_eq_dist, dist_self]

/-- `lyapunovV ν = 0` if and only if `ν` is the standard normal distribution. -/
theorem lyapunovV_eq_zero_iff (ν : QSpace 2) :
    lyapunovV ν = 0 ↔ ν = stdGaussianQ 2 (by norm_num) := by
  rw [lyapunovV_eq_dist, dist_eq_zero]

/-- Positivity of `lyapunovV` away from the standard normal distribution. -/
theorem lyapunovV_pos_of_ne {ν : QSpace 2} (hν : ν ≠ stdGaussianQ 2 (by norm_num)) :
    0 < lyapunovV ν :=
  (lyapunovV_nonneg ν).lt_of_ne' (mt (lyapunovV_eq_zero_iff ν).mp hν)

/-- Continuity of `lyapunovV` with respect to weak convergence (`d_2`) on `QSpace 2`. -/
@[fun_prop]
theorem continuous_lyapunovV : Continuous lyapunovV := by
  rw [Metric.continuous_iff]
  intro ν ε hε
  refine ⟨ε, hε, fun {μ} hμ ↦ ?_⟩
  rw [Real.dist_eq, lyapunovV_eq_dist, lyapunovV_eq_dist]
  exact (abs_dist_sub_le μ ν (stdGaussianQ 2 (by norm_num))).trans_lt hμ

/-- Boundedness of sublevel sets of `lyapunovV` in `(QSpace 2, d_2)`. -/
theorem lyapunovV_bounded_level_sets (c : ℝ) :
    Bornology.IsBounded {μ : QSpace 2 | 0 ≤ lyapunovV μ ∧ lyapunovV μ ≤ c} :=
  Metric.isBounded_iff.mpr ⟨2, fun μ _ ν _ ↦ fourierDist_two_le_two μ ν⟩

/-! ### 2. Second-Order Characteristic Taylor Expansion and Strict Lyapunov Decrease -/

/-- Second-order Taylor expansion of `charFun ν` at `0` for any `ν : QSpace 2`:
`‖charFun ν ξ - (1 - ξ^2 / 2)‖ / ξ^2 → 0` as `ξ → 0` (`ξ ≠ 0`). -/
theorem tendsto_charFun_sub_quad_div_sq_zero (ν : QSpace 2) :
    Tendsto
      (fun ξ : ℝ ↦ ‖charFun (ν.toProb : Measure ℝ) ξ - (1 - (ξ : ℂ) ^ 2 / 2)‖ / ξ ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨R, hRone, hRtail⟩ := exists_tail_sq_integral_lt ν (half_pos hε)
  refine ⟨3 * ε / R, by positivity, fun {ξ} hξne hξdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hξdist ⊢
  rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (sq_nonneg _))]
  have hbd := norm_charFun_sub_quad_div_sq_le ν hRone (Set.mem_compl_singleton_iff.mp hξne)
  have hξR : |ξ| * R / 6 < ε / 2 := by
    have hRpos : 0 < R := by linarith
    calc |ξ| * R / 6 < (3 * ε / R) * R / 6 := by gcongr
      _ = ε / 2 := by field_simp [hRpos.ne']; ring
  linarith

/-- Strict decrease of `lyapunovV` under `renormQTwo` for every non-Gaussian measure in
`QSpace 2`: `V(T ν) < V(ν)` whenever `ν ≠ γ`. -/
theorem lyapunovV_renorm_lt {ν : QSpace 2} (hν : ν ≠ stdGaussianQ 2 (by norm_num)) :
    lyapunovV (renormQTwo ν) < lyapunovV ν := by
  let a : ℝ := lyapunovV ν
  have ha : 0 < a := lyapunovV_pos_of_ne hν
  obtain ⟨b₁, hb₁, hb₁_spec⟩ := (Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_charFun_sub_quad_div_sq_zero ν)) (a / 4) (by positivity)
  obtain ⟨b₂, hb₂, hb₂_spec⟩ := (Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_charFun_sub_quad_div_sq_zero (stdGaussianQ 2 (by norm_num)))) (a / 4) (by positivity)
  let b : ℝ := min b₁ b₂
  have hb : 0 < b := lt_min hb₁ hb₂
  let C : ℝ := max (((1 + Real.exp (-b ^ 2 / 2)) / 2) * a) (a / 2)
  have hexp_lt : Real.exp (-b ^ 2 / 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hb])
  have hC_lt : C < a := by
    refine max_lt ?_ (by linarith)
    have hcoeff_lt : (1 + Real.exp (-b ^ 2 / 2)) / 2 < 1 := by linarith
    nlinarith
  have hle_C : lyapunovV (renormQTwo ν) ≤ C := by
    rw [lyapunovV_def]
    refine fourierDist_le_of_forall (le_max_of_le_right (by positivity)) fun ξ hξ ↦ ?_
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    let η : ℝ := (Real.sqrt 2)⁻¹ * ξ
    have hη : η ≠ 0 := mul_ne_zero (inv_ne_zero hs) hξ
    have hξ_sq : |ξ| ^ (2 : ℝ) = 2 * η ^ 2 := by
      rw [Real.rpow_two, sq_abs]
      calc ξ ^ 2 = 2 * ((Real.sqrt 2)⁻¹ * ξ) ^ 2 := by
            rw [mul_pow, inv_pow, Real.sq_sqrt zero_le_two]; ring
        _ = 2 * η ^ 2 := rfl
    have hγ_fix : (stdGaussian : Measure ℝ) = renormMeasure (stdGaussian : Measure ℝ) :=
      renormMeasure_stdGaussian.symm
    have hchar_eq :
        ‖charFun ((renormQTwo ν).toProb : Measure ℝ) ξ -
          charFun (stdGaussian : Measure ℝ) ξ‖ / |ξ| ^ (2 : ℝ) =
        (‖charFun (ν.toProb : Measure ℝ) η - charFun (stdGaussian : Measure ℝ) η‖ / η ^ 2) *
          (‖charFun (ν.toProb : Measure ℝ) η + charFun (stdGaussian : Measure ℝ) η‖ / 2) := by
      have hleft : charFun ((renormQTwo ν).toProb : Measure ℝ) ξ =
          charFun (ν.toProb : Measure ℝ) η ^ 2 := by
        rw [toProb_renormQTwo, toMeasure_renormProb, charFun_renormMeasure]
      have hright : charFun (stdGaussian : Measure ℝ) ξ =
          charFun (stdGaussian : Measure ℝ) η ^ 2 := by
        nth_rw 1 [hγ_fix]; exact charFun_renormMeasure (stdGaussian : Measure ℝ) ξ
      rw [hleft, hright, hξ_sq]
      have hfact : charFun (ν.toProb : Measure ℝ) η ^ 2 -
          charFun (stdGaussian : Measure ℝ) η ^ 2 =
          (charFun (ν.toProb : Measure ℝ) η - charFun (stdGaussian : Measure ℝ) η) *
            (charFun (ν.toProb : Measure ℝ) η + charFun (stdGaussian : Measure ℝ) η) := by ring
      rw [hfact, norm_mul]; ring
    have hsum_bd : ‖charFun (ν.toProb : Measure ℝ) η + charFun (stdGaussian : Measure ℝ) η‖ / 2 ≤
        (1 + Real.exp (-η ^ 2 / 2)) / 2 := by
      have hγ_norm : ‖charFun (stdGaussian : Measure ℝ) η‖ = Real.exp (-η ^ 2 / 2) := by
        have hcoe : (-(η : ℂ) ^ 2 / 2) = ((-η ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [charFun_stdGaussian, hcoe, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
      have htri : ‖charFun (ν.toProb : Measure ℝ) η + charFun (stdGaussian : Measure ℝ) η‖ ≤
          1 + Real.exp (-η ^ 2 / 2) := by
        calc ‖charFun (ν.toProb : Measure ℝ) η + charFun (stdGaussian : Measure ℝ) η‖
            ≤ ‖charFun (ν.toProb : Measure ℝ) η‖ +
                ‖charFun (stdGaussian : Measure ℝ) η‖ := norm_add_le _ _
          _ ≤ 1 + Real.exp (-η ^ 2 / 2) := by
              rw [hγ_norm]; gcongr; exact norm_charFun_le_one η
      linarith
    rw [hchar_eq]
    by_cases hηb : |η| < b
    · have h1 := hb₁_spec (Set.mem_compl_singleton_iff.mpr hη)
        (by rw [Real.dist_eq, sub_zero]; exact hηb.trans_le (min_le_left _ _))
      have h2 := hb₂_spec (Set.mem_compl_singleton_iff.mpr hη)
        (by rw [Real.dist_eq, sub_zero]; exact hηb.trans_le (min_le_right _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (sq_nonneg _))]
        at h1 h2
      simp only [stdGaussianQ_toProb] at h2
      have hdiff_lt :
          ‖charFun (ν.toProb : Measure ℝ) η - charFun (stdGaussian : Measure ℝ) η‖ / η ^ 2 <
            a / 2 := by
        have htri : ‖charFun (ν.toProb : Measure ℝ) η - charFun (stdGaussian : Measure ℝ) η‖ /
            η ^ 2 ≤
            ‖charFun (ν.toProb : Measure ℝ) η - (1 - (η : ℂ) ^ 2 / 2)‖ / η ^ 2 +
            ‖charFun (stdGaussian : Measure ℝ) η - (1 - (η : ℂ) ^ 2 / 2)‖ / η ^ 2 := by
          rw [← add_div]; gcongr
          calc ‖charFun (ν.toProb : Measure ℝ) η - charFun (stdGaussian : Measure ℝ) η‖
              = ‖(charFun (ν.toProb : Measure ℝ) η - (1 - (η : ℂ) ^ 2 / 2)) -
                  (charFun (stdGaussian : Measure ℝ) η - (1 - (η : ℂ) ^ 2 / 2))‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        linarith
      have hhalf_le : (1 + Real.exp (-η ^ 2 / 2)) / 2 ≤ 1 := by
        have : Real.exp (-η ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg η])
        linarith
      calc (‖charFun (ν.toProb : Measure ℝ) η - charFun (stdGaussian : Measure ℝ) η‖ / η ^ 2) *
            (‖charFun (ν.toProb : Measure ℝ) η + charFun (stdGaussian : Measure ℝ) η‖ / 2)
          ≤ (a / 2) * 1 := mul_le_mul hdiff_lt.le (hsum_bd.trans hhalf_le) (by positivity)
            (by positivity)
        _ = a / 2 := mul_one _
        _ ≤ C := le_max_right _ _
    · have hb_le : b ≤ |η| := le_of_not_gt hηb
      have hη_sq_ge : b ^ 2 ≤ η ^ 2 := by rw [← sq_abs η]; nlinarith [hb.le]
      have hexp_le : Real.exp (-η ^ 2 / 2) ≤ Real.exp (-b ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have hfactor_le :
          ‖charFun (ν.toProb : Measure ℝ) η + charFun (stdGaussian : Measure ℝ) η‖ / 2 ≤
            (1 + Real.exp (-b ^ 2 / 2)) / 2 := hsum_bd.trans (by linarith)
      have hdiff_le :
          ‖charFun (ν.toProb : Measure ℝ) η - charFun (stdGaussian : Measure ℝ) η‖ / η ^ 2 ≤
            a := by
        have hbd := norm_charFun_sub_le_fourierDist
          (fourierEDist_two_ne_top ν (stdGaussianQ 2 (by norm_num))) η hη
        rw [Real.rpow_two, sq_abs, stdGaussianQ_toProb] at hbd
        exact (div_le_iff₀' (sq_pos_of_ne_zero hη)).mpr hbd
      calc (‖charFun (ν.toProb : Measure ℝ) η - charFun (stdGaussian : Measure ℝ) η‖ / η ^ 2) *
            (‖charFun (ν.toProb : Measure ℝ) η + charFun (stdGaussian : Measure ℝ) η‖ / 2)
          ≤ a * ((1 + Real.exp (-b ^ 2 / 2)) / 2) :=
            mul_le_mul hdiff_le hfactor_le (by positivity) ha.le
        _ = ((1 + Real.exp (-b ^ 2 / 2)) / 2) * a := mul_comm _ _
        _ ≤ C := le_max_left _ _
  exact hle_C.trans_lt hC_lt

/-- Non-strict decrease of `lyapunovV` under `renormQTwo` on all of `QSpace 2`. -/
theorem lyapunovV_renorm_le (ν : QSpace 2) : lyapunovV (renormQTwo ν) ≤ lyapunovV ν := by
  by_cases hν : ν = stdGaussianQ 2 (by norm_num)
  · subst hν; simp
  · exact (lyapunovV_renorm_lt hν).le

/-! ### 3. Counterexample to Compactness of Sublevel Sets in `(QSpace 2, d_2)` -/

/-- Symmetric three-point measure `(1 - R⁻²) δ_0 + (2 R²)⁻¹ δ_{-R} + (2 R²)⁻¹ δ_R` with mean `0`
and second moment `1` for `R ≥ 1`. -/
noncomputable def atomMeasure (R : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - 1 / R ^ 2) • Measure.dirac 0 +
    ENNReal.ofReal (1 / (2 * R ^ 2)) • Measure.dirac (-R) +
    ENNReal.ofReal (1 / (2 * R ^ 2)) • Measure.dirac R

private lemma atomMeasure_coeffs_nonneg {R : ℝ} (hR : 1 ≤ R) :
    0 ≤ 1 - 1 / R ^ 2 ∧ 0 ≤ 1 / (2 * R ^ 2) := by
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr hR2), by positivity⟩

private lemma isProbabilityMeasure_atomMeasure {R : ℝ} (hR : 1 ≤ R) :
    IsProbabilityMeasure (atomMeasure R) := by
  obtain ⟨hc1, hc2⟩ := atomMeasure_coeffs_nonneg hR
  refine ⟨?_⟩
  simp only [atomMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hc1 hc2, ← ENNReal.ofReal_add (add_nonneg hc1 hc2) hc2]
  have hsum : 1 - 1 / R ^ 2 + 1 / (2 * R ^ 2) + 1 / (2 * R ^ 2) = 1 := by
    have hR0 : R ≠ 0 := by linarith
    field_simp [hR0]; ring
  rw [hsum, ENNReal.ofReal_one]

private lemma integrable_atomMeasure (R : ℝ) {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    Integrable f (atomMeasure R) := by
  have hdir : ∀ c : ℝ, Integrable f (Measure.dirac c) := fun c ↦ integrable_dirac (by simp)
  exact (((hdir 0).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((hdir (-R)).smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((hdir R).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_atomMeasure {R : ℝ} (hR : 1 ≤ R) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E) :
    ∫ x : ℝ, f x ∂(atomMeasure R) =
      (1 - 1 / R ^ 2) • f 0 + (1 / (2 * R ^ 2)) • f (-R) + (1 / (2 * R ^ 2)) • f R := by
  obtain ⟨hc1, hc2⟩ := atomMeasure_coeffs_nonneg hR
  have hdir : ∀ c : ℝ, Integrable f (Measure.dirac c) := fun c ↦ integrable_dirac (by simp)
  have h12 : Integrable f (ENNReal.ofReal (1 - 1 / R ^ 2) • Measure.dirac 0 +
      ENNReal.ofReal (1 / (2 * R ^ 2)) • Measure.dirac (-R)) :=
    ((hdir 0).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hdir (-R)).smul_measure ENNReal.ofReal_ne_top)
  simp only [atomMeasure]
  rw [integral_add_measure h12 ((hdir R).smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure ((hdir 0).smul_measure ENNReal.ofReal_ne_top)
      ((hdir (-R)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hc1, ENNReal.toReal_ofReal hc2]

private lemma charFun_atomMeasure {R : ℝ} (hR : 1 ≤ R) (ξ : ℝ) :
    charFun (atomMeasure R) ξ = ((1 - (1 - Real.cos (R * ξ)) / R ^ 2 : ℝ) : ℂ) := by
  rw [charFun_apply_real, integral_atomMeasure hR]
  simp only [Complex.real_smul, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  have hcos : Complex.exp ((ξ : ℂ) * ((-R : ℝ) : ℂ) * Complex.I) +
      Complex.exp ((ξ : ℂ) * (R : ℂ) * Complex.I) = ((2 * Real.cos (R * ξ) : ℝ) : ℂ) := by
    have h1 : (ξ : ℂ) * ((-R : ℝ) : ℂ) * Complex.I = ((-(R * ξ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : (ξ : ℂ) * (R : ℂ) * Complex.I = ((R * ξ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, ← Complex.ofReal_cos]
    push_cast; ring
  have hcomb : ((1 / (2 * R ^ 2) : ℝ) : ℂ) * Complex.exp ((ξ : ℂ) * ((-R : ℝ) : ℂ) * Complex.I) +
      ((1 / (2 * R ^ 2) : ℝ) : ℂ) * Complex.exp ((ξ : ℂ) * (R : ℂ) * Complex.I) =
      ((1 / (2 * R ^ 2) : ℝ) : ℂ) * (Complex.exp ((ξ : ℂ) * ((-R : ℝ) : ℂ) * Complex.I) +
        Complex.exp ((ξ : ℂ) * (R : ℂ) * Complex.I)) := by ring
  rw [add_assoc, hcomb, hcos]
  have hR0 : R ≠ 0 := by linarith
  push_cast; field_simp [hR0]; ring

/-- Mixture measure `(1 - α) γ + α (atomMeasure R)` exhibiting tail escape in `QSpace 2`. -/
noncomputable def tailEscapeMeasure (α R : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - α) • (stdGaussian : Measure ℝ) + ENNReal.ofReal α • atomMeasure R

private lemma isProbabilityMeasure_tailEscapeMeasure {α R : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hR : 1 ≤ R) : IsProbabilityMeasure (tailEscapeMeasure α R) := by
  have := isProbabilityMeasure_atomMeasure hR
  refine ⟨?_⟩
  simp only [tailEscapeMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0, sub_add_cancel, ENNReal.ofReal_one]

/-- The tail-escaping probability measure `(1 - α) γ + α (atomMeasure R)` as a
`ProbabilityMeasure ℝ`. -/
noncomputable def tailEscapeProb (α R : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hR : 1 ≤ R) :
    ProbabilityMeasure ℝ :=
  ⟨tailEscapeMeasure α R, by exact isProbabilityMeasure_tailEscapeMeasure hα0 hα1 hR⟩

/-- Underlying measure of `tailEscapeProb`. -/
@[simp]
theorem toMeasure_tailEscapeProb (α R : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hR : 1 ≤ R) :
    (tailEscapeProb α R hα0 hα1 hR : Measure ℝ) = tailEscapeMeasure α R := by
  rw [tailEscapeProb]; rfl

/-- The tail-escaping family inside `QSpace 2`, satisfying mean `0` and second moment `1` for
all `α ∈ [0, 1]` and `R ≥ 1`. -/
noncomputable def tailEscapeQTwo (α R : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hR : 1 ≤ R) :
    QSpace 2 where
  toProb := tailEscapeProb α R hα0 hα1 hR
  integrable_abs_rpow := by
    rw [toMeasure_tailEscapeProb]
    have hγ' : Integrable (fun x : ℝ ↦ x ^ 2) (stdGaussian : Measure ℝ) := by
      rw [← stdGaussianQ_toProb 2 (by norm_num)]
      exact (stdGaussianQ 2 (by norm_num)).integrable_sq
    have ha := integrable_atomMeasure R (fun x : ℝ ↦ x ^ 2)
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (tailEscapeMeasure α R) :=
      (hγ'.smul_measure ENNReal.ofReal_ne_top).add_measure (ha.smul_measure ENNReal.ofReal_ne_top)
    simpa only [Real.rpow_two, sq_abs] using hsq
  integral_id := by
    rw [toMeasure_tailEscapeProb]
    have hγ : Integrable (fun x : ℝ ↦ x) (stdGaussian : Measure ℝ) := by
      rw [← stdGaussianQ_toProb 2 (by norm_num)]
      exact (stdGaussianQ 2 (by norm_num)).integrable_id
    have hγid : ∫ x : ℝ, x ∂(stdGaussian : Measure ℝ) = 0 := by
      rw [← stdGaussianQ_toProb 2 (by norm_num)]
      exact (stdGaussianQ 2 (by norm_num)).integral_id
    have ha := integrable_atomMeasure R (fun x : ℝ ↦ x)
    rw [tailEscapeMeasure, integral_add_measure (hγ.smul_measure ENNReal.ofReal_ne_top)
      (ha.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hα1), ENNReal.toReal_ofReal hα0, hγid,
      integral_atomMeasure hR]
    simp
  integral_sq := by
    rw [toMeasure_tailEscapeProb]
    have hγ : Integrable (fun x : ℝ ↦ x ^ 2) (stdGaussian : Measure ℝ) := by
      rw [← stdGaussianQ_toProb 2 (by norm_num)]
      exact (stdGaussianQ 2 (by norm_num)).integrable_sq
    have hγsq : ∫ x : ℝ, x ^ 2 ∂(stdGaussian : Measure ℝ) = 1 := by
      rw [← stdGaussianQ_toProb 2 (by norm_num)]
      exact (stdGaussianQ 2 (by norm_num)).integral_sq
    have ha := integrable_atomMeasure R (fun x : ℝ ↦ x ^ 2)
    rw [tailEscapeMeasure, integral_add_measure (hγ.smul_measure ENNReal.ofReal_ne_top)
      (ha.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hα1), ENNReal.toReal_ofReal hα0, hγsq,
      integral_atomMeasure hR]
    have hR0 : R ≠ 0 := by linarith
    simp only [smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      even_two, Even.neg_pow, zero_add]
    field_simp [hR0]; ring

/-- Underlying probability measure of `tailEscapeQTwo`. -/
@[simp]
theorem toProb_tailEscapeQTwo (α R : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hR : 1 ≤ R) :
    (tailEscapeQTwo α R hα0 hα1 hR).toProb = tailEscapeProb α R hα0 hα1 hR := by
  rw [tailEscapeQTwo]

private lemma charFun_tailEscapeMeasure {α R : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hR : 1 ≤ R)
    (ξ : ℝ) :
    charFun (tailEscapeMeasure α R) ξ =
      ((1 - α : ℝ) : ℂ) * charFun (stdGaussian : Measure ℝ) ξ +
        (α : ℂ) * charFun (atomMeasure R) ξ := by
  have hexp_int : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      Integrable (fun x : ℝ ↦ Complex.exp ((ξ : ℂ) * x * Complex.I)) μ := fun μ _ ↦
    Integrable.of_bound (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        rw [show (ξ : ℂ) * x * Complex.I = ((ξ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
  have := isProbabilityMeasure_atomMeasure hR
  rw [charFun_apply_real, tailEscapeMeasure,
    integral_add_measure ((hexp_int _).smul_measure ENNReal.ofReal_ne_top)
      ((hexp_int _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hα1), ENNReal.toReal_ofReal hα0,
    ← charFun_apply_real, ← charFun_apply_real]
  simp only [Complex.real_smul]

/-- Uniform Lyapunov upper bound `V(tailEscapeQTwo α R) ≤ α / 2` for all `α ∈ [0, 1]` and
`R ≥ 1`. -/
theorem lyapunovV_tailEscapeQTwo_le {α R : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hR : 1 ≤ R) :
    lyapunovV (tailEscapeQTwo α R hα0 hα1 hR) ≤ α / 2 := by
  rw [lyapunovV_def, toProb_tailEscapeQTwo, toMeasure_tailEscapeProb]
  refine fourierDist_le_of_forall (by positivity) fun ξ hξ ↦ ?_
  have hchar :
      charFun (tailEscapeMeasure α R) ξ - charFun (stdGaussian : Measure ℝ) ξ =
      (α : ℂ) * (((1 - Real.exp (-ξ ^ 2 / 2)) - (1 - Real.cos (R * ξ)) / R ^ 2 : ℝ) : ℂ) := by
    rw [charFun_tailEscapeMeasure hα0 hα1 hR, charFun_atomMeasure hR, charFun_stdGaussian]
    have hcoe : (-(ξ : ℂ) ^ 2 / 2) = ((-ξ ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcoe, ← Complex.ofReal_exp]; push_cast; ring
  have hA1 : 0 ≤ 1 - Real.exp (-ξ ^ 2 / 2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ]))
  have hA2 : 1 - Real.exp (-ξ ^ 2 / 2) ≤ ξ ^ 2 / 2 := by
    have h := Real.add_one_le_exp (-ξ ^ 2 / 2); linarith
  have hB1 : 0 ≤ (1 - Real.cos (R * ξ)) / R ^ 2 :=
    div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg R)
  have hB2 : (1 - Real.cos (R * ξ)) / R ^ 2 ≤ ξ ^ 2 / 2 := by
    have hcos : 1 - Real.cos (R * ξ) ≤ (R * ξ) ^ 2 / 2 := by
      have h := Real.one_sub_sq_div_two_le_cos (x := R * ξ); linarith
    have hRpos : 0 < R ^ 2 := by nlinarith
    calc (1 - Real.cos (R * ξ)) / R ^ 2 ≤ ((R * ξ) ^ 2 / 2) / R ^ 2 := by gcongr
      _ = ξ ^ 2 / 2 := by field_simp [hRpos.ne']
  have habs := abs_sub_le_of_nonneg_of_le hA1 hA2 hB1 hB2
  rw [hchar, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hα0, Real.rpow_two, sq_abs]
  calc (α * |(1 - Real.exp (-ξ ^ 2 / 2)) - (1 - Real.cos (R * ξ)) / R ^ 2|) / ξ ^ 2
      ≤ (α * (ξ ^ 2 / 2)) / ξ ^ 2 := by gcongr
    _ = α / 2 := by have hξ2 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ; field_simp [hξ2]

/-- The limiting mixture `(1 - α) γ + α δ_0` (which has second moment `1 - α < 1`) as a
`ProbabilityMeasure ℝ`. -/
noncomputable def diracLimitProb (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal (1 - α) • (stdGaussian : Measure ℝ) + ENNReal.ofReal α • Measure.dirac 0, by
    refine ⟨?_⟩
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0, sub_add_cancel, ENNReal.ofReal_one]⟩

private lemma charFun_diracLimitProb {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ξ : ℝ) :
    charFun (diracLimitProb α hα0 hα1 : Measure ℝ) ξ =
      ((1 - α : ℝ) : ℂ) * charFun (stdGaussian : Measure ℝ) ξ + (α : ℂ) := by
  have hexp_int : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      Integrable (fun x : ℝ ↦ Complex.exp ((ξ : ℂ) * x * Complex.I)) μ := fun μ _ ↦
    Integrable.of_bound (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        rw [show (ξ : ℂ) * x * Complex.I = ((ξ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
  rw [charFun_apply_real]
  change ∫ x : ℝ, Complex.exp ((ξ : ℂ) * x * Complex.I)
      ∂(ENNReal.ofReal (1 - α) • (stdGaussian : Measure ℝ) +
        ENNReal.ofReal α • Measure.dirac 0) = _
  rw [integral_add_measure ((hexp_int _).smul_measure ENNReal.ofReal_ne_top)
      ((hexp_int _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hα1), ENNReal.toReal_ofReal hα0,
    ← charFun_apply_real, integral_dirac]
  simp [Complex.real_smul]

/-- As `R = n + 1 → ∞`, the tail-escaping family `tailEscapeProb α (n + 1)` converges weakly
to `(1 - α) γ + α δ_0`. -/
theorem tendsto_tailEscapeProb_atTop {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Tendsto (fun n : ℕ ↦ tailEscapeProb α ((n : ℝ) + 1) hα0 hα1 (by linarith))
      atTop (𝓝 (diracLimitProb α hα0 hα1)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro ξ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ ↦ α * (2 / ((n : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [div_eq_mul_inv, mul_assoc] using (tendsto_const_nhds (x := α * 2)).mul hpow
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
  have hR : 1 ≤ (n : ℝ) + 1 := by linarith
  rw [toMeasure_tailEscapeProb, charFun_tailEscapeMeasure hα0 hα1 hR,
    charFun_diracLimitProb hα0 hα1, charFun_atomMeasure hR]
  have hdiff : ((1 - α : ℝ) : ℂ) * charFun (stdGaussian : Measure ℝ) ξ +
      (α : ℂ) * ((1 - (1 - Real.cos (((n : ℝ) + 1) * ξ)) / ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) -
      (((1 - α : ℝ) : ℂ) * charFun (stdGaussian : Measure ℝ) ξ + (α : ℂ)) =
      (α : ℂ) * (-((1 - Real.cos (((n : ℝ) + 1) * ξ)) / ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hdiff, norm_mul, Complex.norm_real, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hα0, abs_div,
    abs_of_pos (by positivity : 0 < ((n : ℝ) + 1) ^ 2)]
  have hcos_bd : |1 - Real.cos (((n : ℝ) + 1) * ξ)| ≤ 2 := by
    have h1 := Real.neg_one_le_cos (((n : ℝ) + 1) * ξ)
    have h2 := Real.cos_le_one (((n : ℝ) + 1) * ξ)
    rw [abs_le]; constructor <;> linarith
  gcongr

/-- **Compiled-source erratum counterexample**: for every `ν ≠ γ` in `QSpace 2`, the sublevel
set `{μ : QSpace 2 | 0 ≤ lyapunovV μ ∧ lyapunovV μ ≤ lyapunovV ν}` is **not** compact in
`(QSpace 2, d_2)`. -/
theorem not_isCompact_lyapunovV_levelSet {ν : QSpace 2}
    (hν : ν ≠ stdGaussianQ 2 (by norm_num)) :
    ¬ IsCompact {μ : QSpace 2 | 0 ≤ lyapunovV μ ∧ lyapunovV μ ≤ lyapunovV ν} := by
  intro hcpt
  have hVpos : 0 < lyapunovV ν := lyapunovV_pos_of_ne hν
  let α : ℝ := min 1 (lyapunovV ν)
  have hα_pos : 0 < α := lt_min zero_lt_one hVpos
  have hα0 : 0 ≤ α := hα_pos.le
  have hα1 : α ≤ 1 := min_le_left _ _
  have hαV : α ≤ lyapunovV ν := min_le_right _ _
  let μs : ℕ → QSpace 2 := fun n ↦ tailEscapeQTwo α ((n : ℝ) + 1) hα0 hα1 (by linarith)
  have hmem : ∀ n : ℕ, μs n ∈ {μ : QSpace 2 | 0 ≤ lyapunovV μ ∧ lyapunovV μ ≤ lyapunovV ν} :=
    fun n ↦ ⟨lyapunovV_nonneg _, (lyapunovV_tailEscapeQTwo_le hα0 hα1 (by linarith)).trans
      (by linarith)⟩
  obtain ⟨μlim, _, φ, hφ_mono, hφ_lim⟩ := hcpt.tendsto_subseq hmem
  have hprob_lim1 : Tendsto (fun k : ℕ ↦ (μs (φ k)).toProb) atTop (𝓝 μlim.toProb) :=
    tendsto_iff_toProb.mp hφ_lim
  have hprob_lim2 :
      Tendsto (fun k : ℕ ↦ (μs (φ k)).toProb) atTop (𝓝 (diracLimitProb α hα0 hα1)) := by
    have hcomp := (tendsto_tailEscapeProb_atTop hα0 hα1).comp hφ_mono.tendsto_atTop
    simpa only [μs, Function.comp_def, toProb_tailEscapeQTwo] using hcomp
  have heq_prob : μlim.toProb = diracLimitProb α hα0 hα1 :=
    tendsto_nhds_unique hprob_lim1 hprob_lim2
  have hsq_lim : ∫ x : ℝ, x ^ 2 ∂(diracLimitProb α hα0 hα1 : Measure ℝ) = 1 - α := by
    have hγ : Integrable (fun x : ℝ ↦ x ^ 2) (stdGaussian : Measure ℝ) := by
      rw [← stdGaussianQ_toProb 2 (by norm_num)]
      exact (stdGaussianQ 2 (by norm_num)).integrable_sq
    have hγsq : ∫ x : ℝ, x ^ 2 ∂(stdGaussian : Measure ℝ) = 1 := by
      rw [← stdGaussianQ_toProb 2 (by norm_num)]
      exact (stdGaussianQ 2 (by norm_num)).integral_sq
    have hd : Integrable (fun x : ℝ ↦ x ^ 2) (Measure.dirac (0 : ℝ)) :=
      integrable_dirac (by simp)
    change ∫ x : ℝ, x ^ 2
        ∂(ENNReal.ofReal (1 - α) • (stdGaussian : Measure ℝ) +
          ENNReal.ofReal α • Measure.dirac 0) = 1 - α
    rw [integral_add_measure (hγ.smul_measure ENNReal.ofReal_ne_top)
        (hd.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hα1), ENNReal.toReal_ofReal hα0,
      hγsq, integral_dirac]
    simp
  have hcontra : (1 : ℝ) = 1 - α := by
    calc (1 : ℝ) = ∫ x : ℝ, x ^ 2 ∂(μlim.toProb : Measure ℝ) := μlim.integral_sq.symm
      _ = ∫ x : ℝ, x ^ 2 ∂(diracLimitProb α hα0 hα1 : Measure ℝ) := by rw [heq_prob]
      _ = 1 - α := hsq_lim
  linarith

/-! ### 4. Uniform Integrability, Precompactness of Orbits, and Repaired Dyadic `L^2` CLT -/

private lemma integrable_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_sq : Integrable (fun ω ↦ f ω ^ 2) P) : Integrable f P := by
  refine ((integrable_const (1 : ℝ)).add hf_sq).mono' hf_meas.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [abs_nonneg (f ω), sq_abs (f ω)]

private lemma integral_sub_integral_sq_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_sq : Integrable (fun x : ℝ ↦ f x ^ 2) μ) :
    Integrable (fun x : ℝ ↦ (f x - ∫ y : ℝ, f y ∂μ) ^ 2) μ ∧
      ∫ x : ℝ, (f x - ∫ y : ℝ, f y ∂μ) ^ 2 ∂μ ≤ ∫ x : ℝ, f x ^ 2 ∂μ := by
  let c : ℝ := ∫ y : ℝ, f y ∂μ
  have hf1 : Integrable f μ := integrable_of_integrable_sq hf_meas hf_sq
  have hint1 : Integrable (fun x : ℝ ↦ f x ^ 2 - 2 * c * f x) μ :=
    hf_sq.sub (hf1.const_mul (2 * c))
  have hrew : (fun x : ℝ ↦ (f x - c) ^ 2) = fun x : ℝ ↦ (f x ^ 2 - 2 * c * f x) + c ^ 2 := by
    ext x; ring
  refine ⟨by rw [hrew]; exact hint1.add (integrable_const _), ?_⟩
  rw [hrew, integral_add hint1 (integrable_const (c ^ 2)),
    integral_sub hf_sq (hf1.const_mul (2 * c)), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  change ∫ x : ℝ, f x ^ 2 ∂μ - 2 * c * c + c ^ 2 ≤ ∫ x : ℝ, f x ^ 2 ∂μ
  nlinarith [sq_nonneg c]

private lemma integral_finset_sum_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : ℕ → Ω → ℝ} (hind : iIndepFun w P) (hw_meas : ∀ k, Measurable (w k))
    (hw_sq : ∀ k, Integrable (fun ω ↦ w k ω ^ 2) P) (hw_zero : ∀ k, ∫ ω, w k ω ∂P = 0)
    (s : Finset ℕ) :
    Integrable (fun ω ↦ (∑ k ∈ s, w k ω) ^ 2) P ∧
      ∫ ω, (∑ k ∈ s, w k ω) ^ 2 ∂P = ∑ k ∈ s, ∫ ω, w k ω ^ 2 ∂P := by
  have := hind.isProbabilityMeasure
  have hw1 : ∀ k, Integrable (w k) P := fun k ↦ integrable_of_integrable_sq (hw_meas k) (hw_sq k)
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rcases ih with ⟨ih_int, ih_eq⟩
    have hS_meas : Measurable (fun ω ↦ ∑ k ∈ s, w k ω) :=
      Finset.measurable_sum s fun k _ ↦ hw_meas k
    have hS_int : Integrable (fun ω ↦ ∑ k ∈ s, w k ω) P :=
      integrable_finsetSum s fun k _ ↦ hw1 k
    have hS_zero : ∫ ω, (∑ k ∈ s, w k ω) ∂P = 0 :=
      (integral_finsetSum s fun k _ ↦ hw1 k).trans (by simp [hw_zero])
    have hS_ind' := hind.indepFun_finsetSum_of_notMem hw_meas hi
    have hS_ind : (fun ω ↦ ∑ k ∈ s, w k ω) ⟂ᵢ[P] w i := by
      convert hS_ind' using 1; ext ω; simp
    have hmul_int : Integrable (fun ω ↦ (∑ k ∈ s, w k ω) * w i ω) P :=
      IndepFun.integrable_mul hS_ind hS_int (hw1 i)
    have hmul_zero : ∫ ω, (∑ k ∈ s, w k ω) * w i ω ∂P = 0 := by
      rw [IndepFun.integral_fun_mul_eq_mul_integral hS_ind hS_meas.aestronglyMeasurable
        (hw_meas i).aestronglyMeasurable]
      simp [hS_zero, hw_zero i]
    have hrew : (fun ω ↦ (∑ k ∈ insert i s, w k ω) ^ 2) =
        fun ω ↦ ((∑ k ∈ s, w k ω) ^ 2 + 2 * ((∑ k ∈ s, w k ω) * w i ω)) + w i ω ^ 2 := by
      ext ω; rw [Finset.sum_insert hi]; ring
    rw [hrew]
    refine ⟨(ih_int.add (hmul_int.const_mul 2)).add (hw_sq i), ?_⟩
    have hadd1 := integral_add (ih_int.add (hmul_int.const_mul 2)) (hw_sq i)
    have hadd2 := integral_add ih_int (hmul_int.const_mul 2)
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2, integral_const_mul, hmul_zero, mul_zero, add_zero, ih_eq,
      Finset.sum_insert hi]
    ring

private lemma integral_finset_sum_pow_four_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : ℕ → Ω → ℝ} (hind : iIndepFun u P) (hu_meas : ∀ k, Measurable (u k))
    {B σ2 : ℝ} (hB : 0 ≤ B) (hσ2 : 0 ≤ σ2) (hu_bd : ∀ k ω, |u k ω| ≤ B)
    (hu_zero : ∀ k, ∫ ω, u k ω ∂P = 0) (hu_var : ∀ k, ∫ ω, u k ω ^ 2 ∂P ≤ σ2) (s : Finset ℕ) :
    ∫ ω, (∑ k ∈ s, u k ω) ^ 4 ∂P ≤
      (s.card : ℝ) * B ^ 4 + 3 * (s.card : ℝ) ^ 2 * σ2 ^ 2 := by
  have := hind.isProbabilityMeasure
  have hu_sq_int : ∀ k, Integrable (fun ω ↦ u k ω ^ 2) P := fun k ↦
    Integrable.of_bound ((hu_meas k).pow_const 2).aestronglyMeasurable (B ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu_bd k ω) 2)
  have hu1 : ∀ k, Integrable (u k) P := fun k ↦
    integrable_of_integrable_sq (hu_meas k) (hu_sq_int k)
  have hbd_int : ∀ (t : Finset ℕ) (p : ℕ),
      Integrable (fun ω ↦ (∑ k ∈ t, u k ω) ^ p) P := fun t p ↦ by
    refine Integrable.of_bound
      ((Finset.measurable_sum t fun k _ ↦ hu_meas k).pow_const p).aestronglyMeasurable
      (((t.card : ℝ) * B) ^ p) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ p
    calc |∑ k ∈ t, u k ω| ≤ ∑ k ∈ t, |u k ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ t, B := Finset.sum_le_sum fun k _ ↦ hu_bd k ω
      _ = (t.card : ℝ) * B := by simp
  have hbd_pow_int : ∀ (f : Ω → ℝ) (C : ℝ), Measurable f → (∀ ω, |f ω| ≤ C) →
      Integrable f P := fun f C hf hC ↦
    Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    let S : Ω → ℝ := fun ω ↦ ∑ k ∈ s, u k ω
    have hS_meas : Measurable S := Finset.measurable_sum s fun k _ ↦ hu_meas k
    have hS_bd : ∀ ω, |S ω| ≤ (s.card : ℝ) * B := fun ω ↦
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ hu_bd k ω).trans_eq (by simp))
    have hS_ind' := hind.indepFun_finsetSum_of_notMem hu_meas hi
    have hS_ind : S ⟂ᵢ[P] u i := by
      convert hS_ind' using 1; ext ω; simp [S]
    have hS_zero : ∫ ω, S ω ∂P = 0 :=
      (integral_finsetSum s fun k _ ↦ hu1 k).trans (by simp [hu_zero])
    have hS_sq_le : ∫ ω, S ω ^ 2 ∂P ≤ (s.card : ℝ) * σ2 := by
      rw [(integral_finset_sum_sq_eq hind hu_meas hu_sq_int hu_zero s).2]
      exact (Finset.sum_le_sum fun k _ ↦ hu_var k).trans_eq (by simp)
    have hS_sq_nonneg : 0 ≤ ∫ ω, S ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    have hui_sq_nonneg : 0 ≤ ∫ ω, u i ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    have h31 : ∫ ω, S ω ^ 3 * u i ω ∂P = 0 := by
      have hind31 : (fun ω ↦ S ω ^ 3) ⟂ᵢ[P] u i :=
        hS_ind.comp (measurable_id.pow_const 3) measurable_id
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind31
        (hS_meas.pow_const 3).aestronglyMeasurable (hu_meas i).aestronglyMeasurable,
        hu_zero i, mul_zero]
    have h13 : ∫ ω, S ω * u i ω ^ 3 ∂P = 0 := by
      have hind13 : S ⟂ᵢ[P] (fun ω ↦ u i ω ^ 3) :=
        hS_ind.comp measurable_id (measurable_id.pow_const 3)
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind13 hS_meas.aestronglyMeasurable
        ((hu_meas i).pow_const 3).aestronglyMeasurable, hS_zero, zero_mul]
    have h22 : ∫ ω, S ω ^ 2 * u i ω ^ 2 ∂P = (∫ ω, S ω ^ 2 ∂P) * ∫ ω, u i ω ^ 2 ∂P := by
      have hind22 : (fun ω ↦ S ω ^ 2) ⟂ᵢ[P] (fun ω ↦ u i ω ^ 2) :=
        hS_ind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
      exact IndepFun.integral_fun_mul_eq_mul_integral hind22
        (hS_meas.pow_const 2).aestronglyMeasurable ((hu_meas i).pow_const 2).aestronglyMeasurable
    have hint31 : Integrable (fun ω ↦ S ω ^ 3 * u i ω) P :=
      hbd_pow_int _ (((s.card : ℝ) * B) ^ 3 * B) ((hS_meas.pow_const 3).mul (hu_meas i))
        fun ω ↦ by
          rw [abs_mul, abs_pow]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hS_bd ω) 3) (hu_bd i ω)
            (abs_nonneg _) (by positivity)
    have hint22 : Integrable (fun ω ↦ S ω ^ 2 * u i ω ^ 2) P :=
      hbd_pow_int _ (((s.card : ℝ) * B) ^ 2 * B ^ 2)
        ((hS_meas.pow_const 2).mul ((hu_meas i).pow_const 2)) fun ω ↦ by
          rw [abs_mul, abs_pow, abs_pow]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hS_bd ω) 2)
            (pow_le_pow_left₀ (abs_nonneg _) (hu_bd i ω) 2) (by positivity) (by positivity)
    have hint13 : Integrable (fun ω ↦ S ω * u i ω ^ 3) P :=
      hbd_pow_int _ (((s.card : ℝ) * B) * B ^ 3) (hS_meas.mul ((hu_meas i).pow_const 3))
        fun ω ↦ by
          rw [abs_mul, abs_pow]
          exact mul_le_mul (hS_bd ω) (pow_le_pow_left₀ (abs_nonneg _) (hu_bd i ω) 3)
            (by positivity) (by positivity)
    have hint04 : Integrable (fun ω ↦ u i ω ^ 4) P :=
      hbd_pow_int _ (B ^ 4) ((hu_meas i).pow_const 4) fun ω ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_bd i ω) 4
    have hui4_le : ∫ ω, u i ω ^ 4 ∂P ≤ B ^ 4 := by
      calc ∫ ω, u i ω ^ 4 ∂P ≤ ∫ _ : Ω, B ^ 4 ∂P := by
            refine integral_mono hint04 (integrable_const _) fun ω ↦ ?_
            have hpow : |u i ω| ^ 4 ≤ B ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (hu_bd i ω) 4
            have h4 : u i ω ^ 4 = |u i ω| ^ 4 := by
              rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
            linarith
        _ = B ^ 4 := by simp
    have hrew : (fun ω ↦ (∑ k ∈ insert i s, u k ω) ^ 4) =
        fun ω ↦ ((S ω ^ 4 + 4 * (S ω ^ 3 * u i ω)) + 6 * (S ω ^ 2 * u i ω ^ 2)) +
          (4 * (S ω * u i ω ^ 3) + u i ω ^ 4) := by
      ext ω; simp only [S]; rw [Finset.sum_insert hi]; ring
    have ha1 := integral_add (((hbd_int s 4).add (hint31.const_mul 4)).add (hint22.const_mul 6))
      ((hint13.const_mul 4).add hint04)
    have ha2 := integral_add ((hbd_int s 4).add (hint31.const_mul 4)) (hint22.const_mul 6)
    have ha3 := integral_add (hbd_int s 4) (hint31.const_mul 4)
    have ha4 := integral_add (hint13.const_mul 4) hint04
    dsimp only [Pi.add_apply] at ha1 ha2 ha3 ha4
    rw [hrew, ha1, ha2, ha3, ha4, integral_const_mul, integral_const_mul, integral_const_mul,
      h31, h22, h13]
    have h6 : 6 * ((∫ ω, S ω ^ 2 ∂P) * ∫ ω, u i ω ^ 2 ∂P) ≤
        6 * ((s.card : ℝ) * σ2 * σ2) := by gcongr; exact hu_var i
    rw [Finset.card_insert_of_notMem hi, Nat.cast_succ]
    nlinarith [sq_nonneg σ2]

/-- **Uniform integrability of second moments along renormalization orbits**: for every
`ν ∈ QSpace 2`, the tails `∫_{R ≤ x^2} x^2 d(T^n ν)` vanish uniformly in `n` as `R → ∞`. -/
theorem isUniformlyIntegrable_sq_renormQTwo_iterate (ν : QSpace 2) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ,
      ∫ x in {x : ℝ | R ≤ x ^ 2}, x ^ 2 ∂((renormQTwo^[n] ν).toProb : Measure ℝ) ≤ ε := by
  intro ε hε
  obtain ⟨M₀, _, hM₀_tail⟩ := exists_tail_sq_integral_lt ν (show (0 : ℝ) < ε / 16 by positivity)
  let M : ℝ := max M₀ 1
  have hM_one : 1 ≤ M := le_max_right _ _
  let A : Set ℝ := Set.Icc (-M) M
  have hA_meas : MeasurableSet A := measurableSet_Icc
  let fu : ℝ → ℝ := A.indicator id
  let fv : ℝ → ℝ := Aᶜ.indicator id
  have hfu_meas : Measurable fu := measurable_id.indicator hA_meas
  have hfv_meas : Measurable fv := measurable_id.indicator hA_meas.compl
  have hfu_bd : ∀ x : ℝ, |fu x| ≤ M := fun x ↦ by
    by_cases hx : x ∈ A
    · dsimp only [fu]; rw [indicator_of_mem hx, id_eq, abs_le]; exact hx
    · simp [fu, hx, show 0 ≤ M by linarith]
  have hfu_int : Integrable fu (ν.toProb : Measure ℝ) :=
    Integrable.of_bound hfu_meas.aestronglyMeasurable M
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hfu_bd x)
  have hfv_int : Integrable fv (ν.toProb : Measure ℝ) := ν.integrable_id.indicator hA_meas.compl
  let cu : ℝ := ∫ x : ℝ, fu x ∂(ν.toProb : Measure ℝ)
  let cv : ℝ := ∫ x : ℝ, fv x ∂(ν.toProb : Measure ℝ)
  have hcu_bd : |cu| ≤ M := by
    calc |cu| = ‖∫ x : ℝ, fu x ∂(ν.toProb : Measure ℝ)‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∫ _ : ℝ, M ∂(ν.toProb : Measure ℝ) :=
          norm_integral_le_of_norm_le (integrable_const M)
            (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hfu_bd x)
      _ = M := by simp
  have hcu_cv : cu + cv = 0 := by
    rw [← integral_add hfu_int hfv_int]
    have hsum : (fun x : ℝ ↦ fu x + fv x) = fun x : ℝ ↦ x := by
      ext x; by_cases hx : x ∈ A <;> simp [fu, fv, hx]
    rw [hsum, ν.integral_id]
  have hfu_sq_raw : Integrable (fun x : ℝ ↦ fu x ^ 2) (ν.toProb : Measure ℝ) :=
    ν.integrable_sq.mono' (hfu_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ A <;> simp [fu, hx, sq_nonneg])
  have hfv_sq_raw : Integrable (fun x : ℝ ↦ fv x ^ 2) (ν.toProb : Measure ℝ) :=
    ν.integrable_sq.mono' (hfv_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ A <;> simp [fv, hx, sq_nonneg])
  have hfu_var_raw : ∫ x : ℝ, fu x ^ 2 ∂(ν.toProb : Measure ℝ) ≤ 1 := by
    calc ∫ x : ℝ, fu x ^ 2 ∂(ν.toProb : Measure ℝ) ≤ ∫ x : ℝ, x ^ 2 ∂(ν.toProb : Measure ℝ) := by
          refine integral_mono hfu_sq_raw ν.integrable_sq fun x ↦ ?_
          by_cases hx : x ∈ A <;> simp [fu, hx, sq_nonneg]
      _ = 1 := ν.integral_sq
  have hfv_var_raw : ∫ x : ℝ, fv x ^ 2 ∂(ν.toProb : Measure ℝ) ≤ ε / 16 := by
    have hset : Aᶜ ⊆ {x : ℝ | M₀ ≤ x ^ 2} := fun x hx ↦ by
      have hgt : M < |x| := by by_contra hle; exact hx (abs_le.mp (le_of_not_gt hle))
      have hxM₀ : M₀ < |x| := (le_max_left M₀ 1).trans_lt hgt
      have hx1 : 1 < |x| := hM_one.trans_lt hgt
      exact hxM₀.le.trans (by nlinarith [sq_abs x])
    have hind_fn : (fun x : ℝ ↦ fv x ^ 2) = Aᶜ.indicator (fun y : ℝ ↦ y ^ 2) := by
      ext x; by_cases hx : x ∈ A <;> simp [fv, hx]
    rw [hind_fn, integral_indicator hA_meas.compl]
    exact (setIntegral_mono_set ν.integrable_sq.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hset)).trans hM₀_tail.le
  obtain ⟨_, hfu_sq_le⟩ := integral_sub_integral_sq_le hfu_meas hfu_sq_raw
  obtain ⟨hfv_sq_int, hfv_sq_le⟩ := integral_sub_integral_sq_le hfv_meas hfv_sq_raw
  replace hfu_sq_le : ∫ x : ℝ, (fu x - cu) ^ 2 ∂(ν.toProb : Measure ℝ) ≤ 1 :=
    hfu_sq_le.trans hfu_var_raw
  replace hfv_sq_le : ∫ x : ℝ, (fv x - cv) ^ 2 ∂(ν.toProb : Measure ℝ) ≤ ε / 16 :=
    hfv_sq_le.trans hfv_var_raw
  let CM : ℝ := (2 * M) ^ 4 + 3
  have hCM_pos : 0 < CM := by positivity
  let t : ℝ := ε / (4 * CM)
  have ht_pos : 0 < t := by positivity
  let R : ℝ := 4 / (t * ε)
  have hR_pos : 0 < R := by positivity
  refine ⟨R, hR_pos.le, fun n ↦ ?_⟩
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ (ν.toProb : Measure ℝ))
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ measurable_pi_apply k
  have hX_law : ∀ k, HasLaw (X k) (ν.toProb : Measure ℝ) P := fun k ↦
    ⟨(hX_meas k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  let u : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ fu (X k ω) - cu
  let v : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ fv (X k ω) - cv
  have hu_meas : ∀ k, Measurable (u k) := fun k ↦ (hfu_meas.comp (hX_meas k)).sub_const cu
  have hv_meas : ∀ k, Measurable (v k) := fun k ↦ (hfv_meas.comp (hX_meas k)).sub_const cv
  have hu_ind : iIndepFun u P := hindep.comp (fun _ x ↦ fu x - cu) fun _ ↦ hfu_meas.sub_const cu
  have hv_ind : iIndepFun v P := hindep.comp (fun _ x ↦ fv x - cv) fun _ ↦ hfv_meas.sub_const cv
  have hu_bd : ∀ k ω, |u k ω| ≤ 2 * M := fun k ω ↦ by
    calc |fu (X k ω) - cu| ≤ |fu (X k ω)| + |cu| := abs_sub _ _
      _ ≤ M + M := add_le_add (hfu_bd _) hcu_bd
      _ = 2 * M := by ring
  have hu_zero : ∀ k, ∫ ω, u k ω ∂P = 0 := fun k ↦ by
    change ∫ ω, ((fun x ↦ fu x - cu) ∘ X k) ω ∂P = 0
    rw [(hX_law k).integral_comp (hfu_meas.sub_const cu).aestronglyMeasurable,
      integral_sub hfu_int (integrable_const cu), integral_const, probReal_univ, one_smul]
    simp [cu]
  have hv_zero : ∀ k, ∫ ω, v k ω ∂P = 0 := fun k ↦ by
    change ∫ ω, ((fun x ↦ fv x - cv) ∘ X k) ω ∂P = 0
    rw [(hX_law k).integral_comp (hfv_meas.sub_const cv).aestronglyMeasurable,
      integral_sub hfv_int (integrable_const cv), integral_const, probReal_univ, one_smul]
    simp [cv]
  have hu_var : ∀ k, ∫ ω, u k ω ^ 2 ∂P ≤ 1 := fun k ↦ by
    change ∫ ω, ((fun x ↦ (fu x - cu) ^ 2) ∘ X k) ω ∂P ≤ 1
    rw [(hX_law k).integral_comp ((hfu_meas.sub_const cu).pow_const 2).aestronglyMeasurable]
    exact hfu_sq_le
  have hv_sq_int : ∀ k, Integrable (fun ω ↦ v k ω ^ 2) P := fun k ↦ by
    change Integrable ((fun x ↦ (fv x - cv) ^ 2) ∘ X k) P
    exact (hX_law k).integrable_comp hfv_sq_int
  have hv_var : ∀ k, ∫ ω, v k ω ^ 2 ∂P ≤ ε / 16 := fun k ↦ by
    change ∫ ω, ((fun x ↦ (fv x - cv) ^ 2) ∘ X k) ω ∂P ≤ ε / 16
    rw [(hX_law k).integral_comp ((hfv_meas.sub_const cv).pow_const 2).aestronglyMeasurable]
    exact hfv_sq_le
  let S : (ℕ → ℝ) → ℝ := fun ω ↦ (2 ^ n : ℝ).sqrt⁻¹ * ∑ k ∈ Finset.range (2 ^ n), X k ω
  let U : (ℕ → ℝ) → ℝ := fun ω ↦ (2 ^ n : ℝ).sqrt⁻¹ * ∑ k ∈ Finset.range (2 ^ n), u k ω
  let V : (ℕ → ℝ) → ℝ := fun ω ↦ (2 ^ n : ℝ).sqrt⁻¹ * ∑ k ∈ Finset.range (2 ^ n), v k ω
  have hS_law : HasLaw S (renormMeasure^[n] (ν.toProb : Measure ℝ)) P :=
    iIndepFun.hasLaw_dyadic_sum_renorm hindep hX_law n
  have hS_eq : ∀ ω, S ω = U ω + V ω := fun ω ↦ by
    simp only [S, U, V, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have huv : fu (X k ω) + fv (X k ω) = X k ω := by by_cases hx : X k ω ∈ A <;> simp [fu, fv, hx]
    linarith [huv, hcu_cv]
  have hpow4_bd : ∫ ω, U ω ^ 4 ∂P ≤ CM := by
    have h4sum := integral_finset_sum_pow_four_le hu_ind hu_meas (by positivity : 0 ≤ 2 * M)
      zero_le_one hu_bd hu_zero hu_var (Finset.range (2 ^ n))
    have hU4_eq : (fun ω ↦ U ω ^ 4) =
        fun ω ↦ ((2 ^ n : ℝ)⁻¹) ^ 2 * (∑ k ∈ Finset.range (2 ^ n), u k ω) ^ 4 := by
      ext ω; simp only [U]
      rw [mul_pow, show ((2 ^ n : ℝ).sqrt⁻¹) ^ 4 = (((2 ^ n : ℝ).sqrt⁻¹) ^ 2) ^ 2 by ring,
        inv_pow, Real.sq_sqrt (by positivity)]
    rw [hU4_eq, integral_const_mul]
    simp only [Finset.card_range, Nat.cast_pow, Nat.cast_ofNat] at h4sum
    have hinv_le : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    calc (((2 : ℝ) ^ n)⁻¹) ^ 2 * ∫ ω, (∑ k ∈ Finset.range (2 ^ n), u k ω) ^ 4 ∂P
        ≤ (((2 : ℝ) ^ n)⁻¹) ^ 2 *
            ((2 : ℝ) ^ n * (2 * M) ^ 4 + 3 * ((2 : ℝ) ^ n) ^ 2 * 1 ^ 2) := by gcongr
      _ = ((2 : ℝ) ^ n)⁻¹ * (2 * M) ^ 4 + 3 := by
          have h2n0 : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [h2n0]
      _ ≤ 1 * (2 * M) ^ 4 + 3 := by gcongr
      _ = CM := by simp [CM]
  have hV2_bd : ∫ ω, V ω ^ 2 ∂P ≤ ε / 16 := by
    have h2sum := integral_finset_sum_sq_eq hv_ind hv_meas hv_sq_int hv_zero (Finset.range (2 ^ n))
    have hV2_eq : (fun ω ↦ V ω ^ 2) =
        fun ω ↦ (2 ^ n : ℝ)⁻¹ * (∑ k ∈ Finset.range (2 ^ n), v k ω) ^ 2 := by
      ext ω; simp only [V]; rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    rw [hV2_eq, integral_const_mul, h2sum.2]
    have hsum_le : ∑ k ∈ Finset.range (2 ^ n), ∫ ω, v k ω ^ 2 ∂P ≤ (2 ^ n : ℝ) * (ε / 16) :=
      (Finset.sum_le_sum fun k _ ↦ hv_var k).trans_eq (by simp)
    have h2n0 : (2 : ℝ) ^ n ≠ 0 := by positivity
    calc (2 ^ n : ℝ)⁻¹ * ∑ k ∈ Finset.range (2 ^ n), ∫ ω, v k ω ^ 2 ∂P
        ≤ (2 ^ n : ℝ)⁻¹ * ((2 ^ n : ℝ) * (ε / 16)) := by gcongr
      _ = ε / 16 := by field_simp [h2n0]
  have hS_law' : HasLaw S ((renormQTwo^[n] ν).toProb : Measure ℝ) P := by
    rwa [← toMeasure_renormProb_iterate, ← toProb_renormQTwo_iterate] at hS_law
  have hS_sq_int : Integrable (fun ω ↦ S ω ^ 2) P :=
    hS_law'.integrable_comp (renormQTwo^[n] ν).integrable_sq
  have hS_sq_eq1 : ∫ ω, S ω ^ 2 ∂P = 1 := by
    change ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ S) ω ∂P = 1
    rw [hS_law'.integral_comp (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _),
      (renormQTwo^[n] ν).integral_sq]
  have hmarkov : P.real {ω | R ≤ S ω ^ 2} ≤ 1 / R := by
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg (S ω))
      hS_sq_int R
    rw [hS_sq_eq1] at hm
    rwa [le_div_iff₀' hR_pos]
  let E : Set (ℕ → ℝ) := {ω | R ≤ S ω ^ 2}
  have hS_meas : Measurable S :=
    measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ hX_meas k)
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const (hS_meas.pow_const 2)
  have hU_meas : Measurable U :=
    measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ hu_meas k)
  have hU4_int : Integrable (fun ω ↦ U ω ^ 4) P := by
    refine Integrable.of_bound (hU_meas.pow_const 4).aestronglyMeasurable
      ((((2 ^ n : ℝ) * (2 * M)) ^ 4)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), show U ω ^ 4 = |U ω| ^ 4 from by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
    calc |U ω| = |(2 ^ n : ℝ).sqrt⁻¹| * |∑ k ∈ Finset.range (2 ^ n), u k ω| := abs_mul _ _
      _ ≤ 1 * ((2 ^ n : ℝ) * (2 * M)) := by
          refine mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one
          · rw [abs_of_pos (by positivity), inv_le_one_iff₀]
            right; exact Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_two_pow)
          · exact (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun k _ ↦ hu_bd k ω).trans_eq (by simp))
      _ = (2 ^ n : ℝ) * (2 * M) := one_mul _
  have hV2_int : Integrable (fun ω ↦ V ω ^ 2) P := by
    have hV2_eq : (fun ω ↦ V ω ^ 2) =
        fun ω ↦ (2 ^ n : ℝ)⁻¹ * (∑ k ∈ Finset.range (2 ^ n), v k ω) ^ 2 := by
      ext ω; simp only [V]; rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    rw [hV2_eq]
    exact (integral_finset_sum_sq_eq hv_ind hv_meas hv_sq_int hv_zero
      (Finset.range (2 ^ n))).1.const_mul _
  have hU2_int : Integrable (fun ω ↦ U ω ^ 2) P := by
    refine ((integrable_const (1 : ℝ)).add hU4_int).mono'
      (hU_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (U ω ^ 2 - 1)]
  have h1E_int : Integrable (E.indicator (fun _ : ℕ → ℝ ↦ (1 : ℝ))) P :=
    (integrable_const 1).indicator hE_meas
  have hU2E_int : Integrable (E.indicator (fun ω ↦ U ω ^ 2)) P := hU2_int.indicator hE_meas
  have hyoung : ∫ ω in E, U ω ^ 2 ∂P ≤ t * ∫ ω, U ω ^ 4 ∂P + (1 / (4 * t)) * P.real E := by
    rw [← integral_indicator hE_meas]
    have hrhs_int : Integrable
        (fun ω ↦ t * U ω ^ 4 + (1 / (4 * t)) * E.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      (hU4_int.const_mul t).add (h1E_int.const_mul _)
    refine (integral_mono hU2E_int hrhs_int fun ω ↦ ?_).trans_eq ?_
    · by_cases hω : ω ∈ E
      · simp only [hω, indicator_of_mem, mul_one]
        have hsq : 0 ≤ (t * U ω ^ 2 - 1 / 2) ^ 2 := sq_nonneg _
        have hdiv : 4 * t * (U ω ^ 2) ≤ 4 * t * (t * U ω ^ 4 + 1 / (4 * t)) := by
          have h1 : 1 / (4 * t) * (4 * t) = 1 := by field_simp [ht_pos.ne']
          nlinarith
        exact le_of_mul_le_mul_left hdiv (by positivity)
      · simp only [hω, not_false_eq_true, indicator_of_notMem, mul_zero, add_zero]; positivity
    · rw [integral_add (hU4_int.const_mul t) (h1E_int.const_mul _), integral_const_mul,
        integral_const_mul, show (fun _ : ℕ → ℝ ↦ (1 : ℝ)) = 1 from rfl,
        integral_indicator_one hE_meas]
  have htail_P : ∫ ω in E, S ω ^ 2 ∂P ≤ ε := by
    have hrhs2_int : Integrable
        (fun ω ↦ 2 * E.indicator (fun ω ↦ U ω ^ 2) ω + 2 * V ω ^ 2) P :=
      (hU2E_int.const_mul 2).add (hV2_int.const_mul 2)
    have hS_ind_int : Integrable (E.indicator (fun ω ↦ S ω ^ 2)) P := hS_sq_int.indicator hE_meas
    rw [← integral_indicator hE_meas]
    refine (integral_mono hS_ind_int hrhs2_int fun ω ↦ ?_).trans ?_
    · by_cases hω : ω ∈ E
      · simp only [hω, indicator_of_mem, hS_eq ω]; nlinarith [sq_nonneg (U ω - V ω)]
      · simp only [hω, not_false_eq_true, indicator_of_notMem, mul_zero, zero_add]; positivity
    · rw [integral_add (hU2E_int.const_mul 2) (hV2_int.const_mul 2), integral_const_mul,
        integral_const_mul, integral_indicator hE_meas]
      have htU : t * ∫ ω, U ω ^ 4 ∂P ≤ ε / 4 := by
        calc t * ∫ ω, U ω ^ 4 ∂P ≤ t * CM := by gcongr
          _ = ε / 4 := by simp only [t]; field_simp [hCM_pos.ne']
      have hPE : (1 / (4 * t)) * P.real E ≤ ε / 16 := by
        calc (1 / (4 * t)) * P.real E ≤ (1 / (4 * t)) * (1 / R) := by gcongr
          _ = ε / 16 := by simp only [R]; field_simp [ht_pos.ne', hε.ne']; ring
      linarith
  have hmap_tail :
      ∫ x in {x : ℝ | R ≤ x ^ 2}, x ^ 2 ∂((renormQTwo^[n] ν).toProb : Measure ℝ) =
        ∫ ω in E, S ω ^ 2 ∂P := by
    have hset_meas : MeasurableSet {x : ℝ | R ≤ x ^ 2} :=
      measurableSet_le measurable_const (by fun_prop)
    rw [toProb_renormQTwo_iterate, toMeasure_renormProb_iterate, ← hS_law.map_eq,
      ← integral_indicator hset_meas, ← integral_indicator hE_meas,
      integral_map hS_law.aemeasurable ((by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2)).indicator
        hset_meas).aestronglyMeasurable]
    congr 1
  linarith

private lemma lintegral_toNNReal_eq_ofReal (ρ : Measure ℝ)
    (hρ : Integrable (fun x : ℝ ↦ x) ρ) :
    ∫⁻ x : ℝ, (x.toNNReal : ℝ≥0∞) ∂ρ = ENNReal.ofReal (∫ x : ℝ, max x 0 ∂ρ) := by
  have hint : Integrable (fun x : ℝ ↦ max x 0) ρ :=
    hρ.abs.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self x) (abs_nonneg x))
  have hfn : (fun x : ℝ ↦ (x.toNNReal : ℝ≥0∞)) = fun x : ℝ ↦ ENNReal.ofReal (max x 0) := by
    ext x; rw [ENNReal.ofReal_eq_coe_nnreal (le_max_right _ _)]; rfl
  rw [hfn]
  exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ le_max_right _ _)).symm

private lemma lintegral_neg_toNNReal_eq_ofReal (ρ : Measure ℝ)
    (hρ : Integrable (fun x : ℝ ↦ x) ρ) :
    ∫⁻ x : ℝ, ((-x).toNNReal : ℝ≥0∞) ∂ρ = ENNReal.ofReal (∫ x : ℝ, max (-x) 0 ∂ρ) := by
  have hint : Integrable (fun x : ℝ ↦ max (-x) 0) ρ :=
    hρ.abs.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by simpa [abs_neg] using le_abs_self (-x)) (abs_nonneg x))
  have hfn : (fun x : ℝ ↦ ((-x).toNNReal : ℝ≥0∞)) = fun x : ℝ ↦ ENNReal.ofReal (max (-x) 0) := by
    ext x; rw [ENNReal.ofReal_eq_coe_nnreal (le_max_right _ _)]; rfl
  rw [hfn]
  exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ le_max_right _ _)).symm

private lemma integral_id_eq_sub_pos_neg (ρ : Measure ℝ) (hρ : Integrable (fun x : ℝ ↦ x) ρ) :
    ∫ x : ℝ, x ∂ρ = ∫ x : ℝ, max x 0 ∂ρ - ∫ x : ℝ, max (-x) 0 ∂ρ := by
  have hpos : Integrable (fun x : ℝ ↦ max x 0) ρ :=
    hρ.abs.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self x) (abs_nonneg x))
  have hneg : Integrable (fun x : ℝ ↦ max (-x) 0) ρ :=
    hρ.abs.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by simpa [abs_neg] using le_abs_self (-x)) (abs_nonneg x))
  have hsub : (fun x : ℝ ↦ x) = (fun x : ℝ ↦ max x 0) - (fun x : ℝ ↦ max (-x) 0) := by
    ext x; simp only [Pi.sub_apply]
    by_cases hx : 0 ≤ x
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · have hx' : x ≤ 0 := le_of_not_ge hx
      simp [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx')]
  conv_lhs => rw [hsub]
  exact integral_sub hpos hneg

/-- **Precompactness of renormalization orbits in `QSpace 2`**: for every `ν : QSpace 2`, the
closure of the orbit `{renormQTwo^[n] ν | n : ℕ}` is compact in `(QSpace 2, d_2)`. -/
theorem isCompact_closure_renormQTwo_iterate (ν : QSpace 2) :
    IsCompact (closure (Set.range (fun n : ℕ ↦ renormQTwo^[n] ν))) := by
  let S_prob : Set (ProbabilityMeasure ℝ) :=
    Set.range (fun n : ℕ ↦ (renormQTwo^[n] ν).toProb)
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ S_prob} := by
    have hset_eq : {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ S_prob} =
        Set.range (fun n : ℕ ↦ ((renormQTwo^[n] ν).toProb : Measure ℝ)) := by
      ext m; simp [S_prob]
    rw [hset_eq]
    refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
    have hlim_zero : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (1 / r ^ 2)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      simpa [Function.comp_def, one_div] using
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
    have hsub : {x : ℝ | r < ‖x‖} ⊆ {x : ℝ | r ^ 2 ≤ x ^ 2} := fun x hx ↦ by
      rw [mem_ofPred_eq, Real.norm_eq_abs] at hx
      rw [mem_ofPred_eq, ← sq_abs x]; nlinarith [hr]
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x : ℝ ↦ sq_nonneg x)
      (renormQTwo^[n] ν).integrable_sq (r ^ 2)
    rw [(renormQTwo^[n] ν).integral_sq] at hm
    calc ((renormQTwo^[n] ν).toProb : Measure ℝ) {x : ℝ | r < ‖x‖}
        ≤ ((renormQTwo^[n] ν).toProb : Measure ℝ) {x : ℝ | r ^ 2 ≤ x ^ 2} := measure_mono hsub
      _ = ENNReal.ofReal
            (((renormQTwo^[n] ν).toProb : Measure ℝ).real {x : ℝ | r ^ 2 ≤ x ^ 2}) := by
          rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal (1 / r ^ 2) :=
          ENNReal.ofReal_le_ofReal ((le_div_iff₀' (sq_pos_of_pos hr)).mpr hm)
  have hK_cpt : IsCompact (closure S_prob) := isCompact_closure_of_isTightMeasureSet htight
  have hK_sub : closure S_prob ⊆ Set.range (QSpace.toProb : QSpace 2 → ProbabilityMeasure ℝ) := by
    intro μ hμ
    rw [mem_closure_iff_seq_limit] at hμ
    obtain ⟨μs, hμs_mem, hμs_lim⟩ := hμ
    choose idx hidx using fun k ↦ hμs_mem k
    have hweak : Tendsto (fun k ↦ (renormQTwo^[idx k] ν).toProb) atTop (𝓝 μ) := by
      simpa only [hidx] using hμs_lim
    have hweak_fin : Tendsto (fun k ↦ (renormQTwo^[idx k] ν).toProb.toFiniteMeasure) atTop
        (𝓝 μ.toFiniteMeasure) :=
      (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto μ).comp hweak
    let g2 : ℝ → ℝ≥0 := fun x ↦ (x ^ 2).toNNReal
    have hg2_cont : Continuous g2 := by fun_prop
    have hg2_coe : ∀ x : ℝ, (g2 x : ℝ≥0∞) = ENNReal.ofReal (x ^ 2) := fun x ↦ by
      simp [g2, ENNReal.ofReal_eq_coe_nnreal (sq_nonneg x), Real.toNNReal_of_nonneg (sq_nonneg x)]
    have htail_g2 : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ k in atTop,
        ∫⁻ x in {x : ℝ | R ≤ g2 x}, g2 x ∂((renormQTwo^[idx k] ν).toProb : Measure ℝ) ≤ ε := by
      intro ε hε
      obtain ⟨δ, hδpos, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
      obtain ⟨R, hRnonneg, hRbd⟩ :=
        isUniformlyIntegrable_sq_renormQTwo_iterate ν (δ : ℝ) (by exact_mod_cast hδpos)
      refine ⟨R.toNNReal, Eventually.of_forall fun k ↦ ?_⟩
      have hset_eq : {x : ℝ | R.toNNReal ≤ g2 x} = {x : ℝ | R ≤ x ^ 2} := by
        ext x
        simp only [mem_ofPred_eq, g2, Real.toNNReal_le_toNNReal_iff (sq_nonneg x)]
      rw [hset_eq]
      have hcoe_eq : ∫⁻ x in {x : ℝ | R ≤ x ^ 2}, (g2 x : ℝ≥0∞)
            ∂((renormQTwo^[idx k] ν).toProb : Measure ℝ) =
          ENNReal.ofReal (∫ x in {x : ℝ | R ≤ x ^ 2}, x ^ 2
            ∂((renormQTwo^[idx k] ν).toProb : Measure ℝ)) := by
        simp_rw [hg2_coe]
        exact (ofReal_integral_eq_lintegral_ofReal
          (renormQTwo^[idx k] ν).integrable_sq.integrableOn
          (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
      rw [hcoe_eq]
      exact (ENNReal.ofReal_le_ofReal (hRbd (idx k))).trans (by
        simpa [ENNReal.ofReal_coe_nnreal] using hδε.le)
    have hlim_g2 := TauCeti.tendsto_lintegral_of_forall_exists_setLIntegral_le hg2_cont hweak_fin
      htail_g2
    have hconst_g2 : ∀ k : ℕ,
        ∫⁻ x : ℝ, (g2 x : ℝ≥0∞) ∂((renormQTwo^[idx k] ν).toProb : Measure ℝ) = 1 := fun k ↦ by
      simp_rw [hg2_coe]
      rw [← ofReal_integral_eq_lintegral_ofReal (renormQTwo^[idx k] ν).integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _), (renormQTwo^[idx k] ν).integral_sq, ENNReal.ofReal_one]
    have hlim_g2' : Tendsto (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop
        (𝓝 (∫⁻ x : ℝ, (g2 x : ℝ≥0∞) ∂(μ : Measure ℝ))) := by
      simpa only [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, hconst_g2]
        using hlim_g2
    have hlint_eq1 : ∫⁻ x : ℝ, (g2 x : ℝ≥0∞) ∂(μ : Measure ℝ) = 1 :=
      tendsto_nhds_unique hlim_g2' tendsto_const_nhds
    have hμ_sq_int : Integrable (fun x : ℝ ↦ x ^ 2) (μ : Measure ℝ) := by
      refine ⟨(by fun_prop : Continuous (fun x : ℝ ↦ x ^ 2)).aestronglyMeasurable, ?_⟩
      have hfin : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂(μ : Measure ℝ) = 1 := by
        simpa only [hg2_coe] using hlint_eq1
      have henorm : ∫⁻ x : ℝ, ‖x ^ 2‖ₑ ∂(μ : Measure ℝ) = 1 := by
        have habs : ∀ x : ℝ, |x ^ 2| = x ^ 2 := fun x ↦ abs_of_nonneg (sq_nonneg x)
        simp_rw [Real.eNorm_eq_ofReal_abs, habs]
        exact hfin
      rw [HasFiniteIntegral, henorm]
      exact ENNReal.one_lt_top
    have hμ_sq_eq1 : ∫ x : ℝ, x ^ 2 ∂(μ : Measure ℝ) = 1 := by
      have heq := ofReal_integral_eq_lintegral_ofReal hμ_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
      simp_rw [← hg2_coe, hlint_eq1] at heq
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _) zero_le_one).mp
        (heq.trans ENNReal.ofReal_one.symm)
    have hμ_id_int : Integrable (fun x : ℝ ↦ x) (μ : Measure ℝ) :=
      integrable_of_integrable_sq measurable_id hμ_sq_int
    let gpos : ℝ → ℝ≥0 := Real.toNNReal
    let gneg : ℝ → ℝ≥0 := fun x ↦ (-x).toNNReal
    have hgpos_cont : Continuous gpos := by fun_prop
    have hgneg_cont : Continuous gneg := by fun_prop
    have hpos_sq_bd : ∀ k : ℕ,
        ∫⁻ x : ℝ, (gpos x : ℝ≥0∞) ^ 2 ∂((renormQTwo^[idx k] ν).toProb : Measure ℝ) ≤
          (1 : ℝ≥0) := fun k ↦ by
      refine (lintegral_mono fun x ↦ ?_).trans_eq (hconst_g2 k)
      rw [← ENNReal.coe_pow]
      refine ENNReal.coe_le_coe.mpr ?_
      change x.toNNReal ^ 2 ≤ (x ^ 2).toNNReal
      by_cases hx : 0 ≤ x
      · rw [← Real.toNNReal_pow hx]
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge hx), zero_pow (by norm_num)]; exact zero_le
    have hneg_sq_bd : ∀ k : ℕ,
        ∫⁻ x : ℝ, (gneg x : ℝ≥0∞) ^ 2 ∂((renormQTwo^[idx k] ν).toProb : Measure ℝ) ≤
          (1 : ℝ≥0) := fun k ↦ by
      refine (lintegral_mono fun x ↦ ?_).trans_eq (hconst_g2 k)
      rw [← ENNReal.coe_pow]
      refine ENNReal.coe_le_coe.mpr ?_
      change (-x).toNNReal ^ 2 ≤ (x ^ 2).toNNReal
      by_cases hx : x ≤ 0
      · rw [← Real.toNNReal_pow (neg_nonneg.mpr hx), neg_sq]
      · rw [Real.toNNReal_of_nonpos (neg_nonpos.mpr (le_of_not_ge hx)), zero_pow (by norm_num)]
        exact zero_le
    have hlim_pos := TauCeti.tendsto_lintegral_of_sq_bound hgpos_cont hweak_fin
      (Eventually.of_forall hpos_sq_bd)
    have hlim_neg := TauCeti.tendsto_lintegral_of_sq_bound hgneg_cont hweak_fin
      (Eventually.of_forall hneg_sq_bd)
    have heq_pos_neg : ∀ k : ℕ,
        ∫⁻ x : ℝ, (gpos x : ℝ≥0∞) ∂((renormQTwo^[idx k] ν).toProb : Measure ℝ) =
          ∫⁻ x : ℝ, (gneg x : ℝ≥0∞) ∂((renormQTwo^[idx k] ν).toProb : Measure ℝ) := fun k ↦ by
      let hk := renormQTwo^[idx k] ν
      dsimp only [gpos, gneg]
      rw [lintegral_toNNReal_eq_ofReal _ hk.integrable_id,
        lintegral_neg_toNNReal_eq_ofReal _ hk.integrable_id]
      congr 1
      have hzero := integral_id_eq_sub_pos_neg (hk.toProb : Measure ℝ) hk.integrable_id
      rw [hk.integral_id] at hzero
      linarith
    have hlim_pos_eq_neg : ∫⁻ x : ℝ, (gpos x : ℝ≥0∞) ∂(μ : Measure ℝ) =
        ∫⁻ x : ℝ, (gneg x : ℝ≥0∞) ∂(μ : Measure ℝ) := by
      simp_rw [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] at hlim_pos hlim_neg
      simp_rw [heq_pos_neg] at hlim_pos
      exact tendsto_nhds_unique hlim_pos hlim_neg
    have hμ_id_eq0 : ∫ x : ℝ, x ∂(μ : Measure ℝ) = 0 := by
      dsimp only [gpos, gneg] at hlim_pos_eq_neg
      rw [lintegral_toNNReal_eq_ofReal _ hμ_id_int,
        lintegral_neg_toNNReal_eq_ofReal _ hμ_id_int] at hlim_pos_eq_neg
      have heq_real : ∫ x : ℝ, max x 0 ∂(μ : Measure ℝ) =
          ∫ x : ℝ, max (-x) 0 ∂(μ : Measure ℝ) :=
        (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ le_max_right _ _)
          (integral_nonneg fun _ ↦ le_max_right _ _)).mp hlim_pos_eq_neg
      rw [integral_id_eq_sub_pos_neg _ hμ_id_int, heq_real, sub_self]
    refine ⟨⟨μ, ?_, hμ_id_eq0, hμ_sq_eq1⟩, rfl⟩
    simpa only [Real.rpow_two, sq_abs] using hμ_sq_int
  have hpre_cpt :
      IsCompact ((QSpace.toProb : QSpace 2 → ProbabilityMeasure ℝ) ⁻¹' closure S_prob) :=
    (isInducing_toProb 2).isCompact_preimage' hK_cpt hK_sub
  have hsub_cl : closure (Set.range (fun n : ℕ ↦ renormQTwo^[n] ν)) ⊆
      (QSpace.toProb : QSpace 2 → ProbabilityMeasure ℝ) ⁻¹' closure S_prob := by
    refine closure_minimal ?_ (isClosed_closure.preimage (isInducing_toProb 2).continuous)
    rintro _ ⟨n, rfl⟩
    exact subset_closure ⟨n, rfl⟩
  exact hpre_cpt.of_isClosed_subset isClosed_closure hsub_cl

/-- Convergence of the Lyapunov value `V(T^n ν) → 0` for every `ν ∈ QSpace 2`. -/
theorem tendsto_lyapunovV_renormQTwo_iterate (ν : QSpace 2) :
    Tendsto (fun n : ℕ ↦ lyapunovV (renormQTwo^[n] ν)) atTop (𝓝 0) := by
  have hanti : Antitone (fun n : ℕ ↦ lyapunovV (renormQTwo^[n] ν)) :=
    antitone_nat_of_succ_le fun n ↦ by
      rw [Function.iterate_succ_apply']
      exact lyapunovV_renorm_le (renormQTwo^[n] ν)
  have hbdd : BddBelow (Set.range (fun n : ℕ ↦ lyapunovV (renormQTwo^[n] ν))) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact lyapunovV_nonneg _⟩
  let a : ℝ := ⨅ n : ℕ, lyapunovV (renormQTwo^[n] ν)
  have hlim_a : Tendsto (fun n : ℕ ↦ lyapunovV (renormQTwo^[n] ν)) atTop (𝓝 a) :=
    tendsto_atTop_ciInf hanti hbdd
  have hmem : ∀ n : ℕ,
      renormQTwo^[n] ν ∈ closure (Set.range (fun m : ℕ ↦ renormQTwo^[m] ν)) :=
    fun n ↦ subset_closure ⟨n, rfl⟩
  obtain ⟨μstar, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closure_renormQTwo_iterate ν).tendsto_subseq hmem
  have hV_star : lyapunovV μstar = a :=
    tendsto_nhds_unique ((continuous_lyapunovV.tendsto μstar).comp hφ_lim)
      (hlim_a.comp hφ_mono.tendsto_atTop)
  have hT_lim : Tendsto (fun k : ℕ ↦ renormQTwo^[φ k + 1] ν) atTop (𝓝 (renormQTwo μstar)) := by
    have hcomp : Tendsto (fun k : ℕ ↦ renormQTwo (renormQTwo^[φ k] ν)) atTop
        (𝓝 (renormQTwo μstar)) :=
      (continuous_renormQTwo.tendsto μstar).comp hφ_lim
    simpa only [← Function.iterate_succ_apply'] using hcomp
  have hVT_star : lyapunovV (renormQTwo μstar) = a :=
    tendsto_nhds_unique ((continuous_lyapunovV.tendsto (renormQTwo μstar)).comp hT_lim)
      (hlim_a.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop))
  have hμ_eq : μstar = stdGaussianQ 2 (by norm_num) := by
    by_contra hne
    have hlt := lyapunovV_renorm_lt hne
    linarith
  have ha0 : a = 0 := by
    rw [← hV_star, hμ_eq, lyapunovV_stdGaussian]
  rwa [← ha0]

/-- **Dyadic `L^2` Central Limit Theorem in `QSpace 2`**: for every `ν : QSpace 2`,
`renormQTwo^[n] ν` converges to `stdGaussianQ 2` in `(QSpace 2, d_2)` and hence weakly. -/
theorem tendsto_renormQTwo_iterate (ν : QSpace 2) :
    Tendsto (fun n : ℕ ↦ renormQTwo^[n] ν) atTop (𝓝 (stdGaussianQ 2 (by norm_num))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [← lyapunovV_eq_dist] using tendsto_lyapunovV_renormQTwo_iterate ν

/-- **Dyadic `L^2` Central Limit Theorem**: if `(X_k)` is an i.i.d. sequence with common law
`ν ∈ QSpace 2`, then `2^{-n/2} ∑_{k < 2^n} X_k` converges in distribution to any standard normal
random variable `Z`. -/
theorem iIndepFun.tendstoInDistribution_dyadic_sum_of_qSpaceTwo {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (ν : QSpace 2) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (ν.toProb : Measure ℝ) P)
    (hZ : HasLaw Z (stdGaussian : Measure ℝ) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (2 ^ n : ℝ).sqrt⁻¹ * ∑ k ∈ Finset.range (2 ^ n), X k ω)
      atTop Z (fun _ ↦ P) P' where
  forall_aemeasurable n :=
    (iIndepFun.hasLaw_dyadic_sum_renorm hindep hX n).aemeasurable
  aemeasurable_limit := hZ.aemeasurable
  tendsto := by
    have hlim : Tendsto (fun n : ℕ ↦ (renormQTwo^[n] ν).toProb) atTop (𝓝 stdGaussian) := by
      have h := tendsto_iff_toProb.mp (tendsto_renormQTwo_iterate ν)
      simpa only [stdGaussianQ_toProb] using h
    have hlaw_eq : (fun n : ℕ ↦
        (⟨P.map (fun ω ↦ (2 ^ n : ℝ).sqrt⁻¹ * ∑ k ∈ Finset.range (2 ^ n), X k ω),
          inferInstance⟩ : ProbabilityMeasure ℝ)) =
        fun n : ℕ ↦ (renormQTwo^[n] ν).toProb := by
      funext n
      have hmap : P.map (fun ω ↦ (2 ^ n : ℝ).sqrt⁻¹ * ∑ k ∈ Finset.range (2 ^ n), X k ω) =
          ((renormQTwo^[n] ν).toProb : Measure ℝ) := by
        rw [(iIndepFun.hasLaw_dyadic_sum_renorm hindep hX n).map_eq,
          ← toMeasure_renormProb_iterate, ← toProb_renormQTwo_iterate]
      exact ProbabilityMeasure.toMeasure_injective hmap
    have hZprob : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) = stdGaussian :=
      ProbabilityMeasure.toMeasure_injective hZ.map_eq
    rw [hlaw_eq, hZprob]
    exact hlim

end Papers.arxiv_2303_13905
