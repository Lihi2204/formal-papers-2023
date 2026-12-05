module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shital Saha and Suchandan Kayal,
"Copula-based extropy measures, properties and dependence in bivariate distributions",
arXiv:2311.08061 (v1), https://arxiv.org/abs/2311.08061.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2311.08061/README.md.
-/

public import Papers.arxiv_2311_08061.Defs
public import Papers.arxiv_2311_08061.SingularFamilies

import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Copula Extropy: Bounds, Closed Forms, Copula Entropy Inequality, and Monotone Transformations

This module formalizes the density-based copula extropy theory from Section 2 of Saha and Kayal
(`arXiv:2311.08061v1`), including sign parity and uniform-cube evaluation of multivariate copula
extropy, the universal lower bound `1 / 4 ≤ Copula.copulaExtropy C` for absolutely continuous
copulas, exact closed-form evaluations for the iterated Farlie--Gumbel--Morgenstern,
Farlie--Gumbel--Morgenstern, and Nelsen polynomial copula families, parameter non-monotonicity,
the copula entropy lower bound `(1 / 4) * (1 - Copula.copulaEntropy C) ≤ Copula.copulaExtropy C`
and nonpositivity `Copula.copulaEntropy C ≤ 0`, and invariance and reflected-density integral
representations under all four strict monotone/antitone coordinate transformation regimes.

## Main declarations

* `Papers.«arxiv-2311.08061».multivarCopulaExtropy_even_nonneg`,
  `Papers.«arxiv-2311.08061».multivarCopulaExtropy_odd_nonpos`,
  `Papers.«arxiv-2311.08061».multivarCopulaExtropy_uniform_unitCube`,
  `Papers.«arxiv-2311.08061».Copula.one_fourth_le_copulaExtropy`,
  `Papers.«arxiv-2311.08061».one_fourth_le_copulaExtropy`: even/odd dimensional sign parity and
  unit-cube evaluation of `multivarCopulaExtropy`, together with the universal `1 / 4` lower bound
  for square-integrable absolutely continuous copulas.
* `Papers.«arxiv-2311.08061».Copula.copulaExtropy_iteratedFgm`,
  `Papers.«arxiv-2311.08061».Copula.copulaExtropy_fgm`,
  `Papers.«arxiv-2311.08061».Copula.not_monotone_copulaExtropy_fgm`,
  `Papers.«arxiv-2311.08061».Copula.not_antitone_copulaExtropy_fgm`,
  `Papers.«arxiv-2311.08061».Copula.copulaExtropy_nelsenPoly`,
  `Papers.«arxiv-2311.08061».Copula.copulaExtropy_nelsenPoly_of_mem_Icc_zero`,
  `Papers.«arxiv-2311.08061».copulaExtropy_measure_nelsenPoly_one_eighth_ne`: closed-form copula
  extropy formulas, parameter non-monotonicity, and concrete `α = 1 / 8` discrepancy witness on
  `(0, 1)²`.
* `Papers.«arxiv-2311.08061».Copula.integrableOn_density_mul_log_of_sq`,
  `Papers.«arxiv-2311.08061».Copula.one_fourth_mul_one_sub_copulaEntropy_le_copulaExtropy`,
  `Papers.«arxiv-2311.08061».one_fourth_mul_one_sub_copulaEntropy_le_copulaExtropy`,
  `Papers.«arxiv-2311.08061».one_fourth_mul_one_sub_copulaEntropyFun_le_copulaExtropyFun`,
  `Papers.«arxiv-2311.08061».Copula.copulaEntropy_nonpos`,
  `Papers.«arxiv-2311.08061».Copula.copulaEntropy_nonpos_of_sq`: integrability of `c log c` from
  `L²` integrability of `c`, lower bound of copula extropy via copula entropy with equality at
  `ProbabilityTheory.Copula.indep`, and nonpositivity of copula entropy.
* `Papers.«arxiv-2311.08061».copulaExtropy_map_prodMap_of_strictMono`,
  `Papers.«arxiv-2311.08061».copulaExtropy_map_prodMap_of_strictAnti`,
  `Papers.«arxiv-2311.08061».copulaExtropy_map_prodMap_of_strictAnti_strictMono`,
  `Papers.«arxiv-2311.08061».copulaExtropy_map_prodMap_of_strictMono_strictAnti`,
  `Papers.«arxiv-2311.08061».copulaExtropy_map_prodMap_of_strictAnti_eq_integral`,
  `Papers.«arxiv-2311.08061».copulaExtropy_map_prodMap_of_strictAnti_strictMono_eq_integral`,
  `Papers.«arxiv-2311.08061».copulaExtropy_map_prodMap_of_strictMono_strictAnti_eq_integral`,
  `Papers.«arxiv-2311.08061».sklarCopula_map_exp_neg_id_asymPolyCopula_ne_swapped`,
  `Papers.«arxiv-2311.08061».sklarCopula_map_id_exp_neg_asymPolyCopula_ne_swapped`: invariance and
  reflected-density integral formulas for `copulaExtropy` and `copulaExtropyFun` under strictly
  monotone/antitone coordinate maps, alongside counterexamples to the swapped mixed-monotone
  copula formulas.

## Source correspondence

* `\label{de2.1}`, `\label{eq2.1}`, and the multivariate remark in Section 2 of
  `paper-ss-modified.tex`:
  `multivarCopulaExtropy_even_nonneg`, `multivarCopulaExtropy_odd_nonpos`,
  `multivarCopulaExtropy_uniform_unitCube`, `Copula.one_fourth_le_copulaExtropy`.
* `\label{tb1}` and the FGM / non-monotonicity discussion in Section 2:
  `Copula.copulaExtropy_iteratedFgm`, `Copula.copulaExtropy_fgm`,
  `Copula.not_monotone_copulaExtropy_fgm`, `Copula.not_antitone_copulaExtropy_fgm`,
  `Copula.copulaExtropy_nelsenPoly`, `Copula.copulaExtropy_nelsenPoly_of_mem_Icc_zero`.
* `\label{pro2.1}`, `\label{eq2.3}`, `\label{eq2.4}`, and the copula entropy negativity discussion:
  `Copula.integrableOn_density_mul_log_of_sq`,
  `Copula.one_fourth_mul_one_sub_copulaEntropy_le_copulaExtropy`,
  `one_fourth_mul_one_sub_copulaEntropy_le_copulaExtropy`,
  `one_fourth_mul_one_sub_copulaEntropyFun_le_copulaExtropyFun`, `Copula.copulaEntropy_nonpos`.
* `\label{eq2.4*}` and `\label{th2.1}`:
  `copulaExtropy_map_prodMap_of_strictMono`, `copulaExtropy_map_prodMap_of_strictAnti`,
  `copulaExtropy_map_prodMap_of_strictAnti_strictMono`,
  `copulaExtropy_map_prodMap_of_strictMono_strictAnti`,
  `copulaExtropyFun_comp_of_strictMono`, `copulaExtropyFun_comp_of_strictAnti`,
  `copulaExtropyFun_comp_of_strictAnti_strictMono`,
  `copulaExtropyFun_comp_of_strictMono_strictAnti`,
  `copulaExtropy_map_prodMap_of_strictAnti_eq_integral`,
  `copulaExtropy_map_prodMap_of_strictAnti_strictMono_eq_integral`,
  `copulaExtropy_map_prodMap_of_strictMono_strictAnti_eq_integral`.

-/

public section

noncomputable section

namespace Papers.arxiv_2311_08061

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open ProbabilityTheory.Copula
open scoped ENNReal MeasureTheory ProbabilityTheory

/-! ### 1. Multivariate Sign Parity and Universal Lower Bound -/

/-- In even dimension `2 * m`, `multivarCopulaExtropy (2 * m) μ` is non-negative. -/
theorem multivarCopulaExtropy_even_nonneg (m : ℕ) (μ : Measure (Fin (2 * m) → ℝ)) :
    0 ≤ multivarCopulaExtropy (2 * m) μ := by
  rw [multivarCopulaExtropy_def, pow_mul, neg_one_half_sq]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- In odd dimension `2 * m + 1`, `multivarCopulaExtropy (2 * m + 1) μ` is non-positive. -/
theorem multivarCopulaExtropy_odd_nonpos (m : ℕ) (μ : Measure (Fin (2 * m + 1) → ℝ)) :
    multivarCopulaExtropy (2 * m + 1) μ ≤ 0 := by
  have hpow : (-1 / 2 : ℝ) ^ (2 * m + 1) ≤ 0 := by
    rw [pow_succ, pow_mul, neg_one_half_sq]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by norm_num)
  rw [multivarCopulaExtropy_def]
  exact mul_nonpos_of_nonpos_of_nonneg hpow (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Evaluation of `multivarCopulaExtropy` on Lebesgue measure restricted to the `k`-dimensional
unit hypercube `[0, 1]^k` yields `(-1 / 2)^k`. -/
theorem multivarCopulaExtropy_uniform_unitCube (k : ℕ) :
    multivarCopulaExtropy k
        (volume.restrict (Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1)) =
      (-1 / 2 : ℝ) ^ k := by
  let Q : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hrn := Measure.rnDeriv_restrict_self (volume : Measure (Fin k → ℝ)) hQ_meas
  have hsq_ae : (fun x : Fin k → ℝ ↦ (((volume.restrict Q).rnDeriv volume x).toReal) ^ 2) =ᵐ[volume]
      Q.indicator (fun _ ↦ (1 : ℝ)) := by
    refine hrn.mono fun x hx ↦ ?_
    have hx' : (volume.restrict Q).rnDeriv volume x = Q.indicator 1 x := hx
    change (((volume.restrict Q).rnDeriv volume x).toReal) ^ 2 = Q.indicator (fun _ ↦ (1 : ℝ)) x
    rw [hx']
    by_cases hxq : x ∈ Q <;> simp [hxq]
  have hvol : volume Q = 1 := by
    rw [MeasureTheory.volume_pi_pi]
    simp [Real.volume_Icc]
  rw [multivarCopulaExtropy_def, integral_congr_ae hsq_ae, integral_indicator hQ_meas,
    setIntegral_const, smul_eq_mul, mul_one, measureReal_def, hvol, ENNReal.toReal_one, mul_one]

private lemma volume_unitSquare_eq_one :
    volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    one_mul]

namespace Copula

/-- For every bivariate copula `C`, `density C` vanishes Lebesgue-almost everywhere outside the
closed unit square `[0, 1] × [0, 1]`. -/
theorem ae_density_eq_zero_of_notMem (C : Copula) :
    ∀ᵐ z ∂volume, z ∉ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 → density C z = 0 := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hcompl_null : C.measure Sᶜ = 0 := ae_iff.mp C.ae_mem_Icc_measure
  have hlint : ∫⁻ z in Sᶜ, C.measure.rnDeriv volume z ∂volume = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.setLIntegral_rnDeriv_le Sᶜ).trans_eq hcompl_null)
  have hae_rest : C.measure.rnDeriv volume =ᵐ[volume.restrict Sᶜ] 0 :=
    (lintegral_eq_zero_iff (Measure.measurable_rnDeriv C.measure volume)).mp hlint
  refine ((ae_restrict_iff' hS.compl).mp hae_rest).mono fun z hz hnot ↦ ?_
  rw [density_def, hz hnot, Pi.zero_apply, ENNReal.toReal_zero]

/-- For every bivariate copula `C`, integrating `(density C z)^2` over `[0, 1] × [0, 1]` agrees
with integrating over all of `ℝ × ℝ`. -/
theorem setIntegral_sq_density_eq (C : Copula) :
    (∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, (density C z) ^ 2) =
      ∫ z : ℝ × ℝ, (density C z) ^ 2 := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hae : S.indicator (fun z ↦ (density C z) ^ 2) =ᵐ[volume] fun z ↦ (density C z) ^ 2 := by
    refine ae_density_eq_zero_of_notMem C |>.mono fun z hz ↦ ?_
    by_cases hzs : z ∈ S
    · exact Set.indicator_of_mem hzs _
    · rw [Set.indicator_of_notMem hzs]
      dsimp only
      rw [hz hzs, sq, zero_mul]
  rw [← integral_indicator hS, integral_congr_ae hae]

private lemma integrableOn_density (C : Copula) (s : Set (ℝ × ℝ)) :
    IntegrableOn (density C) s volume := by
  have hd : density C = fun z ↦ (C.measure.rnDeriv volume z).toReal := funext (density_def C)
  rw [hd]
  exact Measure.integrable_toReal_rnDeriv.integrableOn

/-- When `C.measure` is absolutely continuous with respect to planar Lebesgue measure, `density C`
integrates to `1` over `ℝ × ℝ`. -/
theorem integral_density_eq_one (C : Copula)
    (hac : Measure.AbsolutelyContinuous C.measure volume) :
    (∫ z : ℝ × ℝ, density C z) = 1 := by
  simp_rw [density_def]
  rw [Measure.integral_toReal_rnDeriv hac, probReal_univ]

/-- When `C.measure` is absolutely continuous with respect to planar Lebesgue measure, `density C`
integrates to `1` over `[0, 1] × [0, 1]`. -/
theorem setIntegral_density_eq_one (C : Copula)
    (hac : Measure.AbsolutelyContinuous C.measure volume) :
    (∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, density C z) = 1 := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hae : S.indicator (density C) =ᵐ[volume] density C := by
    refine ae_density_eq_zero_of_notMem C |>.mono fun z hz ↦ ?_
    by_cases hzs : z ∈ S
    · exact Set.indicator_of_mem hzs _
    · rw [Set.indicator_of_notMem hzs, hz hzs]
  rw [← integral_indicator hS, integral_congr_ae hae, integral_density_eq_one C hac]

/-- **Universal lower bound for absolutely continuous copulas**: if `C.measure` is absolutely
continuous with respect to Lebesgue measure and `density C` is square-integrable, then
`1 / 4 ≤ copulaExtropy C`. -/
theorem one_fourth_le_copulaExtropy (C : Copula)
    (hac : Measure.AbsolutelyContinuous C.measure volume)
    (hsq : Integrable (fun z ↦ (density C z) ^ 2) volume) :
    1 / 4 ≤ copulaExtropy C := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS_fin : volume S ≠ ⊤ := by rw [volume_unitSquare_eq_one]; exact ENNReal.one_ne_top
  have hsq_on : IntegrableOn (fun z ↦ (density C z) ^ 2) S volume := hsq.integrableOn
  have hd_on : IntegrableOn (density C) S volume := integrableOn_density C S
  have hsub_on : IntegrableOn (fun z ↦ (density C z) ^ 2 - 2 * density C z) S volume :=
    hsq_on.sub (hd_on.const_mul 2)
  have h1_on : IntegrableOn (fun _ : ℝ × ℝ ↦ (1 : ℝ)) S volume := integrableOn_const hS_fin
  have hnn : 0 ≤ ∫ z in S, (density C z - 1) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun z : ℝ × ℝ ↦ (density C z - 1) ^ 2) =
      fun z ↦ ((density C z) ^ 2 - 2 * density C z) + 1 := by ext z; ring
  rw [hexp, integral_add hsub_on h1_on, integral_sub hsq_on (hd_on.const_mul 2),
    integral_const_mul, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    volume_unitSquare_eq_one, ENNReal.toReal_one, setIntegral_sq_density_eq C,
    setIntegral_density_eq_one C hac] at hnn
  rw [copulaExtropy_def]
  linarith

end Copula

/-- **Universal lower bound for `copulaExtropy`**: if `(sklarCopula π).measure`
is absolutely continuous with respect to Lebesgue measure and has square-integrable density, then
`1 / 4 ≤ copulaExtropy π`. -/
theorem one_fourth_le_copulaExtropy (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    (hac : Measure.AbsolutelyContinuous (sklarCopula π).measure volume)
    (hsq : Integrable (fun z ↦ (Copula.density (sklarCopula π) z) ^ 2) volume) :
    1 / 4 ≤ copulaExtropy π :=
  copulaExtropy_def π ▸ Copula.one_fourth_le_copulaExtropy (sklarCopula π) hac hsq

/-! ### 2. Closed-Form Copula Extropies and Parameter Non-Monotonicity -/

private lemma integral_quartic_zero_one (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    (∫ t in (0 : ℝ)..1, (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4)) =
      c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5 := by
  have h₀ : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume 0 1 := intervalIntegrable_const
  have h₁ : IntervalIntegrable (fun t : ℝ ↦ c₁ * t) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₁ * t).intervalIntegrable 0 1
  have h₂ : IntervalIntegrable (fun t : ℝ ↦ c₂ * t ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₂ * t ^ 2).intervalIntegrable 0 1
  have h₃ : IntervalIntegrable (fun t : ℝ ↦ c₃ * t ^ 3) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₃ * t ^ 3).intervalIntegrable 0 1
  have h₄ : IntervalIntegrable (fun t : ℝ ↦ c₄ * t ^ 4) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₄ * t ^ 4).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (((h₀.add h₁).add h₂).add h₃) h₄,
    intervalIntegral.integral_add ((h₀.add h₁).add h₂) h₃,
    intervalIntegral.integral_add (h₀.add h₁) h₂, intervalIntegral.integral_add h₀ h₁,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow, integral_pow]
  simp only [smul_eq_mul]; ring

private lemma integral_unitInterval_eq_setIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ x in Set.Icc (0 : ℝ) 1, f x := by
  rw [← unitInterval.measurePreserving_coe.map_eq,
    unitInterval.measurableEmbedding_coe.integral_map]

private lemma integral_unitInterval_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ x in (0 : ℝ)..1, f x := by
  rw [integral_unitInterval_eq_setIntegral, MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

private lemma integral_prod_unitInterval_eq_iterated {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    (∫ p : unitInterval × unitInterval, F (p.1, p.2)) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F (x, y) := by
  have hint : Integrable (fun p : unitInterval × unitInterval ↦ F (p.1, p.2)) volume :=
    (hF.comp
        (continuous_subtype_val.prodMap continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Measure.volume_eq_prod unitInterval unitInterval] at hint ⊢
  rw [integral_prod _ hint]
  have h1 (x : unitInterval) :
      (∫ y : unitInterval, F (x, y)) = ∫ y in (0 : ℝ)..1, F (x, y) :=
    integral_unitInterval_eq_intervalIntegral (fun y ↦ F (x, y))
  simp_rw [h1]
  exact integral_unitInterval_eq_intervalIntegral (fun x ↦ ∫ y in (0 : ℝ)..1, F (x, y))

namespace Copula

/-- **Closed-form copula extropy of `Copula.iteratedFgm`**:
`J_c(C_{α, β}) = (1 / 4) * (1 + α^2 / 9 + α * β / 18 + 4 * β^2 / 225)`. -/
theorem copulaExtropy_iteratedFgm (α β : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hβ : β ∈ Set.Icc (-1 : ℝ) 1) (hαβ : 0 ≤ 1 + α + β) :
    copulaExtropy (iteratedFgm α β hα hβ hαβ) =
      (1 / 4 : ℝ) * (1 + α ^ 2 / 9 + α * β / 18 + 4 * β ^ 2 / 225) := by
  rw [copulaExtropy_eq_integral_of_continuousOn (iteratedFgm α β hα hβ hαβ)
      (continuous_iteratedFgmDensity α β).continuousOn
      (fun _ hz ↦ iteratedFgmDensity_nonneg hα hβ hαβ hz)
      (iteratedFgm_eq_integral_density α β hα hβ hαβ),
    integral_prod_unitInterval_eq_iterated (F := fun z ↦ (iteratedFgmDensity α β z) ^ 2)
      ((continuous_iteratedFgmDensity α β).pow 2)]
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, (iteratedFgmDensity α β (x, y)) ^ 2) =
      (1 + α ^ 2 / 3) + (-4 / 3 * α ^ 2 + 2 / 3 * α * β) * x +
        (4 / 3 * α ^ 2 - 7 / 3 * α * β + 8 / 15 * β ^ 2) * x ^ 2 +
        (2 * α * β - 8 / 5 * β ^ 2) * x ^ 3 + (6 / 5 * β ^ 2) * x ^ 4 := fun x ↦ by
    let p : ℝ := α * (1 - 2 * x)
    let q : ℝ := β * x * (2 - 3 * x)
    have hfun : (fun y : ℝ ↦ (iteratedFgmDensity α β (x, y)) ^ 2) = fun y ↦
        (1 + p) ^ 2 + (-4 * p * (1 + p) + 4 * q * (1 + p)) * y +
          (4 * p ^ 2 - 6 * q * (1 + p) - 8 * p * q + 4 * q ^ 2) * y ^ 2 +
          (12 * p * q - 12 * q ^ 2) * y ^ 3 + 9 * q ^ 2 * y ^ 4 := by
      ext y; simp only [iteratedFgmDensity_apply, p, q]; ring
    rw [hfun, integral_quartic_zero_one]; dsimp only [p, q]; ring
  simp_rw [hinner, integral_quartic_zero_one]; ring

/-- **Closed-form copula extropy of `ProbabilityTheory.Copula.fgm`**:
`J_c(C_α) = (1 / 4) * (1 + α^2 / 9)` for `α ∈ [-1, 1]`. -/
theorem copulaExtropy_fgm (α : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    copulaExtropy (ProbabilityTheory.Copula.fgm α hα) = (1 / 4 : ℝ) * (1 + α ^ 2 / 9) := by
  have hβ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hαβ : 0 ≤ 1 + α + 0 := by linarith [hα.1]
  rw [← iteratedFgm_zero_right α hα hβ hαβ, copulaExtropy_iteratedFgm]; ring

/-- The copula extropy of the Farlie--Gumbel--Morgenstern family is not monotone on `[-1, 1]`. -/
theorem not_monotone_copulaExtropy_fgm :
    ¬ Monotone
      (fun α : Set.Icc (-1 : ℝ) 1 ↦ copulaExtropy (ProbabilityTheory.Copula.fgm α.1 α.2)) := by
  intro hmono
  have hle := @hmono ⟨-1, by norm_num⟩ ⟨0, by norm_num⟩ (by norm_num : (-1 : ℝ) ≤ 0)
  simp only [copulaExtropy_fgm] at hle
  norm_num at hle

/-- The copula extropy of the Farlie--Gumbel--Morgenstern family is not antitone on `[-1, 1]`. -/
theorem not_antitone_copulaExtropy_fgm :
    ¬ Antitone
      (fun α : Set.Icc (-1 : ℝ) 1 ↦ copulaExtropy (ProbabilityTheory.Copula.fgm α.1 α.2)) := by
  intro hanti
  have hle := @hanti ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ (by norm_num : (0 : ℝ) ≤ 1)
  simp only [copulaExtropy_fgm] at hle
  norm_num at hle

/-- **Closed-form copula extropy of `Copula.nelsenPoly`** over its full parameter domain
`α ∈ [-1 / 2, 1 / 4]`: `J_c(C_α) = (1 / 4) * (1 + 26 / 25 * α^2)`. -/
theorem copulaExtropy_nelsenPoly (α : ℝ) (hα : α ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4)) :
    copulaExtropy (nelsenPoly α hα) = (1 / 4 : ℝ) * (1 + 26 / 25 * α ^ 2) := by
  rw [copulaExtropy_eq_integral_of_continuousOn (nelsenPoly α hα)
      (continuous_nelsenPolyDensity α).continuousOn
      (fun _ hz ↦ nelsenPolyDensity_nonneg hα hz)
      (nelsenPoly_eq_integral_density α hα),
    integral_prod_unitInterval_eq_iterated (F := fun z ↦ (nelsenPolyDensity α z) ^ 2)
      ((continuous_nelsenPolyDensity α).pow 2)]
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, (nelsenPolyDensity α (x, y)) ^ 2) =
      (1 + 16 / 5 * α ^ 2) + (-72 / 5 * α ^ 2) * x + (108 / 5 * α ^ 2) * x ^ 2 +
        (-72 / 5 * α ^ 2) * x ^ 3 + (36 / 5 * α ^ 2) * x ^ 4 := fun x ↦ by
    let p : ℝ := 3 * α * (1 - 2 * x)
    let q : ℝ := -(α / 4) * (1 - 3 * (1 - 2 * x) ^ 2)
    have hfun : (fun y : ℝ ↦ (nelsenPolyDensity α (x, y)) ^ 2) = fun y ↦
        (1 + p - 2 * q) ^ 2 + 4 * (-p + 6 * q) * (1 + p - 2 * q) * y +
          (4 * p ^ 2 - 48 * p * q - 24 * q * (1 + p - 2 * q) + 144 * q ^ 2) * y ^ 2 +
          (48 * p * q - 288 * q ^ 2) * y ^ 3 + 144 * q ^ 2 * y ^ 4 := by
      ext y; simp only [nelsenPolyDensity_apply, p, q]; ring
    rw [hfun, integral_quartic_zero_one]; dsimp only [p, q]; ring
  simp_rw [hinner, integral_quartic_zero_one]; ring

/-- Specialization of `Copula.copulaExtropy_nelsenPoly` to non-negative parameters
`α ∈ [0, 1 / 4]`. -/
theorem copulaExtropy_nelsenPoly_of_mem_Icc_zero {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    copulaExtropy (nelsenPoly α ⟨by linarith [hα.1], hα.2⟩) =
      (1 / 4 : ℝ) * (1 + 26 / 25 * α ^ 2) :=
  copulaExtropy_nelsenPoly α ⟨by linarith [hα.1], hα.2⟩

/-- The copula extropy of Nelsen's polynomial family is not monotone on `[-1 / 2, 1 / 4]`. -/
theorem not_monotone_copulaExtropy_nelsenPoly :
    ¬ Monotone (fun α : Set.Icc (-1 / 2 : ℝ) (1 / 4) ↦ copulaExtropy (nelsenPoly α.1 α.2)) := by
  intro hmono
  have hle := @hmono ⟨-1 / 2, by norm_num⟩ ⟨0, by norm_num⟩ (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  simp only [copulaExtropy_nelsenPoly] at hle
  norm_num at hle

/-- The copula extropy of Nelsen's polynomial family is not antitone on `[-1 / 2, 1 / 4]`. -/
theorem not_antitone_copulaExtropy_nelsenPoly :
    ¬ Antitone (fun α : Set.Icc (-1 / 2 : ℝ) (1 / 4) ↦ copulaExtropy (nelsenPoly α.1 α.2)) := by
  intro hanti
  have hle := @hanti ⟨0, by norm_num⟩ ⟨1 / 4, by norm_num⟩ (by norm_num : (0 : ℝ) ≤ 1 / 4)
  simp only [copulaExtropy_nelsenPoly] at hle
  norm_num at hle

end Copula

/-- **Concrete `α = 1 / 8` discrepancy check for Nelsen's polynomial copula**: for the canonical
bivariate law `π = (Copula.nelsenPoly (1 / 8) _).measure` supported on `(0, 1)^2` (hence a.e.
non-negative) and jointly absolutely continuous with respect to Lebesgue measure, `copulaExtropy π`
equals `(1 / 4) * (1 + 26 / 1600)` and differs from `(1 / 4) * (1 - 8 * α + 50938 / 1575 * α^2)` at
`α = 1 / 8`. -/
theorem copulaExtropy_measure_nelsenPoly_one_eighth_ne :
    let hα : (1 / 8 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4) := ⟨by norm_num, by norm_num⟩
    let π := (Copula.nelsenPoly (1 / 8) hα).measure
    (∀ᵐ z ∂π, z.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ z.2 ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ᵐ z ∂π, 0 ≤ z.1 ∧ 0 ≤ z.2) ∧
      Measure.AbsolutelyContinuous π volume ∧
      (1 / 8 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 4) ∧
      copulaExtropy π = (1 / 4 : ℝ) * (1 + 26 / 1600) ∧
      copulaExtropy π ≠
        (1 / 4 : ℝ) * (1 - 8 * (1 / 8 : ℝ) + 50938 / 1575 * (1 / 8 : ℝ) ^ 2) := by
  let hα : (1 / 8 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4) := ⟨by norm_num, by norm_num⟩
  let C := Copula.nelsenPoly (1 / 8) hα
  have hval : copulaExtropy C.measure = (1 / 4 : ℝ) * (1 + 26 / 1600) := by
    rw [copulaExtropy_def, C.sklarCopula_measure, Copula.copulaExtropy_nelsenPoly]
    norm_num
  refine ⟨Copula.ae_mem_Ioo_measure C, Copula.ae_nonneg_measure C,
    Copula.absolutelyContinuous_measure_of_continuousOn C
      (continuous_nelsenPolyDensity _).continuousOn
      (fun _ hz ↦ nelsenPolyDensity_nonneg hα hz) (Copula.nelsenPoly_eq_integral_density _ hα),
    ⟨by norm_num, by norm_num⟩, hval, ?_⟩
  rw [hval]
  norm_num

/-! ### 3. Copula Entropy Lower Bound and Nonpositivity -/

private lemma abs_mul_log_le_one_add_sq {x : ℝ} (hx : 0 ≤ x) :
    |x * Real.log x| ≤ 1 + x ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rcases le_or_gt x 1 with hx1 | hx1
    · have hnp : x * Real.log x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hx_pos.le (Real.log_nonpos hx_pos.le hx1)
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
      have hmul : x * Real.log x⁻¹ ≤ 1 - x := by
        calc
          x * Real.log x⁻¹ ≤ x * (x⁻¹ - 1) :=
            mul_le_mul_of_nonneg_left hinv hx_pos.le
          _ = 1 - x := by rw [mul_sub, mul_inv_cancel₀ hx_pos.ne', mul_one]
      rw [abs_of_nonpos hnp, ← mul_neg, ← Real.log_inv]
      nlinarith [sq_nonneg x]
    · have hnn : 0 ≤ x * Real.log x :=
        mul_nonneg hx_pos.le (Real.log_nonneg hx1.le)
      have hlog := Real.log_le_sub_one_of_pos hx_pos
      have hmul : x * Real.log x ≤ x ^ 2 - x := by
        calc
          x * Real.log x ≤ x * (x - 1) := mul_le_mul_of_nonneg_left hlog hx_pos.le
          _ = x ^ 2 - x := by ring
      rw [abs_of_nonneg hnn]
      linarith

private lemma mul_log_le_sq_sub {x : ℝ} (hx : 0 ≤ x) : x * Real.log x ≤ x ^ 2 - x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · calc
      x * Real.log x ≤ x * (x - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx_pos) hx_pos.le
      _ = x ^ 2 - x := by ring

private lemma sub_one_le_mul_log {x : ℝ} (hx : 0 ≤ x) : x - 1 ≤ x * Real.log x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · norm_num
  · calc
      x - 1 = x * (1 - x⁻¹) := by rw [mul_sub, mul_one, mul_inv_cancel₀ hx_pos.ne']
      _ ≤ x * Real.log x :=
        mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx_pos) hx_pos.le

namespace Copula

/-- Square-integrability of `density C` implies integrability of
`z ↦ density C z * log(density C z)` on the unit square `[0, 1] × [0, 1]`. -/
theorem integrableOn_density_mul_log_of_sq (C : Copula)
    (hsq : Integrable (fun z ↦ (density C z) ^ 2) volume) :
    IntegrableOn (fun z ↦ density C z * Real.log (density C z))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS_fin : volume S ≠ ⊤ := by rw [volume_unitSquare_eq_one]; exact ENNReal.one_ne_top
  have hdom : IntegrableOn (fun z ↦ 1 + (density C z) ^ 2) S volume :=
    (integrableOn_const hS_fin).add hsq.integrableOn
  refine Integrable.mono' hdom
    ((measurable_density C).mul
      (Real.measurable_log.comp (measurable_density C))).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_mul_log_le_one_add_sq (density_nonneg C z)

/-- **Lower bound of copula extropy in terms of copula entropy**: for an absolutely continuous
bivariate copula `C` with square-integrable density,
`(1 / 4) * (1 - copulaEntropy C) ≤ copulaExtropy C`. -/
theorem one_fourth_mul_one_sub_copulaEntropy_le_copulaExtropy (C : Copula)
    (hac : Measure.AbsolutelyContinuous C.measure volume)
    (hsq : Integrable (fun z ↦ (density C z) ^ 2) volume) :
    (1 / 4 : ℝ) * (1 - copulaEntropy C) ≤ copulaExtropy C := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hent : IntegrableOn (fun z ↦ density C z * Real.log (density C z)) S volume :=
    integrableOn_density_mul_log_of_sq C hsq
  have hd_on : IntegrableOn (density C) S volume := integrableOn_density C S
  have hle : (∫ z in S, density C z * Real.log (density C z)) ≤
      ∫ z in S, ((density C z) ^ 2 - density C z) :=
    integral_mono hent (hsq.integrableOn.sub hd_on) fun z ↦ mul_log_le_sq_sub (density_nonneg C z)
  rw [integral_sub hsq.integrableOn hd_on, setIntegral_sq_density_eq C,
    setIntegral_density_eq_one C hac] at hle
  rw [copulaEntropy_def, copulaExtropy_def]
  linarith

/-- Sharpness of the copula entropy lower bound: equality holds at
`ProbabilityTheory.Copula.indep`. -/
theorem one_fourth_mul_one_sub_copulaEntropy_indep :
    (1 / 4 : ℝ) * (1 - copulaEntropy ProbabilityTheory.Copula.indep) =
      copulaExtropy ProbabilityTheory.Copula.indep := by
  rw [copulaEntropy_indep, copulaExtropy_indep]
  norm_num

/-- **Nonpositivity of copula entropy**: if `C.measure` is absolutely continuous with respect to
planar Lebesgue measure and `c log c` is integrable on `[0, 1] × [0, 1]`, then
`copulaEntropy C ≤ 0`. -/
theorem copulaEntropy_nonpos (C : Copula)
    (hac : Measure.AbsolutelyContinuous C.measure volume)
    (hent : IntegrableOn (fun z ↦ density C z * Real.log (density C z))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume) :
    copulaEntropy C ≤ 0 := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS_fin : volume S ≠ ⊤ := by rw [volume_unitSquare_eq_one]; exact ENNReal.one_ne_top
  have hd_on : IntegrableOn (density C) S volume := integrableOn_density C S
  have h1_on : IntegrableOn (fun _ : ℝ × ℝ ↦ (1 : ℝ)) S volume := integrableOn_const hS_fin
  have hle : (∫ z in S, (density C z - 1)) ≤ ∫ z in S, density C z * Real.log (density C z) :=
    integral_mono (hd_on.sub h1_on) hent fun z ↦ sub_one_le_mul_log (density_nonneg C z)
  rw [integral_sub hd_on h1_on, setIntegral_density_eq_one C hac, setIntegral_const, smul_eq_mul,
    mul_one, measureReal_def, volume_unitSquare_eq_one, ENNReal.toReal_one, sub_self] at hle
  rw [copulaEntropy_def]
  linarith

/-- Nonpositivity of `Copula.copulaEntropy` for an absolutely continuous copula with
square-integrable density. -/
theorem copulaEntropy_nonpos_of_sq (C : Copula)
    (hac : Measure.AbsolutelyContinuous C.measure volume)
    (hsq : Integrable (fun z ↦ (density C z) ^ 2) volume) :
    copulaEntropy C ≤ 0 :=
  copulaEntropy_nonpos C hac (integrableOn_density_mul_log_of_sq C hsq)

end Copula

/-- **Copula entropy lower bound for `copulaExtropy`** of a bivariate probability
measure `π` with atomless marginals. -/
theorem one_fourth_mul_one_sub_copulaEntropy_le_copulaExtropy (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    (hac : Measure.AbsolutelyContinuous (sklarCopula π).measure volume)
    (hsq : Integrable (fun z ↦ (Copula.density (sklarCopula π) z) ^ 2) volume) :
    (1 / 4 : ℝ) * (1 - copulaEntropy π) ≤ copulaExtropy π := by
  rw [copulaEntropy_def, copulaExtropy_def]
  exact Copula.one_fourth_mul_one_sub_copulaEntropy_le_copulaExtropy (sklarCopula π) hac hsq

/-- **Copula entropy lower bound for `copulaExtropyFun`** of a pair `(X, Y)` of
real random variables with atomless marginal laws. -/
theorem one_fourth_mul_one_sub_copulaEntropyFun_le_copulaExtropyFun {Ω : Type*}
    [MeasurableSpace Ω] {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    (hac : Measure.AbsolutelyContinuous
      (@sklarCopula (μ.map fun ω ↦ (X ω, Y ω))
        ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance)
        (nullSingletonClass_fst_map_prodMk hX hY)
        (nullSingletonClass_snd_map_prodMk hX hY)).measure volume)
    (hsq : Integrable (fun z ↦
      (Copula.density (@sklarCopula (μ.map fun ω ↦ (X ω, Y ω))
        ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance)
        (nullSingletonClass_fst_map_prodMk hX hY)
        (nullSingletonClass_snd_map_prodMk hX hY)) z) ^ 2) volume) :
    (1 / 4 : ℝ) * (1 - copulaEntropyFun X Y μ hX hY) ≤ copulaExtropyFun X Y μ hX hY := by
  rw [copulaEntropyFun_def, copulaExtropyFun_def]
  exact @one_fourth_mul_one_sub_copulaEntropy_le_copulaExtropy (μ.map fun ω ↦ (X ω, Y ω))
    ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance)
    (nullSingletonClass_fst_map_prodMk hX hY) (nullSingletonClass_snd_map_prodMk hX hY) hac hsq

/-- **Nonpositivity of `copulaEntropy`** for a bivariate probability measure `π`
with atomless marginals whose Sklar copula is absolutely continuous with integrable `c log c`. -/
theorem copulaEntropy_nonpos (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    (hac : Measure.AbsolutelyContinuous (sklarCopula π).measure volume)
    (hent : IntegrableOn
      (fun z ↦ Copula.density (sklarCopula π) z * Real.log (Copula.density (sklarCopula π) z))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume) :
    copulaEntropy π ≤ 0 :=
  copulaEntropy_def π ▸ Copula.copulaEntropy_nonpos (sklarCopula π) hac hent

/-! ### 4. Strict Monotone Transformation Laws and Mixed-Branch Counterexamples -/

/-- Atomless marginal preservation under composition of a random variable `X` with a measurable
injective transformation `φ`. -/
theorem nullSingletonClass_map_comp_of_injective {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X μ) [NullSingletonClass (μ.map X)]
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ_inj : Function.Injective φ) :
    NullSingletonClass (μ.map (φ ∘ X)) := by
  rw [← AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable hX]
  refine ⟨fun y ↦ ?_⟩
  rw [Measure.map_apply hφ (measurableSet_singleton y)]
  by_cases hy : ∃ x, φ x = y
  · rcases hy with ⟨x, rfl⟩
    have hpre : φ ⁻¹' {φ x} = {x} := Set.ext fun z ↦ ⟨fun hz ↦ hφ_inj hz, fun hz ↦ congrArg φ hz⟩
    rw [hpre]
    exact measure_singleton x
  · have hpre : φ ⁻¹' {y} = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ hy ⟨x, hx⟩
    rw [hpre, measure_empty]

private lemma copulaExtropyFun_comp_eq_of_map_prodMap_eq {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {φ ψ : ℝ → ℝ} (hφ : Measurable φ) (hφ_inj : Function.Injective φ)
    (hψ : Measurable ψ) (hψ_inj : Function.Injective ψ)
    (heq : ∀ (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
      [NullSingletonClass π.fst] [NullSingletonClass π.snd],
      @copulaExtropy (π.map (Prod.map φ ψ)) inferInstance
        (nullSingletonClass_fst_map_prodMap π hφ hφ_inj hψ)
        (nullSingletonClass_snd_map_prodMap π hφ hψ hψ_inj) = copulaExtropy π) :
    @copulaExtropyFun Ω _ (φ ∘ X) (ψ ∘ Y) μ inferInstance
      (hφ.comp_aemeasurable hX) (hψ.comp_aemeasurable hY)
      (nullSingletonClass_map_comp_of_injective hX hφ hφ_inj)
      (nullSingletonClass_map_comp_of_injective hY hψ hψ_inj) =
    copulaExtropyFun X Y μ hX hY := by
  let π : Measure (ℝ × ℝ) := μ.map fun ω ↦ (X ω, Y ω)
  let _ : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance
  let _ : NullSingletonClass π.fst := nullSingletonClass_fst_map_prodMk hX hY
  let _ : NullSingletonClass π.snd := nullSingletonClass_snd_map_prodMk hX hY
  let _ : NullSingletonClass (μ.map (φ ∘ X)) :=
    nullSingletonClass_map_comp_of_injective hX hφ hφ_inj
  let _ : NullSingletonClass (μ.map (ψ ∘ Y)) :=
    nullSingletonClass_map_comp_of_injective hY hψ hψ_inj
  have hmap : (μ.map fun ω ↦ ((φ ∘ X) ω, (ψ ∘ Y) ω)) = π.map (Prod.map φ ψ) :=
    (AEMeasurable.map_map_of_aemeasurable (hφ.prodMap hψ).aemeasurable (hX.prodMk hY)).symm
  have hcongr :
      @copulaExtropy (μ.map fun ω ↦ ((φ ∘ X) ω, (ψ ∘ Y) ω))
        ((Measure.isProbabilityMeasure_map_iff
            ((hφ.comp_aemeasurable hX).prodMk (hψ.comp_aemeasurable hY))).mpr inferInstance)
        (nullSingletonClass_fst_map_prodMk (hφ.comp_aemeasurable hX) (hψ.comp_aemeasurable hY))
        (nullSingletonClass_snd_map_prodMk (hφ.comp_aemeasurable hX) (hψ.comp_aemeasurable hY)) =
      @copulaExtropy (π.map (Prod.map φ ψ)) inferInstance
        (nullSingletonClass_fst_map_prodMap π hφ hφ_inj hψ)
        (nullSingletonClass_snd_map_prodMap π hφ hψ hψ_inj) := by
    rw [copulaExtropy_def, copulaExtropy_def]
    congr 1; congr 1
  rw [copulaExtropyFun_def, copulaExtropyFun_def, hcongr, heq π]

private lemma integral_prod_unitInterval_prodMap {f g : unitInterval → unitInterval}
    (hf_me : MeasurableEmbedding f) (hg_me : MeasurableEmbedding g)
    (hf_mp : MeasurePreserving f volume volume) (hg_mp : MeasurePreserving g volume volume)
    (F : unitInterval × unitInterval → ℝ) :
    (∫ p : unitInterval × unitInterval, F (f p.1, g p.2)) = ∫ p, F p := by
  have hmp : MeasurePreserving (Prod.map f g) volume volume := by
    rw [Measure.volume_eq_prod unitInterval unitInterval]
    exact hf_mp.prod hg_mp
  exact ((hf_me.prodMap hg_me).integral_map (μ := volume) F).symm.trans (by rw [hmp.map_eq])

/-- **Invariance of `copulaExtropy` under `(StrictMono, StrictMono)` coordinate maps**. -/
theorem copulaExtropy_map_prodMap_of_strictMono (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {φ ψ : ℝ → ℝ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    @copulaExtropy (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.monotone.measurable hφ.injective
        hψ.monotone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.monotone.measurable hψ.monotone.measurable
        hψ.injective) = copulaExtropy π := by
  rw [copulaExtropy_def, copulaExtropy_def, sklarCopula_map_prodMap π hφ hψ]

/-- **Invariance of `copulaExtropy` under `(StrictAnti, StrictAnti)` coordinate maps**. -/
theorem copulaExtropy_map_prodMap_of_strictAnti (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {φ ψ : ℝ → ℝ}
    (hφ : StrictAnti φ) (hψ : StrictAnti ψ) :
    @copulaExtropy (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.antitone.measurable hφ.injective
        hψ.antitone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.antitone.measurable hψ.antitone.measurable
        hψ.injective) = copulaExtropy π := by
  rw [copulaExtropy_def, copulaExtropy_def, sklarCopula_map_prodMap_of_strictAnti π hφ hψ,
    survivalCopula_def, Copula.copulaExtropy_survival]

/-- **Invariance of `copulaExtropy` under `(StrictAnti, StrictMono)` coordinate maps**. -/
theorem copulaExtropy_map_prodMap_of_strictAnti_strictMono (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {φ ψ : ℝ → ℝ} (hφ : StrictAnti φ) (hψ : StrictMono ψ) :
    @copulaExtropy (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.antitone.measurable hφ.injective
        hψ.monotone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.antitone.measurable hψ.monotone.measurable
        hψ.injective) = copulaExtropy π := by
  rw [copulaExtropy_def, copulaExtropy_def,
    sklarCopula_map_prodMap_of_strictAnti_strictMono π hφ hψ, Copula.copulaExtropy_flipFst]

/-- **Invariance of `copulaExtropy` under `(StrictMono, StrictAnti)` coordinate maps**. -/
theorem copulaExtropy_map_prodMap_of_strictMono_strictAnti (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictAnti ψ) :
    @copulaExtropy (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.monotone.measurable hφ.injective
        hψ.antitone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.monotone.measurable hψ.antitone.measurable
        hψ.injective) = copulaExtropy π := by
  rw [copulaExtropy_def, copulaExtropy_def,
    sklarCopula_map_prodMap_of_strictMono_strictAnti π hφ hψ, Copula.copulaExtropy_flipSnd]

/-- **Invariance of `copulaExtropyFun` under `(StrictMono, StrictMono)` transformations**. -/
theorem copulaExtropyFun_comp_of_strictMono {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    @copulaExtropyFun Ω _ (φ ∘ X) (ψ ∘ Y) μ inferInstance
      (hφ.monotone.measurable.comp_aemeasurable hX)
      (hψ.monotone.measurable.comp_aemeasurable hY)
      (nullSingletonClass_map_comp_of_injective hX hφ.monotone.measurable hφ.injective)
      (nullSingletonClass_map_comp_of_injective hY hψ.monotone.measurable hψ.injective) =
    copulaExtropyFun X Y μ hX hY :=
  copulaExtropyFun_comp_eq_of_map_prodMap_eq hX hY hφ.monotone.measurable hφ.injective
    hψ.monotone.measurable hψ.injective fun π _ _ _ ↦
      copulaExtropy_map_prodMap_of_strictMono π hφ hψ

/-- **Invariance of `copulaExtropyFun` under `(StrictAnti, StrictAnti)` transformations**. -/
theorem copulaExtropyFun_comp_of_strictAnti {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {φ ψ : ℝ → ℝ} (hφ : StrictAnti φ) (hψ : StrictAnti ψ) :
    @copulaExtropyFun Ω _ (φ ∘ X) (ψ ∘ Y) μ inferInstance
      (hφ.antitone.measurable.comp_aemeasurable hX)
      (hψ.antitone.measurable.comp_aemeasurable hY)
      (nullSingletonClass_map_comp_of_injective hX hφ.antitone.measurable hφ.injective)
      (nullSingletonClass_map_comp_of_injective hY hψ.antitone.measurable hψ.injective) =
    copulaExtropyFun X Y μ hX hY :=
  copulaExtropyFun_comp_eq_of_map_prodMap_eq hX hY hφ.antitone.measurable hφ.injective
    hψ.antitone.measurable hψ.injective fun π _ _ _ ↦
      copulaExtropy_map_prodMap_of_strictAnti π hφ hψ

/-- **Invariance of `copulaExtropyFun` under `(StrictAnti, StrictMono)` transformations**. -/
theorem copulaExtropyFun_comp_of_strictAnti_strictMono {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {φ ψ : ℝ → ℝ} (hφ : StrictAnti φ) (hψ : StrictMono ψ) :
    @copulaExtropyFun Ω _ (φ ∘ X) (ψ ∘ Y) μ inferInstance
      (hφ.antitone.measurable.comp_aemeasurable hX)
      (hψ.monotone.measurable.comp_aemeasurable hY)
      (nullSingletonClass_map_comp_of_injective hX hφ.antitone.measurable hφ.injective)
      (nullSingletonClass_map_comp_of_injective hY hψ.monotone.measurable hψ.injective) =
    copulaExtropyFun X Y μ hX hY :=
  copulaExtropyFun_comp_eq_of_map_prodMap_eq hX hY hφ.antitone.measurable hφ.injective
    hψ.monotone.measurable hψ.injective fun π _ _ _ ↦
      copulaExtropy_map_prodMap_of_strictAnti_strictMono π hφ hψ

/-- **Invariance of `copulaExtropyFun` under `(StrictMono, StrictAnti)` transformations**. -/
theorem copulaExtropyFun_comp_of_strictMono_strictAnti {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictAnti ψ) :
    @copulaExtropyFun Ω _ (φ ∘ X) (ψ ∘ Y) μ inferInstance
      (hφ.monotone.measurable.comp_aemeasurable hX)
      (hψ.antitone.measurable.comp_aemeasurable hY)
      (nullSingletonClass_map_comp_of_injective hX hφ.monotone.measurable hφ.injective)
      (nullSingletonClass_map_comp_of_injective hY hψ.antitone.measurable hψ.injective) =
    copulaExtropyFun X Y μ hX hY :=
  copulaExtropyFun_comp_eq_of_map_prodMap_eq hX hY hφ.monotone.measurable hφ.injective
    hψ.antitone.measurable hψ.injective fun π _ _ _ ↦
      copulaExtropy_map_prodMap_of_strictMono_strictAnti π hφ hψ

/-- **Reflected-density integral formula under `(StrictAnti, StrictAnti)` maps**: when
`sklarCopula π` has continuous nonnegative density `c` on `[0, 1] × [0, 1]`,
`copulaExtropy (π.map (Prod.map φ ψ)) = (1 / 4) * ∫ (c(1 - u, 1 - v))^2 du dv`. -/
theorem copulaExtropy_map_prodMap_of_strictAnti_eq_integral (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {φ ψ : ℝ → ℝ} (hφ : StrictAnti φ) (hψ : StrictAnti ψ) {c : ℝ × ℝ → ℝ}
    (hc_cont : ContinuousOn c (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hc_nn : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, 0 ≤ c z)
    (hC : ∀ u v : unitInterval,
      sklarCopula π u v = ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, c (x, y)) :
    @copulaExtropy (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.antitone.measurable hφ.injective
        hψ.antitone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.antitone.measurable hψ.antitone.measurable
        hψ.injective) =
      (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, (c (1 - p.1, 1 - p.2)) ^ 2 := by
  rw [copulaExtropy_map_prodMap_of_strictAnti π hφ hψ, copulaExtropy_def,
    Copula.copulaExtropy_eq_integral_of_continuousOn (sklarCopula π) hc_cont hc_nn hC]
  congr 1
  simpa only [unitInterval.symmMeasurableEquiv_apply, unitInterval.coe_symm_eq] using
    (integral_prod_unitInterval_prodMap unitInterval.symmMeasurableEquiv.measurableEmbedding
      unitInterval.symmMeasurableEquiv.measurableEmbedding
      unitInterval.measurePreserving_symm unitInterval.measurePreserving_symm
      (fun p : unitInterval × unitInterval ↦ (c (p.1, p.2)) ^ 2)).symm

/-- **Reflected-density integral formula under `(StrictAnti, StrictMono)` maps**: when
`sklarCopula π` has continuous nonnegative density `c` on `[0, 1] × [0, 1]`,
`copulaExtropy (π.map (Prod.map φ ψ)) = (1 / 4) * ∫ (c(1 - u, v))^2 du dv`. -/
theorem copulaExtropy_map_prodMap_of_strictAnti_strictMono_eq_integral (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {φ ψ : ℝ → ℝ} (hφ : StrictAnti φ) (hψ : StrictMono ψ) {c : ℝ × ℝ → ℝ}
    (hc_cont : ContinuousOn c (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hc_nn : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, 0 ≤ c z)
    (hC : ∀ u v : unitInterval,
      sklarCopula π u v = ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, c (x, y)) :
    @copulaExtropy (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.antitone.measurable hφ.injective
        hψ.monotone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.antitone.measurable hψ.monotone.measurable
        hψ.injective) =
      (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, (c (1 - p.1, p.2)) ^ 2 := by
  rw [copulaExtropy_map_prodMap_of_strictAnti_strictMono π hφ hψ, copulaExtropy_def,
    Copula.copulaExtropy_eq_integral_of_continuousOn (sklarCopula π) hc_cont hc_nn hC]
  congr 1
  simpa only [unitInterval.symmMeasurableEquiv_apply, unitInterval.coe_symm_eq, id_eq] using
    (integral_prod_unitInterval_prodMap unitInterval.symmMeasurableEquiv.measurableEmbedding
      MeasurableEmbedding.id unitInterval.measurePreserving_symm (MeasurePreserving.id volume)
      (fun p : unitInterval × unitInterval ↦ (c (p.1, p.2)) ^ 2)).symm

/-- **Reflected-density integral formula under `(StrictMono, StrictAnti)` maps**: when
`sklarCopula π` has continuous nonnegative density `c` on `[0, 1] × [0, 1]`,
`copulaExtropy (π.map (Prod.map φ ψ)) = (1 / 4) * ∫ (c(u, 1 - v))^2 du dv`. -/
theorem copulaExtropy_map_prodMap_of_strictMono_strictAnti_eq_integral (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictAnti ψ) {c : ℝ × ℝ → ℝ}
    (hc_cont : ContinuousOn c (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hc_nn : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, 0 ≤ c z)
    (hC : ∀ u v : unitInterval,
      sklarCopula π u v = ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, c (x, y)) :
    @copulaExtropy (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.monotone.measurable hφ.injective
        hψ.antitone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.monotone.measurable hψ.antitone.measurable
        hψ.injective) =
      (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, (c (p.1, 1 - p.2)) ^ 2 := by
  rw [copulaExtropy_map_prodMap_of_strictMono_strictAnti π hφ hψ, copulaExtropy_def,
    Copula.copulaExtropy_eq_integral_of_continuousOn (sklarCopula π) hc_cont hc_nn hC]
  congr 1
  simpa only [unitInterval.symmMeasurableEquiv_apply, unitInterval.coe_symm_eq, id_eq] using
    (integral_prod_unitInterval_prodMap MeasurableEmbedding.id
      unitInterval.symmMeasurableEquiv.measurableEmbedding
      (MeasurePreserving.id volume) unitInterval.measurePreserving_symm
      (fun p : unitInterval × unitInterval ↦ (c (p.1, p.2)) ^ 2)).symm

private lemma strictAnti_exp_neg : StrictAnti (fun x : ℝ ↦ Real.exp (-x)) :=
  fun _ _ hxy ↦ Real.exp_lt_exp.mpr (neg_lt_neg hxy)

private lemma quasiMeasurePreserving_exp_neg :
    QuasiMeasurePreserving (fun x : ℝ ↦ Real.exp (-x)) volume volume := by
  let φ : ℝ → ℝ := fun x ↦ Real.exp (-x)
  let ψ : ℝ → ℝ := fun w ↦ -Real.log w
  have hφ_meas : Measurable φ := (Real.continuous_exp.comp continuous_neg).measurable
  have hψ_diff : DifferentiableOn ℝ ψ (Set.Ioi (0 : ℝ)) := fun w hw ↦
    (Real.differentiableAt_log (ne_of_gt hw)).neg.differentiableWithinAt
  refine ⟨hφ_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_⟩
  rw [Measure.map_apply hφ_meas hs]
  have hpre : φ ⁻¹' s = ψ '' (s ∩ Set.Ioi 0) := by
    ext x
    simp only [φ, ψ, mem_preimage, mem_image, mem_inter_iff, mem_Ioi]
    refine ⟨fun h ↦ ⟨Real.exp (-x), ⟨h, Real.exp_pos _⟩, by rw [Real.log_exp, neg_neg]⟩, ?_⟩
    rintro ⟨a, ⟨ha, ha_pos⟩, rfl⟩
    simpa only [neg_neg, Real.exp_log ha_pos] using ha
  rw [hpre]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (volume : Measure ℝ)
    (hψ_diff.mono Set.inter_subset_right) (measure_mono_null Set.inter_subset_left hvol)

private lemma absolutelyContinuous_map_exp_neg_fst {π : Measure (ℝ × ℝ)}
    (hac : Measure.AbsolutelyContinuous π volume) :
    Measure.AbsolutelyContinuous (π.map (Prod.map (fun x : ℝ ↦ Real.exp (-x)) id)) volume := by
  have hqmp : QuasiMeasurePreserving
      (Prod.map (fun x : ℝ ↦ Real.exp (-x)) (id : ℝ → ℝ)) volume volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact quasiMeasurePreserving_exp_neg.prodMap
      (MeasurePreserving.id (volume : Measure ℝ)).quasiMeasurePreserving
  have hmeas : Measurable (Prod.map (fun x : ℝ ↦ Real.exp (-x)) (id : ℝ → ℝ)) :=
    (Real.continuous_exp.comp continuous_neg).measurable.prodMap measurable_id
  exact (hac.map hmeas).trans hqmp.absolutelyContinuous

private lemma absolutelyContinuous_map_exp_neg_snd {π : Measure (ℝ × ℝ)}
    (hac : Measure.AbsolutelyContinuous π volume) :
    Measure.AbsolutelyContinuous (π.map (Prod.map id (fun y : ℝ ↦ Real.exp (-y)))) volume := by
  have hqmp : QuasiMeasurePreserving
      (Prod.map (id : ℝ → ℝ) (fun y : ℝ ↦ Real.exp (-y))) volume volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (MeasurePreserving.id (volume : Measure ℝ)).quasiMeasurePreserving.prodMap
      quasiMeasurePreserving_exp_neg
  have hmeas : Measurable (Prod.map (id : ℝ → ℝ) (fun y : ℝ ↦ Real.exp (-y))) :=
    measurable_id.prodMap (Real.continuous_exp.comp continuous_neg).measurable
  exact (hac.map hmeas).trans hqmp.absolutelyContinuous

/-- **Counterexample to the swapped `(StrictAnti, StrictMono)` copula formula**: for
`π = Copula.asymPolyCopula.measure` (concentrated on `(0, 1)^2` with continuous density `≥ 1 / 2`
and `π ≪ volume`), `φ(x) = exp(-x)` (`StrictAnti φ`, `φ > 0`), and `ψ = id` (`StrictMono ψ`),
`π.map (Prod.map φ ψ) ≪ volume`, yet `sklarCopula (π.map (Prod.map φ ψ)) u v` differs from
`u - sklarCopula π (1 - u) v` at `(u, v) = (1 / 4, 3 / 4)`. -/
theorem sklarCopula_map_exp_neg_id_asymPolyCopula_ne_swapped :
    let π := Copula.asymPolyCopula.measure
    let φ : ℝ → ℝ := fun x ↦ Real.exp (-x)
    let ψ : ℝ → ℝ := id
    (∀ᵐ z ∂π, z.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ z.2 ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ᵐ z ∂π, 0 ≤ z.1 ∧ 0 ≤ z.2) ∧
      Measure.AbsolutelyContinuous π volume ∧
      StrictAnti φ ∧ StrictMono ψ ∧ (∀ x : ℝ, 0 < φ x) ∧
      Measure.AbsolutelyContinuous (π.map (Prod.map φ ψ)) volume ∧
      ∃ u v : unitInterval,
        @sklarCopula (π.map (Prod.map φ ψ)) inferInstance
          (nullSingletonClass_fst_map_prodMap π
            (Real.continuous_exp.comp continuous_neg).measurable
            (Real.exp_injective.comp neg_injective) measurable_id)
          (nullSingletonClass_snd_map_prodMap π
            (Real.continuous_exp.comp continuous_neg).measurable
            measurable_id Function.injective_id) u v ≠
        (u : ℝ) - sklarCopula π (unitInterval.symm u) v := by
  let C := Copula.asymPolyCopula
  have hac : Measure.AbsolutelyContinuous C.measure volume :=
    Copula.absolutelyContinuous_measure_of_continuousOn C continuous_asymPolyDensity.continuousOn
      (fun _ hz ↦ by linarith [half_le_asymPolyDensity hz])
      Copula.asymPolyCopula_eq_integral_density
  refine ⟨Copula.ae_mem_Ioo_measure C, Copula.ae_nonneg_measure C, hac, strictAnti_exp_neg,
    strictMono_id, fun x ↦ Real.exp_pos (-x), absolutelyContinuous_map_exp_neg_fst hac, ?_⟩
  let u : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let v : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  refine ⟨u, v, ?_⟩
  have hsklar : @sklarCopula (C.measure.map (Prod.map (fun x : ℝ ↦ Real.exp (-x)) id))
      inferInstance
      (nullSingletonClass_fst_map_prodMap C.measure
        (Real.continuous_exp.comp continuous_neg).measurable
        (Real.exp_injective.comp neg_injective) measurable_id)
      (nullSingletonClass_snd_map_prodMap C.measure
        (Real.continuous_exp.comp continuous_neg).measurable
        measurable_id Function.injective_id) = Copula.flipFst C := by
    simpa only [C.sklarCopula_measure] using
      sklarCopula_map_prodMap_of_strictAnti_strictMono C.measure strictAnti_exp_neg strictMono_id
  rw [hsklar, Copula.flipFst_apply, C.sklarCopula_measure]
  intro heq; have huv : (v : ℝ) = (u : ℝ) := by linarith
  exact absurd huv (by change (3 / 4 : ℝ) ≠ 1 / 4; norm_num)

/-- **Counterexample to the swapped `(StrictMono, StrictAnti)` copula formula**: for
`π = Copula.asymPolyCopula.measure`, `φ = id` (`StrictMono φ`), and `ψ(y) = exp(-y)`
(`StrictAnti ψ`, `ψ > 0`), `π.map (Prod.map φ ψ) ≪ volume`, yet
`sklarCopula (π.map (Prod.map φ ψ)) u v` differs from `v - sklarCopula π u (1 - v)` at
`(u, v) = (1 / 4, 3 / 4)`. -/
theorem sklarCopula_map_id_exp_neg_asymPolyCopula_ne_swapped :
    let π := Copula.asymPolyCopula.measure
    let φ : ℝ → ℝ := id
    let ψ : ℝ → ℝ := fun y ↦ Real.exp (-y)
    (∀ᵐ z ∂π, z.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ z.2 ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ᵐ z ∂π, 0 ≤ z.1 ∧ 0 ≤ z.2) ∧
      Measure.AbsolutelyContinuous π volume ∧
      StrictMono φ ∧ StrictAnti ψ ∧ (∀ y : ℝ, 0 < ψ y) ∧
      Measure.AbsolutelyContinuous (π.map (Prod.map φ ψ)) volume ∧
      ∃ u v : unitInterval,
        @sklarCopula (π.map (Prod.map φ ψ)) inferInstance
          (nullSingletonClass_fst_map_prodMap π measurable_id Function.injective_id
            (Real.continuous_exp.comp continuous_neg).measurable)
          (nullSingletonClass_snd_map_prodMap π measurable_id
            (Real.continuous_exp.comp continuous_neg).measurable
            (Real.exp_injective.comp neg_injective)) u v ≠
        (v : ℝ) - sklarCopula π u (unitInterval.symm v) := by
  let C := Copula.asymPolyCopula
  have hac : Measure.AbsolutelyContinuous C.measure volume :=
    Copula.absolutelyContinuous_measure_of_continuousOn C continuous_asymPolyDensity.continuousOn
      (fun _ hz ↦ by linarith [half_le_asymPolyDensity hz])
      Copula.asymPolyCopula_eq_integral_density
  refine ⟨Copula.ae_mem_Ioo_measure C, Copula.ae_nonneg_measure C, hac, strictMono_id,
    strictAnti_exp_neg, fun y ↦ Real.exp_pos (-y), absolutelyContinuous_map_exp_neg_snd hac, ?_⟩
  let u : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let v : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  refine ⟨u, v, ?_⟩
  have hsklar : @sklarCopula (C.measure.map (Prod.map id (fun y : ℝ ↦ Real.exp (-y))))
      inferInstance
      (nullSingletonClass_fst_map_prodMap C.measure measurable_id Function.injective_id
        (Real.continuous_exp.comp continuous_neg).measurable)
      (nullSingletonClass_snd_map_prodMap C.measure measurable_id
        (Real.continuous_exp.comp continuous_neg).measurable
        (Real.exp_injective.comp neg_injective)) = Copula.flipSnd C := by
    simpa only [C.sklarCopula_measure] using
      sklarCopula_map_prodMap_of_strictMono_strictAnti C.measure strictMono_id strictAnti_exp_neg
  rw [hsklar, Copula.flipSnd_apply, C.sklarCopula_measure]
  intro heq; have huv : (u : ℝ) = (v : ℝ) := by linarith
  exact absurd huv (by change (1 / 4 : ℝ) ≠ 3 / 4; norm_num)

end Papers.arxiv_2311_08061

end

end
