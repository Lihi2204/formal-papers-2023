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

public import PaperLib.Probability.Copula.Measure
public import PaperLib.Statistics.Dependence.Quadrant.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Smooth Parametric Copula Families, Densities, and Concordance Orderings

This module constructs the smooth parametric bivariate copula families studied in Saha and Kayal
(`arXiv:2311.08061v1`) as bundled `ProbabilityTheory.Copula` objects, together with continuous
Lebesgue densities, concordance monotonicity, positive and negative quadrant dependence
(`PQD` / `NQD`), parameter-domain sharpness counterexamples, and non-negative absolutely
continuous random-vector realizations on `(0, 1)²`.

## Main declarations

* `Papers.«arxiv-2311.08061».isCopula_of_double_integral`,
  `Papers.«arxiv-2311.08061».isCopula_of_hasDensity`,
  `Papers.«arxiv-2311.08061».Copula.ae_nonneg_measure`,
  `Papers.«arxiv-2311.08061».Copula.absolutelyContinuous_fst_measure`,
  `Papers.«arxiv-2311.08061».Copula.absolutelyContinuous_snd_measure`,
  `Papers.«arxiv-2311.08061».Copula.isPosQuadrantDep_measure_iff`,
  `Papers.«arxiv-2311.08061».Copula.isNegQuadrantDep_measure_iff`: smooth-density copula
  builder, non-negative absolutely continuous coordinate realizations under `C.measure`, and
  `PQD`/`NQD` characterizations of `C.measure`.
* `Papers.«arxiv-2311.08061».iteratedFgmFun`, `Papers.«arxiv-2311.08061».iteratedFgmDensity`,
  `Papers.«arxiv-2311.08061».Copula.iteratedFgm`,
  `Papers.«arxiv-2311.08061».not_isCopula_iteratedFgmFun_neg_one_neg_one`: iterated FGM copula,
  density, reduction to `ProbabilityTheory.Copula.fgm`, and sharpness of `0 ≤ 1 + α + β`.
* `Papers.«arxiv-2311.08061».nelsenPolyFun`, `Papers.«arxiv-2311.08061».nelsenPolyDensity`,
  `Papers.«arxiv-2311.08061».Copula.nelsenPoly`, `Papers.«arxiv-2311.08061».Copula.nelsenPoly_mono`:
  Nelsen's polynomial copula on `[-1 / 2, 1 / 4]`, continuous density, concordance ordering, and
  `PQD`/`NQD`.
* `Papers.«arxiv-2311.08061».extendedFgmFun`, `Papers.«arxiv-2311.08061».Copula.extendedFgm`,
  `Papers.«arxiv-2311.08061».Copula.extendedFgm_anti_left`,
  `Papers.«arxiv-2311.08061».not_isCopula_extendedFgmFun_half_half`: extended FGM copula (`1 ≤ p`,
  `|θ| ≤ 1`), `p`-antitonicity for `0 ≤ θ`, and sharpness for `0 < p < 1`.

## Source correspondence

* Section 1 (standing non-negative absolutely continuous RV model):
  `absolutelyContinuous_unitUniformMeasure`, `Copula.ae_mem_Ioo_measure`,
  `Copula.ae_nonneg_measure`, `Copula.absolutelyContinuous_fst_measure`,
  `Copula.absolutelyContinuous_snd_measure`.
* Table 1 (`\label{tb1}`) and Table 2: `Copula.iteratedFgm`, `Copula.nelsenPoly`,
  `Copula.extendedFgm`.
* Section 5 (`\label{eq5.1}`, `\label{ex5.1}`): `Copula.extendedFgm_anti_left`,
  `Copula.extendedFgm_le_fgm`.

-/

public section

noncomputable section

namespace Papers.arxiv_2311_08061

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open ProbabilityTheory.Copula

/-! ### 1. Smooth-Density Copula Builder and Copula Measure Realizations -/

/-- `unitUniformMeasure` is absolutely continuous with respect to Lebesgue measure `volume`. -/
theorem absolutelyContinuous_unitUniformMeasure :
    Measure.AbsolutelyContinuous unitUniformMeasure volume :=
  unitUniformMeasure_def ▸ Measure.absolutelyContinuous_of_le Measure.restrict_le_self

namespace Copula

/-- Almost every point under `C.measure` lies in the open unit square `(0, 1) × (0, 1)`. -/
theorem ae_mem_Ioo_measure (C : Copula) :
    ∀ᵐ z ∂C.measure, z.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ z.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ z ∂C.measure, z.1 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioo).mp ?_
    change ∀ᵐ x ∂C.measure.fst, x ∈ Set.Ioo (0 : ℝ) 1
    rw [C.fst_measure]; exact ae_mem_Ioo_unitUniformMeasure
  have h2 : ∀ᵐ z ∂C.measure, z.2 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioo).mp ?_
    change ∀ᵐ y ∂C.measure.snd, y ∈ Set.Ioo (0 : ℝ) 1
    rw [C.snd_measure]; exact ae_mem_Ioo_unitUniformMeasure
  exact h1.and h2

/-- Almost every point under `C.measure` has non-negative coordinates (`0 ≤ z.1 ∧ 0 ≤ z.2`). -/
theorem ae_nonneg_measure (C : Copula) : ∀ᵐ z ∂C.measure, 0 ≤ z.1 ∧ 0 ≤ z.2 :=
  C.ae_mem_Icc_measure.mono fun _ hz ↦ ⟨hz.1.1, hz.2.1⟩

/-- The first marginal `C.measure.fst` is absolutely continuous with respect to Lebesgue measure. -/
theorem absolutelyContinuous_fst_measure (C : Copula) :
    Measure.AbsolutelyContinuous C.measure.fst volume :=
  C.fst_measure ▸ absolutelyContinuous_unitUniformMeasure

/-- The second marginal `C.measure.snd` is absolutely continuous with respect to Lebesgue
measure. -/
theorem absolutelyContinuous_snd_measure (C : Copula) :
    Measure.AbsolutelyContinuous C.measure.snd volume :=
  C.snd_measure ▸ absolutelyContinuous_unitUniformMeasure

/-- `C.measure` is positively quadrant dependent iff `C` dominates `Copula.indep`. -/
theorem isPosQuadrantDep_measure_iff (C : Copula) :
    IsPosQuadrantDep C.measure ↔ ProbabilityTheory.Copula.indep ≤ C := by
  rw [isPosQuadrantDep_iff_indep_le_sklarCopula, C.sklarCopula_measure]

/-- `C.measure` is negatively quadrant dependent iff `C` is dominated by `Copula.indep`. -/
theorem isNegQuadrantDep_measure_iff (C : Copula) :
    IsNegQuadrantDep C.measure ↔ C ≤ ProbabilityTheory.Copula.indep := by
  rw [isNegQuadrantDep_iff_sklarCopula_le_indep, C.sklarCopula_measure]

@[simp] theorem swap_mix (t : unitInterval) (C₁ C₂ : Copula) :
    (ProbabilityTheory.Copula.mix t C₁ C₂).swap =
      ProbabilityTheory.Copula.mix t C₁.swap C₂.swap := by
  ext u v; simp only [swap_apply, mix_apply]

@[simp] theorem survival_mix (t : unitInterval) (C₁ C₂ : Copula) :
    (ProbabilityTheory.Copula.mix t C₁ C₂).survival =
      ProbabilityTheory.Copula.mix t C₁.survival C₂.survival := by
  ext u v; simp only [survival_apply, mix_apply]; ring

@[simp] theorem swap_fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (ProbabilityTheory.Copula.fgm θ hθ).swap = ProbabilityTheory.Copula.fgm θ hθ := by
  ext u v; simp only [swap_apply, fgm_apply]; ring

/-- The Farlie–Gumbel–Morgenstern copula is radially symmetric (`(fgm θ hθ).survival = fgm θ hθ`).
-/
@[simp] theorem survival_fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (ProbabilityTheory.Copula.fgm θ hθ).survival = ProbabilityTheory.Copula.fgm θ hθ := by
  ext u v; simp only [survival_apply, fgm_apply, unitInterval.coe_symm_eq]; ring

@[simp] theorem fgm_zero (h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) :
    ProbabilityTheory.Copula.fgm 0 h0 = ProbabilityTheory.Copula.indep := by
  ext u v; simp

/-- Positive concordance ordering of the Farlie–Gumbel–Morgenstern family in `θ`. -/
theorem fgm_mono {θ₁ θ₂ : ℝ} {h₁ : θ₁ ∈ Set.Icc (-1 : ℝ) 1} {h₂ : θ₂ ∈ Set.Icc (-1 : ℝ) 1}
    (h12 : θ₁ ≤ θ₂) : ProbabilityTheory.Copula.fgm θ₁ h₁ ≤ ProbabilityTheory.Copula.fgm θ₂ h₂ :=
  fun u v ↦ by
  have hprod : 0 ≤ (u : ℝ) * v * (1 - u) * (1 - v) :=
    mul_nonneg (mul_nonneg (mul_nonneg (unitInterval.nonneg u) (unitInterval.nonneg v))
      (unitInterval.one_sub_nonneg u)) (unitInterval.one_sub_nonneg v)
  have hsub : ProbabilityTheory.Copula.fgm θ₂ h₂ u v - ProbabilityTheory.Copula.fgm θ₁ h₁ u v =
      (θ₂ - θ₁) * ((u : ℝ) * v * (1 - u) * (1 - v)) := by simp only [fgm_apply]; ring
  linarith [mul_nonneg (sub_nonneg.mpr h12) hprod]

/-- For `0 ≤ θ`, `fgm θ hθ` dominates `indep` (`PQD`). -/
theorem indep_le_fgm {θ : ℝ} {hθ : θ ∈ Set.Icc (-1 : ℝ) 1} (h0 : 0 ≤ θ) :
    ProbabilityTheory.Copula.indep ≤ ProbabilityTheory.Copula.fgm θ hθ := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  rw [← fgm_zero h0_mem]; exact fgm_mono h0

/-- For `θ ≤ 0`, `fgm θ hθ` is dominated by `indep` (`NQD`). -/
theorem fgm_le_indep {θ : ℝ} {hθ : θ ∈ Set.Icc (-1 : ℝ) 1} (h0 : θ ≤ 0) :
    ProbabilityTheory.Copula.fgm θ hθ ≤ ProbabilityTheory.Copula.indep := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  rw [← fgm_zero h0_mem]; exact fgm_mono h0

end Copula

private lemma integral_cubic (c₀ c₁ c₂ c₃ b : ℝ) :
    (∫ t in (0 : ℝ)..b, (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3)) =
      c₀ * b + c₁ / 2 * b ^ 2 + c₂ / 3 * b ^ 3 + c₃ / 4 * b ^ 4 := by
  have h₀ : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume 0 b := intervalIntegrable_const
  have hid : IntervalIntegrable (fun t : ℝ ↦ c₁ * t) volume 0 b :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₁ * t).intervalIntegrable 0 b
  have h₁ : IntervalIntegrable (fun t : ℝ ↦ c₀ + c₁ * t) volume 0 b := h₀.add hid
  have h₂ : IntervalIntegrable (fun t : ℝ ↦ c₂ * t ^ 2) volume 0 b :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₂ * t ^ 2).intervalIntegrable 0 b
  have h₃ : IntervalIntegrable (fun t : ℝ ↦ c₃ * t ^ 3) volume 0 b :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₃ * t ^ 3).intervalIntegrable 0 b
  rw [intervalIntegral.integral_add (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_add h₀ hid, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow]
  simp only [smul_eq_mul]; ring

/-- Planar rectangle increment of an iterated integral `∫ x in 0..u, ∫ y in 0..v, c (x, y)` of a
continuous kernel `c : ℝ × ℝ → ℝ` equals `∫ x in u₁..u₂, ∫ y in v₁..v₂, c (x, y)`. -/
theorem rectVol_eq_double_integral {F : unitInterval → unitInterval → ℝ} {c : ℝ × ℝ → ℝ}
    (hc_cont : Continuous c)
    (hF : ∀ u v : unitInterval, F u v = ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, c (x, y))
    (u₁ u₂ v₁ v₂ : unitInterval) :
    F u₂ v₂ - F u₂ v₁ - F u₁ v₂ + F u₁ v₁ =
      ∫ x in (u₁ : ℝ)..u₂, ∫ y in (v₁ : ℝ)..v₂, c (x, y) := by
  let g : ℝ → ℝ → ℝ := fun v x ↦ ∫ y in (0 : ℝ)..v, c (x, y)
  have hg_cont : ∀ v : ℝ, Continuous (g v) := fun v ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ c (x, y)) hc_cont 0 v
  have hg_sub : ∀ x : ℝ, g v₂ x - g v₁ x = ∫ y in (v₁ : ℝ)..v₂, c (x, y) := fun x ↦ by
    have hcx : Continuous (fun y ↦ c (x, y)) := hc_cont.comp (continuous_const.prodMk continuous_id)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hcx.intervalIntegrable (μ := volume) 0 v₁) (hcx.intervalIntegrable (μ := volume) v₁ v₂)
    dsimp only [g]; rw [← hadj]; ring
  have hu_adj : ∀ v : ℝ,
      (∫ x in (0 : ℝ)..u₂, g v x) - (∫ x in (0 : ℝ)..u₁, g v x) = ∫ x in (u₁ : ℝ)..u₂, g v x :=
    fun v ↦ by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hg_cont v).intervalIntegrable (μ := volume) 0 u₁)
        ((hg_cont v).intervalIntegrable (μ := volume) u₁ u₂)
      rw [← hadj]; ring
  calc
    F u₂ v₂ - F u₂ v₁ - F u₁ v₂ + F u₁ v₁
        = ((∫ x in (0 : ℝ)..u₂, g v₂ x) - (∫ x in (0 : ℝ)..u₁, g v₂ x)) -
            ((∫ x in (0 : ℝ)..u₂, g v₁ x) - (∫ x in (0 : ℝ)..u₁, g v₁ x)) := by
          simp only [hF, g]; ring
    _ = (∫ x in (u₁ : ℝ)..u₂, g v₂ x) - (∫ x in (u₁ : ℝ)..u₂, g v₁ x) := by rw [hu_adj, hu_adj]
    _ = ∫ x in (u₁ : ℝ)..u₂, (g v₂ x - g v₁ x) :=
          (intervalIntegral.integral_sub ((hg_cont v₂).intervalIntegrable (μ := volume) u₁ u₂)
            ((hg_cont v₁).intervalIntegrable (μ := volume) u₁ u₂)).symm
    _ = ∫ x in (u₁ : ℝ)..u₂, ∫ y in (v₁ : ℝ)..v₂, c (x, y) := by simp_rw [hg_sub]

/-- **Smooth-density copula criterion (`unitInterval` form)**: if `F` has uniform margins at `1`
and equals `∫ x in 0..u, ∫ y in 0..v, c (x, y)` for continuous `c ≥ 0` on `[0, 1]²`, then
`IsCopula F`. -/
theorem isCopula_of_hasDensity {F : unitInterval → unitInterval → ℝ} {c : ℝ × ℝ → ℝ}
    (h1r : ∀ u : unitInterval, F u 1 = u) (h1l : ∀ v : unitInterval, F 1 v = v)
    (hc_cont : Continuous c)
    (hc_nn : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, 0 ≤ c z)
    (hF : ∀ u v : unitInterval, F u v = ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, c (x, y)) :
    IsCopula F := by
  rw [isCopula_iff]
  refine ⟨fun u ↦ by rw [hF u 0]; simp, fun v ↦ by rw [hF 0 v]; simp, h1r, h1l,
    fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
  rw [rectVol_eq_double_integral hc_cont hF]
  exact intervalIntegral.integral_nonneg hu fun x hx ↦
    intervalIntegral.integral_nonneg hv fun y hy ↦ hc_nn (x, y)
      ⟨⟨(unitInterval.nonneg u₁).trans hx.1, hx.2.trans (unitInterval.le_one u₂)⟩,
       ⟨(unitInterval.nonneg v₁).trans hy.1, hy.2.trans (unitInterval.le_one v₂)⟩⟩

/-- **Smooth-density copula criterion (`ℝ → ℝ → ℝ` form)**: if `F : ℝ → ℝ → ℝ` and continuous
`c : ℝ × ℝ → ℝ` satisfy the copula boundary conditions, `0 ≤ c` on `[0, 1]²`, and
`F u v = ∫ x in 0..u, ∫ y in 0..v, c (x, y)` on `unitInterval`, then
`fun u v : unitInterval ↦ F u v` satisfies `IsCopula`. -/
theorem isCopula_of_double_integral {F : ℝ → ℝ → ℝ} {c : ℝ × ℝ → ℝ}
    (h0r : ∀ x : ℝ, F x 0 = 0) (h0l : ∀ y : ℝ, F 0 y = 0)
    (h1r : ∀ u : unitInterval, F u 1 = u) (h1l : ∀ v : unitInterval, F 1 v = v)
    (hc_cont : Continuous c)
    (hc_nn : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, 0 ≤ c z)
    (hF : ∀ u v : unitInterval, F u v = ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, c (x, y)) :
    IsCopula (fun u v : unitInterval ↦ F u v) :=
  isCopula_iff.mpr ⟨fun u ↦ h0r u, fun v ↦ h0l v, h1r, h1l,
    (isCopula_iff.mp (isCopula_of_hasDensity h1r h1l hc_cont hc_nn hF)).2.2.2.2⟩

/-! ### 2. Iterated Farlie–Gumbel–Morgenstern (FGM) Copula -/

/-- Underlying polynomial function of the **iterated FGM family**:
`u v (1 + α (1 - u)(1 - v) + β u v (1 - u)(1 - v))`. -/
def iteratedFgmFun (α β : ℝ) (u v : unitInterval) : ℝ :=
  (u : ℝ) * v * (1 + α * (1 - u) * (1 - v) + β * u * v * (1 - u) * (1 - v))

theorem iteratedFgmFun_def (α β : ℝ) :
    iteratedFgmFun α β = fun u v : unitInterval ↦
      (u : ℝ) * v * (1 + α * (1 - u) * (1 - v) + β * u * v * (1 - u) * (1 - v)) := (rfl)

@[simp, grind =] theorem iteratedFgmFun_apply (α β : ℝ) (u v : unitInterval) :
    iteratedFgmFun α β u v =
      (u : ℝ) * v * (1 + α * (1 - u) * (1 - v) + β * u * v * (1 - u) * (1 - v)) := (rfl)

/-- Continuous planar density of the **iterated FGM copula**:
`c(x, y) = 1 + α (1 - 2x)(1 - 2y) + β x y (2 - 3x)(2 - 3y)`. -/
def iteratedFgmDensity (α β : ℝ) (z : ℝ × ℝ) : ℝ :=
  1 + α * (1 - 2 * z.1) * (1 - 2 * z.2) + β * z.1 * z.2 * (2 - 3 * z.1) * (2 - 3 * z.2)

theorem iteratedFgmDensity_def (α β : ℝ) :
    iteratedFgmDensity α β = fun z : ℝ × ℝ ↦
      1 + α * (1 - 2 * z.1) * (1 - 2 * z.2) + β * z.1 * z.2 * (2 - 3 * z.1) * (2 - 3 * z.2) :=
  (rfl)

@[simp, grind =] theorem iteratedFgmDensity_apply (α β : ℝ) (z : ℝ × ℝ) :
    iteratedFgmDensity α β z =
      1 + α * (1 - 2 * z.1) * (1 - 2 * z.2) + β * z.1 * z.2 * (2 - 3 * z.1) * (2 - 3 * z.2) :=
  (rfl)

/-- Continuity of `iteratedFgmDensity` on `ℝ × ℝ`. -/
@[fun_prop] theorem continuous_iteratedFgmDensity (α β : ℝ) :
    Continuous (iteratedFgmDensity α β) := by
  rw [iteratedFgmDensity_def]; fun_prop

/-- Double-integral representation of `iteratedFgmFun` via `iteratedFgmDensity`. -/
theorem iteratedFgmFun_eq_integral_density (α β : ℝ) (u v : unitInterval) :
    iteratedFgmFun α β u v =
      ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, iteratedFgmDensity α β (x, y) := by
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..v, iteratedFgmDensity α β (x, y)) =
      ((v : ℝ) + α * ((v : ℝ) - (v : ℝ) ^ 2)) +
        (-2 * α * ((v : ℝ) - (v : ℝ) ^ 2) + 2 * β * ((v : ℝ) ^ 2 - (v : ℝ) ^ 3)) * x +
        (-3 * β * ((v : ℝ) ^ 2 - (v : ℝ) ^ 3)) * x ^ 2 + 0 * x ^ 3 := fun x ↦ by
    have hfun : (fun y : ℝ ↦ iteratedFgmDensity α β (x, y)) = fun y ↦
        (1 + α * (1 - 2 * x)) + (-2 * α * (1 - 2 * x) + 2 * β * x * (2 - 3 * x)) * y +
          (-3 * β * x * (2 - 3 * x)) * y ^ 2 + 0 * y ^ 3 := by
      ext y; simp only [iteratedFgmDensity_apply]; ring
    rw [hfun, integral_cubic]; ring
  simp_rw [hinner, integral_cubic, iteratedFgmFun_apply]; ring

private lemma exists_iteratedFgm_weights {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∃ w₁ w₂ w₃ w₄ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ 0 ≤ w₄ ∧ w₁ + w₂ + w₃ + w₄ = 1 ∧
      -w₁ - (2 / 3) * w₂ + (2 / 3) * w₃ + w₄ = 1 - 2 * u ∧
      -w₁ + (1 / 3) * w₂ + (1 / 3) * w₃ = u * (2 - 3 * u) := by
  rcases le_total u (1 / 5) with hu5 | hu5
  · exact ⟨u ^ 2, 0, 6 * u * (1 - u), (1 - u) * (1 - 5 * u), sq_nonneg u, le_rfl,
      by nlinarith [hu.1, hu.2], by nlinarith [hu.2, hu5], by ring, by ring, by ring⟩
  · exact ⟨(1 - 3 * u) ^ 2 / 4, (9 / 16) * (1 - u) * (5 * u - 1),
      (3 / 16) * (1 - u) * (7 - 3 * u), 0, by positivity, by nlinarith [hu.2, hu5],
      by nlinarith [hu.1, hu.2], le_rfl, by ring, by ring, by ring⟩

/-- Non-negativity of `iteratedFgmDensity α β` on `[0, 1] × [0, 1]` when `α, β ∈ [-1, 1]` and
`0 ≤ 1 + α + β`. -/
theorem iteratedFgmDensity_nonneg {α β : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hβ : β ∈ Set.Icc (-1 : ℝ) 1) (hαβ : 0 ≤ 1 + α + β) {z : ℝ × ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    0 ≤ iteratedFgmDensity α β z := by
  obtain ⟨w₁, w₂, w₃, w₄, hw₁, hw₂, hw₃, hw₄, hw_sum, hfx, hgx⟩ :=
    exists_iteratedFgm_weights hz.1
  obtain ⟨v₁, v₂, v₃, v₄, hv₁, hv₂, hv₃, hv₄, hv_sum, hfy, hgy⟩ :=
    exists_iteratedFgm_weights hz.2
  have hrew : iteratedFgmDensity α β z =
      (w₁ + w₂ + w₃ + w₄) * (v₁ + v₂ + v₃ + v₄) +
        α * (-w₁ - 2 / 3 * w₂ + 2 / 3 * w₃ + w₄) * (-v₁ - 2 / 3 * v₂ + 2 / 3 * v₃ + v₄) +
        β * (-w₁ + 1 / 3 * w₂ + 1 / 3 * w₃) * (-v₁ + 1 / 3 * v₂ + 1 / 3 * v₃) := by
    rw [hfx, hfy, hgx, hgy, hw_sum, hv_sum, iteratedFgmDensity_apply]; ring
  have hexp : iteratedFgmDensity α β z =
      (w₁ * v₁ * (1 + α + β) + w₁ * v₂ * (1 + 2 / 3 * α - 1 / 3 * β) +
        w₁ * v₃ * (1 - 2 / 3 * α - 1 / 3 * β) + w₁ * v₄ * (1 - α)) +
      (w₂ * v₁ * (1 + 2 / 3 * α - 1 / 3 * β) + w₂ * v₂ * (1 + 4 / 9 * α + 1 / 9 * β) +
        w₂ * v₃ * (1 - 4 / 9 * α + 1 / 9 * β) + w₂ * v₄ * (1 - 2 / 3 * α)) +
      (w₃ * v₁ * (1 - 2 / 3 * α - 1 / 3 * β) + w₃ * v₂ * (1 - 4 / 9 * α + 1 / 9 * β) +
        w₃ * v₃ * (1 + 4 / 9 * α + 1 / 9 * β) + w₃ * v₄ * (1 + 2 / 3 * α)) +
      (w₄ * v₁ * (1 - α) + w₄ * v₂ * (1 - 2 / 3 * α) +
        w₄ * v₃ * (1 + 2 / 3 * α) + w₄ * v₄ * (1 + α)) := by rw [hrew]; ring
  rw [hexp]
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hw₁ hv₁) hαβ)
      (mul_nonneg (mul_nonneg hw₁ hv₂) (by linarith [hα.1, hβ.2])))
      (mul_nonneg (mul_nonneg hw₁ hv₃) (by linarith [hα.2, hβ.2])))
      (mul_nonneg (mul_nonneg hw₁ hv₄) (by linarith [hα.2]))
  · exact add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg hw₂ hv₁) (by linarith [hα.1, hβ.2]))
      (mul_nonneg (mul_nonneg hw₂ hv₂) (by linarith [hα.1, hβ.1])))
      (mul_nonneg (mul_nonneg hw₂ hv₃) (by linarith [hα.2, hβ.1])))
      (mul_nonneg (mul_nonneg hw₂ hv₄) (by linarith [hα.2]))
  · exact add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg hw₃ hv₁) (by linarith [hα.2, hβ.2]))
      (mul_nonneg (mul_nonneg hw₃ hv₂) (by linarith [hα.2, hβ.1])))
      (mul_nonneg (mul_nonneg hw₃ hv₃) (by linarith [hα.1, hβ.1])))
      (mul_nonneg (mul_nonneg hw₃ hv₄) (by linarith [hα.1]))
  · exact add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg hw₄ hv₁) (by linarith [hα.2]))
      (mul_nonneg (mul_nonneg hw₄ hv₂) (by linarith [hα.2])))
      (mul_nonneg (mul_nonneg hw₄ hv₃) (by linarith [hα.1])))
      (mul_nonneg (mul_nonneg hw₄ hv₄) (by linarith [hα.1]))

/-- `iteratedFgmFun α β` satisfies `IsCopula` when `α, β ∈ [-1, 1]` and `0 ≤ 1 + α + β`. -/
theorem isCopula_iteratedFgmFun {α β : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hβ : β ∈ Set.Icc (-1 : ℝ) 1) (hαβ : 0 ≤ 1 + α + β) : IsCopula (iteratedFgmFun α β) :=
  isCopula_of_hasDensity (fun _ ↦ by simp) (fun _ ↦ by simp) (continuous_iteratedFgmDensity α β)
    (fun _ hz ↦ iteratedFgmDensity_nonneg hα hβ hαβ hz) (iteratedFgmFun_eq_integral_density α β)

/-- Sharpness of `0 ≤ 1 + α + β`: at `α = -1, β = -1`, `iteratedFgmFun (-1) (-1)` has negative
rectangle volume on `[7 / 8, 1]²` and hence fails `IsCopula`. -/
theorem not_isCopula_iteratedFgmFun_neg_one_neg_one : ¬ IsCopula (iteratedFgmFun (-1) (-1)) := by
  intro hC
  let w : unitInterval := ⟨7 / 8, by norm_num, by norm_num⟩
  have hrect := (isCopula_iff.mp hC).2.2.2.2 (unitInterval.le_one' (t := w))
    (unitInterval.le_one' (t := w))
  simp only [iteratedFgmFun_apply, w, Icc.coe_one] at hrect; norm_num at hrect

namespace Copula

/-- The **iterated Farlie–Gumbel–Morgenstern (FGM) copula**
`C_{α, β}(u, v) = u v (1 + α (1 - u)(1 - v) + β u v (1 - u)(1 - v))` for `α, β ∈ [-1, 1]` with
`0 ≤ 1 + α + β`. -/
def iteratedFgm (α β : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hβ : β ∈ Set.Icc (-1 : ℝ) 1)
    (hαβ : 0 ≤ 1 + α + β) : Copula :=
  ofIsCopula (iteratedFgmFun α β) (isCopula_iteratedFgmFun hα hβ hαβ)

theorem iteratedFgm_def (α β : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hβ : β ∈ Set.Icc (-1 : ℝ) 1)
    (hαβ : 0 ≤ 1 + α + β) :
    iteratedFgm α β hα hβ hαβ =
      ofIsCopula (iteratedFgmFun α β) (isCopula_iteratedFgmFun hα hβ hαβ) := (rfl)

@[simp, grind =] theorem iteratedFgm_apply (α β : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hβ : β ∈ Set.Icc (-1 : ℝ) 1) (hαβ : 0 ≤ 1 + α + β) (u v : unitInterval) :
    iteratedFgm α β hα hβ hαβ u v =
      (u : ℝ) * v * (1 + α * (1 - u) * (1 - v) + β * u * v * (1 - u) * (1 - v)) := by
  rw [iteratedFgm_def, ofIsCopula_apply, iteratedFgmFun_apply]

/-- Double-integral density representation of `Copula.iteratedFgm`. -/
theorem iteratedFgm_eq_integral_density (α β : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hβ : β ∈ Set.Icc (-1 : ℝ) 1) (hαβ : 0 ≤ 1 + α + β) (u v : unitInterval) :
    iteratedFgm α β hα hβ hαβ u v =
      ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, iteratedFgmDensity α β (x, y) := by
  rw [iteratedFgm_def, ofIsCopula_apply]; exact iteratedFgmFun_eq_integral_density α β u v

@[simp] theorem swap_iteratedFgm (α β : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hβ : β ∈ Set.Icc (-1 : ℝ) 1) (hαβ : 0 ≤ 1 + α + β) :
    (iteratedFgm α β hα hβ hαβ).swap = iteratedFgm α β hα hβ hαβ := by
  ext u v; simp only [swap_apply, iteratedFgm_apply]; ring

/-- Setting `β = 0` in `Copula.iteratedFgm` recovers `ProbabilityTheory.Copula.fgm α hα`. -/
@[simp] theorem iteratedFgm_zero_right (α : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hβ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) (hαβ : 0 ≤ 1 + α + 0) :
    iteratedFgm α 0 hα hβ hαβ = ProbabilityTheory.Copula.fgm α hα := by
  ext u v; simp only [iteratedFgm_apply, fgm_apply]; ring

/-- At `(α, β) = (0, 0)`, `Copula.iteratedFgm` reduces to `ProbabilityTheory.Copula.indep`. -/
theorem iteratedFgm_zero_zero (hα : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    (hβ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) (hαβ : 0 ≤ 1 + (0 : ℝ) + 0) :
    iteratedFgm 0 0 hα hβ hαβ = ProbabilityTheory.Copula.indep := by simp

/-- Concordance monotonicity of `Copula.iteratedFgm` in `(α, β)`. -/
theorem iteratedFgm_mono {α₁ α₂ β₁ β₂ : ℝ} {hα₁ : α₁ ∈ Set.Icc (-1 : ℝ) 1}
    {hα₂ : α₂ ∈ Set.Icc (-1 : ℝ) 1} {hβ₁ : β₁ ∈ Set.Icc (-1 : ℝ) 1}
    {hβ₂ : β₂ ∈ Set.Icc (-1 : ℝ) 1} {h₁ : 0 ≤ 1 + α₁ + β₁} {h₂ : 0 ≤ 1 + α₂ + β₂}
    (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) :
    iteratedFgm α₁ β₁ hα₁ hβ₁ h₁ ≤ iteratedFgm α₂ β₂ hα₂ hβ₂ h₂ := fun u v ↦ by
  have hp : 0 ≤ (u : ℝ) * v * (1 - u) * (1 - v) :=
    mul_nonneg (mul_nonneg (mul_nonneg (unitInterval.nonneg u) (unitInterval.nonneg v))
      (unitInterval.one_sub_nonneg u)) (unitInterval.one_sub_nonneg v)
  have hq : 0 ≤ (u : ℝ) * v * ((u : ℝ) * v * (1 - u) * (1 - v)) :=
    mul_nonneg (mul_nonneg (unitInterval.nonneg u) (unitInterval.nonneg v)) hp
  have hdiff : iteratedFgm α₂ β₂ hα₂ hβ₂ h₂ u v - iteratedFgm α₁ β₁ hα₁ hβ₁ h₁ u v =
      (α₂ - α₁) * ((u : ℝ) * v * (1 - u) * (1 - v)) +
        (β₂ - β₁) * ((u : ℝ) * v * ((u : ℝ) * v * (1 - u) * (1 - v))) := by
    simp only [iteratedFgm_apply]; ring
  linarith [mul_nonneg (sub_nonneg.mpr hα) hp, mul_nonneg (sub_nonneg.mpr hβ) hq]

/-- For `0 ≤ α` and `0 ≤ β`, `Copula.iteratedFgm` dominates `indep` (`PQD`). -/
theorem indep_le_iteratedFgm {α β : ℝ} {hα : α ∈ Set.Icc (-1 : ℝ) 1}
    {hβ : β ∈ Set.Icc (-1 : ℝ) 1} {hαβ : 0 ≤ 1 + α + β} (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) :
    ProbabilityTheory.Copula.indep ≤ iteratedFgm α β hα hβ hαβ := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  rw [← iteratedFgm_zero_zero h0_mem h0_mem (by norm_num)]; exact iteratedFgm_mono hα0 hβ0

/-- For `α ≤ 0` and `β ≤ 0`, `Copula.iteratedFgm` is dominated by `indep` (`NQD`). -/
theorem iteratedFgm_le_indep {α β : ℝ} {hα : α ∈ Set.Icc (-1 : ℝ) 1}
    {hβ : β ∈ Set.Icc (-1 : ℝ) 1} {hαβ : 0 ≤ 1 + α + β} (hα0 : α ≤ 0) (hβ0 : β ≤ 0) :
    iteratedFgm α β hα hβ hαβ ≤ ProbabilityTheory.Copula.indep := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  rw [← iteratedFgm_zero_zero h0_mem h0_mem (by norm_num)]; exact iteratedFgm_mono hα0 hβ0

end Copula

/-! ### 3. Nelsen's Polynomial Copula -/

/-- Underlying polynomial function of **Nelsen's polynomial copula**:
`u v (1 + 2 α (1 - u)(1 - v)(1 + u + v - 2 u v))`. -/
def nelsenPolyFun (α : ℝ) (u v : unitInterval) : ℝ :=
  (u : ℝ) * v * (1 + 2 * α * (1 - u) * (1 - v) * (1 + u + v - 2 * u * v))

theorem nelsenPolyFun_def (α : ℝ) :
    nelsenPolyFun α = fun u v : unitInterval ↦
      (u : ℝ) * v * (1 + 2 * α * (1 - u) * (1 - v) * (1 + u + v - 2 * u * v)) := (rfl)

@[simp, grind =] theorem nelsenPolyFun_apply (α : ℝ) (u v : unitInterval) :
    nelsenPolyFun α u v =
      (u : ℝ) * v * (1 + 2 * α * (1 - u) * (1 - v) * (1 + u + v - 2 * u * v)) := (rfl)

/-- Continuous planar density of **Nelsen's polynomial copula**:
`c_α(x, y) = 1 + (α / 4) (12 (1 - 2x)(1 - 2y) - (1 - 3(1 - 2x)²)(1 - 3(1 - 2y)²))`. -/
def nelsenPolyDensity (α : ℝ) (z : ℝ × ℝ) : ℝ :=
  1 + (α / 4) *
    (12 * (1 - 2 * z.1) * (1 - 2 * z.2) -
      (1 - 3 * (1 - 2 * z.1) ^ 2) * (1 - 3 * (1 - 2 * z.2) ^ 2))

theorem nelsenPolyDensity_def (α : ℝ) :
    nelsenPolyDensity α = fun z : ℝ × ℝ ↦
      1 + (α / 4) * (12 * (1 - 2 * z.1) * (1 - 2 * z.2) -
        (1 - 3 * (1 - 2 * z.1) ^ 2) * (1 - 3 * (1 - 2 * z.2) ^ 2)) := (rfl)

@[simp, grind =] theorem nelsenPolyDensity_apply (α : ℝ) (z : ℝ × ℝ) :
    nelsenPolyDensity α z =
      1 + (α / 4) * (12 * (1 - 2 * z.1) * (1 - 2 * z.2) -
        (1 - 3 * (1 - 2 * z.1) ^ 2) * (1 - 3 * (1 - 2 * z.2) ^ 2)) := (rfl)

/-- Continuity of `nelsenPolyDensity` on `ℝ × ℝ`. -/
@[fun_prop] theorem continuous_nelsenPolyDensity (α : ℝ) : Continuous (nelsenPolyDensity α) := by
  rw [nelsenPolyDensity_def]; fun_prop

/-- Double-integral representation of `nelsenPolyFun` via `nelsenPolyDensity`. -/
theorem nelsenPolyFun_eq_integral_density (α : ℝ) (u v : unitInterval) :
    nelsenPolyFun α u v =
      ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, nelsenPolyDensity α (x, y) := by
  let a₁ : ℝ := (v : ℝ) - (v : ℝ) ^ 2
  let a₂ : ℝ := -2 * (v : ℝ) + 6 * (v : ℝ) ^ 2 - 4 * (v : ℝ) ^ 3
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..v, nelsenPolyDensity α (x, y)) =
      ((v : ℝ) + (α / 4) * (12 * a₁ + 2 * a₂)) + ((α / 4) * (-24 * a₁ - 12 * a₂)) * x +
        ((α / 4) * (12 * a₂)) * x ^ 2 + 0 * x ^ 3 := fun x ↦ by
    have hfun : (fun y : ℝ ↦ nelsenPolyDensity α (x, y)) = fun y ↦
        (1 + (α / 4) * (12 * (1 - 2 * x) + 2 * (1 - 3 * (1 - 2 * x) ^ 2))) +
          ((α / 4) * (-24 * (1 - 2 * x) - 12 * (1 - 3 * (1 - 2 * x) ^ 2))) * y +
          ((α / 4) * (12 * (1 - 3 * (1 - 2 * x) ^ 2))) * y ^ 2 + 0 * y ^ 3 := by
      ext y; simp only [nelsenPolyDensity_apply]; ring
    rw [hfun, integral_cubic]; dsimp only [a₁, a₂]; ring
  simp_rw [hinner, integral_cubic, a₁, a₂, nelsenPolyFun_apply]; ring

/-- Non-negativity of `nelsenPolyDensity α` on `[0, 1] × [0, 1]` for all `α ∈ [-1 / 2, 1 / 4]`. -/
theorem nelsenPolyDensity_nonneg {α : ℝ} (hα : α ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4))
    {z : ℝ × ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    0 ≤ nelsenPolyDensity α z := by
  let X : ℝ := 1 - 2 * z.1
  let Y : ℝ := 1 - 2 * z.2
  let S : ℝ := 12 * X * Y - (1 - 3 * X ^ 2) * (1 - 3 * Y ^ 2)
  have hX2 : X ^ 2 ≤ 1 := by dsimp [X]; nlinarith [hz.1.1, hz.1.2]
  have hY2 : Y ^ 2 ≤ 1 := by dsimp [Y]; nlinarith [hz.2.1, hz.2.2]
  have hXY2 : X ^ 2 * Y ^ 2 ≤ 1 := by nlinarith [sq_nonneg X, sq_nonneg Y]
  have hlow : -16 ≤ S := by
    have hid : 16 + S = 3 * (X + Y) ^ 2 + 3 * (1 + X * Y) ^ 2 + 12 * (1 - X ^ 2 * Y ^ 2) := by
      dsimp [S]; ring
    have hnn : 0 ≤ 16 + S := by
      rw [hid]; exact add_nonneg (add_nonneg (by positivity) (by positivity)) (by linarith)
    linarith
  have hhigh : S ≤ 8 := by
    have hid : 8 - S = 3 * (1 - X ^ 2) * (1 - Y ^ 2) + 6 * (1 - X * Y) ^ 2 := by dsimp [S]; ring
    have hnn : 0 ≤ 8 - S := by
      rw [hid]; exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  change 0 ≤ 1 + (α / 4) * S
  rcases le_total 0 α with hα0 | hα0 <;> nlinarith [hα.1, hα.2]

/-- `nelsenPolyFun α` satisfies `IsCopula` for every `α ∈ [-1 / 2, 1 / 4]`. -/
theorem isCopula_nelsenPolyFun {α : ℝ} (hα : α ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4)) :
    IsCopula (nelsenPolyFun α) :=
  isCopula_of_hasDensity (fun _ ↦ by simp) (fun _ ↦ by simp) (continuous_nelsenPolyDensity α)
    (fun _ hz ↦ nelsenPolyDensity_nonneg hα hz) (nelsenPolyFun_eq_integral_density α)

namespace Copula

/-- **Nelsen's polynomial copula**
`C_α(u, v) = u v (1 + 2 α (1 - u)(1 - v)(1 + u + v - 2 u v))` for `α ∈ [-1 / 2, 1 / 4]`. -/
def nelsenPoly (α : ℝ) (hα : α ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4)) : Copula :=
  ofIsCopula (nelsenPolyFun α) (isCopula_nelsenPolyFun hα)

theorem nelsenPoly_def (α : ℝ) (hα : α ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4)) :
    nelsenPoly α hα = ofIsCopula (nelsenPolyFun α) (isCopula_nelsenPolyFun hα) := (rfl)

@[simp, grind =] theorem nelsenPoly_apply (α : ℝ) (hα : α ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4))
    (u v : unitInterval) :
    nelsenPoly α hα u v =
      (u : ℝ) * v * (1 + 2 * α * (1 - u) * (1 - v) * (1 + u + v - 2 * u * v)) := by
  rw [nelsenPoly_def, ofIsCopula_apply, nelsenPolyFun_apply]

/-- Double-integral density representation of `Copula.nelsenPoly`. -/
theorem nelsenPoly_eq_integral_density (α : ℝ) (hα : α ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4))
    (u v : unitInterval) :
    nelsenPoly α hα u v =
      ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, nelsenPolyDensity α (x, y) := by
  rw [nelsenPoly_def, ofIsCopula_apply]; exact nelsenPolyFun_eq_integral_density α u v

@[simp] theorem swap_nelsenPoly (α : ℝ) (hα : α ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4)) :
    (nelsenPoly α hα).swap = nelsenPoly α hα := by
  ext u v; simp only [swap_apply, nelsenPoly_apply]; ring

@[simp] theorem nelsenPoly_zero (h0 : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4)) :
    nelsenPoly 0 h0 = ProbabilityTheory.Copula.indep := by ext u v; simp

/-- Positive concordance ordering of Nelsen's polynomial copula family in `α`. -/
theorem nelsenPoly_mono {α₁ α₂ : ℝ} {h₁ : α₁ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4)}
    {h₂ : α₂ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4)} (h12 : α₁ ≤ α₂) :
    nelsenPoly α₁ h₁ ≤ nelsenPoly α₂ h₂ := fun u v ↦ by
  have hfac_nn : 0 ≤ 1 + (u : ℝ) + v - 2 * u * v := by
    rw [show 1 + (u : ℝ) + v - 2 * u * v = 1 + (u : ℝ) * (1 - v) + (v : ℝ) * (1 - u) by ring]
    exact add_nonneg (add_nonneg zero_le_one
      (mul_nonneg (unitInterval.nonneg u) (unitInterval.one_sub_nonneg v)))
      (mul_nonneg (unitInterval.nonneg v) (unitInterval.one_sub_nonneg u))
  have hkern_nn : 0 ≤ 2 * (u : ℝ) * v * (1 - u) * (1 - v) * (1 + u + v - 2 * u * v) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (unitInterval.nonneg u)) (unitInterval.nonneg v)) (unitInterval.one_sub_nonneg u))
      (unitInterval.one_sub_nonneg v)) hfac_nn
  have hdiff : nelsenPoly α₂ h₂ u v - nelsenPoly α₁ h₁ u v =
      (α₂ - α₁) * (2 * (u : ℝ) * v * (1 - u) * (1 - v) * (1 + u + v - 2 * u * v)) := by
    simp only [nelsenPoly_apply]; ring
  linarith [mul_nonneg (sub_nonneg.mpr h12) hkern_nn]

/-- For `0 ≤ α`, `Copula.nelsenPoly α hα` dominates `indep` (`PQD`). -/
theorem indep_le_nelsenPoly {α : ℝ} {hα : α ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4)} (h0 : 0 ≤ α) :
    ProbabilityTheory.Copula.indep ≤ nelsenPoly α hα := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4) := by norm_num
  rw [← nelsenPoly_zero h0_mem]; exact nelsenPoly_mono h0

/-- For `α ≤ 0`, `Copula.nelsenPoly α hα` is dominated by `indep` (`NQD`). -/
theorem nelsenPoly_le_indep {α : ℝ} {hα : α ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4)} (h0 : α ≤ 0) :
    nelsenPoly α hα ≤ ProbabilityTheory.Copula.indep := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4) := by norm_num
  rw [← nelsenPoly_zero h0_mem]; exact nelsenPoly_mono h0

end Copula

/-! ### 4. Extended Farlie–Gumbel–Morgenstern (FGM) Copula -/

/-- Underlying two-variable function of the **extended FGM family**:
`u v (1 + θ (1 - u)^p (1 - v)^p)`. -/
def extendedFgmFun (p θ : ℝ) (u v : unitInterval) : ℝ :=
  (u : ℝ) * v * (1 + θ * (1 - (u : ℝ)) ^ p * (1 - (v : ℝ)) ^ p)

theorem extendedFgmFun_def (p θ : ℝ) :
    extendedFgmFun p θ = fun u v : unitInterval ↦
      (u : ℝ) * v * (1 + θ * (1 - (u : ℝ)) ^ p * (1 - (v : ℝ)) ^ p) := (rfl)

@[simp, grind =] theorem extendedFgmFun_apply (p θ : ℝ) (u v : unitInterval) :
    extendedFgmFun p θ u v =
      (u : ℝ) * v * (1 + θ * (1 - (u : ℝ)) ^ p * (1 - (v : ℝ)) ^ p) := (rfl)

private lemma abs_extendedFgmFactor_deriv_le_one {p x : ℝ} (hp : 1 ≤ p)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |(1 - x) ^ (p - 1) * (1 - (p + 1) * x)| ≤ 1 := by
  have hp0 : 0 < p := by linarith
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hrpow_nn : 0 ≤ (1 - x) ^ (p - 1) := Real.rpow_nonneg h1x_pos.le _
  have hrpow_le : (1 - x) ^ (p - 1) ≤ 1 :=
    Real.rpow_le_one h1x_pos.le (by linarith [hx.1]) (sub_nonneg.mpr hp)
  refine abs_le.mpr ⟨?_, ?_⟩
  · by_cases hlin : (p + 1) * x - 1 ≤ 0
    · linarith [mul_nonneg hrpow_nn (by linarith : 0 ≤ 1 - (p + 1) * x)]
    · push Not at hlin
      let w₁ : ℝ := (p - 1) / p
      let w₂ : ℝ := 1 / p
      have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr hp) hp0.le
      have hw₂ : 0 ≤ w₂ := div_nonneg zero_le_one hp0.le
      have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp; ring
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ h1x_pos.le hlin.le hw_sum
      have harith : w₁ * (1 - x) + w₂ * ((p + 1) * x - 1) ≤ 1 := by
        dsimp [w₁, w₂]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_one hp0]; linarith [hx.2]
      have hgeom_nn : 0 ≤ (1 - x) ^ w₁ * ((p + 1) * x - 1) ^ w₂ :=
        mul_nonneg (Real.rpow_nonneg h1x_pos.le _) (Real.rpow_nonneg hlin.le _)
      have hpow := Real.rpow_le_rpow hgeom_nn (hamgm.trans harith) hp0.le
      rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg h1x_pos.le _)
        (Real.rpow_nonneg hlin.le _), ← Real.rpow_mul h1x_pos.le, ← Real.rpow_mul hlin.le,
        div_mul_cancel₀ _ hp0.ne', div_mul_cancel₀ _ hp0.ne', Real.rpow_one] at hpow
      linarith
  · rcases le_total (1 - (p + 1) * x) 0 with hnp | hnn
    · linarith [mul_nonpos_of_nonneg_of_nonpos hrpow_nn hnp]
    · simpa only [one_mul] using mul_le_mul hrpow_le (by nlinarith [hx.1, hp0]) hnn zero_le_one

private lemma abs_extendedFgmFactor_sub_le {p x₁ x₂ : ℝ} (hp : 1 ≤ p)
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) (h12 : x₁ ≤ x₂) :
    |x₂ * (1 - x₂) ^ p - x₁ * (1 - x₁) ^ p| ≤ x₂ - x₁ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · simp
  · let φ : ℝ → ℝ := fun x ↦ x * (1 - x) ^ p
    let φ' : ℝ → ℝ := fun x ↦ (1 - x) ^ (p - 1) * (1 - (p + 1) * x)
    have hcont : ContinuousOn φ (Set.Icc x₁ x₂) :=
      continuousOn_id.mul ((continuousOn_const.sub continuousOn_id).rpow_const
        fun _ _ ↦ Or.inr (by linarith))
    have hderiv : ∀ x ∈ Set.Ioo x₁ x₂, HasDerivAt φ (φ' x) x := fun x hx ↦ by
      have h1x_pos : 0 < 1 - x := sub_pos.mpr (hx.2.trans_le hx₂.2)
      have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
      have hd_rpow := hd_sub.rpow_const (p := p) (Or.inl h1x_pos.ne')
      have hpow_eq : (1 - x) ^ p = (1 - x) ^ (p - 1) * (1 - x) := by
        rw [← Real.rpow_add_one h1x_pos.ne', sub_add_cancel]
      convert (hasDerivAt_id' x).mul hd_rpow using 1
      change (1 - x) ^ (p - 1) * (1 - (p + 1) * x) =
        1 * (1 - x) ^ p + x * (-1 * p * (1 - x) ^ (p - 1))
      rw [hpow_eq]; ring
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hcont hderiv
    have hbound := abs_extendedFgmFactor_deriv_le_one hp
      ⟨hx₁.1.trans_lt hc_mem.1, hc_mem.2.trans_le hx₂.2⟩
    have hpos : 0 < x₂ - x₁ := sub_pos.mpr hlt
    change |φ x₂ - φ x₁| ≤ x₂ - x₁
    rwa [← div_le_one hpos, ← abs_of_pos hpos, ← abs_div, ← hc_eq]

/-- `extendedFgmFun p θ` satisfies `IsCopula` whenever `1 ≤ p` and `θ ∈ [-1, 1]`. -/
theorem isCopula_extendedFgmFun {p θ : ℝ} (hp : 1 ≤ p) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    IsCopula (extendedFgmFun p θ) := by
  have hp_ne : p ≠ 0 := by linarith
  rw [isCopula_iff]
  refine ⟨fun _ ↦ by simp, fun _ ↦ by simp,
    fun _ ↦ by simp [extendedFgmFun_apply, Real.zero_rpow hp_ne],
    fun _ ↦ by simp [extendedFgmFun_apply, Real.zero_rpow hp_ne], fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
  have hfac : extendedFgmFun p θ u₂ v₂ - extendedFgmFun p θ u₂ v₁ -
        extendedFgmFun p θ u₁ v₂ + extendedFgmFun p θ u₁ v₁ =
      ((u₂ : ℝ) - u₁) * ((v₂ : ℝ) - v₁) +
        θ * ((u₂ : ℝ) * (1 - (u₂ : ℝ)) ^ p - (u₁ : ℝ) * (1 - (u₁ : ℝ)) ^ p) *
          ((v₂ : ℝ) * (1 - (v₂ : ℝ)) ^ p - (v₁ : ℝ) * (1 - (v₁ : ℝ)) ^ p) := by
    simp only [extendedFgmFun_apply]; ring
  rw [hfac]
  have hu_lip := abs_extendedFgmFactor_sub_le hp u₁.2 u₂.2 hu
  have hv_lip := abs_extendedFgmFactor_sub_le hp v₁.2 v₂.2 hv
  have habs :
      |θ * ((u₂ : ℝ) * (1 - (u₂ : ℝ)) ^ p - (u₁ : ℝ) * (1 - (u₁ : ℝ)) ^ p) *
        ((v₂ : ℝ) * (1 - (v₂ : ℝ)) ^ p - (v₁ : ℝ) * (1 - (v₁ : ℝ)) ^ p)| ≤
      ((u₂ : ℝ) - u₁) * ((v₂ : ℝ) - v₁) := by
    rw [abs_mul, abs_mul]
    have h12 : |θ| * |(u₂ : ℝ) * (1 - (u₂ : ℝ)) ^ p - (u₁ : ℝ) * (1 - (u₁ : ℝ)) ^ p| ≤
        (u₂ : ℝ) - u₁ := by
      simpa only [one_mul] using mul_le_mul (abs_le.mpr hθ) hu_lip (abs_nonneg _) zero_le_one
    exact mul_le_mul h12 hv_lip (abs_nonneg _) (sub_nonneg.mpr hu)
  linarith [(abs_le.mp habs).1]

/-- Sharpness for `0 < p < 1`: `extendedFgmFun (1 / 2) (1 / 2)` fails `IsCopula` on
`[0, 7 / 16] × [15 / 16, 1]`. -/
theorem not_isCopula_extendedFgmFun_half_half : ¬ IsCopula (extendedFgmFun (1 / 2) (1 / 2)) := by
  intro hC
  let u₂ : unitInterval := ⟨7 / 16, by norm_num, by norm_num⟩
  let v₁ : unitInterval := ⟨15 / 16, by norm_num, by norm_num⟩
  have hrect :=
    (isCopula_iff.mp hC).2.2.2.2 (unitInterval.nonneg' (t := u₂)) (unitInterval.le_one' (t := v₁))
  have hr₁ : (1 - (7 / 16 : ℝ)) ^ (1 / 2 : ℝ) = 3 / 4 := by
    rw [show (1 - (7 / 16 : ℝ)) = (3 / 4 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hr₂ : (1 - (15 / 16 : ℝ)) ^ (1 / 2 : ℝ) = 1 / 4 := by
    rw [show (1 - (15 / 16 : ℝ)) = (1 / 4 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hr₀ : (1 - (1 : ℝ)) ^ (1 / 2 : ℝ) = 0 := by rw [sub_self, Real.zero_rpow (by norm_num)]
  simp only [extendedFgmFun_apply, u₂, v₁, Icc.coe_zero, Icc.coe_one, hr₁, hr₂, hr₀] at hrect
  norm_num at hrect

namespace Copula

/-- The **extended Farlie–Gumbel–Morgenstern (FGM) copula**
`C_{p, θ}(u, v) = u v (1 + θ (1 - u)^p (1 - v)^p)` for `1 ≤ p` and `θ ∈ [-1, 1]`. -/
def extendedFgm (p θ : ℝ) (hp : 1 ≤ p) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) : Copula :=
  ofIsCopula (extendedFgmFun p θ) (isCopula_extendedFgmFun hp hθ)

theorem extendedFgm_def (p θ : ℝ) (hp : 1 ≤ p) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    extendedFgm p θ hp hθ = ofIsCopula (extendedFgmFun p θ) (isCopula_extendedFgmFun hp hθ) :=
  (rfl)

@[simp, grind =] theorem extendedFgm_apply (p θ : ℝ) (hp : 1 ≤ p) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (u v : unitInterval) :
    extendedFgm p θ hp hθ u v =
      (u : ℝ) * v * (1 + θ * (1 - (u : ℝ)) ^ p * (1 - (v : ℝ)) ^ p) := by
  rw [extendedFgm_def, ofIsCopula_apply, extendedFgmFun_apply]

@[simp] theorem swap_extendedFgm (p θ : ℝ) (hp : 1 ≤ p) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (extendedFgm p θ hp hθ).swap = extendedFgm p θ hp hθ := by
  ext u v; simp only [swap_apply, extendedFgm_apply]; ring

/-- At `p = 1`, `Copula.extendedFgm` reduces to `ProbabilityTheory.Copula.fgm θ hθ`. -/
@[simp] theorem extendedFgm_one (θ : ℝ) (hp : (1 : ℝ) ≤ 1) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    extendedFgm 1 θ hp hθ = ProbabilityTheory.Copula.fgm θ hθ := by
  ext u v; simp only [extendedFgm_apply, fgm_apply, Real.rpow_one]; ring

@[simp] theorem extendedFgm_zero_right (p : ℝ) (hp : 1 ≤ p) (h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) :
    extendedFgm p 0 hp h0 = ProbabilityTheory.Copula.indep := by ext u v; simp

/-- Positive concordance ordering of `Copula.extendedFgm` in `θ` for fixed `1 ≤ p`. -/
theorem extendedFgm_mono_right {p θ₁ θ₂ : ℝ} (hp : 1 ≤ p)
    {h₁ : θ₁ ∈ Set.Icc (-1 : ℝ) 1} {h₂ : θ₂ ∈ Set.Icc (-1 : ℝ) 1} (h12 : θ₁ ≤ θ₂) :
    extendedFgm p θ₁ hp h₁ ≤ extendedFgm p θ₂ hp h₂ := fun u v ↦ by
  have hprod : 0 ≤ (u : ℝ) * v * (1 - (u : ℝ)) ^ p * (1 - (v : ℝ)) ^ p :=
    mul_nonneg (mul_nonneg (mul_nonneg (unitInterval.nonneg u) (unitInterval.nonneg v))
      (Real.rpow_nonneg (unitInterval.one_sub_nonneg u) p))
      (Real.rpow_nonneg (unitInterval.one_sub_nonneg v) p)
  have hdiff : extendedFgm p θ₂ hp h₂ u v - extendedFgm p θ₁ hp h₁ u v =
      (θ₂ - θ₁) * ((u : ℝ) * v * (1 - (u : ℝ)) ^ p * (1 - (v : ℝ)) ^ p) := by
    simp only [extendedFgm_apply]; ring
  linarith [mul_nonneg (sub_nonneg.mpr h12) hprod]

/-- For `0 ≤ θ`, `Copula.extendedFgm p θ hp hθ` dominates `indep` (`PQD`). -/
theorem indep_le_extendedFgm {p θ : ℝ} {hp : 1 ≤ p} {hθ : θ ∈ Set.Icc (-1 : ℝ) 1} (h0 : 0 ≤ θ) :
    ProbabilityTheory.Copula.indep ≤ extendedFgm p θ hp hθ := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  rw [← extendedFgm_zero_right p hp h0_mem]; exact extendedFgm_mono_right hp h0

/-- For `θ ≤ 0`, `Copula.extendedFgm p θ hp hθ` is dominated by `indep` (`NQD`). -/
theorem extendedFgm_le_indep {p θ : ℝ} {hp : 1 ≤ p} {hθ : θ ∈ Set.Icc (-1 : ℝ) 1} (h0 : θ ≤ 0) :
    extendedFgm p θ hp hθ ≤ ProbabilityTheory.Copula.indep := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  rw [← extendedFgm_zero_right p hp h0_mem]; exact extendedFgm_mono_right hp h0

/-- Concordance antitonicity of `Copula.extendedFgm` in `p` when `0 ≤ θ`:
for `1 ≤ p₁ ≤ p₂` and `0 ≤ θ`, `extendedFgm p₂ θ hp₂ hθ ≤ extendedFgm p₁ θ hp₁ hθ`. -/
theorem extendedFgm_anti_left {p₁ p₂ θ : ℝ} {hp₁ : 1 ≤ p₁} {hp₂ : 1 ≤ p₂}
    {hθ : θ ∈ Set.Icc (-1 : ℝ) 1} (hp12 : p₁ ≤ p₂) (h0 : 0 ≤ θ) :
    extendedFgm p₂ θ hp₂ hθ ≤ extendedFgm p₁ θ hp₁ hθ := fun u v ↦ by
  have hp₁0 : 0 ≤ p₁ := by linarith
  have hu_le : (1 - (u : ℝ)) ^ p₂ ≤ (1 - (u : ℝ)) ^ p₁ :=
    Real.rpow_le_rpow_of_exponent_ge' (unitInterval.one_sub_nonneg u)
      (by linarith [unitInterval.nonneg u]) hp₁0 hp12
  have hv_le : (1 - (v : ℝ)) ^ p₂ ≤ (1 - (v : ℝ)) ^ p₁ :=
    Real.rpow_le_rpow_of_exponent_ge' (unitInterval.one_sub_nonneg v)
      (by linarith [unitInterval.nonneg v]) hp₁0 hp12
  have hprod_le : (1 - (u : ℝ)) ^ p₂ * (1 - (v : ℝ)) ^ p₂ ≤
      (1 - (u : ℝ)) ^ p₁ * (1 - (v : ℝ)) ^ p₁ :=
    mul_le_mul hu_le hv_le (Real.rpow_nonneg (unitInterval.one_sub_nonneg v) _)
      (Real.rpow_nonneg (unitInterval.one_sub_nonneg u) _)
  have hcoeff : 0 ≤ (u : ℝ) * v * θ :=
    mul_nonneg (mul_nonneg (unitInterval.nonneg u) (unitInterval.nonneg v)) h0
  have hdiff : extendedFgm p₁ θ hp₁ hθ u v - extendedFgm p₂ θ hp₂ hθ u v =
      ((u : ℝ) * v * θ) *
        ((1 - (u : ℝ)) ^ p₁ * (1 - (v : ℝ)) ^ p₁ - (1 - (u : ℝ)) ^ p₂ * (1 - (v : ℝ)) ^ p₂) := by
    simp only [extendedFgm_apply]; ring
  linarith [mul_nonneg hcoeff (sub_nonneg.mpr hprod_le)]

/-- For `1 ≤ p` and `0 ≤ θ`, `ProbabilityTheory.Copula.fgm θ hθ` dominates
`Copula.extendedFgm p θ hp hθ` (`\label{ex5.1}`). -/
theorem extendedFgm_le_fgm {p θ : ℝ} (hp : 1 ≤ p) {hθ : θ ∈ Set.Icc (-1 : ℝ) 1} (h0 : 0 ≤ θ) :
    extendedFgm p θ hp hθ ≤ ProbabilityTheory.Copula.fgm θ hθ := by
  rw [← extendedFgm_one θ le_rfl hθ]; exact extendedFgm_anti_left hp h0

end Copula

end Papers.arxiv_2311_08061

end

end
