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

public import PaperLib.Probability.Copula.DiagonalTail
public import PaperLib.Probability.Copula.Multivariate.Basic
public import PaperLib.Probability.Copula.Multivariate.Calculus
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2311_08061.Defs

/-!
# Cumulative, Survival, Section, Dual, and Empirical Copula Extropy Definitions

Definitions and basic structural API for Sections 3--6 of Saha and Kayal (`arXiv:2311.08061v1`),
covering cumulative copula extropy (`CCEx`), multivariate `CCEx`, horizontal/vertical/diagonal
section extropies, dual copula extropy, survival copula extropy (`SCEx`), co-copula extropy,
planar radial symmetry, concordance-ordered families, weighted cumulative copula extropies, and
empirical copula resubstitution estimators.

## Main declarations

* `Papers.«arxiv-2311.08061».Copula.cumExtropy`, `Papers.«arxiv-2311.08061».cumCopulaExtropy`,
  `Papers.«arxiv-2311.08061».cumCopulaExtropyFun`,
  `Papers.«arxiv-2311.08061».MultivariateCopula.cumExtropy`,
  `Papers.«arxiv-2311.08061».Copula.horizSection`, `Papers.«arxiv-2311.08061».Copula.vertSection`,
  `Papers.«arxiv-2311.08061».Copula.horizExtropy`, `Papers.«arxiv-2311.08061».Copula.vertExtropy`,
  `Papers.«arxiv-2311.08061».Copula.diagExtropy`, `Papers.«arxiv-2311.08061».Copula.dualExtropy`,
  `Papers.«arxiv-2311.08061».Copula.linearMomentR`: cumulative copula extropy, multivariate and
  section extropies, and dual copula extropy.
* `Papers.«arxiv-2311.08061».Copula.survExtropy`, `Papers.«arxiv-2311.08061».survCopulaExtropy`,
  `Papers.«arxiv-2311.08061».survCopulaExtropyFun`,
  `Papers.«arxiv-2311.08061».Copula.survCopulaEntropy`,
  `Papers.«arxiv-2311.08061».Copula.coCopulaExtropy`,
  `Papers.«arxiv-2311.08061».Copula.survLinearMomentR`,
  `Papers.«arxiv-2311.08061».IsRadiallySymmetricAbout`,
  `Papers.«arxiv-2311.08061».IsRadiallySymmetric`: survival and co-copula extropies and planar
  radial symmetry.
* `Papers.«arxiv-2311.08061».IsConcordanceOrdered`,
  `Papers.«arxiv-2311.08061».IsPositivelyOrderedFamily`,
  `Papers.«arxiv-2311.08061».IsNegativelyOrderedFamily`,
  `Papers.«arxiv-2311.08061».Copula.weightedCumExtropy`,
  `Papers.«arxiv-2311.08061».Copula.weightedSqCumExtropy`,
  `Papers.«arxiv-2311.08061».sampleOrderStatFst`, `Papers.«arxiv-2311.08061».sampleOrderStatSnd`,
  `Papers.«arxiv-2311.08061».empiricalCopulaGrid`,
  `Papers.«arxiv-2311.08061».empiricalSurvCopulaGrid`,
  `Papers.«arxiv-2311.08061».resubCumExtropy`, `Papers.«arxiv-2311.08061».resubSurvExtropy`,
  `Papers.«arxiv-2311.08061».printedResubCumExtropy`,
  `Papers.«arxiv-2311.08061».printedResubSurvExtropy`: concordance-ordered families, weighted
  cumulative copula extropies, and empirical copula resubstitution estimators.

## Source correspondence

* `\label{de3.1}`, `\label{eq3.1}`, `\label{de3.2}`, `\label{eq3.7*}`, `\label{eq3.8}`,
  `\label{eq3.10}`, `\label{de3.3}` in `paper-ss-modified.tex`:
  `Copula.cumExtropy`, `MultivariateCopula.cumExtropy`, `Copula.horizSection`,
  `Copula.vertSection`, `Copula.horizExtropy`, `Copula.vertExtropy`, `Copula.diagExtropy`,
  `Copula.dualExtropy`, `Copula.linearMomentR`, `IsConcordanceOrdered`.
* `\label{eq1.9}`, `\label{de4.1}`, `\label{eq4.1}`, `\label{eq4.2}`, `\label{eq4.3}`,
  `\label{eq4.5*}`: `Copula.survExtropy`, `Copula.survCopulaEntropy`, `Copula.coCopulaExtropy`,
  `Copula.survLinearMomentR`, `IsRadiallySymmetricAbout`, `IsRadiallySymmetric`.
* `\label{eq5.10}`, `\label{eq6.1}`, `\label{eq6.2}`, `\label{def6.1}`:
  `IsPositivelyOrderedFamily`, `IsNegativelyOrderedFamily`, `Copula.weightedCumExtropy`,
  `Copula.weightedSqCumExtropy`, `sampleOrderStatFst`, `sampleOrderStatSnd`,
  `empiricalCopulaGrid`, `empiricalSurvCopulaGrid`, `resubCumExtropy`, `resubSurvExtropy`,
  `printedResubCumExtropy`, `printedResubSurvExtropy`.

-/

public section

noncomputable section

namespace Papers.arxiv_2311_08061

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open ProbabilityTheory.Copula
open scoped ENNReal MeasureTheory ProbabilityTheory

private lemma integrable_of_continuous_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_prod_unitInterval_eq_setIntegral (F : ℝ × ℝ → ℝ) :
    (∫ p : unitInterval × unitInterval, F (p.1, p.2)) =
      ∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, F z := by
  have hmp : MeasurePreserving (Prod.map ((↑) : unitInterval → ℝ) ((↑) : unitInterval → ℝ))
      (volume : Measure (unitInterval × unitInterval))
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod unitInterval unitInterval, Measure.volume_eq_prod ℝ ℝ,
      ← Measure.prod_restrict]
    exact unitInterval.measurePreserving_coe.prod unitInterval.measurePreserving_coe
  have hme := unitInterval.measurableEmbedding_coe.prodMap unitInterval.measurableEmbedding_coe
  rw [← hmp.map_eq, hme.integral_map]; rfl

/-! ### 1. Cumulative Copula Extropy, Multivariate CCEx, Section Extropies, and Dual Extropy -/

namespace Copula

/-- **Cumulative copula extropy (CCEx)** `J_C(C) = (1 / 4) ∫_{[0, 1]^2} C(u, v)^2 du dv` of a
bivariate copula `C`. -/
def cumExtropy (C : Copula) : ℝ :=
  (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, (C p.1 p.2) ^ 2

theorem cumExtropy_def (C : Copula) :
    cumExtropy C = (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, (C p.1 p.2) ^ 2 := (rfl)

/-- Nonnegativity of `Copula.cumExtropy`. -/
theorem cumExtropy_nonneg (C : Copula) : 0 ≤ cumExtropy C :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)

@[simp] theorem cumExtropy_swap (C : Copula) : cumExtropy C.swap = cumExtropy C := by
  rw [cumExtropy_def, cumExtropy_def]; congr 1
  have hmp : MeasurePreserving (Prod.swap : unitInterval × unitInterval → _) volume volume := by
    rw [Measure.volume_eq_prod unitInterval unitInterval]; exact Measure.measurePreserving_swap
  have hme : MeasurableEmbedding (Prod.swap : unitInterval × unitInterval → _) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  simp_rw [swap_apply]
  exact (hme.integral_map (μ := volume)
    (fun p : unitInterval × unitInterval ↦ (C p.1 p.2) ^ 2)).symm.trans (by rw [hmp.map_eq])

/-- Set-integral representation of `Copula.cumExtropy` over `[0, 1] × [0, 1]`. -/
theorem cumExtropy_eq_setIntegral (C : Copula) :
    cumExtropy C =
      (1 / 4 : ℝ) * ∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, (C.cdf z.1 z.2) ^ 2 := by
  rw [cumExtropy_def, ← integral_prod_unitInterval_eq_setIntegral (fun z ↦ (C.cdf z.1 z.2) ^ 2)]
  simp only [cdf_coe]

/-- The **horizontal section** `ℋ_C(a)(u) = C(u, a)` of a bivariate copula `C` at `a ∈ [0, 1]`. -/
def horizSection (C : Copula) (a u : unitInterval) : ℝ := C u a

@[simp, grind =] theorem horizSection_apply (C : Copula) (a u : unitInterval) :
    horizSection C a u = C u a := (rfl)

/-- The **vertical section** `𝒱_C(a)(u) = C(a, u)` of a bivariate copula `C` at `a ∈ [0, 1]`. -/
def vertSection (C : Copula) (a u : unitInterval) : ℝ := C a u

@[simp, grind =] theorem vertSection_apply (C : Copula) (a u : unitInterval) :
    vertSection C a u = C a u := (rfl)

/-- **Cumulative horizontal copula extropy** `J_{ℋ_C}(a) = (1 / 4) ∫_0^1 C(u, a)^2 du`. -/
def horizExtropy (C : Copula) (a : unitInterval) : ℝ :=
  (1 / 4 : ℝ) * ∫ u : unitInterval, (horizSection C a u) ^ 2

theorem horizExtropy_def (C : Copula) (a : unitInterval) :
    horizExtropy C a = (1 / 4 : ℝ) * ∫ u : unitInterval, (horizSection C a u) ^ 2 := (rfl)

/-- Nonnegativity of `Copula.horizExtropy`. -/
theorem horizExtropy_nonneg (C : Copula) (a : unitInterval) : 0 ≤ horizExtropy C a :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Cumulative vertical copula extropy** `J_{𝒱_C}(a) = (1 / 4) ∫_0^1 C(a, u)^2 du`. -/
def vertExtropy (C : Copula) (a : unitInterval) : ℝ :=
  (1 / 4 : ℝ) * ∫ u : unitInterval, (vertSection C a u) ^ 2

theorem vertExtropy_def (C : Copula) (a : unitInterval) :
    vertExtropy C a = (1 / 4 : ℝ) * ∫ u : unitInterval, (vertSection C a u) ^ 2 := (rfl)

/-- Nonnegativity of `Copula.vertExtropy`. -/
theorem vertExtropy_nonneg (C : Copula) (a : unitInterval) : 0 ≤ vertExtropy C a :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)

@[simp] theorem horizExtropy_swap (C : Copula) (a : unitInterval) :
    horizExtropy C.swap a = vertExtropy C a := by simp [horizExtropy_def, vertExtropy_def]

@[simp] theorem vertExtropy_swap (C : Copula) (a : unitInterval) :
    vertExtropy C.swap a = horizExtropy C a := by simp [horizExtropy_def, vertExtropy_def]

/-- **Cumulative diagonal copula extropy** `J_{𝒟_C} = (1 / 4) ∫_0^1 C(u, u)^2 du`. -/
def diagExtropy (C : Copula) : ℝ := (1 / 4 : ℝ) * ∫ u : unitInterval, (C.diagSection u) ^ 2

theorem diagExtropy_def (C : Copula) :
    diagExtropy C = (1 / 4 : ℝ) * ∫ u : unitInterval, (C.diagSection u) ^ 2 := (rfl)

/-- Nonnegativity of `Copula.diagExtropy`. -/
theorem diagExtropy_nonneg (C : Copula) : 0 ≤ diagExtropy C :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)

@[simp] theorem diagExtropy_swap (C : Copula) : diagExtropy C.swap = diagExtropy C := by
  simp [diagExtropy_def]

/-- **Dual copula extropy** `J_{C*}(C) = (1 / 4) ∫_{[0, 1]^2} (u + v - C(u, v))^2 du dv`. -/
def dualExtropy (C : Copula) : ℝ :=
  (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, (C.dual p.1 p.2) ^ 2

theorem dualExtropy_def (C : Copula) :
    dualExtropy C = (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, (C.dual p.1 p.2) ^ 2 := (rfl)

/-- Nonnegativity of `Copula.dualExtropy`. -/
theorem dualExtropy_nonneg (C : Copula) : 0 ≤ dualExtropy C :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The **linear-weight copula moment** `ℛ(C) = ∫_{[0, 1]^2} (u + v) C(u, v) du dv`. -/
def linearMomentR (C : Copula) : ℝ :=
  ∫ p : unitInterval × unitInterval, ((p.1 : ℝ) + p.2) * C p.1 p.2

/-- Definitional unfolding of `Copula.linearMomentR`. -/
theorem linearMomentR_def (C : Copula) :
    linearMomentR C = ∫ p : unitInterval × unitInterval, ((p.1 : ℝ) + p.2) * C p.1 p.2 := (rfl)

/-- Nonnegativity of `Copula.linearMomentR`. -/
theorem linearMomentR_nonneg (C : Copula) : 0 ≤ linearMomentR C :=
  integral_nonneg fun p ↦ mul_nonneg
    (add_nonneg (unitInterval.nonneg p.1) (unitInterval.nonneg p.2)) (C.nonneg p.1 p.2)

end Copula

/-- **Cumulative copula extropy** of a bivariate probability measure `π` on `ℝ × ℝ` with atomless
marginals. -/
def cumCopulaExtropy (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] : ℝ := Copula.cumExtropy (sklarCopula π)

theorem cumCopulaExtropy_def (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    cumCopulaExtropy π = Copula.cumExtropy (sklarCopula π) := (rfl)

/-- **Cumulative copula extropy** of a pair `(X, Y)` of real random variables with atomless
marginal laws on `(Ω, μ)`. -/
def cumCopulaExtropyFun {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)] : ℝ :=
  @cumCopulaExtropy (μ.map fun ω ↦ (X ω, Y ω))
    ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance)
    (nullSingletonClass_fst_map_prodMk hX hY) (nullSingletonClass_snd_map_prodMk hX hY)

theorem cumCopulaExtropyFun_def {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)] :
    cumCopulaExtropyFun X Y μ hX hY =
      @cumCopulaExtropy (μ.map fun ω ↦ (X ω, Y ω))
        ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance)
        (nullSingletonClass_fst_map_prodMk hX hY) (nullSingletonClass_snd_map_prodMk hX hY) := (rfl)

/-- **Dual copula extropy** of a bivariate probability measure `π` on `ℝ × ℝ` with atomless
marginals. -/
def dualCopulaExtropy (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] : ℝ := Copula.dualExtropy (sklarCopula π)

theorem dualCopulaExtropy_def (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    dualCopulaExtropy π = Copula.dualExtropy (sklarCopula π) := (rfl)

/-- **Linear-weight copula moment** `ℛ` of a bivariate probability measure `π` on `ℝ × ℝ` with
atomless marginals. -/
def linearMomentR (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] : ℝ :=
  Copula.linearMomentR (sklarCopula π)

theorem linearMomentR_def (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    linearMomentR π = Copula.linearMomentR (sklarCopula π) := (rfl)

namespace MultivariateCopula

/-- **Multivariate cumulative copula extropy** `(-1 / 2)^k ∫_{[0, 1]^k} C(u)^2 du` of a
`k`-dimensional copula `C`. -/
def cumExtropy {k : ℕ} (C : MultivariateCopula k) : ℝ :=
  (-1 / 2 : ℝ) ^ k * ∫ u : Fin k → unitInterval, (C u) ^ 2

theorem cumExtropy_def {k : ℕ} (C : MultivariateCopula k) :
    cumExtropy C = (-1 / 2 : ℝ) ^ k * ∫ u : Fin k → unitInterval, (C u) ^ 2 := (rfl)

/-- Bridge identifying `MultivariateCopula.cumExtropy` in dimension `k = 2` with
`Copula.cumExtropy`. -/
theorem cumExtropy_two_eq_copula_cumExtropy (C : Copula) :
    cumExtropy (ProbabilityTheory.MultivariateCopula.equivBivariate.symm C) =
      Copula.cumExtropy C := by
  let e : (Fin 2 → unitInterval) ≃ᵐ (unitInterval × unitInterval) :=
    MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e volume volume :=
    measurePreserving_piFinTwo fun _ : Fin 2 ↦ (volume : Measure unitInterval)
  rw [cumExtropy_def, neg_one_half_sq, Copula.cumExtropy_def]; congr 1
  have hmap := integral_map_equiv (μ := (volume : Measure (Fin 2 → unitInterval))) e
    (fun p : unitInterval × unitInterval ↦ (C p.1 p.2) ^ 2)
  rw [hmp.map_eq] at hmap; rw [hmap]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by simp [e])

end MultivariateCopula

/-! ### 2. Survival Copula Extropy, Co-Copula Extropy, and Planar Radial Symmetry -/

namespace Copula

/-- **Survival copula extropy (SCEx)** `J_{C̄}(C) = Copula.cumExtropy C.survival` of a bivariate
copula `C`. -/
def survExtropy (C : Copula) : ℝ := cumExtropy C.survival

theorem survExtropy_def (C : Copula) : survExtropy C = cumExtropy C.survival := (rfl)

/-- Integral representation `J_{C̄}(C) = (1 / 4) ∫_{[0, 1]^2} C.survival(u, v)^2 du dv`. -/
theorem survExtropy_eq_integral (C : Copula) :
    survExtropy C = (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, (C.survival p.1 p.2) ^ 2 :=
  (rfl)

/-- Nonnegativity of `Copula.survExtropy`. -/
theorem survExtropy_nonneg (C : Copula) : 0 ≤ survExtropy C := cumExtropy_nonneg C.survival

@[simp] theorem survExtropy_survival (C : Copula) : survExtropy C.survival = cumExtropy C := by
  rw [survExtropy_def, survival_survival]

@[simp] theorem survExtropy_swap (C : Copula) : survExtropy C.swap = survExtropy C := by
  rw [survExtropy_def, ← swap_survival, cumExtropy_swap, survExtropy_def]

/-- **Survival copula entropy** `S_{C̄}(C) = - ∫_{[0, 1]^2} C̄(u, v) log(C̄(u, v)) du dv`. -/
def survCopulaEntropy (C : Copula) : ℝ :=
  -∫ p : unitInterval × unitInterval, C.survival p.1 p.2 * Real.log (C.survival p.1 p.2)

theorem survCopulaEntropy_def (C : Copula) :
    survCopulaEntropy C =
      -∫ p : unitInterval × unitInterval, C.survival p.1 p.2 * Real.log (C.survival p.1 p.2) :=
  (rfl)

/-- **Co-copula extropy** `J_{C̄*}(C) = (1 / 4) ∫_{[0, 1]^2} C.coCopula(u, v)^2 du dv`. -/
def coCopulaExtropy (C : Copula) : ℝ :=
  (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, (C.coCopula p.1 p.2) ^ 2

theorem coCopulaExtropy_def (C : Copula) :
    coCopulaExtropy C =
      (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, (C.coCopula p.1 p.2) ^ 2 := (rfl)

/-- Nonnegativity of `Copula.coCopulaExtropy`. -/
theorem coCopulaExtropy_nonneg (C : Copula) : 0 ≤ coCopulaExtropy C :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The co-copula extropy of `C` equals the dual copula extropy of `C.survival`. -/
theorem coCopulaExtropy_eq_dualExtropy_survival (C : Copula) :
    coCopulaExtropy C = dualExtropy C.survival := by
  simp only [coCopulaExtropy_def, dualExtropy_def, coCopula_eq_dual_survival]

/-- The **survival linear-weight copula moment** `ℛ*(C) = Copula.linearMomentR C.survival`. -/
def survLinearMomentR (C : Copula) : ℝ := linearMomentR C.survival

theorem survLinearMomentR_def (C : Copula) : survLinearMomentR C = linearMomentR C.survival := (rfl)

/-- Integral formula `ℛ*(C) = ∫_{[0, 1]^2} (u + v) C̄(u, v) du dv`. -/
theorem survLinearMomentR_eq_integral (C : Copula) :
    survLinearMomentR C =
      ∫ p : unitInterval × unitInterval, ((p.1 : ℝ) + p.2) * C.survival p.1 p.2 := (rfl)

/-- Nonnegativity of `Copula.survLinearMomentR`. -/
theorem survLinearMomentR_nonneg (C : Copula) : 0 ≤ survLinearMomentR C :=
  linearMomentR_nonneg C.survival

end Copula

/-- **Survival copula extropy** of a bivariate probability measure `π` on `ℝ × ℝ` with atomless
marginals. -/
def survCopulaExtropy (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] : ℝ := Copula.survExtropy (sklarCopula π)

theorem survCopulaExtropy_def (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    survCopulaExtropy π = Copula.survExtropy (sklarCopula π) := (rfl)

/-- Agreement of `survCopulaExtropy π` with `Copula.cumExtropy (survivalCopula π)`. -/
theorem survCopulaExtropy_eq_cumExtropy_survivalCopula (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    survCopulaExtropy π = Copula.cumExtropy (survivalCopula π) := by
  rw [survCopulaExtropy_def, Copula.survExtropy_def, survivalCopula_def]

/-- **Survival copula extropy** of a pair `(X, Y)` of real random variables with atomless marginal
laws on `(Ω, μ)`. -/
def survCopulaExtropyFun {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)] : ℝ :=
  @survCopulaExtropy (μ.map fun ω ↦ (X ω, Y ω))
    ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance)
    (nullSingletonClass_fst_map_prodMk hX hY) (nullSingletonClass_snd_map_prodMk hX hY)

theorem survCopulaExtropyFun_def {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)] :
    survCopulaExtropyFun X Y μ hX hY =
      @survCopulaExtropy (μ.map fun ω ↦ (X ω, Y ω))
        ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance)
        (nullSingletonClass_fst_map_prodMk hX hY) (nullSingletonClass_snd_map_prodMk hX hY) :=
  (rfl)

/-- **Co-copula extropy** of a bivariate probability measure `π` on `ℝ × ℝ` with atomless
marginals. -/
def coCopulaExtropy (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] : ℝ :=
  Copula.coCopulaExtropy (sklarCopula π)

theorem coCopulaExtropy_def (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    coCopulaExtropy π = Copula.coCopulaExtropy (sklarCopula π) := (rfl)

/-- **Survival linear-weight copula moment** `ℛ*` of a bivariate probability measure `π` on
`ℝ × ℝ` with atomless marginals. -/
def survLinearMomentR (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] : ℝ :=
  Copula.survLinearMomentR (sklarCopula π)

theorem survLinearMomentR_def (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    survLinearMomentR π = Copula.survLinearMomentR (sklarCopula π) := (rfl)

/-! #### Planar Radial Symmetry -/

/-- A planar measure `π` on `ℝ × ℝ` is **radially symmetric about `a = (a₁, a₂)`** if the
pushforwards of `π` under `(x, y) ↦ (x - a₁, y - a₂)` and `(x, y) ↦ (a₁ - x, a₂ - y)` coincide. -/
def IsRadiallySymmetricAbout (π : Measure (ℝ × ℝ)) (a : ℝ × ℝ) : Prop :=
  π.map (fun z ↦ (z.1 - a.1, z.2 - a.2)) = π.map (fun z ↦ (a.1 - z.1, a.2 - z.2))

/-- Definitional characterization of `IsRadiallySymmetricAbout`. -/
@[simp, grind =] theorem isRadiallySymmetricAbout_iff {π : Measure (ℝ × ℝ)} {a : ℝ × ℝ} :
    IsRadiallySymmetricAbout π a ↔
      π.map (fun z ↦ (z.1 - a.1, z.2 - a.2)) = π.map (fun z ↦ (a.1 - z.1, a.2 - z.2)) := Iff.rfl

/-- A planar measure `π` on `ℝ × ℝ` is **radially symmetric** if it is radially symmetric about
some center `a ∈ ℝ × ℝ`. -/
def IsRadiallySymmetric (π : Measure (ℝ × ℝ)) : Prop :=
  ∃ a : ℝ × ℝ, IsRadiallySymmetricAbout π a

/-- Definitional characterization of `IsRadiallySymmetric`. -/
@[simp, grind =] theorem isRadiallySymmetric_iff {π : Measure (ℝ × ℝ)} :
    IsRadiallySymmetric π ↔ ∃ a : ℝ × ℝ, IsRadiallySymmetricAbout π a := Iff.rfl

/-- **Radial symmetry invariance of Sklar's copula**: if a bivariate probability law `π` with
atomless marginals is radially symmetric about `a`, then its survival copula equals its Sklar
copula (`(sklarCopula π).survival = sklarCopula π`). -/
theorem IsRadiallySymmetricAbout.sklarCopula_survival_eq {π : Measure (ℝ × ℝ)} {a : ℝ × ℝ}
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    (h : IsRadiallySymmetricAbout π a) :
    (sklarCopula π).survival = sklarCopula π := by
  have hφ : StrictMono (fun x : ℝ ↦ x - a.1) := fun _ _ hxy ↦ sub_lt_sub_right hxy a.1
  have hψ : StrictMono (fun y : ℝ ↦ y - a.2) := fun _ _ hxy ↦ sub_lt_sub_right hxy a.2
  have hφ' : StrictAnti (fun x : ℝ ↦ a.1 - x) := fun _ _ hxy ↦ sub_lt_sub_left hxy a.1
  have hψ' : StrictAnti (fun y : ℝ ↦ a.2 - y) := fun _ _ hxy ↦ sub_lt_sub_left hxy a.2
  have hm := sklarCopula_map_prodMap π hφ hψ
  have ha := sklarCopula_map_prodMap_of_strictAnti π hφ' hψ'
  have heq_map : π.map (Prod.map (fun x ↦ x - a.1) (fun y ↦ y - a.2)) =
      π.map (Prod.map (fun x ↦ a.1 - x) (fun y ↦ a.2 - y)) := h
  have hsklar_congr :
      @sklarCopula (π.map (Prod.map (fun x ↦ x - a.1) (fun y ↦ y - a.2))) inferInstance
        (nullSingletonClass_fst_map_prodMap π hφ.monotone.measurable hφ.injective
          hψ.monotone.measurable)
        (nullSingletonClass_snd_map_prodMap π hφ.monotone.measurable hψ.monotone.measurable
          hψ.injective) =
      @sklarCopula (π.map (Prod.map (fun x ↦ a.1 - x) (fun y ↦ a.2 - y))) inferInstance
        (nullSingletonClass_fst_map_prodMap π hφ'.antitone.measurable hφ'.injective
          hψ'.antitone.measurable)
        (nullSingletonClass_snd_map_prodMap π hφ'.antitone.measurable hψ'.antitone.measurable
          hψ'.injective) := by
    congr 1
  rw [hm, ha, survivalCopula_def] at hsklar_congr
  exact hsklar_congr.symm

/-- If `π` is radially symmetric with atomless marginals, then `(sklarCopula π).survival =
sklarCopula π`. -/
theorem IsRadiallySymmetric.sklarCopula_survival_eq {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    (h : IsRadiallySymmetric π) :
    (sklarCopula π).survival = sklarCopula π := by
  rcases h with ⟨a, ha⟩
  exact ha.sklarCopula_survival_eq

/-- Equivalence form: if `π` is radially symmetric with atomless marginals, `survivalCopula π =
sklarCopula π`. -/
theorem IsRadiallySymmetric.survivalCopula_eq_sklarCopula {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    (h : IsRadiallySymmetric π) :
    survivalCopula π = sklarCopula π := by
  rw [survivalCopula_def, h.sklarCopula_survival_eq]

/-- If `C.survival = C`, then `C.measure` is radially symmetric about `(1 / 2, 1 / 2)`. -/
theorem Copula.isRadiallySymmetricAbout_measure_of_survival_eq {C : Copula}
    (h : C.survival = C) :
    IsRadiallySymmetricAbout C.measure (1 / 2, 1 / 2) := by
  rw [isRadiallySymmetricAbout_iff]
  dsimp only
  let g : ℝ × ℝ → ℝ × ℝ := fun w ↦ (w.1 - 1 / 2, w.2 - 1 / 2)
  let r : ℝ × ℝ → ℝ × ℝ := fun z ↦ (1 - z.1, 1 - z.2)
  have hg : Measurable g := by fun_prop
  have hr : Measurable r := by fun_prop
  have h1 : (fun z : ℝ × ℝ ↦ ((1 / 2 : ℝ) - z.1, (1 / 2 : ℝ) - z.2)) = g ∘ r := by
    ext ⟨x, y⟩ <;> dsimp [g, r] <;> ring
  rw [h1, ← Measure.map_map hg hr, ← Copula.measure_survival, h]

/-- If `C.survival = C`, then `C.measure` is radially symmetric. -/
theorem Copula.isRadiallySymmetric_measure_of_survival_eq {C : Copula} (h : C.survival = C) :
    IsRadiallySymmetric C.measure :=
  ⟨(1 / 2, 1 / 2), Copula.isRadiallySymmetricAbout_measure_of_survival_eq h⟩

/-! ### 3. Concordance-Ordered Families, Weighted CCEx, and Empirical Copula Estimators -/

/-- Predicate asserting that a set `ℱ : Set Copula` of bivariate copulas is **totally ordered under
the concordance order** (`C₁ ≤ C₂ ∨ C₂ ≤ C₁` for all `C₁, C₂ ∈ ℱ`). -/
def IsConcordanceOrdered (ℱ : Set Copula) : Prop :=
  ∀ ⦃C₁ : Copula⦄, C₁ ∈ ℱ → ∀ ⦃C₂ : Copula⦄, C₂ ∈ ℱ → C₁ ≤ C₂ ∨ C₂ ≤ C₁

@[simp, grind =] theorem isConcordanceOrdered_iff {ℱ : Set Copula} :
    IsConcordanceOrdered ℱ ↔
      ∀ ⦃C₁ : Copula⦄, C₁ ∈ ℱ → ∀ ⦃C₂ : Copula⦄, C₂ ∈ ℱ → C₁ ≤ C₂ ∨ C₂ ≤ C₁ := Iff.rfl

/-- A parameterized family `C : Θ → Copula` is **positively ordered** if `θ₁ ≤ θ₂` implies
`C θ₁ ≤ C θ₂` in concordance order. -/
def IsPositivelyOrderedFamily {Θ : Type*} [Preorder Θ] (C : Θ → Copula) : Prop := Monotone C

@[simp, grind =] theorem isPositivelyOrderedFamily_iff {Θ : Type*} [Preorder Θ] {C : Θ → Copula} :
    IsPositivelyOrderedFamily C ↔ ∀ ⦃θ₁ θ₂ : Θ⦄, θ₁ ≤ θ₂ → C θ₁ ≤ C θ₂ := Iff.rfl

/-- A parameterized family `C : Θ → Copula` is **negatively ordered** if `θ₁ ≤ θ₂` implies
`C θ₂ ≤ C θ₁` in concordance order. -/
def IsNegativelyOrderedFamily {Θ : Type*} [Preorder Θ] (C : Θ → Copula) : Prop := Antitone C

@[simp, grind =] theorem isNegativelyOrderedFamily_iff {Θ : Type*} [Preorder Θ] {C : Θ → Copula} :
    IsNegativelyOrderedFamily C ↔ ∀ ⦃θ₁ θ₂ : Θ⦄, θ₁ ≤ θ₂ → C θ₂ ≤ C θ₁ := Iff.rfl

/-- Every positively ordered family over a linearly ordered parameter space has a
concordance-ordered range. -/
theorem IsPositivelyOrderedFamily.isConcordanceOrdered_range {Θ : Type*} [LinearOrder Θ]
    {C : Θ → Copula} (hC : IsPositivelyOrderedFamily C) :
    IsConcordanceOrdered (Set.range C) := by
  rintro _ ⟨θ₁, rfl⟩ _ ⟨θ₂, rfl⟩; exact (le_total θ₁ θ₂).imp (fun h ↦ hC h) (fun h ↦ hC h)

/-- Every negatively ordered family over a linearly ordered parameter space has a
concordance-ordered range. -/
theorem IsNegativelyOrderedFamily.isConcordanceOrdered_range {Θ : Type*} [LinearOrder Θ]
    {C : Θ → Copula} (hC : IsNegativelyOrderedFamily C) :
    IsConcordanceOrdered (Set.range C) := by
  rintro _ ⟨θ₁, rfl⟩ _ ⟨θ₂, rfl⟩; exact (le_total θ₂ θ₁).imp (fun h ↦ hC h) (fun h ↦ hC h)

namespace Copula

/-- **Linearly weighted cumulative copula extropy** `(1 / 4) ∫_{[0, 1]^2} u C(u, v) du dv`. -/
def weightedCumExtropy (C : Copula) : ℝ :=
  (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, (p.1 : ℝ) * C p.1 p.2

theorem weightedCumExtropy_def (C : Copula) :
    weightedCumExtropy C =
      (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, (p.1 : ℝ) * C p.1 p.2 := (rfl)

/-- Nonnegativity of `Copula.weightedCumExtropy`. -/
theorem weightedCumExtropy_nonneg (C : Copula) : 0 ≤ weightedCumExtropy C :=
  mul_nonneg (by norm_num)
    (integral_nonneg fun p ↦ mul_nonneg (unitInterval.nonneg p.1) (C.nonneg p.1 p.2))

/-- **Quadratically weighted cumulative copula extropy** `(1 / 4) ∫_{[0, 1]^2} u C(u, v)^2 du dv`
used in the proof of the Blest correlation bound. -/
def weightedSqCumExtropy (C : Copula) : ℝ :=
  (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, (p.1 : ℝ) * (C p.1 p.2) ^ 2

theorem weightedSqCumExtropy_def (C : Copula) :
    weightedSqCumExtropy C =
      (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, (p.1 : ℝ) * (C p.1 p.2) ^ 2 := (rfl)

/-- Nonnegativity of `Copula.weightedSqCumExtropy`. -/
theorem weightedSqCumExtropy_nonneg (C : Copula) : 0 ≤ weightedSqCumExtropy C :=
  mul_nonneg (by norm_num)
    (integral_nonneg fun p ↦ mul_nonneg (unitInterval.nonneg p.1) (sq_nonneg _))

/-- Pointwise dominance `weightedSqCumExtropy C ≤ weightedCumExtropy C` from `C(u, v) ∈ [0, 1]`. -/
theorem weightedSqCumExtropy_le_weightedCumExtropy (C : Copula) :
    weightedSqCumExtropy C ≤ weightedCumExtropy C := by
  rw [weightedSqCumExtropy_def, weightedCumExtropy_def]
  have h1 : Integrable (fun p : unitInterval × unitInterval ↦ (p.1 : ℝ) * (C p.1 p.2) ^ 2) volume :=
    integrable_of_continuous_compact
      ((continuous_subtype_val.comp continuous_fst).mul (C.continuous_uncurry.pow 2))
  have h2 : Integrable (fun p : unitInterval × unitInterval ↦ (p.1 : ℝ) * C p.1 p.2) volume :=
    integrable_of_continuous_compact
      ((continuous_subtype_val.comp continuous_fst).mul C.continuous_uncurry)
  refine mul_le_mul_of_nonneg_left (integral_mono h1 h2 fun p ↦ ?_) (by norm_num)
  refine mul_le_mul_of_nonneg_left ?_ (unitInterval.nonneg p.1)
  nlinarith [C.nonneg p.1 p.2, C.le_one p.1 p.2]

end Copula

/-! #### Empirical Copula Grid and Resubstitution Estimators (Section 6) -/

/-- The `i`-th **first-coordinate order statistic** `x_{(i)}` of a bivariate sample
`sample : Fin n → ℝ × ℝ`, sorted in nondecreasing order via `Tuple.sort`. -/
def sampleOrderStatFst {n : ℕ} (sample : Fin n → ℝ × ℝ) (i : Fin n) : ℝ :=
  (sample (Tuple.sort (fun r ↦ (sample r).1) i)).1

theorem sampleOrderStatFst_def {n : ℕ} (sample : Fin n → ℝ × ℝ) (i : Fin n) :
    sampleOrderStatFst sample i = (sample (Tuple.sort (fun r ↦ (sample r).1) i)).1 := (rfl)

/-- Monotonicity of `sampleOrderStatFst sample`. -/
theorem monotone_sampleOrderStatFst {n : ℕ} (sample : Fin n → ℝ × ℝ) :
    Monotone (sampleOrderStatFst sample) := Tuple.monotone_sort (fun r ↦ (sample r).1)

/-- The `j`-th **second-coordinate order statistic** `y_{(j)}` of a bivariate sample
`sample : Fin n → ℝ × ℝ`, sorted in nondecreasing order via `Tuple.sort`. -/
def sampleOrderStatSnd {n : ℕ} (sample : Fin n → ℝ × ℝ) (j : Fin n) : ℝ :=
  (sample (Tuple.sort (fun r ↦ (sample r).2) j)).2

theorem sampleOrderStatSnd_def {n : ℕ} (sample : Fin n → ℝ × ℝ) (j : Fin n) :
    sampleOrderStatSnd sample j = (sample (Tuple.sort (fun r ↦ (sample r).2) j)).2 := (rfl)

/-- Monotonicity of `sampleOrderStatSnd sample`. -/
theorem monotone_sampleOrderStatSnd {n : ℕ} (sample : Fin n → ℝ × ℝ) :
    Monotone (sampleOrderStatSnd sample) := Tuple.monotone_sort (fun r ↦ (sample r).2)

/-- **Empirical copula grid** `C_n((i + 1) / n, (j + 1) / n)` of a bivariate sample
`sample : Fin n → ℝ × ℝ`, counting the fraction of sample pairs satisfying
`x_r ≤ x_{(i)}` and `y_r ≤ y_{(j)}`. -/
def empiricalCopulaGrid {n : ℕ} (sample : Fin n → ℝ × ℝ) (i j : Fin n) : ℝ :=
  ((Finset.univ.filter fun r : Fin n ↦
      (sample r).1 ≤ sampleOrderStatFst sample i ∧
      (sample r).2 ≤ sampleOrderStatSnd sample j).card : ℝ) / (n : ℝ)

theorem empiricalCopulaGrid_def {n : ℕ} (sample : Fin n → ℝ × ℝ) (i j : Fin n) :
    empiricalCopulaGrid sample i j =
      ((Finset.univ.filter fun r : Fin n ↦
          (sample r).1 ≤ sampleOrderStatFst sample i ∧
          (sample r).2 ≤ sampleOrderStatSnd sample j).card : ℝ) / (n : ℝ) := (rfl)

/-- Nonnegativity of `empiricalCopulaGrid`. -/
theorem empiricalCopulaGrid_nonneg {n : ℕ} (sample : Fin n → ℝ × ℝ) (i j : Fin n) :
    0 ≤ empiricalCopulaGrid sample i j :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound `empiricalCopulaGrid sample i j ≤ 1`. -/
theorem empiricalCopulaGrid_le_one {n : ℕ} (sample : Fin n → ℝ × ℝ) (i j : Fin n) :
    empiricalCopulaGrid sample i j ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Fin.elim0 i
  · rw [empiricalCopulaGrid_def, div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- **Empirical survival copula grid** `C̄_n((i + 1) / n, (j + 1) / n)` of a bivariate sample
`sample : Fin n → ℝ × ℝ`, counting the fraction of sample pairs satisfying
`x_{(i)} < x_r` and `y_{(j)} < y_r`. -/
def empiricalSurvCopulaGrid {n : ℕ} (sample : Fin n → ℝ × ℝ) (i j : Fin n) : ℝ :=
  ((Finset.univ.filter fun r : Fin n ↦
      sampleOrderStatFst sample i < (sample r).1 ∧
      sampleOrderStatSnd sample j < (sample r).2).card : ℝ) / (n : ℝ)

theorem empiricalSurvCopulaGrid_def {n : ℕ} (sample : Fin n → ℝ × ℝ) (i j : Fin n) :
    empiricalSurvCopulaGrid sample i j =
      ((Finset.univ.filter fun r : Fin n ↦
          sampleOrderStatFst sample i < (sample r).1 ∧
          sampleOrderStatSnd sample j < (sample r).2).card : ℝ) / (n : ℝ) := (rfl)

/-- Nonnegativity of `empiricalSurvCopulaGrid`. -/
theorem empiricalSurvCopulaGrid_nonneg {n : ℕ} (sample : Fin n → ℝ × ℝ) (i j : Fin n) :
    0 ≤ empiricalSurvCopulaGrid sample i j :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound `empiricalSurvCopulaGrid sample i j ≤ 1`. -/
theorem empiricalSurvCopulaGrid_le_one {n : ℕ} (sample : Fin n → ℝ × ℝ) (i j : Fin n) :
    empiricalSurvCopulaGrid sample i j ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Fin.elim0 i
  · rw [empiricalSurvCopulaGrid_def, div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- **Resubstitution (plug-in) estimator of cumulative copula extropy**
`(1 / (4 n^2)) ∑_{i, j} C_n((i + 1) / n, (j + 1) / n)^2` with the canonical Riemann-sum prefactor
`1 / (4 n^2)`. -/
def resubCumExtropy {n : ℕ} (sample : Fin n → ℝ × ℝ) : ℝ :=
  (1 / (4 * (n : ℝ) ^ 2)) * ∑ i : Fin n, ∑ j : Fin n, (empiricalCopulaGrid sample i j) ^ 2

theorem resubCumExtropy_def {n : ℕ} (sample : Fin n → ℝ × ℝ) :
    resubCumExtropy sample =
      (1 / (4 * (n : ℝ) ^ 2)) * ∑ i : Fin n, ∑ j : Fin n, (empiricalCopulaGrid sample i j) ^ 2 :=
  (rfl)

/-- Nonnegativity of `resubCumExtropy`. -/
theorem resubCumExtropy_nonneg {n : ℕ} (sample : Fin n → ℝ × ℝ) : 0 ≤ resubCumExtropy sample :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Resubstitution (plug-in) estimator of survival copula extropy**
`(1 / (4 n^2)) ∑_{i, j} C̄_n((i + 1) / n, (j + 1) / n)^2` with the canonical Riemann-sum prefactor
`1 / (4 n^2)`. -/
def resubSurvExtropy {n : ℕ} (sample : Fin n → ℝ × ℝ) : ℝ :=
  (1 / (4 * (n : ℝ) ^ 2)) * ∑ i : Fin n, ∑ j : Fin n, (empiricalSurvCopulaGrid sample i j) ^ 2

theorem resubSurvExtropy_def {n : ℕ} (sample : Fin n → ℝ × ℝ) :
    resubSurvExtropy sample =
      (1 / (4 * (n : ℝ) ^ 2)) *
        ∑ i : Fin n, ∑ j : Fin n, (empiricalSurvCopulaGrid sample i j) ^ 2 := (rfl)

/-- Nonnegativity of `resubSurvExtropy`. -/
theorem resubSurvExtropy_nonneg {n : ℕ} (sample : Fin n → ℝ × ℝ) : 0 ≤ resubSurvExtropy sample :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Printed resubstitution estimator of cumulative copula extropy** with prefactor
`1 / (670 n^2)`. -/
def printedResubCumExtropy {n : ℕ} (sample : Fin n → ℝ × ℝ) : ℝ :=
  (1 / (670 * (n : ℝ) ^ 2)) * ∑ i : Fin n, ∑ j : Fin n, (empiricalCopulaGrid sample i j) ^ 2

theorem printedResubCumExtropy_def {n : ℕ} (sample : Fin n → ℝ × ℝ) :
    printedResubCumExtropy sample =
      (1 / (670 * (n : ℝ) ^ 2)) *
        ∑ i : Fin n, ∑ j : Fin n, (empiricalCopulaGrid sample i j) ^ 2 := (rfl)

/-- Exact scaling relation `printedResubCumExtropy = (2 / 335) * resubCumExtropy`. -/
theorem printedResubCumExtropy_eq_mul {n : ℕ} (sample : Fin n → ℝ × ℝ) :
    printedResubCumExtropy sample = (2 / 335 : ℝ) * resubCumExtropy sample := by
  rw [printedResubCumExtropy_def, resubCumExtropy_def]; ring

/-- **Printed resubstitution estimator of survival copula extropy** with prefactor
`1 / (670 n^2)`. -/
def printedResubSurvExtropy {n : ℕ} (sample : Fin n → ℝ × ℝ) : ℝ :=
  (1 / (670 * (n : ℝ) ^ 2)) * ∑ i : Fin n, ∑ j : Fin n, (empiricalSurvCopulaGrid sample i j) ^ 2

theorem printedResubSurvExtropy_def {n : ℕ} (sample : Fin n → ℝ × ℝ) :
    printedResubSurvExtropy sample =
      (1 / (670 * (n : ℝ) ^ 2)) *
        ∑ i : Fin n, ∑ j : Fin n, (empiricalSurvCopulaGrid sample i j) ^ 2 := (rfl)

/-- Exact scaling relation `printedResubSurvExtropy = (2 / 335) * resubSurvExtropy`. -/
theorem printedResubSurvExtropy_eq_mul {n : ℕ} (sample : Fin n → ℝ × ℝ) :
    printedResubSurvExtropy sample = (2 / 335 : ℝ) * resubSurvExtropy sample := by
  rw [printedResubSurvExtropy_def, resubSurvExtropy_def]; ring

end Papers.arxiv_2311_08061

end

end
