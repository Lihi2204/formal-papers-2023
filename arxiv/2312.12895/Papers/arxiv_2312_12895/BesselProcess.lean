module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Junker, "On the Path Integral
   Formulation of Wigner-Dunkl Quantum Mechanics", arXiv:2312.12895,
   https://arxiv.org/abs/2312.12895, DOI: https://doi.org/10.1088/1751-8121/ad213d. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12895.BesselKernel
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.SkorokhodSpace.Cylindrical
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Kernel.WithDensity
public import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF

import TauCeti.Probability.Distributions.NoncentralChi.PDF

/-!
# Bessel Transition Kernels, Ionescu–Tulcea Trajectories, and Euclidean Radial Bridges

Formalization of the Bessel Markov transition kernels (`\eqref{BesselGen}`, `\eqref{Bdensity}`–
`\eqref{altBdensity}`), Ionescu–Tulcea trajectory laws, and the `d = 2α + 2` Euclidean Brownian
radial bridges on `C(ℝ≥0, ℝ)` and `SkorokhodSpace ℝ` from Section 5 and Appendix A of Georg Junker,
*"On the Path Integral Formulation of Wigner-Dunkl Quantum Mechanics"* (`arXiv:2312.12895v1`),
under standard Lean axioms. Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_12895

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory Real

/-! ### 1. Markov Transition Kernel (`\eqref{Bdensity}`–`\eqref{altBdensity}`) -/

private lemma measurable_besselTransitionDensity_pair (α : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Measurable (Function.uncurry fun x y ↦ ENNReal.ofReal (besselTransitionDensity α τ x y)) :=
  ENNReal.measurable_ofReal.comp (continuous_besselTransitionDensity hτ).measurable

private lemma measurable_besselTransitionDensity_right (α : ℝ) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    Measurable fun y : ℝ ↦ ENNReal.ofReal (besselTransitionDensity α τ x y) :=
  ENNReal.measurable_ofReal.comp
    ((continuous_besselTransitionDensity hτ).comp (f := fun y ↦ (x, y)) (by fun_prop)).measurable

private lemma measurable_besselAsymmDensity (α : ℝ) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    Measurable fun y : ℝ ↦ if 0 < y then ENNReal.ofReal (besselAsymmDensity α τ y x) else 0 := by
  refine Measurable.ite measurableSet_Ioi (ENNReal.measurable_ofReal.comp ?_) measurable_const
  rw [show (fun y : ℝ ↦ besselAsymmDensity α τ y x) =
      fun y ↦ 2 * y ^ (2 * α + 1) * besselTransitionDensity α τ y x from
    funext fun y ↦ besselAsymmDensity_def α τ y x]
  exact (measurable_const.mul (measurable_id.pow_const _)).mul
    ((continuous_besselTransitionDensity hτ).comp (f := fun y ↦ (y, x)) (by fun_prop)).measurable

/-- Markov transition kernel of the Bessel process (`α > -1`) at time `τ` against
`besselSpeedMeasure α` (`τ > 0`), or `Kernel.id` (`τ ≤ 0`). -/
def besselTransitionKernel (α : ℝ) (hα : -1 < α) (τ : ℝ) : Kernel ℝ ℝ :=
  if 0 < τ then
    have : SigmaFinite (besselSpeedMeasure α) := sigmaFinite_besselSpeedMeasure hα
    Kernel.withDensity (Kernel.const ℝ (besselSpeedMeasure α))
      fun x y ↦ ENNReal.ofReal (besselTransitionDensity α τ x y)
  else Kernel.id

/-- Definitional unfolding of `besselTransitionKernel`. -/
theorem besselTransitionKernel_def (α : ℝ) (hα : -1 < α) (τ : ℝ) :
    besselTransitionKernel α hα τ =
      if 0 < τ then
        have : SigmaFinite (besselSpeedMeasure α) := sigmaFinite_besselSpeedMeasure hα
        Kernel.withDensity (Kernel.const ℝ (besselSpeedMeasure α))
          fun x y ↦ ENNReal.ofReal (besselTransitionDensity α τ x y)
      else Kernel.id := by rfl

/-- Pointwise measure evaluation of `besselTransitionKernel`. -/
@[simp]
theorem besselTransitionKernel_apply (α : ℝ) (hα : -1 < α) (τ x : ℝ) :
    besselTransitionKernel α hα τ x =
      if 0 < τ then
        (besselSpeedMeasure α).withDensity fun y ↦ ENNReal.ofReal (besselTransitionDensity α τ x y)
      else Measure.dirac x := by
  by_cases hτ : 0 < τ
  · have : SigmaFinite (besselSpeedMeasure α) := sigmaFinite_besselSpeedMeasure hα
    rw [besselTransitionKernel_def, ite_eq_left hτ, ite_eq_left hτ,
      Kernel.withDensity_apply _ (measurable_besselTransitionDensity_pair α hτ), Kernel.const_apply]
  · rw [besselTransitionKernel_def, ite_eq_right hτ, ite_eq_right hτ, Kernel.id_apply]

/-- Pointwise positive-time evaluation of `besselTransitionKernel`. -/
theorem besselTransitionKernel_apply_of_pos {α : ℝ} (hα : -1 < α) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    besselTransitionKernel α hα τ x = (besselSpeedMeasure α).withDensity
      fun y ↦ ENNReal.ofReal (besselTransitionDensity α τ x y) := by simp [hτ]

/-- Pointwise nonpositive-time evaluation of `besselTransitionKernel`. -/
theorem besselTransitionKernel_apply_of_nonpos {α : ℝ} (hα : -1 < α) {τ : ℝ} (hτ : τ ≤ 0)
    (x : ℝ) : besselTransitionKernel α hα τ x = Measure.dirac x := by simp [not_lt.mpr hτ]

/-- Nonnegativity of `besselAsymmDensity α τ x y` for `-1 < α` and `0 ≤ x`. -/
theorem besselAsymmDensity_nonneg {α : ℝ} (hα : -1 < α) (τ : ℝ) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    0 ≤ besselAsymmDensity α τ x y := by
  rw [besselAsymmDensity_def]
  exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx _))
    (besselTransitionDensity_nonneg hα τ x y)

/-- Strict positivity of `besselAsymmDensity α τ x y` for `-1 < α`, `0 < τ`, and `0 < x`. -/
theorem besselAsymmDensity_pos {α τ : ℝ} (hα : -1 < α) (hτ : 0 < τ) {x : ℝ} (hx : 0 < x)
    (y : ℝ) : 0 < besselAsymmDensity α τ x y := by
  rw [besselAsymmDensity_def]
  exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hx _))
    (besselTransitionDensity_pos hα hτ x y)

/-- Lebesgue-density presentation of `besselTransitionKernel` (`0 < τ`)
via `\eqref{altBdensity}`. -/
theorem besselTransitionKernel_eq_withDensity_besselAsymmDensity {α : ℝ} (hα : -1 < α)
    {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    besselTransitionKernel α hα τ x =
      volume.withDensity fun y ↦
        if 0 < y then ENNReal.ofReal (besselAsymmDensity α τ y x) else 0 := by
  have hm1 : Measurable fun y : ℝ ↦ if 0 < y then ENNReal.ofReal (y ^ (2 * α + 1)) else 0 :=
    Measurable.ite measurableSet_Ioi (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
      measurable_const
  have hm2 := measurable_besselTransitionDensity_right α hτ x
  rw [besselTransitionKernel_apply_of_pos hα hτ, besselSpeedMeasure_def, withDensity_smul_measure,
    ← withDensity_smul _ hm2, besselMeasure1D_def, ← withDensity_mul _ hm1 (hm2.const_smul 2)]
  congr 1; ext y; by_cases hy : 0 < y
  · simp only [hy, ↓reduceIte, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [besselAsymmDensity_def, besselTransitionDensity_comm α τ y x]; ring
  · simp [hy]

/-- `besselTransitionKernel α hα τ x` assigns zero measure to `(-∞, 0]` when `0 < τ`. -/
theorem besselTransitionKernel_Iic_zero {α : ℝ} (hα : -1 < α) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    besselTransitionKernel α hα τ x (Set.Iic 0) = 0 := by
  rw [besselTransitionKernel_eq_withDensity_besselAsymmDensity hα hτ,
    withDensity_apply _ measurableSet_Iic]
  exact setLIntegral_eq_zero measurableSet_Iic fun y hy ↦ by simp [not_lt.mpr (Set.mem_Iic.mp hy)]

/-- For `0 < τ`, a sample drawn from `besselTransitionKernel α hα τ x` is almost surely positive. -/
theorem ae_pos_besselTransitionKernel {α : ℝ} (hα : -1 < α) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    ∀ᵐ y ∂(besselTransitionKernel α hα τ x), 0 < y := by
  rw [ae_iff, show {y : ℝ | ¬ 0 < y} = Set.Iic 0 by ext y; simp]
  exact besselTransitionKernel_Iic_zero hα hτ x

/-- For `0 ≤ x` and `τ : ℝ`, a sample from `besselTransitionKernel α hα τ x` is a.s. `≥ 0`. -/
theorem ae_nonneg_besselTransitionKernel {α : ℝ} (hα : -1 < α) (τ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ y ∂(besselTransitionKernel α hα τ x), 0 ≤ y := by
  by_cases hτ : 0 < τ
  · exact (ae_pos_besselTransitionKernel hα hτ x).mono fun _ hy ↦ hy.le
  · rw [besselTransitionKernel_apply_of_nonpos hα (not_lt.mp hτ), ae_dirac_iff measurableSet_Ici]
    exact hx

/-- Exact null-set characterization of `besselTransitionKernel α hα τ x` for `0 < τ`. -/
theorem besselTransitionKernel_apply_eq_zero_iff {α : ℝ} (hα : -1 < α) {τ : ℝ} (hτ : 0 < τ)
    (x : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    besselTransitionKernel α hα τ x s = 0 ↔ volume (s ∩ Set.Ioi 0) = 0 := by
  rw [besselTransitionKernel_eq_withDensity_besselAsymmDensity hα hτ, withDensity_apply _ hs,
    setLIntegral_eq_zero_iff' hs (measurable_besselAsymmDensity α hτ x).aemeasurable, ae_iff]
  refine iff_of_eq (congrArg (fun E ↦ volume E = 0) ?_)
  ext y; by_cases hy : 0 < y <;> simp [hy, (besselAsymmDensity_pos hα hτ · x)]

/-- Every open set meeting `(0, ∞)` has positive mass under `besselTransitionKernel` (`0 < τ`). -/
theorem besselTransitionKernel_apply_pos_of_isOpen {α : ℝ} (hα : -1 < α) {τ : ℝ} (hτ : 0 < τ)
    (x : ℝ) {U : Set ℝ} (hU : IsOpen U) (hUne : (U ∩ Set.Ioi 0).Nonempty) :
    0 < besselTransitionKernel α hα τ x U := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  rw [besselTransitionKernel_apply_eq_zero_iff hα hτ x hU.measurableSet] at h0
  exact ((hU.inter isOpen_Ioi).measure_pos volume hUne).ne' h0

private lemma besselTransitionKernel_univ {α : ℝ} (hα : -1 < α) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    besselTransitionKernel α hα τ x Set.univ = 1 := by
  rw [besselTransitionKernel_eq_withDensity_besselAsymmDensity hα hτ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ y : ℝ, Set.indicator (Set.Ioi 0)
    (fun y ↦ ENNReal.ofReal (besselAsymmDensity α τ y x)) y) = 1
  have hint : IntegrableOn (fun y : ℝ ↦ besselAsymmDensity α τ y x) (Set.Ioi 0) volume :=
    (integrableOn_mul_besselTransitionDensity hα hτ x).congr_fun
      (fun y _ ↦ by rw [besselAsymmDensity_def, besselTransitionDensity_comm]) measurableSet_Ioi
  rw [lintegral_indicator measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ (besselAsymmDensity_pos hα hτ hy x).le),
    integral_besselAsymmDensity hα hτ x, ENNReal.ofReal_one]

/-- `besselTransitionKernel α hα τ` is a Markov kernel for every `-1 < α` and `τ : ℝ`. -/
instance instIsMarkovKernelBesselTransitionKernel (α : ℝ) (hα : -1 < α) (τ : ℝ) :
    IsMarkovKernel (besselTransitionKernel α hα τ) := by
  by_cases hτ : 0 < τ
  · exact ⟨fun x ↦ ⟨besselTransitionKernel_univ hα hτ x⟩⟩
  · rw [besselTransitionKernel_def, ite_eq_right hτ]; infer_instance

/-- Lebesgue integral against `besselTransitionKernel α hα τ x` via `besselSpeedMeasure α`. -/
theorem lintegral_besselTransitionKernel_speedMeasure {α : ℝ} (hα : -1 < α) {τ : ℝ} (hτ : 0 < τ)
    (x : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(besselTransitionKernel α hα τ x) =
      ∫⁻ y, ENNReal.ofReal (besselTransitionDensity α τ x y) * g y ∂(besselSpeedMeasure α) := by
  rw [besselTransitionKernel_apply_of_pos hα hτ, lintegral_withDensity_eq_lintegral_mul _
    (measurable_besselTransitionDensity_right α hτ x) hg]; rfl

/-- Lebesgue integral against `besselTransitionKernel α hα τ x` via `besselAsymmDensity`. -/
theorem lintegral_besselTransitionKernel {α : ℝ} (hα : -1 < α) {τ : ℝ} (hτ : 0 < τ) (x : ℝ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(besselTransitionKernel α hα τ x) =
      ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (besselAsymmDensity α τ y x) * g y := by
  rw [besselTransitionKernel_eq_withDensity_besselAsymmDensity hα hτ,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_besselAsymmDensity α hτ x) hg,
    ← lintegral_indicator measurableSet_Ioi]
  congr 1; ext y; simp [Set.indicator_apply]

/-- Bochner integral against `besselTransitionKernel α hα τ x` via `besselSpeedMeasure α`. -/
theorem integral_besselTransitionKernel_speedMeasure {α : ℝ} (hα : -1 < α) {τ : ℝ} (hτ : 0 < τ)
    (x : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ y, f y ∂(besselTransitionKernel α hα τ x) =
      ∫ y, besselTransitionDensity α τ x y • f y ∂(besselSpeedMeasure α) := by
  rw [besselTransitionKernel_apply_of_pos hα hτ, integral_withDensity_eq_integral_toReal_smul
    (measurable_besselTransitionDensity_right α hτ x) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (besselTransitionDensity_nonneg hα τ x y)])

/-- Bochner integral against `besselTransitionKernel α hα τ x` via `besselAsymmDensity`. -/
theorem integral_besselTransitionKernel {α : ℝ} (hα : -1 < α) {τ : ℝ} (hτ : 0 < τ) (x : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ y, f y ∂(besselTransitionKernel α hα τ x) =
      ∫ y in Set.Ioi (0 : ℝ), besselAsymmDensity α τ y x • f y := by
  rw [integral_besselTransitionKernel_speedMeasure hα hτ x f,
    integral_besselSpeedMeasure_eq_setIntegral]
  exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
    rw [smul_smul, besselAsymmDensity_def, besselTransitionDensity_comm α τ y x]

/-- Integrability criterion against `besselTransitionKernel α hα τ x` via `besselSpeedMeasure α`. -/
theorem integrable_besselTransitionKernel_iff_speedMeasure {α : ℝ} (hα : -1 < α) {τ : ℝ}
    (hτ : 0 < τ) (x : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    Integrable f (besselTransitionKernel α hα τ x) ↔
      Integrable (fun y ↦ besselTransitionDensity α τ x y • f y) (besselSpeedMeasure α) := by
  rw [besselTransitionKernel_apply_of_pos hα hτ, integrable_withDensity_iff_integrable_smul'
    (measurable_besselTransitionDensity_right α hτ x) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (ae_of_all _ fun y ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (besselTransitionDensity_nonneg hα τ x y)])

/-- Integrability criterion against `besselTransitionKernel α hα τ x` via `besselAsymmDensity`. -/
theorem integrable_besselTransitionKernel_iff {α : ℝ} (hα : -1 < α) {τ : ℝ} (hτ : 0 < τ) (x : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    Integrable f (besselTransitionKernel α hα τ x) ↔
      IntegrableOn (fun y ↦ besselAsymmDensity α τ y x • f y) (Set.Ioi 0) volume := by
  rw [besselTransitionKernel_eq_withDensity_besselAsymmDensity hα hτ,
    integrable_withDensity_iff_integrable_smul' (measurable_besselAsymmDensity α hτ x)
      (ae_of_all _ fun y ↦ by split_ifs <;> simp), ← integrable_indicator_iff measurableSet_Ioi]
  refine integrable_congr (ae_of_all _ fun y ↦ ?_)
  by_cases hy : 0 < y
  · simp [hy, ENNReal.toReal_ofReal (besselAsymmDensity_nonneg hα τ hy.le x)]
  · simp [hy]

/-- **Chapman–Kolmogorov semigroup identity (`\eqref{Bconvolution}`)** for
`besselTransitionKernel`. -/
theorem besselTransitionKernel_comp {α : ℝ} (hα : -1 < α) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    (besselTransitionKernel α hα τ₁) ∘ₖ (besselTransitionKernel α hα τ₂) =
      besselTransitionKernel α hα (τ₁ + τ₂) := by
  rcases hτ₁.eq_or_lt with rfl | hτ₁_pos
  · rw [besselTransitionKernel_def α hα 0, ite_eq_right (not_lt.mpr le_rfl), Kernel.id_comp,
      zero_add]
  rcases hτ₂.eq_or_lt with rfl | hτ₂_pos
  · rw [besselTransitionKernel_def α hα 0, ite_eq_right (not_lt.mpr le_rfl), Kernel.comp_id,
      add_zero]
  refine Kernel.ext_fun fun z g hg ↦ ?_
  have : SigmaFinite (besselSpeedMeasure α) := sigmaFinite_besselSpeedMeasure hα
  rw [Kernel.lintegral_comp _ _ _ hg,
    lintegral_besselTransitionKernel_speedMeasure hα (add_pos hτ₁_pos hτ₂_pos) z hg,
    lintegral_besselTransitionKernel_speedMeasure hα hτ₂_pos z hg.lintegral_kernel]
  simp_rw [lintegral_besselTransitionKernel_speedMeasure hα hτ₁_pos _ hg]
  have hm1 : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (besselTransitionDensity α τ₂ z p.1) *
        (ENNReal.ofReal (besselTransitionDensity α τ₁ p.1 p.2) * g p.2) :=
    ((measurable_besselTransitionDensity_right α hτ₂_pos z).comp measurable_fst).mul
      ((measurable_besselTransitionDensity_pair α hτ₁_pos).mul (hg.comp measurable_snd))
  have hmul (y : ℝ) : Measurable fun x ↦ ENNReal.ofReal (besselTransitionDensity α τ₁ y x) * g x :=
    (measurable_besselTransitionDensity_right α hτ₁_pos y).mul hg
  have hm_prod (x : ℝ) : Measurable fun y : ℝ ↦
      ENNReal.ofReal (besselTransitionDensity α τ₂ z y * besselTransitionDensity α τ₁ y x) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_besselTransitionDensity hτ₂_pos).comp (f := fun y ↦ (z, y))
        (by fun_prop)).measurable.mul ((continuous_besselTransitionDensity hτ₁_pos).comp
        (f := fun y ↦ (y, x)) (by fun_prop)).measurable)
  calc (∫⁻ y, ENNReal.ofReal (besselTransitionDensity α τ₂ z y) *
        ∫⁻ x, ENNReal.ofReal (besselTransitionDensity α τ₁ y x) * g x
          ∂(besselSpeedMeasure α) ∂(besselSpeedMeasure α))
      = ∫⁻ x, (∫⁻ y, ENNReal.ofReal (besselTransitionDensity α τ₂ z y *
          besselTransitionDensity α τ₁ y x) ∂(besselSpeedMeasure α)) * g x
          ∂(besselSpeedMeasure α) := by
        rw [lintegral_congr fun y ↦ (lintegral_const_mul _ (hmul y)).symm,
          lintegral_lintegral_swap hm1.aemeasurable]
        refine lintegral_congr fun x ↦ (lintegral_congr fun y ↦ ?_).trans
          (lintegral_mul_const _ (hm_prod x))
        rw [ENNReal.ofReal_mul (besselTransitionDensity_nonneg hα τ₂ z y), mul_assoc]
    _ = ∫⁻ x, ENNReal.ofReal (besselTransitionDensity α (τ₁ + τ₂) z x) * g x
          ∂(besselSpeedMeasure α) := by
        refine lintegral_congr fun x ↦ ?_
        have hck := besselTransitionDensity_add_speedMeasure hα hτ₁_pos hτ₂_pos z x
        have hint : Integrable (fun y ↦
            besselTransitionDensity α τ₂ z y * besselTransitionDensity α τ₁ y x)
            (besselSpeedMeasure α) := by
          by_contra hnot; rw [integral_undef hnot] at hck
          exact (besselTransitionDensity_pos hα (add_pos hτ₁_pos hτ₂_pos) z x).ne' hck
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y ↦ mul_nonneg
          (besselTransitionDensity_nonneg hα τ₂ z y)
          (besselTransitionDensity_nonneg hα τ₁ y x)), ← hck]

/-! ### 2. Ionescu–Tulcea Trajectory Probability Measure -/

/-- One-step Ionescu–Tulcea transition kernel along time grid `t : ℕ → ℝ` (`α > -1`). -/
def besselStepKernel (α : ℝ) (hα : -1 < α) (t : ℕ → ℝ) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, ℝ) ℝ :=
  (besselTransitionKernel α hα (t (n + 1) - t n)).comap
    (fun u ↦ u ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

/-- Definitional unfolding of `besselStepKernel`. -/
theorem besselStepKernel_def (α : ℝ) (hα : -1 < α) (t : ℕ → ℝ) (n : ℕ) :
    besselStepKernel α hα t n = (besselTransitionKernel α hα (t (n + 1) - t n)).comap
      (fun u ↦ u ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _) := by rfl

/-- Pointwise evaluation of `besselStepKernel`. -/
@[simp]
theorem besselStepKernel_apply (α : ℝ) (hα : -1 < α) (t : ℕ → ℝ) (n : ℕ)
    (u : Π _ : Finset.Iic n, ℝ) : besselStepKernel α hα t n u =
      besselTransitionKernel α hα (t (n + 1) - t n) (u ⟨n, Finset.mem_Iic.2 le_rfl⟩) := by rfl

/-- `besselStepKernel α hα t n` is a Markov kernel for every `n : ℕ`. -/
instance instIsMarkovKernelBesselStepKernel (α : ℝ) (hα : -1 < α) (t : ℕ → ℝ) (n : ℕ) :
    IsMarkovKernel (besselStepKernel α hα t n) :=
  inferInstanceAs (IsMarkovKernel (Kernel.comap _ _ _))

/-- Ionescu–Tulcea discrete-time Bessel trajectory probability measure on `ℕ → ℝ` started at `y`. -/
def besselTrajMeasure (α : ℝ) (hα : -1 < α) (t : ℕ → ℝ) (y : ℝ) : Measure (ℕ → ℝ) :=
  Kernel.trajMeasure (X := fun _ ↦ ℝ) (Measure.dirac y) (besselStepKernel α hα t)

/-- Definitional unfolding of `besselTrajMeasure`. -/
theorem besselTrajMeasure_def (α : ℝ) (hα : -1 < α) (t : ℕ → ℝ) (y : ℝ) :
    besselTrajMeasure α hα t y =
      Kernel.trajMeasure (X := fun _ ↦ ℝ) (Measure.dirac y) (besselStepKernel α hα t) := by rfl

/-- `besselTrajMeasure α hα t y` is a probability measure on `ℕ → ℝ`. -/
instance instIsProbabilityMeasureBesselTrajMeasure (α : ℝ) (hα : -1 < α) (t : ℕ → ℝ) (y : ℝ) :
    IsProbabilityMeasure (besselTrajMeasure α hα t y) := by
  rw [besselTrajMeasure_def]; infer_instance

/-- Identification of `besselTrajMeasure α hα t y` with `Kernel.traj` started from `fun _ ↦ y`. -/
theorem besselTrajMeasure_eq_traj (α : ℝ) (hα : -1 < α) (t : ℕ → ℝ) (y : ℝ) :
    besselTrajMeasure α hα t y =
      Kernel.traj (X := fun _ ↦ ℝ) (besselStepKernel α hα t) 0 (fun _ ↦ y) := by
  rw [besselTrajMeasure_def, Kernel.trajMeasure, Measure.map_dirac y,
    Measure.dirac_bind (Kernel.measurable _)]; rfl

/-- Time-zero marginal of `besselTrajMeasure α hα t y` is `Measure.dirac y`. -/
theorem besselTrajMeasure_map_eval_zero (α : ℝ) (hα : -1 < α) (t : ℕ → ℝ) (y : ℝ) :
    (besselTrajMeasure α hα t y).map (fun x ↦ x 0) = Measure.dirac y := by
  let i₀ : ↥(Finset.Iic (0 : ℕ)) := ⟨0, Finset.mem_Iic.2 le_rfl⟩
  rw [besselTrajMeasure_eq_traj, show (fun x : ℕ → ℝ ↦ x 0) =
      (fun u : Π _ : Finset.Iic (0 : ℕ), ℝ ↦ u i₀) ∘ Preorder.frestrictLe 0 from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Kernel.map_apply _ (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Kernel.id_apply, Measure.map_dirac]

/-- Paths drawn from `besselTrajMeasure α hα t y` almost surely start at `y`. -/
theorem besselTrajMeasure_ae_eval_zero (α : ℝ) (hα : -1 < α) (t : ℕ → ℝ) (y : ℝ) :
    ∀ᵐ x ∂(besselTrajMeasure α hα t y), x 0 = y :=
  HasLaw.ae_eq_of_dirac
    ⟨(measurable_pi_apply 0).aemeasurable, besselTrajMeasure_map_eval_zero α hα t y⟩

/-- Exact one-step marginal of `besselTrajMeasure α hα t y` at index `1`. -/
theorem besselTrajMeasure_map_eval_one (α : ℝ) (hα : -1 < α) (t : ℕ → ℝ) (y : ℝ) :
    (besselTrajMeasure α hα t y).map (fun x ↦ x 1) = besselTransitionKernel α hα (t 1 - t 0) y := by
  rw [besselTrajMeasure_eq_traj, show (fun x : ℕ → ℝ ↦ x 1) = fun x : ℕ → ℝ ↦ x (0 + 1) from rfl,
    ← Kernel.map_apply _ (measurable_pi_apply (0 + 1)),
    Kernel.map_traj_succ_self (X := fun _ ↦ ℝ) (κ := besselStepKernel α hα t) (a := 0)]; rfl

private theorem traj_besselStepKernel_map_eval {α : ℝ} (hα : -1 < α) {t : ℕ → ℝ}
    (ht : Monotone t) {b c : ℕ} (hbc : b ≤ c) (u : Π _ : Finset.Iic b, ℝ) :
    (Kernel.traj (X := fun _ ↦ ℝ) (besselStepKernel α hα t) b u).map (fun z ↦ z c) =
      besselTransitionKernel α hα (t c - t b) (u ⟨b, Finset.mem_Iic.2 le_rfl⟩) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hbc
  induction k with
  | zero =>
    let ib : ↥(Finset.Iic b) := ⟨b, Finset.mem_Iic.2 le_rfl⟩
    rw [show (fun z : ℕ → ℝ ↦ z (b + 0)) =
        (fun v : Π _ : Finset.Iic b, ℝ ↦ v ib) ∘ Preorder.frestrictLe b from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Kernel.map_apply _ (Preorder.measurable_frestrictLe b), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Kernel.id_apply, Measure.map_dirac, add_zero, sub_self,
      besselTransitionKernel_apply_of_nonpos hα le_rfl]
  | succ k ih =>
    have hbk : b ≤ b + k := Nat.le_add_right b k
    have hmap := congrArg Measure.snd (Kernel.partialTraj_compProd_eq_map_traj
      (X := fun _ ↦ ℝ) (κ := besselStepKernel α hα t) hbk (x₀ := u))
    rw [Measure.snd_compProd, Measure.snd_map_prodMk (by fun_prop) (by fun_prop),
      ← Kernel.traj_map_frestrictLe b (b + k),
      Kernel.map_apply _ (Preorder.measurable_frestrictLe (b + k))] at hmap
    have hbind : (besselStepKernel α hα t (b + k)) ∘ₘ
          (Kernel.traj (X := fun _ ↦ ℝ) (besselStepKernel α hα t) b u).map
            (Preorder.frestrictLe (b + k)) =
        (besselTransitionKernel α hα (t (b + k + 1) - t (b + k))) ∘ₘ
          (Kernel.traj (X := fun _ ↦ ℝ) (besselStepKernel α hα t) b u).map
            (fun z ↦ z (b + k)) := by
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.bind_apply hs (Kernel.aemeasurable _),
        lintegral_map (Kernel.measurable_coe _ hs) (Preorder.measurable_frestrictLe (b + k)),
        lintegral_map (Kernel.measurable_coe _ hs) (measurable_pi_apply (b + k))]; rfl
    rw [show b + (k + 1) = b + k + 1 by ring, ← hmap, hbind, ih hbk, ← Kernel.comp_apply,
      besselTransitionKernel_comp hα (sub_nonneg.mpr (ht (Nat.le_succ (b + k))))
        (sub_nonneg.mpr (ht hbk))]
    congr 2; ring

/-- Exact `n`-step marginal of `besselTrajMeasure α hα t y` along any monotone time grid `t`. -/
theorem besselTrajMeasure_map_eval {α : ℝ} (hα : -1 < α) {t : ℕ → ℝ} (ht : Monotone t)
    (y : ℝ) (n : ℕ) : (besselTrajMeasure α hα t y).map (fun x ↦ x n) =
      besselTransitionKernel α hα (t n - t 0) y := by
  rw [besselTrajMeasure_eq_traj]
  exact traj_besselStepKernel_map_eval hα ht (Nat.zero_le n) (fun _ ↦ y)

/-- Starting at `y ≥ 0` on monotone `t`, `besselTrajMeasure α hα t y` is a.s. nonnegative. -/
theorem besselTrajMeasure_ae_nonneg {α : ℝ} (hα : -1 < α) {t : ℕ → ℝ} (ht : Monotone t)
    {y : ℝ} (hy : 0 ≤ y) : ∀ᵐ x ∂(besselTrajMeasure α hα t y), ∀ n : ℕ, 0 ≤ x n := by
  refine ae_all_iff.mpr fun n ↦ ?_
  exact (HasLaw.ae_iff ⟨(measurable_pi_apply n).aemeasurable, besselTrajMeasure_map_eval hα ht y n⟩
    (measurableSet_Ici.mem : Measurable fun z : ℝ ↦ 0 ≤ z)).mpr
    (ae_nonneg_besselTransitionKernel hα (t n - t 0) hy)

/-- General Ionescu–Tulcea conditional expectation identity for `besselTrajMeasure`. -/
theorem condExp_besselTrajMeasure (α : ℝ) (hα : -1 < α) (t : ℕ → ℝ) (y : ℝ) (b : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : (ℕ → ℝ) → E} (hf : Integrable f (besselTrajMeasure α hα t y)) :
    (besselTrajMeasure α hα t y)[f | Filtration.piLE b] =ᵐ[besselTrajMeasure α hα t y]
      fun x ↦ ∫ z, f z ∂Kernel.traj (X := fun _ ↦ ℝ) (besselStepKernel α hα t) b
        (Preorder.frestrictLe b x) := by
  rw [besselTrajMeasure_eq_traj] at hf ⊢; exact Kernel.condExp_traj (Nat.zero_le b) hf

/-- One-step Markov conditional expectation identity for `besselTrajMeasure`. -/
theorem condExp_besselTrajMeasure_eval_succ (α : ℝ) (hα : -1 < α) (t : ℕ → ℝ) (y : ℝ) (b : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} (hg : StronglyMeasurable g)
    (hint : Integrable (fun x ↦ g (x (b + 1))) (besselTrajMeasure α hα t y)) :
    (besselTrajMeasure α hα t y)[fun x ↦ g (x (b + 1)) | Filtration.piLE b]
      =ᵐ[besselTrajMeasure α hα t y]
        fun x ↦ ∫ w, g w ∂besselTransitionKernel α hα (t (b + 1) - t b) (x b) := by
  filter_upwards [condExp_besselTrajMeasure α hα t y b hint] with x hx
  rw [hx, ← integral_map (measurable_pi_apply (b + 1)).aemeasurable hg.aestronglyMeasurable,
    ← Kernel.map_apply _ (measurable_pi_apply (b + 1)),
    Kernel.map_traj_succ_self (X := fun _ ↦ ℝ) (κ := besselStepKernel α hα t)]; rfl

/-- Multi-step Markov conditional expectation identity for `besselTrajMeasure` (`b ≤ c`). -/
theorem condExp_besselTrajMeasure_eval {α : ℝ} (hα : -1 < α) {t : ℕ → ℝ} (ht : Monotone t)
    (y : ℝ) {b c : ℕ} (hbc : b ≤ c)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} (hg : StronglyMeasurable g)
    (hint : Integrable (fun x ↦ g (x c)) (besselTrajMeasure α hα t y)) :
    (besselTrajMeasure α hα t y)[fun x ↦ g (x c) | Filtration.piLE b]
      =ᵐ[besselTrajMeasure α hα t y]
        fun x ↦ ∫ w, g w ∂besselTransitionKernel α hα (t c - t b) (x b) := by
  filter_upwards [condExp_besselTrajMeasure α hα t y b hint] with x hx
  rw [hx, ← integral_map (measurable_pi_apply c).aemeasurable hg.aestronglyMeasurable,
    traj_besselStepKernel_map_eval hα ht hbc]; rfl

/-! ### 3. Integer-Dimension `d = 2α + 2` Euclidean and Continuous-Path Bessel Bridge -/

/-- Modified-Bessel formula for `noncentralChiSquaredPDF (d : ℝ) l u` (`1 ≤ d`, `0 < l, u`). -/
theorem noncentralChiSquaredPDF_eq_besselI {d : ℕ} (hd : 1 ≤ d) {l : ℝ≥0} (hl : 0 < l)
    {u : ℝ} (hu : 0 < u) :
    TauCeti.Probability.noncentralChiSquaredPDF (d : ℝ) l u =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(u + (l : ℝ)) / 2) *
        (u / (l : ℝ)) ^ ((d : ℝ) / 4 - 1 / 2) *
        Real.besselI ((d : ℝ) / 2 - 1) (Real.sqrt ((l : ℝ) * u))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [TauCeti.Probability.noncentralChiSquaredPDF_eq_ofReal,
    TauCeti.Probability.noncentralChiSquaredPDFReal_eq_besselI hd_pos.le hl hu]

/-- Zero-noncentrality reduction of `noncentralChiSquaredPDF` to `chiSquaredPDF`. -/
theorem noncentralChiSquaredPDF_zero_eq_chiSquaredPDF {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : 0 < u) :
    TauCeti.Probability.noncentralChiSquaredPDF (d : ℝ) 0 u =
      TauCeti.Probability.chiSquaredPDF (d : ℝ) u := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [TauCeti.Probability.noncentralChiSquaredPDF_zero_noncentrality, ite_eq_left ⟨hd_pos.le, hu⟩]

private theorem noncentralChiMeasure_eq_besselTransitionKernel {d : ℕ} (hd : 1 ≤ d)
    {τ : ℝ} (hτ : 0 < τ) (y : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.noncentralChiMeasure (d : ℝ) (‖y‖₊ / Real.toNNReal (Real.sqrt τ))
        (Real.sqrt τ) =
      besselTransitionKernel ((d : ℝ) / 2 - 1)
        (by have h1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith) τ ‖y‖ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  set δ : ℝ≥0 := ‖y‖₊ / Real.toNNReal (Real.sqrt τ)
  rw [TauCeti.Probability.noncentralChiMeasure_eq_withDensity hd_pos hs,
    besselTransitionKernel_eq_withDensity_besselAsymmDensity (by linarith) hτ ‖y‖]
  congr 1; ext x; by_cases hx : 0 < x
  · rw [ite_eq_left hx, TauCeti.Probability.noncentralChiPDF_eq_ofReal]; congr 1
    by_cases hy : y = 0
    · rw [show δ = 0 by simp [δ, hy], TauCeti.Probability.noncentralChiPDFReal_zero_noncentrality,
        TauCeti.Probability.chiPDFReal_of_pos hd_pos hs hx, hy, norm_zero,
        besselAsymmDensity_def, besselTransitionDensity_zero_right _ hτ x]
      have h2 : (2 : ℝ) ^ (1 - (d : ℝ) / 2) = 2 * ((2 : ℝ) ^ ((d : ℝ) / 2))⁻¹ := by
        rw [Real.rpow_sub (by positivity), Real.rpow_one, div_eq_mul_inv]
      have hτp : Real.sqrt τ ^ ((d : ℝ) - 1) * Real.sqrt τ = τ ^ ((d : ℝ) / 2) := by
        rw [← Real.rpow_add_one hs.ne', Real.sqrt_eq_rpow, ← Real.rpow_mul hτ.le]; congr 1; ring
      rw [h2, show 2 * ((d : ℝ) / 2 - 1) + 1 = (d : ℝ) - 1 by ring,
        show (d : ℝ) / 2 - 1 + 1 = (d : ℝ) / 2 by ring,
        show -(x / Real.sqrt τ) ^ 2 / 2 = -x ^ 2 / (2 * τ) by
          rw [div_pow, Real.sq_sqrt hτ.le]; field_simp,
        Real.div_rpow hx.le hs.le, Real.rpow_neg (by positivity),
        Real.mul_rpow (by positivity) hτ.le, ← hτp]; field_simp
    · rw [TauCeti.Probability.noncentralChiPDFReal_eq_besselI (Nat.cast_nonneg d)
          (div_pos (nnNorm_pos.mpr hy) (Real.toNNReal_pos.mpr hs)) hs hx,
        besselAsymmDensity_eq_besselI _ hτ hx (norm_pos_iff.mpr hy),
        show (δ : ℝ) = ‖y‖ / Real.sqrt τ by simp [δ, Real.coe_toNNReal _ hs.le], Real.sq_sqrt hτ.le,
        show -((x / Real.sqrt τ) ^ 2 + (‖y‖ / Real.sqrt τ) ^ 2) / 2 = -(x ^ 2 + ‖y‖ ^ 2) / (2 * τ)
          by rw [div_pow, div_pow, Real.sq_sqrt hτ.le]; field_simp [hτ.ne'],
        show x / (Real.sqrt τ * (‖y‖ / Real.sqrt τ)) = x / ‖y‖ by field_simp [hs.ne'],
        show ‖y‖ / Real.sqrt τ * x / Real.sqrt τ = x * ‖y‖ / τ by
          rw [div_mul_eq_mul_div, div_div, Real.mul_self_sqrt hτ.le, mul_comm]]
      ring
  · rw [ite_eq_right hx, TauCeti.Probability.noncentralChiPDF_of_nonpos (not_lt.mp hx)]

/-- **Euclidean Bessel marginal law**: for `1 ≤ d`, `IsIndepPreBrownian W P`, `y`, and `0 < τ`,
the law of `besselProcess y W ⟨τ, hτ.le⟩` equals
`besselTransitionKernel ((d : ℝ) / 2 - 1) _ τ ‖y‖`. -/
theorem hasLaw_besselProcess_eq_besselTransitionKernel {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (y : EuclideanSpace ℝ (Fin d)) {τ : ℝ} (hτ : 0 < τ) :
    HasLaw (fun ω ↦ besselProcess y W ⟨τ, hτ.le⟩ ω)
      (besselTransitionKernel ((d : ℝ) / 2 - 1)
        (by have h1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith) τ ‖y‖) P := by
  let t : ℝ≥0 := Real.toNNReal τ
  have ht_eq : t = ⟨τ, hτ.le⟩ := Subtype.ext (Real.coe_toNNReal τ hτ.le)
  let δ : ℝ≥0 := ‖y‖₊ / Real.toNNReal (Real.sqrt τ)
  have hδ_sq : δ ^ 2 = ‖y‖₊ ^ 2 / t := by
    ext; simp [δ, t, Real.coe_toNNReal _ hτ.le, Real.coe_toNNReal _ (Real.sqrt_nonneg τ),
      div_pow, Real.sq_sqrt hτ.le]
  have hsq := hW.hasLaw_div_squaredBesselProcess y (show 0 < t from Real.toNNReal_pos.mpr hτ)
  rw [Fintype.card_fin, ← hδ_sq] at hsq
  have hchi := TauCeti.Probability.hasLaw_noncentralChiMeasure_of_hasLaw_noncentralChiSquaredMeasure
    (Real.sqrt_pos.mpr hτ) hsq
  have hcongr : (fun ω ↦ Real.sqrt τ * Real.sqrt (squaredBesselProcess y W t ω / (t : ℝ))) =
      fun ω ↦ besselProcess y W ⟨τ, hτ.le⟩ ω := by
    ext ω; rw [← Real.sqrt_mul hτ.le, Real.coe_toNNReal τ hτ.le, mul_div_cancel₀ _ hτ.ne',
      ← besselProcess_apply]
    exact congrArg (fun r ↦ besselProcess y W r ω) ht_eq
  rw [hcongr] at hchi; rwa [noncentralChiMeasure_eq_besselTransitionKernel hd hτ y] at hchi

/-- Same-time `0 ≤ τ` extension of `hasLaw_besselProcess_eq_besselTransitionKernel`. -/
theorem hasLaw_besselProcess_eq_besselTransitionKernel_of_nonneg {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (y : EuclideanSpace ℝ (Fin d)) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasLaw (fun ω ↦ besselProcess y W ⟨τ, hτ⟩ ω)
      (besselTransitionKernel ((d : ℝ) / 2 - 1)
        (by have h1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith) τ ‖y‖) P := by
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · have : IsProbabilityMeasure P := hW.isProbabilityMeasure
    have h0 : (fun ω ↦ besselProcess y W ⟨0, le_rfl⟩ ω) =ᵐ[P] fun _ ↦ ‖y‖ := by
      filter_upwards [ae_all_iff.mpr fun i ↦ (hW.coord i).eval_zero_ae_eq_zero] with ω hω
      change besselProcess y W 0 ω = ‖y‖
      rw [← norm_euclideanDisplacedProcess]; congr 1; ext i; simp [hω]
    rw [besselTransitionKernel_apply_of_nonpos _ le_rfl]; exact hasLaw_dirac_of_ae_eq h0
  · exact hasLaw_besselProcess_eq_besselTransitionKernel hd hW y hτ_pos

/-- Continuous sample path `t ↦ besselProcess y (piGluedWienerProcess (Fin d)) t ω` on `ℝ≥0`. -/
def besselSamplePath (d : ℕ) (y : EuclideanSpace ℝ (Fin d))
    (ω : Fin d → ℕ → C(unitInterval, ℝ)) : C(ℝ≥0, ℝ) where
  toFun t := besselProcess y (piGluedWienerProcess (Fin d)) t ω
  continuous_toFun := Continuous.sqrt (continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_const.add (continuous_gluedWienerProcess (ω i))).pow 2)

/-- Definitional unfolding of `besselSamplePath`. -/
theorem besselSamplePath_def (d : ℕ) (y : EuclideanSpace ℝ (Fin d))
    (ω : Fin d → ℕ → C(unitInterval, ℝ)) : (besselSamplePath d y ω : ℝ≥0 → ℝ) =
      fun t ↦ besselProcess y (piGluedWienerProcess (Fin d)) t ω := by rfl

/-- Pointwise evaluation of `besselSamplePath`. -/
@[simp]
theorem besselSamplePath_apply (d : ℕ) (y : EuclideanSpace ℝ (Fin d))
    (ω : Fin d → ℕ → C(unitInterval, ℝ)) (t : ℝ≥0) :
    besselSamplePath d y ω t = besselProcess y (piGluedWienerProcess (Fin d)) t ω := by rfl

/-- Borel measurability of `besselSamplePath d y`. -/
theorem measurable_besselSamplePath (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    Measurable (besselSamplePath d y) :=
  (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦
    Real.continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.add
        ((measurable_gluedWienerProcess t).comp (measurable_pi_apply i))).pow_const 2)

/-- Continuous-path Bessel law on `C(ℝ≥0, ℝ)` induced by `d`-dimensional glued Wiener measure. -/
def besselPathLaw (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) : Measure C(ℝ≥0, ℝ) :=
  (piGluedWienerMeasure (Fin d)).map (besselSamplePath d y)

/-- Definitional unfolding of `besselPathLaw`. -/
theorem besselPathLaw_def (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    besselPathLaw d y = (piGluedWienerMeasure (Fin d)).map (besselSamplePath d y) := by rfl

/-- `besselPathLaw d y` is a probability measure on `C(ℝ≥0, ℝ)`. -/
instance instIsProbabilityMeasureBesselPathLaw (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (besselPathLaw d y) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_besselSamplePath d y).aemeasurable).mpr
    inferInstance

/-- Paths distributed according to `besselPathLaw d y` start at `‖y‖` almost surely. -/
theorem besselPathLaw_ae_eval_zero (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ γ ∂(besselPathLaw d y), γ 0 = ‖y‖ := by
  have hmeas : MeasurableSet {γ : C(ℝ≥0, ℝ) | γ 0 = ‖y‖} :=
    (measurableSet_singleton ‖y‖).preimage (ContinuousMap.measurable_eval 0)
  rw [besselPathLaw_def, ae_map_iff (measurable_besselSamplePath d y).aemeasurable hmeas]
  refine Eventually.of_forall fun ω ↦ ?_
  rw [besselSamplePath_apply, ← norm_euclideanDisplacedProcess]; congr 1; ext i
  simp [gluedWienerProcess_zero]

/-- Paths distributed according to `besselPathLaw d y` are almost surely everywhere nonnegative. -/
theorem besselPathLaw_ae_nonneg (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ γ ∂(besselPathLaw d y), ∀ t : ℝ≥0, 0 ≤ γ t := by
  have hcl : IsClosed {γ : C(ℝ≥0, ℝ) | ∀ t : ℝ≥0, 0 ≤ γ t} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun t ↦ isClosed_Ici.preimage (continuous_eval_const (F := C(ℝ≥0, ℝ)) t)
  rw [besselPathLaw_def, ae_map_iff (measurable_besselSamplePath d y).aemeasurable
    hcl.measurableSet]
  exact Eventually.of_forall fun ω t ↦ besselProcess_nonneg y _ t ω

/-- Matching time-`t` marginal of `besselPathLaw d y` (`1 ≤ d`, `0 < t`). -/
theorem besselPathLaw_map_eval {d : ℕ} (hd : 1 ≤ d) (y : EuclideanSpace ℝ (Fin d))
    {t : ℝ≥0} (ht : 0 < t) : (besselPathLaw d y).map (fun γ : C(ℝ≥0, ℝ) ↦ γ t) =
      besselTransitionKernel ((d : ℝ) / 2 - 1)
        (by have h1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith) (t : ℝ) ‖y‖ := by
  rw [besselPathLaw_def,
    Measure.map_map (ContinuousMap.measurable_eval t) (measurable_besselSamplePath d y)]
  exact (hasLaw_besselProcess_eq_besselTransitionKernel hd
    (isIndepPreBrownian_piGluedWienerProcess (Fin d)) y ht).map_eq

/-- Continuous-path Bessel law embedded into `SkorokhodSpace ℝ`. -/
def besselSkorokhodLaw (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) : Measure (SkorokhodSpace ℝ) :=
  (besselPathLaw d y).map SkorokhodSpace.ofContinuous

/-- Definitional unfolding of `besselSkorokhodLaw`. -/
theorem besselSkorokhodLaw_def (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    besselSkorokhodLaw d y = (besselPathLaw d y).map SkorokhodSpace.ofContinuous := by rfl

/-- `besselSkorokhodLaw d y` is a probability measure on `SkorokhodSpace ℝ`. -/
instance instIsProbabilityMeasureBesselSkorokhodLaw (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (besselSkorokhodLaw d y) :=
  (Measure.isProbabilityMeasure_map_iff
    SkorokhodSpace.continuous_ofContinuous.measurable.aemeasurable).mpr inferInstance

/-- The subspace of continuous paths is closed in `SkorokhodSpace ℝ`. -/
theorem isClosed_continuous_skorokhodSpace :
    IsClosed {x : SkorokhodSpace ℝ | Continuous (x : ℝ≥0 → ℝ)} := by
  rw [← isOpen_compl_iff, SkorokhodSpace.isOpen_iff]
  intro x hx
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ≥0, ¬ ContinuousAt x t₀ := by
    by_contra hc; push Not at hc; exact hx (continuous_iff_continuousAt.mpr hc)
  have ht₀_pos : 0 < t₀ := pos_iff_ne_zero.mpr fun h0 ↦ ht₀ <| by
    have hr := continuousWithinAt_Ioi_iff_Ici.mp (x.isRightContinuous t₀)
    rw [h0, show Set.Ici (0 : ℝ≥0) = Set.univ by ext s; simp] at hr
    have hcont : ContinuousAt x 0 := (continuousWithinAt_univ x 0).mp hr; rwa [h0]
  obtain ⟨L, hL⟩ := x.isCadlag.tendsto_nhdsLT t₀
  have hL_ne : L ≠ x t₀ := fun hEq ↦ ht₀ <| by
    rw [hEq] at hL; change Tendsto x (𝓝 t₀) (𝓝 (x t₀)); rw [← nhdsLT_sup_nhdsGE]
    exact hL.sup (continuousWithinAt_Ioi_iff_Ici.mp (x.isRightContinuous t₀))
  let ε : ℝ := min (|x t₀ - L| / 4) (1 / 2)
  have hε : 0 < ε := lt_min (div_pos (abs_sub_pos.mpr hL_ne.symm) (by norm_num)) (by norm_num)
  refine ⟨t₀ + 1, ε, hε, fun y ⟨γ, hγ⟩ hyc ↦ ?_⟩
  let s₀ : ℝ≥0 := γ.symm t₀
  have hs₀_gt : 0 < s₀ := pos_iff_ne_zero.mpr fun hs0 ↦ ht₀_pos.ne' <| by
    have hγ0 : γ 0 = 0 := OrderIso.map_bot γ; rw [← hγ0, ← hs0]; exact (γ.apply_symm_apply t₀).symm
  have hs₀_lt_T : s₀ < t₀ + 1 := by
    have hT := (SkorokhodSpace.abs_coe_sub_le_timeDistortion γ le_rfl).trans_lt
      ((SkorokhodSpace.timeDistortion_le_skorokhodCostAt x y (t₀ + 1) γ).trans_lt hγ)
    rw [← γ.strictMono.lt_iff_lt, γ.apply_symm_apply t₀, ← NNReal.coe_lt_coe]
    have h1 := (abs_lt.mp hT).1; simp only [NNReal.coe_add, NNReal.coe_one] at h1
    linarith [min_le_right (|x t₀ - L| / 4) (1 / 2)]
  have hγ_tend : Tendsto γ (𝓝[<] s₀) (𝓝[<] t₀) := by
    have hcont : Tendsto γ (𝓝 s₀) (𝓝 t₀) := by
      simpa [s₀] using (γ.continuous.continuousAt (x := s₀)).tendsto
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hcont.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs; simpa [s₀] using γ.strictMono hs
  have hs_ne : (𝓝[<] s₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp <|
    mem_closure_iff_nhds.mpr fun U hU ↦ by
      obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ :=
        (mem_nhds_iff_exists_Ioo_subset' ⟨0, hs₀_gt⟩ ⟨s₀ + 1, lt_add_one s₀⟩).mp hU
      obtain ⟨m, hm1, hm2⟩ := exists_between hl; exact ⟨m, hlu ⟨hm1, hm2.trans hu⟩, hm2⟩
  obtain ⟨s, ⟨hsT, hys⟩, hxs⟩ :=
    (((eventually_nhdsWithin_of_forall fun s hs ↦ (hs.trans hs₀_lt_T).le).and
      ((hyc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Metric.ball_mem_nhds _ hε))).and
      ((hL.comp hγ_tend).eventually (Metric.ball_mem_nhds L hε))).exists
  have hxy0 := (SkorokhodSpace.dist_le_distSupAt x y γ hs₀_lt_T.le).trans_lt
    ((SkorokhodSpace.distSupAt_le_skorokhodCostAt x y (t₀ + 1) γ).trans_lt hγ)
  have hxy1 := (SkorokhodSpace.dist_le_distSupAt x y γ hsT).trans_lt
    ((SkorokhodSpace.distSupAt_le_skorokhodCostAt x y (t₀ + 1) γ).trans_lt hγ)
  have htri : dist (x t₀) L < 4 * ε := by
    rw [← γ.apply_symm_apply t₀]
    have h1 := dist_triangle (x (γ s₀)) (y s₀) L; have h2 := dist_triangle (y s₀) (y s) L
    have h3 := dist_triangle (y s) (x (γ s)) L
    rw [dist_comm (y s₀) (y s)] at h2; rw [dist_comm (y s) (x (γ s))] at h3
    dsimp only [Function.comp_apply] at hxs; linarith
  rw [Real.dist_eq] at htri; linarith [min_le_left (|x t₀ - L| / 4) (1 / 2)]

/-- Paths distributed according to `besselSkorokhodLaw d y` are almost surely continuous. -/
theorem besselSkorokhodLaw_ae_continuous (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ (x : SkorokhodSpace ℝ) ∂(besselSkorokhodLaw d y), Continuous (x : ℝ≥0 → ℝ) := by
  rw [ae_iff, besselSkorokhodLaw_def]
  change (Measure.map SkorokhodSpace.ofContinuous (besselPathLaw d y))
    {x : SkorokhodSpace ℝ | Continuous (x : ℝ≥0 → ℝ)}ᶜ = 0
  rw [Measure.map_apply SkorokhodSpace.continuous_ofContinuous.measurable
    isClosed_continuous_skorokhodSpace.measurableSet.compl]
  have hempty : SkorokhodSpace.ofContinuous ⁻¹'
      {x : SkorokhodSpace ℝ | Continuous (x : ℝ≥0 → ℝ)}ᶜ = ∅ := by
    ext γ; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_not]
    convert γ.continuous; ext t; exact SkorokhodSpace.ofContinuous_apply γ t
  rw [hempty, measure_empty]

/-- `besselSkorokhodLaw d y` assigns mass `1` to the continuous-path subspace. -/
theorem besselSkorokhodLaw_continuous_measure_eq_one (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    besselSkorokhodLaw d y {x : SkorokhodSpace ℝ | Continuous (x : ℝ≥0 → ℝ)} = 1 :=
  (ae_iff_prob_eq_one isClosed_continuous_skorokhodSpace.measurableSet.mem).mp
    (besselSkorokhodLaw_ae_continuous d y)

/-- Matching time-`t` marginal of `besselSkorokhodLaw d y` (`1 ≤ d`, `0 < t`). -/
theorem besselSkorokhodLaw_map_eval {d : ℕ} (hd : 1 ≤ d) (y : EuclideanSpace ℝ (Fin d))
    {t : ℝ≥0} (ht : 0 < t) : (besselSkorokhodLaw d y).map (fun x : SkorokhodSpace ℝ ↦ x t) =
      besselTransitionKernel ((d : ℝ) / 2 - 1)
        (by have h1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith) (t : ℝ) ‖y‖ := by
  rw [besselSkorokhodLaw_def, Measure.map_map (SkorokhodSpace.measurable_eval t)
    SkorokhodSpace.continuous_ofContinuous.measurable]
  exact besselPathLaw_map_eval hd y ht

/-- Concrete reflecting (`α = -1 / 2`, `d = 1`) transition kernel density formula. -/
theorem besselTransitionKernel_neg_one_half {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    besselTransitionKernel (-1 / 2) (by norm_num) τ z = volume.withDensity fun x : ℝ ↦
      if 0 < x then ENNReal.ofReal ((Real.sqrt (2 * Real.pi * τ))⁻¹ *
        (Real.exp (-(x - z) ^ 2 / (2 * τ)) + Real.exp (-(x + z) ^ 2 / (2 * τ)))) else 0 := by
  rw [besselTransitionKernel_eq_withDensity_besselAsymmDensity (by norm_num) hτ z]
  congr 1; ext x; split_ifs with hx
  · rw [besselAsymmDensity_def, besselTransitionDensity_neg_one_half hτ x z,
      show 2 * (-1 / 2 : ℝ) + 1 = 0 by norm_num, Real.rpow_zero]
    congr 1; ring
  · rfl

/-- `d = 1` reflecting continuous-path Bessel law (`α = -1 / 2`) time-`t` marginal. -/
theorem besselPathLaw_one_map_eval (y : EuclideanSpace ℝ (Fin 1)) {t : ℝ≥0} (ht : 0 < t) :
    (besselPathLaw 1 y).map (fun γ : C(ℝ≥0, ℝ) ↦ γ t) =
      besselTransitionKernel (-1 / 2) (by norm_num) (t : ℝ) ‖y‖ := by
  convert besselPathLaw_map_eval (d := 1) le_rfl y ht using 2; norm_num

/-- `d = 1` reflecting Skorokhod-embedded Bessel law (`α = -1 / 2`) time-`t` marginal. -/
theorem besselSkorokhodLaw_one_map_eval (y : EuclideanSpace ℝ (Fin 1)) {t : ℝ≥0} (ht : 0 < t) :
    (besselSkorokhodLaw 1 y).map (fun x : SkorokhodSpace ℝ ↦ x t) =
      besselTransitionKernel (-1 / 2) (by norm_num) (t : ℝ) ‖y‖ := by
  convert besselSkorokhodLaw_map_eval (d := 1) le_rfl y ht using 2; norm_num

/-- Concrete absorbing (`α = 1 / 2`, `d = 3`) transition kernel density formula (`z ≠ 0`). -/
theorem besselTransitionKernel_one_half {τ : ℝ} (hτ : 0 < τ) {z : ℝ} (hz : z ≠ 0) :
    besselTransitionKernel (1 / 2) (by norm_num) τ z = volume.withDensity fun x : ℝ ↦
      if 0 < x then ENNReal.ofReal ((x / z) * (Real.sqrt (2 * Real.pi * τ))⁻¹ *
        (Real.exp (-(x - z) ^ 2 / (2 * τ)) - Real.exp (-(x + z) ^ 2 / (2 * τ)))) else 0 := by
  rw [besselTransitionKernel_eq_withDensity_besselAsymmDensity (by norm_num) hτ z]
  congr 1; ext x; split_ifs with hx
  · rw [besselAsymmDensity_def, besselTransitionDensity_one_half hτ hx.ne' hz,
      show 2 * (1 / 2 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
    congr 1; field_simp [hx.ne', hz]
  · rfl

/-- `d = 3` absorbing continuous-path Bessel law (`α = 1 / 2`) time-`t` marginal. -/
theorem besselPathLaw_three_map_eval (y : EuclideanSpace ℝ (Fin 3)) {t : ℝ≥0} (ht : 0 < t) :
    (besselPathLaw 3 y).map (fun γ : C(ℝ≥0, ℝ) ↦ γ t) =
      besselTransitionKernel (1 / 2) (by norm_num) (t : ℝ) ‖y‖ := by
  convert besselPathLaw_map_eval (d := 3) (by decide) y ht using 2; norm_num

/-- `d = 3` absorbing Skorokhod-embedded Bessel law (`α = 1 / 2`) time-`t` marginal. -/
theorem besselSkorokhodLaw_three_map_eval (y : EuclideanSpace ℝ (Fin 3)) {t : ℝ≥0} (ht : 0 < t) :
    (besselSkorokhodLaw 3 y).map (fun x : SkorokhodSpace ℝ ↦ x t) =
      besselTransitionKernel (1 / 2) (by norm_num) (t : ℝ) ‖y‖ := by
  convert besselSkorokhodLaw_map_eval (d := 3) (by decide) y ht using 2; norm_num

end Papers.arxiv_2312_12895

end
