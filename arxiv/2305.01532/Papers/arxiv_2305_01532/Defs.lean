module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Faulhuber, Stefan Steinerberger,
   "Maximal Polarization for Periodic Configurations on the Real Line", arXiv:2305.01532,
   https://arxiv.org/abs/2305.01532v2, DOI: https://doi.org/10.1093/imrn/rnae003. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.UniversalOptimality
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.PeriodicTheta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Shared Definitions and Duality Bridges for `arXiv:2305.01532`

Core definitions, scaling identities, Poisson duality relations, and extremal polarization
quantities for periodic Gaussian and Jacobi theta sums on $\mathbb{R}$ and on
`UnitAddCircle` $= \mathbb{R} / \mathbb{Z}$, following Sections 1 and 3 of Faulhuber and
Steinerberger (*Maximal polarization for periodic configurations on the real line*, IMRN 2024,
`arXiv:2305.01532`):

1. **Gaussian kernel and Fourier transform** (`phiGauss`, `fourier_phiGauss`).
2. **Periodic Gaussian and theta sums** (`realGaussSum`, `realThetaSum`, `circleThetaSum`),
   period-rescaling invariance, Poisson duality (`f_α(y) = α^{-1/2} p_{1/α}(y)`), continuity,
   periodicity, Haar/interval mean values, and equispaced reduction.
3. **Polarization extrema and dual equivalences** (`minCircleThetaSum`, `maxCircleThetaSum`,
   `minRealGaussSum`, `maxRealGaussSum`, `realGrid`), with attainment on compact `UnitAddCircle`
   and exact scaling/duality reduction between real-line and torus problems.

## Main declarations

* `Papers.arxiv_2305_01532.phiGauss`, `Papers.arxiv_2305_01532.fourier_phiGauss`.
* `Papers.arxiv_2305_01532.realGaussSum`, `Papers.arxiv_2305_01532.realThetaSum`,
  `Papers.arxiv_2305_01532.circleThetaSum`, `Papers.arxiv_2305_01532.realGrid`,
  `Papers.arxiv_2305_01532.periodicConfig`,
  `Papers.arxiv_2305_01532.tsum_periodicConfig_eq_realGaussSum`.
* `Papers.arxiv_2305_01532.realGaussSum_scaling`,
  `Papers.arxiv_2305_01532.realThetaSum_eq_inv_sqrt_mul_realGaussSum`,
  `Papers.arxiv_2305_01532.realGaussSum_one_eq_inv_sqrt_mul_realThetaSum`,
  `Papers.arxiv_2305_01532.realGaussSum_scaled_eq_realThetaSum`.
* `Papers.arxiv_2305_01532.minCircleThetaSum`, `Papers.arxiv_2305_01532.maxCircleThetaSum`,
  `Papers.arxiv_2305_01532.minRealGaussSum`, `Papers.arxiv_2305_01532.maxRealGaussSum`,
  compactness attainment, and their dual equivalence theorems.

## Source correspondence

* `polarization_final_arxiv.tex`:
  * Section 1, Eq. (1.1) (`polarization_final_arxiv.tex:100`) and Eq. (1.2)
    (`polarization_final_arxiv.tex:104`): `realGaussSum`, `realThetaSum`, `circleThetaSum`,
    `periodicConfig`.
  * Section 3.1, Eq. (3.1) (`polarization_final_arxiv.tex:260`): `phiGauss`, `fourier_phiGauss`.
  * Section 3.2, Eq. (3.6)–(3.7) (`polarization_final_arxiv.tex:298`) and scaling/duality
    identities: `realGaussSum_scaling`, `realThetaSum_eq_inv_sqrt_mul_realGaussSum`,
    `realGaussSum_one_eq_inv_sqrt_mul_realThetaSum`, `realGaussSum_scaled_eq_realThetaSum`,
    and extremal polarization bridges.
  * Section 3.3 (`polarization_final_arxiv.tex:319-337`): `intervalIntegral_realThetaSum`,
    `integral_circleThetaSum`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Real
open scoped FourierTransform

namespace Papers.arxiv_2305_01532

/-! ### 1. Gaussian Kernel and Fourier Transform -/

/-- Normalized Gaussian potential $\phi_\alpha(x) = e^{-\pi \alpha x^2}$. -/
def phiGauss (α x : ℝ) : ℝ :=
  Real.exp (-Real.pi * α * x ^ 2)

/-- Definitional unfolding of `phiGauss`. -/
theorem phiGauss_def (α x : ℝ) : phiGauss α x = Real.exp (-Real.pi * α * x ^ 2) := by rfl

/-- Strict positivity of `phiGauss α x`. -/
theorem phiGauss_pos (α x : ℝ) : 0 < phiGauss α x := by
  rw [phiGauss_def]
  exact Real.exp_pos _

/-- Evaluation of `phiGauss` at `0`. -/
@[simp]
theorem phiGauss_zero (α : ℝ) : phiGauss α 0 = 1 := by
  simp [phiGauss_def]

/-- Evenness of `phiGauss` in `x`. -/
@[simp]
theorem phiGauss_neg (α x : ℝ) : phiGauss α (-x) = phiGauss α x := by
  simp [phiGauss_def]

/-- **Gaussian Fourier transform** (Section 3.1, Eq. (3.1)): for $\alpha > 0$,
$\widehat{\phi_\alpha}(\omega) = \alpha^{-1/2} \phi_{1/\alpha}(\omega)$. -/
theorem fourier_phiGauss {α : ℝ} (hα : 0 < α) (ω : ℝ) :
    (𝓕 fun x : ℝ ↦ (phiGauss α x : ℂ)) ω =
      (1 / (Real.sqrt α : ℂ)) * (phiGauss (1 / α) ω : ℂ) := by
  have hb : (0 : ℝ) < (α : ℂ).re := by simpa using hα
  have hft := congrFun (fourier_gaussian_pi hb) ω
  have hfun : (fun x : ℝ ↦ (phiGauss α x : ℂ)) =
      fun x : ℝ ↦ Complex.exp (-Real.pi * (α : ℂ) * (x : ℂ) ^ 2) := by
    funext x
    rw [phiGauss_def, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hsqrt : (α : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt α : ℂ) := by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [Real.sqrt_eq_rpow, h12, ← Complex.ofReal_cpow hα.le]
  rw [hfun, hft, hsqrt, phiGauss_def, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

/-! ### 2. Periodic Gaussian and Jacobi Theta Sums -/

/-- Periodic Gaussian sum $p_{\delta,\alpha}(y) = \sum_{j=0}^{n-1}\sum_{k\in\mathbb{Z}}
e^{-\pi\alpha (y - (\delta k + x_j))^2}$ for a configuration `x : Fin n → ℝ` of period `δ`.
At `δ = 1`, this is $p_\alpha$ from Eq. (1.1) (`polarization_final_arxiv.tex:100`). -/
def realGaussSum (δ α : ℝ) {n : ℕ} (x : Fin n → ℝ) (y : ℝ) : ℝ :=
  ∑ j : Fin n, ∑' k : ℤ, phiGauss α (y - (δ * (k : ℝ) + x j))

/-- Definitional unfolding of `realGaussSum`. -/
theorem realGaussSum_def (δ α : ℝ) {n : ℕ} (x : Fin n → ℝ) (y : ℝ) :
    realGaussSum δ α x y = ∑ j : Fin n, ∑' k : ℤ, phiGauss α (y - (δ * (k : ℝ) + x j)) := by
  rfl

/-- Real-line periodic theta sum $f_\alpha(y) = \sum_{j=0}^{n-1} \Theta_\alpha(y - x_j)$. -/
def realThetaSum (α : ℝ) {n : ℕ} (x : Fin n → ℝ) (y : ℝ) : ℝ :=
  ∑ j : Fin n, Real.periodicTheta α (y - x j)

/-- Definitional unfolding of `realThetaSum`. -/
theorem realThetaSum_def (α : ℝ) {n : ℕ} (x : Fin n → ℝ) (y : ℝ) :
    realThetaSum α x y = ∑ j : Fin n, Real.periodicTheta α (y - x j) := by rfl

/-- Circle periodic theta sum $f_\alpha(y) = \sum_{j=0}^{n-1} \Theta_\alpha(y - x_j)$ on
`UnitAddCircle` $= \mathbb{R} / \mathbb{Z}$ (Eq. (1.2), `polarization_final_arxiv.tex:104`). -/
def circleThetaSum (α : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle) (y : UnitAddCircle) : ℝ :=
  ∑ j : Fin n, AddCircle.periodicTheta α (y - x j)

/-- Definitional unfolding of `circleThetaSum`. -/
theorem circleThetaSum_def (α : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle) (y : UnitAddCircle) :
    circleThetaSum α x y = ∑ j : Fin n, AddCircle.periodicTheta α (y - x j) := by rfl

/-- Canonical equispaced grid `j ↦ (j : ℝ) / n` on `[0, 1)`. -/
def realGrid (n : ℕ) : Fin n → ℝ :=
  fun j ↦ (j : ℝ) / n

/-- Definitional unfolding of `realGrid`. -/
theorem realGrid_def (n : ℕ) (j : Fin n) : realGrid n j = (j : ℝ) / n := by rfl

/-- Every point of `realGrid n` (`0 < n`) lies in `[0, 1)`. -/
theorem realGrid_mem_Ico {n : ℕ} (hn : 0 < n) (j : Fin n) :
    realGrid n j ∈ Set.Ico (0 : ℝ) 1 := by
  rw [realGrid_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, (div_lt_one hn_pos).mpr ?_⟩
  exact Nat.cast_lt.mpr j.isLt

/-- `realGrid n` is injective on `Fin n`. -/
theorem realGrid_injective (n : ℕ) : Function.Injective (realGrid n) := by
  intro j k hjk
  rw [realGrid_def, realGrid_def] at hjk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  have hcast : (j : ℝ) = (k : ℝ) := (div_left_inj₀ hn_pos.ne').mp hjk
  exact Fin.ext (by exact_mod_cast hcast)

/-- Projection of `realGrid n` to `UnitAddCircle` is equispaced. -/
theorem isEquispaced_coe_realGrid (n : ℕ) :
    AddCircle.IsEquispaced (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) := by
  simpa only [realGrid_def] using AddCircle.isEquispaced_grid n

/-- Pointwise bridge from `circleThetaSum` to `realThetaSum` on real lifts. -/
@[simp]
theorem circleThetaSum_coe (α : ℝ) {n : ℕ} (x : Fin n → ℝ) (y : ℝ) :
    circleThetaSum α (fun j ↦ (x j : UnitAddCircle)) (y : UnitAddCircle) =
      realThetaSum α x y := by
  simp only [circleThetaSum_def, realThetaSum_def, ← AddCircle.coe_sub,
    AddCircle.periodicTheta_coe]

/-- Permutation invariance of `circleThetaSum`. -/
@[simp]
theorem circleThetaSum_comp_equiv (α : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle)
    (σ : Equiv.Perm (Fin n)) (y : UnitAddCircle) :
    circleThetaSum α (x ∘ σ) y = circleThetaSum α x y := by
  simp only [circleThetaSum_def, Function.comp_apply]
  exact Equiv.sum_comp σ fun j ↦ AddCircle.periodicTheta α (y - x j)

/-- Simultaneous shift invariance of `circleThetaSum`. -/
@[simp]
theorem circleThetaSum_add_const (α : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle)
    (z y : UnitAddCircle) :
    circleThetaSum α (fun j ↦ x j + z) (y + z) = circleThetaSum α x y := by
  simp only [circleThetaSum_def, add_sub_add_right_eq_sub]

/-- Argument translation of a shifted configuration on `UnitAddCircle`. -/
theorem circleThetaSum_add_const_left (α : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle)
    (z y : UnitAddCircle) :
    circleThetaSum α (fun j ↦ x j + z) y = circleThetaSum α x (y - z) := by
  simp only [circleThetaSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show y - (x j + z) = (y - z) - x j by abel]

/-- Permutation invariance of `realThetaSum`. -/
@[simp]
theorem realThetaSum_comp_equiv (α : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (y : ℝ) :
    realThetaSum α (x ∘ σ) y = realThetaSum α x y := by
  simp only [realThetaSum_def, Function.comp_apply]
  exact Equiv.sum_comp σ fun j ↦ Real.periodicTheta α (y - x j)

/-- Permutation invariance of `realGaussSum`. -/
@[simp]
theorem realGaussSum_comp_equiv (δ α : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (y : ℝ) :
    realGaussSum δ α (x ∘ σ) y = realGaussSum δ α x y := by
  simp only [realGaussSum_def, Function.comp_apply]
  exact Equiv.sum_comp σ fun j ↦ ∑' k : ℤ, phiGauss α (y - (δ * (k : ℝ) + x j))

/-- Expression of `realGaussSum δ α x y` in terms of `Real.periodicGaussian` for `0 < δ`
(Eq. (3.6), `polarization_final_arxiv.tex:298`). -/
theorem realGaussSum_eq_sum_periodicGaussian {δ : ℝ} (hδ : 0 < δ) (α : ℝ) {n : ℕ}
    (x : Fin n → ℝ) (y : ℝ) :
    realGaussSum δ α x y =
      ∑ j : Fin n, Real.periodicGaussian (α * δ ^ 2) ((y - x j) / δ) := by
  rw [realGaussSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.periodicGaussian_def]
  refine tsum_congr fun k ↦ ?_
  rw [phiGauss_def]
  congr 1
  field_simp [hδ.ne']
  ring

/-- Unit-period `realGaussSum 1 α x y` as a sum of `Real.periodicGaussian`. -/
theorem realGaussSum_one_eq_sum_periodicGaussian (α : ℝ) {n : ℕ} (x : Fin n → ℝ) (y : ℝ) :
    realGaussSum 1 α x y = ∑ j : Fin n, Real.periodicGaussian α (y - x j) := by
  simpa using realGaussSum_eq_sum_periodicGaussian one_pos α x y

/-- Period-rescaling identity (Section 3.2): rescaling period `δ > 0` to `1` scales `α` to
`α * δ ^ 2`. -/
theorem realGaussSum_scaling {δ : ℝ} (hδ : 0 < δ) (α : ℝ) {n : ℕ} (x : Fin n → ℝ) (y : ℝ) :
    realGaussSum δ α x y =
      realGaussSum 1 (α * δ ^ 2) (fun j ↦ x j / δ) (y / δ) := by
  rw [realGaussSum_eq_sum_periodicGaussian hδ, realGaussSum_one_eq_sum_periodicGaussian]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sub_div]

/-- **Poisson duality (`f_α = α^{-1/2} p_{1/α}`)** (Section 3.2): for `0 < α`. -/
theorem realThetaSum_eq_inv_sqrt_mul_realGaussSum {α : ℝ} (hα : 0 < α) {n : ℕ}
    (x : Fin n → ℝ) (y : ℝ) :
    realThetaSum α x y = (1 / Real.sqrt α) * realGaussSum 1 (1 / α) x y := by
  rw [realThetaSum_def, realGaussSum_one_eq_sum_periodicGaussian, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Real.periodicTheta_eq_periodicGaussian_inv hα (y - x j)

/-- **Poisson duality (`p_α = α^{-1/2} f_{1/α}`)** (Section 3.2): for `0 < α`. -/
theorem realGaussSum_one_eq_inv_sqrt_mul_realThetaSum {α : ℝ} (hα : 0 < α) {n : ℕ}
    (x : Fin n → ℝ) (y : ℝ) :
    realGaussSum 1 α x y = (1 / Real.sqrt α) * realThetaSum (1 / α) x y := by
  rw [realGaussSum_one_eq_sum_periodicGaussian, realThetaSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Real.periodicGaussian_eq_periodicTheta_inv hα (y - x j)

/-- **Scaled Poisson duality (Eq. (3.7), `polarization_final_arxiv.tex:298`)** for arbitrary period
`δ > 0` and `α > 0`. -/
theorem realGaussSum_scaled_eq_realThetaSum {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) {n : ℕ}
    (x : Fin n → ℝ) (y : ℝ) :
    realGaussSum δ α x y =
      (1 / (δ * Real.sqrt α)) *
        realThetaSum (1 / (α * δ ^ 2)) (fun j ↦ x j / δ) (y / δ) := by
  have hαδ : 0 < α * δ ^ 2 := by positivity
  rw [realGaussSum_scaling hδ, realGaussSum_one_eq_inv_sqrt_mul_realThetaSum hαδ]
  have hsqrt : Real.sqrt (α * δ ^ 2) = δ * Real.sqrt α := by
    rw [Real.sqrt_mul hα.le, Real.sqrt_sq hδ.le, mul_comm]
  rw [hsqrt]

private lemma continuous_sum_periodicTheta_finset {α : ℝ} (hα : 0 < α) {n : ℕ}
    (x : Fin n → UnitAddCircle) (s : Finset (Fin n)) :
    Continuous (fun y : UnitAddCircle ↦ ∑ j ∈ s, AddCircle.periodicTheta α (y - x j)) := by
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert j s hj ih =>
    have hcomp : Continuous (fun y : UnitAddCircle ↦ AddCircle.periodicTheta α (y - x j)) :=
      (AddCircle.continuous_periodicTheta hα).comp (continuous_id.sub continuous_const)
    have hfun : (fun y : UnitAddCircle ↦ ∑ k ∈ insert j s, AddCircle.periodicTheta α (y - x k)) =
        fun y ↦ AddCircle.periodicTheta α (y - x j) +
          ∑ k ∈ s, AddCircle.periodicTheta α (y - x k) := by
      funext y; exact Finset.sum_insert hj
    rw [hfun]
    exact hcomp.add ih

/-- Continuity of `circleThetaSum α x` on `UnitAddCircle` for `α > 0`. -/
theorem continuous_circleThetaSum {α : ℝ} (hα : 0 < α) {n : ℕ} (x : Fin n → UnitAddCircle) :
    Continuous (circleThetaSum α x) := by
  have hfun : circleThetaSum α x =
      fun y : UnitAddCircle ↦ ∑ j : Fin n, AddCircle.periodicTheta α (y - x j) :=
    funext (circleThetaSum_def α x)
  rw [hfun]
  exact continuous_sum_periodicTheta_finset hα x Finset.univ

/-- Continuity of `realThetaSum α x` on `ℝ` for `α > 0`. -/
theorem continuous_realThetaSum {α : ℝ} (hα : 0 < α) {n : ℕ} (x : Fin n → ℝ) :
    Continuous (realThetaSum α x) := by
  have hfun : realThetaSum α x =
      fun y : ℝ ↦ circleThetaSum α (fun j ↦ (x j : UnitAddCircle)) (y : UnitAddCircle) := by
    funext y; exact (circleThetaSum_coe α x y).symm
  rw [hfun]
  exact (continuous_circleThetaSum hα _).comp (QuotientAddGroup.continuous_mk)

/-- Continuity of `realGaussSum δ α x` on `ℝ` for `0 < δ` and `0 < α`. -/
theorem continuous_realGaussSum {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) {n : ℕ}
    (x : Fin n → ℝ) : Continuous (realGaussSum δ α x) := by
  have hfun : realGaussSum δ α x =
      fun y : ℝ ↦ (1 / (δ * Real.sqrt α)) *
        realThetaSum (1 / (α * δ ^ 2)) (fun j ↦ x j / δ) (y / δ) :=
    funext (realGaussSum_scaled_eq_realThetaSum hδ hα x)
  rw [hfun]
  exact continuous_const.mul
    ((continuous_realThetaSum (by positivity) _).comp (continuous_id.div_const δ))

/-- `1`-periodicity of `realThetaSum α x`. -/
theorem realThetaSum_periodic (α : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    Function.Periodic (realThetaSum α x) 1 := fun y ↦ by
  simp only [realThetaSum_def, add_sub_right_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Real.periodicTheta_periodic α (y - x j)

/-- `δ`-periodicity of `realGaussSum δ α x` for `0 < δ`. -/
theorem realGaussSum_periodic {δ : ℝ} (hδ : 0 < δ) (α : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    Function.Periodic (realGaussSum δ α x) δ := fun y ↦ by
  simp only [realGaussSum_eq_sum_periodicGaussian hδ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : (y + δ - x j) / δ = (y - x j) / δ + 1 := by field_simp [hδ.ne']; ring
  rw [harg]
  exact Real.periodicGaussian_periodic (α * δ ^ 2) ((y - x j) / δ)

/-- Mean value of `circleThetaSum α x` on `UnitAddCircle` equals `n` (`0 < α`, Section 3.3). -/
theorem integral_circleThetaSum {α : ℝ} (hα : 0 < α) {n : ℕ} (x : Fin n → UnitAddCircle) :
    ∫ y : UnitAddCircle, circleThetaSum α x y = n := by
  have hfun : circleThetaSum α x =
      fun y : UnitAddCircle ↦ ∑ j : Fin n, AddCircle.periodicTheta α (y - x j) :=
    funext (circleThetaSum_def α x)
  have hterm (j : Fin n) : ∫ y : UnitAddCircle, AddCircle.periodicTheta α (y - x j) = 1 := by
    have hhaar : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    rw [hhaar, integral_sub_right_eq_self (AddCircle.periodicTheta α),
      AddCircle.integral_periodicTheta hα]
  have hint_sum : ∀ s : Finset (Fin n),
      ∫ y : UnitAddCircle, (∑ j ∈ s, AddCircle.periodicTheta α (y - x j)) = (s.card : ℝ) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert j s hj ih =>
      have hi1 : Integrable (fun y : UnitAddCircle ↦ AddCircle.periodicTheta α (y - x j)) :=
        ((AddCircle.continuous_periodicTheta hα).comp
          (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hi2 : Integrable
          (fun y : UnitAddCircle ↦ ∑ k ∈ s, AddCircle.periodicTheta α (y - x k)) :=
        (continuous_sum_periodicTheta_finset hα x s).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hadd : (fun y : UnitAddCircle ↦
            ∑ k ∈ insert j s, AddCircle.periodicTheta α (y - x k)) =
          fun y ↦ AddCircle.periodicTheta α (y - x j) +
            ∑ k ∈ s, AddCircle.periodicTheta α (y - x k) := by
        funext y; exact Finset.sum_insert hj
      rw [hadd, integral_add hi1 hi2, hterm j, ih, Finset.card_insert_of_notMem hj,
        Nat.cast_add, Nat.cast_one, add_comm]
  rw [hfun]
  simpa using hint_sum Finset.univ

/-- Mean value of `realThetaSum α x` over `[0, 1]` equals `n` (`0 < α`, Section 3.3). -/
theorem intervalIntegral_realThetaSum {α : ℝ} (hα : 0 < α) {n : ℕ} (x : Fin n → ℝ) :
    ∫ y in (0 : ℝ)..1, realThetaSum α x y = n := by
  have hpre := UnitAddCircle.intervalIntegral_preimage (0 : ℝ)
    (circleThetaSum α fun j ↦ (x j : UnitAddCircle))
  rw [zero_add] at hpre
  simpa only [circleThetaSum_coe] using hpre.trans (integral_circleThetaSum hα _)

/-- Equispaced theta sum evaluation (Eq. (5.1), `polarization_final_arxiv.tex:457`): for
`0 < α` and `0 < n`, `circleThetaSum α (fun j ↦ (realGrid n j : UnitAddCircle)) y =
n * periodicTheta (n² α) (n • y)`. -/
theorem circleThetaSum_equispaced_eq {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    (y : UnitAddCircle) :
    circleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) y =
      (n : ℝ) * AddCircle.periodicTheta ((n : ℝ) ^ 2 * α) (n • y) := by
  simpa only [circleThetaSum_def, realGrid_def] using
    AddCircle.sum_periodicTheta_equispaced_eq hα hn y

/-! ### 3. Polarization Extrema and Dual Equivalences -/

/-- Minimum value `min_{y ∈ 𝕋} circleThetaSum α x y` on `UnitAddCircle`. -/
def minCircleThetaSum (α : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle) : ℝ :=
  sInf (Set.range (circleThetaSum α x))

/-- Maximum value `max_{y ∈ 𝕋} circleThetaSum α x y` on `UnitAddCircle`. -/
def maxCircleThetaSum (α : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle) : ℝ :=
  sSup (Set.range (circleThetaSum α x))

/-- Global infimum `inf_{y ∈ ℝ} realGaussSum δ α x y` on the real line. -/
def minRealGaussSum (δ α : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  sInf (Set.range (realGaussSum δ α x))

/-- Global supremum `sup_{y ∈ ℝ} realGaussSum δ α x y` on the real line. -/
def maxRealGaussSum (δ α : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  sSup (Set.range (realGaussSum δ α x))

/-- Definitional unfolding of `minCircleThetaSum`. -/
theorem minCircleThetaSum_def (α : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle) :
    minCircleThetaSum α x = sInf (Set.range (circleThetaSum α x)) := by rfl

/-- Definitional unfolding of `maxCircleThetaSum`. -/
theorem maxCircleThetaSum_def (α : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle) :
    maxCircleThetaSum α x = sSup (Set.range (circleThetaSum α x)) := by rfl

/-- Definitional unfolding of `minRealGaussSum`. -/
theorem minRealGaussSum_def (δ α : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    minRealGaussSum δ α x = sInf (Set.range (realGaussSum δ α x)) := by rfl

/-- Definitional unfolding of `maxRealGaussSum`. -/
theorem maxRealGaussSum_def (δ α : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    maxRealGaussSum δ α x = sSup (Set.range (realGaussSum δ α x)) := by rfl

/-- Compactness attainment of `minCircleThetaSum` for `α > 0`. -/
theorem exists_eq_minCircleThetaSum {α : ℝ} (hα : 0 < α) {n : ℕ} (x : Fin n → UnitAddCircle) :
    ∃ y₀ : UnitAddCircle, circleThetaSum α x y₀ = minCircleThetaSum α x := by
  have hcomp : IsCompact (Set.range (circleThetaSum α x)) := by
    rw [← Set.image_univ]
    exact isCompact_univ.image (continuous_circleThetaSum hα x)
  obtain ⟨m, hm_mem, hm_le⟩ := hcomp.exists_isLeast (Set.range_nonempty _)
  obtain ⟨y₀, rfl⟩ := hm_mem
  have his : IsLeast (Set.range (circleThetaSum α x)) (circleThetaSum α x y₀) :=
    ⟨⟨y₀, rfl⟩, hm_le⟩
  exact ⟨y₀, his.csInf_eq.symm⟩

/-- Compactness attainment of `maxCircleThetaSum` for `α > 0`. -/
theorem exists_eq_maxCircleThetaSum {α : ℝ} (hα : 0 < α) {n : ℕ} (x : Fin n → UnitAddCircle) :
    ∃ y₀ : UnitAddCircle, circleThetaSum α x y₀ = maxCircleThetaSum α x := by
  have hcomp : IsCompact (Set.range (circleThetaSum α x)) := by
    rw [← Set.image_univ]
    exact isCompact_univ.image (continuous_circleThetaSum hα x)
  obtain ⟨m, hm_mem, hm_ge⟩ := hcomp.exists_isGreatest (Set.range_nonempty _)
  obtain ⟨y₀, rfl⟩ := hm_mem
  have hig : IsGreatest (Set.range (circleThetaSum α x)) (circleThetaSum α x y₀) :=
    ⟨⟨y₀, rfl⟩, hm_ge⟩
  exact ⟨y₀, hig.csSup_eq.symm⟩

private lemma bddBelow_range_circleThetaSum {α : ℝ} (hα : 0 < α) {n : ℕ}
    (x : Fin n → UnitAddCircle) : BddBelow (Set.range (circleThetaSum α x)) :=
  (isCompact_univ.image (continuous_circleThetaSum hα x)).bddBelow.mono (by
    rw [Set.image_univ])

private lemma bddAbove_range_circleThetaSum {α : ℝ} (hα : 0 < α) {n : ℕ}
    (x : Fin n → UnitAddCircle) : BddAbove (Set.range (circleThetaSum α x)) :=
  (isCompact_univ.image (continuous_circleThetaSum hα x)).bddAbove.mono (by
    rw [Set.image_univ])

/-- Pointwise lower bound by `minCircleThetaSum` (`α > 0`). -/
theorem minCircleThetaSum_le {α : ℝ} (hα : 0 < α) {n : ℕ} (x : Fin n → UnitAddCircle)
    (y : UnitAddCircle) : minCircleThetaSum α x ≤ circleThetaSum α x y :=
  csInf_le (bddBelow_range_circleThetaSum hα x) ⟨y, rfl⟩

/-- Lower-bound characterization for `minCircleThetaSum`. -/
theorem le_minCircleThetaSum (α : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle)
    {c : ℝ} (hc : ∀ y : UnitAddCircle, c ≤ circleThetaSum α x y) :
    c ≤ minCircleThetaSum α x :=
  le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr hc)

/-- Pointwise upper bound by `maxCircleThetaSum` (`α > 0`). -/
theorem le_maxCircleThetaSum {α : ℝ} (hα : 0 < α) {n : ℕ} (x : Fin n → UnitAddCircle)
    (y : UnitAddCircle) : circleThetaSum α x y ≤ maxCircleThetaSum α x :=
  le_csSup (bddAbove_range_circleThetaSum hα x) ⟨y, rfl⟩

/-- Upper-bound characterization for `maxCircleThetaSum`. -/
theorem maxCircleThetaSum_le (α : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle)
    {c : ℝ} (hc : ∀ y : UnitAddCircle, circleThetaSum α x y ≤ c) :
    maxCircleThetaSum α x ≤ c :=
  csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr hc)

/-- Translation invariance of `minCircleThetaSum`. -/
@[simp]
theorem minCircleThetaSum_add_const (α : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle)
    (z : UnitAddCircle) :
    minCircleThetaSum α (fun j ↦ x j + z) = minCircleThetaSum α x := by
  simp only [minCircleThetaSum_def]
  congr 1
  ext r
  simp only [Set.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y - z, (circleThetaSum_add_const_left α x z y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y + z, circleThetaSum_add_const α x z y⟩

/-- Permutation invariance of `minCircleThetaSum`. -/
@[simp]
theorem minCircleThetaSum_comp_equiv (α : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle)
    (σ : Equiv.Perm (Fin n)) :
    minCircleThetaSum α (x ∘ σ) = minCircleThetaSum α x := by
  simp only [minCircleThetaSum_def]
  congr 1
  ext r
  simp [circleThetaSum_comp_equiv]

/-- Translation invariance of `maxCircleThetaSum`. -/
@[simp]
theorem maxCircleThetaSum_add_const (α : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle)
    (z : UnitAddCircle) :
    maxCircleThetaSum α (fun j ↦ x j + z) = maxCircleThetaSum α x := by
  simp only [maxCircleThetaSum_def]
  congr 1
  ext r
  simp only [Set.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y - z, (circleThetaSum_add_const_left α x z y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y + z, circleThetaSum_add_const α x z y⟩

/-- Permutation invariance of `maxCircleThetaSum`. -/
@[simp]
theorem maxCircleThetaSum_comp_equiv (α : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle)
    (σ : Equiv.Perm (Fin n)) :
    maxCircleThetaSum α (x ∘ σ) = maxCircleThetaSum α x := by
  simp only [maxCircleThetaSum_def]
  congr 1
  ext r
  simp [circleThetaSum_comp_equiv]

private lemma range_realGaussSum_eq_image {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) {n : ℕ}
    (x : Fin n → ℝ) :
    Set.range (realGaussSum δ α x) =
      ((1 / (δ * Real.sqrt α)) * ·) ''
        Set.range (circleThetaSum (1 / (α * δ ^ 2)) fun j ↦ (x j / δ : UnitAddCircle)) := by
  ext r
  simp only [Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨circleThetaSum (1 / (α * δ ^ 2)) (fun j ↦ (x j / δ : UnitAddCircle))
        ((y / δ : ℝ) : UnitAddCircle), ⟨((y / δ : ℝ) : UnitAddCircle), rfl⟩, ?_⟩
    rw [circleThetaSum_coe, realGaussSum_scaled_eq_realThetaSum hδ hα]
  · rintro ⟨s, ⟨u, rfl⟩, rfl⟩
    induction u using QuotientAddGroup.induction_on with | H t =>
    refine ⟨δ * t, ?_⟩
    have hdiv : δ * t / δ = t := by field_simp [hδ.ne']
    rw [realGaussSum_scaled_eq_realThetaSum hδ hα, hdiv, circleThetaSum_coe]

private lemma sInf_mul_image {c : ℝ} (hc : 0 < c) {S : Set ℝ} (hne : S.Nonempty)
    (hbdd : BddBelow S) : sInf ((c * ·) '' S) = c * sInf S := by
  have hbdd_img : BddBelow ((c * ·) '' S) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨c * m, by rintro _ ⟨s, hs, rfl⟩; exact mul_le_mul_of_nonneg_left (hm hs) hc.le⟩
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hc]
    refine le_csInf hne fun s hs ↦ ?_
    rw [div_le_iff₀' hc]
    exact csInf_le hbdd_img ⟨s, hs, rfl⟩
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hbdd hs) hc.le

private lemma sSup_mul_image {c : ℝ} (hc : 0 < c) {S : Set ℝ} (hne : S.Nonempty)
    (hbdd : BddAbove S) : sSup ((c * ·) '' S) = c * sSup S := by
  have hbdd_img : BddAbove ((c * ·) '' S) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨c * M, by rintro _ ⟨s, hs, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hs) hc.le⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd hs) hc.le
  · rw [← le_div_iff₀' hc]
    refine csSup_le hne fun s hs ↦ ?_
    rw [le_div_iff₀' hc]
    exact le_csSup hbdd_img ⟨s, hs, rfl⟩

/-- Exact scaled Poisson duality for `minRealGaussSum` (`0 < δ`, `0 < α`). -/
theorem minRealGaussSum_eq_mul_minCircleThetaSum {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) {n : ℕ}
    (x : Fin n → ℝ) :
    minRealGaussSum δ α x =
      (1 / (δ * Real.sqrt α)) *
        minCircleThetaSum (1 / (α * δ ^ 2)) (fun j ↦ (x j / δ : UnitAddCircle)) := by
  have hc_pos : 0 < 1 / (δ * Real.sqrt α) := by positivity
  have hne : (Set.range (circleThetaSum (1 / (α * δ ^ 2))
      fun j ↦ (x j / δ : UnitAddCircle))).Nonempty := Set.range_nonempty _
  have hbdd := bddBelow_range_circleThetaSum (by positivity : 0 < 1 / (α * δ ^ 2))
    (fun j ↦ (x j / δ : UnitAddCircle))
  rw [minRealGaussSum_def, range_realGaussSum_eq_image hδ hα, minCircleThetaSum_def]
  exact sInf_mul_image hc_pos hne hbdd

/-- Exact scaled Poisson duality for `maxRealGaussSum` (`0 < δ`, `0 < α`). -/
theorem maxRealGaussSum_eq_mul_maxCircleThetaSum {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) {n : ℕ}
    (x : Fin n → ℝ) :
    maxRealGaussSum δ α x =
      (1 / (δ * Real.sqrt α)) *
        maxCircleThetaSum (1 / (α * δ ^ 2)) (fun j ↦ (x j / δ : UnitAddCircle)) := by
  have hc_pos : 0 < 1 / (δ * Real.sqrt α) := by positivity
  have hne : (Set.range (circleThetaSum (1 / (α * δ ^ 2))
      fun j ↦ (x j / δ : UnitAddCircle))).Nonempty := Set.range_nonempty _
  have hbdd := bddAbove_range_circleThetaSum (by positivity : 0 < 1 / (α * δ ^ 2))
    (fun j ↦ (x j / δ : UnitAddCircle))
  rw [maxRealGaussSum_def, range_realGaussSum_eq_image hδ hα, maxCircleThetaSum_def]
  exact sSup_mul_image hc_pos hne hbdd

/-- Unit-period duality `minCircleThetaSum α = (1 / √α) * minRealGaussSum 1 (1 / α)` (`0 < α`). -/
theorem minCircleThetaSum_eq_inv_sqrt_mul_minRealGaussSum {α : ℝ} (hα : 0 < α) {n : ℕ}
    (x : Fin n → ℝ) :
    minCircleThetaSum α (fun j ↦ (x j : UnitAddCircle)) =
      (1 / Real.sqrt α) * minRealGaussSum 1 (1 / α) x := by
  have h := minRealGaussSum_eq_mul_minCircleThetaSum one_pos (one_div_pos.mpr hα) x
  have hsqrt : Real.sqrt (1 / α) = 1 / Real.sqrt α := by rw [one_div, one_div, Real.sqrt_inv]
  simp only [one_mul, one_pow, mul_one, one_div_one_div, div_one] at h
  rw [h, hsqrt, one_div_one_div]
  have hpos : (0 : ℝ) < Real.sqrt α := Real.sqrt_pos.mpr hα
  field_simp [hpos.ne']

/-- Unit-period duality `maxCircleThetaSum α = (1 / √α) * maxRealGaussSum 1 (1 / α)` (`0 < α`). -/
theorem maxCircleThetaSum_eq_inv_sqrt_mul_maxRealGaussSum {α : ℝ} (hα : 0 < α) {n : ℕ}
    (x : Fin n → ℝ) :
    maxCircleThetaSum α (fun j ↦ (x j : UnitAddCircle)) =
      (1 / Real.sqrt α) * maxRealGaussSum 1 (1 / α) x := by
  have h := maxRealGaussSum_eq_mul_maxCircleThetaSum one_pos (one_div_pos.mpr hα) x
  have hsqrt : Real.sqrt (1 / α) = 1 / Real.sqrt α := by rw [one_div, one_div, Real.sqrt_inv]
  simp only [one_mul, one_pow, mul_one, one_div_one_div, div_one] at h
  rw [h, hsqrt, one_div_one_div]
  have hpos : (0 : ℝ) < Real.sqrt α := Real.sqrt_pos.mpr hα
  field_simp [hpos.ne']

/-- Maximum of `circleThetaSum α` on equispaced configurations (Eq. (4.5),
`polarization_final_arxiv.tex:375`): for `0 < α` and `0 < n`, the maximum equals
`n * Real.jacobiTheta₃ (n² * α)`. -/
theorem maxCircleThetaSum_equispaced_eq {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    {x : Fin n → UnitAddCircle} (hx : AddCircle.IsEquispaced x) :
    maxCircleThetaSum α x = (n : ℝ) * Real.jacobiTheta₃ ((n : ℝ) ^ 2 * α) := by
  rw [AddCircle.isEquispaced_def] at hx
  obtain ⟨σ, z, hσ⟩ := hx
  have hfun : x ∘ σ = fun j : Fin n ↦ (realGrid n j : UnitAddCircle) + z := funext hσ
  rw [← maxCircleThetaSum_comp_equiv α x σ, hfun, maxCircleThetaSum_add_const]
  have hαn : 0 < (n : ℝ) ^ 2 * α := by positivity
  refine le_antisymm ?_ ?_
  · refine maxCircleThetaSum_le α _ fun y ↦ ?_
    rw [circleThetaSum_equispaced_eq hα hn y]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    rw [← AddCircle.periodicTheta_zero ((n : ℝ) ^ 2 * α)]
    exact AddCircle.periodicTheta_le_zero hαn _
  · have hval : circleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) 0 =
        (n : ℝ) * Real.jacobiTheta₃ ((n : ℝ) ^ 2 * α) := by
      rw [circleThetaSum_equispaced_eq hα hn 0, nsmul_zero, AddCircle.periodicTheta_zero]
    rw [← hval]
    exact le_maxCircleThetaSum hα _ 0

/-- Compactness attainment of `minRealGaussSum` for `0 < δ` and `0 < α`. -/
theorem exists_eq_minRealGaussSum {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) {n : ℕ}
    (x : Fin n → ℝ) :
    ∃ y₀ : ℝ, realGaussSum δ α x y₀ = minRealGaussSum δ α x := by
  have hα' : 0 < 1 / (α * δ ^ 2) := by positivity
  obtain ⟨u₀, hu₀⟩ := exists_eq_minCircleThetaSum hα' fun j ↦ (x j / δ : UnitAddCircle)
  induction u₀ using QuotientAddGroup.induction_on with | H t =>
  refine ⟨δ * t, ?_⟩
  have hdiv : δ * t / δ = t := by field_simp [hδ.ne']
  rw [realGaussSum_scaled_eq_realThetaSum hδ hα, hdiv, ← circleThetaSum_coe, hu₀,
    minRealGaussSum_eq_mul_minCircleThetaSum hδ hα]

/-- Compactness attainment of `maxRealGaussSum` for `0 < δ` and `0 < α`. -/
theorem exists_eq_maxRealGaussSum {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) {n : ℕ}
    (x : Fin n → ℝ) :
    ∃ y₀ : ℝ, realGaussSum δ α x y₀ = maxRealGaussSum δ α x := by
  have hα' : 0 < 1 / (α * δ ^ 2) := by positivity
  obtain ⟨u₀, hu₀⟩ := exists_eq_maxCircleThetaSum hα' fun j ↦ (x j / δ : UnitAddCircle)
  induction u₀ using QuotientAddGroup.induction_on with | H t =>
  refine ⟨δ * t, ?_⟩
  have hdiv : δ * t / δ = t := by field_simp [hδ.ne']
  rw [realGaussSum_scaled_eq_realThetaSum hδ hα, hdiv, ← circleThetaSum_coe, hu₀,
    maxRealGaussSum_eq_mul_maxCircleThetaSum hδ hα]

/-- Pointwise lower bound by `minRealGaussSum` (`0 < δ`, `0 < α`). -/
theorem minRealGaussSum_le {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) {n : ℕ}
    (x : Fin n → ℝ) (y : ℝ) : minRealGaussSum δ α x ≤ realGaussSum δ α x y := by
  have hα' : 0 < 1 / (α * δ ^ 2) := by positivity
  rw [minRealGaussSum_eq_mul_minCircleThetaSum hδ hα, realGaussSum_scaled_eq_realThetaSum hδ hα,
    ← circleThetaSum_coe]
  exact mul_le_mul_of_nonneg_left (minCircleThetaSum_le hα' _ _) (by positivity)

/-- Pointwise upper bound by `maxRealGaussSum` (`0 < δ`, `0 < α`). -/
theorem le_maxRealGaussSum {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) {n : ℕ}
    (x : Fin n → ℝ) (y : ℝ) : realGaussSum δ α x y ≤ maxRealGaussSum δ α x := by
  have hα' : 0 < 1 / (α * δ ^ 2) := by positivity
  rw [maxRealGaussSum_eq_mul_maxCircleThetaSum hδ hα, realGaussSum_scaled_eq_realThetaSum hδ hα,
    ← circleThetaSum_coe]
  exact mul_le_mul_of_nonneg_left (le_maxCircleThetaSum hα' _ _) (by positivity)

/-- Maximum of `realGaussSum 1 α` on equispaced points (`0 < α`, `0 < n`). -/
theorem maxRealGaussSum_one_equispaced_eq {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} (hx : AddCircle.IsEquispaced (fun j ↦ (x j : UnitAddCircle))) :
    maxRealGaussSum 1 α x =
      (n : ℝ) * (1 / Real.sqrt α) * Real.jacobiTheta₃ ((n : ℝ) ^ 2 / α) := by
  have hα' : 0 < 1 / α := one_div_pos.mpr hα
  rw [maxRealGaussSum_eq_mul_maxCircleThetaSum one_pos hα]
  simp only [one_mul, one_pow, mul_one, div_one]
  rw [maxCircleThetaSum_equispaced_eq hα' hn hx, ← mul_assoc,
    mul_comm (1 / Real.sqrt α) (n : ℝ)]
  congr 1; ring

/-- Periodic configuration set $\Gamma = P \bigcup_{j=0}^{n-1} (\mathbb{Z} + x_j)$ on $\mathbb{R}$
with fundamental period `P` and base points `x : Fin n → ℝ`. -/
def periodicConfig (P : ℝ) {n : ℕ} (x : Fin n → ℝ) : Set ℝ :=
  Set.range fun p : Fin n × ℤ ↦ P * ((p.2 : ℝ) + x p.1)

/-- Membership characterization for `periodicConfig`. -/
@[simp]
theorem mem_periodicConfig (P : ℝ) {n : ℕ} (x : Fin n → ℝ) (γ : ℝ) :
    γ ∈ periodicConfig P x ↔ ∃ j : Fin n, ∃ k : ℤ, P * ((k : ℝ) + x j) = γ :=
  Set.mem_range.trans Prod.exists

private lemma periodicConfig_param_injective {P : ℝ} (hP : 0 < P) {n : ℕ} {x : Fin n → ℝ}
    (hx_mem : ∀ j : Fin n, x j ∈ Set.Ico (0 : ℝ) 1) (hx_inj : Function.Injective x) :
    Function.Injective (fun p : Fin n × ℤ ↦ P * ((p.2 : ℝ) + x p.1)) := by
  rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h
  have heq : (k₁ : ℝ) + x j₁ = (k₂ : ℝ) + x j₂ := mul_left_cancel₀ hP.ne' h
  have hk₁₂ : (k₁ : ℝ) < (k₂ : ℝ) + 1 := by
    linarith [(hx_mem j₁).1, (hx_mem j₂).2]
  have hk₂₁ : (k₂ : ℝ) < (k₁ : ℝ) + 1 := by
    linarith [(hx_mem j₂).1, (hx_mem j₁).2]
  have hk₁₂_int : k₁ < k₂ + 1 := by exact_mod_cast hk₁₂
  have hk₂₁_int : k₂ < k₁ + 1 := by exact_mod_cast hk₂₁
  have hk_eq : k₁ = k₂ := by omega
  subst hk_eq
  have hj_eq : j₁ = j₂ := hx_inj (add_left_cancel heq)
  exact Prod.ext hj_eq rfl

/-- Summability of the Gaussian kernel `phiGauss α (y - γ)` over `γ ∈ periodicConfig P x`. -/
theorem summable_periodicConfig_phiGauss {P α : ℝ} (hP : 0 < P) (hα : 0 < α) {n : ℕ}
    {x : Fin n → ℝ} (hx_mem : ∀ j : Fin n, x j ∈ Set.Ico (0 : ℝ) 1)
    (hx_inj : Function.Injective x) (y : ℝ) :
    Summable fun γ : periodicConfig P x ↦ phiGauss α (y - γ) := by
  let f : Fin n × ℤ → ℝ := fun p ↦ P * ((p.2 : ℝ) + x p.1)
  have hf_inj : Function.Injective f := periodicConfig_param_injective hP hx_mem hx_inj
  let e : Fin n × ℤ ≃ periodicConfig P x := Equiv.ofInjective f hf_inj
  have hcoe (p : Fin n × ℤ) : ((e p : periodicConfig P x) : ℝ) = f p := rfl
  rw [← e.summable_iff]
  dsimp only [Function.comp_def]
  simp_rw [hcoe]
  refine (summable_prod_of_nonneg fun _ ↦ (phiGauss_pos α _).le).mpr ⟨fun j ↦ ?_, ?_⟩
  · have hsumm := Real.summable_periodicGaussian (by positivity : 0 < α * P ^ 2) ((y - P * x j) / P)
    refine hsumm.congr fun k ↦ ?_
    simp only [f, phiGauss_def]
    congr 1
    field_simp [hP.ne']
    ring
  · exact Summable.of_finite

/-- Exact equivalence between the set sum over `γ ∈ periodicConfig P x` and the indexed periodic
Gaussian sum `realGaussSum P α (fun j ↦ P * x j) y`. -/
theorem tsum_periodicConfig_eq_realGaussSum {P α : ℝ} (hP : 0 < P) (hα : 0 < α) {n : ℕ}
    {x : Fin n → ℝ} (hx_mem : ∀ j : Fin n, x j ∈ Set.Ico (0 : ℝ) 1)
    (hx_inj : Function.Injective x) (y : ℝ) :
    (∑' γ : periodicConfig P x, phiGauss α (y - γ)) =
      realGaussSum P α (fun j ↦ P * x j) y := by
  let f : Fin n × ℤ → ℝ := fun p ↦ P * ((p.2 : ℝ) + x p.1)
  have hf_inj : Function.Injective f := periodicConfig_param_injective hP hx_mem hx_inj
  let e : Fin n × ℤ ≃ periodicConfig P x := Equiv.ofInjective f hf_inj
  have hcoe (p : Fin n × ℤ) : ((e p : periodicConfig P x) : ℝ) = f p := rfl
  have hsumm := summable_periodicConfig_phiGauss hP hα hx_mem hx_inj y
  have hprod : Summable fun p : Fin n × ℤ ↦ phiGauss α (y - f p) :=
    (e.summable_iff.mpr hsumm).congr fun p ↦ by dsimp only [Function.comp_def]; rw [hcoe p]
  have hcol : ∀ j : Fin n, Summable fun k : ℤ ↦ phiGauss α (y - f (j, k)) :=
    (summable_prod_of_nonneg fun _ ↦ (phiGauss_pos α _).le).mp hprod |>.1
  rw [← e.tsum_eq]
  simp_rw [hcoe]
  rw [hprod.tsum_prod' hcol, tsum_fintype, realGaussSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ tsum_congr fun k ↦ ?_
  simp only [f]
  congr 1
  ring

end Papers.arxiv_2305_01532

end
