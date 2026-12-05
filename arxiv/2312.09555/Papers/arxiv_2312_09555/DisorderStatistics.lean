module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roshan Maharana, Kabir Ramola, "Stress
   correlations in near-crystalline packings", arXiv:2312.09555 (v1),
   https://arxiv.org/abs/2312.09555. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2312_09555.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# Disorder Statistics, Stress Distribution, and Hammer Projection (`arXiv:2312.09555v1`)

Statistical characterization of quenched microscopic disorder, Fourier-space and real-space
stress covariances, the singular rank-1 joint Gaussian stress distribution, and the Hammer
equal-area spherical projection for Maharana and Ramola, *"Stress correlations in near-crystalline
packings"* (`arXiv:2312.09555v1`).

## Main declarations

- `uniformCenteredMeasure`, `ljBernoulliMeasure`, `latticeProdMeasure`,
  `harmonicDisorderMeasure`, `ljDisorderMeasure`: Single-site `U(-1/2, 1/2)` and `{0, 1}`
  Bernoulli measures and their product measures over `Fin d → ZMod L`.
- `uniform_centered_mean_zero`, `uniform_centered_second_moment`,
  `harmonic_disorder_dft_covariance`, `harmonic_disorder_dft_covariance_half`,
  `bernoulli_disorder_dft_covariance`: Disorder moments and momentum-space delta-correlated
  covariances (Eqs. 512–513).
- `stress_dft_covariance`, `pressure_dft_covariance`, `real_space_stress_covariance`,
  `local_stress_variance`, `expected_localStressChange_zero`,
  `expected_virialStress_linear_change_zero`: Stress/pressure Fourier covariances, real-space
  two-point covariance, repaired single-site variance, and zero-mean linearized stress/pressure
  perturbations (Eq. 203, line 206, Eqs. 503, 505, 538, 553).
- `stressFourierVar`, `stressOuterMatrix`, `stressFourierLaw`, `stress_fourier_charFun`,
  `stressFourierLaw_charFun`: Gaussian characteristic function for `(δσ̃^R, δσ̃^I)`
  (Eqs. 909, 917).
- `errata_stress_cov_matrix_singular`, `errata_stress_cov_matrix_col3_mismatch`, `stressCovPinv`,
  `stressCovPinv_moore_penrose`, `sharp_stress_distribution_pushforward`: Rank-1 singularity
  refutation of Eq. (925), column-3 discrepancy in Eqs. (936)–(940), and exact 1D line pushforward
  with Moore–Penrose pseudoinverse repair.
- `hammerDenom`, `hammerProj`, `hammerProj_in_ellipse`, `hammerProj_injOn`,
  `hammerProj_jacobian_det`: Equal-area Hammer map into the ellipse and its Jacobian determinant
  `-sin θ` (Eqs. 1251–1254).

## Source correspondence

Corresponds to Section 4 (Eq. 203, line 206), Sections 6.1–6.2, Section 8, and Appendix C of
`stress_correlation.tex` (`arXiv:2312.09555v1`).

## Formalization Notes

1. Eq. (512) specializes `harmonicInteractionLength` at `a₀ = 1/2` (`N η² / 48` vs general
   `N η² a₀² / 12`), and Eq. (513) gives the centered fluctuation covariance (`tᵢ - 1/2`, or
   nonzero modes `k ≠ 0 ∨ k' ≠ 0`).
2. Eq. (553) has an unbound index typo `S_{αβ}(k) S_{μν}(-k)` on the right-hand side instead of
   `S_{μν}(k) S_{μν}(-k)`; see `local_stress_variance` and
   `errata_local_stress_variance_index_mismatch`.
3. Section 8, Eq. (925) attempts to invert the rank-1 outer product `Ŝ = S Sᵀ` (whose determinant
   is identically `0`), omits `δσ̃^I`, and uses `(48 / (π N η²))^{1/2}`; Eqs. (936)–(940) also
   cyclically permute column 3 of `Ŝ`. See `errata_stress_cov_matrix_singular`,
   `errata_stress_cov_matrix_col3_mismatch`, and `sharp_stress_distribution_pushforward`.
-/

public section

namespace Papers.arxiv_2312_09555

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### Microscopic Disorder Measures and Moments (Section 6.1) -/

/-- Centered uniform distribution `U(-1/2, 1/2)` for harmonic particle-radius disorder. -/
noncomputable def uniformCenteredMeasure : Measure ℝ :=
  TauCeti.Probability.uniformMeasure (-1 / 2 : ℝ) (1 / 2)

/-- Definitional expansion of `uniformCenteredMeasure`. -/
theorem uniformCenteredMeasure_def :
    uniformCenteredMeasure = TauCeti.Probability.uniformMeasure (-1 / 2 : ℝ) (1 / 2) := by rfl

instance isProbabilityMeasure_uniformCenteredMeasure :
    IsProbabilityMeasure uniformCenteredMeasure :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)

/-- Symmetric `{0, 1}` Bernoulli distribution (`p = 1/2`) for bidisperse LJ disorder. -/
noncomputable def ljBernoulliMeasure : Measure ℝ :=
  bernoulliMeasure (0 : ℝ) 1 ⟨1 / 2, by norm_num⟩

/-- Definitional expansion of `ljBernoulliMeasure`. -/
theorem ljBernoulliMeasure_def :
    ljBernoulliMeasure = bernoulliMeasure (0 : ℝ) 1 ⟨1 / 2, by norm_num⟩ := by rfl

instance isProbabilityMeasure_ljBernoulliMeasure :
    IsProbabilityMeasure ljBernoulliMeasure := by
  rw [ljBernoulliMeasure_def]; infer_instance

/-- I.i.d. product measure on `(Fin d → ZMod L) → ℝ` with single-site law `ν`. -/
noncomputable def latticeProdMeasure (d L : ℕ) [NeZero L] (ν : Measure ℝ) :
    Measure ((Fin d → ZMod L) → ℝ) :=
  Measure.pi (fun _ : Fin d → ZMod L ↦ ν)

/-- Definitional expansion of `latticeProdMeasure`. -/
theorem latticeProdMeasure_def (d L : ℕ) [NeZero L] (ν : Measure ℝ) :
    latticeProdMeasure d L ν = Measure.pi (fun _ : Fin d → ZMod L ↦ ν) := by rfl

instance isProbabilityMeasure_latticeProdMeasure (d L : ℕ) [NeZero L] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (latticeProdMeasure d L ν) := by
  rw [latticeProdMeasure_def]; infer_instance

/-- Product disorder measure for the harmonic model over `Fin d → ZMod L`. -/
noncomputable def harmonicDisorderMeasure (d L : ℕ) [NeZero L] :
    Measure ((Fin d → ZMod L) → ℝ) :=
  latticeProdMeasure d L uniformCenteredMeasure

/-- Definitional expansion of `harmonicDisorderMeasure`. -/
theorem harmonicDisorderMeasure_def (d L : ℕ) [NeZero L] :
    harmonicDisorderMeasure d L = latticeProdMeasure d L uniformCenteredMeasure := by rfl

instance isProbabilityMeasure_harmonicDisorderMeasure (d L : ℕ) [NeZero L] :
    IsProbabilityMeasure (harmonicDisorderMeasure d L) := by
  rw [harmonicDisorderMeasure_def]; infer_instance

/-- Product disorder measure for the symmetric bidisperse LJ model over `Fin d → ZMod L`. -/
noncomputable def ljDisorderMeasure (d L : ℕ) [NeZero L] : Measure ((Fin d → ZMod L) → ℝ) :=
  latticeProdMeasure d L ljBernoulliMeasure

/-- Definitional expansion of `ljDisorderMeasure`. -/
theorem ljDisorderMeasure_def (d L : ℕ) [NeZero L] :
    ljDisorderMeasure d L = latticeProdMeasure d L ljBernoulliMeasure := by rfl

instance isProbabilityMeasure_ljDisorderMeasure (d L : ℕ) [NeZero L] :
    IsProbabilityMeasure (ljDisorderMeasure d L) := by
  rw [ljDisorderMeasure_def]; infer_instance

/-- Mean zero of the centered uniform disorder variable `ζ ~ U(-1/2, 1/2)`. -/
theorem uniform_centered_mean_zero : ∫ x, x ∂uniformCenteredMeasure = 0 := by
  rw [uniformCenteredMeasure_def, TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]
  norm_num

/-- Second moment `1/12` of the centered uniform disorder variable `ζ ~ U(-1/2, 1/2)`. -/
theorem uniform_centered_second_moment : ∫ x, x ^ 2 ∂uniformCenteredMeasure = 1 / 12 := by
  have hvar : variance id uniformCenteredMeasure = 1 / 12 := by
    rw [uniformCenteredMeasure_def, TauCeti.Probability.variance_id_uniformMeasure (by norm_num)]
    norm_num
  have h2 := variance_of_integral_eq_zero aemeasurable_id uniform_centered_mean_zero
  simpa using h2.symm.trans hvar

/-- Mean `1/2` of the symmetric `{0, 1}` Bernoulli variable `t`. -/
theorem bernoulli_symmetric_mean : ∫ t, t ∂ljBernoulliMeasure = 1 / 2 := by
  rw [ljBernoulliMeasure_def, integral_bernoulliMeasure]; norm_num

/-- Mean zero of the centered symmetric Bernoulli fluctuation `t - 1/2`. -/
theorem bernoulli_centered_mean_zero : ∫ t, (t - 1 / 2) ∂ljBernoulliMeasure = 0 := by
  rw [ljBernoulliMeasure_def, integral_bernoulliMeasure]; norm_num

/-- Second moment `1/4` of the centered symmetric Bernoulli fluctuation `t - 1/2`. -/
theorem bernoulli_centered_second_moment :
    ∫ t, (t - 1 / 2) ^ 2 ∂ljBernoulliMeasure = 1 / 4 := by
  rw [ljBernoulliMeasure_def, integral_bernoulliMeasure]; norm_num

/-! ### Lattice Character Orthogonality and Fourier Disorder Covariances (Eqs. 512–513) -/

private lemma latticeChar_add_right {d : ℕ} (L : ℕ) [NeZero L]
    (r k k' : Fin d → ZMod L) :
    latticeChar L r (k + k') = latticeChar L r k * latticeChar L r k' := by
  simp only [latticeChar_def, Pi.add_apply, mul_add, AddChar.map_add_eq_mul,
    Finset.prod_mul_distrib]

private lemma star_latticeChar {d : ℕ} (L : ℕ) [NeZero L] (r k : Fin d → ZMod L) :
    star (latticeChar L r k) = latticeChar L r (-k) := by
  simp only [latticeChar_def, star_prod, Pi.neg_apply, mul_neg]
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, ← Complex.star_def]

private lemma sum_latticeChar_eq_ite {d : ℕ} (L : ℕ) [NeZero L] (k : Fin d → ZMod L) :
    ∑ r : Fin d → ZMod L, latticeChar L r k = if k = 0 then ((L ^ d : ℕ) : ℂ) else 0 := by
  classical
  have hprod :
      ∑ r : Fin d → ZMod L, latticeChar L r k =
        ∏ μ : Fin d, ∑ x : ZMod L, ZMod.stdAddChar (x * k μ) := by
    simp only [latticeChar_def]
    exact (Fintype.prod_sum fun μ x ↦ ZMod.stdAddChar (x * k μ)).symm
  have h1d (t : ZMod L) :
      ∑ x : ZMod L, ZMod.stdAddChar (x * t) = if t = 0 then (L : ℂ) else 0 := by
    split_ifs with ht
    · simp [ht]
    · have hms := AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar L)
      simpa [ht] using hms
  rw [hprod]
  simp_rw [h1d]
  split_ifs with hk
  · simp [hk]
  · obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : Fin d, k μ₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hk (funext h)
    refine Finset.prod_eq_zero (Finset.mem_univ μ₀) ?_
    simp [hμ₀]

private lemma integral_pi_centered_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : ℝ → ℝ} {v : ℝ}
    (hX_meas : Measurable X) (hX1 : Integrable X ν)
    (hmean : ∫ x, X x ∂ν = 0) (hv : ∫ x, X x ^ 2 ∂ν = v) (r₁ r₂ : ι) :
    ∫ ζ : ι → ℝ, X (ζ r₁) * X (ζ r₂) ∂(Measure.pi fun _ : ι ↦ ν) =
      if r₁ = r₂ then v else 0 := by
  have hind : iIndepFun (fun i (ζ : ι → ℝ) ↦ X (ζ i)) (Measure.pi fun _ : ι ↦ ν) :=
    iIndepFun_pi fun _ ↦ hX_meas.aemeasurable
  have heval (r : ι) :
      Integrable (fun ζ : ι → ℝ ↦ X (ζ r)) (Measure.pi fun _ : ι ↦ ν) :=
    (measurePreserving_eval (fun _ : ι ↦ ν) r).integrable_comp_of_integrable hX1
  have he (g : ℝ → ℝ) (hg : AEStronglyMeasurable g ν) :
      (∫ ζ : ι → ℝ, g (ζ r₁) ∂Measure.pi fun _ : ι ↦ ν) = ∫ x, g x ∂ν := by
    have hmap : (Measure.pi fun _ : ι ↦ ν).map (Function.eval r₁) = ν :=
      (measurePreserving_eval (fun _ : ι ↦ ν) r₁).map_eq
    have h1 : (∫ ζ : ι → ℝ, g (ζ r₁) ∂Measure.pi fun _ : ι ↦ ν) =
        ∫ x, g x ∂((Measure.pi fun _ : ι ↦ ν).map (Function.eval r₁)) :=
      (integral_map (measurable_pi_apply r₁).aemeasurable (hmap.symm ▸ hg)).symm
    exact h1.trans (by rw [hmap])
  split_ifs with h
  · subst h
    simp_rw [← sq]
    exact (he (fun x ↦ X x ^ 2) (hX_meas.pow_const 2).aestronglyMeasurable).trans hv
  · have h12 : IndepFun (fun ζ : ι → ℝ ↦ X (ζ r₁)) (fun ζ : ι → ℝ ↦ X (ζ r₂))
        (Measure.pi fun _ : ι ↦ ν) := hind.indepFun h
    have hmul : (∫ ζ : ι → ℝ, X (ζ r₁) * X (ζ r₂) ∂Measure.pi fun _ : ι ↦ ν) =
        (∫ ζ : ι → ℝ, X (ζ r₁) ∂Measure.pi fun _ : ι ↦ ν) *
          ∫ ζ : ι → ℝ, X (ζ r₂) ∂Measure.pi fun _ : ι ↦ ν :=
      h12.integral_mul_eq_mul_integral (heval r₁).aestronglyMeasurable
        (heval r₂).aestronglyMeasurable
    rw [hmul, he X hX_meas.aestronglyMeasurable, hmean, zero_mul]

private lemma integrable_pi_centered_mul {ι : Type*} [Fintype ι]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : ℝ → ℝ}
    (hX_meas : Measurable X) (hX1 : Integrable X ν)
    (hX2 : Integrable (fun x ↦ X x ^ 2) ν) (r₁ r₂ : ι) :
    Integrable (fun ζ : ι → ℝ ↦ ((X (ζ r₁) * X (ζ r₂) : ℝ) : ℂ))
      (Measure.pi fun _ : ι ↦ ν) := by
  have hind : iIndepFun (fun i (ζ : ι → ℝ) ↦ X (ζ i)) (Measure.pi fun _ : ι ↦ ν) :=
    iIndepFun_pi fun _ ↦ hX_meas.aemeasurable
  have heval (r : ι) :
      Integrable (fun ζ : ι → ℝ ↦ X (ζ r)) (Measure.pi fun _ : ι ↦ ν) :=
    (measurePreserving_eval (fun _ : ι ↦ ν) r).integrable_comp_of_integrable hX1
  have hreal : Integrable (fun ζ : ι → ℝ ↦ X (ζ r₁) * X (ζ r₂))
      (Measure.pi fun _ : ι ↦ ν) := by
    by_cases h : r₁ = r₂
    · subst h; simp_rw [← sq]
      exact (measurePreserving_eval (fun _ : ι ↦ ν) r₁).integrable_comp_of_integrable hX2
    · exact (hind.indepFun h).integrable_mul (heval r₁) (heval r₂)
  exact hreal.ofReal

private lemma latticeDFT_centered_covariance {d : ℕ} (L : ℕ) [NeZero L]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : ℝ → ℝ} {v : ℝ}
    (hX_meas : Measurable X) (hX1 : Integrable X ν)
    (hX2 : Integrable (fun x ↦ X x ^ 2) ν)
    (hmean : ∫ x, X x ∂ν = 0) (hv : ∫ x, X x ^ 2 ∂ν = v)
    (c : ℝ) (k k' : Fin d → ZMod L) :
    ∫ ζ, latticeDFT L (fun r ↦ ((c * X (ζ r) : ℝ) : ℂ)) k *
        latticeDFT L (fun r ↦ ((c * X (ζ r) : ℝ) : ℂ)) k' ∂(latticeProdMeasure d L ν) =
      if k + k' = 0 then ((L ^ d : ℕ) : ℂ) * (c : ℂ) ^ 2 * (v : ℂ) else 0 := by
  classical
  let P := latticeProdMeasure d L ν
  have hint (r₁ r₂ : Fin d → ZMod L) :
      Integrable (fun ζ : (Fin d → ZMod L) → ℝ ↦
        (latticeChar L r₁ k * latticeChar L r₂ k' * (c : ℂ) ^ 2) *
          ((X (ζ r₁) * X (ζ r₂) : ℝ) : ℂ)) P :=
    (integrable_pi_centered_mul hX_meas hX1 hX2 r₁ r₂).const_mul _
  have hexp (ζ : (Fin d → ZMod L) → ℝ) :
      latticeDFT L (fun r ↦ ((c * X (ζ r) : ℝ) : ℂ)) k *
        latticeDFT L (fun r ↦ ((c * X (ζ r) : ℝ) : ℂ)) k' =
        ∑ r₁ : Fin d → ZMod L, ∑ r₂ : Fin d → ZMod L,
          (latticeChar L r₁ k * latticeChar L r₂ k' * (c : ℂ) ^ 2) *
            ((X (ζ r₁) * X (ζ r₂) : ℝ) : ℂ) := by
    simp only [latticeDFT_def]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    push_cast; ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun r₁ _ ↦ integrable_finsetSum _ fun r₂ _ ↦ hint r₁ r₂]
  have hterm (r₁ r₂ : Fin d → ZMod L) :
      ∫ ζ, (latticeChar L r₁ k * latticeChar L r₂ k' * (c : ℂ) ^ 2) *
          ((X (ζ r₁) * X (ζ r₂) : ℝ) : ℂ) ∂P =
        (latticeChar L r₁ k * latticeChar L r₂ k' * (c : ℂ) ^ 2) *
          (if r₁ = r₂ then (v : ℂ) else 0) := by
    rw [integral_const_mul, integral_complex_ofReal]
    dsimp [P]
    rw [latticeProdMeasure_def, integral_pi_centered_mul hX_meas hX1 hmean hv r₁ r₂]
    split_ifs <;> simp
  calc ∑ r₁, ∫ ζ, ∑ r₂, (latticeChar L r₁ k * latticeChar L r₂ k' * (c : ℂ) ^ 2) *
          ((X (ζ r₁) * X (ζ r₂) : ℝ) : ℂ) ∂P
      = ∑ r₁, ∑ r₂, ∫ ζ, (latticeChar L r₁ k * latticeChar L r₂ k' * (c : ℂ) ^ 2) *
          ((X (ζ r₁) * X (ζ r₂) : ℝ) : ℂ) ∂P :=
        Finset.sum_congr rfl fun r₁ _ ↦ integral_finsetSum _ fun r₂ _ ↦ hint r₁ r₂
    _ = ∑ r₁, ∑ r₂, (latticeChar L r₁ k * latticeChar L r₂ k' * (c : ℂ) ^ 2) *
          (if r₁ = r₂ then (v : ℂ) else 0) :=
        Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ hterm r₁ r₂
    _ = (c : ℂ) ^ 2 * (v : ℂ) * ∑ r : Fin d → ZMod L, latticeChar L r (k + k') := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_eq_single r]
        · simp [latticeChar_add_right]; ring
        · intro r₂ _ hr₂
          simp [hr₂.symm]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ r))
    _ = if k + k' = 0 then ((L ^ d : ℕ) : ℂ) * (c : ℂ) ^ 2 * (v : ℂ) else 0 := by
        rw [sum_latticeChar_eq_ite]; split_ifs <;> ring

/-- Quenched site-radius perturbation `δa(r) = η a₀ ζ(r)` in the harmonic model. -/
def harmonicDisorderField {d L : ℕ} (η a₀ : ℝ) (ζ : (Fin d → ZMod L) → ℝ)
    (r : Fin d → ZMod L) : ℝ :=
  η * a₀ * ζ r

/-- Definitional expansion of `harmonicDisorderField`. -/
theorem harmonicDisorderField_def {d L : ℕ} (η a₀ : ℝ) (ζ : (Fin d → ZMod L) → ℝ)
    (r : Fin d → ZMod L) :
    harmonicDisorderField η a₀ ζ r = η * a₀ * ζ r := by rfl

/-- Fourier transform `δã(k)` of the harmonic disorder field. -/
noncomputable def harmonicDisorderDFT {d : ℕ} (L : ℕ) [NeZero L] (η a₀ : ℝ)
    (k : Fin d → ZMod L) (ζ : (Fin d → ZMod L) → ℝ) : ℂ :=
  latticeDFT L (fun r ↦ (harmonicDisorderField η a₀ ζ r : ℂ)) k

/-- Definitional expansion of `harmonicDisorderDFT`. -/
theorem harmonicDisorderDFT_def {d : ℕ} (L : ℕ) [NeZero L] (η a₀ : ℝ)
    (k : Fin d → ZMod L) (ζ : (Fin d → ZMod L) → ℝ) :
    harmonicDisorderDFT L η a₀ k ζ =
      latticeDFT L (fun r ↦ (harmonicDisorderField η a₀ ζ r : ℂ)) k := by rfl

private lemma integrable_uniform_id : Integrable id uniformCenteredMeasure := by
  rw [uniformCenteredMeasure_def]
  exact TauCeti.Probability.integrable_uniformMeasure
    (continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

private lemma integrable_uniform_sq :
    Integrable (fun x : ℝ ↦ x ^ 2) uniformCenteredMeasure := by
  rw [uniformCenteredMeasure_def]
  exact TauCeti.Probability.integrable_uniformMeasure
    ((continuous_pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

/-- General-`a₀` Fourier covariance of harmonic size disorder:
`⟨δã(k) δã(k')⟩ = N η² a₀² / 12 · δ_{k, -k'}` (generalizing Eq. 512). -/
theorem harmonic_disorder_dft_covariance {d : ℕ} (L : ℕ) [NeZero L] (η a₀ : ℝ)
    (k k' : Fin d → ZMod L) :
    ∫ ζ, harmonicDisorderDFT L η a₀ k ζ * harmonicDisorderDFT L η a₀ k' ζ
        ∂harmonicDisorderMeasure d L =
      if k + k' = 0 then ((L ^ d : ℕ) : ℂ) * (η : ℂ) ^ 2 * (a₀ : ℂ) ^ 2 / 12 else 0 := by
  classical
  have heq : harmonicDisorderDFT (d := d) L η a₀ =
      fun k ζ ↦ latticeDFT L (fun r ↦ ((η * a₀ * ζ r : ℝ) : ℂ)) k := rfl
  rw [harmonicDisorderMeasure_def, heq]
  have hcov := latticeDFT_centered_covariance (d := d) L measurable_id
    integrable_uniform_id integrable_uniform_sq uniform_centered_mean_zero
    uniform_centered_second_moment (η * a₀) k k'
  refine hcov.trans ?_
  split_ifs with h
  · push_cast; ring
  · rfl

/-- Exact Eq. (512) Fourier covariance at `a₀ = 1/2`:
`⟨δã(k) δã(k')⟩ = (N η² / 48) δ_{k, -k'}`. -/
theorem harmonic_disorder_dft_covariance_half {d : ℕ} (L : ℕ) [NeZero L] (η : ℝ)
    (k k' : Fin d → ZMod L) :
    ∫ ζ, harmonicDisorderDFT L η (1 / 2) k ζ * harmonicDisorderDFT L η (1 / 2) k' ζ
        ∂harmonicDisorderMeasure d L =
      if k + k' = 0 then ((L ^ d : ℕ) : ℂ) * (η : ℂ) ^ 2 / 48 else 0 := by
  classical
  rw [harmonic_disorder_dft_covariance L η (1 / 2) k k']
  split_ifs with h
  · push_cast; ring
  · rfl

/-- Centered bidisperse LJ disorder field `δa_c(r) = η (λ_SL - λ_SS) (t(r) - 1/2)`. -/
noncomputable def ljCenteredDisorderField {d L : ℕ} (η lamSS lamSL : ℝ)
    (t : (Fin d → ZMod L) → ℝ) (r : Fin d → ZMod L) : ℝ :=
  η * (lamSL - lamSS) * (t r - 1 / 2)

/-- Definitional expansion of `ljCenteredDisorderField`. -/
theorem ljCenteredDisorderField_def {d L : ℕ} (η lamSS lamSL : ℝ)
    (t : (Fin d → ZMod L) → ℝ) (r : Fin d → ZMod L) :
    ljCenteredDisorderField η lamSS lamSL t r = η * (lamSL - lamSS) * (t r - 1 / 2) := by rfl

/-- Fourier transform of the centered bidisperse LJ disorder field. -/
noncomputable def ljCenteredDisorderDFT {d : ℕ} (L : ℕ) [NeZero L] (η lamSS lamSL : ℝ)
    (k : Fin d → ZMod L) (t : (Fin d → ZMod L) → ℝ) : ℂ :=
  latticeDFT L (fun r ↦ (ljCenteredDisorderField η lamSS lamSL t r : ℂ)) k

/-- Definitional expansion of `ljCenteredDisorderDFT`. -/
theorem ljCenteredDisorderDFT_def {d : ℕ} (L : ℕ) [NeZero L] (η lamSS lamSL : ℝ)
    (k : Fin d → ZMod L) (t : (Fin d → ZMod L) → ℝ) :
    ljCenteredDisorderDFT L η lamSS lamSL k t =
      latticeDFT L (fun r ↦ (ljCenteredDisorderField η lamSS lamSL t r : ℂ)) k := by rfl

/-- Exact Eq. (513) Fourier covariance for centered symmetric `{0, 1}` Bernoulli LJ disorder:
`⟨δã_c(k) δã_c(k')⟩ = (N η² (λ_SL - λ_SS)² / 4) δ_{k, -k'}`. -/
theorem bernoulli_disorder_dft_covariance {d : ℕ} (L : ℕ) [NeZero L] (η lamSS lamSL : ℝ)
    (k k' : Fin d → ZMod L) :
    ∫ t, ljCenteredDisorderDFT L η lamSS lamSL k t *
        ljCenteredDisorderDFT L η lamSS lamSL k' t ∂ljDisorderMeasure d L =
      if k + k' = 0 then
        ((L ^ d : ℕ) : ℂ) * (η : ℂ) ^ 2 * ((lamSL : ℂ) - (lamSS : ℂ)) ^ 2 / 4
      else 0 := by
  classical
  have heq : ljCenteredDisorderDFT (d := d) L η lamSS lamSL =
      fun k t ↦ latticeDFT L (fun r ↦ ((η * (lamSL - lamSS) * (t r - 1 / 2) : ℝ) : ℂ)) k :=
    rfl
  rw [ljDisorderMeasure_def, heq]
  have hcov := latticeDFT_centered_covariance (d := d) L (X := fun x ↦ x - 1 / 2)
    (measurable_id.sub measurable_const)
    (integrable_bernoulliMeasure _ _ _ _) (integrable_bernoulliMeasure _ _ _ _)
    bernoulli_centered_mean_zero bernoulli_centered_second_moment
    (η * (lamSL - lamSS)) k k'
  refine hcov.trans ?_
  split_ifs with h
  · push_cast; ring
  · rfl

/-! ### Local Stress and Pressure Covariances (Eqs. 503, 505, 538, 553) -/

/-- Fourier-space local stress covariance (Eq. 503):
`⟨δσ̃_{αβ}(k) δσ̃_{μν}(k')⟩ = ⟨δã(k) δã(k')⟩ S_{αβ}(k) S_{μν}(k')`. -/
theorem stress_dft_covariance {d L : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : (Fin d → ZMod L) → Matrix (Fin d) (Fin d) ℂ)
    (daDFT : (Fin d → ZMod L) → Ω → ℂ) (k k' : Fin d → ZMod L) (α β μ ν : Fin d) :
    ∫ ω, (S k α β * daDFT k ω) * (S k' μ ν * daDFT k' ω) ∂P =
      (∫ ω, daDFT k ω * daDFT k' ω ∂P) * S k α β * S k' μ ν := by
  have h : (fun ω ↦ (S k α β * daDFT k ω) * (S k' μ ν * daDFT k' ω)) =
      fun ω ↦ (S k α β * S k' μ ν) * (daDFT k ω * daDFT k' ω) := by
    funext ω; ring
  rw [h, integral_const_mul]; ring

/-- Fourier-space local pressure covariance (Eq. 505):
`⟨δP̃(k) δP̃(k')⟩ = (⟨δã(k) δã(k')⟩ / d²) ∑_{α,β} S_{αα}(k) S_{ββ}(k')`. -/
theorem pressure_dft_covariance {d L : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : (Fin d → ZMod L) → Matrix (Fin d) (Fin d) ℂ)
    (daDFT : (Fin d → ZMod L) → Ω → ℂ) (k k' : Fin d → ZMod L) :
    ∫ ω, ((d : ℂ)⁻¹ * ∑ α : Fin d, S k α α * daDFT k ω) *
        ((d : ℂ)⁻¹ * ∑ β : Fin d, S k' β β * daDFT k' ω) ∂P =
      ((∫ ω, daDFT k ω * daDFT k' ω ∂P) / (d : ℂ) ^ 2) *
        ∑ α : Fin d, ∑ β : Fin d, S k α α * S k' β β := by
  let c : ℂ := ((d : ℂ)⁻¹ * (d : ℂ)⁻¹) * ∑ α : Fin d, ∑ β : Fin d, S k α α * S k' β β
  have h : (fun ω ↦ ((d : ℂ)⁻¹ * ∑ α : Fin d, S k α α * daDFT k ω) *
        ((d : ℂ)⁻¹ * ∑ β : Fin d, S k' β β * daDFT k' ω)) =
      fun ω ↦ c * (daDFT k ω * daDFT k' ω) := by
    funext ω; dsimp [c]
    simp_rw [← Finset.sum_mul]
    calc ((d : ℂ)⁻¹ * ((∑ α : Fin d, S k α α) * daDFT k ω)) *
          ((d : ℂ)⁻¹ * ((∑ β : Fin d, S k' β β) * daDFT k' ω))
        = ((d : ℂ)⁻¹ * (d : ℂ)⁻¹) *
            ((∑ α : Fin d, S k α α) * ∑ β : Fin d, S k' β β) *
            (daDFT k ω * daDFT k' ω) := by ring
      _ = ((d : ℂ)⁻¹ * (d : ℂ)⁻¹ * ∑ α : Fin d, ∑ β : Fin d, S k α α * S k' β β) *
            (daDFT k ω * daDFT k' ω) := by
          rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [h, integral_const_mul]; dsimp [c]
  rw [div_eq_mul_inv, sq, mul_inv]; ring

/-- Real-space local stress two-point covariance (Eq. 538) for harmonic disorder (`a₀ = 1/2`). -/
theorem real_space_stress_covariance {d : ℕ} (L : ℕ) [NeZero L] (η : ℝ)
    (S : (Fin d → ZMod L) → Matrix (Fin d) (Fin d) ℂ)
    (r r' : Fin d → ZMod L) (μ ν : Fin d) :
    ∫ ζ, latticeInvDFT L (fun k ↦ S k μ ν * harmonicDisorderDFT L η (1 / 2) k ζ) r *
        latticeInvDFT L (fun k' ↦ S k' μ ν * harmonicDisorderDFT L η (1 / 2) k' ζ) r'
        ∂harmonicDisorderMeasure d L =
      ((η : ℂ) ^ 2 / (48 * ((L ^ d : ℕ) : ℂ))) *
        ∑ k : Fin d → ZMod L, S k μ ν * S (-k) μ ν * star (latticeChar L (r - r') k) := by
  classical
  let P := harmonicDisorderMeasure d L
  let N : ℂ := ((L ^ d : ℕ) : ℂ)
  have hN : N ≠ 0 := by simp [N, NeZero.ne L]
  have hint_prod (k k' : Fin d → ZMod L) :
      Integrable (fun ζ ↦ harmonicDisorderDFT L η (1 / 2) k ζ *
        harmonicDisorderDFT L η (1 / 2) k' ζ) P := by
    have hexp (ζ : (Fin d → ZMod L) → ℝ) :
        harmonicDisorderDFT L η (1 / 2) k ζ * harmonicDisorderDFT L η (1 / 2) k' ζ =
          ∑ r₁, ∑ r₂,
            (latticeChar L r₁ k * latticeChar L r₂ k' * ((η * (1 / 2) : ℝ) : ℂ) ^ 2) *
              ((ζ r₁ * ζ r₂ : ℝ) : ℂ) := by
      simp only [harmonicDisorderDFT_def, harmonicDisorderField_def, latticeDFT_def]
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
      push_cast; ring
    simp_rw [hexp]
    exact integrable_finsetSum _ fun r₁ _ ↦ integrable_finsetSum _ fun r₂ _ ↦
      (integrable_pi_centered_mul measurable_id integrable_uniform_id
        integrable_uniform_sq r₁ r₂).const_mul _
  have hint (k k' : Fin d → ZMod L) :
      Integrable (fun ζ ↦
        (N⁻¹ * N⁻¹ * star (latticeChar L r k) * star (latticeChar L r' k') * S k μ ν * S k' μ ν) *
          (harmonicDisorderDFT L η (1 / 2) k ζ * harmonicDisorderDFT L η (1 / 2) k' ζ)) P :=
    (hint_prod k k').const_mul _
  have hexp (ζ : (Fin d → ZMod L) → ℝ) :
      latticeInvDFT L (fun k ↦ S k μ ν * harmonicDisorderDFT L η (1 / 2) k ζ) r *
        latticeInvDFT L (fun k' ↦ S k' μ ν * harmonicDisorderDFT L η (1 / 2) k' ζ) r' =
        ∑ k, ∑ k',
          (N⁻¹ * N⁻¹ * star (latticeChar L r k) * star (latticeChar L r' k') *
              S k μ ν * S k' μ ν) *
            (harmonicDisorderDFT L η (1 / 2) k ζ * harmonicDisorderDFT L η (1 / 2) k' ζ) := by
    simp only [latticeInvDFT_def]
    rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
    dsimp [N]; ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun k' _ ↦ hint k k']
  have hinner (k : Fin d → ZMod L) :
      ∫ ζ, ∑ k', (N⁻¹ * N⁻¹ * star (latticeChar L r k) * star (latticeChar L r' k') *
          S k μ ν * S k' μ ν) *
          (harmonicDisorderDFT L η (1 / 2) k ζ * harmonicDisorderDFT L η (1 / 2) k' ζ) ∂P =
        ∑ k', (N⁻¹ * N⁻¹ * star (latticeChar L r k) * star (latticeChar L r' k') *
            S k μ ν * S k' μ ν) *
          (if k + k' = 0 then N * (η : ℂ) ^ 2 / 48 else 0) := by
    rw [integral_finsetSum _ fun k' _ ↦ hint k k']
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [integral_const_mul, harmonic_disorder_dft_covariance_half]
  simp_rw [hinner]
  have hphase (k : Fin d → ZMod L) :
      star (latticeChar L r k) * star (latticeChar L r' (-k)) =
        star (latticeChar L (r - r') k) := by
    rw [star_latticeChar, star_latticeChar, star_latticeChar, neg_neg]
    simp only [latticeChar_def, Pi.sub_apply, Pi.neg_apply, sub_mul, mul_neg]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← AddChar.map_add_eq_mul]; ring_nf
  have hcollapse (k : Fin d → ZMod L) :
      ∑ k' : Fin d → ZMod L, (N⁻¹ * N⁻¹ * star (latticeChar L r k) * star (latticeChar L r' k') *
          S k μ ν * S k' μ ν) * (if k + k' = 0 then N * (η : ℂ) ^ 2 / 48 else 0) =
        ((η : ℂ) ^ 2 / (48 * N)) * (S k μ ν * S (-k) μ ν * star (latticeChar L (r - r') k)) := by
    rw [Finset.sum_eq_single (-k)]
    · calc N⁻¹ * N⁻¹ * star (latticeChar L r k) * star (latticeChar L r' (-k)) *
              S k μ ν * S (-k) μ ν * (if k + -k = 0 then N * (η : ℂ) ^ 2 / 48 else 0)
          = (N⁻¹ * N) * ((η : ℂ) ^ 2 / (48 * N)) *
              (S k μ ν * S (-k) μ ν *
                (star (latticeChar L r k) * star (latticeChar L r' (-k)))) := by
            simp [add_neg_cancel]; field_simp [hN]
        _ = ((η : ℂ) ^ 2 / (48 * N)) *
              (S k μ ν * S (-k) μ ν * star (latticeChar L (r - r') k)) := by
            rw [inv_mul_cancel₀ hN, one_mul, hphase]
    · intro k' _ hk'
      have hne : k + k' ≠ 0 := fun h ↦ hk' (eq_neg_of_add_eq_zero_right h)
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ (-k)))
  simp_rw [hcollapse, ← Finset.mul_sum]
  rfl

/-- Repaired single-site local stress variance (Eq. 553 with `αβ` corrected to `μν`):
`⟨δσ_{μν}(r)²⟩ = (η² / (48 N)) ∑_k S_{μν}(k) S_{μν}(-k)`. -/
theorem local_stress_variance {d : ℕ} (L : ℕ) [NeZero L] (η : ℝ)
    (S : (Fin d → ZMod L) → Matrix (Fin d) (Fin d) ℂ)
    (r : Fin d → ZMod L) (μ ν : Fin d) :
    ∫ ζ, (latticeInvDFT L (fun k ↦ S k μ ν * harmonicDisorderDFT L η (1 / 2) k ζ) r) ^ 2
        ∂harmonicDisorderMeasure d L =
      ((η : ℂ) ^ 2 / (48 * ((L ^ d : ℕ) : ℂ))) *
        ∑ k : Fin d → ZMod L, S k μ ν * S (-k) μ ν := by
  have h := real_space_stress_covariance L η S r r μ ν
  simpa only [sq, sub_self, latticeChar_zero_left, star_one, mul_one] using h

/-- Counterexample refuting the index typo `S_{αβ}(k) S_{μν}(-k)` in Eq. (553). -/
theorem errata_local_stress_variance_index_mismatch :
    let S : (Fin 2 → ZMod 1) → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ !![1, 0; 0, 2]
    ∫ ζ, (latticeInvDFT 1 (fun k ↦ S k 1 1 * harmonicDisorderDFT 1 1 (1 / 2) k ζ) 0) ^ 2
        ∂harmonicDisorderMeasure 2 1 ≠
      ((1 : ℂ) ^ 2 / (48 * ((1 ^ 2 : ℕ) : ℂ))) *
        ∑ k : Fin 2 → ZMod 1, S k 0 0 * S (-k) 1 1 := by
  intro S
  rw [local_stress_variance, Fintype.sum_unique, Fintype.sum_unique]
  norm_num [S]

private lemma integrable_localStressChangeTerm {d M : ℕ}
    (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (f0 : Fin M → Fin d → ℝ) (C : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (Ca : Fin M → Fin d → ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (dr : Ω → Fin M → Fin d → ℝ) (da : Ω → Fin M → ℝ)
    (hdr_int : ∀ j ν, Integrable (fun ω ↦ dr ω j ν) P)
    (hda_int : ∀ j, Integrable (fun ω ↦ da ω j) P) (j : Fin M) (α β : Fin d) :
    Integrable (fun ω ↦ Δ j α * (∑ ν : Fin d, C j β ν * dr ω j ν) +
      Δ j α * Ca j β * da ω j + dr ω j α * f0 j β) P := by
  have h1 : Integrable (fun ω ↦ Δ j α * ∑ ν : Fin d, C j β ν * dr ω j ν) P :=
    (integrable_finsetSum _ fun ν _ ↦ (hdr_int j ν).const_mul (C j β ν)).const_mul (Δ j α)
  have h2 : Integrable (fun ω ↦ Δ j α * Ca j β * da ω j) P :=
    (hda_int j).const_mul (Δ j α * Ca j β)
  have h3 : Integrable (fun ω ↦ dr ω j α * f0 j β) P := by
    simpa only [mul_comm] using (hdr_int j α).const_mul (f0 j β)
  exact (h1.add h2).add h3

private lemma integrable_localStressChange {d M : ℕ}
    (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (f0 : Fin M → Fin d → ℝ) (C : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (Ca : Fin M → Fin d → ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (dr : Ω → Fin M → Fin d → ℝ) (da : Ω → Fin M → ℝ)
    (hdr_int : ∀ j ν, Integrable (fun ω ↦ dr ω j ν) P)
    (hda_int : ∀ j, Integrable (fun ω ↦ da ω j) P) (α β : Fin d) :
    Integrable (fun ω ↦ localStressChange Δ f0 C Ca (dr ω) (da ω) α β) P := by
  simp_rw [localStressChange_apply]
  exact integrable_finsetSum _ fun j _ ↦
    integrable_localStressChangeTerm Δ f0 C Ca P dr da hdr_int hda_int j α β

/-- Zero mean of the linearized local stress change `δσ_{αβ}` under zero-mean displacement and
interaction-length perturbations (Section 4, line 206). -/
theorem expected_localStressChange_zero {d M : ℕ}
    (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (f0 : Fin M → Fin d → ℝ) (C : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (Ca : Fin M → Fin d → ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (dr : Ω → Fin M → Fin d → ℝ) (da : Ω → Fin M → ℝ)
    (hdr_int : ∀ j ν, Integrable (fun ω ↦ dr ω j ν) P)
    (hda_int : ∀ j, Integrable (fun ω ↦ da ω j) P)
    (hdr_zero : ∀ j ν, ∫ ω, dr ω j ν ∂P = 0)
    (hda_zero : ∀ j, ∫ ω, da ω j ∂P = 0) (α β : Fin d) :
    ∫ ω, localStressChange Δ f0 C Ca (dr ω) (da ω) α β ∂P = 0 := by
  simp_rw [localStressChange_apply]
  rw [integral_finsetSum _ fun j _ ↦
    integrable_localStressChangeTerm Δ f0 C Ca P dr da hdr_int hda_int j α β]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h1 : Integrable (fun ω ↦ Δ j α * ∑ ν : Fin d, C j β ν * dr ω j ν) P :=
    (integrable_finsetSum _ fun ν _ ↦ (hdr_int j ν).const_mul (C j β ν)).const_mul (Δ j α)
  have h2 : Integrable (fun ω ↦ Δ j α * Ca j β * da ω j) P :=
    (hda_int j).const_mul (Δ j α * Ca j β)
  have h3 : Integrable (fun ω ↦ dr ω j α * f0 j β) P := by
    simpa only [mul_comm] using (hdr_int j α).const_mul (f0 j β)
  have h3_int : ∫ ω, dr ω j α * f0 j β ∂P = 0 := by
    have hcomm : (fun ω ↦ dr ω j α * f0 j β) = fun ω ↦ f0 j β * dr ω j α :=
      funext fun ω ↦ mul_comm _ _
    rw [hcomm, integral_const_mul, hdr_zero, mul_zero]
  have h1_int : ∫ ω, Δ j α * ∑ ν : Fin d, C j β ν * dr ω j ν ∂P = 0 := by
    rw [integral_const_mul, integral_finsetSum _ fun ν _ ↦ (hdr_int j ν).const_mul (C j β ν)]
    simp_rw [integral_const_mul, hdr_zero, mul_zero, Finset.sum_const_zero, mul_zero]
  rw [integral_add (f := fun ω ↦ Δ j α * (∑ ν : Fin d, C j β ν * dr ω j ν) +
        Δ j α * Ca j β * da ω j) (g := fun ω ↦ dr ω j α * f0 j β) (h1.add h2) h3,
    integral_add (f := fun ω ↦ Δ j α * ∑ ν : Fin d, C j β ν * dr ω j ν)
      (g := fun ω ↦ Δ j α * Ca j β * da ω j) h1 h2,
    h1_int, integral_const_mul, hda_zero, mul_zero, add_zero, h3_int, add_zero]

/-- Vanishing of the expected linearized global virial stress perturbation `⟨δΣ_{αβ}^{(0)}⟩ = 0`
and its isotropic pressure trace `⟨δP^{(0)}⟩ = d⁻¹ ∑_μ ⟨δΣ_{μμ}^{(0)}⟩ = 0` under zero-mean
disorder (Section 4, Eq. 203, line 206). -/
theorem expected_virialStress_linear_change_zero {d N M : ℕ}
    (V : ℝ) (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (f0 : Fin M → Fin d → ℝ) (C : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (Ca : Fin M → Fin d → ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (dr : Ω → Fin N → Fin M → Fin d → ℝ) (da : Ω → Fin N → Fin M → ℝ)
    (hdr_int : ∀ i j ν, Integrable (fun ω ↦ dr ω i j ν) P)
    (hda_int : ∀ i j, Integrable (fun ω ↦ da ω i j) P)
    (hdr_zero : ∀ i j ν, ∫ ω, dr ω i j ν ∂P = 0)
    (hda_zero : ∀ i j, ∫ ω, da ω i j ∂P = 0) :
    (∀ α β : Fin d,
      ∫ ω, (2 * V)⁻¹ * ∑ i : Fin N, ∑ j : Fin M,
        (Δ j α * ((∑ ν : Fin d, C j β ν * dr ω i j ν) + Ca j β * da ω i j) +
          dr ω i j α * f0 j β) ∂P = 0) ∧
    (∫ ω, (d : ℝ)⁻¹ * ∑ μ : Fin d, (2 * V)⁻¹ * ∑ i : Fin N, ∑ j : Fin M,
        (Δ j μ * ((∑ ν : Fin d, C j μ ν * dr ω i j ν) + Ca j μ * da ω i j) +
          dr ω i j μ * f0 j μ) ∂P = 0) := by
  have hinner (ω : Ω) (i : Fin N) (α β : Fin d) :
      (∑ j : Fin M, (Δ j α * ((∑ ν : Fin d, C j β ν * dr ω i j ν) + Ca j β * da ω i j) +
        dr ω i j α * f0 j β)) =
      localStressChange Δ f0 C Ca (dr ω i) (da ω i) α β := by
    rw [localStressChange_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsite_int (i : Fin N) (α β : Fin d) :
      Integrable (fun ω ↦ localStressChange Δ f0 C Ca (dr ω i) (da ω i) α β) P :=
    integrable_localStressChange Δ f0 C Ca P (fun ω ↦ dr ω i) (fun ω ↦ da ω i)
      (fun j ν ↦ hdr_int i j ν) (fun j ↦ hda_int i j) α β
  have hcomp_int (α β : Fin d) :
      Integrable (fun ω ↦ (2 * V)⁻¹ * ∑ i : Fin N,
        localStressChange Δ f0 C Ca (dr ω i) (da ω i) α β) P :=
    (integrable_finsetSum _ fun i _ ↦ hsite_int i α β).const_mul (2 * V)⁻¹
  have hcomp (α β : Fin d) :
      ∫ ω, (2 * V)⁻¹ * ∑ i : Fin N, ∑ j : Fin M,
        (Δ j α * ((∑ ν : Fin d, C j β ν * dr ω i j ν) + Ca j β * da ω i j) +
          dr ω i j α * f0 j β) ∂P = 0 := by
    simp_rw [hinner]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hsite_int i α β]
    have hzero (i : Fin N) :
        ∫ ω, localStressChange Δ f0 C Ca (dr ω i) (da ω i) α β ∂P = 0 :=
      expected_localStressChange_zero Δ f0 C Ca P (fun ω ↦ dr ω i) (fun ω ↦ da ω i)
        (fun j ν ↦ hdr_int i j ν) (fun j ↦ hda_int i j)
        (fun j ν ↦ hdr_zero i j ν) (fun j ↦ hda_zero i j) α β
    simp_rw [hzero, Finset.sum_const_zero, mul_zero]
  refine ⟨hcomp, ?_⟩
  simp_rw [hinner]
  rw [integral_const_mul, integral_finsetSum _ fun μ _ ↦ hcomp_int μ μ]
  have hdiag (μ : Fin d) :
      ∫ ω, (2 * V)⁻¹ * ∑ i : Fin N,
        localStressChange Δ f0 C Ca (dr ω i) (da ω i) μ μ ∂P = 0 := by
    simpa only [hinner] using hcomp μ μ
  simp_rw [hdiag, Finset.sum_const_zero, mul_zero]

/-! ### Joint Fourier Stress Distribution and Rank-1 Errata Repair (Section 8) -/

/-- Single-component variance `v = N η² / 96` of `δã(k)` in Section 8. -/
noncomputable def stressFourierVar (N : ℕ) (η : ℝ) : ℝ≥0 :=
  ⟨(N : ℝ) * η ^ 2 / 96, by positivity⟩

/-- Definitional expansion of `stressFourierVar`. -/
theorem stressFourierVar_def (N : ℕ) (η : ℝ) :
    (stressFourierVar N η : ℝ) = (N : ℝ) * η ^ 2 / 96 := by rfl

/-- Rank-1 covariance outer-product matrix `Ŝ_{mn} = S_m S_n` (Eqs. 917–920). -/
def stressOuterMatrix (S : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun m n ↦ S m * S n

/-- Definitional expansion of `stressOuterMatrix`. -/
theorem stressOuterMatrix_def (S : Fin 3 → ℝ) :
    stressOuterMatrix S = Matrix.of fun m n ↦ S m * S n := by rfl

@[simp]
theorem stressOuterMatrix_apply (S : Fin 3 → ℝ) (m n : Fin 3) :
    stressOuterMatrix S m n = S m * S n := by
  rw [stressOuterMatrix_def]; rfl

/-- Joint pushforward distribution of `(δσ̃^R, δσ̃^I) = (X • S, Y • S)` in `ℝ³ × ℝ³`. -/
noncomputable def stressFourierLaw (N : ℕ) (η : ℝ) (S : Fin 3 → ℝ) :
    Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  ((gaussianReal 0 (stressFourierVar N η)).prod
    (gaussianReal 0 (stressFourierVar N η))).map (fun p : ℝ × ℝ ↦ (p.1 • S, p.2 • S))

/-- Definitional expansion of `stressFourierLaw`. -/
theorem stressFourierLaw_def (N : ℕ) (η : ℝ) (S : Fin 3 → ℝ) :
    stressFourierLaw N η S =
      ((gaussianReal 0 (stressFourierVar N η)).prod
        (gaussianReal 0 (stressFourierVar N η))).map (fun p : ℝ × ℝ ↦ (p.1 • S, p.2 • S)) := by
  rfl

instance isProbabilityMeasure_stressFourierLaw (N : ℕ) (η : ℝ) (S : Fin 3 → ℝ) :
    IsProbabilityMeasure (stressFourierLaw N η S) := by
  rw [stressFourierLaw_def]; infer_instance

private lemma dotProduct_stressOuterMatrix_mulVec (f S : Fin 3 → ℝ) :
    f ⬝ᵥ (stressOuterMatrix S *ᵥ f) = (f ⬝ᵥ S) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, stressOuterMatrix_apply, Fin.sum_univ_three]
  ring

/-- Exact characteristic function (Eqs. 909, 917) over independent Gaussians `(X, Y)`:
`∫ exp(i (⟨f, x • S⟩ + ⟨g, y • S⟩)) = exp(-(N η² / 192)(⟨f, Ŝ f⟩ + ⟨g, Ŝ g⟩))`. -/
theorem stress_fourier_charFun (N : ℕ) (η : ℝ) (S f g : Fin 3 → ℝ) :
    ∫ p : ℝ × ℝ,
        Complex.exp (Complex.I * (((f ⬝ᵥ (p.1 • S) + g ⬝ᵥ (p.2 • S) : ℝ) : ℂ)))
        ∂((gaussianReal 0 (stressFourierVar N η)).prod
          (gaussianReal 0 (stressFourierVar N η))) =
      Complex.exp (-(((N : ℂ) * (η : ℂ) ^ 2 / 192) *
        (((f ⬝ᵥ (stressOuterMatrix S *ᵥ f) + g ⬝ᵥ (stressOuterMatrix S *ᵥ g) : ℝ) : ℂ)))) := by
  let μ := gaussianReal 0 (stressFourierVar N η)
  let t₁ : ℝ := f ⬝ᵥ S
  let t₂ : ℝ := g ⬝ᵥ S
  have hexp (p : ℝ × ℝ) :
      Complex.exp (Complex.I * (((f ⬝ᵥ (p.1 • S) + g ⬝ᵥ (p.2 • S) : ℝ) : ℂ))) =
        Complex.exp ((t₁ : ℂ) * (p.1 : ℂ) * Complex.I) *
          Complex.exp ((t₂ : ℂ) * (p.2 : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1
    simp only [dotProduct_smul, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
    dsimp [t₁, t₂]; ring
  simp_rw [hexp]
  rw [integral_prod_mul (fun x : ℝ ↦ Complex.exp ((t₁ : ℂ) * (x : ℂ) * Complex.I))
    (fun y : ℝ ↦ Complex.exp ((t₂ : ℂ) * (y : ℂ) * Complex.I))]
  rw [← charFun_apply_real (μ := μ) t₁, ← charFun_apply_real (μ := μ) t₂]
  rw [charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  rw [dotProduct_stressOuterMatrix_mulVec, dotProduct_stressOuterMatrix_mulVec]
  simp only [stressFourierVar_def, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  dsimp [t₁, t₂]; ring

/-- Exact characteristic function of the pushed-forward joint stress distribution
`stressFourierLaw N η S`. -/
theorem stressFourierLaw_charFun (N : ℕ) (η : ℝ) (S f g : Fin 3 → ℝ) :
    ∫ q : (Fin 3 → ℝ) × (Fin 3 → ℝ),
        Complex.exp (Complex.I * (((f ⬝ᵥ q.1 + g ⬝ᵥ q.2 : ℝ) : ℂ)))
        ∂stressFourierLaw N η S =
      Complex.exp (-(((N : ℂ) * (η : ℂ) ^ 2 / 192) *
        (((f ⬝ᵥ (stressOuterMatrix S *ᵥ f) + g ⬝ᵥ (stressOuterMatrix S *ᵥ g) : ℝ) : ℂ)))) := by
  rw [stressFourierLaw_def, integral_map (by fun_prop) (by fun_prop)]
  exact stress_fourier_charFun N η S f g

/-- Erratum (Eq. 925): the rank-1 outer product `Ŝ` is identically singular (`det Ŝ = 0`),
so `Ŝ⁻¹` does not exist for any `S : Fin 3 → ℝ`. -/
theorem errata_stress_cov_matrix_singular (S : Fin 3 → ℝ) :
    (stressOuterMatrix S).det = 0 := by
  rw [Matrix.det_fin_three]; simp only [stressOuterMatrix_apply]; ring

/-- Corollary: `stressOuterMatrix S` is never invertible in `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem errata_stress_cov_matrix_not_isUnit (S : Fin 3 → ℝ) :
    ¬ IsUnit (stressOuterMatrix S) := by
  intro hu
  have hdet : IsUnit (stressOuterMatrix S).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [errata_stress_cov_matrix_singular] at hdet
  exact not_isUnit_zero hdet

/-- Explicit matrix written in Eqs. (936)–(940) of the source paper, with permuted column 3. -/
def paperTypoStressCovMatrix (S : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![S 0 * S 0, S 0 * S 1, S 1 * S 2;
     S 1 * S 0, S 1 * S 1, S 2 * S 2;
     S 2 * S 0, S 2 * S 1, S 0 * S 2]

/-- Definitional expansion of `paperTypoStressCovMatrix`. -/
theorem paperTypoStressCovMatrix_def (S : Fin 3 → ℝ) :
    paperTypoStressCovMatrix S =
      !![S 0 * S 0, S 0 * S 1, S 1 * S 2;
         S 1 * S 0, S 1 * S 1, S 2 * S 2;
         S 2 * S 0, S 2 * S 1, S 0 * S 2] := by rfl

/-- Erratum (Eqs. 936–940): at `(S₀, S₁, S₂) = (1, 2, 3)`, the paper's explicit matrix differs
from `stressOuterMatrix S` in column 3, and remains singular (`det = 0`) for every `S`. -/
theorem errata_stress_cov_matrix_col3_mismatch :
    let S : Fin 3 → ℝ := ![1, 2, 3]
    paperTypoStressCovMatrix S ≠ stressOuterMatrix S ∧
      ∀ S' : Fin 3 → ℝ, (paperTypoStressCovMatrix S').det = 0 := by
  refine ⟨?_, fun S' ↦ ?_⟩
  · intro h
    have h02 := congrFun (congrFun h 0) 2
    norm_num [paperTypoStressCovMatrix_def, stressOuterMatrix_apply] at h02
  · rw [paperTypoStressCovMatrix_def, Matrix.det_fin_three]
    simp; ring

/-- Moore–Penrose pseudoinverse `Ŝ⁺ = ‖S‖⁻⁴ · Ŝ` of the rank-1 outer product `Ŝ = S Sᵀ`. -/
noncomputable def stressCovPinv (S : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((S ⬝ᵥ S) ^ 2)⁻¹ • stressOuterMatrix S

/-- Definitional expansion of `stressCovPinv`. -/
theorem stressCovPinv_def (S : Fin 3 → ℝ) :
    stressCovPinv S = ((S ⬝ᵥ S) ^ 2)⁻¹ • stressOuterMatrix S := by rfl

@[simp]
theorem stressCovPinv_apply (S : Fin 3 → ℝ) (m n : Fin 3) :
    stressCovPinv S m n = ((S ⬝ᵥ S) ^ 2)⁻¹ * (S m * S n) := by
  rw [stressCovPinv_def]; simp [smul_eq_mul]

private lemma stressOuterMatrix_mul_self (S : Fin 3 → ℝ) :
    stressOuterMatrix S * stressOuterMatrix S = (S ⬝ᵥ S) • stressOuterMatrix S := by
  ext m n
  simp only [Matrix.mul_apply, Matrix.smul_apply, stressOuterMatrix_apply, dotProduct,
    Fin.sum_univ_three, smul_eq_mul]
  ring

private lemma dotProduct_self_ne_zero {S : Fin 3 → ℝ} (hS : S ≠ 0) : S ⬝ᵥ S ≠ 0 := by
  intro h0
  apply hS; ext i
  have hsq : ∑ j : Fin 3, S j ^ 2 = 0 := by simpa only [dotProduct, sq] using h0
  exact sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (S j))).mp
    hsq i (Finset.mem_univ i)

/-- All four Moore–Penrose pseudoinverse identities hold for `stressCovPinv S` and
`stressOuterMatrix S`. -/
theorem stressCovPinv_moore_penrose (S : Fin 3 → ℝ) :
    stressOuterMatrix S * stressCovPinv S * stressOuterMatrix S = stressOuterMatrix S ∧
      stressCovPinv S * stressOuterMatrix S * stressCovPinv S = stressCovPinv S ∧
      (stressOuterMatrix S * stressCovPinv S)ᵀ = stressOuterMatrix S * stressCovPinv S ∧
      (stressCovPinv S * stressOuterMatrix S)ᵀ = stressCovPinv S * stressOuterMatrix S := by
  by_cases hS : S = 0
  · subst hS
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext m n <;> simp [stressCovPinv_def, stressOuterMatrix_def]
  · have hdot := dotProduct_self_ne_zero hS
    have hmul : stressOuterMatrix S * stressCovPinv S = (S ⬝ᵥ S)⁻¹ • stressOuterMatrix S := by
      rw [stressCovPinv_def, Matrix.mul_smul, stressOuterMatrix_mul_self, smul_smul]
      congr 1; field_simp [hdot]
    have hmul' : stressCovPinv S * stressOuterMatrix S = (S ⬝ᵥ S)⁻¹ • stressOuterMatrix S := by
      rw [stressCovPinv_def, Matrix.smul_mul, stressOuterMatrix_mul_self, smul_smul]
      congr 1; field_simp [hdot]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmul, Matrix.smul_mul, stressOuterMatrix_mul_self, smul_smul, inv_mul_cancel₀ hdot,
        one_smul]
    · rw [hmul', stressCovPinv_def, Matrix.smul_mul, Matrix.mul_smul,
        stressOuterMatrix_mul_self]
      simp_rw [smul_smul]
      exact congrArg (· • stressOuterMatrix S) (by field_simp [hdot])
    · rw [hmul]; ext m n; simp [mul_comm]
    · rw [hmul']; ext m n; simp [mul_comm]

/-- Sharp repair of Eq. (925):
1. `stressFourierLaw N η S` assigns measure `0` outside the 1D line `span ℝ {S} × span ℝ {S}`.
2. For `S ≠ 0`, pushing forward along `w ↦ (w ⬝ᵥ S) / (S ⬝ᵥ S)` recovers
   `gaussianReal 0 v × gaussianReal 0 v`.
3. For `S ≠ 0`, `(t • S) ⬝ᵥ (stressCovPinv S *ᵥ (t • S)) = t ^ 2`, giving the 1D Gaussian
   quadratic form `-t² / (2 v)` in place of the ill-posed `Ŝ⁻¹` exponent. -/
theorem sharp_stress_distribution_pushforward (N : ℕ) (η : ℝ) (S : Fin 3 → ℝ) :
    let line : Set (Fin 3 → ℝ) := (Submodule.span ℝ ({S} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ))
    stressFourierLaw N η S ((line ×ˢ line)ᶜ) = 0 ∧
      (S ≠ 0 →
        (stressFourierLaw N η S).map
            (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
              ((q.1 ⬝ᵥ S) / (S ⬝ᵥ S), (q.2 ⬝ᵥ S) / (S ⬝ᵥ S))) =
          (gaussianReal 0 (stressFourierVar N η)).prod
            (gaussianReal 0 (stressFourierVar N η))) ∧
      (S ≠ 0 → ∀ t : ℝ, (t • S) ⬝ᵥ (stressCovPinv S *ᵥ (t • S)) = t ^ 2) := by
  intro line
  have hline_closed : IsClosed line :=
    Submodule.isClosed_of_finiteDimensional (Submodule.span ℝ ({S} : Set (Fin 3 → ℝ)))
  have hline_meas : MeasurableSet (line ×ˢ line) :=
    hline_closed.measurableSet.prod hline_closed.measurableSet
  refine ⟨?_, ?_, ?_⟩
  · rw [stressFourierLaw_def, Measure.map_apply (by fun_prop) hline_meas.compl]
    have hpre : (fun p : ℝ × ℝ ↦ (p.1 • S, p.2 • S)) ⁻¹' (line ×ˢ line)ᶜ = ∅ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_prod, Set.mem_empty_iff_false,
        iff_false, not_not]
      exact ⟨Submodule.smul_mem _ p.1 (Submodule.subset_span rfl),
        Submodule.smul_mem _ p.2 (Submodule.subset_span rfl)⟩
    rw [hpre, measure_empty]
  · intro hS
    have hdot := dotProduct_self_ne_zero hS
    let coord : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ × ℝ :=
      fun q ↦ ((q.1 ⬝ᵥ S) / (S ⬝ᵥ S), (q.2 ⬝ᵥ S) / (S ⬝ᵥ S))
    have hcoord_meas : Measurable coord := by
      simp only [coord, dotProduct, Fin.sum_univ_three]
      fun_prop
    rw [stressFourierLaw_def, Measure.map_map hcoord_meas (by fun_prop)]
    have hid : coord ∘ (fun p : ℝ × ℝ ↦ (p.1 • S, p.2 • S)) = id := by
      funext p; ext <;> simp [coord, smul_eq_mul, mul_div_cancel_right₀ _ hdot]
    rw [hid, Measure.map_id]
  · intro hS t
    have hdot := dotProduct_self_ne_zero hS
    rw [stressCovPinv_def, Matrix.smul_mulVec, dotProduct_smul,
      dotProduct_stressOuterMatrix_mulVec]
    simp only [smul_eq_mul, smul_dotProduct]
    field_simp [hdot]

/-! ### Hammer Equal-Area Projection (Appendix C, Eqs. 1251–1254) -/

/-- Denominator `D(θ, φ) = 1 + cos(θ - π/2) cos(φ/2)` inside the Hammer square root. -/
noncomputable def hammerDenom (θ φ : ℝ) : ℝ :=
  1 + Real.cos (θ - Real.pi / 2) * Real.cos (φ / 2)

/-- Definitional expansion of `hammerDenom`. -/
theorem hammerDenom_def (θ φ : ℝ) :
    hammerDenom θ φ = 1 + Real.cos (θ - Real.pi / 2) * Real.cos (φ / 2) := by rfl

/-- Hammer equal-area spherical projection `(θ, φ) ↦ (H_x, H_y)` (Eqs. 1251–1252). -/
noncomputable def hammerProj (θ φ : ℝ) : ℝ × ℝ :=
  (2 * Real.sqrt 2 * Real.cos (θ - Real.pi / 2) * Real.sin (φ / 2) /
      Real.sqrt (hammerDenom θ φ),
    Real.sqrt 2 * Real.sin (θ - Real.pi / 2) / Real.sqrt (hammerDenom θ φ))

/-- Definitional expansion of `hammerProj`. -/
theorem hammerProj_def (θ φ : ℝ) :
    hammerProj θ φ =
      (2 * Real.sqrt 2 * Real.cos (θ - Real.pi / 2) * Real.sin (φ / 2) /
          Real.sqrt (hammerDenom θ φ),
        Real.sqrt 2 * Real.sin (θ - Real.pi / 2) / Real.sqrt (hammerDenom θ φ)) := by rfl

private lemma cos_sub_pi_div_two_eq (θ : ℝ) : Real.cos (θ - Real.pi / 2) = Real.sin θ := by
  rw [← Real.cos_neg, neg_sub, Real.cos_pi_div_two_sub]

private lemma sin_sub_pi_div_two_eq (θ : ℝ) : Real.sin (θ - Real.pi / 2) = -Real.cos θ := by
  rw [← neg_neg (θ - Real.pi / 2), Real.sin_neg, neg_sub, Real.sin_pi_div_two_sub]

/-- On `[0, π] × [-π, π]`, the Hammer denominator satisfies `1 ≤ hammerDenom θ φ`. -/
theorem hammerDenom_ge_one {θ φ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hφ : φ ∈ Set.Icc (-Real.pi) Real.pi) : 1 ≤ hammerDenom θ φ := by
  rw [hammerDenom_def, cos_sub_pi_div_two_eq]
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hcos : 0 ≤ Real.cos (φ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  linarith [mul_nonneg hsin hcos]

/-- Image of `[0, π] × [-π, π]` under `hammerProj` lies in the Hammer ellipse
`(H_x / (2 √2))² + (H_y / √2)² = 1 - sin θ cos(φ/2) ≤ 1`. -/
theorem hammerProj_in_ellipse {θ φ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hφ : φ ∈ Set.Icc (-Real.pi) Real.pi) :
    ((hammerProj θ φ).1 / (2 * Real.sqrt 2)) ^ 2 + ((hammerProj θ φ).2 / Real.sqrt 2) ^ 2 =
        1 - Real.sin θ * Real.cos (φ / 2) ∧
      0 ≤ ((hammerProj θ φ).1 / (2 * Real.sqrt 2)) ^ 2 +
        ((hammerProj θ φ).2 / Real.sqrt 2) ^ 2 ∧
      ((hammerProj θ φ).1 / (2 * Real.sqrt 2)) ^ 2 +
        ((hammerProj θ φ).2 / Real.sqrt 2) ^ 2 ≤ 1 := by
  have hD_ge : 1 ≤ hammerDenom θ φ := hammerDenom_ge_one hθ hφ
  have hD_pos : 0 < hammerDenom θ φ := lt_of_lt_of_le one_pos hD_ge
  have hsqrt_ne : Real.sqrt (hammerDenom θ φ) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have heq :
      ((hammerProj θ φ).1 / (2 * Real.sqrt 2)) ^ 2 + ((hammerProj θ φ).2 / Real.sqrt 2) ^ 2 =
        1 - Real.sin θ * Real.cos (φ / 2) := by
    rw [hammerProj_def]; dsimp only
    have h1 : 2 * Real.sqrt 2 * Real.cos (θ - Real.pi / 2) * Real.sin (φ / 2) /
          Real.sqrt (hammerDenom θ φ) / (2 * Real.sqrt 2) =
        Real.sin θ * Real.sin (φ / 2) / Real.sqrt (hammerDenom θ φ) := by
      rw [cos_sub_pi_div_two_eq]; field_simp [hsqrt2_ne, hsqrt_ne]
    have h2 : Real.sqrt 2 * Real.sin (θ - Real.pi / 2) / Real.sqrt (hammerDenom θ φ) /
          Real.sqrt 2 =
        -Real.cos θ / Real.sqrt (hammerDenom θ φ) := by
      rw [sin_sub_pi_div_two_eq]; field_simp [hsqrt2_ne, hsqrt_ne]
    rw [h1, h2, div_pow, div_pow, Real.sq_sqrt hD_pos.le, ← add_div]
    have hnum : (Real.sin θ * Real.sin (φ / 2)) ^ 2 + (-Real.cos θ) ^ 2 =
        (1 - Real.sin θ * Real.cos (φ / 2)) * (1 + Real.sin θ * Real.cos (φ / 2)) := by
      nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq (φ / 2)]
    rw [hnum, hammerDenom_def, cos_sub_pi_div_two_eq]
    exact mul_div_cancel_right₀ _
      (by simpa [hammerDenom_def, cos_sub_pi_div_two_eq] using hD_pos.ne')
  refine ⟨heq, by positivity, ?_⟩
  rw [heq]
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hcos : 0 ≤ Real.cos (φ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  linarith [mul_nonneg hsin hcos]

/-- `hammerProj` is injective on the open angular domain `(0, π) × (-π, π)`. -/
theorem hammerProj_injOn :
    Set.InjOn (fun p : ℝ × ℝ ↦ hammerProj p.1 p.2)
      (Set.Ioo 0 Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
  rintro ⟨θ₁, φ₁⟩ ⟨hθ₁, hφ₁⟩ ⟨θ₂, φ₂⟩ ⟨hθ₂, hφ₂⟩ heq
  change hammerProj θ₁ φ₁ = hammerProj θ₂ φ₂ at heq
  have h1 := (hammerProj_in_ellipse ⟨hθ₁.1.le, hθ₁.2.le⟩ ⟨hφ₁.1.le, hφ₁.2.le⟩).1
  have h2 := (hammerProj_in_ellipse ⟨hθ₂.1.le, hθ₂.2.le⟩ ⟨hφ₂.1.le, hφ₂.2.le⟩).1
  have hD_eq : hammerDenom θ₁ φ₁ = hammerDenom θ₂ φ₂ := by
    rw [hammerDenom_def, hammerDenom_def, cos_sub_pi_div_two_eq, cos_sub_pi_div_two_eq]
    have hsub : 1 - Real.sin θ₁ * Real.cos (φ₁ / 2) = 1 - Real.sin θ₂ * Real.cos (φ₂ / 2) := by
      rw [← h1, ← h2, heq]
    linarith
  have hD₁_pos : 0 < hammerDenom θ₁ φ₁ :=
    lt_of_lt_of_le one_pos (hammerDenom_ge_one ⟨hθ₁.1.le, hθ₁.2.le⟩ ⟨hφ₁.1.le, hφ₁.2.le⟩)
  have hsqrt_ne : Real.sqrt (hammerDenom θ₁ φ₁) ≠ 0 := (Real.sqrt_pos.mpr hD₁_pos).ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hy := congrArg Prod.snd heq
  simp only [hammerProj_def, sin_sub_pi_div_two_eq] at hy
  rw [← hD_eq] at hy
  have hcos_eq : Real.cos θ₁ = Real.cos θ₂ := by
    field_simp [hsqrt_ne] at hy
    linarith [hy]
  have hθ_eq : θ₁ = θ₂ :=
    Real.strictAntiOn_cos.injOn ⟨hθ₁.1.le, hθ₁.2.le⟩ ⟨hθ₂.1.le, hθ₂.2.le⟩ hcos_eq
  subst hθ_eq
  have hsin_pos : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi hθ₁.1 hθ₁.2
  have hx := congrArg Prod.fst heq
  simp only [hammerProj_def, cos_sub_pi_div_two_eq] at hx
  rw [← hD_eq] at hx
  have hsin_half_eq : Real.sin (φ₁ / 2) = Real.sin (φ₂ / 2) := by
    field_simp [hsqrt_ne] at hx
    exact hx
  have hφ_half_eq : φ₁ / 2 = φ₂ / 2 :=
    Real.strictMonoOn_sin.injOn ⟨by linarith [hφ₁.1], by linarith [hφ₁.2]⟩
      ⟨by linarith [hφ₂.1], by linarith [hφ₂.2]⟩ hsin_half_eq
  exact Prod.ext rfl (by linarith)

/-- On `(0, π) × (-π, π)`, `hammerProj` is Fréchet differentiable with Jacobian determinant
`-sin θ` (area-preserving map from `S²`). -/
theorem hammerProj_jacobian_det {θ φ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ hammerProj p.1 p.2) (θ, φ) ∧
      LinearMap.det ((fderiv ℝ (fun p : ℝ × ℝ ↦ hammerProj p.1 p.2) (θ, φ) :
        (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) = -Real.sin θ := by
  let p₀ : ℝ × ℝ := (θ, φ)
  have hθ_sub := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p₀)).sub_const (Real.pi / 2)
  have hφ_half := ((hasDerivAt_id φ).div_const 2).comp_hasFDerivAt p₀
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p₀))
  have hc1 := (Real.hasDerivAt_cos (θ - Real.pi / 2)).comp_hasFDerivAt p₀ hθ_sub
  have hs1 := (Real.hasDerivAt_sin (θ - Real.pi / 2)).comp_hasFDerivAt p₀ hθ_sub
  have hc2 := (Real.hasDerivAt_cos (φ / 2)).comp_hasFDerivAt p₀ hφ_half
  have hs2 := (Real.hasDerivAt_sin (φ / 2)).comp_hasFDerivAt p₀ hφ_half
  have hD_pos : 0 < hammerDenom θ φ :=
    lt_of_lt_of_le one_pos (hammerDenom_ge_one ⟨hθ.1.le, hθ.2.le⟩ ⟨hφ.1.le, hφ.2.le⟩)
  have hD := (hc1.fun_mul hc2).const_add 1
  have hsqrtD := hD.sqrt hD_pos.ne'
  have hsqrt_ne : Real.sqrt (hammerDenom θ φ) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
  have hsqrtInv := (hasDerivAt_inv hsqrt_ne).comp_hasFDerivAt p₀ hsqrtD
  have hnum1 := (hc1.const_mul (2 * Real.sqrt 2)).fun_mul hs2
  have hnum2 := hs1.const_mul (Real.sqrt 2)
  have hfull0 := (hnum1.fun_mul hsqrtInv).prodMk (hnum2.fun_mul hsqrtInv)
  have hfull : HasFDerivAt (fun p : ℝ × ℝ ↦ hammerProj p.1 p.2) _ p₀ :=
    hfull0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
      simp [hammerProj_def, hammerDenom_def, div_eq_mul_inv])
  refine ⟨hfull.differentiableAt, ?_⟩
  rw [hfull.fderiv, LinearMap.det_finTwoProd]
  dsimp only [p₀]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Function.comp_apply, id_eq, hammerDenom_def, smul_eq_mul,
    cos_sub_pi_div_two_eq, sin_sub_pi_div_two_eq]
  have hs1_sq : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hs2_sq : Real.sin (φ / 2) ^ 2 + Real.cos (φ / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (φ / 2)
  have hD_eq : hammerDenom θ φ = 1 + Real.sin θ * Real.cos (φ / 2) := by
    rw [hammerDenom_def, cos_sub_pi_div_two_eq]
  have hD_sq : Real.sqrt (1 + Real.sin θ * Real.cos (φ / 2)) ^ 2 =
      1 + Real.sin θ * Real.cos (φ / 2) := Real.sq_sqrt (hD_eq ▸ hD_pos.le)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hD_eq] at hsqrt_ne
  change _ = -Real.sin θ
  simp only [mul_zero, add_zero, zero_add]
  field_simp [hsqrt_ne]
  have hp4 (x : ℝ) : x ^ 4 = (x ^ 2) ^ 2 := by ring
  have hp6 (x : ℝ) : x ^ 6 = (x ^ 2) ^ 3 := by ring
  have hD_sq' : Real.sqrt (1 + Real.sin θ * Real.cos (φ * (1 / 2))) ^ 2 =
      1 + Real.sin θ * Real.cos (φ * (1 / 2)) := by
    simpa only [← div_eq_mul_one_div] using hD_sq
  have hs2_sq' : Real.sin (φ * (1 / 2)) ^ 2 + Real.cos (φ * (1 / 2)) ^ 2 = 1 := by
    simpa only [← div_eq_mul_one_div] using hs2_sq
  ring_nf
  simp only [hp6, hp4, hD_sq', hsqrt2_sq]
  have hdiff :
      -(2 * Real.sin θ * Real.sin (φ * (1 / 2)) ^ 2 * Real.cos θ ^ 2 *
            (1 + Real.sin θ * Real.cos (φ * (1 / 2))) * 2) -
          2 * Real.sin θ * Real.cos θ ^ 2 * Real.cos (φ * (1 / 2)) ^ 2 *
            (1 + Real.sin θ * Real.cos (φ * (1 / 2))) * 2 -
        2 * Real.sin θ ^ 2 * Real.cos (φ * (1 / 2)) *
            (1 + Real.sin θ * Real.cos (φ * (1 / 2))) ^ 2 * 4 -
      2 * Real.sin θ ^ 3 * Real.sin (φ * (1 / 2)) ^ 2 *
          (1 + Real.sin θ * Real.cos (φ * (1 / 2))) * 2 +
        Real.sin θ * (1 + Real.sin θ * Real.cos (φ * (1 / 2))) ^ 3 * 4 =
        -(4 * Real.sin θ * (1 + Real.sin θ * Real.cos (φ * (1 / 2))) *
          ((Real.sin θ ^ 2 + Real.cos θ ^ 2) *
              (Real.sin (φ * (1 / 2)) ^ 2 + Real.cos (φ * (1 / 2)) ^ 2 - 1) +
            (Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1))) := by ring
  rw [hs1_sq, hs2_sq'] at hdiff
  linarith [hdiff]

end Papers.arxiv_2312_09555

end
