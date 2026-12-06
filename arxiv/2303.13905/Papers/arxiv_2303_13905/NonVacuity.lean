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

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2303_13905.FourierMetric
public import Papers.arxiv_2303_13905.IdealMetrics
public import Papers.arxiv_2303_13905.RenormalizationGroup

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Independence.InfinitePi

/-!
# Concrete Non-Vacuity and Sharpness Benchmarks

Joint non-vacuity and non-degeneracy witnesses for the renormalization-group CLT formalization of
Sébastien Ott, *"A note on the renormalization group approach to the Central Limit Theorem"*
(`arXiv:2303.13905`), tested on the symmetric Rademacher distribution `(1/2) δ_{-1} + (1/2) δ_1`,
the infinite-product i.i.d. Rademacher sequence, and Dirac point masses outside `Q_r`.

## Main declarations

* `Papers.arxiv_2303_13905.rademacherQThree`, `Papers.arxiv_2303_13905.rademacherQTwo`,
  `Papers.arxiv_2303_13905.rademacherQFiveHalves`: concrete non-Gaussian inhabitants of
  `QSpace 3`, `QSpace 2`, and `QSpace (5 / 2)` with strictly positive Fourier distance to
  `stdGaussian`.
* `Papers.arxiv_2303_13905.rademacherProductProb`, `Papers.arxiv_2303_13905.rademacherCoord`:
  explicit i.i.d. Rademacher coordinate sequence on `(ℕ → ℝ, Measure.infinitePi ...)`.
* `Papers.arxiv_2303_13905.renormQThree_rademacher_ne_rademacher`,
  `Papers.arxiv_2303_13905.nonvacuous_lemma_one_one_and_stability`,
  `Papers.arxiv_2303_13905.nonvacuous_contraction_and_clt_rademacher`,
  `Papers.arxiv_2303_13905.nonvacuous_qSpaceTwo_metric_rademacher`: joint satisfiability and
  convergence benchmarks for Sections 1–2.
* `Papers.arxiv_2303_13905.nonvacuous_fourierZetaMetricThree_rademacher`,
  `Papers.arxiv_2303_13905.nonvacuous_fourierZetaMetricFiveHalves_rademacher`: joint non-vacuity
  witnesses for Section 3 `ZetaMetric` instantiations (`fourierZetaMetricThree`,
  `fourierZetaMetricFiveHalves`).
* `Papers.arxiv_2303_13905.no_qSpace_dirac_zero`, `Papers.arxiv_2303_13905.no_qSpace_dirac_one`,
  `Papers.arxiv_2303_13905.fourierEDist_dirac_one_stdGaussian_eq_top`,
  `Papers.arxiv_2303_13905.fourierEDist_dirac_zero_stdGaussian_eq_top`: sharpness checks showing
  that Dirac masses violating either the mean or unit-variance constraint do not inhabit `QSpace r`
  and have `fourierEDist s · stdGaussian = ⊤`.

## Source correspondence

* Section 1.1–1.3: `rademacherQThree`,
  `rademacherProductProb`, `rademacherCoord`, `nonvacuous_lemma_one_one_and_stability`,
  `nonvacuous_contraction_and_clt_rademacher`.
* Section 2 (`Q_2` and `d_2`): `rademacherQTwo`, `nonvacuous_qSpaceTwo_metric_rademacher`.
* Section 3 (`ZetaMetric`):
  `nonvacuous_fourierZetaMetricThree_rademacher`,
  `nonvacuous_fourierZetaMetricFiveHalves_rademacher`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_13905

/-! ### 1. Concrete Non-Gaussian Inhabitants of `QSpace r` -/

/-- The Rademacher distribution `(1 / 2) δ_{-1} + (1 / 2) δ_1` as a concrete inhabitant of
`QSpace 3`. -/
noncomputable def rademacherQThree : QSpace 3 :=
  idealRademacherQSpace 3

/-- The Rademacher distribution `(1 / 2) δ_{-1} + (1 / 2) δ_1` as a concrete inhabitant of
`QSpace 2`. -/
noncomputable def rademacherQTwo : QSpace 2 :=
  idealRademacherQSpace 2

/-- The Rademacher distribution `(1 / 2) δ_{-1} + (1 / 2) δ_1` as a concrete inhabitant of
`QSpace (5 / 2)`. -/
noncomputable def rademacherQFiveHalves : QSpace (5 / 2) :=
  idealRademacherQSpace (5 / 2)

/-- Underlying probability measure of `rademacherQThree`. -/
theorem rademacherQThree_toProb : rademacherQThree.toProb = idealRademacherProb := by
  rw [rademacherQThree, idealRademacherQSpace_toProb]

/-- Underlying probability measure of `rademacherQTwo`. -/
theorem rademacherQTwo_toProb : rademacherQTwo.toProb = idealRademacherProb := by
  rw [rademacherQTwo, idealRademacherQSpace_toProb]

/-- Underlying probability measure of `rademacherQFiveHalves`. -/
theorem rademacherQFiveHalves_toProb :
    rademacherQFiveHalves.toProb = idealRademacherProb := by
  rw [rademacherQFiveHalves, idealRademacherQSpace_toProb]

/-- Coercing `rademacherQThree` from `QSpace 3` to `QSpace 2` yields `rademacherQTwo`. -/
theorem rademacherQThree_toTwo : rademacherQThree.toTwo = rademacherQTwo :=
  QSpace.ext (by simp [rademacherQThree_toProb, rademacherQTwo_toProb])

/-- For every `r ≥ 0`, the Rademacher inhabitant `idealRademacherQSpace r` is distinct from the
standard normal distribution `stdGaussianQ r hr`. -/
theorem idealRademacherQSpace_ne_stdGaussian (r : ℝ) (hr : 0 ≤ r) :
    idealRademacherQSpace r ≠ stdGaussianQ r hr := by
  intro heq
  apply idealRademacherProb_ne_stdGaussian
  simpa [idealRademacherQSpace_toProb, stdGaussianQ_toProb] using congrArg QSpace.toProb heq

/-- `rademacherQThree` is distinct from the standard normal law in `QSpace 3`. -/
theorem rademacherQThree_ne_stdGaussian :
    rademacherQThree ≠ stdGaussianQ 3 (by norm_num) :=
  idealRademacherQSpace_ne_stdGaussian 3 (by norm_num)

/-- `rademacherQTwo` is distinct from the standard normal law in `QSpace 2`. -/
theorem rademacherQTwo_ne_stdGaussian :
    rademacherQTwo ≠ stdGaussianQ 2 (by norm_num) :=
  idealRademacherQSpace_ne_stdGaussian 2 (by norm_num)

/-- `rademacherQFiveHalves` is distinct from the standard normal law in `QSpace (5 / 2)`. -/
theorem rademacherQFiveHalves_ne_stdGaussian :
    rademacherQFiveHalves ≠ stdGaussianQ (5 / 2) (by norm_num) :=
  idealRademacherQSpace_ne_stdGaussian (5 / 2) (by norm_num)

/-- Strictly positive `d_3` distance between the Rademacher law and the standard normal law. -/
theorem fourierDist_three_rademacher_pos :
    0 < fourierDist 3 (rademacherQThree.toProb : Measure ℝ) (stdGaussian : Measure ℝ) := by
  refine lt_of_le_of_ne (fourierDist_nonneg _ _ _) ?_
  intro h0
  rw [← stdGaussianQ_toProb 3 (by norm_num)] at h0
  have heq := (fourierDist_three_eq_zero_iff rademacherQThree (stdGaussianQ 3 (by norm_num))).mp
    h0.symm
  exact rademacherQThree_ne_stdGaussian heq

/-- Strictly positive `d_2` distance between the Rademacher law and the standard normal law. -/
theorem fourierDist_two_rademacher_pos :
    0 < fourierDist 2 (rademacherQTwo.toProb : Measure ℝ) (stdGaussian : Measure ℝ) := by
  refine lt_of_le_of_ne (fourierDist_nonneg _ _ _) ?_
  intro h0
  rw [← stdGaussianQ_toProb 2 (by norm_num)] at h0
  have heq := (fourierDist_two_eq_zero_iff rademacherQTwo (stdGaussianQ 2 (by norm_num))).mp h0.symm
  exact rademacherQTwo_ne_stdGaussian heq

/-- Strictly positive `d_{5/2}` distance between the Rademacher law and the standard normal law. -/
theorem fourierDist_fiveHalves_rademacher_pos :
    0 < fourierDist (5 / 2) (rademacherQFiveHalves.toProb : Measure ℝ)
      (stdGaussian : Measure ℝ) := by
  rw [rademacherQFiveHalves_toProb]
  exact tendsto_iterate_idealRenormProb_rademacher.1

/-- Explicit third absolute moment of the Rademacher law. -/
@[simp]
theorem integral_abs_pow_three_rademacher :
    ∫ x : ℝ, |x| ^ 3 ∂(rademacherQThree.toProb : Measure ℝ) = 1 := by
  rw [rademacherQThree_toProb, idealRademacherProb_def,
    TauCeti.Probability.integral_rademacherMeasure]
  norm_num

/-- Explicit finite upper bound on `d_3(Rad, γ)` from the third-moment bound. -/
theorem fourierDist_three_rademacher_le :
    fourierDist 3 (rademacherQThree.toProb : Measure ℝ) (stdGaussian : Measure ℝ) ≤
      (1 + ∫ x : ℝ, |x| ^ 3 ∂(stdGaussian : Measure ℝ)) / 6 := by
  have h := fourierDist_three_le rademacherQThree (stdGaussianQ 3 (by norm_num))
  rw [integral_abs_pow_three_rademacher, stdGaussianQ_toProb] at h
  exact h

/-- Explicit finite upper bound `d_2(Rad, γ) ≤ 2`. -/
theorem fourierDist_two_rademacher_le :
    fourierDist 2 (rademacherQTwo.toProb : Measure ℝ) (stdGaussian : Measure ℝ) ≤ 2 := by
  have h := fourierDist_two_le_two rademacherQTwo (stdGaussianQ 2 (by norm_num))
  rw [stdGaussianQ_toProb] at h
  exact h

/-! ### 2. Infinite-Product I.I.D. Rademacher Process -/

/-- Infinite product probability measure on `ℕ → ℝ` with symmetric Rademacher marginals. -/
noncomputable def rademacherProductProb : ProbabilityMeasure (ℕ → ℝ) :=
  ⟨Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure), inferInstance⟩

/-- Unfolding equation for `rademacherProductProb`. -/
theorem rademacherProductProb_def :
    (rademacherProductProb : Measure (ℕ → ℝ)) =
      Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) := by
  rw [rademacherProductProb]; rfl

/-- The `k`-th coordinate random variable on `ℕ → ℝ`. -/
def rademacherCoord (k : ℕ) (ω : ℕ → ℝ) : ℝ := ω k

@[simp]
theorem rademacherCoord_def (k : ℕ) (ω : ℕ → ℝ) : rademacherCoord k ω = ω k := by
  rw [rademacherCoord]

/-- The coordinate variables `rademacherCoord k` are mutually independent under
`rademacherProductProb`. -/
theorem iIndepFun_rademacherCoord :
    iIndepFun rademacherCoord (rademacherProductProb : Measure (ℕ → ℝ)) := by
  rw [rademacherProductProb_def]
  change iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k)
    (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure))
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
    (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) (fun _ ↦ measurable_id)

/-- Each coordinate `rademacherCoord k` has the Rademacher distribution `rademacherQThree.toProb`
under `rademacherProductProb`. -/
theorem hasLaw_rademacherCoord (k : ℕ) :
    HasLaw (rademacherCoord k) (rademacherQThree.toProb : Measure ℝ)
      (rademacherProductProb : Measure (ℕ → ℝ)) where
  aemeasurable := (measurable_pi_apply k).aemeasurable
  map_eq := by
    rw [rademacherProductProb_def, rademacherQThree_toProb, idealRademacherProb_def]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) k

/-- Each coordinate `rademacherCoord k` has the Rademacher distribution `rademacherQTwo.toProb`
under `rademacherProductProb`. -/
theorem hasLaw_rademacherCoord_two (k : ℕ) :
    HasLaw (rademacherCoord k) (rademacherQTwo.toProb : Measure ℝ)
      (rademacherProductProb : Measure (ℕ → ℝ)) := by
  rw [rademacherQTwo_toProb, ← rademacherQThree_toProb]
  exact hasLaw_rademacherCoord k

/-- Every coordinate `rademacherCoord k` has mean `0` under `rademacherProductProb`. -/
theorem integral_rademacherCoord (k : ℕ) :
    ∫ ω : ℕ → ℝ, rademacherCoord k ω ∂(rademacherProductProb : Measure (ℕ → ℝ)) = 0 := by
  rw [(hasLaw_rademacherCoord k).integral_eq]
  exact rademacherQThree.integral_id

/-- Every coordinate `rademacherCoord k` has second moment `1` under `rademacherProductProb`. -/
theorem integral_sq_rademacherCoord (k : ℕ) :
    ∫ ω : ℕ → ℝ, (rademacherCoord k ω) ^ 2 ∂(rademacherProductProb : Measure (ℕ → ℝ)) = 1 := by
  have hcomp := (hasLaw_rademacherCoord k).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  change ∫ ω : ℕ → ℝ, (rademacherCoord k ω) ^ 2 ∂(rademacherProductProb : Measure (ℕ → ℝ)) =
      ∫ x : ℝ, x ^ 2 ∂(rademacherQThree.toProb : Measure ℝ) at hcomp
  rw [hcomp]
  exact rademacherQThree.integral_sq

/-! ### 3. Non-Triviality Under Renormalization and Sections 1–2 Benchmarks -/

/-- Characteristic function of the renormalized Rademacher law at `ξ = √2 * π` equals `1`. -/
theorem charFun_renormQThree_rademacher_sqrt_two_mul_pi :
    charFun ((renormQThree rademacherQThree).toProb : Measure ℝ) (Real.sqrt 2 * Real.pi) = 1 := by
  rw [toProb_renormQThree, toMeasure_renormProb, charFun_renormMeasure, rademacherQThree_toProb,
    idealRademacherProb_def, TauCeti.Probability.charFun_rademacherMeasure]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul, Real.cos_pi]
  norm_num

/-- One step of dyadic renormalization strictly moves the Rademacher law:
`renormQThree rademacherQThree ≠ rademacherQThree`. -/
theorem renormQThree_rademacher_ne_rademacher :
    renormQThree rademacherQThree ≠ rademacherQThree := by
  intro heq
  have hcf := congrArg
    (fun ν : QSpace 3 ↦ charFun (ν.toProb : Measure ℝ) (Real.sqrt 2 * Real.pi)) heq
  rw [charFun_renormQThree_rademacher_sqrt_two_mul_pi, rademacherQThree_toProb,
    idealRademacherProb_def, TauCeti.Probability.charFun_rademacherMeasure] at hcf
  have hre := congrArg Complex.re hcf
  simp only [Complex.one_re, Complex.ofReal_re] at hre
  have hs_gt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs_lt : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by positivity) |>.mpr (by norm_num)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlow : Real.pi / 2 < Real.sqrt 2 * Real.pi := by nlinarith
  have hhigh : Real.sqrt 2 * Real.pi < Real.pi + Real.pi / 2 := by nlinarith
  have hcos_neg : Real.cos (Real.sqrt 2 * Real.pi) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hlow hhigh
  linarith

/-- One step of dyadic renormalization on the Rademacher law remains non-Gaussian:
`renormQThree rademacherQThree ≠ stdGaussianQ 3`. -/
theorem renormQThree_rademacher_ne_stdGaussian :
    renormQThree rademacherQThree ≠ stdGaussianQ 3 (by norm_num) := by
  intro heq
  have hcf := congrArg
    (fun ν : QSpace 3 ↦ charFun (ν.toProb : Measure ℝ) (Real.sqrt 2 * Real.pi)) heq
  rw [charFun_renormQThree_rademacher_sqrt_two_mul_pi, stdGaussianQ_toProb,
    charFun_stdGaussian] at hcf
  have hexp_eq : Complex.exp (-((Real.sqrt 2 * Real.pi : ℝ) : ℂ) ^ 2 / 2) =
      ((Real.exp (-Real.pi ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
    calc -((Real.sqrt 2 : ℂ) * Real.pi) ^ 2 / 2
        = -((Real.sqrt 2 : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / 2 := by ring
      _ = -(2 * (Real.pi : ℂ) ^ 2) / 2 := by rw [hsq]
      _ = -(Real.pi : ℂ) ^ 2 := by ring
  rw [hexp_eq] at hcf
  have hre := congrArg Complex.re hcf
  simp only [Complex.one_re, Complex.ofReal_re] at hre
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hexp_lt : Real.exp (-Real.pi ^ 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- One step of dyadic renormalization strictly decreases `d_3(·, γ)` on the Rademacher law. -/
theorem fourierDist_three_renorm_rademacher_lt :
    fourierDist 3 (renormQThree rademacherQThree).toProb (stdGaussian : Measure ℝ) <
      fourierDist 3 (rademacherQThree.toProb : Measure ℝ) (stdGaussian : Measure ℝ) := by
  have hle := fourierDist_three_renorm_le rademacherQThree (stdGaussianQ 3 (by norm_num))
  rw [renormQThree_stdGaussian, stdGaussianQ_toProb] at hle
  have hinv : (Real.sqrt 2)⁻¹ < 1 :=
    inv_lt_one_iff₀.mpr (Or.inr (Real.lt_sqrt_of_sq_lt (by norm_num)))
  have hmul : (Real.sqrt 2)⁻¹ *
      fourierDist 3 (rademacherQThree.toProb : Measure ℝ) (stdGaussian : Measure ℝ) <
      fourierDist 3 (rademacherQThree.toProb : Measure ℝ) (stdGaussian : Measure ℝ) := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hinv fourierDist_three_rademacher_pos
  exact hle.trans_lt hmul

/-- The renormalized Rademacher law still has strictly positive `d_3` distance to `stdGaussian`. -/
theorem fourierDist_three_renorm_rademacher_pos :
    0 < fourierDist 3 (renormQThree rademacherQThree).toProb (stdGaussian : Measure ℝ) := by
  refine lt_of_le_of_ne (fourierDist_nonneg _ _ _) ?_
  intro h0
  rw [← stdGaussianQ_toProb 3 (by norm_num)] at h0
  have heq := (fourierDist_three_eq_zero_iff (renormQThree rademacherQThree)
    (stdGaussianQ 3 (by norm_num))).mp h0.symm
  exact renormQThree_rademacher_ne_stdGaussian heq

/-- Joint non-vacuity check for `d_3` metric structure and renormalization stability:
exhibits `rademacherQThree`, `renormQThree rademacherQThree`, and `stdGaussianQ 3` as pairwise
distinct elements of `QSpace 3` with finite positive distances, preserved mean and variance,
third-moment bound, and strict `d_3` contraction. -/
theorem nonvacuous_lemma_one_one_and_stability :
    rademacherQThree ≠ stdGaussianQ 3 (by norm_num) ∧
      renormQThree rademacherQThree ≠ rademacherQThree ∧
      renormQThree rademacherQThree ≠ stdGaussianQ 3 (by norm_num) ∧
      0 < fourierDist 3 (rademacherQThree.toProb : Measure ℝ) (stdGaussian : Measure ℝ) ∧
      fourierEDist 3 (rademacherQThree.toProb : Measure ℝ) (stdGaussian : Measure ℝ) < ⊤ ∧
      ∫ x : ℝ, x ∂((renormQThree rademacherQThree).toProb : Measure ℝ) = 0 ∧
      ∫ x : ℝ, x ^ 2 ∂((renormQThree rademacherQThree).toProb : Measure ℝ) = 1 ∧
      ∫ x : ℝ, |x| ^ 3 ∂((renormQThree rademacherQThree).toProb : Measure ℝ) ≤
        16 / (2 : ℝ) ^ (3 / 2 : ℝ) ∧
      fourierDist 3 (renormQThree rademacherQThree).toProb (stdGaussian : Measure ℝ) <
        fourierDist 3 (rademacherQThree.toProb : Measure ℝ) (stdGaussian : Measure ℝ) := by
  refine ⟨rademacherQThree_ne_stdGaussian, renormQThree_rademacher_ne_rademacher,
    renormQThree_rademacher_ne_stdGaussian, fourierDist_three_rademacher_pos,
    by rw [← stdGaussianQ_toProb 3 (by norm_num)]
       exact fourierEDist_three_lt_top rademacherQThree (stdGaussianQ 3 (by norm_num)),
    (renormQThree rademacherQThree).integral_id, (renormQThree rademacherQThree).integral_sq,
    ?_, fourierDist_three_renorm_rademacher_lt⟩
  have hle := renormQThree_integral_abs_pow_three_le rademacherQThree
  rw [integral_abs_pow_three_rademacher, mul_one] at hle
  exact hle

/-- Joint benchmark for renormalization contraction and the `L^3` Central Limit Theorem
instantiated on the non-Gaussian i.i.d. Rademacher sequence `rademacherCoord` under
`rademacherProductProb`. -/
theorem nonvacuous_contraction_and_clt_rademacher :
    0 < fourierDist 3 (rademacherQThree.toProb : Measure ℝ) (stdGaussian : Measure ℝ) ∧
      (∀ n : ℕ,
        fourierDist 3 (renormQThree^[n] rademacherQThree).toProb (stdGaussian : Measure ℝ) ≤
          (Real.sqrt 2)⁻¹ ^ n *
            fourierDist 3 (rademacherQThree.toProb : Measure ℝ) (stdGaussian : Measure ℝ)) ∧
      Tendsto (fun n : ℕ ↦ renormQThree^[n] rademacherQThree) atTop
        (𝓝 (stdGaussianQ 3 (by norm_num))) ∧
      (∀ N : ℕ, 1 ≤ N →
        fourierDist 3
            ((rademacherProductProb : Measure (ℕ → ℝ)).map
              (fun ω ↦ (N : ℝ).sqrt⁻¹ * ∑ k ∈ Finset.range N, rademacherCoord k ω))
            (stdGaussian : Measure ℝ) ≤
          fourierDist 3 (rademacherQThree.toProb : Measure ℝ) (stdGaussian : Measure ℝ) /
            Real.sqrt N) ∧
      Tendsto (fun N : ℕ ↦
        fourierDist 3
          ((rademacherProductProb : Measure (ℕ → ℝ)).map
            (fun ω ↦ (N : ℝ).sqrt⁻¹ * ∑ k ∈ Finset.range N, rademacherCoord k ω))
          (stdGaussian : Measure ℝ)) atTop (𝓝 0) ∧
      TendstoInDistribution
        (fun (N : ℕ) ω ↦ (N : ℝ).sqrt⁻¹ * ∑ k ∈ Finset.range N, rademacherCoord k ω)
        atTop (id : ℝ → ℝ) (fun _ ↦ (rademacherProductProb : Measure (ℕ → ℝ)))
        (stdGaussian : Measure ℝ) :=
  ⟨fourierDist_three_rademacher_pos,
    fun n ↦ fourierDist_three_iterate_stdGaussian_le rademacherQThree n,
    tendsto_renormQThree_iterate rademacherQThree,
    fun N hN ↦ iIndepFun.fourierDist_three_normalized_sum_le rademacherQThree
      iIndepFun_rademacherCoord hasLaw_rademacherCoord N hN,
    iIndepFun.tendsto_fourierDist_three_normalized_sum rademacherQThree
      iIndepFun_rademacherCoord hasLaw_rademacherCoord,
    iIndepFun.tendstoInDistribution_normalized_sum_of_qSpaceThree rademacherQThree
      iIndepFun_rademacherCoord hasLaw_rademacherCoord
      (HasLaw.id (μ := (stdGaussian : Measure ℝ)))⟩

/-- Joint non-vacuity benchmark for the Section 2 metric space `(QSpace 2, d_2)` on
`rademacherQTwo`: positive bounded distance to `stdGaussianQ 2`, distinctness under `renormQTwo`,
and convergence of `renormQTwo^[n] rademacherQTwo` to `stdGaussianQ 2` in both `d_2` and the
weak topology. -/
theorem nonvacuous_qSpaceTwo_metric_rademacher :
    0 < dist rademacherQTwo (stdGaussianQ 2 (by norm_num)) ∧
      dist rademacherQTwo (stdGaussianQ 2 (by norm_num)) ≤ 2 ∧
      renormQTwo rademacherQTwo ≠ rademacherQTwo ∧
      Tendsto (fun n : ℕ ↦
        fourierDist 2 (renormQTwo^[n] rademacherQTwo).toProb (stdGaussian : Measure ℝ))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ renormQTwo^[n] rademacherQTwo) atTop
        (𝓝 (stdGaussianQ 2 (by norm_num))) := by
  have hlim3 : Tendsto (fun n : ℕ ↦ renormQThree^[n] rademacherQThree) atTop
      (𝓝 (stdGaussianQ 3 (by norm_num))) :=
    tendsto_renormQThree_iterate rademacherQThree
  have hprob : Tendsto (fun n : ℕ ↦ (renormQTwo^[n] rademacherQTwo).toProb) atTop
      (𝓝 (stdGaussianQ 2 (by norm_num)).toProb) := by
    have hprob_eq : (fun n : ℕ ↦ (renormQTwo^[n] rademacherQTwo).toProb) =
        fun n : ℕ ↦ (renormQThree^[n] rademacherQThree).toProb := by
      funext n
      rw [toProb_renormQTwo_iterate, toProb_renormQThree_iterate,
        rademacherQTwo_toProb, rademacherQThree_toProb]
    rw [hprob_eq, stdGaussianQ_toProb, ← stdGaussianQ_toProb 3 (by norm_num)]
    exact (tendsto_iff_toProb (r := 3)).mp hlim3
  have hweak2 : Tendsto (fun n : ℕ ↦ renormQTwo^[n] rademacherQTwo) atTop
      (𝓝 (stdGaussianQ 2 (by norm_num))) :=
    (tendsto_iff_toProb (r := 2)).mpr hprob
  have hdist2 : Tendsto (fun n : ℕ ↦
      fourierDist 2 (renormQTwo^[n] rademacherQTwo).toProb (stdGaussian : Measure ℝ))
      atTop (𝓝 0) := by
    have h := tendsto_iff_tendsto_fourierDist_two.mp hweak2
    rw [stdGaussianQ_toProb] at h
    exact h
  have hne : renormQTwo rademacherQTwo ≠ rademacherQTwo := by
    intro heq
    have hprob_eq := congrArg QSpace.toProb heq
    rw [toProb_renormQTwo, rademacherQTwo_toProb, ← rademacherQThree_toProb,
      ← toProb_renormQThree] at hprob_eq
    exact renormQThree_rademacher_ne_rademacher (QSpace.ext hprob_eq)
  refine ⟨?_, ?_, hne, hdist2, hweak2⟩
  · rw [dist_qSpaceTwo_eq, stdGaussianQ_toProb]
    exact fourierDist_two_rademacher_pos
  · rw [dist_qSpaceTwo_eq, stdGaussianQ_toProb]
    exact fourierDist_two_rademacher_le

/-! ### 4. Section 3 `ZetaMetric` Non-Vacuity Benchmarks -/

/-- Joint non-vacuity benchmark for `fourierZetaMetricThree`: `idealRademacherProb` and
`stdGaussian` both lie in `fourierZetaMetricThree.domain` at strictly positive finite distance, all
ideal and weakly finer hypotheses hold, and `idealRenormProb^[n] idealRademacherProb` converges both
in `fourierZetaMetricThree.dist` and weakly to `stdGaussian`. -/
theorem nonvacuous_fourierZetaMetricThree_rademacher :
    idealRademacherProb ∈ fourierZetaMetricThree.domain ∧
      stdGaussian ∈ fourierZetaMetricThree.domain ∧
      0 < fourierZetaMetricThree.dist idealRademacherProb stdGaussian ∧
      fourierZetaMetricThree.edist idealRademacherProb stdGaussian < ⊤ ∧
      IsIdealConvolution fourierZetaMetricThree.tests fourierZetaMetricThree.weight ∧
      IsSIdeal fourierZetaMetricThree.tests fourierZetaMetricThree.weight 3 ∧
      IsWeaklyFiner fourierZetaMetricThree ∧
      Tendsto (fun n : ℕ ↦
        fourierZetaMetricThree.dist (idealRenormProb^[n] idealRademacherProb) stdGaussian)
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ idealRenormProb^[n] idealRademacherProb) atTop (𝓝 stdGaussian) := by
  have hnt := fourierZetaMetric_nontrivial_dist (s := (3 : ℝ)) (by norm_num)
  have hconv := tendsto_iterate_idealRenormProb_fourierDist (s := (3 : ℝ)) (by norm_num)
    rademacherQThree
  rw [rademacherQThree_toProb] at hconv
  rw [fourierZetaMetricThree_def]
  refine ⟨hnt.1, hnt.2.1, hnt.2.2, ?_,
    isIdealConvolution_fourierZetaMetric 3 (by norm_num),
    isSIdeal_fourierZetaMetric 3 (by norm_num),
    isWeaklyFiner_fourierZetaMetric 3 (by norm_num), ?_, hconv.2.2⟩
  · rw [ZetaMetric.edist_def]
    exact (fourierZetaMetric 3 (by norm_num)).edist_lt_top _ hnt.1 _ hnt.2.1
  · simpa only [fourierZetaMetric_dist] using hconv.2.1

/-- Joint non-vacuity benchmark for `fourierZetaMetricFiveHalves` (`s = 5 / 2`):
`idealRademacherProb` and `stdGaussian` both lie in `fourierZetaMetricFiveHalves.domain` at strictly
positive finite distance, all `5 / 2`-ideal and weakly finer hypotheses hold, and
`tendsto_iterate_idealRenormProb_rademacher` witnesses contraction and weak convergence. -/
theorem nonvacuous_fourierZetaMetricFiveHalves_rademacher :
    idealRademacherProb ∈ fourierZetaMetricFiveHalves.domain ∧
      stdGaussian ∈ fourierZetaMetricFiveHalves.domain ∧
      0 < fourierZetaMetricFiveHalves.dist idealRademacherProb stdGaussian ∧
      fourierZetaMetricFiveHalves.edist idealRademacherProb stdGaussian < ⊤ ∧
      IsIdealConvolution fourierZetaMetricFiveHalves.tests fourierZetaMetricFiveHalves.weight ∧
      IsSIdeal fourierZetaMetricFiveHalves.tests fourierZetaMetricFiveHalves.weight (5 / 2) ∧
      IsWeaklyFiner fourierZetaMetricFiveHalves ∧
      Tendsto (fun n : ℕ ↦
        fourierZetaMetricFiveHalves.dist (idealRenormProb^[n] idealRademacherProb) stdGaussian)
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ idealRenormProb^[n] idealRademacherProb) atTop (𝓝 stdGaussian) := by
  have hnt := fourierZetaMetric_nontrivial_dist (s := (5 / 2 : ℝ)) (by norm_num)
  have hrad := tendsto_iterate_idealRenormProb_rademacher
  rw [fourierZetaMetricFiveHalves_def]
  refine ⟨hnt.1, hnt.2.1, hnt.2.2, ?_,
    isIdealConvolution_fourierZetaMetric (5 / 2) (by norm_num),
    isSIdeal_fourierZetaMetric (5 / 2) (by norm_num),
    isWeaklyFiner_fourierZetaMetric (5 / 2) (by norm_num), ?_, hrad.2.2⟩
  · rw [ZetaMetric.edist_def]
    exact (fourierZetaMetric (5 / 2) (by norm_num)).edist_lt_top _ hnt.1 _ hnt.2.1
  · simpa only [fourierZetaMetric_dist] using hrad.2.1

/-! ### 5. Negative Benchmarks: Sharpness Outside `QSpace r` -/

/-- The Dirac mass at `0` has zero mean and finite moments of every order, yet fails unit variance
and therefore does not inhabit `QSpace r` for any `r : ℝ`. -/
theorem no_qSpace_dirac_zero (r : ℝ) :
    ¬ ∃ q : QSpace r, (q.toProb : Measure ℝ) = Measure.dirac 0 := by
  rintro ⟨q, hq⟩
  have hsq := q.integral_sq
  rw [hq, integral_dirac] at hsq
  norm_num at hsq

/-- The Dirac mass at `1` has unit second moment and finite moments of every order, yet fails zero
mean and therefore does not inhabit `QSpace r` for any `r : ℝ`. -/
theorem no_qSpace_dirac_one (r : ℝ) :
    ¬ ∃ q : QSpace r, (q.toProb : Measure ℝ) = Measure.dirac 1 := by
  rintro ⟨q, hq⟩
  have hid := q.integral_id
  rw [hq, integral_dirac] at hid
  norm_num at hid

/-- The Dirac mass at `0` does not belong to `fourierZetaMetricThree.domain`. -/
theorem dirac_zero_notMem_fourierZetaMetricThree_domain :
    (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ) ∉
      fourierZetaMetricThree.domain := by
  rw [fourierZetaMetricThree_def, fourierZetaMetric_domain, qSpaceSet_def]
  rintro ⟨q, hq⟩
  exact no_qSpace_dirac_zero 3 ⟨q, congrArg ProbabilityMeasure.toMeasure hq⟩

/-- The Dirac mass at `1` does not belong to `fourierZetaMetricThree.domain`. -/
theorem dirac_one_notMem_fourierZetaMetricThree_domain :
    (⟨Measure.dirac 1, inferInstance⟩ : ProbabilityMeasure ℝ) ∉
      fourierZetaMetricThree.domain := by
  rw [fourierZetaMetricThree_def, fourierZetaMetric_domain, qSpaceSet_def]
  rintro ⟨q, hq⟩
  exact no_qSpace_dirac_one 3 ⟨q, congrArg ProbabilityMeasure.toMeasure hq⟩

private lemma fourierEDist_eq_top_of_unbounded {s : ℝ} {μ ν : Measure ℝ}
    (h : ∀ B : ℝ, ∃ ξ : ℝ, ξ ≠ 0 ∧ B < ‖charFun μ ξ - charFun ν ξ‖ / |ξ| ^ s) :
    fourierEDist s μ ν = ⊤ := by
  by_contra hne
  obtain ⟨ξ, hξ, hgt⟩ := h (max (fourierEDist s μ ν).toReal 0)
  have hC : (fourierEDist s μ ν).toReal < ‖charFun μ ξ - charFun ν ξ‖ / |ξ| ^ s :=
    (le_max_left _ _).trans_lt hgt
  have hpos : 0 < ‖charFun μ ξ - charFun ν ξ‖ / |ξ| ^ s :=
    (le_max_right _ _).trans_lt hgt
  have hle : ENNReal.ofReal (‖charFun μ ξ - charFun ν ξ‖ / |ξ| ^ s) ≤ fourierEDist s μ ν := by
    rw [fourierEDist_def]
    exact le_iSup (fun η : {x : ℝ // x ≠ 0} ↦
      ENNReal.ofReal (‖charFun μ η.1 - charFun ν η.1‖ / |η.1| ^ s)) ⟨ξ, hξ⟩
  have hlt : fourierEDist s μ ν < ENNReal.ofReal (‖charFun μ ξ - charFun ν ξ‖ / |ξ| ^ s) := by
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hC
  exact hlt.not_ge hle

/-- The extended Fourier distance `d_s(δ_1, γ)` is infinite (`⊤`) for every `s > 1`, showing
that `d_s` genuinely takes the value `⊤` outside centered measures. -/
theorem fourierEDist_dirac_one_stdGaussian_eq_top {s : ℝ} (hs : 1 < s) :
    fourierEDist s (Measure.dirac 1) (stdGaussian : Measure ℝ) = ⊤ := by
  refine fourierEDist_eq_top_of_unbounded fun B ↦ ?_
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  have htend : Tendsto (fun n : ℕ ↦ (2 / Real.pi) * ((n + 2 : ℕ) : ℝ) ^ (s - 1))
      atTop atTop :=
    ((tendsto_rpow_atTop hs1).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).const_mul_atTop
      (div_pos zero_lt_two Real.pi_pos)
  obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop B).exists
  let N : ℝ := ((n + 2 : ℕ) : ℝ)
  have hN_ge : (2 : ℝ) ≤ N := by
    dsimp only [N]
    norm_cast
    omega
  have hN_pos : 0 < N := by linarith
  let ξ : ℝ := N⁻¹
  have hξ_pos : 0 < ξ := inv_pos.mpr hN_pos
  have hξ_le : ξ ≤ Real.pi / 2 := by
    have hξ_half : ξ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ zero_lt_two hN_ge
    linarith [Real.two_le_pi]
  refine ⟨ξ, hξ_pos.ne', ?_⟩
  have hcf_dirac : charFun (Measure.dirac (1 : ℝ)) ξ = Complex.exp ((ξ : ℂ) * Complex.I) := by
    simp [charFun_dirac]
  have hcf_gauss : charFun (stdGaussian : Measure ℝ) ξ =
      ((Real.exp (-ξ ^ 2 / 2) : ℝ) : ℂ) := by
    rw [charFun_stdGaussian, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have him : (charFun (Measure.dirac (1 : ℝ)) ξ - charFun (stdGaussian : Measure ℝ) ξ).im =
      Real.sin ξ := by
    rw [hcf_dirac, hcf_gauss, Complex.sub_im, Complex.ofReal_im, sub_zero,
      Complex.exp_ofReal_mul_I_im]
  have hsin_lb : (2 / Real.pi) * ξ ≤ Real.sin ξ := Real.mul_le_sin hξ_pos.le hξ_le
  have hnorm_lb : (2 / Real.pi) * ξ ≤
      ‖charFun (Measure.dirac (1 : ℝ)) ξ - charFun (stdGaussian : Measure ℝ) ξ‖ := by
    have habs : |Real.sin ξ| ≤
        ‖charFun (Measure.dirac (1 : ℝ)) ξ - charFun (stdGaussian : Measure ℝ) ξ‖ := by
      simpa only [him] using
        Complex.abs_im_le_norm
          (charFun (Measure.dirac (1 : ℝ)) ξ - charFun (stdGaussian : Measure ℝ) ξ)
    exact hsin_lb.trans ((le_abs_self _).trans habs)
  have hrpow_pos : 0 < |ξ| ^ s := Real.rpow_pos_of_pos (abs_pos.mpr hξ_pos.ne') s
  have hratio : ((2 / Real.pi) * ξ) / |ξ| ^ s = (2 / Real.pi) * N ^ (s - 1) := by
    rw [abs_of_pos hξ_pos]
    change ((2 / Real.pi) * N⁻¹) / (N⁻¹) ^ s = (2 / Real.pi) * N ^ (s - 1)
    rw [Real.inv_rpow hN_pos.le, div_eq_mul_inv, inv_inv, mul_assoc,
      ← Real.rpow_neg_one N, ← Real.rpow_add hN_pos]
    congr 2
    ring
  calc B < (2 / Real.pi) * N ^ (s - 1) := hn
    _ = ((2 / Real.pi) * ξ) / |ξ| ^ s := hratio.symm
    _ ≤ ‖charFun (Measure.dirac (1 : ℝ)) ξ - charFun (stdGaussian : Measure ℝ) ξ‖ / |ξ| ^ s :=
        div_le_div_of_nonneg_right hnorm_lb hrpow_pos.le

/-- `fourierEDist 3 (Measure.dirac 1) (stdGaussian : Measure ℝ) = ⊤`. -/
theorem fourierEDist_three_dirac_one_stdGaussian_eq_top :
    fourierEDist 3 (Measure.dirac 1) (stdGaussian : Measure ℝ) = ⊤ :=
  fourierEDist_dirac_one_stdGaussian_eq_top (by norm_num)

/-- `fourierEDist (5 / 2) (Measure.dirac 1) (stdGaussian : Measure ℝ) = ⊤`. -/
theorem fourierEDist_fiveHalves_dirac_one_stdGaussian_eq_top :
    fourierEDist (5 / 2) (Measure.dirac 1) (stdGaussian : Measure ℝ) = ⊤ :=
  fourierEDist_dirac_one_stdGaussian_eq_top (by norm_num)

/-- `fourierEDist 2 (Measure.dirac 1) (stdGaussian : Measure ℝ) = ⊤`. -/
theorem fourierEDist_two_dirac_one_stdGaussian_eq_top :
    fourierEDist 2 (Measure.dirac 1) (stdGaussian : Measure ℝ) = ⊤ :=
  fourierEDist_dirac_one_stdGaussian_eq_top (by norm_num)

/-- The extended Fourier distance `d_s(δ_0, γ)` is infinite (`⊤`) for every `s > 2`, showing
that `d_s` genuinely takes the value `⊤` outside unit-variance measures even when centered. -/
theorem fourierEDist_dirac_zero_stdGaussian_eq_top {s : ℝ} (hs : 2 < s) :
    fourierEDist s (Measure.dirac 0) (stdGaussian : Measure ℝ) = ⊤ := by
  refine fourierEDist_eq_top_of_unbounded fun B ↦ ?_
  have hs2 : 0 < s - 2 := sub_pos.mpr hs
  have htend : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ (s - 2))
      atTop atTop :=
    ((tendsto_rpow_atTop hs2).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).const_mul_atTop
      (by positivity)
  obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop B).exists
  let N : ℝ := ((n + 2 : ℕ) : ℝ)
  have hN_ge : (2 : ℝ) ≤ N := by
    dsimp only [N]
    norm_cast
    omega
  have hN_pos : 0 < N := by linarith
  let ξ : ℝ := N⁻¹
  have hξ_pos : 0 < ξ := inv_pos.mpr hN_pos
  have hξ_le_one : ξ ≤ 1 := by
    rw [← inv_one]
    exact inv_anti₀ zero_lt_one (by linarith)
  refine ⟨ξ, hξ_pos.ne', ?_⟩
  have hcf_dirac : charFun (Measure.dirac (0 : ℝ)) ξ = 1 := by simp
  have hcf_gauss : charFun (stdGaussian : Measure ℝ) ξ =
      ((Real.exp (-ξ ^ 2 / 2) : ℝ) : ℂ) := by
    rw [charFun_stdGaussian, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hnorm_eq : ‖charFun (Measure.dirac (0 : ℝ)) ξ - charFun (stdGaussian : Measure ℝ) ξ‖ =
      1 - Real.exp (-ξ ^ 2 / 2) := by
    rw [hcf_dirac, hcf_gauss, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg]
    have hnonpos : -ξ ^ 2 / 2 ≤ 0 := by nlinarith
    linarith [Real.exp_le_one_iff.mpr hnonpos]
  have hnorm_lb : ξ ^ 2 / 3 ≤
      ‖charFun (Measure.dirac (0 : ℝ)) ξ - charFun (stdGaussian : Measure ℝ) ξ‖ := by
    rw [hnorm_eq]
    let u : ℝ := ξ ^ 2 / 2
    have hu_nonneg : 0 ≤ u := by positivity
    have hu_le : u ≤ 1 / 2 := by
      have hsq1 : ξ ^ 2 ≤ 1 := by nlinarith
      dsimp only [u]
      linarith
    have hexp_inv : Real.exp (-u) ≤ (1 + u)⁻¹ := by
      rw [Real.exp_neg]
      refine inv_anti₀ (by linarith) ?_
      rw [add_comm]
      exact Real.add_one_le_exp u
    have h1u_pos : 0 < 1 + u := by linarith
    have hsub_ge : u / (1 + u) ≤ 1 - Real.exp (-u) := by
      have heq : 1 - (1 + u)⁻¹ = u / (1 + u) := by
        field_simp [h1u_pos.ne']
        ring
      linarith
    have hden : u / (3 / 2) ≤ u / (1 + u) := by
      gcongr
      linarith
    have hu3 : ξ ^ 2 / 3 = u / (3 / 2) := by
      dsimp only [u]
      ring
    rw [show -ξ ^ 2 / 2 = -u by dsimp only [u]; ring]
    linarith
  have hrpow_pos : 0 < |ξ| ^ s := Real.rpow_pos_of_pos (abs_pos.mpr hξ_pos.ne') s
  have hratio : (ξ ^ 2 / 3) / |ξ| ^ s = (1 / 3 : ℝ) * N ^ (s - 2) := by
    rw [abs_of_pos hξ_pos]
    change (N⁻¹ ^ 2 / 3) / (N⁻¹) ^ s = (1 / 3 : ℝ) * N ^ (s - 2)
    rw [Real.inv_rpow hN_pos.le, div_eq_mul_inv, inv_inv,
      show N⁻¹ ^ 2 = N ^ (-2 : ℝ) by
        rw [inv_pow, Real.rpow_neg hN_pos.le,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
      show (N ^ (-2 : ℝ) / 3) * N ^ s = (1 / 3 : ℝ) * (N ^ (-2 : ℝ) * N ^ s) by ring,
      ← Real.rpow_add hN_pos]
    congr 2
    ring
  calc B < (1 / 3 : ℝ) * N ^ (s - 2) := hn
    _ = (ξ ^ 2 / 3) / |ξ| ^ s := hratio.symm
    _ ≤ ‖charFun (Measure.dirac (0 : ℝ)) ξ - charFun (stdGaussian : Measure ℝ) ξ‖ / |ξ| ^ s :=
        div_le_div_of_nonneg_right hnorm_lb hrpow_pos.le

/-- `fourierEDist 3 (Measure.dirac 0) (stdGaussian : Measure ℝ) = ⊤`. -/
theorem fourierEDist_three_dirac_zero_stdGaussian_eq_top :
    fourierEDist 3 (Measure.dirac 0) (stdGaussian : Measure ℝ) = ⊤ :=
  fourierEDist_dirac_zero_stdGaussian_eq_top (by norm_num)

/-- `fourierEDist (5 / 2) (Measure.dirac 0) (stdGaussian : Measure ℝ) = ⊤`. -/
theorem fourierEDist_fiveHalves_dirac_zero_stdGaussian_eq_top :
    fourierEDist (5 / 2) (Measure.dirac 0) (stdGaussian : Measure ℝ) = ⊤ :=
  fourierEDist_dirac_zero_stdGaussian_eq_top (by norm_num)

/-- `¬ fourierEDist 3 (Measure.dirac 1) (stdGaussian : Measure ℝ) < ⊤`. -/
theorem not_fourierEDist_three_dirac_one_lt_top :
    ¬ fourierEDist 3 (Measure.dirac 1) (stdGaussian : Measure ℝ) < ⊤ := by
  simp [fourierEDist_three_dirac_one_stdGaussian_eq_top]

/-- `¬ fourierEDist 3 (Measure.dirac 0) (stdGaussian : Measure ℝ) < ⊤`. -/
theorem not_fourierEDist_three_dirac_zero_lt_top :
    ¬ fourierEDist 3 (Measure.dirac 0) (stdGaussian : Measure ℝ) < ⊤ := by
  simp [fourierEDist_three_dirac_zero_stdGaussian_eq_top]

end Papers.arxiv_2303_13905
