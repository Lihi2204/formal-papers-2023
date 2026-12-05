module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Coeurjolly, Ismaïla Ba, and
   Achmad Choiruddin, "Regularization techniques for inhomogeneous (spatial) point processes
   intensity and conditional intensity estimation", arXiv:2305.13470 (v1, 2023-05-22),
   https://arxiv.org/abs/2305.13470v1. Original paper copyright (c) 2023 Jean-François Coeurjolly,
   Ismaïla Ba, and Achmad Choiruddin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import PaperLib.Probability.PointProcess.PointConfiguration.Basic
public import PaperLib.Probability.PointProcess.PointConfiguration.MeasureBridge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2305_13470.PenalizedObjectives
public import Papers.arxiv_2305_13470.RegularizedCalculus
public import Papers.arxiv_2305_13470.SpatialPointProcesses

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Source Discrepancy Counterexamples for `arxiv-2305.13470`

This module provides compiling counterexamples on genuine carriers for the three statement
discrepancies identified in `main.tex` (`arXiv:2305.13470v1`) and
documented in `README.md#formalization-notes`:

1. **Inhomogeneous Strauss model local stability sign (`strauss_not_isLocallyStable_of_pos`,
   Section 2.3, line 251)**: the text states that the Strauss model satisfies `\eqref{eq:lsfr}`
   for all `\psi \in [0, 1]`, whereas for `\psi > 0` the conditional intensity
   `\exp(\beta^\top z(u) + \psi \#(x \cap \bar{B}(u, R)))` grows exponentially in the local
   point count and fails local stability for every `\bar{\lambda} \in \mathbb{R}`.
2. **One-sided vs. symmetric Hessian fluctuation (`oneSided_hessian_fluctuation_not_sufficient`,
   Condition `(\mathcal{C}.4)`, `\ref{C:cov}`, lines 369–372)**: omitting absolute values in
   `\sup_{\|\phi\|=1} \phi^\top (\mathbf{H}_\lambda(\beta_0; \mathbf{X}) -
   \mathbf{H}_\lambda(\beta_0)) \phi = o_{\mathrm{P}}(\mu_n)` allows downward collapses
   `\mathbf{H}_\lambda(\beta_0; \mathbf{X}) = 0` that satisfy the one-sided bound trivially
   while violating positive-definite coercivity of `\mathbf{H}_\lambda(\beta_0; \mathbf{X})`.
3. **Scalar-shift vs. closed-ball covariate moments
   (`scalarShift_cubicInt_not_controlling_closedBall`, Condition `(\mathcal{C}.6)`,
   `\ref{C:zcube}`, line 377)**: evaluating the cubic moment integral only along scalar shifts
   `\tilde{\beta} = \beta_0 + c\sqrt{p_n / \mu_n} \mathbf{1}` fails to control general
   line-segment directions in `\bar{B}(\beta_0, K\sqrt{p_n / \mu_n})`.

## Main declarations

* `Papers.arxiv_2305_13470.strauss_not_isLocallyStable_of_pos`
* `Papers.arxiv_2305_13470.oneSided_hessian_fluctuation_not_sufficient`
* `Papers.arxiv_2305_13470.scalarShift_cubicInt_not_controlling_closedBall`

## Source correspondence

Counterexamples to Section 2.3 (line 251), Condition `(\mathcal{C}.4)` (`\ref{C:cov}`,
lines 369–372), and Condition `(\mathcal{C}.6)` (`\ref{C:zcube}`, line 377) of
`main.tex` (`arXiv:2305.13470v1`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2305_13470

open ProbabilityTheory

/-! ### 1. Counterexample to Positive-Interaction Strauss Local Stability (Line 251) -/

private def unitBallPt (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ ((k : ℝ) + 1)⁻¹)

private lemma injective_unitBallPt : Function.Injective unitBallPt := by
  intro a b hab
  have h0 : ((a : ℝ) + 1)⁻¹ = ((b : ℝ) + 1)⁻¹ :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hab
  have h1 : (a : ℝ) + 1 = (b : ℝ) + 1 := inv_injective h0
  exact Nat.cast_injective (by linarith : (a : ℝ) = (b : ℝ))

private lemma unitBallPt_mem_closedBall (k : ℕ) :
    unitBallPt k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  simp only [unitBallPt, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hpos : 0 < (k : ℝ) + 1 := by positivity
  rw [abs_of_pos (inv_pos.mpr hpos)]
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])

private def unitBallConfig (m : ℕ) : PointConfig (EuclideanSpace ℝ (Fin 1)) :=
  ⟨unitBallPt '' (Finset.range m : Set ℕ),
    IsLocallyFiniteSet.of_finite ((Finset.finite_toSet _).image _)⟩

private lemma straussStat_unitBallConfig (m : ℕ) :
    straussStat 1 (0 : EuclideanSpace ℝ (Fin 1)) (unitBallConfig m) = (m : ℝ) := by
  rw [straussStat_apply]
  have hinter : (unitBallConfig m).pts ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 =
      unitBallPt '' (Finset.range m : Set ℕ) := by
    refine inter_eq_left.mpr ?_
    rintro _ ⟨k, _, rfl⟩
    exact unitBallPt_mem_closedBall k
  rw [hinter, Set.ncard_image_of_injective _ injective_unitBallPt, Set.ncard_coe_finset,
    Finset.card_range]

/-- **Counterexample to Section 2.3 (line 251) for `\psi \in (0, 1]`**:
for `\psi = 1 \in [0, 1]`, interaction radius `R = 1`, `d = 1`, `p = 1`, `z(u) = 0`, and
`\beta = 0`, the inhomogeneous Strauss conditional intensity fails `IsLocallyStable` (and hence
`SatisfiesLSFR`) for every finite upper bound `\bar{\lambda} \in \mathbb{R}`. -/
theorem strauss_not_isLocallyStable_of_pos :
    ∀ lamBar : ℝ, ¬ IsLocallyStable
      (fun u ω ↦ expSplitCondIntensity
        (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        (fun u' ω' ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ straussStat 1 u' ω'))
        (0 : EuclideanSpace ℝ (Fin 1))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) u ω)
      lamBar := by
  intro lamBar hls
  obtain ⟨m, hm⟩ := exists_nat_gt lamBar
  have hle := (isLocallyStable_iff.mp hls) 0 (unitBallConfig m)
  simp only [expSplitCondIntensity_apply, inner_zero_left, zero_add,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one] at hle
  rw [straussStat_unitBallConfig, star_trivial, mul_one] at hle
  have hexp : (m : ℝ) < Real.exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
  linarith

/-! ### 2. Counterexample to One-Sided Hessian Fluctuation in Condition `(\mathcal{C}.4)` -/

/-- **Counterexample to one-sided Condition `(\mathcal{C}.4)` (`\ref{C:cov}`, lines 369–372)**:
on `p_n = 1` with `\mu_n = n + 1`, `\mathbf{H}_\lambda(\beta_0) = \mu_n I_1`, and
`\mathbf{H}_\lambda(\beta_0; \mathbf{X}) = 0`, the one-sided supremum
`\sup_{\|\phi\|=1} \phi^\top (\mathbf{H}_\lambda(\beta_0; \mathbf{X}) -
\mathbf{H}_\lambda(\beta_0)) \phi` equals `-\mu_n < 0` and therefore vanishes in probability at
rate `\mu_n`, yet `\mu_n^{-1} \phi^\top \mathbf{H}_\lambda(\beta_0; \mathbf{X}) \phi = 0` fails
positive-definite coercivity. -/
theorem oneSided_hessian_fluctuation_not_sufficient :
    let μ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let Hmean : (n : ℕ) → Matrix (Fin 1) (Fin 1) ℝ := fun n ↦ !![μ n]
    let Hsample : (n : ℕ) → Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Measure.dirac ()).real
      {ω : Unit | ε * μ n ≤ sSup ((fun ϕ : EuclideanSpace ℝ (Fin 1) ↦
        ϕ.ofLp ⬝ᵥ (Hsample n ω - Hmean n).mulVec ϕ.ofLp) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)}) atTop (𝓝 0)) ∧
    ¬ ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop, ∀ ϕ : EuclideanSpace ℝ (Fin 1), ‖ϕ‖ = 1 →
      α ≤ (μ n)⁻¹ * (ϕ.ofLp ⬝ᵥ (Hsample n ()).mulVec ϕ.ofLp) := by
  dsimp only
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · have hemp : ∀ n : ℕ, {ω : Unit | ε * ((n : ℝ) + 1) ≤
        sSup ((fun ϕ : EuclideanSpace ℝ (Fin 1) ↦
          ϕ.ofLp ⬝ᵥ ((0 : Matrix (Fin 1) (Fin 1) ℝ) - !![(n : ℝ) + 1]).mulVec ϕ.ofLp) ''
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)} = ∅ := by
      intro n
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      have hne : ((fun ϕ : EuclideanSpace ℝ (Fin 1) ↦
          ϕ.ofLp ⬝ᵥ ((0 : Matrix (Fin 1) (Fin 1) ℝ) - !![(n : ℝ) + 1]).mulVec ϕ.ofLp) ''
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty := by
        refine ⟨_, ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), ?_, rfl⟩⟩
        rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
        simp
      have hle0 : sSup ((fun ϕ : EuclideanSpace ℝ (Fin 1) ↦
          ϕ.ofLp ⬝ᵥ ((0 : Matrix (Fin 1) (Fin 1) ℝ) - !![(n : ℝ) + 1]).mulVec ϕ.ofLp) ''
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) ≤ 0 := by
        refine csSup_le hne ?_
        rintro _ ⟨ϕ, _, rfl⟩
        simp only [zero_sub, dotProduct, Matrix.mulVec, Fin.sum_univ_one]
        simp only [Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val_fin_one]
        have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
        nlinarith [sq_nonneg (ϕ.ofLp 0)]
      have hpos : 0 < ε * ((n : ℝ) + 1) := by positivity
      linarith
    have hzero : (fun n : ℕ ↦ (Measure.dirac ()).real
        {ω : Unit | ε * ((n : ℝ) + 1) ≤ sSup ((fun ϕ : EuclideanSpace ℝ (Fin 1) ↦
          ϕ.ofLp ⬝ᵥ ((0 : Matrix (Fin 1) (Fin 1) ℝ) - !![(n : ℝ) + 1]).mulVec ϕ.ofLp) ''
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)}) = fun _ ↦ 0 :=
      funext fun n ↦ by rw [hemp n, measureReal_empty]
    rw [hzero]
    exact tendsto_const_nhds
  · rintro ⟨α, hα, hev⟩
    obtain ⟨n, hn⟩ := hev.exists
    have h1 := hn (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) (by
      rw [EuclideanSpace.norm_eq]
      simp)
    simp at h1
    linarith

/-! ### 3. Counterexample to Scalar-Shift Condition `(\mathcal{C}.6)` (Line 377) -/

private def finOneMeasEquivC : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_finOneMeasEquivC :
    MeasurePreserving finOneMeasEquivC (volume : Measure (EuclideanSpace ℝ (Fin 1))) volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

private def cDom (n : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {u | 0 ≤ u 0 ∧ u 0 ≤ ((n : ℝ) + 1)⁻¹}

private lemma measurableSet_cDom (n : ℕ) : MeasurableSet (cDom n) :=
  measurableSet_Icc.preimage finOneMeasEquivC.measurable

private lemma isBounded_cDom (n : ℕ) : IsBounded (cDom n) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨((n : ℝ) + 1)⁻¹, fun u hu ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rw [abs_of_nonneg hu.1]
  exact hu.2

private lemma setIntegral_const_cDom (n : ℕ) (a : ℝ) :
    ∫ _ in cDom n, a ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))) =
      ((n : ℝ) + 1)⁻¹ * a := by
  rw [setIntegral_const, smul_eq_mul]
  have hpre : cDom n = finOneMeasEquivC ⁻¹' Icc 0 (((n : ℝ) + 1)⁻¹) := by
    ext u; simp [cDom, finOneMeasEquivC]
  rw [hpre, Measure.real, measurePreserving_finOneMeasEquivC.measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal (by positivity)]

/-- **Counterexample to scalar-shift Condition `(\mathcal{C}.6)` (`\ref{C:zcube}`, line 377)**:
with `d = 1`, `p_n = 2`, `\mu_n = n + 1`, `\beta_0 = 0`, `D_n = [0, \mu_n^{-1}]`, and
`z_n(u) = (\mu_n^{2/3}, -\mu_n^{2/3})`, every scalar shift
`\tilde{\beta} = c \sqrt{p_n / \mu_n} (1, 1)` gives `\langle \tilde{\beta}, z_n(u) \rangle = 0`
and cubic moment integral `p_n^{3/2} \mu_n` for all `c \in \mathbb{R}`, whereas the closed-ball
supremum `cubicIntSup` (`K = 1`) grows strictly faster than `C p_n^{3/2} \mu_n` for every `C`. -/
theorem scalarShift_cubicInt_not_controlling_closedBall :
    ∃ D : ℕ → Set (EuclideanSpace ℝ (Fin 1)),
      let μ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
      let z : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun n _ ↦
        WithLp.toLp 2 ![(μ n) ^ ((2 : ℝ) / 3), -((μ n) ^ ((2 : ℝ) / 3))]
      let ones2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
      (∀ (c : ℝ) (n : ℕ),
        (∫ u in D n, ‖z n u‖ ^ 3 *
          expIntensity (z n) ((c * Real.sqrt ((2 : ℝ) / μ n)) • ones2) u) =
          ((2 : ℕ) : ℝ) * Real.sqrt (2 : ℕ) * μ n) ∧
      (∀ C : ℝ, ¬ ∀ᶠ n in atTop,
        cubicIntSup (D n) (z n) 0 (1 * Real.sqrt ((2 : ℕ) / μ n)) ≤
          C * ((2 : ℕ) : ℝ) * Real.sqrt (2 : ℕ) * μ n) := by
  refine ⟨cDom, ?_⟩
  dsimp only
  have hμ_pos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n ↦ by positivity
  have hnorm_z : ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin 1)),
      ‖(WithLp.toLp 2 ![((n : ℝ) + 1) ^ ((2 : ℝ) / 3),
        -(((n : ℝ) + 1) ^ ((2 : ℝ) / 3))] : EuclideanSpace ℝ (Fin 2))‖ =
      Real.sqrt 2 * ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) := by
    intro n _
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs, neg_sq]
    have hnn : 0 ≤ ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (hμ_pos n).le _
    rw [← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq hnn]
  have hcube_vol : ∀ n : ℕ,
      ((n : ℝ) + 1)⁻¹ * (Real.sqrt 2 * ((n : ℝ) + 1) ^ ((2 : ℝ) / 3)) ^ 3 =
        ((2 : ℕ) : ℝ) * Real.sqrt (2 : ℕ) * ((n : ℝ) + 1) := by
    intro n
    have hp := hμ_pos n
    have hr3 : (((n : ℝ) + 1) ^ ((2 : ℝ) / 3)) ^ 3 = ((n : ℝ) + 1) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
      norm_num
    have hs3 : (Real.sqrt 2) ^ 3 = (2 : ℝ) * Real.sqrt 2 := by
      calc
        (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
        _ = (2 : ℝ) * Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num)]
    rw [mul_pow, hs3, hr3]
    have hn : (n : ℝ) + 1 ≠ 0 := hp.ne'
    rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) from rfl]
    field_simp
  refine ⟨fun c n ↦ ?_, fun C hC ↦ ?_⟩
  · have hcongr : ∀ u,
        ‖(WithLp.toLp 2 ![((n : ℝ) + 1) ^ ((2 : ℝ) / 3),
          -(((n : ℝ) + 1) ^ ((2 : ℝ) / 3))] : EuclideanSpace ℝ (Fin 2))‖ ^ 3 *
          expIntensity (fun _ : EuclideanSpace ℝ (Fin 1) ↦
            WithLp.toLp 2 ![((n : ℝ) + 1) ^ ((2 : ℝ) / 3), -(((n : ℝ) + 1) ^ ((2 : ℝ) / 3))])
            ((c * Real.sqrt ((2 : ℝ) / ((n : ℝ) + 1))) • WithLp.toLp 2 ![1, 1]) u =
        (Real.sqrt 2 * ((n : ℝ) + 1) ^ ((2 : ℝ) / 3)) ^ 3 := by
      intro u
      rw [hnorm_z n u, expIntensity_apply, inner_smul_left]
      have hin : ⟪(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)),
          WithLp.toLp 2 ![((n : ℝ) + 1) ^ ((2 : ℝ) / 3),
            -(((n : ℝ) + 1) ^ ((2 : ℝ) / 3))]⟫_ℝ = 0 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [hin]
    simp_rw [hcongr]
    rw [setIntegral_const_cDom, hcube_vol n]
  · obtain ⟨M, hM⟩ := exists_nat_gt C
    obtain ⟨n, hnC, hnM⟩ := (hC.and (eventually_ge_atTop (max M 1 ^ 6))).exists
    have hμn_ge : ((max M 1 : ℝ)) ^ 6 ≤ (n : ℝ) + 1 := by
      have hcast : ((max M 1 ^ 6 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnM
      push_cast at hcast
      linarith
    have hmax_pos : (0 : ℝ) < (max M 1 : ℝ) := by positivity
    have hsixth : (max M 1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 6) := by
      calc
        (max M 1 : ℝ) = (((max M 1 : ℝ)) ^ 6) ^ ((1 : ℝ) / 6) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hmax_pos.le]
          norm_num
        _ ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow (by positivity) hμn_ge (by norm_num)
    let r : ℝ := 1 * Real.sqrt ((2 : ℕ) / ((n : ℝ) + 1))
    have hr_pos : 0 < r := by
      dsimp only [r]
      have hp := hμ_pos n
      positivity
    let βdir : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![((n : ℝ) + 1) ^ (-(1 : ℝ) / 2), -(((n : ℝ) + 1) ^ (-(1 : ℝ) / 2))]
    have hβdir_mem : βdir ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [βdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, sq_abs, neg_sq]
      have hp := hμ_pos n
      have hsq : (((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)) ^ 2 = ((n : ℝ) + 1)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le,
          show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      rw [← two_mul, hsq, ← div_eq_mul_inv]
      dsimp only [r]
      rw [one_mul, show ((2 : ℕ) : ℝ) = (2 : ℝ) from rfl]
    have hzbdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ cDom n,
        ‖(WithLp.toLp 2 ![((n : ℝ) + 1) ^ ((2 : ℝ) / 3),
          -(((n : ℝ) + 1) ^ ((2 : ℝ) / 3))] : EuclideanSpace ℝ (Fin 2))‖ ≤ B := by
      refine ⟨Real.sqrt 2 * ((n : ℝ) + 1) ^ ((2 : ℝ) / 3), by positivity, fun u _ ↦ ?_⟩
      exact (hnorm_z n u).le
    have hle_sup := le_cubicIntSup (isBounded_cDom n) (measurableSet_cDom n) hzbdd hβdir_mem
    have hinner_dir : ⟪βdir, (WithLp.toLp 2 ![((n : ℝ) + 1) ^ ((2 : ℝ) / 3),
        -(((n : ℝ) + 1) ^ ((2 : ℝ) / 3))] : EuclideanSpace ℝ (Fin 2))⟫_ℝ =
        2 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 6) := by
      simp only [βdir, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        neg_mul_neg]
      have hp := hμ_pos n
      have hpow : ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2) * ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) =
          ((n : ℝ) + 1) ^ ((1 : ℝ) / 6) := by
        rw [← Real.rpow_add hp]
        norm_num
      linarith
    have hint_dir : (∫ u in cDom n,
        ‖(WithLp.toLp 2 ![((n : ℝ) + 1) ^ ((2 : ℝ) / 3),
          -(((n : ℝ) + 1) ^ ((2 : ℝ) / 3))] : EuclideanSpace ℝ (Fin 2))‖ ^ 3 *
          expIntensity (fun _ : EuclideanSpace ℝ (Fin 1) ↦
            WithLp.toLp 2 ![((n : ℝ) + 1) ^ ((2 : ℝ) / 3), -(((n : ℝ) + 1) ^ ((2 : ℝ) / 3))])
            βdir u) =
        ((2 : ℕ) : ℝ) * Real.sqrt (2 : ℕ) * ((n : ℝ) + 1) *
          Real.exp (2 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 6)) := by
      have hcongr : ∀ u,
          ‖(WithLp.toLp 2 ![((n : ℝ) + 1) ^ ((2 : ℝ) / 3),
            -(((n : ℝ) + 1) ^ ((2 : ℝ) / 3))] : EuclideanSpace ℝ (Fin 2))‖ ^ 3 *
            expIntensity (fun _ : EuclideanSpace ℝ (Fin 1) ↦
              WithLp.toLp 2 ![((n : ℝ) + 1) ^ ((2 : ℝ) / 3), -(((n : ℝ) + 1) ^ ((2 : ℝ) / 3))])
              βdir u =
          (Real.sqrt 2 * ((n : ℝ) + 1) ^ ((2 : ℝ) / 3)) ^ 3 *
            Real.exp (2 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 6)) := by
        intro u
        rw [hnorm_z n u, expIntensity_apply, hinner_dir]
      simp_rw [hcongr]
      rw [setIntegral_const_cDom, ← mul_assoc, hcube_vol n]
    have hexp_gt : C < Real.exp (2 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 6)) := by
      have h1 : C < (max M 1 : ℝ) := lt_of_lt_of_le hM (le_max_left _ _)
      have h2 : (max M 1 : ℝ) < Real.exp (2 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 6)) := by
        have h3 : (max M 1 : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 6) := by linarith
        linarith [Real.add_one_le_exp (2 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 6))]
      linarith
    have hfac_pos : 0 < ((2 : ℕ) : ℝ) * Real.sqrt (2 : ℕ) * ((n : ℝ) + 1) := by
      have hp := hμ_pos n
      positivity
    have hstrict : C * ((2 : ℕ) : ℝ) * Real.sqrt (2 : ℕ) * ((n : ℝ) + 1) <
        ((2 : ℕ) : ℝ) * Real.sqrt (2 : ℕ) * ((n : ℝ) + 1) *
          Real.exp (2 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 6)) := by
      calc
        C * ((2 : ℕ) : ℝ) * Real.sqrt (2 : ℕ) * ((n : ℝ) + 1)
            = (((2 : ℕ) : ℝ) * Real.sqrt (2 : ℕ) * ((n : ℝ) + 1)) * C := by ring
        _ < (((2 : ℕ) : ℝ) * Real.sqrt (2 : ℕ) * ((n : ℝ) + 1)) *
              Real.exp (2 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 6)) :=
            mul_lt_mul_of_pos_left hexp_gt hfac_pos
    rw [hint_dir] at hle_sup
    dsimp only [r] at hle_sup
    linarith

end Papers.arxiv_2305_13470

end
