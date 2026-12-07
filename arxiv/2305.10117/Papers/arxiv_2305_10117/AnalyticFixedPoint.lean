module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Masetti, "A new conjecture
   equivalent to Collatz conjecture", arXiv:2305.10117 (v1), https://arxiv.org/abs/2305.10117.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2305_10117.Defs
public import Papers.arxiv_2305_10117.Verification

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytic Fixed-Point Theory on the Unit Disk and Dirichlet Series

This module formalizes Sections 6 and 7 of Masetti (`arXiv:2305.10117v1`):

1. **Banach space $H^{\infty}(\mathbb{D})$ (`BoundedAnalyticUnitDisk`)**:
   - Bounded holomorphic functions on `Complex.openUnitDisk` (`Metric.ball (0 : ℂ) 1`), built on
     `Complex.openUnitDisk →ᵇ ℂ` (`BoundedContinuousFunction`) with
     `DifferentiableOn ℂ (Function.extend Subtype.val f 0) Complex.openUnitDisk`.
   - Completeness (`CompleteSpace BoundedAnalyticUnitDisk`) proved via closedness in the sup-norm
     and `TendstoLocallyUniformlyOn.differentiableOn`.
2. **Transfer operators $H_1, H_2, H$ and Neumann series (`analyticArrivalFn`)**:
   - Continuous linear operators `opH1`, `opH2`, and `opH wb wf = wb • opH1 + wf • opH2`
     (Eqs. 14–16).
   - Sharp operator norm bounds `‖opH1 g‖ ≤ ‖g‖`, `‖opH2 g‖ ≤ ‖g‖`, exact norm equalities
     `‖opH1‖ = 1` and `‖opH2‖ = 1` (attained on `constOneUnitDisk` and `monomialUnitDisk 1`),
     `‖opH wb wf‖ ≤ ‖wb‖ + ‖wf‖`, and non-commutativity `opH1.comp opH2 ≠ opH2.comp opH1`.
   - Construction of `analyticArrivalFn wb wf k` as the norm-convergent series
     $\sum_{m \ge 0} W_{k,m}(w_b, w_f) z^{d_{k,m}}$ under the sharp Kuczma condition
     `max ‖wb‖ ‖wf‖ < 1` (`main.tex:436`), solving Eq. (9) with sup-norm convergence of
     `iterateApprox wb wf k i`, convergent power-series expansion `HasSum`, derivative
     `deriv (analyticArrivalFnExtend wb wf k) 0 = weightedArrival wb wf k 1`, real-valuedness
     on $(-1, 1)$ for real weights, and equivalence
     `analyticArrivalFPSConjecture_iff_collatzConjecture` with `PaperLib.Nat.CollatzConjecture`
     (Conjecture 4).
   - Under Masetti's Section 6 operator-norm hypothesis `‖wb‖ + ‖wf‖ < 1`, contraction
     `ContractingWith` for `g ↦ opH wb wf g + monomialUnitDisk k`, fixed-point uniqueness,
     operator invertibility `IsUnit (1 - opH wb wf)`, and the Neumann series Eq. (17)
     `Ring.inverse (1 - opH wb wf) = ∑' n, (opH wb wf)^n` and
     `analyticArrivalFn wb wf k = Ring.inverse (1 - opH wb wf) (monomialUnitDisk k)`
     `= ∑' n, (opH wb wf)^n (monomialUnitDisk k)`.
3. **Dirichlet series and local injectivity criterion (Section 7)**:
   - Definition of `arrivalDirichletSeries wb wf k s`, absolute convergence and holomorphicity
     (`DifferentiableOn ℂ`) on `{s : ℂ | 1 < s.re}` via comparison with the real $p$-series
     `∑' n : ℕ, 1 / (n : ℝ) ^ s.re` under `max ‖wb‖ ‖wf‖ < 1`.
   - Local-injectivity derivative lemma `deriv_ne_zero_of_analyticAt_of_injOn`.

## Main declarations

- `Papers.arxiv_2305_10117.boundedAnalyticSubmodule`,
  `Papers.arxiv_2305_10117.BoundedAnalyticUnitDisk`,
  `Papers.arxiv_2305_10117.boundedAnalyticExtend`:
  the Banach space $H^{\infty}(\mathbb{D})$ of bounded analytic functions on the open unit disk.
- `Papers.arxiv_2305_10117.opH1`, `Papers.arxiv_2305_10117.opH2`,
  `Papers.arxiv_2305_10117.opH`, `Papers.arxiv_2305_10117.norm_opH1_eq_one`,
  `Papers.arxiv_2305_10117.norm_opH2_eq_one`, `Papers.arxiv_2305_10117.isUnit_one_sub_opH`,
  `Papers.arxiv_2305_10117.opH1_comp_opH2_ne_opH2_comp_opH1`:
  the transfer operators $H_1, H_2, H$, exact operator norms, invertibility of $I - H$, and
  non-commutativity.
- `Papers.arxiv_2305_10117.analyticArrivalFn`,
  `Papers.arxiv_2305_10117.analyticArrivalFnExtend`,
  `Papers.arxiv_2305_10117.analyticArrivalFn_eq_inv_one_sub_opH`,
  `Papers.arxiv_2305_10117.hasSum_opH_pow_monomialUnitDisk`,
  `Papers.arxiv_2305_10117.hasSum_analyticArrivalFnExtend`,
  `Papers.arxiv_2305_10117.deriv_analyticArrivalFnExtend_zero`,
  `Papers.arxiv_2305_10117.AnalyticArrivalFPSConjecture`,
  `Papers.arxiv_2305_10117.analyticArrivalFPSConjecture_iff_collatzConjecture`:
  the analytic arrival generating function $A_k(z)$, Eq. (17) Neumann series, and equivalence of
  Conjecture 4 with the Collatz conjecture.
- `Papers.arxiv_2305_10117.arrivalDirichletSeries`,
  `Papers.arxiv_2305_10117.differentiableOn_arrivalDirichletSeries`,
  `Papers.arxiv_2305_10117.deriv_ne_zero_of_analyticAt_of_injOn`:
  holomorphicity of the arrival Dirichlet series on $\{\mathrm{Re}(s) > 1\}$ and Conway's
  non-vanishing derivative criterion for locally injective analytic functions.

## Source correspondence

In `main.tex` (`arXiv:2305.10117v1`):

- Section 6, `main.tex:435-436`: Kuczma regime `max ‖wb‖ ‖wf‖ < 1`.
- Eqs. (14)–(16): `BoundedAnalyticUnitDisk`, `opH1`, `opH2`, `opH`, `norm_opH1_eq_one`,
  `norm_opH2_eq_one`.
- Eq. (17) and `main.tex:450-455`: `isUnit_one_sub_opH`, `hasSum_opH_pow_inv`,
  `analyticArrivalFn_eq_inv_one_sub_opH`, `hasSum_opH_pow_monomialUnitDisk`.
- Line 456: `opH1_comp_opH2_ne_opH2_comp_opH1`.
- Eq. (9) and Conjecture 4: `analyticArrivalFn`, `analyticArrivalFnExtend_eq_functional`,
  `hasSum_analyticArrivalFnExtend`, `deriv_analyticArrivalFnExtend_zero`,
  `analyticArrivalFPSConjecture_iff_collatzConjecture`.
- Lines 482–483: `analyticArrivalFnExtend_im_eq_zero`.
- Section 7, line 497 and footnote 3:
  `arrivalDirichletSeries`, `differentiableOn_arrivalDirichletSeries`.
- Line 514 (citing Conway Theorem 7.4): `deriv_ne_zero_of_analyticAt_of_injOn`.
-/

public section

open Filter Metric Set Topology BoundedContinuousFunction
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_10117

/-! ### 1. Banach Space of Bounded Analytic Functions on the Open Unit Disk -/

/-- Zero-extension of `f : Complex.openUnitDisk →ᵇ ℂ` from `Complex.openUnitDisk` to `ℂ`. -/
noncomputable def boundedAnalyticExtend (f : Complex.openUnitDisk →ᵇ ℂ) : ℂ → ℂ :=
  Function.extend Subtype.val f 0

/-- Definitional unfolding of `boundedAnalyticExtend`. -/
lemma boundedAnalyticExtend_def (f : Complex.openUnitDisk →ᵇ ℂ) :
    boundedAnalyticExtend f = Function.extend Subtype.val f 0 := by
  unfold boundedAnalyticExtend; rfl

@[simp]
theorem boundedAnalyticExtend_coe (f : Complex.openUnitDisk →ᵇ ℂ) (z : Complex.openUnitDisk) :
    boundedAnalyticExtend f z = f z :=
  Subtype.val_injective.extend_apply f 0 z

/-- The closed `ℂ`-subspace of `Complex.openUnitDisk →ᵇ ℂ` consisting of bounded continuous
functions whose zero-extension is complex differentiable on `Complex.openUnitDisk`. -/
noncomputable def boundedAnalyticSubmodule : Submodule ℂ (Complex.openUnitDisk →ᵇ ℂ) where
  carrier := {f | DifferentiableOn ℂ (boundedAnalyticExtend f) Complex.openUnitDisk}
  zero_mem' := by
    refine (differentiableOn_const (0 : ℂ)).congr fun z hz ↦ ?_
    exact boundedAnalyticExtend_coe 0 ⟨z, hz⟩
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    refine (hf₁.add hf₂).congr fun z hz ↦ ?_
    rw [boundedAnalyticExtend_coe (f₁ + f₂) ⟨z, hz⟩, Pi.add_apply,
      boundedAnalyticExtend_coe f₁ ⟨z, hz⟩, boundedAnalyticExtend_coe f₂ ⟨z, hz⟩, add_apply]
  smul_mem' c {f} hf := by
    refine (hf.const_mul c).congr fun z hz ↦ ?_
    rw [boundedAnalyticExtend_coe (c • f) ⟨z, hz⟩, boundedAnalyticExtend_coe f ⟨z, hz⟩, smul_apply,
      smul_eq_mul]

/-- The Banach space $H^{\infty}(\mathbb{D})$ of bounded holomorphic functions on
`Complex.openUnitDisk`. -/
noncomputable abbrev BoundedAnalyticUnitDisk := boundedAnalyticSubmodule

/-- Uniform limits of bounded analytic functions on `Complex.openUnitDisk` are analytic. -/
theorem isClosed_boundedAnalyticSubmodule :
    IsClosed (boundedAnalyticSubmodule : Set (Complex.openUnitDisk →ᵇ ℂ)) := by
  rw [isClosed_iff_nhds]
  intro f hf
  have hseq : ∀ n : ℕ, ∃ u ∈ (boundedAnalyticSubmodule : Set (Complex.openUnitDisk →ᵇ ℂ)),
      u ∈ Metric.ball f (1 / ((n : ℝ) + 1)) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨u, hu_ball, hu_mem⟩ := hf _ (Metric.ball_mem_nhds f hpos)
    exact ⟨u, hu_mem, hu_ball⟩
  choose u hu hdist using hseq
  have hlim : Tendsto u atTop (𝓝 f) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ (Metric.mem_ball.mp (hdist n)).trans ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hn_pos]
    have hN' : 1 < ε * (N : ℝ) := by linarith [(div_lt_iff₀ hε).mp hN]
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hunif : TendstoUniformly (fun n ↦ (u n : Complex.openUnitDisk → ℂ)) f atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  have hunifOn : TendstoUniformlyOn (fun n ↦ boundedAnalyticExtend (u n))
      (boundedAnalyticExtend f) atTop Complex.openUnitDisk := by
    rw [tendstoUniformlyOn_iff]
    rw [tendstoUniformly_iff] at hunif
    intro ε hε
    filter_upwards [hunif ε hε] with n hn z hz
    rw [boundedAnalyticExtend_coe f ⟨z, hz⟩, boundedAnalyticExtend_coe (u n) ⟨z, hz⟩]
    exact hn ⟨z, hz⟩
  exact hunifOn.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall hu) Complex.isOpen_openUnitDisk

noncomputable instance instCompleteSpaceBoundedAnalyticUnitDisk :
    CompleteSpace BoundedAnalyticUnitDisk :=
  isClosed_boundedAnalyticSubmodule.completeSpace_coe

/-- Smart constructor packaging a bounded `DifferentiableOn ℂ` function `h : ℂ → ℂ` on
`Complex.openUnitDisk` as an element of `BoundedAnalyticUnitDisk`. -/
noncomputable def mkBoundedAnalytic (h : ℂ → ℂ)
    (hd : DifferentiableOn ℂ h Complex.openUnitDisk) (C : ℝ)
    (hC : ∀ z ∈ Complex.openUnitDisk, ‖h z‖ ≤ C) : BoundedAnalyticUnitDisk :=
  ⟨ofNormedAddCommGroup (fun z : Complex.openUnitDisk ↦ h z)
    (hd.continuousOn.comp_continuous continuous_subtype_val fun z ↦ z.2) C
    (fun z ↦ hC z z.2),
    hd.congr fun z hz ↦ boundedAnalyticExtend_coe _ ⟨z, hz⟩⟩

@[simp]
theorem mkBoundedAnalytic_apply (h : ℂ → ℂ)
    (hd : DifferentiableOn ℂ h Complex.openUnitDisk) (C : ℝ)
    (hC : ∀ z ∈ Complex.openUnitDisk, ‖h z‖ ≤ C) (z : Complex.openUnitDisk) :
    (mkBoundedAnalytic h hd C hC).1 z = h z := by
  unfold mkBoundedAnalytic; rfl

/-! ### 2. Transfer Operators $H_1$, $H_2$, and $H$ on $H^{\infty}(\mathbb{D})$ -/

lemma norm_complex_sqrt_lt_one {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    ‖Complex.sqrt z‖ < 1 := by
  rw [Complex.mem_openUnitDisk_iff] at hz
  have hsq : (Complex.sqrt z) ^ 2 = z := by simp [Complex.sqrt]
  have hnorm_sq : ‖Complex.sqrt z‖ ^ 2 < 1 := by
    rw [← norm_pow, hsq]
    exact hz
  nlinarith [norm_nonneg (Complex.sqrt z)]

lemma hasFPowerSeriesOnBall_of_hasSum_unitDisk {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Complex.openUnitDisk, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 1 := by
  have heball : Metric.eball (0 : ℂ) 1 = Complex.openUnitDisk := by
    simpa [Complex.openUnitDisk_def] using Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1)
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hmem : ((ρ : ℝ) : ℂ) ∈ Complex.openUnitDisk := by
      rw [Complex.mem_openUnitDisk_iff, Complex.norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
      exact_mod_cast hρ
    have hlim : Tendsto (fun n : ℕ ↦ ‖a n * ((ρ : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using (hsum _ hmem).summable.tendsto_cofinite_zero.norm
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
    exact FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ by
      simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ρ.coe_nonneg, Real.norm_of_nonneg (norm_nonneg _)] using
        mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
  exact
    { r_le := hrad
      r_pos := zero_lt_one
      hasSum := fun {y} hy ↦ by
        rw [heball] at hy
        rw [zero_add]
        exact (hsum y hy).congr_fun fun n ↦ by
          rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }

lemma differentiableOn_ball_of_hasSum_unitDisk {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Complex.openUnitDisk, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z)) :
    DifferentiableOn ℂ f Complex.openUnitDisk := by
  have heball : Metric.eball (0 : ℂ) 1 = Complex.openUnitDisk := by
    simpa [Complex.openUnitDisk_def] using Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1)
  rw [← heball]
  exact (hasFPowerSeriesOnBall_of_hasSum_unitDisk hsum).analyticOnNhd.differentiableOn

lemma differentiableOn_even_sqrt_avg (g : BoundedAnalyticUnitDisk) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ (1 / 2 : ℂ) *
        (boundedAnalyticExtend g.1 (Complex.sqrt z) + boundedAnalyticExtend g.1 (-Complex.sqrt z)))
      Complex.openUnitDisk := by
  let c : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n (boundedAnalyticExtend g.1) 0
  refine differentiableOn_ball_of_hasSum_unitDisk (a := fun m : ℕ ↦ c (2 * m)) fun z hz ↦ ?_
  have hs1 : Complex.sqrt z ∈ Metric.ball (0 : ℂ) 1 :=
    Complex.mem_openUnitDisk_iff.mpr (norm_complex_sqrt_lt_one hz)
  have hs2 : -Complex.sqrt z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg]
    exact norm_complex_sqrt_lt_one hz
  have hg_diff : DifferentiableOn ℂ (boundedAnalyticExtend g.1) Complex.openUnitDisk := g.2
  have hg2 : DifferentiableOn ℂ (boundedAnalyticExtend g.1) (Metric.ball (0 : ℂ) 1) :=
    hg_diff.mono (le_of_eq Complex.openUnitDisk_def.symm)
  have h1 : HasSum (fun n : ℕ ↦ c n * (Complex.sqrt z) ^ n)
      (boundedAnalyticExtend g.1 (Complex.sqrt z)) :=
    (Complex.hasSum_taylorSeries_on_ball hg2 hs1).congr_fun fun n ↦ by
      simp only [c, sub_zero, smul_eq_mul]
      ring
  have h2 : HasSum (fun n : ℕ ↦ c n * (-Complex.sqrt z) ^ n)
      (boundedAnalyticExtend g.1 (-Complex.sqrt z)) :=
    (Complex.hasSum_taylorSeries_on_ball hg2 hs2).congr_fun fun n ↦ by
      simp only [c, sub_zero, smul_eq_mul]
      ring
  have havg := (h1.add h2).mul_left (1 / 2 : ℂ)
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := mul_right_injective₀ (by decide)
  refine ((hinj.hasSum_iff ?_).mpr havg).congr_fun fun m ↦ ?_
  · intro n hn
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
    · exact False.elim (hn ⟨m, by dsimp only; omega⟩)
    · have hneg : (-Complex.sqrt z) ^ n = -((Complex.sqrt z) ^ n) :=
        hodd.neg_pow (Complex.sqrt z)
      simp [hneg]
  · have hneg : (-Complex.sqrt z) ^ (2 * m) = (Complex.sqrt z) ^ (2 * m) :=
      (even_two_mul m).neg_pow (Complex.sqrt z)
    have hsq : (Complex.sqrt z) ^ 2 = z := by simp [Complex.sqrt]
    have hpow : (Complex.sqrt z) ^ (2 * m) = z ^ m := by rw [pow_mul, hsq]
    dsimp only [Function.comp_apply]
    rw [hneg, hpow]
    ring

lemma norm_opH1_pointwise (g : BoundedAnalyticUnitDisk) (z : ℂ) (hz : z ∈ Complex.openUnitDisk) :
    ‖(1 / 2 : ℂ) * (boundedAnalyticExtend g.1 (Complex.sqrt z) +
      boundedAnalyticExtend g.1 (-Complex.sqrt z))‖ ≤ ‖g‖ := by
  have hz1 : Complex.sqrt z ∈ Complex.openUnitDisk :=
    Complex.mem_openUnitDisk_iff.mpr (norm_complex_sqrt_lt_one hz)
  have hz2 : -Complex.sqrt z ∈ Complex.openUnitDisk := by
    rw [Complex.mem_openUnitDisk_iff, norm_neg]
    exact norm_complex_sqrt_lt_one hz
  rw [boundedAnalyticExtend_coe g.1 ⟨Complex.sqrt z, hz1⟩,
    boundedAnalyticExtend_coe g.1 ⟨-Complex.sqrt z, hz2⟩]
  have hb1 : ‖g.1 ⟨Complex.sqrt z, hz1⟩‖ ≤ ‖g‖ := g.1.norm_coe_le_norm _
  have hb2 : ‖g.1 ⟨-Complex.sqrt z, hz2⟩‖ ≤ ‖g‖ := g.1.norm_coe_le_norm _
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  calc ‖(1 / 2 : ℂ) * (g.1 ⟨Complex.sqrt z, hz1⟩ + g.1 ⟨-Complex.sqrt z, hz2⟩)‖
      = (1 / 2) * ‖g.1 ⟨Complex.sqrt z, hz1⟩ + g.1 ⟨-Complex.sqrt z, hz2⟩‖ := by
        rw [norm_mul, hhalf]
    _ ≤ (1 / 2) * (‖g.1 ⟨Complex.sqrt z, hz1⟩‖ + ‖g.1 ⟨-Complex.sqrt z, hz2⟩‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1 / 2) * (‖g‖ + ‖g‖) := by linarith
    _ = ‖g‖ := by ring

/-- Raw linear map underlying `opH1`. -/
noncomputable def opH1Linear : BoundedAnalyticUnitDisk →ₗ[ℂ] BoundedAnalyticUnitDisk where
  toFun g := mkBoundedAnalytic
    (fun z ↦ (1 / 2 : ℂ) * (boundedAnalyticExtend g.1 (Complex.sqrt z) +
      boundedAnalyticExtend g.1 (-Complex.sqrt z)))
    (differentiableOn_even_sqrt_avg g) ‖g‖ (norm_opH1_pointwise g)
  map_add' g₁ g₂ := by
    ext z
    have hz1 : Complex.sqrt z ∈ Complex.openUnitDisk :=
      Complex.mem_openUnitDisk_iff.mpr (norm_complex_sqrt_lt_one z.2)
    have hz2 : -Complex.sqrt z ∈ Complex.openUnitDisk := by
      rw [Complex.mem_openUnitDisk_iff, norm_neg]
      exact norm_complex_sqrt_lt_one z.2
    change (1 / 2 : ℂ) * (boundedAnalyticExtend (g₁ + g₂).1 (Complex.sqrt z) +
        boundedAnalyticExtend (g₁ + g₂).1 (-Complex.sqrt z)) =
      (1 / 2 : ℂ) * (boundedAnalyticExtend g₁.1 (Complex.sqrt z) +
        boundedAnalyticExtend g₁.1 (-Complex.sqrt z)) +
      (1 / 2 : ℂ) * (boundedAnalyticExtend g₂.1 (Complex.sqrt z) +
        boundedAnalyticExtend g₂.1 (-Complex.sqrt z))
    rw [boundedAnalyticExtend_coe _ ⟨Complex.sqrt z, hz1⟩,
      boundedAnalyticExtend_coe _ ⟨-Complex.sqrt z, hz2⟩,
      boundedAnalyticExtend_coe _ ⟨Complex.sqrt z, hz1⟩,
      boundedAnalyticExtend_coe _ ⟨-Complex.sqrt z, hz2⟩,
      boundedAnalyticExtend_coe _ ⟨Complex.sqrt z, hz1⟩,
      boundedAnalyticExtend_coe _ ⟨-Complex.sqrt z, hz2⟩]
    simp only [Submodule.coe_add, add_apply]
    ring
  map_smul' c g := by
    ext z
    have hz1 : Complex.sqrt z ∈ Complex.openUnitDisk :=
      Complex.mem_openUnitDisk_iff.mpr (norm_complex_sqrt_lt_one z.2)
    have hz2 : -Complex.sqrt z ∈ Complex.openUnitDisk := by
      rw [Complex.mem_openUnitDisk_iff, norm_neg]
      exact norm_complex_sqrt_lt_one z.2
    change (1 / 2 : ℂ) * (boundedAnalyticExtend (c • g).1 (Complex.sqrt z) +
        boundedAnalyticExtend (c • g).1 (-Complex.sqrt z)) =
      c * ((1 / 2 : ℂ) * (boundedAnalyticExtend g.1 (Complex.sqrt z) +
        boundedAnalyticExtend g.1 (-Complex.sqrt z)))
    rw [boundedAnalyticExtend_coe _ ⟨Complex.sqrt z, hz1⟩,
      boundedAnalyticExtend_coe _ ⟨-Complex.sqrt z, hz2⟩,
      boundedAnalyticExtend_coe _ ⟨Complex.sqrt z, hz1⟩,
      boundedAnalyticExtend_coe _ ⟨-Complex.sqrt z, hz2⟩]
    simp only [SetLike.val_smul, smul_apply, smul_eq_mul]
    ring

/-- The backward averaging operator $(H_1 g)(z) = \frac{1}{2}(g(\sqrt{z}) + g(-\sqrt{z}))$ on
`BoundedAnalyticUnitDisk` (Eq. 14). -/
noncomputable def opH1 : BoundedAnalyticUnitDisk →L[ℂ] BoundedAnalyticUnitDisk :=
  opH1Linear.mkContinuous 1 fun g ↦ by
    rw [one_mul]
    change ‖(opH1Linear g).1‖ ≤ ‖g‖
    rw [BoundedContinuousFunction.norm_le (norm_nonneg g)]
    exact fun z ↦ norm_opH1_pointwise g z z.2

@[simp]
theorem opH1_apply (g : BoundedAnalyticUnitDisk) (z : Complex.openUnitDisk) :
    (opH1 g).1 z = (1 / 2 : ℂ) *
      (boundedAnalyticExtend g.1 (Complex.sqrt z) +
        boundedAnalyticExtend g.1 (-Complex.sqrt z)) := by
  unfold opH1 opH1Linear mkBoundedAnalytic; rfl

lemma norm_cube_lt_one {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    ‖z ^ 3‖ < 1 := by
  rw [Complex.mem_openUnitDisk_iff] at hz
  rw [norm_pow]
  nlinarith [norm_nonneg z, sq_nonneg ‖z‖]

lemma norm_opH2_pointwise (g : BoundedAnalyticUnitDisk) (z : ℂ) (hz : z ∈ Complex.openUnitDisk) :
    ‖(z / 2) * (boundedAnalyticExtend g.1 (z ^ 3) -
      boundedAnalyticExtend g.1 (-z ^ 3))‖ ≤ ‖g‖ := by
  have hz1 : z ^ 3 ∈ Complex.openUnitDisk :=
    Complex.mem_openUnitDisk_iff.mpr (norm_cube_lt_one hz)
  have hz2 : -z ^ 3 ∈ Complex.openUnitDisk := by
    rw [Complex.mem_openUnitDisk_iff, norm_neg]
    exact norm_cube_lt_one hz
  rw [boundedAnalyticExtend_coe g.1 ⟨z ^ 3, hz1⟩,
    boundedAnalyticExtend_coe g.1 ⟨-z ^ 3, hz2⟩]
  have hz_lt : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
  have hb1 : ‖g.1 ⟨z ^ 3, hz1⟩‖ ≤ ‖g‖ := g.1.norm_coe_le_norm _
  have hb2 : ‖g.1 ⟨-z ^ 3, hz2⟩‖ ≤ ‖g‖ := g.1.norm_coe_le_norm _
  have hhalf : ‖z / 2‖ = ‖z‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
  calc ‖(z / 2) * (g.1 ⟨z ^ 3, hz1⟩ - g.1 ⟨-z ^ 3, hz2⟩)‖
      = (‖z‖ / 2) * ‖g.1 ⟨z ^ 3, hz1⟩ - g.1 ⟨-z ^ 3, hz2⟩‖ := by
        rw [norm_mul, hhalf]
    _ ≤ (‖z‖ / 2) * (‖g.1 ⟨z ^ 3, hz1⟩‖ + ‖g.1 ⟨-z ^ 3, hz2⟩‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ (1 / 2) * (‖g‖ + ‖g‖) :=
        mul_le_mul (by linarith) (add_le_add hb1 hb2) (by positivity) (by norm_num)
    _ = ‖g‖ := by ring

/-- Raw linear map underlying `opH2`. -/
noncomputable def opH2Linear : BoundedAnalyticUnitDisk →ₗ[ℂ] BoundedAnalyticUnitDisk where
  toFun g := mkBoundedAnalytic
    (fun z ↦ (z / 2) * (boundedAnalyticExtend g.1 (z ^ 3) -
      boundedAnalyticExtend g.1 (-z ^ 3)))
    (((differentiableOn_id.div_const 2).mul
      ((g.2.comp (differentiable_pow 3).differentiableOn
        fun _ hz ↦ Complex.mem_openUnitDisk_iff.mpr (norm_cube_lt_one hz)).sub
      (g.2.comp (differentiable_pow 3).neg.differentiableOn
        fun _ hz ↦ by
          rw [Complex.mem_openUnitDisk_iff, norm_neg]
          exact norm_cube_lt_one hz))))
    ‖g‖ (norm_opH2_pointwise g)
  map_add' g₁ g₂ := by
    ext z
    have hz1 : (z : ℂ) ^ 3 ∈ Complex.openUnitDisk :=
      Complex.mem_openUnitDisk_iff.mpr (norm_cube_lt_one z.2)
    have hz2 : -((z : ℂ) ^ 3) ∈ Complex.openUnitDisk := by
      rw [Complex.mem_openUnitDisk_iff, norm_neg]
      exact norm_cube_lt_one z.2
    change ((z : ℂ) / 2) * (boundedAnalyticExtend (g₁ + g₂).1 ((z : ℂ) ^ 3) -
        boundedAnalyticExtend (g₁ + g₂).1 (-((z : ℂ) ^ 3))) =
      ((z : ℂ) / 2) * (boundedAnalyticExtend g₁.1 ((z : ℂ) ^ 3) -
        boundedAnalyticExtend g₁.1 (-((z : ℂ) ^ 3))) +
      ((z : ℂ) / 2) * (boundedAnalyticExtend g₂.1 ((z : ℂ) ^ 3) -
        boundedAnalyticExtend g₂.1 (-((z : ℂ) ^ 3)))
    rw [boundedAnalyticExtend_coe _ ⟨(z : ℂ) ^ 3, hz1⟩,
      boundedAnalyticExtend_coe _ ⟨-((z : ℂ) ^ 3), hz2⟩,
      boundedAnalyticExtend_coe _ ⟨(z : ℂ) ^ 3, hz1⟩,
      boundedAnalyticExtend_coe _ ⟨-((z : ℂ) ^ 3), hz2⟩,
      boundedAnalyticExtend_coe _ ⟨(z : ℂ) ^ 3, hz1⟩,
      boundedAnalyticExtend_coe _ ⟨-((z : ℂ) ^ 3), hz2⟩]
    simp only [Submodule.coe_add, add_apply]
    ring
  map_smul' c g := by
    ext z
    have hz1 : (z : ℂ) ^ 3 ∈ Complex.openUnitDisk :=
      Complex.mem_openUnitDisk_iff.mpr (norm_cube_lt_one z.2)
    have hz2 : -((z : ℂ) ^ 3) ∈ Complex.openUnitDisk := by
      rw [Complex.mem_openUnitDisk_iff, norm_neg]
      exact norm_cube_lt_one z.2
    change ((z : ℂ) / 2) * (boundedAnalyticExtend (c • g).1 ((z : ℂ) ^ 3) -
        boundedAnalyticExtend (c • g).1 (-((z : ℂ) ^ 3))) =
      c * (((z : ℂ) / 2) * (boundedAnalyticExtend g.1 ((z : ℂ) ^ 3) -
        boundedAnalyticExtend g.1 (-((z : ℂ) ^ 3))))
    rw [boundedAnalyticExtend_coe _ ⟨(z : ℂ) ^ 3, hz1⟩,
      boundedAnalyticExtend_coe _ ⟨-((z : ℂ) ^ 3), hz2⟩,
      boundedAnalyticExtend_coe _ ⟨(z : ℂ) ^ 3, hz1⟩,
      boundedAnalyticExtend_coe _ ⟨-((z : ℂ) ^ 3), hz2⟩]
    simp only [SetLike.val_smul, smul_apply, smul_eq_mul]
    ring

/-- The forward cubic operator $(H_2 g)(z) = \frac{z}{2}(g(z^3) - g(-z^3))$ on
`BoundedAnalyticUnitDisk` (Eq. 15). -/
noncomputable def opH2 : BoundedAnalyticUnitDisk →L[ℂ] BoundedAnalyticUnitDisk :=
  opH2Linear.mkContinuous 1 fun g ↦ by
    rw [one_mul]
    change ‖(opH2Linear g).1‖ ≤ ‖g‖
    rw [BoundedContinuousFunction.norm_le (norm_nonneg g)]
    exact fun z ↦ norm_opH2_pointwise g z z.2

@[simp]
theorem opH2_apply (g : BoundedAnalyticUnitDisk) (z : Complex.openUnitDisk) :
    (opH2 g).1 z = ((z : ℂ) / 2) *
      (boundedAnalyticExtend g.1 ((z : ℂ) ^ 3) -
        boundedAnalyticExtend g.1 (-((z : ℂ) ^ 3))) := by
  unfold opH2 opH2Linear mkBoundedAnalytic; rfl

/-- The combined weighted transfer operator $H = w_b H_1 + w_f H_2$ on `BoundedAnalyticUnitDisk`
(Eq. 16). -/
noncomputable def opH (wb wf : ℂ) : BoundedAnalyticUnitDisk →L[ℂ] BoundedAnalyticUnitDisk :=
  wb • opH1 + wf • opH2

/-- Operator norm bound `‖opH1 g‖ ≤ ‖g‖`. -/
theorem norm_opH1_apply_le (g : BoundedAnalyticUnitDisk) : ‖opH1 g‖ ≤ ‖g‖ :=
  (opH1.le_opNorm g).trans
    (mul_le_of_le_one_left (norm_nonneg g) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

/-- Operator norm bound `‖opH2 g‖ ≤ ‖g‖`. -/
theorem norm_opH2_apply_le (g : BoundedAnalyticUnitDisk) : ‖opH2 g‖ ≤ ‖g‖ :=
  (opH2.le_opNorm g).trans
    (mul_le_of_le_one_left (norm_nonneg g) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

/-- The constant unit function $z \mapsto 1$ in `BoundedAnalyticUnitDisk`. -/
noncomputable def constOneUnitDisk : BoundedAnalyticUnitDisk :=
  mkBoundedAnalytic (fun _ ↦ 1) (differentiableOn_const 1) 1 (fun _ _ ↦ by simp)

@[simp]
theorem constOneUnitDisk_apply (z : Complex.openUnitDisk) : constOneUnitDisk.1 z = 1 := by
  unfold constOneUnitDisk mkBoundedAnalytic; rfl

/-- Unit norm of `constOneUnitDisk`. -/
theorem norm_constOneUnitDisk : ‖constOneUnitDisk‖ = 1 := by
  have hne : Nonempty Complex.openUnitDisk := ⟨⟨0, mem_ball_self one_pos⟩⟩
  change ‖constOneUnitDisk.1‖ = 1
  have h1 : constOneUnitDisk.1 = 1 := by ext z; simp [constOneUnitDisk_apply]
  rw [h1, norm_one]

/-- Exact norm attainment for `opH1`: `opH1 constOneUnitDisk = constOneUnitDisk` and
`‖opH1 constOneUnitDisk‖ = 1` (so `‖opH1‖ = 1`). -/
theorem norm_opH1_one :
    opH1 constOneUnitDisk = constOneUnitDisk ∧ ‖opH1 constOneUnitDisk‖ = 1 := by
  have h1 : opH1 constOneUnitDisk = constOneUnitDisk := by
    ext z
    have hz1 : Complex.sqrt z ∈ Complex.openUnitDisk :=
      Complex.mem_openUnitDisk_iff.mpr (norm_complex_sqrt_lt_one z.2)
    have hz2 : -Complex.sqrt z ∈ Complex.openUnitDisk := by
      rw [Complex.mem_openUnitDisk_iff, norm_neg]
      exact norm_complex_sqrt_lt_one z.2
    rw [opH1_apply, boundedAnalyticExtend_coe _ ⟨Complex.sqrt z, hz1⟩,
      boundedAnalyticExtend_coe _ ⟨-Complex.sqrt z, hz2⟩]
    simp only [constOneUnitDisk_apply]
    ring
  exact ⟨h1, by rw [h1, norm_constOneUnitDisk]⟩

/-- Exact operator norm of `opH1`: `‖opH1‖ = 1`. -/
theorem norm_opH1_eq_one : ‖opH1‖ = 1 := by
  refine le_antisymm (opH1.opNorm_le_bound zero_le_one fun x ↦ by
    simpa using norm_opH1_apply_le x) ?_
  have h := opH1.le_opNorm constOneUnitDisk
  rw [norm_opH1_one.2, norm_constOneUnitDisk, mul_one] at h
  exact h

/-- The monomial element $z \mapsto z^k$ in `BoundedAnalyticUnitDisk` for `k : ℕ+`. -/
noncomputable def monomialUnitDisk (k : ℕ+) : BoundedAnalyticUnitDisk :=
  mkBoundedAnalytic (fun z : ℂ ↦ z ^ (k : ℕ))
    (differentiable_pow (k : ℕ)).differentiableOn 1 fun z hz ↦ by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg z) (Complex.mem_openUnitDisk_iff.mp hz).le

@[simp]
theorem monomialUnitDisk_apply (k : ℕ+) (z : Complex.openUnitDisk) :
    (monomialUnitDisk k).1 z = (z : ℂ) ^ (k : ℕ) := by
  unfold monomialUnitDisk mkBoundedAnalytic; rfl

/-- Unit norm of `monomialUnitDisk k` for every `k : ℕ+`. -/
theorem norm_monomialUnitDisk (k : ℕ+) : ‖monomialUnitDisk k‖ = 1 := by
  refine le_antisymm ?_ ?_
  · change ‖(monomialUnitDisk k).1‖ ≤ 1
    rw [BoundedContinuousFunction.norm_le zero_le_one]
    intro z
    rw [monomialUnitDisk_apply, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (Complex.mem_openUnitDisk_iff.mp z.2).le
  · have hlim : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) ^ (k : ℕ)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have hc :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine hc.congr fun n ↦ ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      have hbase : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub
      simpa using hbase.pow (k : ℕ)
    refine le_of_tendsto' hlim fun n ↦ ?_
    have hr_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      linarith
    have hr_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    let zr : Complex.openUnitDisk :=
      ⟨((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ), by
        rw [Complex.mem_openUnitDisk_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        exact hr_lt⟩
    have hpt : ‖(monomialUnitDisk k).1 zr‖ ≤ ‖monomialUnitDisk k‖ :=
      (monomialUnitDisk k).1.norm_coe_le_norm zr
    rw [monomialUnitDisk_apply, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le] at hpt
    exact hpt

/-- Exact norm attainment for `opH2`: `opH2 (monomialUnitDisk 1) = monomialUnitDisk 4` and
`‖opH2 (monomialUnitDisk 1)‖ = 1` (so `‖opH2‖ = 1`). -/
theorem norm_opH2_id :
    opH2 (monomialUnitDisk 1) = monomialUnitDisk 4 ∧ ‖opH2 (monomialUnitDisk 1)‖ = 1 := by
  have h4 : opH2 (monomialUnitDisk 1) = monomialUnitDisk 4 := by
    ext z
    have hz1 : (z : ℂ) ^ 3 ∈ Complex.openUnitDisk :=
      Complex.mem_openUnitDisk_iff.mpr (norm_cube_lt_one z.2)
    have hz2 : -((z : ℂ) ^ 3) ∈ Complex.openUnitDisk := by
      rw [Complex.mem_openUnitDisk_iff, norm_neg]
      exact norm_cube_lt_one z.2
    rw [opH2_apply, boundedAnalyticExtend_coe _ ⟨(z : ℂ) ^ 3, hz1⟩,
      boundedAnalyticExtend_coe _ ⟨-((z : ℂ) ^ 3), hz2⟩]
    simp only [monomialUnitDisk_apply, PNat.val_ofNat, pow_one]
    ring
  exact ⟨h4, by rw [h4, norm_monomialUnitDisk]⟩

/-- Exact operator norm of `opH2`: `‖opH2‖ = 1`. -/
theorem norm_opH2_eq_one : ‖opH2‖ = 1 := by
  refine le_antisymm (opH2.opNorm_le_bound zero_le_one fun x ↦ by
    simpa using norm_opH2_apply_le x) ?_
  have h := opH2.le_opNorm (monomialUnitDisk 1)
  rw [norm_opH2_id.2, norm_monomialUnitDisk 1, mul_one] at h
  exact h

/-- Operator norm bound `‖opH wb wf g‖ ≤ (‖wb‖ + ‖wf‖) * ‖g‖`. -/
theorem norm_opH_apply_le (wb wf : ℂ) (g : BoundedAnalyticUnitDisk) :
    ‖opH wb wf g‖ ≤ (‖wb‖ + ‖wf‖) * ‖g‖ := by
  rw [opH, add_apply, smul_apply, smul_apply]
  calc ‖wb • opH1 g + wf • opH2 g‖
      ≤ ‖wb • opH1 g‖ + ‖wf • opH2 g‖ := norm_add_le _ _
    _ = ‖wb‖ * ‖opH1 g‖ + ‖wf‖ * ‖opH2 g‖ := by rw [norm_smul, norm_smul]
    _ ≤ ‖wb‖ * ‖g‖ + ‖wf‖ * ‖g‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_opH1_apply_le g) (norm_nonneg wb))
          (mul_le_mul_of_nonneg_left (norm_opH2_apply_le g) (norm_nonneg wf))
    _ = (‖wb‖ + ‖wf‖) * ‖g‖ := by ring

/-- Operator norm bound `‖opH wb wf‖ ≤ ‖wb‖ + ‖wf‖`. -/
theorem norm_opH_le (wb wf : ℂ) : ‖opH wb wf‖ ≤ ‖wb‖ + ‖wf‖ :=
  (opH wb wf).opNorm_le_bound (add_nonneg (norm_nonneg wb) (norm_nonneg wf))
    (norm_opH_apply_le wb wf)

/-- When `‖wb‖ + ‖wf‖ < 1`, the transfer operator `opH wb wf` is strictly contractive in operator
norm (`‖opH wb wf‖ < 1`). -/
theorem norm_opH_lt_one {wb wf : ℂ} (hw : ‖wb‖ + ‖wf‖ < 1) : ‖opH wb wf‖ < 1 :=
  (norm_opH_le wb wf).trans_lt hw

/-- Invertibility of $I - H$ (`1 - opH wb wf`) in the Banach operator algebra
`BoundedAnalyticUnitDisk →L[ℂ] BoundedAnalyticUnitDisk` when `‖wb‖ + ‖wf‖ < 1`
(Section 6, `main.tex:450`). -/
theorem isUnit_one_sub_opH {wb wf : ℂ} (hw : ‖wb‖ + ‖wf‖ < 1) :
    IsUnit (1 - opH wb wf) :=
  (Units.oneSub (opH wb wf) (norm_opH_lt_one hw)).isUnit

/-- Neumann series expansion $(I - H)^{-1} = \sum_{n \ge 0} H^n$ in operator norm when
`‖wb‖ + ‖wf‖ < 1` (Section 6, `main.tex:450`). -/
theorem hasSum_opH_pow_inv {wb wf : ℂ} (hw : ‖wb‖ + ‖wf‖ < 1) :
    HasSum (fun n : ℕ ↦ (opH wb wf) ^ n) (Ring.inverse (1 - opH wb wf)) :=
  hasSum_geom_series_inverse (opH wb wf) (norm_opH_lt_one hw)

/-- Application of operator powers `((opH wb wf) ^ n) g` equals `n`-fold iteration
`(opH wb wf)^[n] g`. -/
theorem opH_pow_apply (wb wf : ℂ) (n : ℕ) (g : BoundedAnalyticUnitDisk) :
    ((opH wb wf) ^ n) g = (opH wb wf)^[n] g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']

/-- Non-commutativity of $H_1$ and $H_2$: `opH1.comp opH2 ≠ opH2.comp opH1` (line 456). -/
theorem opH1_comp_opH2_ne_opH2_comp_opH1 : opH1.comp opH2 ≠ opH2.comp opH1 := by
  intro heq
  have happ := DFunLike.congr_fun heq (monomialUnitDisk 1)
  have h1 : opH1 (monomialUnitDisk 1) = 0 := by
    ext z
    have hz1 : Complex.sqrt z ∈ Complex.openUnitDisk :=
      Complex.mem_openUnitDisk_iff.mpr (norm_complex_sqrt_lt_one z.2)
    have hz2 : -Complex.sqrt z ∈ Complex.openUnitDisk := by
      rw [Complex.mem_openUnitDisk_iff, norm_neg]
      exact norm_complex_sqrt_lt_one z.2
    rw [opH1_apply, boundedAnalyticExtend_coe _ ⟨Complex.sqrt z, hz1⟩,
      boundedAnalyticExtend_coe _ ⟨-Complex.sqrt z, hz2⟩]
    simp only [monomialUnitDisk_apply, PNat.val_ofNat, pow_one, Submodule.coe_zero, zero_apply]
    ring
  have h2 : opH1 (monomialUnitDisk 4) = monomialUnitDisk 2 := by
    ext z
    have hz1 : Complex.sqrt z ∈ Complex.openUnitDisk :=
      Complex.mem_openUnitDisk_iff.mpr (norm_complex_sqrt_lt_one z.2)
    have hz2 : -Complex.sqrt z ∈ Complex.openUnitDisk := by
      rw [Complex.mem_openUnitDisk_iff, norm_neg]
      exact norm_complex_sqrt_lt_one z.2
    rw [opH1_apply, boundedAnalyticExtend_coe _ ⟨Complex.sqrt z, hz1⟩,
      boundedAnalyticExtend_coe _ ⟨-Complex.sqrt z, hz2⟩]
    simp only [monomialUnitDisk_apply, PNat.val_ofNat]
    have hsq : (Complex.sqrt (z : ℂ)) ^ 2 = (z : ℂ) := by simp [Complex.sqrt]
    calc (1 / 2 : ℂ) * ((Complex.sqrt (z : ℂ)) ^ 4 + (-Complex.sqrt (z : ℂ)) ^ 4)
        = ((Complex.sqrt (z : ℂ)) ^ 2) ^ 2 := by ring
      _ = (z : ℂ) ^ 2 := by rw [hsq]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, norm_opH2_id.1, h2, h1,
    map_zero] at happ
  let zhalf : Complex.openUnitDisk := ⟨(1 / 2 : ℂ), by
    rw [Complex.mem_openUnitDisk_iff]
    norm_num⟩
  have hval := congrArg (fun g : BoundedAnalyticUnitDisk ↦ g.1 zhalf) happ
  simp only [monomialUnitDisk_apply, PNat.val_ofNat, Submodule.coe_zero, zero_apply,
    zhalf] at hval
  norm_num at hval

/-! ### 3. Analytic Series, Contraction Fixed Point $A_k(z)$, and Eq. (17) Neumann Series -/

/-- The affine transfer operator $g \mapsto H(g) + z^k$ on `BoundedAnalyticUnitDisk`. -/
noncomputable def arrivalAffineOp (wb wf : ℂ) (k : ℕ+) (g : BoundedAnalyticUnitDisk) :
    BoundedAnalyticUnitDisk :=
  opH wb wf g + monomialUnitDisk k

/-- For `‖wb‖ + ‖wf‖ < 1`, `arrivalAffineOp wb wf k` is a strict contraction on
`BoundedAnalyticUnitDisk` with Lipschitz constant `‖wb‖ + ‖wf‖ < 1`. -/
theorem contractingWith_arrivalAffineOp {wb wf : ℂ} (hw : ‖wb‖ + ‖wf‖ < 1) (k : ℕ+) :
    ContractingWith (⟨‖wb‖ + ‖wf‖, add_nonneg (norm_nonneg wb) (norm_nonneg wf)⟩ : ℝ≥0)
      (arrivalAffineOp wb wf k) := by
  refine ⟨by exact_mod_cast hw, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
  rw [dist_eq_norm, arrivalAffineOp, arrivalAffineOp, add_sub_add_right_eq_sub, ← map_sub]
  exact (norm_opH_apply_le wb wf (g₁ - g₂)).trans_eq (by rw [dist_eq_norm]; rfl)

/-- Absolute summability in `BoundedAnalyticUnitDisk` of the orbit-weighted monomial series
`∑' m, orbitWeight wb wf k m • monomialUnitDisk (departureSeq k m)` under the sharp Kuczma
condition `max ‖wb‖ ‖wf‖ < 1`. -/
theorem summable_orbitWeight_smul_monomialUnitDisk {wb wf : ℂ}
    (hw : max ‖wb‖ ‖wf‖ < 1) (k : ℕ+) :
    Summable (fun m : ℕ ↦ orbitWeight wb wf k m • monomialUnitDisk (departureSeq k m)) := by
  have hmax0 : 0 ≤ max ‖wb‖ ‖wf‖ := le_trans (norm_nonneg wb) (le_max_left _ _)
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hmax0 hw) fun m ↦ ?_
  rw [norm_smul, norm_monomialUnitDisk, mul_one]
  exact norm_orbitWeight_le wb wf k m

/-- The bounded analytic generating function $A_k \in H^{\infty}(\mathbb{D})$ solving Eq. (9),
defined via the norm-convergent orbit series for `max ‖wb‖ ‖wf‖ < 1` (Kuczma regime,
`main.tex:436`) and `0` outside that parameter regime. -/
noncomputable def analyticArrivalFn (wb wf : ℂ) (k : ℕ+) : BoundedAnalyticUnitDisk :=
  if _hw : max ‖wb‖ ‖wf‖ < 1 then
    ∑' m : ℕ, orbitWeight wb wf k m • monomialUnitDisk (departureSeq k m)
  else 0

/-- The zero-extended function $A_k : \mathbb{C} \to \mathbb{C}$ corresponding to
`analyticArrivalFn wb wf k`. -/
noncomputable def analyticArrivalFnExtend (wb wf : ℂ) (k : ℕ+) : ℂ → ℂ :=
  boundedAnalyticExtend (analyticArrivalFn wb wf k).1

/-- `analyticArrivalFnExtend wb wf k` is complex differentiable on `Complex.openUnitDisk`. -/
theorem differentiableOn_analyticArrivalFnExtend (wb wf : ℂ) (k : ℕ+) :
    DifferentiableOn ℂ (analyticArrivalFnExtend wb wf k) Complex.openUnitDisk :=
  (analyticArrivalFn wb wf k).2

/-- `analyticArrivalFnExtend wb wf k` is analytic on `Complex.openUnitDisk`. -/
theorem analyticOnNhd_analyticArrivalFnExtend (wb wf : ℂ) (k : ℕ+) :
    AnalyticOnNhd ℂ (analyticArrivalFnExtend wb wf k) Complex.openUnitDisk :=
  (differentiableOn_analyticArrivalFnExtend wb wf k).analyticOnNhd Complex.isOpen_openUnitDisk

private lemma iterate_arrivalAffineOp_apply (wb wf : ℂ) (k : ℕ+) (i : ℕ)
    (z : Complex.openUnitDisk) :
    ((arrivalAffineOp wb wf k)^[i] (monomialUnitDisk k)).1 z = iterateApprox wb wf k i z := by
  induction i generalizing z with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', iterateApprox_succ, functionalStep_def]
    have h1 : Complex.sqrt (z : ℂ) ∈ Complex.openUnitDisk :=
      Complex.mem_openUnitDisk_iff.mpr (norm_complex_sqrt_lt_one z.2)
    have h2 : -Complex.sqrt (z : ℂ) ∈ Complex.openUnitDisk := by
      rw [Complex.mem_openUnitDisk_iff, norm_neg]
      exact norm_complex_sqrt_lt_one z.2
    have h3 : (z : ℂ) ^ 3 ∈ Complex.openUnitDisk :=
      Complex.mem_openUnitDisk_iff.mpr (norm_cube_lt_one z.2)
    have h4 : -((z : ℂ) ^ 3) ∈ Complex.openUnitDisk := by
      rw [Complex.mem_openUnitDisk_iff, norm_neg]
      exact norm_cube_lt_one z.2
    let gi := (arrivalAffineOp wb wf k)^[i] (monomialUnitDisk k)
    have heq : (arrivalAffineOp wb wf k gi).1 z =
        wb * ((1 / 2 : ℂ) * (boundedAnalyticExtend gi.1 (Complex.sqrt z) +
          boundedAnalyticExtend gi.1 (-Complex.sqrt z))) +
        wf * (((z : ℂ) / 2) * (boundedAnalyticExtend gi.1 ((z : ℂ) ^ 3) -
          boundedAnalyticExtend gi.1 (-((z : ℂ) ^ 3)))) +
        (z : ℂ) ^ (k : ℕ) := by
      simp [arrivalAffineOp, opH, add_apply, SetLike.val_smul, smul_apply, smul_eq_mul]
    rw [heq, boundedAnalyticExtend_coe _ ⟨Complex.sqrt z, h1⟩,
      boundedAnalyticExtend_coe _ ⟨-Complex.sqrt z, h2⟩,
      boundedAnalyticExtend_coe _ ⟨(z : ℂ) ^ 3, h3⟩,
      boundedAnalyticExtend_coe _ ⟨-((z : ℂ) ^ 3), h4⟩]
    simp only [gi, ih]
    ring

/-- Exact orbit-sum identity for the `i`-th affine iterate in `BoundedAnalyticUnitDisk`. -/
theorem iterate_arrivalAffineOp_eq_sum (wb wf : ℂ) (k : ℕ+) (i : ℕ) :
    (arrivalAffineOp wb wf k)^[i] (monomialUnitDisk k) =
      ∑ m ∈ Finset.range (i + 1),
        orbitWeight wb wf k m • monomialUnitDisk (departureSeq k m) := by
  ext z
  rw [iterate_arrivalAffineOp_apply, iterateApprox_eq_sum]
  simp only [Submodule.coe_sum, FunLike.coe_sum, Finset.sum_apply,
    SetLike.val_smul, smul_apply, smul_eq_mul, monomialUnitDisk_apply]

/-- Exact $H$-power partial-sum identity for the `i`-th affine iterate:
`(arrivalAffineOp wb wf k)^[i] (monomialUnitDisk k) = ∑ n ≤ i, H^n (monomialUnitDisk k)`. -/
theorem iterate_arrivalAffineOp_eq_sum_opH (wb wf : ℂ) (k : ℕ+) (i : ℕ) :
    (arrivalAffineOp wb wf k)^[i] (monomialUnitDisk k) =
      ∑ n ∈ Finset.range (i + 1), ((opH wb wf) ^ n) (monomialUnitDisk k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    dsimp only [arrivalAffineOp]
    rw [map_sum, add_comm]
    conv_rhs => rw [Finset.sum_range_succ', add_comm]
    have h0 : ((opH wb wf) ^ 0) (monomialUnitDisk k) = monomialUnitDisk k := by simp
    rw [h0]
    exact congrArg (monomialUnitDisk k + ·) (Finset.sum_congr rfl fun n _ ↦ by
      rw [pow_succ', mul_apply_eq_comp])

/-- Sup-norm convergence of the polynomial iterates `iterateApprox wb wf k i` to
`analyticArrivalFn wb wf k` on `Complex.openUnitDisk` when `max ‖wb‖ ‖wf‖ < 1`. -/
theorem tendsto_iterateApprox_analyticArrivalFn {wb wf : ℂ} (hw : max ‖wb‖ ‖wf‖ < 1) (k : ℕ+) :
    Tendsto (fun i : ℕ ↦ (arrivalAffineOp wb wf k)^[i] (monomialUnitDisk k))
      atTop (𝓝 (analyticArrivalFn wb wf k)) := by
  rw [analyticArrivalFn, dite_eq_left hw]
  simp_rw [iterate_arrivalAffineOp_eq_sum]
  exact (summable_orbitWeight_smul_monomialUnitDisk hw k).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)

/-- For `max ‖wb‖ ‖wf‖ < 1`, `analyticArrivalFn wb wf k` is a fixed point of
`g ↦ opH wb wf g + monomialUnitDisk k`. -/
theorem analyticArrivalFn_eq_fixedPt {wb wf : ℂ} (hw : max ‖wb‖ ‖wf‖ < 1) (k : ℕ+) :
    analyticArrivalFn wb wf k = opH wb wf (analyticArrivalFn wb wf k) + monomialUnitDisk k := by
  have hlim := tendsto_iterateApprox_analyticArrivalFn hw k
  have hlim_succ :
      Tendsto (fun i : ℕ ↦ (arrivalAffineOp wb wf k)^[i + 1] (monomialUnitDisk k))
        atTop (𝓝 (analyticArrivalFn wb wf k)) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hcont : Continuous (arrivalAffineOp wb wf k) :=
    (opH wb wf).continuous.add continuous_const
  have hlim_app :
      Tendsto
        (fun i : ℕ ↦ arrivalAffineOp wb wf k ((arrivalAffineOp wb wf k)^[i] (monomialUnitDisk k)))
        atTop (𝓝 (arrivalAffineOp wb wf k (analyticArrivalFn wb wf k))) :=
    (hcont.tendsto _).comp hlim
  simp_rw [Function.iterate_succ_apply'] at hlim_succ
  exact tendsto_nhds_unique hlim_succ hlim_app

/-- Uniqueness of the fixed point in `BoundedAnalyticUnitDisk` when `‖wb‖ + ‖wf‖ < 1`. -/
theorem analyticArrivalFn_unique {wb wf : ℂ} (hw : ‖wb‖ + ‖wf‖ < 1) (k : ℕ+)
    {g : BoundedAnalyticUnitDisk} (hg : g = opH wb wf g + monomialUnitDisk k) :
    g = analyticArrivalFn wb wf k := by
  have hw_max : max ‖wb‖ ‖wf‖ < 1 := max_lt
    ((le_add_of_nonneg_right (norm_nonneg wf)).trans_lt hw)
    ((le_add_of_nonneg_left (norm_nonneg wb)).trans_lt hw)
  have h1 := (contractingWith_arrivalAffineOp hw k).fixedPoint_unique hg.symm
  have h2 := (contractingWith_arrivalAffineOp hw k).fixedPoint_unique
    (analyticArrivalFn_eq_fixedPt hw_max k).symm
  exact h1.trans h2.symm

/-- **Eq. (17) (`(I - H)^{-1}` representation, `main.tex:450-455`)**: for `‖wb‖ + ‖wf‖ < 1`,
$A_k = (I - H)^{-1} (z \mapsto z^k)$ in `BoundedAnalyticUnitDisk`. -/
theorem analyticArrivalFn_eq_inv_one_sub_opH {wb wf : ℂ} (hw : ‖wb‖ + ‖wf‖ < 1) (k : ℕ+) :
    analyticArrivalFn wb wf k = Ring.inverse (1 - opH wb wf) (monomialUnitDisk k) := by
  have hw_max : max ‖wb‖ ‖wf‖ < 1 := max_lt
    ((le_add_of_nonneg_right (norm_nonneg wf)).trans_lt hw)
    ((le_add_of_nonneg_left (norm_nonneg wb)).trans_lt hw)
  have hfix := analyticArrivalFn_eq_fixedPt hw_max k
  have hsub : (1 - opH wb wf) (analyticArrivalFn wb wf k) = monomialUnitDisk k := by
    rw [sub_apply, one_apply_eq_self, sub_eq_iff_eq_add, add_comm]
    exact hfix
  obtain ⟨u, hu⟩ := isUnit_one_sub_opH hw
  rw [← hsub, ← hu, Ring.inverse_unit, ← mul_apply_eq_comp, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_apply_eq_self]

/-- **Eq. (17) (Neumann series expansion in $H^{\infty}(\mathbb{D})$, `main.tex:450-455`)**:
for `‖wb‖ + ‖wf‖ < 1`, $A_k = \sum_{n \ge 0} H^n (z \mapsto z^k)$ in `BoundedAnalyticUnitDisk`. -/
theorem hasSum_opH_pow_monomialUnitDisk {wb wf : ℂ} (hw : ‖wb‖ + ‖wf‖ < 1) (k : ℕ+) :
    HasSum (fun n : ℕ ↦ ((opH wb wf) ^ n) (monomialUnitDisk k)) (analyticArrivalFn wb wf k) := by
  rw [analyticArrivalFn_eq_inv_one_sub_opH hw k]
  exact (hasSum_opH_pow_inv hw).map
    (ContinuousLinearMap.apply ℂ BoundedAnalyticUnitDisk (monomialUnitDisk k))
    (ContinuousLinearMap.apply ℂ BoundedAnalyticUnitDisk (monomialUnitDisk k)).continuous

/-- **Eq. (17) (pointwise Neumann series on $\mathbb{D}$)**: for `‖wb‖ + ‖wf‖ < 1` and
`z ∈ Complex.openUnitDisk`, $A_k(z) = \sum_{n \ge 0} (H^n (w \mapsto w^k))(z)$. -/
theorem hasSum_opH_pow_monomialUnitDisk_apply {wb wf : ℂ} (hw : ‖wb‖ + ‖wf‖ < 1) (k : ℕ+)
    (z : Complex.openUnitDisk) :
    HasSum (fun n : ℕ ↦ (((opH wb wf) ^ n) (monomialUnitDisk k)).1 z)
      (analyticArrivalFnExtend wb wf k z) := by
  let evalZ : BoundedAnalyticUnitDisk →L[ℂ] ℂ :=
    (BoundedContinuousFunction.evalCLM ℂ z).comp (Submodule.subtypeL _)
  rw [analyticArrivalFnExtend, boundedAnalyticExtend_coe _ z]
  exact (hasSum_opH_pow_monomialUnitDisk hw k).map evalZ evalZ.continuous

/-- Pointwise functional equation Eq. (9) on `Complex.openUnitDisk` under `max ‖wb‖ ‖wf‖ < 1`:
$$A_k(z) = \frac{w_b}{2}\big(A_k(\sqrt{z}) + A_k(-\sqrt{z})\big) +
  \frac{w_f}{2} z \big(A_k(z^3) - A_k(-z^3)\big) + z^k.$$ -/
theorem analyticArrivalFnExtend_eq_functional {wb wf : ℂ} (hw : max ‖wb‖ ‖wf‖ < 1) (k : ℕ+)
    {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    analyticArrivalFnExtend wb wf k z =
      functionalStep wb wf k (analyticArrivalFnExtend wb wf k) z := by
  have hfp := congrArg (fun g : BoundedAnalyticUnitDisk ↦ g.1 ⟨z, hz⟩)
    (analyticArrivalFn_eq_fixedPt hw k)
  rw [analyticArrivalFnExtend, boundedAnalyticExtend_coe _ ⟨z, hz⟩, hfp]
  simp [opH, add_apply, SetLike.val_smul, smul_apply, smul_eq_mul, functionalStep_def]
  ring

/-- Pointwise convergence `iterateApprox wb wf k i z → analyticArrivalFnExtend wb wf k z` on
`Complex.openUnitDisk` when `max ‖wb‖ ‖wf‖ < 1`. -/
theorem tendsto_iterateApprox_apply {wb wf : ℂ} (hw : max ‖wb‖ ‖wf‖ < 1) (k : ℕ+)
    {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    Tendsto (fun i : ℕ ↦ iterateApprox wb wf k i z) atTop
      (𝓝 (analyticArrivalFnExtend wb wf k z)) := by
  let zpt : Complex.openUnitDisk := ⟨z, hz⟩
  have heval : Continuous (fun g : BoundedAnalyticUnitDisk ↦ g.1 zpt) :=
    (BoundedContinuousFunction.evalCLM ℂ zpt).continuous.comp continuous_subtype_val
  have hlim := (heval.tendsto (analyticArrivalFn wb wf k)).comp
    (tendsto_iterateApprox_analyticArrivalFn hw k)
  rw [analyticArrivalFnExtend, boundedAnalyticExtend_coe _ zpt]
  refine hlim.congr fun i ↦ ?_
  exact iterate_arrivalAffineOp_apply wb wf k i zpt

/-- Convergent power-series expansion of `analyticArrivalFnExtend wb wf k` on
`Complex.openUnitDisk` when `max ‖wb‖ ‖wf‖ < 1`:
$$A_k(z) = \sum_{n=1}^{\infty} a_{k,n}(w_b, w_f) \, z^n.$$ -/
theorem hasSum_analyticArrivalFnExtend {wb wf : ℂ} (hw : max ‖wb‖ ‖wf‖ < 1) (k : ℕ+)
    {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    HasSum (fun n : ℕ+ ↦ weightedArrival wb wf k n * z ^ (n : ℕ))
      (analyticArrivalFnExtend wb wf k z) := by
  have hz_lt : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
  have hz_le : ‖z‖ ≤ 1 := hz_lt.le
  let r : ℝ := max ‖wb‖ ‖wf‖
  have hr_nonneg : 0 ≤ r := le_trans (norm_nonneg wb) (le_max_left _ _)
  have hterm_le : ∀ m : ℕ,
      ‖orbitWeight wb wf k m * z ^ (departureSeq k m : ℕ)‖ ≤ r ^ m := fun m ↦ by
    rw [norm_mul, norm_pow]
    have hzpow : ‖z‖ ^ (departureSeq k m : ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_le
    calc ‖orbitWeight wb wf k m‖ * ‖z‖ ^ (departureSeq k m : ℕ)
        ≤ r ^ m * 1 := mul_le_mul (norm_orbitWeight_le wb wf k m) hzpow
          (pow_nonneg (norm_nonneg z) _) (pow_nonneg hr_nonneg m)
      _ = r ^ m := mul_one _
  have hsum_orbit : Summable (fun m : ℕ ↦ orbitWeight wb wf k m * z ^ (departureSeq k m : ℕ)) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one hr_nonneg hw) hterm_le
  have hlim_partial : Tendsto (fun i : ℕ ↦ iterateApprox wb wf k i z) atTop
      (𝓝 (∑' m : ℕ, orbitWeight wb wf k m * z ^ (departureSeq k m : ℕ))) := by
    have hps := hsum_orbit.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine hps.congr fun i ↦ ?_
    exact (iterateApprox_eq_sum wb wf k i z).symm
  have htsum_orbit_eq : (∑' m : ℕ, orbitWeight wb wf k m * z ^ (departureSeq k m : ℕ)) =
      analyticArrivalFnExtend wb wf k z :=
    tendsto_nhds_unique hlim_partial (tendsto_iterateApprox_apply hw k hz)
  let C : ℝ := (1 - r)⁻¹
  have hC_nonneg : 0 ≤ C := inv_nonneg.mpr (by linarith)
  have hsum_pnat : Summable (fun n : ℕ+ ↦ weightedArrival wb wf k n * z ^ (n : ℕ)) := by
    refine Summable.of_norm_bounded
      (((summable_geometric_of_lt_one (norm_nonneg z) hz_lt).mul_left C).subtype
        (fun m : ℕ ↦ 0 < m)) fun n ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul (norm_weightedArrival_le hw k n) le_rfl
      (pow_nonneg (norm_nonneg z) _) hC_nonneg
  have hfib := hsum_orbit.hasSum.tsum_fiberwise (departureSeq k)
  have hfiber_eq : ∀ n : ℕ+,
      (∑' m : departureSeq k ⁻¹' {n},
        orbitWeight wb wf k m.1 * z ^ (departureSeq k m.1 : ℕ)) =
      weightedArrival wb wf k n * z ^ (n : ℕ) := by
    intro n
    have hsub : (∑' m : departureSeq k ⁻¹' {n},
        orbitWeight wb wf k m.1 * z ^ (departureSeq k m.1 : ℕ)) =
        ∑' m : ℕ, (departureSeq k ⁻¹' {n}).indicator
          (fun m ↦ orbitWeight wb wf k m * z ^ (departureSeq k m : ℕ)) m :=
      tsum_subtype (departureSeq k ⁻¹' {n})
        (fun m ↦ orbitWeight wb wf k m * z ^ (departureSeq k m : ℕ))
    rw [hsub, weightedArrival_def, ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    classical
    rw [Set.indicator_apply]
    by_cases hm : departureSeq k m = n
    · have hmem : m ∈ departureSeq k ⁻¹' {n} := hm
      rw [ite_eq_left hmem, ite_eq_left hm, hm]
    · have hnmem : m ∉ departureSeq k ⁻¹' {n} := hm
      rw [ite_eq_right hnmem, ite_eq_right hm, zero_mul]
  have htsum_eq : (∑' n : ℕ+, weightedArrival wb wf k n * z ^ (n : ℕ)) =
      analyticArrivalFnExtend wb wf k z := by
    simp_rw [← hfiber_eq]
    rw [hfib.tsum_eq, htsum_orbit_eq]
  rw [← htsum_eq]
  exact hsum_pnat.hasSum

/-- First derivative at the origin: $A'_k(0) = a_{k,1}(w_b, w_f)$ whenever `max ‖wb‖ ‖wf‖ < 1`. -/
theorem deriv_analyticArrivalFnExtend_zero {wb wf : ℂ} (hw : max ‖wb‖ ‖wf‖ < 1) (k : ℕ+) :
    deriv (analyticArrivalFnExtend wb wf k) 0 = weightedArrival wb wf k 1 := by
  let a : ℕ → ℂ := fun n ↦
    if hn : 0 < n then weightedArrival wb wf k ⟨n, hn⟩ else 0
  have hsum_nat : ∀ z ∈ Complex.openUnitDisk,
      HasSum (fun n : ℕ ↦ a n * z ^ n) (analyticArrivalFnExtend wb wf k z) := by
    intro z hz
    have hsp := hasSum_analyticArrivalFnExtend hw k hz
    have hinj : Function.Injective (fun n : ℕ+ ↦ (n : ℕ)) := PNat.coe_injective
    refine (hinj.hasSum_iff ?_).mp (hsp.congr_fun fun n ↦ ?_)
    · intro m hm
      by_cases hpos : 0 < m
      · exact False.elim (hm ⟨⟨m, hpos⟩, rfl⟩)
      · simp [a, hpos]
    · dsimp only [Function.comp_apply, a]
      rw [dite_eq_left n.pos]
      exact congrArg (fun m ↦ weightedArrival wb wf k m * z ^ (n : ℕ)) (Subtype.ext rfl)
  have hderiv := (hasFPowerSeriesOnBall_of_hasSum_unitDisk hsum_nat).hasFPowerSeriesAt.deriv
  rw [FormalMultilinearSeries.ofScalars_apply_eq, pow_one, smul_eq_mul, mul_one] at hderiv
  simpa [a] using hderiv

/-- **Conjecture 4**: for every starting state $k \in \mathbb{N}^+$,
the derivative at the origin of the analytic arrival generating function $A_k(z)$ is nonzero. -/
def AnalyticArrivalFPSConjecture (wb wf : ℝ) : Prop :=
  ∀ k : ℕ+, deriv (analyticArrivalFnExtend (wb : ℂ) (wf : ℂ) k) 0 ≠ 0

/-- Definitional unfolding of `AnalyticArrivalFPSConjecture`. -/
lemma analyticArrivalFPSConjecture_def (wb wf : ℝ) :
    AnalyticArrivalFPSConjecture wb wf ↔
      ∀ k : ℕ+, deriv (analyticArrivalFnExtend (wb : ℂ) (wf : ℂ) k) 0 ≠ 0 := by
  unfold AnalyticArrivalFPSConjecture; rfl

/-- **Equivalence with the Collatz conjecture**: for strictly positive real weights $w_b, w_f > 0$
with $\max(w_b, w_f) < 1$ (i.e. $w_b < 1$ and $w_f < 1$), `AnalyticArrivalFPSConjecture wb wf`
holds if and only if `PaperLib.Nat.CollatzConjecture` holds. -/
theorem analyticArrivalFPSConjecture_iff_collatzConjecture {wb wf : ℝ} (hwb : 0 < wb)
    (hwf : 0 < wf) (hw : max wb wf < 1) :
    AnalyticArrivalFPSConjecture wb wf ↔ PaperLib.Nat.CollatzConjecture := by
  have hnorm : max ‖(wb : ℂ)‖ ‖(wf : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hwb.le, Real.norm_of_nonneg hwf.le] using hw
  rw [analyticArrivalFPSConjecture_def, PaperLib.Nat.collatzConjecture_iff_pnat]
  refine forall_congr' fun k ↦ ?_
  rw [deriv_analyticArrivalFnExtend_zero hnorm k]
  exact weightedArrival_ne_zero_iff hwb hwf hw k 1

/-- Real-valuedness on $(-1, 1)$ (lines 482–483): for real weights $w_b, w_f \in \mathbb{R}$ with
`max ‖(wb : ℂ)‖ ‖(wf : ℂ)‖ < 1` and any real $x \in (-1, 1)$, $A_k(x) \in \mathbb{R}$. -/
theorem analyticArrivalFnExtend_im_eq_zero {wb wf : ℝ} (hw : max ‖(wb : ℂ)‖ ‖(wf : ℂ)‖ < 1)
    (k : ℕ+) {x : ℝ} (hx : |x| < 1) :
    (analyticArrivalFnExtend (wb : ℂ) (wf : ℂ) k (x : ℂ)).im = 0 := by
  have hx_mem : (x : ℂ) ∈ Complex.openUnitDisk := by
    rw [Complex.mem_openUnitDisk_iff, Complex.norm_real, Real.norm_eq_abs]
    exact hx
  have hlim := (Complex.continuous_im.tendsto _).comp (tendsto_iterateApprox_apply hw k hx_mem)
  have hconst : (fun i : ℕ ↦ (iterateApprox (wb : ℂ) (wf : ℂ) k i (x : ℂ)).im) = fun _ ↦ 0 := by
    ext i
    exact iterateApprox_im_eq_zero wb wf k i x
  rw [Function.comp_def, hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-! ### 4. Arrival Dirichlet Series and Local Injectivity Criterion -/

/-- The arrival Dirichlet series $D_k(s) := \sum_{n=1}^{\infty} a_{k,n}(w_b, w_f) n^{-s}$
(Section 7, line 497). -/
noncomputable def arrivalDirichletSeries (wb wf : ℂ) (k : ℕ+) (s : ℂ) : ℂ :=
  ∑' n : ℕ+, weightedArrival wb wf k n * ((n : ℕ) : ℂ) ^ (-s)

/-- Definitional unfolding of `arrivalDirichletSeries`. -/
lemma arrivalDirichletSeries_def (wb wf : ℂ) (k : ℕ+) (s : ℂ) :
    arrivalDirichletSeries wb wf k s =
      ∑' n : ℕ+, weightedArrival wb wf k n * ((n : ℕ) : ℂ) ^ (-s) := by
  unfold arrivalDirichletSeries; rfl

/-- Absolute convergence of `arrivalDirichletSeries` on the half-plane $\{\mathrm{Re}(s) > 1\}$
via comparison with the real $p$-series $\sum_{n \ge 1} n^{-\mathrm{Re}(s)}$. -/
theorem summable_norm_arrivalDirichletSeries_term {wb wf : ℂ} (hw : max ‖wb‖ ‖wf‖ < 1)
    (k : ℕ+) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ+ ↦ ‖weightedArrival wb wf k n * ((n : ℕ) : ℂ) ^ (-s)‖) := by
  let C : ℝ := (1 - max ‖wb‖ ‖wf‖)⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (by linarith)
  have hp : Summable (fun m : ℕ ↦ 1 / (m : ℝ) ^ s.re) :=
    Real.summable_one_div_nat_rpow.mpr hs
  have hp_pnat : Summable (fun n : ℕ+ ↦ C * (1 / ((n : ℕ) : ℝ) ^ s.re)) :=
    (hp.mul_left C).subtype (fun m : ℕ ↦ 0 < m)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hp_pnat
  rw [norm_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr n.pos),
    Complex.neg_re, Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div]
  exact mul_le_mul_of_nonneg_right (norm_weightedArrival_le hw k n) (by positivity)

/-- Summability of `arrivalDirichletSeries` terms on $\{\mathrm{Re}(s) > 1\}$. -/
theorem summable_arrivalDirichletSeries_term {wb wf : ℂ} (hw : max ‖wb‖ ‖wf‖ < 1)
    (k : ℕ+) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ+ ↦ weightedArrival wb wf k n * ((n : ℕ) : ℂ) ^ (-s)) :=
  (summable_norm_arrivalDirichletSeries_term hw k hs).of_norm

/-- Holomorphicity of `arrivalDirichletSeries wb wf k` on the open half-plane
$\{s \in \mathbb{C} : \mathrm{Re}(s) > 1\}$ (Section 7, footnote 3). -/
theorem differentiableOn_arrivalDirichletSeries {wb wf : ℂ} (hw : max ‖wb‖ ‖wf‖ < 1) (k : ℕ+) :
    DifferentiableOn ℂ (arrivalDirichletSeries wb wf k) {s : ℂ | 1 < s.re} := by
  intro s₀ hs₀
  rw [Set.mem_ofPred_eq] at hs₀
  let σ₀ : ℝ := (1 + s₀.re) / 2
  have hσ₀_gt : 1 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_lt : σ₀ < s₀.re := by dsimp [σ₀]; linarith
  let U : Set ℂ := {s : ℂ | σ₀ < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hs₀U : s₀ ∈ U := hσ₀_lt
  let C : ℝ := (1 - max ‖wb‖ ‖wf‖)⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (by linarith)
  let u : ℕ+ → ℝ := fun n ↦ C * (1 / ((n : ℕ) : ℝ) ^ σ₀)
  have hu : Summable u :=
    ((Real.summable_one_div_nat_rpow.mpr hσ₀_gt).mul_left C).subtype (fun m : ℕ ↦ 0 < m)
  have hterm_diff : ∀ n : ℕ+,
      DifferentiableOn ℂ (fun s : ℂ ↦ weightedArrival wb wf k n * ((n : ℕ) : ℂ) ^ (-s)) U := by
    intro n
    have hne : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp n.pos)
    exact ((differentiable_id.neg.const_cpow (Or.inl hne)).const_mul _).differentiableOn
  have hterm_bound : ∀ (n : ℕ+) (s : ℂ), s ∈ U →
      ‖weightedArrival wb wf k n * ((n : ℕ) : ℂ) ^ (-s)‖ ≤ u n := by
    intro n s hs
    rw [Set.mem_ofPred_eq] at hs
    rw [norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr n.pos),
      Complex.neg_re, Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div]
    have hn1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    have hrpow_le : ((n : ℕ) : ℝ) ^ σ₀ ≤ ((n : ℕ) : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le hn1 hs.le
    have hdiv_le : 1 / ((n : ℕ) : ℝ) ^ s.re ≤ 1 / ((n : ℕ) : ℝ) ^ σ₀ :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr n.pos) _) hrpow_le
    exact mul_le_mul (norm_weightedArrival_le hw k n) hdiv_le (by positivity) hC
  have hdiffU : DifferentiableOn ℂ (arrivalDirichletSeries wb wf k) U :=
    Complex.differentiableOn_tsum_of_summable_norm hu hterm_diff hU_open hterm_bound
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hs₀U)).differentiableWithinAt

/-- **Local injectivity derivative criterion (Conway, Chapter IV, Theorem 7.4; Section 7,
line 514)**: if $f : \mathbb{C} \to \mathbb{C}$ is complex analytic at $z_0$ and injective on a
neighborhood $U \in \mathcal{N}(z_0)$, then $f'(z_0) \ne 0$. -/
theorem deriv_ne_zero_of_analyticAt_of_injOn {f : ℂ → ℂ} {z₀ : ℂ} {U : Set ℂ}
    (hf : AnalyticAt ℂ f z₀) (hU : U ∈ 𝓝 z₀) (hinj : Set.InjOn f U) :
    deriv f z₀ ≠ 0 := by
  intro hderiv
  obtain ⟨R, hR0, hRU⟩ := Metric.mem_nhds_iff.mp hU
  have hnot_const : ¬ ∀ᶠ z in 𝓝 z₀, f z = f z₀ := by
    intro hconst
    obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp hconst
    let δ : ℝ := min R r / 2
    have hδ0 : 0 < δ := half_pos (lt_min hR0 hr0)
    have hδR : δ < R := (half_lt_self (lt_min hR0 hr0)).trans_le (min_le_left R r)
    have hδr : δ < r := (half_lt_self (lt_min hR0 hr0)).trans_le (min_le_right R r)
    let z₁ : ℂ := z₀ + (δ : ℂ)
    have hz₁_dist : dist z₁ z₀ = δ := by
      simp [z₁, dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
    have hz₁_U : z₁ ∈ U := hRU (by rw [Metric.mem_ball, hz₁_dist]; exact hδR)
    have hz₀_U : z₀ ∈ U := hRU (Metric.mem_ball_self hR0)
    have hz₁_ne : z₁ ≠ z₀ := by
      intro heq
      rw [heq, dist_self] at hz₁_dist
      linarith
    have hfeq : f z₁ = f z₀ := hr (by rw [Metric.mem_ball, hz₁_dist]; exact hδr)
    exact hz₁_ne (hinj hz₁_U hz₀_U hfeq)
  let g : ℂ → ℂ := fun z ↦ f z - f z₀
  have hg : AnalyticAt ℂ g z₀ := hf.sub analyticAt_const
  obtain ⟨p, hp⟩ := hg
  have hp_ne : p ≠ 0 := by
    intro hp0
    apply hnot_const
    filter_upwards [hp.locally_zero_iff.mpr hp0] with z hz
    exact sub_eq_zero.mp hz
  let m : ℕ := p.order
  let h : ℂ → ℂ := (Function.swap dslope z₀)^[m] g
  have hh_anal : AnalyticAt ℂ h z₀ := ⟨_, hp.has_fpower_series_iterate_dslope_fslope m⟩
  have hh0 : h z₀ ≠ 0 := hp.iterate_dslope_fslope_ne_zero hp_ne
  have hm_ne0 : m ≠ 0 := by
    intro hm0
    have hp0_ne := p.apply_order_ne_zero hp_ne
    rw [show p.order = 0 from hm0] at hp0_ne
    have hg0 : g z₀ = 0 := sub_self (f z₀)
    have hcoeff0 : p.coeff 0 = g z₀ := hp.coeff_zero 1
    exact hp0_ne (FormalMultilinearSeries.coeff_eq_zero.mp (hcoeff0.trans hg0))
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt
    have hm1 : m = 1 := by omega
    have hfac : ∀ z : ℂ, g z = (z - z₀) * h z := fun z ↦ by
      simpa [m, hm1, h] using hp.eq_pow_order_mul_iterate_dslope z
    have hdg : deriv g z₀ = h z₀ := by
      have heq : g = (fun z : ℂ ↦ z - z₀) * h := funext hfac
      rw [heq]
      have hd1 : HasDerivAt (fun z : ℂ ↦ z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀
      have hd2 : HasDerivAt h (deriv h z₀) z₀ := hh_anal.differentiableAt.hasDerivAt
      simpa using (hd1.mul hd2).deriv
    have hdg0 : deriv g z₀ = 0 := by
      have heq : g = fun z ↦ f z - f z₀ := rfl
      rw [heq, deriv_sub_const]
      exact hderiv
    exact hh0 (hdg.symm.trans hdg0)
  let c : ℂ := Complex.exp (Complex.log (h z₀) / (m : ℂ))
  have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne0
  have hcm : c ^ m = h z₀ := by
    dsimp only [c]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hm_c, Complex.exp_log hh0]
  let q : ℂ → ℂ := fun z ↦ (h z₀)⁻¹ * h z
  have hq_anal : AnalyticAt ℂ q z₀ := analyticAt_const.mul hh_anal
  have hq0 : q z₀ = 1 := inv_mul_cancel₀ hh0
  have hq_slit : q ⁻¹' Complex.slitPlane ∈ 𝓝 z₀ :=
    hq_anal.continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds (hq0 ▸ Complex.one_mem_slitPlane))
  let φ : ℂ → ℂ := fun z ↦ c * Complex.exp (Complex.log (q z) / (m : ℂ))
  have hφ_anal : AnalyticAt ℂ φ z₀ := by
    obtain ⟨W, hW_sub, hW_open, hz₀W⟩ := _root_.mem_nhds_iff.mp hq_slit
    obtain ⟨W', hW'_sub, hW'_open, hz₀W'⟩ :=
      _root_.mem_nhds_iff.mp ((isOpen_analyticAt ℂ q).eventually_mem hq_anal)
    have hdiff : DifferentiableOn ℂ φ (W ∩ W') := fun z hz ↦ by
      have hqz_slit : q z ∈ Complex.slitPlane := hW_sub hz.1
      have hqz_diff : DifferentiableAt ℂ q z := (hW'_sub hz.2).differentiableAt
      exact ((hqz_diff.clog hqz_slit).div_const _).cexp.const_mul c |>.differentiableWithinAt
    exact (hdiff.analyticOnNhd (hW_open.inter hW'_open)) z₀ ⟨hz₀W, hz₀W'⟩
  have hφ0 : φ z₀ = c := by simp [φ, hq0]
  have hφ_ne0 : φ z₀ ≠ 0 := hφ0 ▸ Complex.exp_ne_zero _
  let ψ : ℂ → ℂ := (fun z : ℂ ↦ z - z₀) * φ
  have hψ_anal : AnalyticAt ℂ ψ z₀ := (analyticAt_id.sub analyticAt_const).mul hφ_anal
  have hψ0 : ψ z₀ = 0 := by simp [ψ]
  have hψ_deriv : HasStrictDerivAt ψ (φ z₀) z₀ := by
    have hd : HasDerivAt ψ (φ z₀) z₀ := by
      have hd1 : HasDerivAt (fun z : ℂ ↦ z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀
      have hd2 : HasDerivAt φ (deriv φ z₀) z₀ := hφ_anal.differentiableAt.hasDerivAt
      simpa [ψ] using hd1.mul hd2
    exact hψ_anal.hasStrictDerivAt.congr_deriv hd.deriv
  let V : Set ℂ := U ∩ (q ⁻¹' Complex.slitPlane)
  have hV : V ∈ 𝓝 z₀ := Filter.inter_mem hU hq_slit
  let e := (hψ_deriv.hasStrictFDerivAt_equiv hφ_ne0).toOpenPartialHomeomorph ψ
  have himg_nhds : ψ '' V ∈ 𝓝 (0 : ℂ) := by
    rw [← hψ0]
    exact e.image_mem_nhds (HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _) hV
  obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.mem_nhds_iff.mp himg_nhds
  let w : ℂ := ((δ / 2 : ℝ) : ℂ)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hw_ball : w ∈ Metric.ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    have harg : (2 * Real.pi * Complex.I / (m : ℂ)) =
        (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hωw_ball : ω * w ∈ Metric.ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, norm_mul, hω_norm, one_mul]
    exact mem_ball_zero_iff.mp hw_ball
  obtain ⟨z₁, hz₁V, hz₁_eq⟩ := hδ_sub hw_ball
  obtain ⟨z₂, hz₂V, hz₂_eq⟩ := hδ_sub hωw_ball
  have hω_ne1 : ω ≠ 1 := by
    intro h1
    dsimp only [ω] at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hkm : (1 : ℂ) = (k : ℂ) * (m : ℂ) := by
      have hmul := congrArg (· * (m : ℂ)) hk
      rw [div_mul_cancel₀ _ hm_c] at hmul
      have hmul' : (1 : ℂ) * (2 * Real.pi * Complex.I) =
          ((k : ℂ) * (m : ℂ)) * (2 * Real.pi * Complex.I) := by
        linear_combination hmul
      exact mul_right_cancel₀ h2piI hmul'
    have hkm_int : (1 : ℤ) = k * (m : ℤ) := by exact_mod_cast hkm
    have hk_pos : 0 < k := by nlinarith
    have hm_int : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_ge2
    nlinarith
  have hw_ne0 : w ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hz₁_ne_z₂ : z₁ ≠ z₂ := by
    intro heq
    have hweq : w = ω * w := hz₁_eq.symm.trans (heq ▸ hz₂_eq)
    exact hω_ne1 (mul_right_cancel₀ hw_ne0 (one_mul w |>.trans hweq).symm)
  have hψ_pow : ∀ z ∈ V, (ψ z) ^ m = f z - f z₀ := by
    intro z hz
    have hqz_ne : q z ≠ 0 := Complex.slitPlane_ne_zero hz.2
    have hφm : (φ z) ^ m = h z := by
      dsimp only [φ, q]
      rw [mul_pow, hcm, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hm_c, Complex.exp_log hqz_ne,
        mul_inv_cancel_left₀ hh0]
    have hg_eq : g z = (z - z₀) ^ m * h z := by
      simpa [m, h] using hp.eq_pow_order_mul_iterate_dslope z
    calc (ψ z) ^ m = (z - z₀) ^ m * (φ z) ^ m := mul_pow _ _ m
      _ = (z - z₀) ^ m * h z := by rw [hφm]
      _ = g z := hg_eq.symm
      _ = f z - f z₀ := rfl
  have hωm : ω ^ m = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hm_c, Complex.exp_two_pi_mul_I]
  have hf_eq : f z₁ = f z₂ := by
    have h1 := hψ_pow z₁ hz₁V
    have h2 := hψ_pow z₂ hz₂V
    rw [hz₁_eq] at h1
    rw [hz₂_eq, mul_pow, hωm, one_mul] at h2
    exact sub_left_inj.mp (h1.symm.trans h2)
  exact hz₁_ne_z₂ (hinj hz₁V.1 hz₂V.1 hf_eq)

end Papers.arxiv_2305_10117
