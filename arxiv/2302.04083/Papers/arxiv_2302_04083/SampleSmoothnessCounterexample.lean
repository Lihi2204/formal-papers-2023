module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Shi, Li Shen, Kang Wei, Yan Sun, Bo
   Yuan, Xueqian Wang, Dacheng Tao, "Improving the Model Consistency of Decentralized Federated
   Learning", arXiv:2302.04083 (v1), https://arxiv.org/abs/2302.04083. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04083.SampleMoments

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Calculus.Gradient

/-!
# Counterexample: Expected Smoothness Without Samplewise Smoothness

Concrete counterexample showing that Lipschitz gradient smoothness of the expected client
objectives `IsLipschitzSmooth (localObj 𝒟 F) L`, single-point bounded variance
`HasBoundedVariance 𝒟 F σ_l σ_g`, consensus initialization `IsConsensusInit x₀`, a valid gossip
matrix `IsGossipMatrix G W`, and the step-size condition `η * K * L ≤ 1 / 10` do not imply the
local SAM drift bound when samplewise smoothness `IsSampleLipschitzSmooth F L` is omitted,
refuting the literal statement of Lemma `\label{y_x_delta}` in `arXiv:2302.04083v1`.

## Main declarations

* `Papers.arxiv_2302_04083.counterexample_unsmooth_samples_local_drift`: for fixed `L = 1`,
  `σ_g = 0`, `ρ = 1`, `K = 2`, `Q = 1`, `η = 1 / 20`, there exists a fixed `σ_l > 0` (`σ_l = 20`)
  such that for every bound `M : ℝ`, a single-client (`m = 1`) symmetric mean-zero random
  construction on `EuclideanSpace ℝ (Fin d)` satisfies all standing expected-smoothness,
  homogeneity, single-point bounded-variance, and IID sampling assumptions while both
  `localIterMSE` and `perturbedLocalIterMSE` at `(t, k) = (0, 1)` strictly exceed `M`.
* `Papers.arxiv_2302_04083.counterexample_printed_local_drift_without_sample_smoothness`:
  explicit specialization falsifying the literal printed local SAM drift inequality when
  samplewise Lipschitz smoothness is omitted.

## Source correspondence

From `main.tex` (`arXiv:2302.04083v1`):

* Assumption `\label{Lipschitzian_gradient}` (`main.tex:358-363`) and Lemma `\label{y_x_delta}`
  (`main.tex:799-853`): `counterexample_unsmooth_samples_local_drift`,
  `counterexample_printed_local_drift_without_sample_smoothness`.

## Formalization notes

In `arXiv:2302.04083v1`, Assumption `\label{Lipschitzian_gradient}` (`main.tex:360-363`) states
`L`-smoothness only for the expected objectives `f_i`, whereas the proof of Lemma
`\label{y_x_delta}` (`main.tex:822`) invokes `L`-Lipschitz gradients for individual stochastic
samples `F_i(·; ξ)`. See `Papers/arxiv_2302_04083/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_04083

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix RealInnerProductSpace BigOperators Topology ENNReal

/-! ### 1. Cubic cutoff bump on `[0, 1/4]` -/

section CutoffBump

private def cutoffBump (u : ℝ) : ℝ :=
  (max 0 (1 - 4 * u)) ^ 3

private def cutoffBumpDeriv (u : ℝ) : ℝ :=
  -12 * (max 0 (1 - 4 * u)) ^ 2

private theorem cutoffBump_zero : cutoffBump 0 = 1 := by
  norm_num [cutoffBump]

private theorem cutoffBump_eq_zero {u : ℝ} (hu : 1 / 4 ≤ u) : cutoffBump u = 0 := by
  have hle : 1 - 4 * u ≤ 0 := by linarith
  simp [cutoffBump, max_eq_left hle]

private theorem cutoffBumpDeriv_eq_zero {u : ℝ} (hu : 1 / 4 ≤ u) : cutoffBumpDeriv u = 0 := by
  have hle : 1 - 4 * u ≤ 0 := by linarith
  simp [cutoffBumpDeriv, max_eq_left hle]

private theorem cutoffBump_nonneg (u : ℝ) : 0 ≤ cutoffBump u := by
  unfold cutoffBump
  exact pow_nonneg (le_max_left 0 _) 3

private theorem cutoffBump_le_one {u : ℝ} (hu : 0 ≤ u) : cutoffBump u ≤ 1 := by
  have h0 : 0 ≤ max (0 : ℝ) (1 - 4 * u) := le_max_left 0 _
  have h1 : max (0 : ℝ) (1 - 4 * u) ≤ 1 := max_le zero_le_one (by linarith)
  simpa [cutoffBump] using pow_le_one₀ h0 h1

private theorem abs_cutoffBumpDeriv_le {u : ℝ} (hu : 0 ≤ u) : |cutoffBumpDeriv u| ≤ 12 := by
  have h0 : 0 ≤ max (0 : ℝ) (1 - 4 * u) := le_max_left 0 _
  have h1 : max (0 : ℝ) (1 - 4 * u) ≤ 1 := max_le zero_le_one (by linarith)
  have hsq : (max (0 : ℝ) (1 - 4 * u)) ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  rw [cutoffBumpDeriv, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 12),
    abs_of_nonneg (sq_nonneg _)]
  linarith

private theorem hasDerivAt_cutoffBump (u : ℝ) :
    HasDerivAt cutoffBump (cutoffBumpDeriv u) u := by
  have hpoly : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (1 - 4 * s) ^ 3) (-12 * (1 - 4 * t) ^ 2) t := by
    intro t
    have hin : HasDerivAt (fun s : ℝ ↦ 1 - 4 * s) (-4) t := by
      have h1 := ((hasDerivAt_id' t).const_mul (4 : ℝ)).const_sub (1 : ℝ)
      simpa using h1
    have hp : HasDerivAt (fun s : ℝ ↦ (1 - 4 * s) ^ 3) ((3 : ℕ) * (1 - 4 * t) ^ 2 * (-4)) t :=
      hin.pow 3
    exact hp.congr_deriv (by push_cast; ring)
  rcases lt_trichotomy u (1 / 4) with hlt | rfl | hgt
  · have hev : cutoffBump =ᶠ[𝓝 u] fun s : ℝ ↦ (1 - 4 * s) ^ 3 := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      have hpos : (0 : ℝ) ≤ 1 - 4 * s := by linarith [mem_Iio.mp hs]
      simp [cutoffBump, max_eq_right hpos]
    have hderiv : cutoffBumpDeriv u = -12 * (1 - 4 * u) ^ 2 := by
      have hpos : (0 : ℝ) ≤ 1 - 4 * u := by linarith
      simp [cutoffBumpDeriv, max_eq_right hpos]
    rw [hderiv]
    exact (hpoly u).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt cutoffBump 0 (Iic (1 / 4 : ℝ)) (1 / 4) := by
      have h0 : HasDerivWithinAt (fun s : ℝ ↦ (1 - 4 * s) ^ 3) 0 (Iic (1 / 4 : ℝ)) (1 / 4) := by
        simpa using (hpoly (1 / 4 : ℝ)).hasDerivWithinAt
      refine h0.congr (fun s hs ↦ ?_) (by norm_num [cutoffBump])
      have hpos : (0 : ℝ) ≤ 1 - 4 * s := by linarith [mem_Iic.mp hs]
      simp [cutoffBump, max_eq_right hpos]
    have hright : HasDerivWithinAt cutoffBump 0 (Ici (1 / 4 : ℝ)) (1 / 4) := by
      have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Ici (1 / 4 : ℝ)) (1 / 4) :=
        hasDerivWithinAt_const _ _ _
      refine h0.congr (fun s hs ↦ ?_) (by norm_num [cutoffBump])
      exact cutoffBump_eq_zero (mem_Ici.mp hs)
    have huniv : Iic (1 / 4 : ℝ) ∪ Ici (1 / 4 : ℝ) = univ := by
      ext t; simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]; exact le_total t (1 / 4)
    have hd := hleft.union hright
    rw [huniv] at hd
    have hderiv0 : cutoffBumpDeriv (1 / 4) = 0 := cutoffBumpDeriv_eq_zero le_rfl
    rw [hderiv0]
    exact hd.hasDerivAt univ_mem
  · have hev : cutoffBump =ᶠ[𝓝 u] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact cutoffBump_eq_zero (mem_Ioi.mp hs).le
    rw [cutoffBumpDeriv_eq_zero hgt.le]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

end CutoffBump

/-! ### 2. Euclidean gradient helpers and disjoint-ball bump potentials -/

section EuclideanBumps

private abbrev EN (N : ℕ) := EuclideanSpace ℝ (Fin N)

private def basisVec {N : ℕ} (r : Fin N) : EN N :=
  EuclideanSpace.single r 1

private def sgnBool (b : Bool) : ℝ :=
  if b then 1 else -1

private theorem sgnBool_abs (b : Bool) : |sgnBool b| = 1 := by
  cases b <;> norm_num [sgnBool]

private theorem sgnBool_sq (b : Bool) : sgnBool b ^ 2 = 1 := by
  cases b <;> norm_num [sgnBool]

private theorem basisVec_ofLp {N : ℕ} (r j : Fin N) :
    (basisVec r).ofLp j = if j = r then 1 else 0 := by
  by_cases hj : j = r
  · subst hj; simp [basisVec]
  · simp [basisVec, hj]

private theorem norm_basisVec {N : ℕ} (r : Fin N) : ‖basisVec r‖ = 1 := by
  simp [basisVec]

private theorem separation_signed_basisVec {N : ℕ} {r₁ r₂ : Fin N} {b₁ b₂ : Bool}
    (hne : (r₁, b₁) ≠ (r₂, b₂)) :
    1 ≤ ‖sgnBool b₁ • basisVec r₁ - sgnBool b₂ • basisVec r₂‖ := by
  let v := sgnBool b₁ • basisVec r₁ - sgnBool b₂ • basisVec r₂
  by_cases hr : r₁ = r₂
  · subst hr
    have hb : b₁ ≠ b₂ := fun h ↦ hne (congrArg (r₁, ·) h)
    have hcoord : |v.ofLp r₁| = 2 := by
      cases b₁ <;> cases b₂ <;> simp_all [v, sgnBool, basisVec_ofLp] <;> norm_num
    have hle : |v.ofLp r₁| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v r₁
    linarith
  · have hsum_ge : (v.ofLp r₁) ^ 2 + (v.ofLp r₂) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsub : ({r₁, r₂} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ ↦ sq_nonneg (v.ofLp j))
      rw [Finset.sum_pair hr] at hle
      simpa [Real.norm_eq_abs, sq_abs] using hle
    have hc1 : (v.ofLp r₁) ^ 2 = 1 := by
      simp [v, basisVec_ofLp, hr, sgnBool_sq]
    have hc2 : (v.ofLp r₂) ^ 2 = 1 := by
      have hr' : r₂ ≠ r₁ := Ne.symm hr
      simp [v, basisVec_ofLp, hr', sgnBool_sq]
    have hsq : 1 ≤ ‖v‖ ^ 2 := by linarith
    nlinarith [norm_nonneg v]

private theorem hasGradientAt_add {N : ℕ} {f g : EN N → ℝ} {f' g' x : EN N}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  refine (hf.add hg).congr_fderiv ?_
  ext v; simp

private theorem hasGradientAt_const_mul {N : ℕ} {f : EN N → ℝ} {f' x : EN N} (c : ℝ)
    (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  refine (hf.const_smul c).congr_fderiv ?_
  ext v; simp

private theorem hasGradientAt_mul {N : ℕ} {f g : EN N → ℝ} {f' g' x : EN N}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y * g y) (f x • g' + g x • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  refine (hf.mul hg).congr_fderiv ?_
  ext v; simp

private theorem hasGradientAt_coord {N : ℕ} (r : Fin N) (x : EN N) :
    HasGradientAt (fun y : EN N ↦ y.ofLp r) (basisVec r) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let Lr : EN N →L[ℝ] ℝ := EuclideanSpace.proj r
  refine (Lr.hasFDerivAt (x := x)).congr_fderiv ?_
  ext v
  simp [Lr, basisVec, EuclideanSpace.inner_single_left]

private def phiTerm {N : ℕ} (c : EN N) (a : ℝ) (r : Fin N) (x : EN N) : ℝ :=
  cutoffBump (‖x - c‖ ^ 2) * (x.ofLp r - a)

private def phiTermGrad {N : ℕ} (c : EN N) (a : ℝ) (r : Fin N) (x : EN N) : EN N :=
  cutoffBump (‖x - c‖ ^ 2) • basisVec r +
    (2 * cutoffBumpDeriv (‖x - c‖ ^ 2) * (x.ofLp r - a)) • (x - c)

private theorem hasGradientAt_phiTerm {N : ℕ} (c : EN N) (a : ℝ) (r : Fin N) (x : EN N) :
    HasGradientAt (phiTerm c a r) (phiTermGrad c a r x) x := by
  have hnorm : HasGradientAt (fun y : EN N ↦ ‖y - c‖ ^ 2) ((2 : ℝ) • (x - c)) x :=
    TauCeti.hasGradientAt_norm_sq_sub c x
  have h1 : HasGradientAt (fun y : EN N ↦ cutoffBump (‖y - c‖ ^ 2))
      ((2 * cutoffBumpDeriv (‖x - c‖ ^ 2)) • (x - c)) x := by
    have hcomp := HasDerivAt.comp_hasGradientAt (g := fun y : EN N ↦ ‖y - c‖ ^ 2)
      (hasDerivAt_cutoffBump (‖x - c‖ ^ 2)) hnorm
    have hsmul : cutoffBumpDeriv (‖x - c‖ ^ 2) • ((2 : ℝ) • (x - c)) =
        (2 * cutoffBumpDeriv (‖x - c‖ ^ 2)) • (x - c) := by
      rw [smul_smul, mul_comm]
    rwa [hsmul] at hcomp
  have h2 : HasGradientAt (fun y : EN N ↦ y.ofLp r - a) (basisVec r) x := by
    have hsub : (fun y : EN N ↦ y.ofLp r - a) = fun y ↦ y.ofLp r + (-a) := by
      ext y; ring
    have hc : HasGradientAt (fun _ : EN N ↦ -a) 0 x := hasGradientAt_const x (-a)
    rw [hsub]
    simpa using hasGradientAt_add (hasGradientAt_coord r x) hc
  have hmul := hasGradientAt_mul h1 h2
  have heq : cutoffBump (‖x - c‖ ^ 2) • basisVec r +
      (x.ofLp r - a) • (2 * cutoffBumpDeriv (‖x - c‖ ^ 2)) • (x - c) =
      phiTermGrad c a r x := by
    rw [phiTermGrad, smul_smul, mul_comm (x.ofLp r - a)]
  rwa [heq] at hmul

private theorem phiTermGrad_eq_zero_of_ge {N : ℕ} {c : EN N} {a : ℝ} {r : Fin N} {x : EN N}
    (hge : 1 / 4 ≤ ‖x - c‖ ^ 2) :
    phiTermGrad c a r x = 0 := by
  simp [phiTermGrad, cutoffBump_eq_zero hge, cutoffBumpDeriv_eq_zero hge]

private theorem phiTermGrad_at_center {N : ℕ} (c : EN N) (r : Fin N) :
    phiTermGrad c (c.ofLp r) r c = basisVec r := by
  simp [phiTermGrad, cutoffBump_zero]

private theorem norm_phiTermGrad_le {N : ℕ} (c : EN N) (r : Fin N) (x : EN N) :
    ‖phiTermGrad c (c.ofLp r) r x‖ ≤ 7 := by
  rcases le_or_gt (1 / 4 : ℝ) (‖x - c‖ ^ 2) with hge | hlt
  · rw [phiTermGrad_eq_zero_of_ge hge, norm_zero]; norm_num
  · have hn_le : ‖x - c‖ ≤ 1 / 2 := by
      nlinarith [norm_nonneg (x - c)]
    have hcoord_le : |x.ofLp r - c.ofLp r| ≤ 1 / 2 := by
      have hle : |(x - c).ofLp r| ≤ ‖x - c‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) r
      rw [PiLp.sub_apply] at hle
      exact hle.trans hn_le
    have hb_le : cutoffBump (‖x - c‖ ^ 2) ≤ 1 := cutoffBump_le_one (sq_nonneg _)
    have hb_nn : 0 ≤ cutoffBump (‖x - c‖ ^ 2) := cutoffBump_nonneg _
    have hd_le : |cutoffBumpDeriv (‖x - c‖ ^ 2)| ≤ 12 := abs_cutoffBumpDeriv_le (sq_nonneg _)
    have htri := norm_add_le (cutoffBump (‖x - c‖ ^ 2) • basisVec r)
      ((2 * cutoffBumpDeriv (‖x - c‖ ^ 2) * (x.ofLp r - c.ofLp r)) • (x - c))
    rw [norm_smul, norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs, abs_of_nonneg hb_nn,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    have hprod1 : |cutoffBumpDeriv (‖x - c‖ ^ 2)| * |x.ofLp r - c.ofLp r| ≤ 6 := by
      nlinarith [abs_nonneg (cutoffBumpDeriv (‖x - c‖ ^ 2)), abs_nonneg (x.ofLp r - c.ofLp r)]
    have hprod2 :
        2 * |cutoffBumpDeriv (‖x - c‖ ^ 2)| * |x.ofLp r - c.ofLp r| * ‖x - c‖ ≤ 6 := by
      nlinarith [norm_nonneg (x - c)]
    change ‖cutoffBump (‖x - c‖ ^ 2) • basisVec r +
      (2 * cutoffBumpDeriv (‖x - c‖ ^ 2) * (x.ofLp r - c.ofLp r)) • (x - c)‖ ≤ 7
    linarith

private def coordBump {N : ℕ} (r : Fin N) (x : EN N) : ℝ :=
  (1 / 8 : ℝ) * phiTerm 0 0 r x +
    Real.sqrt N * phiTerm (basisVec r) 1 r x +
    Real.sqrt N * phiTerm (-basisVec r) (-1) r x

private def coordBumpGrad {N : ℕ} (r : Fin N) (x : EN N) : EN N :=
  (1 / 8 : ℝ) • phiTermGrad 0 0 r x +
    Real.sqrt N • phiTermGrad (basisVec r) 1 r x +
    Real.sqrt N • phiTermGrad (-basisVec r) (-1) r x

private theorem hasGradientAt_coordBump {N : ℕ} (r : Fin N) (x : EN N) :
    HasGradientAt (coordBump r) (coordBumpGrad r x) x := by
  have h0 := hasGradientAt_const_mul (1 / 8 : ℝ) (hasGradientAt_phiTerm 0 0 r x)
  have h1 := hasGradientAt_const_mul (Real.sqrt N) (hasGradientAt_phiTerm (basisVec r) 1 r x)
  have h2 := hasGradientAt_const_mul (Real.sqrt N) (hasGradientAt_phiTerm (-basisVec r) (-1) r x)
  exact hasGradientAt_add (hasGradientAt_add h0 h1) h2

private def samplePotential {N : ℕ} (_ : Fin 1) (x : EN N) (z : Fin N × Bool) : ℝ :=
  sgnBool z.2 * coordBump z.1 x

private theorem hasGradientAt_samplePotential {N : ℕ} (i : Fin 1) (x : EN N) (z : Fin N × Bool) :
    HasGradientAt (fun y : EN N ↦ samplePotential i y z) (sgnBool z.2 • coordBumpGrad z.1 x) x :=
  hasGradientAt_const_mul (sgnBool z.2) (hasGradientAt_coordBump z.1 x)

private theorem sampleGrad_samplePotential {N : ℕ} (i : Fin 1) (x : EN N) (z : Fin N × Bool) :
    sampleGrad samplePotential i x z = sgnBool z.2 • coordBumpGrad z.1 x := by
  rw [sampleGrad_def]
  exact (hasGradientAt_samplePotential i x z).gradient

private theorem norm_coordBumpGrad_le_of_near_origin {N : ℕ} (r : Fin N) {x : EN N}
    (hx : ‖x‖ ^ 2 < 1 / 4) :
    ‖coordBumpGrad r x‖ ≤ 1 := by
  have hx_lt : ‖x‖ < 1 / 2 := by nlinarith [norm_nonneg x]
  have hp_ge : 1 / 4 ≤ ‖x - basisVec r‖ ^ 2 := by
    have htri := norm_add_le (basisVec r - x) x
    rw [sub_add_cancel, norm_sub_rev, norm_basisVec] at htri
    have hge : 1 / 2 ≤ ‖x - basisVec r‖ := by linarith
    nlinarith
  have hm_ge : 1 / 4 ≤ ‖x - (-basisVec r)‖ ^ 2 := by
    have htri := norm_sub_le (x + basisVec r) x
    rw [add_sub_cancel_left, norm_basisVec] at htri
    have hge : 1 / 2 ≤ ‖x - (-basisVec r)‖ := by rw [sub_neg_eq_add]; linarith
    nlinarith
  have h0_coord : (0 : EN N).ofLp r = 0 := rfl
  rw [coordBumpGrad, phiTermGrad_eq_zero_of_ge hp_ge, phiTermGrad_eq_zero_of_ge hm_ge,
    smul_zero, add_zero, add_zero, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), ← h0_coord]
  have hle := norm_phiTermGrad_le (0 : EN N) r x
  linarith

private theorem coordBumpGrad_eq_zero_of_far {N : ℕ} {r : Fin N} {x : EN N}
    (hx : 1 / 4 ≤ ‖x‖ ^ 2) (hp : 1 / 4 ≤ ‖x - basisVec r‖ ^ 2)
    (hm : 1 / 4 ≤ ‖x - (-basisVec r)‖ ^ 2) :
    coordBumpGrad r x = 0 := by
  have hx0 : 1 / 4 ≤ ‖x - 0‖ ^ 2 := by simpa using hx
  simp [coordBumpGrad, phiTermGrad_eq_zero_of_ge hx0, phiTermGrad_eq_zero_of_ge hp,
    phiTermGrad_eq_zero_of_ge hm]

private theorem norm_coordBumpGrad_le_of_away_origin {N : ℕ} (r : Fin N) {x : EN N}
    (hx : 1 / 4 ≤ ‖x‖ ^ 2) :
    ‖coordBumpGrad r x‖ ≤ 7 * Real.sqrt N := by
  have hx0 : 1 / 4 ≤ ‖x - 0‖ ^ 2 := by simpa using hx
  have hsep : 1 ≤ ‖sgnBool true • basisVec r - sgnBool false • basisVec r‖ :=
    separation_signed_basisVec (by simp)
  have hdisj : 1 / 4 ≤ ‖x - basisVec r‖ ^ 2 ∨ 1 / 4 ≤ ‖x - (-basisVec r)‖ ^ 2 := by
    by_contra hboth
    push Not at hboth
    have h1 : ‖x - basisVec r‖ < 1 / 2 := by nlinarith [norm_nonneg (x - basisVec r)]
    have h2 : ‖x - (-basisVec r)‖ < 1 / 2 := by nlinarith [norm_nonneg (x - (-basisVec r))]
    have htri : ‖sgnBool true • basisVec r - sgnBool false • basisVec r‖ ≤
        ‖x - (-basisVec r)‖ + ‖x - basisVec r‖ := by
      have heq : sgnBool true • basisVec r - sgnBool false • basisVec r =
          (x - (-basisVec r)) - (x - basisVec r) := by
        simp [sgnBool]
      rw [heq]
      exact norm_sub_le (x - (-basisVec r)) (x - basisVec r)
    linarith
  have hc_pos : (basisVec r).ofLp r = 1 := by simp [basisVec_ofLp]
  have hc_neg : (-basisVec r).ofLp r = -1 := by simp [basisVec_ofLp]
  rcases hdisj with hp | hm
  · rw [coordBumpGrad, phiTermGrad_eq_zero_of_ge hx0, phiTermGrad_eq_zero_of_ge hp,
      smul_zero, smul_zero, add_zero, zero_add, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg N), ← hc_neg]
    have hle := norm_phiTermGrad_le (-basisVec r) r x
    nlinarith [Real.sqrt_nonneg N]
  · rw [coordBumpGrad, phiTermGrad_eq_zero_of_ge hx0, phiTermGrad_eq_zero_of_ge hm,
      smul_zero, smul_zero, zero_add, add_zero, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg N), ← hc_pos]
    have hle := norm_phiTermGrad_le (basisVec r) r x
    nlinarith [Real.sqrt_nonneg N]

private theorem sum_norm_coordBumpGrad_sq_le {N : ℕ} (x : EN N) :
    ∑ r : Fin N, ‖coordBumpGrad r x‖ ^ 2 ≤ 49 * (N : ℝ) := by
  rcases lt_or_ge (‖x‖ ^ 2) (1 / 4 : ℝ) with hx | hx
  · calc ∑ r : Fin N, ‖coordBumpGrad r x‖ ^ 2
        ≤ ∑ _r : Fin N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have h1 := norm_coordBumpGrad_le_of_near_origin r hx
          nlinarith [norm_nonneg (coordBumpGrad r x)]
      _ = (N : ℝ) := by simp
      _ ≤ 49 * (N : ℝ) := by
          have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          linarith
  · by_cases hex : ∃ p : Fin N × Bool, ‖x - sgnBool p.2 • basisVec p.1‖ ^ 2 < 1 / 4
    · rcases hex with ⟨⟨r₀, b₀⟩, hr₀⟩
      have hlt₀ : ‖x - sgnBool b₀ • basisVec r₀‖ < 1 / 2 := by
        nlinarith [norm_nonneg (x - sgnBool b₀ • basisVec r₀)]
      have hother_zero : ∀ r : Fin N, r ≠ r₀ → coordBumpGrad r x = 0 := by
        intro r hne
        have hball : ∀ b : Bool, 1 / 4 ≤ ‖x - sgnBool b • basisVec r‖ ^ 2 := by
          intro b
          have hsep := separation_signed_basisVec (r₁ := r) (b₁ := b) (r₂ := r₀) (b₂ := b₀)
            (fun h ↦ hne (congrArg Prod.fst h))
          have htri : ‖sgnBool b • basisVec r - sgnBool b₀ • basisVec r₀‖ ≤
              ‖x - sgnBool b₀ • basisVec r₀‖ + ‖x - sgnBool b • basisVec r‖ := by
            have heq : sgnBool b • basisVec r - sgnBool b₀ • basisVec r₀ =
                (x - sgnBool b₀ • basisVec r₀) - (x - sgnBool b • basisVec r) := by abel
            rw [heq]
            exact norm_sub_le _ _
          have hge : 1 / 2 ≤ ‖x - sgnBool b • basisVec r‖ := by linarith
          nlinarith
        have hp : 1 / 4 ≤ ‖x - basisVec r‖ ^ 2 := by simpa [sgnBool] using hball true
        have hm : 1 / 4 ≤ ‖x - (-basisVec r)‖ ^ 2 := by simpa [sgnBool] using hball false
        exact coordBumpGrad_eq_zero_of_far hx hp hm
      rw [Finset.sum_eq_single r₀]
      · have hbound := norm_coordBumpGrad_le_of_away_origin r₀ hx
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hbound 2
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at hsq
        linarith
      · intro r _ hne
        rw [hother_zero r hne, norm_zero, sq, mul_zero]
      · intro hnot
        exact (hnot (Finset.mem_univ r₀)).elim
    · push Not at hex
      have hall0 : ∀ r : Fin N, coordBumpGrad r x = 0 := by
        intro r
        have hp : 1 / 4 ≤ ‖x - basisVec r‖ ^ 2 := by simpa [sgnBool] using hex (r, true)
        have hm : 1 / 4 ≤ ‖x - (-basisVec r)‖ ^ 2 := by simpa [sgnBool] using hex (r, false)
        exact coordBumpGrad_eq_zero_of_far hx hp hm
      have hN0 : (0 : ℝ) ≤ N := by exact_mod_cast (Nat.zero_le N)
      simp [hall0, hN0]

private theorem coordBumpGrad_zero {N : ℕ} (r : Fin N) :
    coordBumpGrad r (0 : EN N) = (1 / 8 : ℝ) • basisVec r := by
  have hp : 1 / 4 ≤ ‖(0 : EN N) - basisVec r‖ ^ 2 := by
    rw [zero_sub, norm_neg, norm_basisVec]; norm_num
  have hm : 1 / 4 ≤ ‖(0 : EN N) - (-basisVec r)‖ ^ 2 := by
    rw [sub_neg_eq_add, zero_add, norm_basisVec]; norm_num
  have h0 : phiTermGrad (0 : EN N) 0 r 0 = basisVec r := phiTermGrad_at_center 0 r
  rw [coordBumpGrad, h0, phiTermGrad_eq_zero_of_ge hp, phiTermGrad_eq_zero_of_ge hm,
    smul_zero, add_zero, add_zero]

private theorem coordBumpGrad_signed_basisVec {N : ℕ} (r : Fin N) (b : Bool) :
    coordBumpGrad r (sgnBool b • basisVec r) = (Real.sqrt N) • basisVec r := by
  have h0 : 1 / 4 ≤ ‖sgnBool b • basisVec r - 0‖ ^ 2 := by
    rw [sub_zero, norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs, sgnBool_abs]; norm_num
  cases b
  · have hp : 1 / 4 ≤ ‖(-1 : ℝ) • basisVec r - basisVec r‖ ^ 2 := by
      rw [show (-1 : ℝ) • basisVec r - basisVec r = (-2 : ℝ) • basisVec r by module,
        norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs]
      norm_num
    have hc : (-basisVec r).ofLp r = -1 := by simp [basisVec_ofLp]
    have hm : phiTermGrad (-basisVec r) (-1) r (-basisVec r) = basisVec r := by
      rw [← hc]; exact phiTermGrad_at_center (-basisVec r) r
    have hneg : sgnBool false • basisVec r = -basisVec r := by simp [sgnBool]
    rw [hneg, coordBumpGrad, phiTermGrad_eq_zero_of_ge (by rwa [hneg] at h0),
      phiTermGrad_eq_zero_of_ge (by simpa using hp), hm, smul_zero, smul_zero, zero_add, zero_add]
  · have hm : 1 / 4 ≤ ‖basisVec r - (-basisVec r)‖ ^ 2 := by
      rw [sub_neg_eq_add, show basisVec r + basisVec r = (2 : ℝ) • basisVec r by module,
        norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs]
      norm_num
    have hc : (basisVec r).ofLp r = 1 := by simp [basisVec_ofLp]
    have hp : phiTermGrad (basisVec r) 1 r (basisVec r) = basisVec r := by
      rw [← hc]; exact phiTermGrad_at_center (basisVec r) r
    have hpos : sgnBool true • basisVec r = basisVec r := by simp [sgnBool]
    rw [hpos, coordBumpGrad, phiTermGrad_eq_zero_of_ge (by rwa [hpos] at h0), hp,
      phiTermGrad_eq_zero_of_ge hm, smul_zero, smul_zero, zero_add, add_zero]

private theorem perturbedSampleGrad_samplePotential_zero {N : ℕ} (i : Fin 1) (z : Fin N × Bool) :
    perturbedSampleGrad samplePotential 1 i (0 : EN N) z =
      (sgnBool z.2 * Real.sqrt N) • basisVec z.1 := by
  rw [perturbedSampleGrad_def, sampleGrad_samplePotential i 0 z, coordBumpGrad_zero, smul_smul]
  have hpert : samPerturbation 1 ((sgnBool z.2 * (1 / 8 : ℝ)) • basisVec z.1) =
      sgnBool z.2 • basisVec z.1 := by
    rw [samPerturbation_def, norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs, abs_mul,
      sgnBool_abs, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), smul_smul]
    congr 1
    ring
  rw [hpert, zero_add, sampleGrad_samplePotential, coordBumpGrad_signed_basisVec, smul_smul]

end EuclideanBumps

/-! ### 3. Uniform finite sample space, single-client gossip matrix, and main theorem -/

section CounterexampleProof

private def unifSampleMeasure (N : ℕ) : Measure (Fin N × Bool) :=
  ((2 * (N : ℝ≥0∞))⁻¹) • ∑ z : Fin N × Bool, Measure.dirac z

private instance isProbabilityMeasure_unifSampleMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (unifSampleMeasure N) := by
  constructor
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h20 : (2 * (N : ℝ≥0∞)) ≠ 0 := mul_ne_zero (by norm_num) hN0
  have h2top : (2 * (N : ℝ≥0∞)) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top N)
  rw [unifSampleMeasure, smul_apply, ← Measure.sum_fintype,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype, smul_eq_mul]
  have hsum : (∑ z : Fin N × Bool, (Measure.dirac z) univ) = 2 * (N : ℝ≥0∞) := by
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, mul_one]
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  rw [hsum]
  exact ENNReal.inv_mul_cancel h20 h2top

private theorem integral_unifSampleMeasure {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : Fin N × Bool → E) :
    ∫ z, g z ∂(unifSampleMeasure N) = ((2 * (N : ℝ))⁻¹) • ∑ z : Fin N × Bool, g z := by
  rw [unifSampleMeasure, integral_smul_measure,
    integral_finsetSum_measure (fun z _ ↦ integrable_dirac (by simp))]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast]

private theorem isGossipMatrix_fin_one :
    IsGossipMatrix (⊥ : SimpleGraph (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [isGossipMatrix_iff]
  refine ⟨?_, ?_, Matrix.isSymm_one, ?_, ?_, ?_⟩
  · intro i j; fin_cases i; fin_cases j; simp
  · intro i j; fin_cases i; fin_cases j; simp
  · intro v
    refine ⟨fun _ ↦ ⟨v 0, ?_⟩, fun _ ↦ by simp⟩
    ext i; fin_cases i; rfl
  · simpa using (Matrix.PosSemidef.zero (n := Fin 1) (R := ℝ))
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    have hval : star x ⬝ᵥ (1 + 1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x = 2 * (x 0) ^ 2 := by
      simp [dotProduct, Matrix.mulVec]; ring
    rw [hval]
    nlinarith [sq_pos_of_ne_zero hx0]

/-- Expected-objective smoothness `IsLipschitzSmooth (localObj 𝒟 F) L` together with single-point
bounded variance `HasBoundedVariance 𝒟 F σ_l σ_g`, zero heterogeneity, consensus initialization,
a valid gossip matrix, and `η * K * L ≤ 1 / 10` does not bound either `localIterMSE` or
`perturbedLocalIterMSE` at `(t, k) = (0, 1)` when `IsSampleLipschitzSmooth F L` is omitted. -/
theorem counterexample_unsmooth_samples_local_drift :
    let L : ℝ := 1
    let σ_g : ℝ := 0
    let ρ : ℝ := 1
    let K : ℕ := 2
    let Q : ℕ := 1
    let η : ℝ := 1 / 20
    0 < η ∧ η * (K : ℝ) * L ≤ 1 / 10 ∧
    ∃ σ_l : ℝ, 0 < σ_l ∧
      ∀ M : ℝ,
        ∃ (d : ℕ) (_hd : 0 < d)
          (Ξ : Type) (_mΞ : MeasurableSpace Ξ) (_hfin : Fintype Ξ)
          (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_hμ : IsProbabilityMeasure μ)
          (𝒟 : Fin 1 → Measure Ξ) (_h𝒟 : ∀ i, IsProbabilityMeasure (𝒟 i))
          (F : Fin 1 → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
          (ξ : ℕ → ℕ → Fin 1 → Ω → Ξ),
          let G : SimpleGraph (Fin 1) := ⊥
          let W : Matrix (Fin 1) (Fin 1) ℝ := 1
          let x₀ : Fin 1 → EuclideanSpace ℝ (Fin d) := 0
          IsGossipMatrix G W ∧
          IsConsensusInit x₀ ∧
          (∀ i : Fin 1, localObj 𝒟 F i = 0) ∧
          globalObj 𝒟 F = 0 ∧
          IsLowerBoundedBy (globalObj 𝒟 F) 0 ∧
          IsLipschitzSmooth (localObj 𝒟 F) L ∧
          HasBoundedHomogeneity (localObj 𝒟 F) ∧
          homogeneityParam (localObj 𝒟 F) = 0 ∧
          HasBoundedVariance 𝒟 F σ_l σ_g ∧
          IsIIDSampleSchedule μ 𝒟 ξ ∧
          M < localIterMSE μ W F η ρ K Q ξ x₀ 0 1 ∧
          M < perturbedLocalIterMSE μ W F η ρ K Q ξ x₀ 0 1 := by
  intro L σ_g ρ K Q η
  refine ⟨by norm_num [η], by norm_num [η, K, L], 20, by norm_num, fun M ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (800 * (max M 0 + 2))
  let N : ℕ := max N₀ 400
  have hN1 : 1 ≤ N := le_trans (by decide : 1 ≤ 400) (le_max_right N₀ 400)
  have hN_pos : 0 < N := hN1
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hN400 : (400 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₀ 400
  have hNM : 800 * (max M 0 + 2) < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 400)
  let Ξ := Fin N × Bool
  let 𝒟 : Fin 1 → Measure Ξ := fun _ ↦ unifSampleMeasure N
  let P : ℕ × ℕ × Fin 1 → Measure Ξ := fun _ ↦ unifSampleMeasure N
  let Ω := ∀ _ : ℕ × ℕ × Fin 1, Ξ
  let μ : Measure Ω := Measure.infinitePi P
  let F : Fin 1 → EN N → Ξ → ℝ := samplePotential
  let ξ : ℕ → ℕ → Fin 1 → Ω → Ξ := fun t k i ω ↦ ω (t, k, i)
  refine ⟨N, hN_pos, Ξ, inferInstance, inferInstance, Ω, inferInstance, μ, inferInstance, 𝒟,
    fun _ ↦ inferInstance, F, ξ, ?_⟩
  intro G W x₀
  have hloc0 : ∀ i : Fin 1, localObj 𝒟 F i = 0 := by
    intro i
    ext x
    rw [localObj_apply, Pi.zero_apply]
    change ∫ z, F i x z ∂(unifSampleMeasure N) = 0
    rw [integral_unifSampleMeasure, Fintype.sum_prod_type]
    have hcancel : ∀ r : Fin N, ∑ b : Bool, F i x (r, b) = 0 := fun r ↦ by
      simp [F, samplePotential, sgnBool]
    simp_rw [hcancel]
    simp
  have havg0 : avgFun (localObj 𝒟 F) = 0 := by
    ext x
    rw [avgFun_apply, Fin.sum_univ_one, hloc0 0]
    simp
  have hglob0 : globalObj 𝒟 F = 0 := by
    rw [globalObj_def, havg0]
  have hgrad_zero : ∀ x : EN N, gradient (0 : EN N → ℝ) x = 0 := by
    intro x
    have h0 : (0 : EN N → ℝ) = fun _ ↦ (0 : ℝ) := rfl
    rw [h0, gradient_fun_const]
  have hls : IsLipschitzSmooth (localObj 𝒟 F) L := by
    rw [isLipschitzSmooth_iff]
    refine ⟨by norm_num [L], fun i ↦ by rw [hloc0 i]; exact differentiable_const 0,
      fun i x y ↦ ?_⟩
    rw [hloc0 i, hgrad_zero x, hgrad_zero y, sub_self, norm_zero]
    exact mul_nonneg (by norm_num [L]) (norm_nonneg _)
  have hhom_bdd : HasBoundedHomogeneity (localObj 𝒟 F) := by
    rw [hasBoundedHomogeneity_iff]
    intro i
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [hloc0 i, havg0, sub_self, norm_zero]
  have hhom_zero : homogeneityParam (localObj 𝒟 F) = 0 := by
    have hci : ∀ i : Fin 1, clientHomogeneity (localObj 𝒟 F) i = 0 := by
      intro i
      rw [clientHomogeneity_def]
      have hrng : (range fun x : EN N ↦
          ‖gradient (localObj 𝒟 F i) x - gradient (avgFun (localObj 𝒟 F)) x‖) = {0} := by
        ext t
        simp only [mem_range, mem_singleton_iff, hloc0 i, havg0, sub_self, norm_zero]
        exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
      rw [hrng, csSup_singleton]
    simp [homogeneityParam_def, hci]
  have hgvar : HasBoundedGlobalVariance (localObj 𝒟 F) σ_g := by
    rw [hasBoundedGlobalVariance_iff]
    refine ⟨by norm_num [σ_g], fun x ↦ ?_⟩
    simp [hloc0, havg0, σ_g]
  have hvar : HasBoundedVariance 𝒟 F 20 σ_g := by
    rw [hasBoundedVariance_iff]
    refine ⟨by norm_num, by norm_num [σ_g], fun _ _ ↦ Measurable.of_discrete,
      fun _ _ ↦ Integrable.of_finite,
      fun i ↦ by rw [hloc0 i]; exact differentiable_const 0,
      fun i x ↦ ⟨Integrable.of_finite, ?_⟩,
      fun i x ↦ ⟨Integrable.of_finite, ?_⟩, hgvar⟩
    · rw [hloc0 i, hgrad_zero x]
      change ∫ z, sampleGrad F i x z ∂(unifSampleMeasure N) = 0
      rw [integral_unifSampleMeasure, Fintype.sum_prod_type]
      have hcancel : ∀ r : Fin N, ∑ b : Bool, sampleGrad F i x (r, b) = 0 := fun r ↦ by
        rw [Fintype.sum_bool]
        change sampleGrad samplePotential i x (r, true) +
          sampleGrad samplePotential i x (r, false) = 0
        rw [sampleGrad_samplePotential, sampleGrad_samplePotential]
        simp [sgnBool]
      simp_rw [hcancel]
      simp
    · rw [hloc0 i, hgrad_zero x]
      change ∫ z, ‖sampleGrad F i x z - 0‖ ^ 2 ∂(unifSampleMeasure N) ≤ 20 ^ 2
      rw [integral_unifSampleMeasure, Fintype.sum_prod_type]
      have hpair : ∀ r : Fin N, ∑ b : Bool, ‖sampleGrad F i x (r, b) - 0‖ ^ 2 =
          2 * ‖coordBumpGrad r x‖ ^ 2 := fun r ↦ by
        rw [Fintype.sum_bool, sub_zero, sub_zero]
        have ht : ‖sampleGrad F i x (r, true)‖ ^ 2 = ‖coordBumpGrad r x‖ ^ 2 := by
          change ‖sampleGrad samplePotential i x (r, true)‖ ^ 2 = ‖coordBumpGrad r x‖ ^ 2
          rw [sampleGrad_samplePotential, norm_smul, Real.norm_eq_abs, sgnBool_abs, one_mul]
        have hf : ‖sampleGrad F i x (r, false)‖ ^ 2 = ‖coordBumpGrad r x‖ ^ 2 := by
          change ‖sampleGrad samplePotential i x (r, false)‖ ^ 2 = ‖coordBumpGrad r x‖ ^ 2
          rw [sampleGrad_samplePotential, norm_smul, Real.norm_eq_abs, sgnBool_abs, one_mul]
        rw [ht, hf]
        ring
      simp_rw [hpair, ← Finset.mul_sum]
      have hN_posR : (0 : ℝ) < N := by exact_mod_cast hN_pos
      have h2N : (2 * (N : ℝ)) ≠ 0 := by positivity
      have hsum := sum_norm_coordBumpGrad_sq_le x
      rw [smul_eq_mul]
      calc (2 * (N : ℝ))⁻¹ * (2 * ∑ r : Fin N, ‖coordBumpGrad r x‖ ^ 2)
          ≤ (2 * (N : ℝ))⁻¹ * (2 * (49 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 49 := by field_simp [h2N]
        _ ≤ 20 ^ 2 := by norm_num
  have hξ : IsIIDSampleSchedule μ 𝒟 ξ := by
    rw [isIIDSampleSchedule_iff]
    refine ⟨fun t k i ↦ measurable_pi_apply (t, k, i), fun t k i ↦ ?_, ?_⟩
    · have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact Measure.infinitePi_map_eval P (t, k, 0)
    · simpa [ξ] using
        (ProbabilityTheory.iIndepFun_infinitePi (P := P) (X := fun _ z ↦ z)
          (fun _ ↦ measurable_id))
  have hY1 : ∀ ω : Ω,
      localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω) (dfedSAMMGSRun W F η ρ K Q ξ x₀ 0 ω) 0 0 1 =
        (-(η * sgnBool (ξ 0 0 0 ω).2 * Real.sqrt N)) • basisVec (ξ 0 0 0 ω).1 := by
    intro ω
    have hrun0 : dfedSAMMGSRun W F η ρ K Q ξ x₀ 0 ω = 0 := by simp [x₀]
    rw [hrun0, localSAMIter_succ, localSAMIter_zero, Pi.zero_apply, localSAMStep_def, zero_sub]
    change -(η • perturbedSampleGrad samplePotential 1 0 0 (ξ 0 0 0 ω)) = _
    rw [perturbedSampleGrad_samplePotential_zero, smul_smul, ← neg_smul]
    congr 1
    ring
  have hnorm_Y1_sq : ∀ ω : Ω,
      ‖localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω) (dfedSAMMGSRun W F η ρ K Q ξ x₀ 0 ω) 0 0 1 -
        dfedSAMMGSRun W F η ρ K Q ξ x₀ 0 ω 0‖ ^ 2 = (N : ℝ) / 400 := by
    intro ω
    have hrun0 : dfedSAMMGSRun W F η ρ K Q ξ x₀ 0 ω 0 = 0 := by simp [x₀]
    rw [hrun0, sub_zero, hY1 ω, norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs, sq_abs]
    have hs2 := sgnBool_sq (ξ 0 0 0 ω).2
    have hsqN : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
    calc (-(η * sgnBool (ξ 0 0 0 ω).2 * Real.sqrt N)) ^ 2
        = η ^ 2 * sgnBool (ξ 0 0 0 ω).2 ^ 2 * Real.sqrt N ^ 2 := by ring
      _ = (1 / 20 : ℝ) ^ 2 * 1 * (N : ℝ) := by rw [hs2, hsqN]
      _ = (N : ℝ) / 400 := by ring
  have hlocMSE : localIterMSE μ W F η ρ K Q ξ x₀ 0 1 = (N : ℝ) / 400 := by
    rw [localIterMSE_def, Fin.sum_univ_one]
    simp_rw [hnorm_Y1_sq]
    simp
  have hpert_ge : ∀ ω : Ω,
      (N : ℝ) / 400 - (1 / 10 : ℝ) * Real.sqrt N ≤
        ‖(localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω)
              (dfedSAMMGSRun W F η ρ K Q ξ x₀ 0 ω) 0 0 1 +
            samPerturbation ρ (sampleGrad F 0
              (localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω)
                (dfedSAMMGSRun W F η ρ K Q ξ x₀ 0 ω) 0 0 1) (ξ 0 1 0 ω))) -
          dfedSAMMGSRun W F η ρ K Q ξ x₀ 0 ω 0‖ ^ 2 := by
    intro ω
    let y1 := localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω)
      (dfedSAMMGSRun W F η ρ K Q ξ x₀ 0 ω) 0 0 1
    let d1 := samPerturbation ρ (sampleGrad F 0 y1 (ξ 0 1 0 ω))
    have hrun0 : dfedSAMMGSRun W F η ρ K Q ξ x₀ 0 ω 0 = 0 := by simp [x₀]
    change (N : ℝ) / 400 - (1 / 10 : ℝ) * Real.sqrt N ≤
      ‖(y1 + d1) - dfedSAMMGSRun W F η ρ K Q ξ x₀ 0 ω 0‖ ^ 2
    rw [hrun0, sub_zero]
    have hd1 : ‖d1‖ ≤ 1 := norm_samPerturbation_le (by norm_num [ρ]) _
    have hy1_sq : ‖y1‖ ^ 2 = (N : ℝ) / 400 := by
      have h := hnorm_Y1_sq ω
      rwa [hrun0, sub_zero] at h
    have hy1_norm : ‖y1‖ = Real.sqrt N / 20 := by
      have hsq : ‖y1‖ ^ 2 = (Real.sqrt N / 20) ^ 2 := by
        rw [hy1_sq, div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; norm_num
      nlinarith [norm_nonneg y1, Real.sqrt_nonneg N]
    have htri : ‖y1‖ - ‖d1‖ ≤ ‖y1 + d1‖ := by
      have h := norm_sub_le (y1 + d1) d1
      rw [add_sub_cancel_right] at h
      linarith
    have hge_one : 1 ≤ Real.sqrt N / 20 := by
      have hsq : (20 : ℝ) ^ 2 ≤ Real.sqrt N ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg N)]; linarith
      nlinarith [Real.sqrt_nonneg N]
    have hpos_diff : 0 ≤ Real.sqrt N / 20 - 1 := by linarith
    have hlow : Real.sqrt N / 20 - 1 ≤ ‖y1 + d1‖ := by linarith
    have hsq_low := pow_le_pow_left₀ hpos_diff hlow 2
    have hexp : (Real.sqrt N / 20 - 1) ^ 2 =
        (N : ℝ) / 400 - (1 / 10 : ℝ) * Real.sqrt N + 1 := by
      have hsqN : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
      linear_combination (1 / 400 : ℝ) * hsqN
    linarith
  have hpert_int : Integrable (fun ω : Ω ↦
      ‖(localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω)
            (dfedSAMMGSRun W F η ρ K Q ξ x₀ 0 ω) 0 0 1 +
          samPerturbation ρ (sampleGrad F 0
            (localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω)
              (dfedSAMMGSRun W F η ρ K Q ξ x₀ 0 ω) 0 0 1) (ξ 0 1 0 ω))) -
        dfedSAMMGSRun W F η ρ K Q ξ x₀ 0 ω 0‖ ^ 2) μ := by
    let g : Ξ × Ξ → ℝ := fun p ↦
      ‖((-(η * sgnBool p.1.2 * Real.sqrt N)) • basisVec p.1.1 +
          samPerturbation ρ (sampleGrad F 0
            ((-(η * sgnBool p.1.2 * Real.sqrt N)) • basisVec p.1.1) p.2)) - 0‖ ^ 2
    have hg_meas : Measurable g := Measurable.of_discrete
    obtain ⟨B, hB⟩ := Finite.exists_le (fun p : Ξ × Ξ ↦ |g p|)
    have hmeas_pair : Measurable (fun ω : Ω ↦ (ξ 0 0 0 ω, ξ 0 1 0 ω)) :=
      (measurable_pi_apply (0, 0, 0)).prodMk (measurable_pi_apply (0, 1, 0))
    have hint_comp : Integrable (fun ω : Ω ↦ g (ξ 0 0 0 ω, ξ 0 1 0 ω)) μ :=
      Integrable.of_bound (hg_meas.comp hmeas_pair).aestronglyMeasurable B
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hB (ξ 0 0 0 ω, ξ 0 1 0 ω))
    refine hint_comp.congr (Eventually.of_forall fun ω ↦ ?_)
    have hrun0 : dfedSAMMGSRun W F η ρ K Q ξ x₀ 0 ω 0 = 0 := by simp [x₀]
    simp only [g, hY1 ω, hrun0]
  have hpertMSE : (N : ℝ) / 400 - (1 / 10 : ℝ) * Real.sqrt N ≤
      perturbedLocalIterMSE μ W F η ρ K Q ξ x₀ 0 1 := by
    rw [perturbedLocalIterMSE_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul]
    have hmono := integral_mono (integrable_const _) hpert_int hpert_ge
    simpa using hmono
  have hsqrt_le : (1 / 10 : ℝ) * Real.sqrt N ≤ (N : ℝ) / 800 + 2 := by
    have hsq : 0 ≤ (Real.sqrt N - 40) ^ 2 := sq_nonneg _
    have hsqN : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
    nlinarith
  refine ⟨isGossipMatrix_fin_one, isConsensusInit_zero, hloc0, hglob0,
    isLowerBoundedBy_iff.mpr fun x ↦ by rw [hglob0]; exact le_rfl,
    hls, hhom_bdd, hhom_zero, hvar, hξ, ?_, ?_⟩
  · rw [hlocMSE]
    have hM : M ≤ max M 0 := le_max_left M 0
    have h0 : 0 ≤ max M 0 := le_max_right M 0
    linarith
  · have hM : M ≤ max M 0 := le_max_left M 0
    linarith

/-- Specialization of `counterexample_unsmooth_samples_local_drift` directly refuting the literal
printed local SAM drift bound when samplewise smoothness `IsSampleLipschitzSmooth F L` is
omitted. -/
theorem counterexample_printed_local_drift_without_sample_smoothness :
    let L : ℝ := 1
    let σ_g : ℝ := 0
    let ρ : ℝ := 1
    let K : ℕ := 2
    let Q : ℕ := 1
    let η : ℝ := 1 / 20
    ∃ (σ_l : ℝ) (d : ℕ) (_hd : 0 < d)
      (Ξ : Type) (_mΞ : MeasurableSpace Ξ)
      (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_hμ : IsProbabilityMeasure μ)
      (𝒟 : Fin 1 → Measure Ξ) (_h𝒟 : ∀ i, IsProbabilityMeasure (𝒟 i))
      (F : Fin 1 → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
      (ξ : ℕ → ℕ → Fin 1 → Ω → Ξ),
      let G : SimpleGraph (Fin 1) := ⊥
      let W : Matrix (Fin 1) (Fin 1) ℝ := 1
      let x₀ : Fin 1 → EuclideanSpace ℝ (Fin d) := 0
      0 < η ∧ η * (K : ℝ) * L ≤ 1 / 10 ∧ 0 < σ_l ∧
      IsGossipMatrix G W ∧
      IsConsensusInit x₀ ∧
      IsLipschitzSmooth (localObj 𝒟 F) L ∧
      HasBoundedVariance 𝒟 F σ_l σ_g ∧
      IsIIDSampleSchedule μ 𝒟 ξ ∧
      2 * (K : ℝ) * (4 * (K : ℝ) ^ 3 * L ^ 2 * η ^ 2 * ρ ^ 4 / (2 * (K : ℝ) - 1) +
          8 * (K : ℝ) * η ^ 2 * (L ^ 2 * ρ ^ 2 + σ_g ^ 2 + σ_l ^ 2) +
          8 * (K : ℝ) * η ^ 2 *
            ((1 : ℝ)⁻¹ * ∑ i : Fin 1,
              ∫ ω, ‖gradient (globalObj 𝒟 F)
                (dfedSAMMGSRun W F η ρ K Q ξ x₀ 0 ω i)‖ ^ 2 ∂μ)) +
        2 * (K : ℝ) * ρ ^ 2 / (2 * (K : ℝ) - 1) <
        perturbedLocalIterMSE μ W F η ρ K Q ξ x₀ 0 1 := by
  intro L σ_g ρ K Q η
  obtain ⟨hη0, hη1, σ_l, hσ_pos, hex⟩ := counterexample_unsmooth_samples_local_drift
  let M : ℝ := 2 * (K : ℝ) * (4 * (K : ℝ) ^ 3 * L ^ 2 * η ^ 2 * ρ ^ 4 / (2 * (K : ℝ) - 1) +
      8 * (K : ℝ) * η ^ 2 * (L ^ 2 * ρ ^ 2 + σ_g ^ 2 + σ_l ^ 2) + 0) +
    2 * (K : ℝ) * ρ ^ 2 / (2 * (K : ℝ) - 1)
  obtain ⟨d, hd, Ξ, mΞ, _, Ω, mΩ, μ, hμ, 𝒟, h𝒟, F, ξ,
    hW, hinit, _, hglob0, _, hls, _, _, hvar, hξ, _, hpert⟩ := hex M
  refine ⟨σ_l, d, hd, Ξ, mΞ, Ω, mΩ, μ, hμ, 𝒟, h𝒟, F, ξ,
    hη0, hη1, hσ_pos, hW, hinit, hls, hvar, hξ, ?_⟩
  have hgrad0 : ∀ y : EuclideanSpace ℝ (Fin d), gradient (globalObj 𝒟 F) y = 0 := by
    intro y
    rw [hglob0]
    have h0 : (0 : EuclideanSpace ℝ (Fin d) → ℝ) = fun _ ↦ (0 : ℝ) := rfl
    rw [h0, gradient_fun_const]
  have hterm0 : 8 * (K : ℝ) * η ^ 2 *
      ((1 : ℝ)⁻¹ * ∑ i : Fin 1,
        ∫ ω, ‖gradient (globalObj 𝒟 F) (dfedSAMMGSRun 1 F η ρ K Q ξ 0 0 ω i)‖ ^ 2 ∂μ) = 0 := by
    simp [hgrad0]
  rw [hterm0]
  exact hpert

end CounterexampleProof

end Papers.arxiv_2302_04083
