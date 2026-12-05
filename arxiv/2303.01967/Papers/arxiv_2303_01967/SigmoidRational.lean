module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Huybrechs, Lloyd N. Trefethen,
   "Sigmoid functions and multiscale resolution of singularities", arXiv:2303.01967,
   https://arxiv.org/abs/2303.01967v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.StengerRational
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Sigmoid Functions and Rational Approximation of Branch-Point Singularities

This module formalizes Section 1 ("Sigmoids $\leftrightarrow$ rational approximation") of
Daan Huybrechs and Lloyd N. Trefethen, *Sigmoid functions and multiscale resolution of
singularities* (`arXiv:2303.01967`), under standard Lean axioms.

Under the logarithmic change of variables $s = \log x \in [-\infty, 0]$ ($x = e^s \in [0, 1]$),
partial-fraction rational functions $r_n(x) = a_0 + \sum_{k=1}^n a_k / (1 + x / \varepsilon_k)$
with negative poles $-\varepsilon_k < 0$ clustered exponentially near the branch point $x = 0$
pull back isometrically in the supremum norm to linear combinations of shifted Fermi--Dirac /
logistic sigmoids $R_n(s) = a_0 + \sum_{k=1}^n a_k / (1 + e^{s - s_k})$ with centers
$s_k = \log \varepsilon_k$. Consequently, root-exponential rational approximation of $f(x) =
\sqrt{x}$ on $[0, 1]$ is isometric to root-exponential sigmoidal neural-network approximation of
the smooth function $F(s) = e^{s/2}$ on $(-\infty, 0]$ (and on $[-\infty, 0]$), with discretization
step $\Delta s_k = O(1 / \sqrt{n})$ balanced against truncation extent $\lvert s_{\min}\rvert =
O(\sqrt{n})$.

## Main declarations

* `Papers.arxiv_2303_01967.branchPower`, `Papers.arxiv_2303_01967.modelSqrt`,
  `Papers.arxiv_2303_01967.not_differentiableWithinAt_modelSqrt_zero`: branch-point power
  functions $x^\beta$ and $f(x) = \sqrt{x}$ on $[0, 1]$ and non-differentiability at $x = 0$.
* `Papers.arxiv_2303_01967.poleTerm`, `Papers.arxiv_2303_01967.ratPartFrac`,
  `Papers.arxiv_2303_01967.ratPartFracMap`,
  `Papers.arxiv_2303_01967.exists_poly_div_eq_ratPartFrac`: partial-fraction rational terms,
  monotonicity and asymptotic bounds, bundled continuous maps on $[0, 1]$, and degree-$(n, n)$
  polynomial quotient representation $P(x) / Q(x)$ with poles at $-\varepsilon_k$.
* `Papers.arxiv_2303_01967.logCoordOrderIso`, `Papers.arxiv_2303_01967.erealExpOrderIso`,
  `Papers.arxiv_2303_01967.erealExpHomeomorph`, `Papers.arxiv_2303_01967.logPullbackLIE`,
  `Papers.arxiv_2303_01967.logPullbackBCF`, `Papers.arxiv_2303_01967.fermiLogistic`:
  logarithmic coordinate order isomorphisms, compactified $[-\infty, 0] \simeq [0, 1]$
  homeomorphism, supremum-norm linear isometries, and Fermi--Dirac / logistic / `Real.tanh`
  identities.
* `Papers.arxiv_2303_01967.transplantedSqrt`, `Papers.arxiv_2303_01967.sigmoidApprox`,
  `Papers.arxiv_2303_01967.sigmoidApproxBCF`, `Papers.arxiv_2303_01967.sigmoidApproxEReal`,
  `Papers.arxiv_2303_01967.sigmoidApprox_eq_realize_singleHiddenLayer1D`,
  `Papers.arxiv_2303_01967.exists_rootExp_ratPartFrac_iff_exists_rootExp_sigmoidApprox`:
  smooth target $F(s) = e^{s/2}$, single-hidden-layer neural network realizations with
  `Real.sigmoid` and `Real.tanh`, and exact supremum-norm / root-exponential equivalence.
* `Papers.arxiv_2303_01967.stengerRatA0`, `Papers.arxiv_2303_01967.stengerRatWeight`,
  `Papers.arxiv_2303_01967.stengerRatPole`, `Papers.arxiv_2303_01967.stengerSigmoidCenter`,
  `Papers.arxiv_2303_01967.exists_rootExp_ratPartFrac_modelSqrt`,
  `Papers.arxiv_2303_01967.isBigO_modelSqrt_sub_stengerRatPartFrac`,
  `Papers.arxiv_2303_01967.isBigO_transplantedSqrt_sub_stengerSigmoidApprox`,
  `Papers.arxiv_2303_01967.stengerLogStep`, `Papers.arxiv_2303_01967.stengerMinCenter`:
  unconditional root-exponential rational and sigmoidal convergence with rate $C = \pi / 2 > 0$
  (and $\pi \sqrt{\beta(1 - \beta)}$ for general $0 < \beta < 1$) and grid scaling
  $\Delta s_k = O(1 / \sqrt{n})$, $\lvert s_{\min}\rvert = O(\sqrt{n})$.

## Source correspondence

From Section 1 (`p.tex:48-164`) of `arXiv:2303.01967`:
* Equation `\label{modprob}` (`p.tex:51-54`): `modelSqrt`, `branchPower`,
  `not_differentiableWithinAt_modelSqrt_zero`.
* Equation `\label{partfrac}` (`p.tex:57-60, 90-92`): `poleTerm`, `strictAntiOn_poleTerm`,
  `one_sub_poleTerm_bounds`, `poleTerm_le_div`, `ratPartFrac`, `ratPartFracMap`,
  `exists_poly_div_eq_ratPartFrac`.
* Equation `\label{conv}` (`p.tex:62-66`): `exists_rootExp_ratPartFrac_modelSqrt`,
  `isBigO_modelSqrt_sub_stengerRatPartFrac`, `isBigO_branchPower_sub_stengerRatPartFrac`.
* Equations `\label{xs}` and `\label{act}` (`p.tex:93-111`): `logCoordOrderIso`,
  `erealExpOrderIso`, `erealExpHomeomorph`, `logPullbackLIE`, `logPullbackBCF`, `fermiLogistic`,
  `poleTerm_exp_eq_fermiLogistic`, `fermiLogistic_eq_sigmoid_sub`,
  `sigmoid_sub_eq_reverse_fermi`, `sigmoid_eq_one_add_tanh`, `fermiLogistic_eq_one_sub_tanh`.
* Equations `\label{Ff}`, `\label{conv2}` and grid-scaling prose (`p.tex:127-164`):
  `transplantedSqrt`, `contDiff_exp_half`, `sigmoidApprox`, `sigmoidApproxBCF`,
  `sigmoidApproxEReal`, `sigmoidApprox_eq_realize_singleHiddenLayer1D`,
  `exists_rootExp_ratPartFrac_iff_exists_rootExp_sigmoidApprox`,
  `isBigO_transplantedSqrt_sub_stengerSigmoidApprox`, `stengerLogStep`, `stengerMinCenter`,
  `isBigO_stengerLogStep_one_half`, `isBigO_abs_stengerMinCenter_one_half`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators BoundedContinuousFunction ENNReal Topology Asymptotics

namespace Papers.arxiv_2303_01967

/-! ### 1. Model Branch-Point Functions on $[0, 1]$ -/

section ModelBranchPoint

/-- Continuous fractional-power function $x \mapsto x^\beta$ on $[0, 1]$ for $\beta > 0$. -/
noncomputable def branchPower (β : ℝ) (hβ : 0 < β) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ (x : ℝ) ^ β, continuous_subtype_val.rpow_const fun _ ↦ Or.inr hβ.le⟩

theorem branchPower_def (β : ℝ) (hβ : 0 < β) :
    branchPower β hβ =
      ⟨fun x ↦ (x : ℝ) ^ β, continuous_subtype_val.rpow_const fun _ ↦ Or.inr hβ.le⟩ := by rfl

@[simp, grind =]
theorem branchPower_apply (β : ℝ) (hβ : 0 < β) (x : Set.Icc (0 : ℝ) 1) :
    branchPower β hβ x = (x : ℝ) ^ β := by rfl

theorem branchPower_zero (β : ℝ) (hβ : 0 < β) :
    branchPower β hβ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 := by
  rw [branchPower_apply, Real.zero_rpow hβ.ne']

theorem branchPower_one (β : ℝ) (hβ : 0 < β) :
    branchPower β hβ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 1 := by
  rw [branchPower_apply, Real.one_rpow]

/-- For every $\beta > 0$, the supremum norm of $x \mapsto x^\beta$ on $[0, 1]$ equals $1$. -/
@[simp]
theorem norm_branchPower (β : ℝ) (hβ : 0 < β) : ‖branchPower β hβ‖ = 1 := by
  refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_) ?_
  · rw [branchPower_apply, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg x.2.1 β)]
    exact Real.rpow_le_one x.2.1 x.2.2 hβ.le
  · simpa [branchPower_one] using
      (branchPower β hβ).norm_coe_le_norm ⟨1, right_mem_Icc.mpr zero_le_one⟩

/-- Model branch-point function $f(x) = \sqrt{x}$ bundled in $C([0, 1], \mathbb{R})$. -/
noncomputable def modelSqrt : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ Real.sqrt (x : ℝ), Real.continuous_sqrt.comp continuous_subtype_val⟩

theorem modelSqrt_def :
    modelSqrt =
      ⟨fun x ↦ Real.sqrt (x : ℝ), Real.continuous_sqrt.comp continuous_subtype_val⟩ := by rfl

@[simp, grind =]
theorem modelSqrt_apply (x : Set.Icc (0 : ℝ) 1) : modelSqrt x = Real.sqrt (x : ℝ) := by rfl

theorem modelSqrt_zero : modelSqrt ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 := by simp

theorem modelSqrt_one : modelSqrt ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 1 := by simp

/-- At $\beta = 1 / 2$, `branchPower` coincides with `modelSqrt`. -/
theorem branchPower_one_half : branchPower (1 / 2) (by norm_num) = modelSqrt := by
  ext x; rw [branchPower_apply, modelSqrt_apply, Real.sqrt_eq_rpow]

/-- The supremum norm of $f(x) = \sqrt{x}$ on $[0, 1]$ is $1$. -/
@[simp]
theorem norm_modelSqrt : ‖modelSqrt‖ = 1 := by
  rw [← branchPower_one_half, norm_branchPower]

/-- Branch-point singularity witness: $x \mapsto \sqrt{x}$ is not differentiable within $[0, 1]$
at $x = 0$. -/
theorem not_differentiableWithinAt_modelSqrt_zero :
    ¬ DifferentiableWithinAt ℝ (fun x : ℝ ↦ Real.sqrt x) (Set.Icc 0 1) 0 := by
  intro h
  have hd : HasDerivWithinAt Real.sqrt
      (derivWithin Real.sqrt (Set.Icc 0 1) 0) (Set.Icc 0 1) ((fun y : ℝ ↦ y ^ 2) 0) := by
    dsimp; rw [zero_pow (by norm_num)]; exact h.hasDerivWithinAt
  have hsq : HasDerivWithinAt (fun y : ℝ ↦ y ^ 2) 0 (Set.Icc 0 1) 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt (s := Set.Icc 0 1)
  have hmaps : MapsTo (fun y : ℝ ↦ y ^ 2) (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun y hy ↦ ⟨sq_nonneg y, by nlinarith [hy.1, hy.2]⟩
  have hid0 := (HasDerivWithinAt.comp (h := fun y : ℝ ↦ y ^ 2) (0 : ℝ) hd hsq hmaps).congr
    (fun y hy ↦ (Real.sqrt_sq hy.1).symm) (by simp)
  have hid1 : HasDerivWithinAt (fun y : ℝ ↦ y) 1 (Set.Icc 0 1) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt
  have h01 : derivWithin Real.sqrt (Set.Icc 0 1) 0 * 0 = 1 :=
    (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) 0 ⟨le_rfl, zero_le_one⟩).eq_deriv
      (Set.Icc 0 1) hid0 hid1
  norm_num at h01

end ModelBranchPoint

/-! ### 2. Partial-Fraction Rational Functions with Negative Poles -/

section RationalPartFrac

/-- Elementary negative-pole partial-fraction term $x \mapsto 1 / (1 + x / \varepsilon)$. -/
noncomputable def poleTerm (ε x : ℝ) : ℝ := 1 / (1 + x / ε)

theorem poleTerm_def (ε x : ℝ) : poleTerm ε x = 1 / (1 + x / ε) := by rfl

/-- Equivalent rational form $\varepsilon / (\varepsilon + x)$ for $\varepsilon \ne 0$. -/
theorem poleTerm_eq_div_add {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    poleTerm ε x = ε / (ε + x) := by
  rw [poleTerm_def]
  by_cases hsum : ε + x = 0
  · have h1 : 1 + x / ε = 0 := by
      rw [eq_neg_of_add_eq_zero_right hsum, neg_div, div_self hε, add_neg_cancel]
    rw [hsum, h1, div_zero, div_zero]
  · field_simp [hε, hsum]

@[simp, grind =]
theorem poleTerm_zero {ε : ℝ} (hε : ε ≠ 0) : poleTerm ε 0 = 1 := by
  rw [poleTerm_eq_div_add hε, add_zero, div_self hε]

@[simp, grind =]
theorem poleTerm_self {ε : ℝ} (hε : ε ≠ 0) : poleTerm ε ε = 1 / 2 := by
  rw [poleTerm_def, div_self hε]; norm_num

/-- For $\varepsilon > 0$ and $x \ge 0$, `poleTerm ε x` is strictly positive. -/
theorem poleTerm_pos {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) : 0 < poleTerm ε x := by
  rw [poleTerm_def]; have hnn : 0 ≤ x / ε := div_nonneg hx hε.le; positivity

/-- For $\varepsilon > 0$ and $x \ge 0$, `poleTerm ε x ≤ 1`. -/
theorem poleTerm_le_one {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) : poleTerm ε x ≤ 1 := by
  rw [poleTerm_def]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (div_nonneg hx hε.le)) (by positivity)

/-- `poleTerm ε` is strictly decreasing on $[0, \infty)$ for $\varepsilon > 0$. -/
theorem strictAntiOn_poleTerm {ε : ℝ} (hε : 0 < ε) :
    StrictAntiOn (poleTerm ε) (Set.Ici 0) := by
  intro x hx y _ hxy
  rw [poleTerm_def, poleTerm_def]
  exact one_div_lt_one_div_of_lt (add_pos_of_pos_of_nonneg one_pos (div_nonneg hx hε.le))
    (by linarith [div_lt_div_of_pos_right hxy hε])

/-- `poleTerm ε` is strictly decreasing on $[0, 1]$ for $\varepsilon > 0$. -/
theorem strictAntiOn_poleTerm_Icc {ε : ℝ} (hε : 0 < ε) :
    StrictAntiOn (poleTerm ε) (Set.Icc 0 1) :=
  (strictAntiOn_poleTerm hε).mono Set.Icc_subset_Ici_self

/-- Quantitative near-origin bound showing `poleTerm ε x ≈ 1` for $0 \le x \ll \varepsilon$:
$0 \le 1 - \mathrm{poleTerm}(\varepsilon, x) \le x / \varepsilon$. -/
theorem one_sub_poleTerm_bounds {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    0 ≤ 1 - poleTerm ε x ∧ 1 - poleTerm ε x ≤ x / ε := by
  refine ⟨sub_nonneg.mpr (poleTerm_le_one hε hx), ?_⟩
  rw [poleTerm_def]
  have hden : 1 ≤ 1 + x / ε := le_add_of_nonneg_right (div_nonneg hx hε.le)
  have hsub : 1 - 1 / (1 + x / ε) = (x / ε) / (1 + x / ε) := by
    field_simp [(zero_lt_one.trans_le hden).ne']; ring
  rw [hsub]; exact div_le_self (div_nonneg hx hε.le) hden

/-- Quantitative large-$x$ bound showing `poleTerm ε x ≈ 0` for $x \gg \varepsilon > 0$:
$\mathrm{poleTerm}(\varepsilon, x) \le \varepsilon / x$. -/
theorem poleTerm_le_div {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    poleTerm ε x ≤ ε / x := by
  rw [poleTerm_eq_div_add hε.ne']
  exact div_le_div_of_nonneg_left hε.le hx (le_add_of_nonneg_left hε.le)

/-- Right-hand limit $\lim_{x \to 0^+} \mathrm{poleTerm}(\varepsilon, x) = 1$ for
$\varepsilon > 0$. -/
theorem tendsto_poleTerm_nhdsWithin_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (poleTerm ε) (𝓝[≥] 0) (𝓝 1) := by
  rw [funext (poleTerm_eq_div_add hε.ne')]
  have hcont : ContinuousAt (fun x : ℝ ↦ ε / (ε + x)) 0 :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by simpa using hε.ne')
  simpa [div_self hε.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Asymptotic decay $\lim_{x \to +\infty} \mathrm{poleTerm}(\varepsilon, x) = 0$ for
$\varepsilon > 0$. -/
theorem tendsto_poleTerm_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (poleTerm ε) Filter.atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := ε)).div_atTop tendsto_id) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx using (poleTerm_pos hε hx).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using poleTerm_le_div hε hx

/-- Degree-$n$ partial-fraction rational function
$r_n(x) = a_0 + \sum_{k=0}^{n-1} \frac{a_k}{1 + x / \varepsilon_k}$. -/
noncomputable def ratPartFrac {n : ℕ} (a₀ : ℝ) (a ε : Fin n → ℝ) (x : ℝ) : ℝ :=
  a₀ + ∑ k : Fin n, a k / (1 + x / ε k)

theorem ratPartFrac_def {n : ℕ} (a₀ : ℝ) (a ε : Fin n → ℝ) (x : ℝ) :
    ratPartFrac a₀ a ε x = a₀ + ∑ k : Fin n, a k / (1 + x / ε k) := by rfl

theorem ratPartFrac_eq_add_sum_poleTerm {n : ℕ} (a₀ : ℝ) (a ε : Fin n → ℝ) (x : ℝ) :
    ratPartFrac a₀ a ε x = a₀ + ∑ k : Fin n, a k * poleTerm (ε k) x := by
  rw [ratPartFrac_def]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [poleTerm_def, div_eq_mul_one_div]

@[simp, grind =]
theorem ratPartFrac_zero_poles (a₀ : ℝ) (a ε : Fin 0 → ℝ) (x : ℝ) :
    ratPartFrac a₀ a ε x = a₀ := by simp [ratPartFrac_def]

/-- Continuous map on $[0, 1]$ defined by a partial-fraction rational function with strictly
positive pole scales $\varepsilon_k > 0$. -/
noncomputable def ratPartFracMap {n : ℕ} (a₀ : ℝ) (a ε : Fin n → ℝ) (hε : ∀ k, 0 < ε k) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ ratPartFrac a₀ a ε (x : ℝ), by
    classical
    have hsum : ∀ s : Finset (Fin n),
        Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦ ∑ k ∈ s, a k / (1 + (x : ℝ) / ε k)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert k s hks ih =>
        simp only [Finset.sum_insert hks]
        refine Continuous.add (continuous_const.div
          (continuous_const.add (continuous_subtype_val.div_const (ε k))) fun x ↦ ?_) ih
        exact (add_pos_of_pos_of_nonneg one_pos (div_nonneg x.2.1 (hε k).le)).ne'
    exact continuous_const.add (hsum Finset.univ)⟩

@[simp, grind =]
theorem ratPartFracMap_apply {n : ℕ} (a₀ : ℝ) (a ε : Fin n → ℝ) (hε : ∀ k, 0 < ε k)
    (x : Set.Icc (0 : ℝ) 1) :
    ratPartFracMap a₀ a ε hε x = ratPartFrac a₀ a ε (x : ℝ) := by rfl

/-- Every partial-fraction function `ratPartFrac a₀ a ε` with $\varepsilon_k > 0$ is a genuine
quotient $P(x) / Q(x)$ of real polynomials with $\deg P \le n$, $\deg Q = n$, $Q > 0$ on
$[0, \infty)$, and roots of $Q$ at the negative poles $-\varepsilon_k$. -/
theorem exists_poly_div_eq_ratPartFrac {n : ℕ} (a₀ : ℝ) (a ε : Fin n → ℝ) (hε : ∀ k, 0 < ε k) :
    ∃ P Q : Polynomial ℝ,
      P.natDegree ≤ n ∧
      Q.natDegree = n ∧
      Q ≠ 0 ∧
      (∀ x : ℝ, 0 ≤ x → 0 < Q.eval x) ∧
      (∀ k : Fin n, Q.eval (-ε k) = 0) ∧
      (∀ x : ℝ, (∀ k : Fin n, x ≠ -ε k) → ratPartFrac a₀ a ε x = P.eval x / Q.eval x) := by
  classical
  let lin : Fin n → Polynomial ℝ := fun k ↦ Polynomial.X + Polynomial.C (ε k)
  have hmonic : ∀ k : Fin n, (lin k).Monic := fun k ↦ Polynomial.monic_X_add_C (ε k)
  have hdeg1 : ∀ k : Fin n, (lin k).natDegree = 1 := fun k ↦ Polynomial.natDegree_X_add_C (ε k)
  let Q : Polynomial ℝ := ∏ k : Fin n, lin k
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun k _ ↦ hmonic k
  have hQ_deg : Q.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ hmonic k]; simp [hdeg1]
  let P : Polynomial ℝ :=
    Polynomial.C a₀ * Q +
      ∑ k : Fin n, Polynomial.C (a k * ε k) * ∏ j ∈ Finset.univ.erase k, lin j
  refine ⟨P, Q, ?_, hQ_deg, hQ_monic.ne_zero, ?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le a₀ Q).trans (by rw [hQ_deg])
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le n, fun k _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans ?_⟩
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ hmonic j]
      simp only [hdeg1, Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_le_univ _).trans_eq (by simp)
  · intro x hx; dsimp [Q, lin]; rw [Polynomial.eval_prod]
    exact Finset.prod_pos fun k _ ↦ by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; linarith [hε k]
  · intro k; dsimp [Q, lin]; rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  · intro x hx
    have hfac_ne : ∀ j : Fin n, (lin j).eval x ≠ 0 := fun j h0 ↦ by
      simp only [lin, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h0
      exact hx j (eq_neg_of_add_eq_zero_left h0)
    have hQ_ne : Q.eval x ≠ 0 := by
      dsimp [Q]; rw [Polynomial.eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hfac_ne j
    dsimp [P]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      show (∑ k : Fin n, Polynomial.C (a k * ε k) * ∏ j ∈ Finset.univ.erase k, lin j).eval x =
          ∑ k : Fin n, (Polynomial.C (a k * ε k) * ∏ j ∈ Finset.univ.erase k, lin j).eval x from
        map_sum (Polynomial.evalRingHom x) _ _,
      add_div, mul_div_cancel_right₀ a₀ hQ_ne, Finset.sum_div, ratPartFrac_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hQ_split : Q.eval x = (x + ε k) * ∏ j ∈ Finset.univ.erase k, (lin j).eval x := by
      dsimp [Q]
      rw [Polynomial.eval_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp [lin]
    have herase_ne : (∏ j ∈ Finset.univ.erase k, (lin j).eval x) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hfac_ne j
    have hεk_ne : ε k ≠ 0 := (hε k).ne'
    have hxk_ne : x + ε k ≠ 0 := by simpa [lin] using hfac_ne k
    have hden_ne : 1 + x / ε k ≠ 0 := fun h0 ↦ hxk_ne (by
      have hmul : (1 + x / ε k) * ε k = 0 := by rw [h0, zero_mul]
      rw [add_mul, one_mul, div_mul_cancel₀ x hεk_ne] at hmul; linarith)
    rw [hQ_split, mul_div_mul_right _ _ herase_ne, div_eq_div_iff hden_ne hxk_ne]
    symm
    calc a k * ε k * (1 + x / ε k) = a k * (ε k * (1 + x / ε k)) := by ring
      _ = a k * (x + ε k) := by rw [mul_add, mul_one, mul_div_cancel₀ x hεk_ne, add_comm]

end RationalPartFrac

/-! ### 3. Logarithmic Change of Variables and Sigmoid / Tanh Bridges -/

section LogarithmicBridge

/-- Compactness of $[-\infty, 0]$ in `EReal`, equipping $C([-\infty, 0], \mathbb{R})$ with the
supremum norm. -/
scoped instance instCompactSpaceIicZeroEReal : CompactSpace (Set.Iic (0 : EReal)) :=
  isCompact_iff_compactSpace.mp (by rw [← Set.Icc_bot]; exact isCompact_Icc)

/-- Order isomorphism between $(-\infty, 0]$ and $(0, 1]$ given by $s \mapsto e^s$ and
$x \mapsto \log x$. -/
noncomputable def logCoordOrderIso : Set.Iic (0 : ℝ) ≃o Set.Ioc (0 : ℝ) 1 where
  toFun s := ⟨Real.exp s.1, Real.exp_pos s.1, Real.exp_le_one_iff.mpr s.2⟩
  invFun x := ⟨Real.log x.1, Real.log_nonpos x.2.1.le x.2.2⟩
  left_inv s := Subtype.ext (Real.log_exp s.1)
  right_inv x := Subtype.ext (Real.exp_log x.2.1)
  map_rel_iff' := fun {a b} ↦ by
    change Real.exp a.1 ≤ Real.exp b.1 ↔ a.1 ≤ b.1; exact Real.exp_le_exp

@[simp, grind =]
theorem logCoordOrderIso_apply (s : Set.Iic (0 : ℝ)) :
    (logCoordOrderIso s : ℝ) = Real.exp s.1 := by rfl

@[simp, grind =]
theorem logCoordOrderIso_symm_apply (x : Set.Ioc (0 : ℝ) 1) :
    (logCoordOrderIso.symm x : ℝ) = Real.log x.1 := by rfl

private lemma ereal_exp_toReal_mem_Icc (s : Set.Iic (0 : EReal)) :
    (EReal.exp s.1).toReal ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (EReal.exp_le_one_iff.mpr s.2)

private lemma ennreal_log_ofReal_mem_Iic (x : Set.Icc (0 : ℝ) 1) :
    ENNReal.log (ENNReal.ofReal x.1) ≤ (0 : EReal) := by
  have hle : ENNReal.ofReal x.1 ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal x.2.2
  simpa using ENNReal.log_monotone hle

/-- Order isomorphism between the compactified log-interval $[-\infty, 0]$ in `EReal` and $[0, 1]$
given by extended exponentiation $s \mapsto \exp(s)$ (mapping $-\infty \mapsto 0$). -/
noncomputable def erealExpOrderIso : Set.Iic (0 : EReal) ≃o Set.Icc (0 : ℝ) 1 where
  toFun s := ⟨(EReal.exp s.1).toReal, ereal_exp_toReal_mem_Icc s⟩
  invFun x := ⟨ENNReal.log (ENNReal.ofReal x.1), ennreal_log_ofReal_mem_Iic x⟩
  left_inv s := by
    ext
    have hne := ne_top_of_le_ne_top ENNReal.one_ne_top (EReal.exp_le_one_iff.mpr s.2)
    change ENNReal.log (ENNReal.ofReal (EReal.exp s.1).toReal) = s.1
    rw [ENNReal.ofReal_toReal hne, EReal.log_exp]
  right_inv x := by
    ext
    change (EReal.exp (ENNReal.log (ENNReal.ofReal x.1))).toReal = x.1
    rw [ENNReal.exp_log, ENNReal.toReal_ofReal x.2.1]
  map_rel_iff' := fun {a b} ↦ by
    have ha := ne_top_of_le_ne_top ENNReal.one_ne_top (EReal.exp_le_one_iff.mpr a.2)
    have hb := ne_top_of_le_ne_top ENNReal.one_ne_top (EReal.exp_le_one_iff.mpr b.2)
    change (EReal.exp a.1).toReal ≤ (EReal.exp b.1).toReal ↔ a ≤ b
    rw [ENNReal.toReal_le_toReal ha hb, EReal.exp_le_exp_iff]; rfl

@[simp, grind =]
theorem erealExpOrderIso_apply (s : Set.Iic (0 : EReal)) :
    (erealExpOrderIso s : ℝ) = (EReal.exp s.1).toReal := by rfl

theorem erealExpOrderIso_bot :
    erealExpOrderIso ⟨⊥, Set.mem_Iic.mpr bot_le⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
  ext; simp

theorem erealExpOrderIso_coe {s : ℝ} (hs : s ≤ 0) :
    (erealExpOrderIso ⟨(s : EReal), EReal.coe_le_coe_iff.mpr hs⟩ : ℝ) = Real.exp s := by
  simp [ENNReal.toReal_ofReal (Real.exp_nonneg s)]

theorem erealExpOrderIso_symm_zero :
    erealExpOrderIso.symm ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨⊥, Set.mem_Iic.mpr bot_le⟩ := by
  ext; change ENNReal.log (ENNReal.ofReal 0) = ⊥; simp

@[simp, grind =]
theorem erealExpOrderIso_symm_of_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (erealExpOrderIso.symm ⟨x, hx0.le, hx1⟩ : EReal) = (Real.log x : EReal) := by
  change ENNReal.log (ENNReal.ofReal x) = (Real.log x : EReal)
  rw [ENNReal.log_ofReal_of_pos hx0]

/-- Homeomorphism $[-\infty, 0] \simeq_t [0, 1]$ induced by `erealExpOrderIso` via order
topologies. -/
noncomputable def erealExpHomeomorph : Set.Iic (0 : EReal) ≃ₜ Set.Icc (0 : ℝ) 1 :=
  erealExpOrderIso.toHomeomorph

@[simp, grind =]
theorem erealExpHomeomorph_apply (s : Set.Iic (0 : EReal)) :
    erealExpHomeomorph s = erealExpOrderIso s := by rfl

@[simp, grind =]
theorem erealExpHomeomorph_symm_apply (x : Set.Icc (0 : ℝ) 1) :
    erealExpHomeomorph.symm x = erealExpOrderIso.symm x := by rfl

/-- Surjective linear isometry $C([0, 1], \mathbb{R}) \simeq_{\ell_i} C([-\infty, 0], \mathbb{R})$
pulling continuous functions back along $x = \exp(s)$. -/
noncomputable def logPullbackLIE :
    C(Set.Icc (0 : ℝ) 1, ℝ) ≃ₗᵢ[ℝ] C(Set.Iic (0 : EReal), ℝ) where
  toFun g := g.comp ⟨erealExpHomeomorph, erealExpHomeomorph.continuous⟩
  invFun G := G.comp ⟨erealExpHomeomorph.symm, erealExpHomeomorph.symm.continuous⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv g := by ext x; simp
  right_inv G := by ext s; simp
  norm_map' g := le_antisymm
    ((ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun s ↦
      g.norm_coe_le_norm (erealExpHomeomorph s))
    ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ by
      simpa using (g.comp ⟨erealExpHomeomorph, erealExpHomeomorph.continuous⟩).norm_coe_le_norm
        (erealExpHomeomorph.symm x))

@[simp, grind =]
theorem logPullbackLIE_apply (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (s : Set.Iic (0 : EReal)) :
    logPullbackLIE g s = g (erealExpHomeomorph s) := by rfl

@[simp, grind =]
theorem logPullbackLIE_symm_apply (G : C(Set.Iic (0 : EReal), ℝ)) (x : Set.Icc (0 : ℝ) 1) :
    logPullbackLIE.symm G x = G (erealExpHomeomorph.symm x) := by rfl

/-- Linear isometry $C([0, 1], \mathbb{R}) \to_{\ell_i} C_b((-\infty, 0], \mathbb{R})$ sending $g$
to $s \mapsto g(e^s)$, preserving the supremum norm by density of $(0, 1]$ in $[0, 1]$. -/
noncomputable def logPullbackBCF :
    C(Set.Icc (0 : ℝ) 1, ℝ) →ₗᵢ[ℝ] (Set.Iic (0 : ℝ) →ᵇ ℝ) where
  toFun g := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s : Set.Iic (0 : ℝ) ↦
      g ⟨Real.exp s.1, Real.exp_nonneg s.1, Real.exp_le_one_iff.mpr s.2⟩)
    (g.continuous.comp <| Continuous.subtype_mk (Real.continuous_exp.comp continuous_subtype_val) _)
    ‖g‖ (fun s ↦ g.norm_coe_le_norm _)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  norm_map' g := by
    let Fg : Set.Iic (0 : ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun s : Set.Iic (0 : ℝ) ↦
        g ⟨Real.exp s.1, Real.exp_nonneg s.1, Real.exp_le_one_iff.mpr s.2⟩)
      (g.continuous.comp <|
        Continuous.subtype_mk (Real.continuous_exp.comp continuous_subtype_val) _)
      ‖g‖ (fun s ↦ g.norm_coe_le_norm _)
    change ‖Fg‖ = ‖g‖
    refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr fun s ↦
      g.norm_coe_le_norm ⟨Real.exp s.1, Real.exp_nonneg s.1, Real.exp_le_one_iff.mpr s.2⟩) ?_
    refine (ContinuousMap.norm_le _ (norm_nonneg Fg)).mpr fun x ↦ ?_
    rcases eq_or_lt_of_le x.2.1 with hx0 | hx_pos
    · let seq : ℕ → Set.Iic (0 : ℝ) := fun k ↦
        ⟨-((k : ℝ) + 1), Set.mem_Iic.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
      let xseq : ℕ → Set.Icc (0 : ℝ) 1 := fun k ↦
        ⟨Real.exp (seq k).1, Real.exp_nonneg _, Real.exp_le_one_iff.mpr (seq k).2⟩
      have hlim_val : Tendsto (fun k : ℕ ↦ (xseq k : ℝ)) Filter.atTop (𝓝 (x : ℝ)) := by
        rw [← hx0]
        have hbot := tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        exact Real.tendsto_exp_atBot.comp hbot
      have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖g (xseq k)‖) Filter.atTop (𝓝 ‖g x‖) :=
        (continuous_norm.comp g.continuous).continuousAt.tendsto.comp
          (tendsto_subtype_rng.mpr hlim_val)
      exact le_of_tendsto hnorm_lim (Eventually.of_forall fun k ↦ Fg.norm_coe_le_norm (seq k))
    · let s : Set.Iic (0 : ℝ) := ⟨Real.log x.1, Real.log_nonpos hx_pos.le x.2.2⟩
      have hsx : (⟨Real.exp s.1, Real.exp_nonneg s.1, Real.exp_le_one_iff.mpr s.2⟩ :
          Set.Icc (0 : ℝ) 1) = x := Subtype.ext (Real.exp_log hx_pos)
      simpa [Fg, hsx] using Fg.norm_coe_le_norm s

@[simp, grind =]
theorem logPullbackBCF_apply (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (s : Set.Iic (0 : ℝ)) :
    logPullbackBCF g s =
      g ⟨Real.exp s.1, Real.exp_nonneg s.1, Real.exp_le_one_iff.mpr s.2⟩ := by rfl

/-- Fermi--Dirac / reversed-logistic function $s \mapsto 1 / (1 + e^{s - s_0})$ centered at
$s_0$. -/
noncomputable def fermiLogistic (s₀ s : ℝ) : ℝ := 1 / (1 + Real.exp (s - s₀))

theorem fermiLogistic_def (s₀ s : ℝ) :
    fermiLogistic s₀ s = 1 / (1 + Real.exp (s - s₀)) := by rfl

/-- `fermiLogistic s₀ s` lies strictly in $(0, 1)$ for all $s_0, s \in \mathbb{R}$. -/
theorem fermiLogistic_mem_Ioo (s₀ s : ℝ) : fermiLogistic s₀ s ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [fermiLogistic_def]
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (lt_add_of_pos_right 1 (Real.exp_pos _))⟩

/-- Under $x = e^s$ and $s_0 = \log \varepsilon$, the negative-pole rational term `poleTerm ε x`
becomes `fermiLogistic (log ε) s`. -/
theorem poleTerm_exp_eq_fermiLogistic {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    poleTerm ε (Real.exp s) = fermiLogistic (Real.log ε) s := by
  rw [poleTerm_def, fermiLogistic_def, Real.exp_sub, Real.exp_log hε]

/-- Inverse coordinate form: for $\varepsilon > 0$ and $x > 0$,
`fermiLogistic (log ε) (log x) = poleTerm ε x`. -/
theorem fermiLogistic_log_eq_poleTerm {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    fermiLogistic (Real.log ε) (Real.log x) = poleTerm ε x := by
  rw [← poleTerm_exp_eq_fermiLogistic hε (Real.log x), Real.exp_log hx]

/-- Relation between `fermiLogistic` and `Real.sigmoid`:
$1 / (1 + e^{s - s_0}) = \sigma(s_0 - s)$. -/
theorem fermiLogistic_eq_sigmoid_sub (s₀ s : ℝ) :
    fermiLogistic s₀ s = Real.sigmoid (s₀ - s) := by
  rw [fermiLogistic_def, Real.sigmoid_def, neg_sub, one_div]

/-- Complement relation $1 / (1 + e^{s - s_0}) = 1 - \sigma(s - s_0)$. -/
theorem fermiLogistic_eq_one_sub_sigmoid (s₀ s : ℝ) :
    fermiLogistic s₀ s = 1 - Real.sigmoid (s - s₀) := by
  rw [fermiLogistic_eq_sigmoid_sub, show s₀ - s = -(s - s₀) by ring, Real.sigmoid_neg]

/-- Standard increasing logistic sigmoid centered at $s_0$:
$\sigma(s - s_0) = 1 / (1 + e^{s_0 - s})$. -/
theorem sigmoid_sub_eq_reverse_fermi (s₀ s : ℝ) :
    Real.sigmoid (s - s₀) = 1 / (1 + Real.exp (s₀ - s)) := by
  rw [Real.sigmoid_def, neg_sub, one_div]

/-- Elementary transformation relating `Real.sigmoid` and `Real.tanh`:
$\sigma(z) = (1 + \tanh(z / 2)) / 2$. -/
theorem sigmoid_eq_one_add_tanh (z : ℝ) :
    Real.sigmoid z = (1 + Real.tanh (z / 2)) / 2 := by
  rw [Real.sigmoid_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have he : 0 < Real.exp (z / 2) := Real.exp_pos (z / 2)
  have he_neg : Real.exp (-(z / 2)) = (Real.exp (z / 2))⁻¹ := Real.exp_neg (z / 2)
  have hz_neg : Real.exp (-z) = (Real.exp (z / 2))⁻¹ ^ 2 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
  rw [he_neg, hz_neg]
  have hden1 : Real.exp (z / 2) + (Real.exp (z / 2))⁻¹ ≠ 0 := by positivity
  have hden2 : 1 + ((Real.exp (z / 2))⁻¹) ^ 2 ≠ 0 := by positivity
  field_simp [he.ne', hden1, hden2]; ring

/-- Elementary transformation relating `fermiLogistic` and `Real.tanh`:
$1 / (1 + e^{s - s_0}) = (1 - \tanh((s - s_0) / 2)) / 2$. -/
theorem fermiLogistic_eq_one_sub_tanh (s₀ s : ℝ) :
    fermiLogistic s₀ s = (1 - Real.tanh ((s - s₀) / 2)) / 2 := by
  rw [fermiLogistic_eq_one_sub_sigmoid, sigmoid_eq_one_add_tanh]; ring

end LogarithmicBridge

/-! ### 4. Transplanted Smooth Target, Sigmoid Sums, ANN Realization & Equivalence -/

section TransplantedEquivalence

/-- Transplanted smooth fractional-power target $s \mapsto e^{\beta s}$ in
$C_b((-\infty, 0], \mathbb{R})$ for $\beta > 0$. -/
noncomputable def transplantedBranchPower (β : ℝ) (hβ : 0 < β) : Set.Iic (0 : ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s : Set.Iic (0 : ℝ) ↦ Real.exp (β * s.1))
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)) 1
    (fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le s.2))

@[simp, grind =]
theorem transplantedBranchPower_apply (β : ℝ) (hβ : 0 < β) (s : Set.Iic (0 : ℝ)) :
    transplantedBranchPower β hβ s = Real.exp (β * s.1) := by rfl

/-- Pulling back `branchPower β hβ` along $x = e^s$ yields `transplantedBranchPower β hβ`. -/
theorem logPullbackBCF_branchPower (β : ℝ) (hβ : 0 < β) :
    logPullbackBCF (branchPower β hβ) = transplantedBranchPower β hβ := by
  ext s
  simp only [logPullbackBCF_apply, branchPower_apply, transplantedBranchPower_apply]
  rw [Real.rpow_def_of_pos (Real.exp_pos s.1), Real.log_exp, mul_comm]

/-- Transplanted smooth square-root target $F(s) = e^{s / 2}$ in
$C_b((-\infty, 0], \mathbb{R})$. -/
noncomputable def transplantedSqrt : Set.Iic (0 : ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s : Set.Iic (0 : ℝ) ↦ Real.exp (s.1 / 2))
    (Real.continuous_exp.comp (continuous_subtype_val.div_const 2)) 1
    (fun s ↦ by
      have hs : s.1 ≤ 0 := s.2
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith))

@[simp, grind =]
theorem transplantedSqrt_apply (s : Set.Iic (0 : ℝ)) :
    transplantedSqrt s = Real.exp (s.1 / 2) := by rfl

/-- At $\beta = 1 / 2$, `transplantedBranchPower` coincides with `transplantedSqrt`. -/
theorem transplantedBranchPower_one_half :
    transplantedBranchPower (1 / 2) (by norm_num) = transplantedSqrt := by
  ext s; simp only [transplantedBranchPower_apply, transplantedSqrt_apply]; ring_nf

/-- Pulling back `modelSqrt` ($f(x) = \sqrt{x}$) along $x = e^s$ yields `transplantedSqrt`
($F(s) = e^{s / 2}$). -/
theorem logPullbackBCF_modelSqrt : logPullbackBCF modelSqrt = transplantedSqrt := by
  rw [← branchPower_one_half, logPullbackBCF_branchPower, transplantedBranchPower_one_half]

/-- The supremum norm of $F(s) = e^{s / 2}$ on $(-\infty, 0]$ equals $1$. -/
@[simp]
theorem norm_transplantedSqrt : ‖transplantedSqrt‖ = 1 := by
  rw [← logPullbackBCF_modelSqrt, LinearIsometry.norm_map, norm_modelSqrt]

/-- Global $C^\infty$ smoothness of the transplanted target $s \mapsto e^{s / 2}$ on $\mathbb{R}$,
in contrast to the branch-point singularity of $\sqrt{x}$ at $x = 0$. -/
theorem contDiff_exp_half : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ Real.exp (s / 2)) :=
  Real.contDiff_exp.comp (contDiff_id.div_const 2)

/-- Compactified transplanted target $F : C([-\infty, 0], \mathbb{R})$ obtained via
`logPullbackLIE modelSqrt`. -/
noncomputable def transplantedSqrtEReal : C(Set.Iic (0 : EReal), ℝ) :=
  logPullbackLIE modelSqrt

theorem transplantedSqrtEReal_bot :
    transplantedSqrtEReal ⟨⊥, Set.mem_Iic.mpr bot_le⟩ = 0 := by simp [transplantedSqrtEReal]

@[simp, grind =]
theorem transplantedSqrtEReal_coe {s : ℝ} (hs : s ≤ 0) :
    transplantedSqrtEReal ⟨(s : EReal), EReal.coe_le_coe_iff.mpr hs⟩ = Real.exp (s / 2) := by
  simp only [transplantedSqrtEReal, logPullbackLIE_apply, erealExpHomeomorph_apply,
    modelSqrt_apply, erealExpOrderIso_coe hs]
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos s), Real.log_exp]; ring_nf

/-- Width-$n$ linear combination of shifted Fermi--Dirac / logistic sigmoids plus a constant:
$R_n(s) = a_0 + \sum_{k=0}^{n-1} \frac{a_k}{1 + e^{s - s_{0,k}}}$. -/
noncomputable def sigmoidApprox {n : ℕ} (a₀ : ℝ) (a s₀ : Fin n → ℝ) (s : ℝ) : ℝ :=
  a₀ + ∑ k : Fin n, a k / (1 + Real.exp (s - s₀ k))

theorem sigmoidApprox_def {n : ℕ} (a₀ : ℝ) (a s₀ : Fin n → ℝ) (s : ℝ) :
    sigmoidApprox a₀ a s₀ s = a₀ + ∑ k : Fin n, a k / (1 + Real.exp (s - s₀ k)) := by rfl

theorem sigmoidApprox_eq_add_sum_fermiLogistic {n : ℕ} (a₀ : ℝ) (a s₀ : Fin n → ℝ) (s : ℝ) :
    sigmoidApprox a₀ a s₀ s = a₀ + ∑ k : Fin n, a k * fermiLogistic (s₀ k) s := by
  rw [sigmoidApprox_def]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [fermiLogistic_def, div_eq_mul_one_div]

@[simp, grind =]
theorem sigmoidApprox_zero_centers (a₀ : ℝ) (a s₀ : Fin 0 → ℝ) (s : ℝ) :
    sigmoidApprox a₀ a s₀ s = a₀ := by simp [sigmoidApprox_def]

/-- Every `sigmoidApprox a₀ a s₀` is globally $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_sigmoidApprox {n : ℕ} (a₀ : ℝ) (a s₀ : Fin n → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (sigmoidApprox a₀ a s₀) := by
  rw [funext (sigmoidApprox_eq_add_sum_fermiLogistic a₀ a s₀)]
  refine contDiff_const.add (ContDiff.sum fun k _ ↦ contDiff_const.mul ?_)
  rw [funext (fermiLogistic_eq_sigmoid_sub (s₀ k))]
  exact NeuralNetwork.contDiff_sigmoid'.comp (contDiff_const.sub contDiff_id)

/-- Bundled bounded continuous sigmoidal approximant in $C_b((-\infty, 0], \mathbb{R})$. -/
noncomputable def sigmoidApproxBCF {n : ℕ} (a₀ : ℝ) (a s₀ : Fin n → ℝ) :
    Set.Iic (0 : ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s : Set.Iic (0 : ℝ) ↦ sigmoidApprox a₀ a s₀ s.1)
    ((contDiff_sigmoidApprox a₀ a s₀).continuous.comp continuous_subtype_val)
    (|a₀| + ∑ k : Fin n, |a k|)
    (fun s ↦ by
      rw [Real.norm_eq_abs, sigmoidApprox_eq_add_sum_fermiLogistic]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      have hmem := fermiLogistic_mem_Ioo (s₀ k) s.1
      rw [abs_mul, abs_of_pos hmem.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hmem.2.le)

@[simp, grind =]
theorem sigmoidApproxBCF_apply {n : ℕ} (a₀ : ℝ) (a s₀ : Fin n → ℝ) (s : Set.Iic (0 : ℝ)) :
    sigmoidApproxBCF a₀ a s₀ s = sigmoidApprox a₀ a s₀ s.1 := by rfl

/-- Compactified continuous sigmoidal approximant in $C([-\infty, 0], \mathbb{R})$, extending
continuously to $-\infty$ with value $a_0 + \sum_k a_k$. -/
noncomputable def sigmoidApproxEReal {n : ℕ} (a₀ : ℝ) (a s₀ : Fin n → ℝ) :
    C(Set.Iic (0 : EReal), ℝ) :=
  logPullbackLIE (ratPartFracMap a₀ a (fun k ↦ Real.exp (s₀ k)) (fun k ↦ Real.exp_pos (s₀ k)))

/-- Every `sigmoidApprox a₀ a s₀` is realized on $\mathbb{R}$ by a canonical unit-slope
single-hidden-layer neural network `NeuralNetwork.ANN.singleHiddenLayer1D` with activation
`Real.sigmoid`. -/
theorem sigmoidApprox_eq_realize_singleHiddenLayer1D {n : ℕ} (a₀ : ℝ) (a s₀ : Fin n → ℝ)
    (s : ℝ) :
    sigmoidApprox a₀ a s₀ s =
      (NeuralNetwork.ANN.singleHiddenLayer1D (fun _ ↦ (1 : ℝ)) (-s₀) (-a)
        (a₀ + ∑ k : Fin n, a k)).realize Real.sigmoid (fun _ ↦ s) 0 := by
  rw [NeuralNetwork.ANN.realize_singleHiddenLayer1D, sigmoidApprox_eq_add_sum_fermiLogistic]
  simp only [Pi.neg_apply, one_mul, ← sub_eq_add_neg, fermiLogistic_eq_one_sub_sigmoid, mul_sub,
    mul_one, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- Converse neural-network bridge: every unit-slope `NeuralNetwork.ANN.singleHiddenLayer1D` with
activation `Real.sigmoid` equals a `sigmoidApprox` of the same width. -/
theorem realize_singleHiddenLayer1D_unit_eq_sigmoidApprox {n : ℕ} (b₁ w₂ : Fin n → ℝ) (b₂ s : ℝ) :
    (NeuralNetwork.ANN.singleHiddenLayer1D (fun _ ↦ (1 : ℝ)) b₁ w₂ b₂).realize Real.sigmoid
        (fun _ ↦ s) 0 =
      sigmoidApprox (b₂ + ∑ k : Fin n, w₂ k) (-w₂) (-b₁) s := by
  rw [sigmoidApprox_eq_realize_singleHiddenLayer1D]
  have hsum : (b₂ + ∑ k : Fin n, w₂ k) + ∑ k : Fin n, (-w₂) k = b₂ := by
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]; ring
  rw [neg_neg, neg_neg, hsum]

/-- Hyperbolic-tangent neural-network realization: every `sigmoidApprox a₀ a s₀` is realized on
$\mathbb{R}$ by a width-$n$ `NeuralNetwork.ANN.singleHiddenLayer1D` with activation `Real.tanh`. -/
theorem sigmoidApprox_eq_realize_singleHiddenLayer1D_tanh {n : ℕ} (a₀ : ℝ) (a s₀ : Fin n → ℝ)
    (s : ℝ) :
    sigmoidApprox a₀ a s₀ s =
      (NeuralNetwork.ANN.singleHiddenLayer1D (fun _ ↦ (1 / 2 : ℝ)) (fun k ↦ -s₀ k / 2)
        (fun k ↦ -a k / 2) (a₀ + ∑ k : Fin n, a k / 2)).realize Real.tanh (fun _ ↦ s) 0 := by
  rw [NeuralNetwork.ANN.realize_singleHiddenLayer1D, sigmoidApprox_eq_add_sum_fermiLogistic]
  have harg : ∀ k : Fin n, (1 / 2 : ℝ) * s + -s₀ k / 2 = (s - s₀ k) / 2 := fun k ↦ by ring
  simp only [harg, fermiLogistic_eq_one_sub_tanh]
  have hsum : (∑ k : Fin n, a k * ((1 - Real.tanh ((s - s₀ k) / 2)) / 2)) =
      (∑ k : Fin n, a k / 2) + ∑ k : Fin n, (-a k / 2) * Real.tanh ((s - s₀ k) / 2) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Pointwise coordinate identity $r_n(e^s) = R_n(s)$ for $s_{0,k} = \log \varepsilon_k$. -/
theorem ratPartFrac_exp_eq_sigmoidApprox {n : ℕ} (a₀ : ℝ) (a ε : Fin n → ℝ)
    (hε : ∀ k, 0 < ε k) (s : ℝ) :
    ratPartFrac a₀ a ε (Real.exp s) = sigmoidApprox a₀ a (fun k ↦ Real.log (ε k)) s := by
  rw [ratPartFrac_eq_add_sum_poleTerm, sigmoidApprox_eq_add_sum_fermiLogistic]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [poleTerm_exp_eq_fermiLogistic (hε k) s]

/-- Converse pointwise coordinate identity $R_n(s) = r_n(e^s)$ with
$\varepsilon_k = e^{s_{0,k}}$. -/
theorem sigmoidApprox_eq_ratPartFrac_exp {n : ℕ} (a₀ : ℝ) (a s₀ : Fin n → ℝ) (s : ℝ) :
    sigmoidApprox a₀ a s₀ s = ratPartFrac a₀ a (fun k ↦ Real.exp (s₀ k)) (Real.exp s) := by
  rw [ratPartFrac_exp_eq_sigmoidApprox a₀ a _ (fun k ↦ Real.exp_pos (s₀ k)) s]
  simp only [Real.log_exp]

@[simp, grind =]
theorem sigmoidApproxEReal_coe {n : ℕ} (a₀ : ℝ) (a s₀ : Fin n → ℝ) {s : ℝ} (hs : s ≤ 0) :
    sigmoidApproxEReal a₀ a s₀ ⟨(s : EReal), EReal.coe_le_coe_iff.mpr hs⟩ =
      sigmoidApprox a₀ a s₀ s := by
  simp only [sigmoidApproxEReal, logPullbackLIE_apply, erealExpHomeomorph_apply,
    ratPartFracMap_apply, erealExpOrderIso_coe hs, sigmoidApprox_eq_ratPartFrac_exp]

theorem sigmoidApproxEReal_bot {n : ℕ} (a₀ : ℝ) (a s₀ : Fin n → ℝ) :
    sigmoidApproxEReal a₀ a s₀ ⟨⊥, Set.mem_Iic.mpr bot_le⟩ = a₀ + ∑ k : Fin n, a k := by
  simp [sigmoidApproxEReal, ratPartFrac_def]

/-- Pulling back `ratPartFracMap a₀ a ε hε` along $x = e^s$ in $C_b((-\infty, 0], \mathbb{R})$
yields `sigmoidApproxBCF` with centers $s_k = \log \varepsilon_k$. -/
theorem logPullbackBCF_ratPartFracMap {n : ℕ} (a₀ : ℝ) (a ε : Fin n → ℝ) (hε : ∀ k, 0 < ε k) :
    logPullbackBCF (ratPartFracMap a₀ a ε hε) =
      sigmoidApproxBCF a₀ a (fun k ↦ Real.log (ε k)) := by
  ext s
  simp only [logPullbackBCF_apply, ratPartFracMap_apply, sigmoidApproxBCF_apply,
    ratPartFrac_exp_eq_sigmoidApprox a₀ a ε hε s.1]

/-- Every `sigmoidApproxBCF a₀ a s₀` is the logarithmic pullback of `ratPartFracMap` with pole
scales $\varepsilon_k = e^{s_{0,k}} > 0$. -/
theorem sigmoidApproxBCF_eq_logPullbackBCF_ratPartFracMap {n : ℕ} (a₀ : ℝ) (a s₀ : Fin n → ℝ) :
    sigmoidApproxBCF a₀ a s₀ =
      logPullbackBCF
        (ratPartFracMap a₀ a (fun k ↦ Real.exp (s₀ k)) (fun k ↦ Real.exp_pos (s₀ k))) := by
  rw [logPullbackBCF_ratPartFracMap]; simp only [Real.log_exp]

/-- Exact supremum-norm equality ("sigmoid = log(ratapprox)") between rational approximation on
$[0, 1]$ and sigmoidal approximation on $(-\infty, 0]$ for $s_k = \log \varepsilon_k$. -/
theorem norm_sub_sigmoidApproxBCF_eq_norm_sub_ratPartFracMap (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    {n : ℕ} (a₀ : ℝ) (a ε : Fin n → ℝ) (hε : ∀ k, 0 < ε k) :
    ‖logPullbackBCF f - sigmoidApproxBCF a₀ a (fun k ↦ Real.log (ε k))‖ =
      ‖f - ratPartFracMap a₀ a ε hε‖ := by
  rw [← logPullbackBCF_ratPartFracMap a₀ a ε hε, ← map_sub, LinearIsometry.norm_map]

/-- Converse supremum-norm equality for arbitrary centers $s_0 : \mathrm{Fin}\,n \to \mathbb{R}$
and poles $-\varepsilon_k = -e^{s_{0,k}}$. -/
theorem norm_sub_sigmoidApproxBCF_eq_norm_sub_ratPartFracMap_exp (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    {n : ℕ} (a₀ : ℝ) (a s₀ : Fin n → ℝ) :
    ‖logPullbackBCF f - sigmoidApproxBCF a₀ a s₀‖ =
      ‖f - ratPartFracMap a₀ a (fun k ↦ Real.exp (s₀ k)) (fun k ↦ Real.exp_pos (s₀ k))‖ := by
  rw [sigmoidApproxBCF_eq_logPullbackBCF_ratPartFracMap, ← map_sub, LinearIsometry.norm_map]

/-- Pulling back `ratPartFracMap` to $C([-\infty, 0], \mathbb{R})$ via `logPullbackLIE` yields
`sigmoidApproxEReal` with centers $s_k = \log \varepsilon_k$. -/
theorem logPullbackLIE_ratPartFracMap {n : ℕ} (a₀ : ℝ) (a ε : Fin n → ℝ) (hε : ∀ k, 0 < ε k) :
    logPullbackLIE (ratPartFracMap a₀ a ε hε) =
      sigmoidApproxEReal a₀ a (fun k ↦ Real.log (ε k)) := by
  unfold sigmoidApproxEReal; congr 1; ext x; simp only [ratPartFracMap_apply, ratPartFrac_def]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.exp_log (hε k)]

/-- Exact supremum-norm equality on the compactified domain $[-\infty, 0]$ via `logPullbackLIE`. -/
theorem norm_sub_sigmoidApproxEReal_eq_norm_sub_ratPartFracMap (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    {n : ℕ} (a₀ : ℝ) (a ε : Fin n → ℝ) (hε : ∀ k, 0 < ε k) :
    ‖logPullbackLIE f - sigmoidApproxEReal a₀ a (fun k ↦ Real.log (ε k))‖ =
      ‖f - ratPartFracMap a₀ a ε hε‖ := by
  rw [← logPullbackLIE_ratPartFracMap a₀ a ε hε, ← map_sub, LinearIsometryEquiv.norm_map]

/-- **Two-way root-exponential equivalence ("sigmoid = log(ratapprox)")**: for any continuous
$f \in C([0, 1], \mathbb{R})$ and rate constant $C \in \mathbb{R}$, root-exponential approximation
$O(e^{-C\sqrt{n}})$ of $f$ on $[0, 1]$ by negative-pole partial fractions is equivalent to
root-exponential approximation $O(e^{-C\sqrt{n}})$ of $F(s) = f(e^s)$ on $(-\infty, 0]$ by linear
combinations of shifted logistic sigmoids. -/
theorem exists_rootExp_ratPartFrac_iff_exists_rootExp_sigmoidApprox
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (C : ℝ) :
    (∃ (a₀ : ℕ → ℝ) (a ε : ∀ n : ℕ, Fin n → ℝ) (hε : ∀ (n : ℕ) (k : Fin n), 0 < ε n k),
      (fun n : ℕ ↦ ‖f - ratPartFracMap (a₀ n) (a n) (ε n) (hε n)‖) =O[Filter.atTop]
        (fun n : ℕ ↦ Real.exp (-C * Real.sqrt (n : ℝ)))) ↔
    (∃ (b₀ : ℕ → ℝ) (b s₀ : ∀ n : ℕ, Fin n → ℝ),
      (fun n : ℕ ↦ ‖logPullbackBCF f - sigmoidApproxBCF (b₀ n) (b n) (s₀ n)‖) =O[Filter.atTop]
        (fun n : ℕ ↦ Real.exp (-C * Real.sqrt (n : ℝ)))) := by
  constructor
  · rintro ⟨a₀, a, ε, hε, hO⟩
    refine ⟨a₀, a, fun n k ↦ Real.log (ε n k), hO.congr_left fun n ↦ ?_⟩
    exact (norm_sub_sigmoidApproxBCF_eq_norm_sub_ratPartFracMap f (a₀ n) (a n) (ε n) (hε n)).symm
  · rintro ⟨b₀, b, s₀, hO⟩
    refine ⟨b₀, b, fun n k ↦ Real.exp (s₀ n k), fun n k ↦ Real.exp_pos (s₀ n k), ?_⟩
    exact hO.congr_left fun n ↦
      norm_sub_sigmoidApproxBCF_eq_norm_sub_ratPartFracMap_exp f (b₀ n) (b n) (s₀ n)

/-- Existential positive-rate form of the root-exponential equivalence ($C > 0$). -/
theorem exists_pos_rootExp_ratPartFrac_iff_sigmoidApprox (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    (∃ C > 0, ∃ (a₀ : ℕ → ℝ) (a ε : ∀ n : ℕ, Fin n → ℝ)
      (hε : ∀ (n : ℕ) (k : Fin n), 0 < ε n k),
      (fun n : ℕ ↦ ‖f - ratPartFracMap (a₀ n) (a n) (ε n) (hε n)‖) =O[Filter.atTop]
        (fun n : ℕ ↦ Real.exp (-C * Real.sqrt (n : ℝ)))) ↔
    (∃ C > 0, ∃ (b₀ : ℕ → ℝ) (b s₀ : ∀ n : ℕ, Fin n → ℝ),
      (fun n : ℕ ↦ ‖logPullbackBCF f - sigmoidApproxBCF (b₀ n) (b n) (s₀ n)‖) =O[Filter.atTop]
        (fun n : ℕ ↦ Real.exp (-C * Real.sqrt (n : ℝ)))) :=
  exists_congr fun C ↦ and_congr_right fun _ ↦
    exists_rootExp_ratPartFrac_iff_exists_rootExp_sigmoidApprox f C

end TransplantedEquivalence

/-! ### 5. Unconditional Root-Exponential Convergence and Grid Scaling -/

section StengerRootExponential

/-- Stenger logarithmic grid spacing $\Delta s_k$ at degree $n$ (using strip half-width
$d = \pi / 2$ and Stenger parameter $n - 3$ for $n \ge 4$). -/
noncomputable def stengerLogStep (β : ℝ) (n : ℕ) : ℝ :=
  if 4 ≤ n then Approximation.stengerStep β (Real.pi / 2) (n - 3) else 1

theorem stengerLogStep_def (β : ℝ) (n : ℕ) :
    stengerLogStep β n =
      if 4 ≤ n then Approximation.stengerStep β (Real.pi / 2) (n - 3) else 1 := by rfl

/-- Number of active Stenger quadrature poles $M_1 + M_2 + 1 \le n$ for $n \ge 4$. -/
noncomputable def stengerActiveCount (β : ℝ) (n : ℕ) : ℕ :=
  if 4 ≤ n then
    Approximation.stengerM1 β (Real.pi / 2) (n - 3) +
      Approximation.stengerM2 β (Real.pi / 2) (n - 3) + 1
  else 0

theorem stengerActiveCount_def (β : ℝ) (n : ℕ) :
    stengerActiveCount β n =
      if 4 ≤ n then
        Approximation.stengerM1 β (Real.pi / 2) (n - 3) +
          Approximation.stengerM2 β (Real.pi / 2) (n - 3) + 1
      else 0 := by rfl

/-- Leftmost active sigmoid center $s_{\min} = -M_1 \Delta s_k$ of the Stenger log-grid. -/
noncomputable def stengerMinCenter (β : ℝ) (n : ℕ) : ℝ :=
  -(Approximation.stengerM1 β (Real.pi / 2) (n - 3) : ℝ) * stengerLogStep β n

theorem stengerMinCenter_def (β : ℝ) (n : ℕ) :
    stengerMinCenter β n =
      -(Approximation.stengerM1 β (Real.pi / 2) (n - 3) : ℝ) * stengerLogStep β n := by rfl

/-- Constant term $a_0$ in the partial-fraction expansion of Stenger's rational approximant. -/
noncomputable def stengerRatA0 (β : ℝ) (n : ℕ) : ℝ :=
  if 4 ≤ n then
    ∑ j ∈ Finset.Icc (-(Approximation.stengerM1 β (Real.pi / 2) (n - 3) : ℤ))
        (Approximation.stengerM2 β (Real.pi / 2) (n - 3) : ℤ),
      Approximation.stengerWeight β (Approximation.stengerStep β (Real.pi / 2) (n - 3)) j
  else 0

/-- Partial-fraction weights $a_k$ (`Fin n → ℝ`) of Stenger's degree-$n$ rational approximant. -/
noncomputable def stengerRatWeight (β : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  if 4 ≤ n ∧ k.1 < stengerActiveCount β n then
    -Approximation.stengerWeight β (Approximation.stengerStep β (Real.pi / 2) (n - 3))
      (-(Approximation.stengerM1 β (Real.pi / 2) (n - 3) : ℤ) + (k.1 : ℤ))
  else 0

/-- Exponentially clustered pole scales $\varepsilon_k > 0$ (`Fin n → ℝ`) of Stenger's degree-$n$
rational approximant, placing poles at $-\varepsilon_k = -e^{s_k} < 0$. -/
noncomputable def stengerRatPole (β : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  Real.exp (((-(Approximation.stengerM1 β (Real.pi / 2) (n - 3) : ℤ) + (k.1 : ℤ) : ℤ) : ℝ) *
    stengerLogStep β n)

/-- Strictly positive pole-scale witness $\varepsilon_k > 0$ for all $\beta, n, k$. -/
theorem stengerRatPole_pos (β : ℝ) (n : ℕ) (k : Fin n) : 0 < stengerRatPole β n k :=
  Real.exp_pos _

/-- Associated sigmoidal centers $s_k = \log \varepsilon_k$ (`Fin n → ℝ`). -/
noncomputable def stengerSigmoidCenter (β : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  Real.log (stengerRatPole β n k)

/-- Explicit linear log-grid formula $s_k = s_{\min} + k\,\Delta s_k$ for the Stenger sigmoid
centers. -/
theorem stengerSigmoidCenter_eq (β : ℝ) (n : ℕ) (k : Fin n) :
    stengerSigmoidCenter β n k = stengerMinCenter β n + (k.1 : ℝ) * stengerLogStep β n := by
  unfold stengerSigmoidCenter stengerRatPole stengerMinCenter
  rw [Real.log_exp]; push_cast; ring

/-- Uniform adjacent spacing $s_{k+1} - s_k = \Delta s_k$ across all Stenger sigmoid centers. -/
theorem stengerSigmoidCenter_succ_sub (β : ℝ) (n : ℕ) {k : ℕ} (hk : k + 1 < n) :
    stengerSigmoidCenter β n ⟨k + 1, hk⟩ -
        stengerSigmoidCenter β n ⟨k, Nat.lt_of_succ_lt hk⟩ =
      stengerLogStep β n := by
  rw [stengerSigmoidCenter_eq, stengerSigmoidCenter_eq]; push_cast; ring

/-- Positivity of `stengerLogStep β n` for $0 < \beta < 1$ and all $n \in \mathbb{N}$. -/
theorem stengerLogStep_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    0 < stengerLogStep β n := by
  rw [stengerLogStep_def]
  split_ifs with hn
  · exact Approximation.stengerStep_pos hβ0 hβ1 (by positivity) (by omega)
  · exact one_pos

/-- Active-center count bound: for $0 < \beta < 1$ and $n \ge 4$,
$1 \le \mathrm{stengerActiveCount}(\beta, n) \le n$. -/
theorem stengerActiveCount_bounds {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ} (hn : 4 ≤ n) :
    1 ≤ stengerActiveCount β n ∧ stengerActiveCount β n ≤ n := by
  rw [stengerActiveCount_def]; simp only [hn, ↓reduceIte]
  have hle := Approximation.stengerM1_add_stengerM2_add_one_le hβ0 hβ1
    (d := Real.pi / 2) (n := n - 3) (by positivity) (by omega)
  exact ⟨by omega, by omega⟩

/-- `stengerMinCenter β n` is attained at index $k = 0$ and is the minimum of all Stenger sigmoid
centers (both active and padded) for $0 < \beta < 1$ and $n \ge 1$. -/
theorem stengerSigmoidCenter_zero_and_min {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ}
    (hn : 0 < n) :
    stengerSigmoidCenter β n ⟨0, hn⟩ = stengerMinCenter β n ∧
      ∀ k : Fin n, stengerMinCenter β n ≤ stengerSigmoidCenter β n k := by
  refine ⟨by simp [stengerSigmoidCenter_eq], fun k ↦ ?_⟩
  rw [stengerSigmoidCenter_eq]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k.1) (stengerLogStep_pos hβ0 hβ1 n).le]

/-- For $0 < \beta < 1$ and $n \ge 4$, `stengerMinCenter β n` is strictly negative. -/
theorem stengerMinCenter_neg {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ} (hn : 4 ≤ n) :
    stengerMinCenter β n < 0 := by
  rw [stengerMinCenter_def, Approximation.stengerM1_eq_ceil hβ0 hβ1 (by positivity) (by omega)]
  have hm1 : 1 ≤ Nat.ceil ((1 - β) * ((n - 3 : ℕ) : ℝ)) :=
    Nat.one_le_ceil_iff.mpr (mul_pos (sub_pos.mpr hβ1) (by exact_mod_cast (by omega : 0 < n - 3)))
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by exact_mod_cast hm1))
    (stengerLogStep_pos hβ0 hβ1 n)

private lemma div_exp_add_eq_one_sub_pole (c x : ℝ) (hx : 0 ≤ x) :
    x / (Real.exp c + x) = 1 - 1 / (1 + x / Real.exp c) := by
  have he : 0 < Real.exp c := Real.exp_pos c
  have hden1 : Real.exp c + x ≠ 0 := (add_pos_of_pos_of_nonneg he hx).ne'
  have hden2 : 1 + x / Real.exp c ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (div_nonneg hx he.le)).ne'
  field_simp [he.ne', hden1, hden2]; ring

/-- Exact partial-fraction identity: for $0 < \beta < 1$, $n \ge 4$, and $x \ge 0$,
`ratPartFrac (stengerRatA0 β n) (stengerRatWeight β n) (stengerRatPole β n) x` equals
`Approximation.stengerRational β (Real.pi / 2) (n - 3) x`. -/
theorem ratPartFrac_stenger_eq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ} (hn : 4 ≤ n)
    {x : ℝ} (hx : 0 ≤ x) :
    ratPartFrac (stengerRatA0 β n) (stengerRatWeight β n) (stengerRatPole β n) x =
      Approximation.stengerRational β (Real.pi / 2) (n - 3) x := by
  classical
  let m : ℕ := n - 3
  let τ : ℝ := Approximation.stengerStep β (Real.pi / 2) m
  let M₁ : ℕ := Approximation.stengerM1 β (Real.pi / 2) m
  let M₂ : ℕ := Approximation.stengerM2 β (Real.pi / 2) m
  let N : ℕ := stengerActiveCount β n
  have hN_eq : N = M₁ + M₂ + 1 := by
    dsimp [N, M₁, M₂, m]; rw [stengerActiveCount_def]; simp only [hn, ↓reduceIte]
  have hN_le : N ≤ n := (stengerActiveCount_bounds hβ0 hβ1 hn).2
  have hstep_eq : stengerLogStep β n = τ := by
    dsimp [τ, m]; rw [stengerLogStep_def]; simp only [hn, ↓reduceIte]
  let activeFin : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.1 < N
  have hsum_filter :
      (∑ k : Fin n, stengerRatWeight β n k / (1 + x / stengerRatPole β n k)) =
        ∑ k ∈ activeFin,
          (-Approximation.stengerWeight β τ (-(M₁ : ℤ) + (k.1 : ℤ))) /
            (1 + x / Real.exp (((-(M₁ : ℤ) + (k.1 : ℤ) : ℤ) : ℝ) * τ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.1 < N)]
    have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < N),
        stengerRatWeight β n k / (1 + x / stengerRatPole β n k)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      change (if 4 ≤ n ∧ k.1 < N then _ else 0) / _ = 0
      simp only [hk, and_false, ↓reduceIte, zero_div]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [activeFin, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hw : stengerRatWeight β n k =
        -Approximation.stengerWeight β τ (-(M₁ : ℤ) + (k.1 : ℤ)) := by
      unfold stengerRatWeight
      change (if 4 ≤ n ∧ k.1 < N then _ else 0) = _
      simp only [hn, hk, and_self, ↓reduceIte, τ, M₁, m]
    have hp : stengerRatPole β n k =
        Real.exp (((-(M₁ : ℤ) + (k.1 : ℤ) : ℤ) : ℝ) * τ) := by
      unfold stengerRatPole; rw [hstep_eq]
    rw [hw, hp]
  have hbij :
      (∑ k ∈ activeFin,
          (-Approximation.stengerWeight β τ (-(M₁ : ℤ) + (k.1 : ℤ))) /
            (1 + x / Real.exp (((-(M₁ : ℤ) + (k.1 : ℤ) : ℤ) : ℝ) * τ))) =
        ∑ j ∈ Finset.Icc (-(M₁ : ℤ)) (M₂ : ℤ),
          (-Approximation.stengerWeight β τ j) / (1 + x / Real.exp ((j : ℝ) * τ)) := by
    refine Finset.sum_bij (fun (k : Fin n) _ ↦ -(M₁ : ℤ) + (k.1 : ℤ)) ?_ ?_ ?_ ?_
    · intro k hk; simp only [activeFin, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [Finset.mem_Icc]; omega
    · intro k₁ _ k₂ _ heq; ext; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      let idx : ℕ := (j + (M₁ : ℤ)).toNat
      have hidx_lt : idx < N := by dsimp [idx]; omega
      exact ⟨⟨idx, lt_of_lt_of_le hidx_lt hN_le⟩, by simp [activeFin, hidx_lt],
        by dsimp [idx]; omega⟩
    · intro _ _; rfl
  have ha0 : stengerRatA0 β n =
      ∑ j ∈ Finset.Icc (-(M₁ : ℤ)) (M₂ : ℤ), Approximation.stengerWeight β τ j := by
    unfold stengerRatA0; simp only [hn, ↓reduceIte, M₁, M₂, τ, m]
  rw [ratPartFrac_def, ha0, hsum_filter, hbij, ← Finset.sum_add_distrib,
    Approximation.stengerRational_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Approximation.stengerWeight_def]
  change (Real.sin (Real.pi * β) / Real.pi * τ * Real.exp (β * (j : ℝ) * τ)) +
      (-(Real.sin (Real.pi * β) / Real.pi * τ * Real.exp (β * (j : ℝ) * τ))) /
        (1 + x / Real.exp ((j : ℝ) * τ)) =
    Real.sin (Real.pi * β) / Real.pi * τ *
      (Real.exp (β * (j : ℝ) * τ) * (x / (Real.exp ((j : ℝ) * τ) + x)))
  rw [div_exp_add_eq_one_sub_pole ((j : ℝ) * τ) x hx]; ring

private lemma stenger_exponent_eq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (m : ℕ) :
    Real.sqrt (2 * Real.pi * (Real.pi / 2) * β * (1 - β) * (m : ℝ)) =
      Real.pi * Real.sqrt (β * (1 - β)) * Real.sqrt (m : ℝ) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hrew : 2 * Real.pi * (Real.pi / 2) * β * (1 - β) * (m : ℝ) =
      (Real.pi ^ 2 * (β * (1 - β))) * (m : ℝ) := by ring
  rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg Real.pi),
    Real.sqrt_sq Real.pi_pos.le, mul_assoc]

private lemma stengerStep_pi_div_two_eq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (m : ℕ) :
    Approximation.stengerStep β (Real.pi / 2) m =
      (Real.pi / Real.sqrt (β * (1 - β))) / Real.sqrt (m : ℝ) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  rw [Approximation.stengerStep_def]
  have hnum : 2 * Real.pi * (Real.pi / 2) = Real.pi ^ 2 := by ring
  rw [hnum, ← div_div, Real.sqrt_div (by positivity), Real.sqrt_div (sq_nonneg Real.pi),
    Real.sqrt_sq Real.pi_pos.le]

private lemma sqrt_sub_sqrt_sub_three_le {n : ℕ} (hn : 4 ≤ n) :
    Real.sqrt (n : ℝ) ≤ Real.sqrt ((n - 3 : ℕ) : ℝ) + 3 / 2 := by
  have hsqrt1 : 1 ≤ Real.sqrt ((n - 3 : ℕ) : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n - 3))
  have hn_eq : (n : ℝ) = ((n - 3 : ℕ) : ℝ) + 3 := by exact_mod_cast (by omega : n = n - 3 + 3)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (by positivity), hn_eq]; nlinarith

private lemma log_two_le_pi_div_two : Real.log 2 ≤ Real.pi / 2 := by
  have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp two_pos).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  linarith [Real.one_le_pi_div_two]

/-- Explicit Stenger error bound on $[0, 1]$ for `branchPower β` ($0 < \beta < 1$) whenever
$n \ge 4$ satisfies $\pi\sqrt{\beta(1-\beta)(n - 3)} \ge \log 2$. -/
theorem norm_branchPower_sub_stengerRatPartFrac_le_of_large {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {n : ℕ} (hn : 4 ≤ n)
    (hn_log : Real.log 2 ≤ Real.pi * Real.sqrt (β * (1 - β)) * Real.sqrt ((n - 3 : ℕ) : ℝ)) :
    ‖branchPower β hβ0 -
        ratPartFracMap (stengerRatA0 β n) (stengerRatWeight β n) (stengerRatPole β n)
          (stengerRatPole_pos β n)‖ ≤
      (Approximation.stengerConst β (Real.pi / 2) *
          Real.exp ((3 / 2) * (Real.pi * Real.sqrt (β * (1 - β))))) *
        Real.exp (-(Real.pi * Real.sqrt (β * (1 - β))) * Real.sqrt (n : ℝ)) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hC_pos : 0 < Real.pi * Real.sqrt (β * (1 - β)) :=
    mul_pos Real.pi_pos (Real.sqrt_pos.mpr (mul_pos hβ0 h1β))
  have hconst_pos : 0 < Approximation.stengerConst β (Real.pi / 2) :=
    Approximation.stengerConst_pos hβ0 hβ1 (by positivity) (by linarith [Real.pi_pos])
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  change |branchPower β hβ0 x -
      ratPartFracMap (stengerRatA0 β n) (stengerRatWeight β n) (stengerRatPole β n)
        (stengerRatPole_pos β n) x| ≤ _
  rw [branchPower_apply, ratPartFracMap_apply, ratPartFrac_stenger_eq hβ0 hβ1 hn x.2.1]
  have hn_log' : Real.log 2 ≤
      Real.sqrt (2 * Real.pi * (Real.pi / 2) * β * (1 - β) * ((n - 3 : ℕ) : ℝ)) := by
    rwa [stenger_exponent_eq hβ0 hβ1 (n - 3)]
  have herr := Approximation.abs_rpow_sub_stengerRational_le hβ0 hβ1
    (d := Real.pi / 2) (n := n - 3) (by positivity) (by linarith [Real.pi_pos]) (by omega)
    hn_log' x.2.1 x.2.2
  rw [stenger_exponent_eq hβ0 hβ1 (n - 3)] at herr
  have hsqrt := sqrt_sub_sqrt_sub_three_le hn
  have hexp_le : Real.exp (-(Real.pi * Real.sqrt (β * (1 - β)) * Real.sqrt ((n - 3 : ℕ) : ℝ))) ≤
      Real.exp ((3 / 2) * (Real.pi * Real.sqrt (β * (1 - β)))) *
        Real.exp (-(Real.pi * Real.sqrt (β * (1 - β))) * Real.sqrt (n : ℝ)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  exact herr.trans ((mul_le_mul_of_nonneg_left hexp_le hconst_pos.le).trans_eq (by ring))

/-- **General root-exponential rational approximation of $x^\beta$ on $[0, 1]$** ($0 < \beta < 1$):
Stenger's partial-fraction approximants converge at rate $O(\exp(-\pi\sqrt{\beta(1-\beta)n}))$. -/
theorem isBigO_branchPower_sub_stengerRatPartFrac {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (fun n : ℕ ↦
      ‖branchPower β hβ0 -
        ratPartFracMap (stengerRatA0 β n) (stengerRatWeight β n) (stengerRatPole β n)
          (stengerRatPole_pos β n)‖) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.exp (-(Real.pi * Real.sqrt (β * (1 - β))) * Real.sqrt (n : ℝ))) := by
  let C : ℝ := Real.pi * Real.sqrt (β * (1 - β))
  have hC_pos : 0 < C := mul_pos Real.pi_pos (Real.sqrt_pos.mpr (mul_pos hβ0 (sub_pos.mpr hβ1)))
  let n₀ : ℕ := max 4 (Nat.ceil ((Real.log 2 / C) ^ 2) + 3)
  refine Asymptotics.IsBigO.of_bound
    (Approximation.stengerConst β (Real.pi / 2) * Real.exp ((3 / 2) * C)) ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hm_ge : (Real.log 2 / C) ^ 2 ≤ ((n - 3 : ℕ) : ℝ) := by
    have h2 : Nat.ceil ((Real.log 2 / C) ^ 2) + 3 ≤ n := (le_max_right _ _).trans hn
    exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ n - 3))
  have hlog : Real.log 2 ≤ C * Real.sqrt ((n - 3 : ℕ) : ℝ) := by
    have hnn : 0 ≤ Real.log 2 / C := div_nonneg (Real.log_nonneg one_le_two) hC_pos.le
    have hsqrt : Real.log 2 / C ≤ Real.sqrt ((n - 3 : ℕ) : ℝ) := by
      simpa [Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hm_ge
    exact (div_le_iff₀ hC_pos).mp hsqrt |>.trans_eq (mul_comm _ _)
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
  exact norm_branchPower_sub_stengerRatPartFrac_le_of_large hβ0 hβ1 hn4 hlog

/-- **Explicit all-$n$ root-exponential rational convergence for $f(x) = \sqrt{x}$ on $[0, 1]$**
with explicit rate constant $C = \pi / 2 > 0$. -/
theorem exists_rootExp_ratPartFrac_modelSqrt :
    ∃ M > 0, ∀ n : ℕ,
      ‖modelSqrt -
          ratPartFracMap (stengerRatA0 (1 / 2) n) (stengerRatWeight (1 / 2) n)
            (stengerRatPole (1 / 2) n) (stengerRatPole_pos (1 / 2) n)‖ ≤
        M * Real.exp (-(Real.pi / 2) * Real.sqrt (n : ℝ)) := by
  have hC_half : Real.pi * Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = Real.pi / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; ring
  let M : ℝ :=
    max (Approximation.stengerConst (1 / 2) (Real.pi / 2) * Real.exp ((3 / 2) * (Real.pi / 2)))
      (Real.exp Real.pi)
  refine ⟨M, lt_max_of_lt_right (Real.exp_pos Real.pi), fun n ↦ ?_⟩
  by_cases hn4 : 4 ≤ n
  · have hm1 : 1 ≤ Real.sqrt ((n - 3 : ℕ) : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n - 3))
    have hlog : Real.log 2 ≤
        Real.pi * Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) * Real.sqrt ((n - 3 : ℕ) : ℝ) := by
      rw [hC_half]; nlinarith [log_two_le_pi_div_two, Real.pi_pos]
    have hbound := norm_branchPower_sub_stengerRatPartFrac_le_of_large
      (β := 1 / 2) (by norm_num) (by norm_num) hn4 hlog
    rw [branchPower_one_half, hC_half] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hzero : ratPartFracMap (stengerRatA0 (1 / 2) n) (stengerRatWeight (1 / 2) n)
        (stengerRatPole (1 / 2) n) (stengerRatPole_pos (1 / 2) n) = 0 := by
      ext x
      simp only [ratPartFracMap_apply, ContinuousMap.zero_apply, ratPartFrac_def, stengerRatA0,
        stengerRatWeight, hn4, false_and, ↓reduceIte, zero_div, Finset.sum_const_zero, add_zero]
    rw [hzero, sub_zero, norm_modelSqrt]
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,
      by linarith [show (n : ℝ) ≤ 4 by exact_mod_cast (by omega : n ≤ 4)]⟩
    have h1 : (1 : ℝ) ≤ Real.exp Real.pi * Real.exp (-(Real.pi / 2) * Real.sqrt (n : ℝ)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [Real.pi_pos])
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- **Asymptotic root-exponential rational convergence for $f(x) = \sqrt{x}$ on $[0, 1]$** with
rate $C = \pi / 2 > 0$. -/
theorem isBigO_modelSqrt_sub_stengerRatPartFrac :
    (fun n : ℕ ↦
      ‖modelSqrt -
        ratPartFracMap (stengerRatA0 (1 / 2) n) (stengerRatWeight (1 / 2) n)
          (stengerRatPole (1 / 2) n) (stengerRatPole_pos (1 / 2) n)‖) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.exp (-(Real.pi / 2) * Real.sqrt (n : ℝ))) := by
  obtain ⟨M, _, hM⟩ := exists_rootExp_ratPartFrac_modelSqrt
  refine Asymptotics.IsBigO.of_bound M (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hM n

/-- **Explicit all-$n$ root-exponential sigmoidal convergence for $F(s) = e^{s / 2}$ on
$(-\infty, 0]$** with rate $C = \pi / 2 > 0$. -/
theorem exists_rootExp_sigmoidApprox_transplantedSqrt :
    ∃ M > 0, ∀ n : ℕ,
      ‖transplantedSqrt -
          sigmoidApproxBCF (stengerRatA0 (1 / 2) n) (stengerRatWeight (1 / 2) n)
            (stengerSigmoidCenter (1 / 2) n)‖ ≤
        M * Real.exp (-(Real.pi / 2) * Real.sqrt (n : ℝ)) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_rootExp_ratPartFrac_modelSqrt
  refine ⟨M, hM_pos, fun n ↦ ?_⟩
  have heq := norm_sub_sigmoidApproxBCF_eq_norm_sub_ratPartFracMap modelSqrt
    (stengerRatA0 (1 / 2) n) (stengerRatWeight (1 / 2) n) (stengerRatPole (1 / 2) n)
    (stengerRatPole_pos (1 / 2) n)
  rw [logPullbackBCF_modelSqrt] at heq
  change ‖transplantedSqrt -
      sigmoidApproxBCF (stengerRatA0 (1 / 2) n) (stengerRatWeight (1 / 2) n)
        (fun k ↦ Real.log (stengerRatPole (1 / 2) n k))‖ ≤ _
  rw [heq]; exact hM n

/-- **Asymptotic root-exponential sigmoidal convergence for $F(s) = e^{s / 2}$ on $(-\infty, 0]$**
with rate $C = \pi / 2 > 0$. -/
theorem isBigO_transplantedSqrt_sub_stengerSigmoidApprox :
    (fun n : ℕ ↦
      ‖transplantedSqrt -
        sigmoidApproxBCF (stengerRatA0 (1 / 2) n) (stengerRatWeight (1 / 2) n)
          (stengerSigmoidCenter (1 / 2) n)‖) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.exp (-(Real.pi / 2) * Real.sqrt (n : ℝ))) := by
  obtain ⟨M, _, hM⟩ := exists_rootExp_sigmoidApprox_transplantedSqrt
  refine Asymptotics.IsBigO.of_bound M (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hM n

/-- **General root-exponential sigmoidal convergence for $F_\beta(s) = e^{\beta s}$ on
$(-\infty, 0]$** ($0 < \beta < 1$) at rate $O(\exp(-\pi\sqrt{\beta(1-\beta)n}))$. -/
theorem isBigO_transplantedBranchPower_sub_stengerSigmoidApprox {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    (fun n : ℕ ↦
      ‖transplantedBranchPower β hβ0 -
        sigmoidApproxBCF (stengerRatA0 β n) (stengerRatWeight β n)
          (stengerSigmoidCenter β n)‖) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.exp (-(Real.pi * Real.sqrt (β * (1 - β))) * Real.sqrt (n : ℝ))) := by
  refine (isBigO_branchPower_sub_stengerRatPartFrac hβ0 hβ1).congr_left fun n ↦ ?_
  have heq := norm_sub_sigmoidApproxBCF_eq_norm_sub_ratPartFracMap (branchPower β hβ0)
    (stengerRatA0 β n) (stengerRatWeight β n) (stengerRatPole β n) (stengerRatPole_pos β n)
  rw [logPullbackBCF_branchPower] at heq
  exact heq.symm

/-- **Compactified $[-\infty, 0]$ root-exponential sigmoidal convergence** for
`transplantedSqrtEReal`. -/
theorem isBigO_transplantedSqrtEReal_sub_stengerSigmoidApproxEReal :
    (fun n : ℕ ↦
      ‖transplantedSqrtEReal -
        sigmoidApproxEReal (stengerRatA0 (1 / 2) n) (stengerRatWeight (1 / 2) n)
          (stengerSigmoidCenter (1 / 2) n)‖) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.exp (-(Real.pi / 2) * Real.sqrt (n : ℝ))) := by
  refine isBigO_modelSqrt_sub_stengerRatPartFrac.congr_left fun n ↦ ?_
  exact (norm_sub_sigmoidApproxEReal_eq_norm_sub_ratPartFracMap modelSqrt
    (stengerRatA0 (1 / 2) n) (stengerRatWeight (1 / 2) n) (stengerRatPole (1 / 2) n)
    (stengerRatPole_pos (1 / 2) n)).symm

/-- **Root-exponential neural-network approximation of $F(s) = e^{s / 2}$ on $(-\infty, 0]$**
by width-$n$ `NeuralNetwork.ANN.singleHiddenLayer1D` networks with activation `Real.sigmoid`. -/
theorem exists_singleHiddenLayer1D_rootExp_transplantedSqrt :
    ∃ M > 0, ∀ (n : ℕ) (s : ℝ), s ≤ 0 →
      |Real.exp (s / 2) -
          (NeuralNetwork.ANN.singleHiddenLayer1D (fun _ ↦ (1 : ℝ))
            (-stengerSigmoidCenter (1 / 2) n) (-stengerRatWeight (1 / 2) n)
            (stengerRatA0 (1 / 2) n + ∑ k : Fin n, stengerRatWeight (1 / 2) n k)).realize
            Real.sigmoid (fun _ ↦ s) 0| ≤
        M * Real.exp (-(Real.pi / 2) * Real.sqrt (n : ℝ)) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_rootExp_sigmoidApprox_transplantedSqrt
  refine ⟨M, hM_pos, fun n s hs ↦ ?_⟩
  rw [← sigmoidApprox_eq_realize_singleHiddenLayer1D]
  have hpt := BoundedContinuousFunction.norm_coe_le_norm
    (transplantedSqrt -
      sigmoidApproxBCF (stengerRatA0 (1 / 2) n) (stengerRatWeight (1 / 2) n)
        (stengerSigmoidCenter (1 / 2) n)) ⟨s, hs⟩
  have hpt' : |Real.exp (s / 2) -
      sigmoidApprox (stengerRatA0 (1 / 2) n) (stengerRatWeight (1 / 2) n)
        (stengerSigmoidCenter (1 / 2) n) s| ≤
      ‖transplantedSqrt -
        sigmoidApproxBCF (stengerRatA0 (1 / 2) n) (stengerRatWeight (1 / 2) n)
          (stengerSigmoidCenter (1 / 2) n)‖ := by
    simpa [Real.norm_eq_abs] using hpt
  exact hpt'.trans (hM n)

/-- **Discretization step scaling $\Delta s_k = O(1 / \sqrt{n})$** for general $0 < \beta < 1$. -/
theorem isBigO_stengerLogStep {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (fun n : ℕ ↦ stengerLogStep β n) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  let K : ℝ := 2 * Real.pi / Real.sqrt (β * (1 - β))
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hstep_pos : 0 < stengerLogStep β n := stengerLogStep_pos hβ0 hβ1 n
  rw [Real.norm_of_nonneg hstep_pos.le, Real.norm_of_nonneg (by positivity), stengerLogStep_def]
  simp only [hn, ↓reduceIte]
  rw [stengerStep_pi_div_two_eq hβ0 hβ1 (n - 3)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_ge : (n : ℝ) / 4 ≤ ((n - 3 : ℕ) : ℝ) := by
    linarith [show (n : ℝ) ≤ 4 * ((n - 3 : ℕ) : ℝ) by exact_mod_cast (by omega : n ≤ 4 * (n - 3))]
  have hsqrt_m : Real.sqrt (n : ℝ) / 2 ≤ Real.sqrt ((n - 3 : ℕ) : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hm_ge
    rwa [Real.sqrt_div hn_pos.le, show Real.sqrt 4 = (2 : ℝ) by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
  calc Real.pi / Real.sqrt (β * (1 - β)) / Real.sqrt ((n - 3 : ℕ) : ℝ)
      ≤ Real.pi / Real.sqrt (β * (1 - β)) / (Real.sqrt (n : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity)
          (div_pos (Real.sqrt_pos.mpr hn_pos) two_pos) hsqrt_m
    _ = K * (1 / Real.sqrt (n : ℝ)) := by dsimp [K]; ring

/-- **Discretization step scaling $\Delta s_k = O(1 / \sqrt{n})$** at $\beta = 1 / 2$. -/
theorem isBigO_stengerLogStep_one_half :
    (fun n : ℕ ↦ stengerLogStep (1 / 2) n) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) :=
  isBigO_stengerLogStep (by norm_num) (by norm_num)

/-- **Grid truncation extent scaling $\lvert s_{\min}\rvert = O(\sqrt{n})$** for general
$0 < \beta < 1$. -/
theorem isBigO_abs_stengerMinCenter {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (fun n : ℕ ↦ |stengerMinCenter β n|) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ)) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  let K : ℝ := 2 * Real.pi / Real.sqrt (β * (1 - β))
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  let m : ℕ := n - 3
  have hm_pos : 0 < m := by omega
  have hstep_pos : 0 < stengerLogStep β n := stengerLogStep_pos hβ0 hβ1 n
  rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    stengerMinCenter_def, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos hstep_pos, Approximation.stengerM1_eq_ceil hβ0 hβ1 (by positivity) hm_pos]
  have hceil_le : (Nat.ceil ((1 - β) * (m : ℝ)) : ℝ) ≤ 2 * (m : ℝ) := by
    have hlt := (Nat.ceil_lt_add_one (mul_nonneg h1β.le (Nat.cast_nonneg m))).le
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    nlinarith
  have hm_div : (m : ℝ) / Real.sqrt (m : ℝ) = Real.sqrt (m : ℝ) :=
    (div_eq_iff (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)).ne').mpr
      (by rw [← sq, Real.sq_sqrt (Nat.cast_nonneg m)])
  have hm_step : (m : ℝ) * stengerLogStep β n =
      (Real.pi / Real.sqrt (β * (1 - β))) * Real.sqrt (m : ℝ) := by
    rw [stengerLogStep_def]; simp only [hn, ↓reduceIte]
    change (m : ℝ) * Approximation.stengerStep β (Real.pi / 2) m = _
    rw [stengerStep_pi_div_two_eq hβ0 hβ1 m, mul_div_left_comm, hm_div]
  have hsqrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (Nat.sub_le n 3))
  calc (Nat.ceil ((1 - β) * (m : ℝ)) : ℝ) * stengerLogStep β n
      ≤ (2 * (m : ℝ)) * stengerLogStep β n :=
        mul_le_mul_of_nonneg_right hceil_le hstep_pos.le
    _ = 2 * ((m : ℝ) * stengerLogStep β n) := by ring
    _ = K * Real.sqrt (m : ℝ) := by rw [hm_step]; dsimp [K]; ring
    _ ≤ K * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)

/-- **Grid truncation extent scaling $\lvert s_{\min}\rvert = O(\sqrt{n})$** at
$\beta = 1 / 2$. -/
theorem isBigO_abs_stengerMinCenter_one_half :
    (fun n : ℕ ↦ |stengerMinCenter (1 / 2) n|) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ)) :=
  isBigO_abs_stengerMinCenter (by norm_num) (by norm_num)

/-- **Grid truncation extent scaling $s_{\min} = O(\sqrt{n})$** for general $0 < \beta < 1$. -/
theorem isBigO_stengerMinCenter {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (fun n : ℕ ↦ stengerMinCenter β n) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ)) := by
  obtain ⟨C, hC⟩ := (isBigO_abs_stengerMinCenter hβ0 hβ1).bound
  refine Asymptotics.IsBigO.of_bound C (hC.mono fun n hn ↦ ?_)
  simpa only [Real.norm_eq_abs, abs_abs] using hn

/-- **Grid truncation extent scaling $s_{\min} = O(\sqrt{n})$** at $\beta = 1 / 2$. -/
theorem isBigO_stengerMinCenter_one_half :
    (fun n : ℕ ↦ stengerMinCenter (1 / 2) n) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ)) :=
  isBigO_stengerMinCenter (by norm_num) (by norm_num)

end StengerRootExponential

end Papers.arxiv_2303_01967
