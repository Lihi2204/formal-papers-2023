module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hassan Abdelraouf, Eric Feron, and Jeff Shamma,
"Algebraic Lyapunov Functions for Homogeneous Dynamic Systems", arXiv:2303.02185 (v1),
https://arxiv.org/abs/2303.02185. Original paper copyright (c) 2023 Hassan Abdelraouf, Eric Feron,
and Jeff Shamma, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or copyright holders is implied. See
Papers/arxiv-2303.02185/README.md. -/

public import PaperLib.Algebra.Order.RealNullstellensatz
public import PaperLib.Analysis.MvPolynomial.MarkovBernstein.Multivariate
public import PaperLib.Analysis.ODE.ControlBarrier
public import TauCeti.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Invariant Polynomial Sublevel Sets, S-Procedure SOS Certificates, and Homogenization

This module formalizes Section 3 (*Invariant polynomial sets*) and the polynomial homogenization
construction at the beginning of Section 4 (*Contribution: Algebraic Lyapunov functions*) of
Hassan Abdelraouf, Eric Feron, and Jeff Shamma, *"Algebraic Lyapunov Functions for Homogeneous
Dynamic Systems"*, `arXiv:2303.02185v1`.

Given a real multivariate polynomial $P \in \mathbb{R}[x_1, \dots, x_n]$ on
`EuclideanSpace ℝ σ` and an autonomous vector field $f : \mathbb{R}^\sigma \to \mathbb{R}^\sigma$:

1. **Polynomial sublevel, interior sublevel, and zero level sets**:
   `polySublevelSet`, `polyInteriorSublevelSet`, and
   `polyZeroSet` model $\{x \mid P(x) \le 0\}$, $\{x \mid P(x) < 0\}$, and
   $\{x \mid P(x) = 0\}$, together with smoothness and continuity of Euclidean polynomial
   evaluation, closedness/openness, and compactness under sublevel boundedness.
2. **Polynomial Lie derivatives and strict boundary crossing**:
   `polyLieDeriv` pairs `MvPolynomial.euclideanGrad` with $f(x)$, satisfies the chain
   rule along curves and forward ODE trajectories, and yields forward invariance of
   `polySublevelSet P` (`eval_le_zero_of_isLocalForwardODESol`,
   `isForwardInvariant_polySublevelSet`) as well as strict interior entry for positive
   times (`eval_lt_zero_of_isGlobalForwardODESol`) under the strict boundary-crossing
   condition `IsStrictBoundaryCrossing` ($\dot{P}(x) < 0$ whenever $P(x) = 0$).
3. **S-procedure and Sum-of-Squares (SOS) relaxations**:
   `isStrictBoundaryCrossing_of_sProcedure` and its polynomial-field SOS counterparts
   (`evalPolyField`, `formalLieDeriv`,
   `eval_nonneg_of_isSumSq`, `isStrictBoundaryCrossing_of_isSumSq`,
   `isStrictBoundaryCrossing_of_isSumSq_sub_residual`) certify strict boundary
   crossing and forward invariance from $U_1 (\nabla P \cdot f) + U_2 P < 0$ and sum-of-squares
   decompositions, accompanied by positive and negative Euclidean sphere benchmarks.
4. **Homogeneous decomposition and homogenization $\tilde{P}(x, \tau)$**:
   `sum_homogeneousComponent_of_totalDegree_le`, `homogenizeDeg`, and
   `evalHomogenize` rewrite $P(x) = \sum_{i=0}^p M_i(x)$ and construct the degree-$p$
   homogenization $\tilde{P}(x, \tau) = \sum_{i=0}^p M_i(x) \tau^{p-i}$, establishing joint
   homogeneity, scaling laws $\tilde{P}(x, c) = c^p P(c^{-1} x)$, level-set scaling equivalences
   (including $\tilde{P}(2x, 2) = 0$ when $P(x) = 0$), smoothness, and Fréchet and $\tau$-partial
   derivatives at roots of $\tilde{P}(x, c) = 0$.

## Main declarations

* `polySublevelSet`, `polyInteriorSublevelSet`,
  `polyZeroSet`, `continuous_eval_euclidean`,
  `contDiff_eval_euclidean`, `hasFDerivAt_eval_euclidean`,
  `isCompact_polySublevelSet`, `isCompact_polyZeroSet`.
* `polyLieDeriv`, `hasDerivWithinAt_eval_euclidean_comp`,
  `IsStrictBoundaryCrossing`, `eval_le_zero_of_isLocalForwardODESol`,
  `isForwardInvariant_polySublevelSet`,
  `eval_lt_zero_of_isGlobalForwardODESol`.
* `isStrictBoundaryCrossing_of_sProcedure`, `evalPolyField`,
  `formalLieDeriv`, `eval_formalLieDeriv`,
  `eval_nonneg_of_isSumSq`, `isStrictBoundaryCrossing_of_isSumSq`,
  `isForwardInvariant_polySublevelSet_of_isSumSq`,
  `not_isStrictBoundaryCrossing_zero_of_nonempty`,
  `isStrictBoundaryCrossing_sum_X_sq_sub_one`.
* `sum_homogeneousComponent_of_totalDegree_le`, `homogenizeDeg`,
  `evalHomogenize`, `isHomogeneous_homogenizeDeg`,
  `evalHomogenize_smul`, `evalHomogenize_eq_pow_mul_eval_inv_smul`,
  `evalHomogenize_eq_zero_iff`, `evalHomogenize_smul_self_eq_zero`,
  `evalHomogenize_two_smul_eq_zero`, `hasFDerivAt_evalHomogenize`,
  `hasDerivAt_evalHomogenize_right`,
  `hasDerivAt_evalHomogenize_of_eq_zero`.

## Source correspondence

* Section 3 (*Invariant polynomial sets*, lines 71–80, `\label{crit_cond}`) of
  `arXiv:2303.02185v1`: `polySublevelSet`, `polyInteriorSublevelSet`,
  `polyZeroSet`, `continuous_eval_euclidean`,
  `contDiff_eval_euclidean`, `hasFDerivAt_eval_euclidean`,
  `isCompact_polySublevelSet`, `isCompact_polyZeroSet`,
  `polyLieDeriv`, `IsStrictBoundaryCrossing`,
  `eval_le_zero_of_isLocalForwardODESol`,
  `isForwardInvariant_polySublevelSet`,
  `eval_lt_zero_of_isGlobalForwardODESol`,
  `not_isStrictBoundaryCrossing_zero_of_nonempty`.
* Section 3 (*S-procedure and Sum-of-Squares relaxation*, lines 80–84) of `arXiv:2303.02185v1`:
  `isStrictBoundaryCrossing_of_sProcedure`,
  `isStrictBoundaryCrossing_of_sProcedure_pos`,
  `isForwardInvariant_polySublevelSet_of_sProcedure`,
  `evalPolyField`, `formalLieDeriv`, `eval_formalLieDeriv`,
  `eval_nonneg_of_isSumSq`,
  `isStrictBoundaryCrossing_of_isSumSq_sub_residual`,
  `isStrictBoundaryCrossing_of_isSumSq`,
  `isForwardInvariant_polySublevelSet_of_isSumSq`,
  `isStrictBoundaryCrossing_sum_X_sq_sub_one`.
* Section 4 (*Homogeneous decomposition and homogenization $\tilde{P}(x, \tau)$*, lines 85–95) of
  `arXiv:2303.02185v1`: `sum_homogeneousComponent_of_totalDegree_le`,
  `homogenizeDeg`, `evalHomogenize`,
  `evalHomogenize_eq_sum`, `isHomogeneous_homogenizeDeg`,
  `evalHomogenize_smul`, `evalHomogenize_zero_left`,
  `evalHomogenize_zero_right`, `evalHomogenize_one`,
  `evalHomogenize_eq_pow_mul_eval_inv_smul`,
  `evalHomogenize_eq_zero_iff`, `evalHomogenize_smul_self_eq_zero`,
  `evalHomogenize_two_smul_eq_zero`, `contDiff_evalHomogenize`,
  `hasFDerivAt_evalHomogenize`, `hasDerivAt_evalHomogenize_right`,
  `hasFDerivAt_evalHomogenize_of_ne_zero`,
  `hasFDerivAt_evalHomogenize_left_of_ne_zero`,
  `hasDerivAt_evalHomogenize_right_of_ne_zero`,
  `hasDerivAt_evalHomogenize_of_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2303_02185

open Filter MvPolynomial Set Topology
open scoped RealInnerProductSpace

/-! ### 1. Polynomial sublevel, interior sublevel, and zero level sets -/

section SublevelDefs
variable {σ : Type*}

/-- The closed polynomial sublevel set $\{x \in E_\sigma \mid P(x) \le 0\}$ of `P`. -/
def polySublevelSet (P : MvPolynomial σ ℝ) : Set (EuclideanSpace ℝ σ) :=
  {x : EuclideanSpace ℝ σ | eval x P ≤ 0}

/-- Definitional formula for `polySublevelSet`. -/
theorem polySublevelSet_def (P : MvPolynomial σ ℝ) :
    polySublevelSet P = {x : EuclideanSpace ℝ σ | eval x P ≤ 0} := rfl

@[simp, grind =]
theorem mem_polySublevelSet_iff {P : MvPolynomial σ ℝ} {x : EuclideanSpace ℝ σ} :
    x ∈ polySublevelSet P ↔ eval x P ≤ 0 := Iff.rfl

/-- The strict interior sublevel set $\{x \in E_\sigma \mid P(x) < 0\}$ of `P`. -/
def polyInteriorSublevelSet (P : MvPolynomial σ ℝ) : Set (EuclideanSpace ℝ σ) :=
  {x : EuclideanSpace ℝ σ | eval x P < 0}

/-- Definitional formula for `polyInteriorSublevelSet`. -/
theorem polyInteriorSublevelSet_def (P : MvPolynomial σ ℝ) :
    polyInteriorSublevelSet P = {x : EuclideanSpace ℝ σ | eval x P < 0} := rfl

@[simp, grind =]
theorem mem_polyInteriorSublevelSet_iff {P : MvPolynomial σ ℝ} {x : EuclideanSpace ℝ σ} :
    x ∈ polyInteriorSublevelSet P ↔ eval x P < 0 := Iff.rfl

/-- The zero level set $\{x \in E_\sigma \mid P(x) = 0\}$ of `P`. -/
def polyZeroSet (P : MvPolynomial σ ℝ) : Set (EuclideanSpace ℝ σ) :=
  {x : EuclideanSpace ℝ σ | eval x P = 0}

/-- Definitional formula for `polyZeroSet`. -/
theorem polyZeroSet_def (P : MvPolynomial σ ℝ) :
    polyZeroSet P = {x : EuclideanSpace ℝ σ | eval x P = 0} := rfl

@[simp, grind =]
theorem mem_polyZeroSet_iff {P : MvPolynomial σ ℝ} {x : EuclideanSpace ℝ σ} :
    x ∈ polyZeroSet P ↔ eval x P = 0 := Iff.rfl

/-- Every point of the strict sublevel set $\{P < 0\}$ belongs to $\{P \le 0\}$. -/
theorem polyInteriorSublevelSet_subset_polySublevelSet (P : MvPolynomial σ ℝ) :
    polyInteriorSublevelSet P ⊆ polySublevelSet P :=
  fun _ hx ↦ mem_polySublevelSet_iff.mpr (le_of_lt (mem_polyInteriorSublevelSet_iff.mp hx))

/-- Every point of the zero level set $\{P = 0\}$ belongs to $\{P \le 0\}$. -/
theorem polyZeroSet_subset_polySublevelSet (P : MvPolynomial σ ℝ) :
    polyZeroSet P ⊆ polySublevelSet P :=
  fun _ hx ↦ mem_polySublevelSet_iff.mpr (le_of_eq (mem_polyZeroSet_iff.mp hx))

/-- The polynomial sublevel set $\{P \le 0\}$ decomposes into $\{P < 0\} \cup \{P = 0\}$. -/
theorem polySublevelSet_eq_union (P : MvPolynomial σ ℝ) :
    polySublevelSet P = polyInteriorSublevelSet P ∪ polyZeroSet P := by
  ext x; simp [le_iff_lt_or_eq]

/-- The strict interior sublevel set $\{P < 0\}$ and zero level set $\{P = 0\}$ are disjoint. -/
theorem disjoint_polyInteriorSublevelSet_polyZeroSet (P : MvPolynomial σ ℝ) :
    Disjoint (polyInteriorSublevelSet P) (polyZeroSet P) :=
  Set.disjoint_left.mpr fun _ hlt heq ↦ ne_of_lt hlt heq

/-- Evaluation of a real multivariate polynomial on `EuclideanSpace ℝ σ` is continuous. -/
theorem continuous_eval_euclidean (P : MvPolynomial σ ℝ) :
    Continuous (fun x : EuclideanSpace ℝ σ ↦ eval x P) :=
  (continuous_eval P).comp (PiLp.continuous_ofLp 2 (fun _ : σ ↦ ℝ))

/-- The polynomial sublevel set $\{x \mid P(x) \le 0\}$ is closed in `EuclideanSpace ℝ σ`. -/
theorem isClosed_polySublevelSet (P : MvPolynomial σ ℝ) : IsClosed (polySublevelSet P) :=
  isClosed_le (continuous_eval_euclidean P) continuous_const

/-- The polynomial zero level set $\{x \mid P(x) = 0\}$ is closed in `EuclideanSpace ℝ σ`. -/
theorem isClosed_polyZeroSet (P : MvPolynomial σ ℝ) : IsClosed (polyZeroSet P) :=
  isClosed_eq (continuous_eval_euclidean P) continuous_const

/-- The strict polynomial sublevel set $\{x \mid P(x) < 0\}$ is open in `EuclideanSpace ℝ σ`. -/
theorem isOpen_polyInteriorSublevelSet (P : MvPolynomial σ ℝ) :
    IsOpen (polyInteriorSublevelSet P) :=
  isOpen_lt (continuous_eval_euclidean P) continuous_const

end SublevelDefs

section SublevelCompact
variable {σ : Type*} [Finite σ]

/-- If `polySublevelSet P` is bounded in `EuclideanSpace ℝ σ`, then it is compact. -/
theorem isCompact_polySublevelSet {P : MvPolynomial σ ℝ}
    (hB : Bornology.IsBounded (polySublevelSet P)) : IsCompact (polySublevelSet P) := by
  let := Fintype.ofFinite σ
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_polySublevelSet P) hB

/-- If `polySublevelSet P` is bounded in `EuclideanSpace ℝ σ`, then `polyZeroSet P` is compact. -/
theorem isCompact_polyZeroSet {P : MvPolynomial σ ℝ}
    (hB : Bornology.IsBounded (polySublevelSet P)) : IsCompact (polyZeroSet P) := by
  let := Fintype.ofFinite σ
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_polyZeroSet P)
    (hB.subset (polyZeroSet_subset_polySublevelSet P))

end SublevelCompact

section SublevelSmooth
variable {σ : Type*} [Fintype σ]

private lemma analyticOnNhd_eval_euclidean (P : MvPolynomial σ ℝ) :
    AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ σ ↦ eval x P) Set.univ :=
  AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv σ ℝ : EuclideanSpace ℝ σ →L[ℝ] (σ → ℝ)) P

/-- Evaluation of a real multivariate polynomial on `EuclideanSpace ℝ σ` is smooth of any order. -/
theorem contDiff_eval_euclidean {n : WithTop ℕ∞} (P : MvPolynomial σ ℝ) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ σ ↦ eval x P) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ (analyticOnNhd_eval_euclidean P x trivial).contDiffAt

/-- The Fréchet derivative of Euclidean polynomial evaluation at `x` is inner product with
`P.euclideanGrad x`. -/
theorem hasFDerivAt_eval_euclidean (P : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ σ ↦ eval y P) (innerSL ℝ (P.euclideanGrad x)) x := by
  have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ σ ↦ eval y P) x :=
    ((P.hasFDerivAt_eval (EuclideanSpace.equiv σ ℝ x)).comp x
      (EuclideanSpace.equiv σ ℝ).hasFDerivAt).differentiableAt
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext v; exact (P.inner_euclideanGrad_eq_fderiv x v).symm

end SublevelSmooth

/-! ### 2. Polynomial Lie derivative, strict boundary crossing, and forward invariance -/

section LieDerivAndInvariance
variable {σ : Type*} [Fintype σ]

/-- The Lie derivative $\mathcal{L}_f P(x) = \langle \nabla P(x), f(x) \rangle$ of `P` along `f`. -/
noncomputable def polyLieDeriv (P : MvPolynomial σ ℝ)
    (f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ) (x : EuclideanSpace ℝ σ) : ℝ :=
  ⟪P.euclideanGrad x, f x⟫

/-- Definitional formula for `polyLieDeriv` as a function of the state `x`. -/
theorem polyLieDeriv_def (P : MvPolynomial σ ℝ) (f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ) :
    polyLieDeriv P f = fun x ↦ ⟪P.euclideanGrad x, f x⟫ := rfl

@[simp, grind =]
theorem polyLieDeriv_apply (P : MvPolynomial σ ℝ) (f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ)
    (x : EuclideanSpace ℝ σ) : polyLieDeriv P f x = ⟪P.euclideanGrad x, f x⟫ := rfl

/-- The Lie derivative of a constant polynomial along any vector field vanishes. -/
theorem polyLieDeriv_C (a : ℝ) (f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ)
    (x : EuclideanSpace ℝ σ) : polyLieDeriv (C a : MvPolynomial σ ℝ) f x = 0 := by simp

/-- The Lie derivative of the zero polynomial along any vector field vanishes. -/
theorem polyLieDeriv_zero (f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ)
    (x : EuclideanSpace ℝ σ) : polyLieDeriv (0 : MvPolynomial σ ℝ) f x = 0 := by simp

/-- Additivity of `polyLieDeriv` in the polynomial argument. -/
theorem polyLieDeriv_add (P Q : MvPolynomial σ ℝ) (f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ)
    (x : EuclideanSpace ℝ σ) :
    polyLieDeriv (P + Q) f x = polyLieDeriv P f x + polyLieDeriv Q f x := by simp [inner_add_left]

/-- Scalar homogeneity of `polyLieDeriv` in the polynomial argument. -/
theorem polyLieDeriv_smul (a : ℝ) (P : MvPolynomial σ ℝ)
    (f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ) (x : EuclideanSpace ℝ σ) :
    polyLieDeriv (a • P) f x = a * polyLieDeriv P f x := by simp [inner_smul_left]

/-- Chain rule for `eval (x τ) P` along a curve `x` having derivative `v` within `s` at `t`. -/
theorem hasDerivWithinAt_eval_euclidean_comp (P : MvPolynomial σ ℝ)
    {x : ℝ → EuclideanSpace ℝ σ} {v : EuclideanSpace ℝ σ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x v s t) :
    HasDerivWithinAt (fun τ ↦ eval (x τ) P) ⟪P.euclideanGrad (x t), v⟫ s t := by
  simpa only [Function.comp_def, innerSL_apply_apply] using
    (hasFDerivAt_eval_euclidean P (x t)).comp_hasDerivWithinAt t hx

/-- Two-sided chain rule for `eval (x τ) P` along a curve `x` having derivative `v` at `t`. -/
theorem hasDerivAt_eval_euclidean_comp (P : MvPolynomial σ ℝ)
    {x : ℝ → EuclideanSpace ℝ σ} {v : EuclideanSpace ℝ σ} {t : ℝ}
    (hx : HasDerivAt x v t) :
    HasDerivAt (fun τ ↦ eval (x τ) P) ⟪P.euclideanGrad (x t), v⟫ t := by
  simpa only [Function.comp_def, innerSL_apply_apply] using
    (hasFDerivAt_eval_euclidean P (x t)).comp_hasDerivAt t hx

/-- Along a local forward ODE trajectory `x` of $\dot{x} = f(x)$ on `[0, T]`, `τ ↦ eval (x τ) P`
has derivative `polyLieDeriv P f (x t)` within `[0, T]` at every `t ∈ [0, T]`. -/
theorem hasDerivWithinAt_eval_of_isLocalForwardODESol (P : MvPolynomial σ ℝ)
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ} {Ω : Set (EuclideanSpace ℝ σ)}
    {x₀ : EuclideanSpace ℝ σ} {T : ℝ} {x : ℝ → EuclideanSpace ℝ σ}
    (hx : ODE.IsLocalForwardODESol f Ω x₀ T x) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ eval (x τ) P) (polyLieDeriv P f (x t)) (Set.Icc 0 T) t :=
  hasDerivWithinAt_eval_euclidean_comp P (hx.hasDerivWithinAt ht)

/-- Along a global forward ODE trajectory `x` of $\dot{x} = f(x)$ on `[0, ∞)`, `τ ↦ eval (x τ) P`
has derivative `polyLieDeriv P f (x t)` within `[0, ∞)` at every `t ≥ 0`. -/
theorem hasDerivWithinAt_eval_of_isGlobalForwardODESol (P : MvPolynomial σ ℝ)
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ} {Ω : Set (EuclideanSpace ℝ σ)}
    {x₀ : EuclideanSpace ℝ σ} {x : ℝ → EuclideanSpace ℝ σ}
    (hx : ODE.IsGlobalForwardODESol f Ω x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ eval (x τ) P) (polyLieDeriv P f (x t)) (Set.Ici 0) t :=
  hasDerivWithinAt_eval_euclidean_comp P (hx.hasDerivWithinAt ht)

/-- Along a global forward ODE trajectory `x` of $\dot{x} = f(x)$ on `[0, ∞)`, `τ ↦ eval (x τ) P`
has two-sided derivative `polyLieDeriv P f (x t)` at every `t > 0`. -/
theorem hasDerivAt_eval_of_isGlobalForwardODESol (P : MvPolynomial σ ℝ)
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ} {Ω : Set (EuclideanSpace ℝ σ)}
    {x₀ : EuclideanSpace ℝ σ} {x : ℝ → EuclideanSpace ℝ σ}
    (hx : ODE.IsGlobalForwardODESol f Ω x₀ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ eval (x τ) P) (polyLieDeriv P f (x t)) t :=
  hasDerivAt_eval_euclidean_comp P (hx.hasDerivAt ht)

/-- Strict boundary-crossing condition: at every zero `x` of `P`, `polyLieDeriv P f x < 0`, so
trajectories cross `{P = 0}` strictly inward into `{P < 0}`. -/
def IsStrictBoundaryCrossing (P : MvPolynomial σ ℝ)
    (f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ) : Prop :=
  ∀ x ∈ polyZeroSet P, polyLieDeriv P f x < 0

/-- Definitional formula for `IsStrictBoundaryCrossing`. -/
theorem isStrictBoundaryCrossing_def (P : MvPolynomial σ ℝ)
    (f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ) :
    IsStrictBoundaryCrossing P f = ∀ x ∈ polyZeroSet P, polyLieDeriv P f x < 0 := rfl

@[simp, grind =]
theorem isStrictBoundaryCrossing_iff {P : MvPolynomial σ ℝ}
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ} :
    IsStrictBoundaryCrossing P f ↔ ∀ x ∈ polyZeroSet P, polyLieDeriv P f x < 0 := Iff.rfl

/-- Negative benchmark: no polynomial with a nonempty zero level set satisfies strict boundary
crossing along the identically zero vector field. -/
theorem not_isStrictBoundaryCrossing_zero_of_nonempty {P : MvPolynomial σ ℝ}
    (hne : (polyZeroSet P).Nonempty) :
    ¬ IsStrictBoundaryCrossing P 0 := by
  obtain ⟨x, hx⟩ := hne
  intro hcross
  have hlt := hcross x hx
  simp at hlt

/-- **Local Forward Invariance under Strict Boundary Crossing**: if `IsStrictBoundaryCrossing P f`
and `x` is a local forward ODE solution on `[0, T]` starting at `x₀ ∈ polySublevelSet P`, then
`x t ∈ polySublevelSet P` for all `t ∈ [0, T]`. -/
theorem eval_le_zero_of_isLocalForwardODESol {P : MvPolynomial σ ℝ}
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ} (hcross : IsStrictBoundaryCrossing P f)
    {x₀ : EuclideanSpace ℝ σ} (hx₀ : x₀ ∈ polySublevelSet P)
    {T : ℝ} {x : ℝ → EuclideanSpace ℝ σ} (hx : ODE.IsLocalForwardODESol f Set.univ x₀ T x) :
    ∀ t ∈ Set.Icc 0 T, x t ∈ polySublevelSet P := by
  intro t₁ ht₁
  rw [mem_polySublevelSet_iff]
  by_contra hnot
  have ht₁_pos : 0 < eval (x t₁) P := not_le.mp hnot
  let φ : ℝ → ℝ := fun s ↦ eval (x s) P
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) :=
    (continuous_eval_euclidean P).comp_continuousOn hx.continuousOn
  have hφ₀ : φ 0 ≤ 0 := by simpa only [φ, hx.apply_zero] using mem_polySublevelSet_iff.mp hx₀
  let S : Set ℝ := {s ∈ Set.Icc 0 t₁ | φ s ≤ 0}
  have hS_closed : IsClosed S :=
    (hφ_cont.mono (Set.Icc_subset_Icc_right ht₁.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht₁.1⟩, hφ₀⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  let tstar := sSup S
  have htstar_mem : tstar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have htstar_lt : tstar < t₁ := lt_of_le_of_ne htstar_mem.1.2 fun heq ↦
    not_lt_of_ge htstar_mem.2 (heq ▸ ht₁_pos)
  have hpos_after : ∀ s ∈ Set.Ioc tstar t₁, 0 < φ s := fun s hs ↦ by_contra fun hle ↦
    not_le_of_gt hs.1 (le_csSup hS_bdd ⟨⟨htstar_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩)
  have htstar_Icc : tstar ∈ Set.Icc 0 T := ⟨htstar_mem.1.1, htstar_mem.1.2.trans ht₁.2⟩
  have hIoc_sub : Set.Ioc tstar t₁ ⊆ Set.Icc 0 T :=
    fun _ hs ↦ ⟨htstar_mem.1.1.trans hs.1.le, hs.2.trans ht₁.2⟩
  have hne : (𝓝[Set.Ioc tstar t₁] tstar).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT htstar_lt]; infer_instance
  have hφ_ge : 0 ≤ φ tstar :=
    ge_of_tendsto ((hφ_cont tstar htstar_Icc).mono hIoc_sub)
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hpos_after s hs).le)
  have hφ_zero : φ tstar = 0 := le_antisymm htstar_mem.2 hφ_ge
  have hderiv_neg : polyLieDeriv P f (x tstar) < 0 :=
    hcross (x tstar) (mem_polyZeroSet_iff.mpr hφ_zero)
  have hd : HasDerivWithinAt φ (polyLieDeriv P f (x tstar)) (Set.Ioc tstar t₁) tstar :=
    (hasDerivWithinAt_eval_of_isLocalForwardODESol P hx htstar_Icc).mono hIoc_sub
  have hdiff : Set.Ioc tstar t₁ \ {tstar} = Set.Ioc tstar t₁ :=
    sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr fun hm ↦ lt_irrefl _ hm.1)
  have htend : Tendsto (slope φ tstar) (𝓝[Set.Ioc tstar t₁] tstar)
      (𝓝 (polyLieDeriv P f (x tstar))) := by
    simpa only [hdiff] using hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hderiv_nonneg : 0 ≤ polyLieDeriv P f (x tstar) :=
    ge_of_tendsto htend <| eventually_nhdsWithin_of_forall fun s hs ↦ by
      rw [slope_def_field, hφ_zero, sub_zero]
      exact div_nonneg (hpos_after s hs).le (sub_nonneg.mpr hs.1.le)
  linarith

/-- **Global Forward Invariance under Strict Boundary Crossing**: if `IsStrictBoundaryCrossing P f`,
then `polySublevelSet P` is globally forward invariant under `f`. -/
theorem isForwardInvariant_polySublevelSet {P : MvPolynomial σ ℝ}
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ} (hcross : IsStrictBoundaryCrossing P f) :
    ODE.IsForwardInvariant f (polySublevelSet P) := by
  rw [ODE.isForwardInvariant_iff]
  intro x₀ hx₀ x hx t ht
  exact eval_le_zero_of_isLocalForwardODESol hcross hx₀ (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- **Strict Interior Entry for Positive Time**: if `IsStrictBoundaryCrossing P f`,
`x₀ ∈ polySublevelSet P`, and `x` is a global forward ODE solution starting at `x₀`, then
`eval (x t) P < 0` for every strictly positive time `t > 0`. -/
theorem eval_lt_zero_of_isGlobalForwardODESol {P : MvPolynomial σ ℝ}
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ} (hcross : IsStrictBoundaryCrossing P f)
    {x₀ : EuclideanSpace ℝ σ} (hx₀ : x₀ ∈ polySublevelSet P)
    {x : ℝ → EuclideanSpace ℝ σ} (hx : ODE.IsGlobalForwardODESol f Set.univ x₀ x)
    {t : ℝ} (ht : 0 < t) :
    eval (x t) P < 0 := by
  have hle : eval (x t) P ≤ 0 :=
    mem_polySublevelSet_iff.mp (isForwardInvariant_polySublevelSet hcross x₀ hx₀ x hx t ht.le)
  refine lt_of_le_of_ne hle fun hzero ↦ ?_
  have hneg : polyLieDeriv P f (x t) < 0 := hcross (x t) (mem_polyZeroSet_iff.mpr hzero)
  let φ : ℝ → ℝ := fun s ↦ eval (x s) P
  have hd : HasDerivWithinAt φ (polyLieDeriv P f (x t)) (Set.Ico 0 t) t :=
    (hasDerivAt_eval_of_isGlobalForwardODESol P hx ht).hasDerivWithinAt
  have hdiff : Set.Ico 0 t \ {t} = Set.Ico 0 t :=
    sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr fun hm ↦ lt_irrefl _ hm.2)
  have hne : (𝓝[Set.Ico 0 t] t).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT ht]; infer_instance
  have htend : Tendsto (slope φ t) (𝓝[Set.Ico 0 t] t) (𝓝 (polyLieDeriv P f (x t))) := by
    simpa only [hdiff] using hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hnonneg : 0 ≤ polyLieDeriv P f (x t) :=
    ge_of_tendsto htend <| eventually_nhdsWithin_of_forall fun s hs ↦ by
      rw [slope_def_field]
      have hs_le : φ s ≤ 0 :=
        mem_polySublevelSet_iff.mp (isForwardInvariant_polySublevelSet hcross x₀ hx₀ x hx s hs.1)
      exact div_nonneg_of_nonpos (by linarith [hzero]) (sub_nonpos.mpr hs.2.le)
  linarith

/-- Membership reformulation of `eval_lt_zero_of_isGlobalForwardODESol`. -/
theorem mem_polyInteriorSublevelSet_of_isGlobalForwardODESol {P : MvPolynomial σ ℝ}
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ} (hcross : IsStrictBoundaryCrossing P f)
    {x₀ : EuclideanSpace ℝ σ} (hx₀ : x₀ ∈ polySublevelSet P)
    {x : ℝ → EuclideanSpace ℝ σ} (hx : ODE.IsGlobalForwardODESol f Set.univ x₀ x)
    {t : ℝ} (ht : 0 < t) :
    x t ∈ polyInteriorSublevelSet P :=
  eval_lt_zero_of_isGlobalForwardODESol hcross hx₀ hx ht

end LieDerivAndInvariance

/-! ### 3. S-procedure and Sum-of-Squares relaxations -/

section PolyFieldDefs
variable {σ : Type*}

/-- Euclidean vector field $x \mapsto (F_i(x))_{i \in \sigma}$ evaluated from `F`. -/
noncomputable def evalPolyField (F : σ → MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) :
    EuclideanSpace ℝ σ :=
  WithLp.toLp 2 fun i ↦ eval x (F i)

/-- Definitional formula for `evalPolyField`. -/
theorem evalPolyField_def (F : σ → MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) :
    evalPolyField F x = WithLp.toLp 2 fun i ↦ eval x (F i) := rfl

@[simp, grind =]
theorem evalPolyField_apply (F : σ → MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) (i : σ) :
    evalPolyField F x i = eval x (F i) := rfl

/-- Every sum-of-squares multivariate polynomial evaluates nonnegatively on `EuclideanSpace ℝ σ`. -/
theorem eval_nonneg_of_isSumSq {S : MvPolynomial σ ℝ} (hS : IsSumSq S)
    (x : EuclideanSpace ℝ σ) : 0 ≤ eval x S :=
  isSumSq_eval_nonneg hS x

end PolyFieldDefs

section SProcedureAndSOS
variable {σ : Type*} [Fintype σ]

/-- **Polynomial S-Procedure for Strict Boundary Crossing**: if `U₁, U₂` satisfy `0 < eval x U₁` on
`polyZeroSet P` and `eval x U₁ * polyLieDeriv P f x + eval x U₂ * eval x P < 0` for all `x`, then
`IsStrictBoundaryCrossing P f` holds. -/
theorem isStrictBoundaryCrossing_of_sProcedure {P U₁ U₂ : MvPolynomial σ ℝ}
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ}
    (hU₁ : ∀ x ∈ polyZeroSet P, 0 < eval x U₁)
    (hrelax : ∀ x : EuclideanSpace ℝ σ,
      eval x U₁ * polyLieDeriv P f x + eval x U₂ * eval x P < 0) :
    IsStrictBoundaryCrossing P f := by
  intro x hx
  have hx0 : eval x P = 0 := mem_polyZeroSet_iff.mp hx
  have hlt := hrelax x
  rw [hx0, mul_zero, add_zero] at hlt
  exact neg_of_mul_neg_right hlt (hU₁ x hx).le

/-- Global-positivity specialization of `isStrictBoundaryCrossing_of_sProcedure`. -/
theorem isStrictBoundaryCrossing_of_sProcedure_pos {P U₁ U₂ : MvPolynomial σ ℝ}
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ}
    (hU₁ : ∀ x : EuclideanSpace ℝ σ, 0 < eval x U₁)
    (hrelax : ∀ x : EuclideanSpace ℝ σ,
      eval x U₁ * polyLieDeriv P f x + eval x U₂ * eval x P < 0) :
    IsStrictBoundaryCrossing P f :=
  isStrictBoundaryCrossing_of_sProcedure (fun x _ ↦ hU₁ x) hrelax

/-- **S-Procedure Forward Invariance**: if `0 < eval x U₁` on `polyZeroSet P` and
`eval x U₁ * polyLieDeriv P f x + eval x U₂ * eval x P < 0` everywhere, then `polySublevelSet P` is
globally forward invariant under `f`. -/
theorem isForwardInvariant_polySublevelSet_of_sProcedure {P U₁ U₂ : MvPolynomial σ ℝ}
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ}
    (hU₁ : ∀ x ∈ polyZeroSet P, 0 < eval x U₁)
    (hrelax : ∀ x : EuclideanSpace ℝ σ,
      eval x U₁ * polyLieDeriv P f x + eval x U₂ * eval x P < 0) :
    ODE.IsForwardInvariant f (polySublevelSet P) :=
  isForwardInvariant_polySublevelSet (isStrictBoundaryCrossing_of_sProcedure hU₁ hrelax)

/-- Global-positivity specialization of
`isForwardInvariant_polySublevelSet_of_sProcedure`. -/
theorem isForwardInvariant_polySublevelSet_of_sProcedure_pos {P U₁ U₂ : MvPolynomial σ ℝ}
    {f : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ}
    (hU₁ : ∀ x : EuclideanSpace ℝ σ, 0 < eval x U₁)
    (hrelax : ∀ x : EuclideanSpace ℝ σ,
      eval x U₁ * polyLieDeriv P f x + eval x U₂ * eval x P < 0) :
    ODE.IsForwardInvariant f (polySublevelSet P) :=
  isForwardInvariant_polySublevelSet (isStrictBoundaryCrossing_of_sProcedure_pos hU₁ hrelax)

/-- Formal polynomial Lie derivative $\sum_{i \in \sigma} (\partial_i P) F_i$ of `P` along `F`. -/
noncomputable def formalLieDeriv (P : MvPolynomial σ ℝ) (F : σ → MvPolynomial σ ℝ) :
    MvPolynomial σ ℝ :=
  ∑ i, pderiv i P * F i

/-- Definitional formula for `formalLieDeriv`. -/
theorem formalLieDeriv_def (P : MvPolynomial σ ℝ) (F : σ → MvPolynomial σ ℝ) :
    formalLieDeriv P F = ∑ i, pderiv i P * F i := rfl

@[simp]
theorem formalLieDeriv_C (a : ℝ) (F : σ → MvPolynomial σ ℝ) :
    formalLieDeriv (C a : MvPolynomial σ ℝ) F = 0 := by simp [formalLieDeriv_def]

@[simp]
theorem formalLieDeriv_zero (F : σ → MvPolynomial σ ℝ) :
    formalLieDeriv (0 : MvPolynomial σ ℝ) F = 0 := by simp [formalLieDeriv_def]

/-- Additivity of `formalLieDeriv` in the polynomial argument. -/
theorem formalLieDeriv_add (P Q : MvPolynomial σ ℝ) (F : σ → MvPolynomial σ ℝ) :
    formalLieDeriv (P + Q) F = formalLieDeriv P F + formalLieDeriv Q F := by
  simp [formalLieDeriv_def, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `formalLieDeriv` in the polynomial argument. -/
theorem formalLieDeriv_smul (a : ℝ) (P : MvPolynomial σ ℝ) (F : σ → MvPolynomial σ ℝ) :
    formalLieDeriv (a • P) F = a • formalLieDeriv P F := by
  simp [formalLieDeriv_def, Algebra.smul_def, mul_assoc, Finset.mul_sum]

/-- Evaluating `formalLieDeriv P F` at `x` equals `polyLieDeriv P (evalPolyField F) x`. -/
@[simp]
theorem eval_formalLieDeriv (P : MvPolynomial σ ℝ) (F : σ → MvPolynomial σ ℝ)
    (x : EuclideanSpace ℝ σ) :
    eval x (formalLieDeriv P F) = polyLieDeriv P (evalPolyField F) x := by
  rw [formalLieDeriv_def, polyLieDeriv_apply, PiLp.inner_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- **General Sum-of-Squares Certificate for Strict Boundary Crossing**: if `IsSumSq U₁` is
nonvanishing on `polyZeroSet P` and `-(U₁ * formalLieDeriv P F + U₂ * P) - R` is a sum of squares
with `R` positive on `polyZeroSet P`, then `IsStrictBoundaryCrossing P (evalPolyField F)`. -/
theorem isStrictBoundaryCrossing_of_isSumSq_sub_residual {P U₁ U₂ R : MvPolynomial σ ℝ}
    {F : σ → MvPolynomial σ ℝ} (hU₁ : IsSumSq U₁)
    (hU₁_ne : ∀ x ∈ polyZeroSet P, eval x U₁ ≠ 0)
    (hrelax : IsSumSq (-(U₁ * formalLieDeriv P F + U₂ * P) - R))
    (hR : ∀ x ∈ polyZeroSet P, 0 < eval x R) :
    IsStrictBoundaryCrossing P (evalPolyField F) := by
  intro x hx
  have hx0 : eval x P = 0 := mem_polyZeroSet_iff.mp hx
  have hU₁_pos : 0 < eval x U₁ :=
    lt_of_le_of_ne (eval_nonneg_of_isSumSq hU₁ x) (hU₁_ne x hx).symm
  have hR_pos : 0 < eval x R := hR x hx
  have hnonneg := eval_nonneg_of_isSumSq hrelax x
  simp only [map_sub, map_neg, map_add, map_mul, eval_formalLieDeriv, hx0, mul_zero,
    add_zero] at hnonneg
  exact neg_of_mul_neg_right (by linarith) hU₁_pos.le

/-- **General Sum-of-Squares Forward Invariance**: under the hypotheses of
`isStrictBoundaryCrossing_of_isSumSq_sub_residual`, `polySublevelSet P` is globally
forward invariant under `evalPolyField F`. -/
theorem isForwardInvariant_polySublevelSet_of_isSumSq_sub_residual {P U₁ U₂ R : MvPolynomial σ ℝ}
    {F : σ → MvPolynomial σ ℝ} (hU₁ : IsSumSq U₁)
    (hU₁_ne : ∀ x ∈ polyZeroSet P, eval x U₁ ≠ 0)
    (hrelax : IsSumSq (-(U₁ * formalLieDeriv P F + U₂ * P) - R))
    (hR : ∀ x ∈ polyZeroSet P, 0 < eval x R) :
    ODE.IsForwardInvariant (evalPolyField F) (polySublevelSet P) :=
  isForwardInvariant_polySublevelSet
    (isStrictBoundaryCrossing_of_isSumSq_sub_residual hU₁ hU₁_ne hrelax hR)

/-- **Sum-of-Squares S-Procedure Certificate for Strict Boundary Crossing**: if `0 < ε₁`, `0 < ε₂`,
`IsSumSq (U₁ - C ε₁)`, and `IsSumSq (-(U₁ * formalLieDeriv P F + U₂ * P) - C ε₂)`, then `P`
satisfies strict boundary crossing along `evalPolyField F`. -/
theorem isStrictBoundaryCrossing_of_isSumSq {P U₁ U₂ : MvPolynomial σ ℝ}
    {F : σ → MvPolynomial σ ℝ} {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hU₁ : IsSumSq (U₁ - C ε₁))
    (hrelax : IsSumSq (-(U₁ * formalLieDeriv P F + U₂ * P) - C ε₂)) :
    IsStrictBoundaryCrossing P (evalPolyField F) := by
  refine isStrictBoundaryCrossing_of_sProcedure_pos (U₁ := U₁) (U₂ := U₂) (fun x ↦ ?_) (fun x ↦ ?_)
  · have hge := eval_nonneg_of_isSumSq hU₁ x
    simp only [map_sub, eval_C] at hge; linarith
  · have hge := eval_nonneg_of_isSumSq hrelax x
    simp only [map_sub, map_neg, map_add, map_mul, eval_formalLieDeriv, eval_C] at hge; linarith

/-- **Sum-of-Squares S-Procedure Forward Invariance**: if `0 < ε₁`, `0 < ε₂`,
`IsSumSq (U₁ - C ε₁)`, and `IsSumSq (-(U₁ * formalLieDeriv P F + U₂ * P) - C ε₂)`, then
`polySublevelSet P` is globally forward invariant under `evalPolyField F`. -/
theorem isForwardInvariant_polySublevelSet_of_isSumSq {P U₁ U₂ : MvPolynomial σ ℝ}
    {F : σ → MvPolynomial σ ℝ} {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hU₁ : IsSumSq (U₁ - C ε₁))
    (hrelax : IsSumSq (-(U₁ * formalLieDeriv P F + U₂ * P) - C ε₂)) :
    ODE.IsForwardInvariant (evalPolyField F) (polySublevelSet P) :=
  isForwardInvariant_polySublevelSet (isStrictBoundaryCrossing_of_isSumSq hε₁ hε₂ hU₁ hrelax)

/-- Intended-domain SOS S-procedure benchmark: on any nonempty finite index type `σ`, the unit ball
polynomial $P(x) = \sum_i x_i^2 - 1$ has a nonempty zero level set and is certified strictly
inward-crossing and forward invariant under $F_i(x) = -x_i$ via
`isStrictBoundaryCrossing_of_isSumSq` with multipliers $U_1 = 1$, $U_2 = 2$ and margins
$\varepsilon_1 = 1$, $\varepsilon_2 = 2$. -/
theorem isStrictBoundaryCrossing_sum_X_sq_sub_one [Nonempty σ] :
    let P : MvPolynomial σ ℝ := (∑ j : σ, X j ^ 2) - 1
    let F : σ → MvPolynomial σ ℝ := fun i ↦ -X i
    (polyZeroSet P).Nonempty ∧ IsStrictBoundaryCrossing P (evalPolyField F) ∧
      ODE.IsForwardInvariant (evalPolyField F) (polySublevelSet P) := by
  classical
  dsimp only
  let P : MvPolynomial σ ℝ := (∑ j : σ, X j ^ 2) - 1
  let F : σ → MvPolynomial σ ℝ := fun i ↦ -X i
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  have hne : (polyZeroSet P).Nonempty := ⟨WithLp.toLp 2 (Pi.single i₀ 1), by
    rw [mem_polyZeroSet_iff]
    simp only [P, map_sub, map_one, map_sum, map_pow, eval_X]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi₀; exact (hi₀ (Finset.mem_univ i₀)).elim⟩
  have hlie : formalLieDeriv P F = -(2 * ∑ i : σ, (X i : MvPolynomial σ ℝ) ^ 2) := by
    rw [formalLieDeriv_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hp : pderiv i P = 2 * X i := by
      simp only [P, map_sub, Derivation.map_one_eq_zero, sub_zero, map_sum, sq,
        Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp only [ ↓reduceIte, mul_one]; ring
      · intro j _ hji; simp [hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hp]
    simp only [F]; ring
  have hsos1 : IsSumSq ((1 : MvPolynomial σ ℝ) - C 1) := by
    simpa only [map_one, sub_self] using IsSumSq.zero
  have hsos2 : IsSumSq (-((1 : MvPolynomial σ ℝ) * formalLieDeriv P F + 2 * P) - C 2) := by
    have hzero : -((1 : MvPolynomial σ ℝ) * formalLieDeriv P F + 2 * P) - C 2 = 0 := by
      rw [hlie, map_ofNat]; simp only [P]; ring
    rw [hzero]
    exact IsSumSq.zero
  have hcross := isStrictBoundaryCrossing_of_isSumSq (P := P) (F := F)
    zero_lt_one zero_lt_two hsos1 hsos2
  exact ⟨hne, hcross, isForwardInvariant_polySublevelSet hcross⟩

end SProcedureAndSOS

/-! ### 4. Homogeneous monomial decomposition and homogenization $\tilde{P}(x, \tau)$ -/

section HomogenizationAlgebra
variable {σ : Type*}

/-- Any real multivariate polynomial `P` of total degree at most `p` equals the sum
$\sum_{i=0}^p M_i$ of its homogeneous components up to degree `p`. -/
theorem sum_homogeneousComponent_of_totalDegree_le {p : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ p) :
    ∑ i ∈ Finset.range (p + 1), homogeneousComponent i P = P := by
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hP)),
    sum_homogeneousComponent]
  intro i _ hi
  exact homogeneousComponent_eq_zero i P (by simpa [Nat.lt_succ_iff] using hi)

/-- Degree-`p` homogenization $\tilde{P}(x, \tau) = \sum_{i=0}^p M_i(x) \tau^{p-i}$ of `P`,
adjoining the homogenizing variable `none` inside `Option σ`. -/
noncomputable def homogenizeDeg (p : ℕ) (P : MvPolynomial σ ℝ) : MvPolynomial (Option σ) ℝ :=
  ∑ i ∈ Finset.range (p + 1), rename Option.some (homogeneousComponent i P) * X none ^ (p - i)

/-- Definitional formula for `homogenizeDeg`. -/
theorem homogenizeDeg_def (p : ℕ) (P : MvPolynomial σ ℝ) :
    homogenizeDeg p P =
      ∑ i ∈ Finset.range (p + 1),
        rename Option.some (homogeneousComponent i P) * X none ^ (p - i) := rfl

/-- Evaluation $\tilde{P}(x, \tau)$ of `homogenizeDeg p P` at `(x, τ)`. -/
noncomputable def evalHomogenize (p : ℕ) (P : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ)
    (τ : ℝ) : ℝ :=
  eval (Option.elim' τ x) (homogenizeDeg p P)

/-- Definitional formula for `evalHomogenize`. -/
theorem evalHomogenize_def (p : ℕ) (P : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) (τ : ℝ) :
    evalHomogenize p P x τ = eval (Option.elim' τ x) (homogenizeDeg p P) := rfl

@[simp]
theorem homogenizeDeg_zero (p : ℕ) : homogenizeDeg p (0 : MvPolynomial σ ℝ) = 0 := by
  simp [homogenizeDeg_def]

@[simp]
theorem homogenizeDeg_add (p : ℕ) (P Q : MvPolynomial σ ℝ) :
    homogenizeDeg p (P + Q) = homogenizeDeg p P + homogenizeDeg p Q := by
  simp only [homogenizeDeg_def, map_add, add_mul, Finset.sum_add_distrib]

@[simp]
theorem homogenizeDeg_smul (p : ℕ) (c : ℝ) (P : MvPolynomial σ ℝ) :
    homogenizeDeg p (c • P) = c • homogenizeDeg p P := by
  simp only [homogenizeDeg_def, LinearMap.map_smul, AlgHom.map_smul_of_tower, smul_mul_assoc,
    Finset.smul_sum]

@[simp]
theorem homogenizeDeg_neg (p : ℕ) (P : MvPolynomial σ ℝ) :
    homogenizeDeg p (-P) = -homogenizeDeg p P := by
  simpa only [neg_one_smul] using homogenizeDeg_smul p (-1 : ℝ) P

@[simp]
theorem homogenizeDeg_sub (p : ℕ) (P Q : MvPolynomial σ ℝ) :
    homogenizeDeg p (P - Q) = homogenizeDeg p P - homogenizeDeg p Q := by
  rw [sub_eq_add_neg, homogenizeDeg_add, homogenizeDeg_neg, sub_eq_add_neg]

/-- For `P` homogeneous of degree `i ≤ p`, `homogenizeDeg p P` is
`rename Option.some P * X none ^ (p - i)`. -/
theorem homogenizeDeg_of_isHomogeneous {p i : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.IsHomogeneous i) (hi : i ≤ p) :
    homogenizeDeg p P = rename Option.some P * X none ^ (p - i) := by
  rw [homogenizeDeg_def, Finset.sum_eq_single i]
  · rw [homogeneousComponent_eq_self hP]
  · intro j _ hj; rw [homogeneousComponent_of_mem hP, ite_eq_right hj, map_zero, zero_mul]
  · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).elim

/-- Homogenizing a constant polynomial `C a` to degree `p` produces `C a * X none ^ p`. -/
theorem homogenizeDeg_C (p : ℕ) (a : ℝ) :
    homogenizeDeg p (C a : MvPolynomial σ ℝ) = C a * X none ^ p := by
  simpa using homogenizeDeg_of_isHomogeneous (isHomogeneous_C σ a) (Nat.zero_le p)

/-- Homogeneous-component expansion $\tilde{P}(x, \tau) = \sum_{i=0}^p M_i(x) \tau^{p-i}$. -/
theorem evalHomogenize_eq_sum (p : ℕ) (P : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) (τ : ℝ) :
    evalHomogenize p P x τ =
      ∑ i ∈ Finset.range (p + 1), eval x (homogeneousComponent i P) * τ ^ (p - i) := by
  rw [evalHomogenize_def, homogenizeDeg_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [eval_rename, Function.comp_def]

@[simp]
theorem evalHomogenize_zero (p : ℕ) (x : EuclideanSpace ℝ σ) (τ : ℝ) :
    evalHomogenize p (0 : MvPolynomial σ ℝ) x τ = 0 := by simp [evalHomogenize_def]

/-- Additivity of `evalHomogenize` in the polynomial argument. -/
theorem evalHomogenize_add (p : ℕ) (P Q : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) (τ : ℝ) :
    evalHomogenize p (P + Q) x τ = evalHomogenize p P x τ + evalHomogenize p Q x τ := by
  simp [evalHomogenize_def]

/-- Scalar homogeneity of `evalHomogenize` in the polynomial argument. -/
theorem evalHomogenize_smul_poly (p : ℕ) (c : ℝ) (P : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ)
    (τ : ℝ) : evalHomogenize p (c • P) x τ = c * evalHomogenize p P x τ := by
  rw [evalHomogenize_def, homogenizeDeg_smul, Algebra.smul_def, map_mul, algebraMap_eq, eval_C]
  rfl

/-- Subtraction of polynomials commutes with `evalHomogenize`. -/
theorem evalHomogenize_sub (p : ℕ) (P Q : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) (τ : ℝ) :
    evalHomogenize p (P - Q) x τ = evalHomogenize p P x τ - evalHomogenize p Q x τ := by
  simp [evalHomogenize_def]

/-- Evaluating the degree-`p` homogenization of a degree-`i` homogeneous polynomial (`i ≤ p`) gives
`eval x P * τ ^ (p - i)`. -/
theorem evalHomogenize_of_isHomogeneous {p i : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.IsHomogeneous i) (hi : i ≤ p) (x : EuclideanSpace ℝ σ) (τ : ℝ) :
    evalHomogenize p P x τ = eval x P * τ ^ (p - i) := by
  rw [evalHomogenize_def, homogenizeDeg_of_isHomogeneous hP hi]
  simp [eval_rename, Function.comp_def]

/-- Evaluating the degree-`p` homogenization of `C a` gives `a * τ ^ p`. -/
theorem evalHomogenize_C (p : ℕ) (a : ℝ) (x : EuclideanSpace ℝ σ) (τ : ℝ) :
    evalHomogenize p (C a : MvPolynomial σ ℝ) x τ = a * τ ^ p := by
  simpa using evalHomogenize_of_isHomogeneous (isHomogeneous_C σ a) (Nat.zero_le p) x τ

/-- The degree-`p` homogenization `homogenizeDeg p P` is homogeneous of degree `p` in `(x, τ)`. -/
theorem isHomogeneous_homogenizeDeg (p : ℕ) (P : MvPolynomial σ ℝ) :
    (homogenizeDeg p P).IsHomogeneous p := by
  rw [homogenizeDeg_def]
  refine IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  have hmul :=
    ((homogeneousComponent_isHomogeneous i P).rename_isHomogeneous (f := Option.some)).mul
      (isHomogeneous_X_pow (R := ℝ) (none : Option σ) (p - i))
  rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))] at hmul

/-- Joint homogeneity: $\tilde{P}(c x, c \tau) = c^p \tilde{P}(x, \tau)$ for every
$c \in \mathbb{R}$. -/
theorem evalHomogenize_smul (p : ℕ) (P : MvPolynomial σ ℝ) (c : ℝ) (x : EuclideanSpace ℝ σ)
    (τ : ℝ) :
    evalHomogenize p P (c • x) (c * τ) = c ^ p * evalHomogenize p P x τ := by
  rw [evalHomogenize_def, evalHomogenize_def]
  have harg : Option.elim' (c * τ) (c • x) = c • Option.elim' τ x := by funext o; cases o <;> simp
  rw [harg, (isHomogeneous_homogenizeDeg p P).eval_smul]

/-- Evaluating $\tilde{P}(0, \tau)$ at the origin `x = 0` yields $P(0) \tau^p$. -/
theorem evalHomogenize_zero_left (p : ℕ) (P : MvPolynomial σ ℝ) (τ : ℝ) :
    evalHomogenize p P 0 τ = eval (0 : EuclideanSpace ℝ σ) P * τ ^ p := by
  rw [evalHomogenize_eq_sum, Finset.sum_eq_single 0]
  · rw [Nat.sub_zero, homogeneousComponent_zero, eval_C, ← constantCoeff_eq]
    have h0 : ((0 : EuclideanSpace ℝ σ) : σ → ℝ) = 0 := rfl
    rw [h0, eval_zero]
  · intro i _ hi
    have h0 : ((0 : EuclideanSpace ℝ σ) : σ → ℝ) = 0 := rfl
    rw [h0, eval_zero, (homogeneousComponent_isHomogeneous i P).constantCoeff_eq_zero hi, zero_mul]
  · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.succ_pos p))).elim

/-- Evaluating $\tilde{P}(x, 0)$ at $\tau = 0$ extracts the top degree-`p` component $M_p(x)$. -/
theorem evalHomogenize_zero_right (p : ℕ) (P : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) :
    evalHomogenize p P x 0 = eval x (homogeneousComponent p P) := by
  rw [evalHomogenize_eq_sum, Finset.sum_eq_single p]
  · simp
  · intro i hi hne
    have hsub : p - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    rw [zero_pow hsub, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self p))).elim

/-- Dehomogenization at $\tau = 1$: when `P.totalDegree ≤ p`, $\tilde{P}(x, 1) = P(x)$. -/
theorem evalHomogenize_one {p : ℕ} {P : MvPolynomial σ ℝ} (hP : P.totalDegree ≤ p)
    (x : EuclideanSpace ℝ σ) :
    evalHomogenize p P x 1 = eval x P := by
  rw [evalHomogenize_eq_sum]
  simp only [one_pow, mul_one, ← map_sum, sum_homogeneousComponent_of_totalDegree_le hP]

/-- Affine-chart identity: for `P.totalDegree ≤ p` and `c ≠ 0`,
$\tilde{P}(x, c) = c^p P(c^{-1} x)$. -/
theorem evalHomogenize_eq_pow_mul_eval_inv_smul {p : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ p) {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ σ) :
    evalHomogenize p P x c = c ^ p * eval (c⁻¹ • x) P := by
  simpa only [smul_inv_smul₀ hc x, mul_one, evalHomogenize_one hP] using
    evalHomogenize_smul p P c (c⁻¹ • x) 1

/-- For `P.totalDegree ≤ p` and `c ≠ 0`, $\tilde{P}(x, c) = 0 \iff P(c^{-1} x) = 0$. -/
theorem evalHomogenize_eq_zero_iff_of_ne_zero {p : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ p) {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ σ) :
    evalHomogenize p P x c = 0 ↔ eval (c⁻¹ • x) P = 0 := by
  rw [evalHomogenize_eq_pow_mul_eval_inv_smul hP hc, mul_eq_zero]
  exact or_iff_right (pow_ne_zero p hc)

/-- Positive-scale root equivalence: for `P.totalDegree ≤ p` and `0 < c`, $\tilde{P}(x, c) = 0$
holds if and only if $P(c^{-1} x) = 0$. -/
theorem evalHomogenize_eq_zero_iff {p : ℕ} {P : MvPolynomial σ ℝ} (hP : P.totalDegree ≤ p)
    {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ σ) :
    evalHomogenize p P x c = 0 ↔ eval (c⁻¹ • x) P = 0 :=
  evalHomogenize_eq_zero_iff_of_ne_zero hP hc.ne' x

/-- Diagonal scaling formula: for `P.totalDegree ≤ p`, $\tilde{P}(\tau x, \tau) = \tau^p P(x)$. -/
theorem evalHomogenize_smul_self {p : ℕ} {P : MvPolynomial σ ℝ} (hP : P.totalDegree ≤ p)
    (x : EuclideanSpace ℝ σ) (τ : ℝ) :
    evalHomogenize p P (τ • x) τ = τ ^ p * eval x P := by
  simpa only [mul_one, evalHomogenize_one hP] using evalHomogenize_smul p P τ x 1

/-- Level-set scaling property: if `P.totalDegree ≤ p` and `x ∈ polyZeroSet P`, then
$\tilde{P}(\tau x, \tau) = 0$ for every $\tau \in \mathbb{R}$. -/
theorem evalHomogenize_smul_self_eq_zero {p : ℕ} {P : MvPolynomial σ ℝ} (hP : P.totalDegree ≤ p)
    {x : EuclideanSpace ℝ σ} (hx : x ∈ polyZeroSet P) (τ : ℝ) :
    evalHomogenize p P (τ • x) τ = 0 := by
  rw [evalHomogenize_smul_self hP, mem_polyZeroSet_iff.mp hx, mul_zero]

/-- Explicit $\tau = 2$ scaling specialization: if `P.totalDegree ≤ p` and `x ∈ polyZeroSet P`,
then $\tilde{P}(2 x, 2) = 0$. -/
theorem evalHomogenize_two_smul_eq_zero {p : ℕ} {P : MvPolynomial σ ℝ} (hP : P.totalDegree ≤ p)
    {x : EuclideanSpace ℝ σ} (hx : x ∈ polyZeroSet P) :
    evalHomogenize p P ((2 : ℝ) • x) 2 = 0 :=
  evalHomogenize_smul_self_eq_zero hP hx 2

/-- Joint continuity of `(x, τ) ↦ evalHomogenize p P x τ` on `EuclideanSpace ℝ σ × ℝ`. -/
theorem continuous_evalHomogenize (p : ℕ) (P : MvPolynomial σ ℝ) :
    Continuous (fun z : EuclideanSpace ℝ σ × ℝ ↦ evalHomogenize p P z.1 z.2) := by
  have harg : Continuous (fun z : EuclideanSpace ℝ σ × ℝ ↦ Option.elim' z.2 z.1) :=
    continuous_pi fun o ↦ Option.casesOn o continuous_snd fun i ↦
      (PiLp.continuous_apply 2 (fun _ : σ ↦ ℝ) i).comp continuous_fst
  exact (continuous_eval (homogenizeDeg p P)).comp harg

/-- Partial derivative of `τ ↦ evalHomogenize p P x τ` with respect to `τ` at any `τ : ℝ`. -/
theorem hasDerivAt_evalHomogenize_right (p : ℕ) (P : MvPolynomial σ ℝ)
    (x : EuclideanSpace ℝ σ) (τ : ℝ) :
    HasDerivAt (fun s ↦ evalHomogenize p P x s)
      (∑ i ∈ Finset.range (p + 1),
        eval x (homogeneousComponent i P) * ((p - i : ℕ) * τ ^ (p - i - 1))) τ := by
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ i ∈ Finset.range (p + 1),
        eval x (homogeneousComponent i P) * s ^ (p - i))
      (∑ i ∈ Finset.range (p + 1),
        eval x (homogeneousComponent i P) * ((p - i : ℕ) * τ ^ (p - i - 1))) τ :=
    HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_pow (p - i) τ).const_mul (eval x (homogeneousComponent i P))
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ evalHomogenize_eq_sum p P x s)

/-- Continuity of `τ ↦ evalHomogenize p P x τ` for fixed `x : EuclideanSpace ℝ σ`. -/
theorem continuous_evalHomogenize_right (p : ℕ) (P : MvPolynomial σ ℝ)
    (x : EuclideanSpace ℝ σ) : Continuous (fun τ : ℝ ↦ evalHomogenize p P x τ) :=
  continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_evalHomogenize_right p P x τ).continuousAt

end HomogenizationAlgebra

section HomogenizationCalculus
variable {σ : Type*} [Fintype σ]

/-- Joint smoothness of `(x, τ) ↦ evalHomogenize p P x τ` on `EuclideanSpace ℝ σ × ℝ`. -/
theorem contDiff_evalHomogenize {n : WithTop ℕ∞} (p : ℕ) (P : MvPolynomial σ ℝ) :
    ContDiff ℝ n (fun z : EuclideanSpace ℝ σ × ℝ ↦ evalHomogenize p P z.1 z.2) := by
  have hfun : (fun z : EuclideanSpace ℝ σ × ℝ ↦ evalHomogenize p P z.1 z.2) =
      fun z ↦ ∑ i ∈ Finset.range (p + 1),
        eval z.1 (homogeneousComponent i P) * z.2 ^ (p - i) := by
    funext z; exact evalHomogenize_eq_sum p P z.1 z.2
  rw [hfun]
  exact ContDiff.sum fun i _ ↦
    ((contDiff_eval_euclidean (homogeneousComponent i P)).comp contDiff_fst).mul
      (contDiff_snd.pow (p - i))

/-- Joint Fréchet derivative of `(x, τ) ↦ evalHomogenize p P x τ` at any `(x, τ)`. -/
theorem hasFDerivAt_evalHomogenize (p : ℕ) (P : MvPolynomial σ ℝ)
    (x : EuclideanSpace ℝ σ) (τ : ℝ) :
    HasFDerivAt (fun z : EuclideanSpace ℝ σ × ℝ ↦ evalHomogenize p P z.1 z.2)
      (∑ i ∈ Finset.range (p + 1),
        (τ ^ (p - i)) • ((innerSL ℝ ((homogeneousComponent i P).euclideanGrad x)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ σ) ℝ)) +
        (∑ i ∈ Finset.range (p + 1),
          eval x (homogeneousComponent i P) * ((p - i : ℕ) * τ ^ (p - i - 1))) •
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ σ) ℝ))
      (x, τ) := by
  have hterm : ∀ i ∈ Finset.range (p + 1), HasFDerivAt
      (fun z : EuclideanSpace ℝ σ × ℝ ↦ eval z.1 (homogeneousComponent i P) * z.2 ^ (p - i))
      ((τ ^ (p - i)) • ((innerSL ℝ ((homogeneousComponent i P).euclideanGrad x)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ σ) ℝ)) +
      (eval x (homogeneousComponent i P) * ((p - i : ℕ) * τ ^ (p - i - 1))) •
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ σ) ℝ)) (x, τ) := by
    intro i _
    have hd1 := (hasFDerivAt_eval_euclidean (homogeneousComponent i P) x).comp (x, τ)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ σ) (F := ℝ))
    dsimp only [Function.comp_def] at hd1
    have hd2 : HasFDerivAt (fun z : EuclideanSpace ℝ σ × ℝ ↦ z.2 ^ (p - i))
        ((ContinuousLinearMap.toSpanSingleton ℝ ((p - i : ℕ) * τ ^ (p - i - 1))).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ σ) ℝ)) (x, τ) :=
      ((hasDerivAt_pow (p - i) τ).hasFDerivAt).comp (x, τ) hasFDerivAt_snd
    refine (hd1.fun_mul hd2).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dτ⟩ ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul]
    ring
  refine ((HasFDerivAt.fun_sum hterm).congr_fderiv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ evalHomogenize_eq_sum p P z.1 z.2)
  rw [Finset.sum_add_distrib, Finset.sum_smul]

/-- Affine-chart joint Fréchet derivative of `evalHomogenize p P` at `(x, c)` when
`P.totalDegree ≤ p` and `c ≠ 0`. -/
theorem hasFDerivAt_evalHomogenize_of_ne_zero {p : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ p) {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ σ) :
    HasFDerivAt (fun z : EuclideanSpace ℝ σ × ℝ ↦ evalHomogenize p P z.1 z.2)
      ((c ^ (p - 1)) • ((innerSL ℝ (P.euclideanGrad (c⁻¹ • x))).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ σ) ℝ)) +
        ((p : ℝ) * c ^ (p - 1) * eval (c⁻¹ • x) P -
          c ^ (p - 1) * ⟪P.euclideanGrad (c⁻¹ • x), c⁻¹ • x⟫) •
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ σ) ℝ))
      (x, c) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hdeg0 : P.totalDegree = 0 := Nat.le_zero.mp hP
    rw [totalDegree_eq_zero_iff_eq_C.mp hdeg0]
    have hconst : (fun z : EuclideanSpace ℝ σ × ℝ ↦
        evalHomogenize 0 (C (P.coeff 0) : MvPolynomial σ ℝ) z.1 z.2) = fun _ ↦ P.coeff 0 := by
      funext z; simp [evalHomogenize_C]
    rw [hconst]
    exact (hasFDerivAt_const (𝕜 := ℝ) (P.coeff 0) (x, c)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, dτ⟩ ↦ by simp)
  · have hinv : HasFDerivAt (fun z : EuclideanSpace ℝ σ × ℝ ↦ z.2⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(c ^ 2)⁻¹)).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ σ) ℝ)) (x, c) :=
      ((hasDerivAt_inv hc).hasFDerivAt).comp (x, c) hasFDerivAt_snd
    have hscale : HasFDerivAt (fun z : EuclideanSpace ℝ σ × ℝ ↦ z.2⁻¹ • z.1)
        (c⁻¹ • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ σ) ℝ -
          ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ σ) ℝ)
            ((c ^ 2)⁻¹ • x)) (x, c) :=
      (hinv.fun_smul hasFDerivAt_fst).congr_fderiv <|
        ContinuousLinearMap.ext fun ⟨dx, dτ⟩ ↦ by simp [sub_eq_add_neg, neg_smul, smul_smul]
    have heval := (hasFDerivAt_eval_euclidean P (c⁻¹ • x)).comp (x, c) hscale
    dsimp only [Function.comp_def] at heval
    have hpow : HasFDerivAt (fun z : EuclideanSpace ℝ σ × ℝ ↦ z.2 ^ p)
        ((ContinuousLinearMap.toSpanSingleton ℝ ((p : ℝ) * c ^ (p - 1))).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ σ) ℝ)) (x, c) :=
      ((hasDerivAt_pow p c).hasFDerivAt).comp (x, c) hasFDerivAt_snd
    have hcp : c ^ p = c ^ (p - 1) * c := by conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ]
    have hinner_x : ⟪P.euclideanGrad (c⁻¹ • x), x⟫ =
        c * ⟪P.euclideanGrad (c⁻¹ • x), c⁻¹ • x⟫ := by
      nth_rw 2 [← smul_inv_smul₀ hc x]; rw [inner_smul_right]
    have hev : (fun z : EuclideanSpace ℝ σ × ℝ ↦ evalHomogenize p P z.1 z.2) =ᶠ[𝓝 (x, c)]
        (fun z : EuclideanSpace ℝ σ × ℝ ↦ z.2 ^ p * eval (z.2⁻¹ • z.1) P) := by
      filter_upwards [prod_mem_nhds univ_mem (isOpen_ne.mem_nhds hc)] with z hz
      exact evalHomogenize_eq_pow_mul_eval_inv_smul hP hz.2 z.1
    refine ((hpow.fun_mul heval).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, dτ⟩ ↦ ?_)).congr_of_eventuallyEq hev
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_sub, innerSL_apply_apply,
      smul_eq_mul]
    rw [real_inner_smul_right _ dx c⁻¹, real_inner_smul_right _ ((c ^ 2)⁻¹ • x) dτ,
      real_inner_smul_right _ x (c ^ 2)⁻¹, hinner_x, hcp]
    field_simp [hc]; ring

/-- Affine-chart $\tau$-derivative of `evalHomogenize p P x` at `c ≠ 0` when `P.totalDegree ≤ p`:
$\partial_\tau \tilde{P}(x, c) = p c^{p-1} P(c^{-1} x) - c^{p-1} \langle \nabla P(c^{-1} x),
c^{-1} x \rangle$. -/
theorem hasDerivAt_evalHomogenize_right_of_ne_zero {p : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ p) {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ σ) :
    HasDerivAt (fun τ ↦ evalHomogenize p P x τ)
      ((p : ℝ) * c ^ (p - 1) * eval (c⁻¹ • x) P -
        c ^ (p - 1) * ⟪P.euclideanGrad (c⁻¹ • x), c⁻¹ • x⟫) c := by
  have hcomp := (hasFDerivAt_evalHomogenize_of_ne_zero hP hc x).comp_hasDerivAt c
    (HasDerivAt.prodMk (hasDerivAt_const c x) (hasDerivAt_id c))
  simpa only [Function.comp_def, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_zero, smul_zero, mul_zero,
    zero_add, smul_eq_mul, mul_one, id_eq] using hcomp

/-- At any nonzero root `c ≠ 0` of $\tilde{P}(x, c) = 0$ with `P.totalDegree ≤ p`, the partial
derivative of `τ ↦ evalHomogenize p P x τ` equals
$-c^{p-1} \langle \nabla P(c^{-1} x), c^{-1} x \rangle$. -/
theorem hasDerivAt_evalHomogenize_of_eq_zero {p : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ p) {x : EuclideanSpace ℝ σ} {c : ℝ} (hc : c ≠ 0)
    (hroot : evalHomogenize p P x c = 0) :
    HasDerivAt (fun τ ↦ evalHomogenize p P x τ)
      (-(c ^ (p - 1) * ⟪P.euclideanGrad (c⁻¹ • x), c⁻¹ • x⟫)) c := by
  have heval0 : eval (c⁻¹ • x) P = 0 :=
    (evalHomogenize_eq_zero_iff_of_ne_zero hP hc x).mp hroot
  simpa only [heval0, mul_zero, zero_sub] using
    hasDerivAt_evalHomogenize_right_of_ne_zero hP hc x

/-- Spatial Fréchet derivative of `y ↦ evalHomogenize p P y c` at `x` for `P.totalDegree ≤ p` and
`c ≠ 0`: $\partial_x \tilde{P}(x, c) = c^{p-1} \langle \nabla P(c^{-1} x), \cdot \rangle$. -/
theorem hasFDerivAt_evalHomogenize_left_of_ne_zero {p : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ p) {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ σ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ σ ↦ evalHomogenize p P y c)
      ((c ^ (p - 1)) • innerSL ℝ (P.euclideanGrad (c⁻¹ • x))) x := by
  have hcomp := (hasFDerivAt_evalHomogenize_of_ne_zero hP hc x).comp x
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ σ)).hasFDerivAt.prodMk (hasFDerivAt_const c x))
  exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun dx ↦ by simp)

end HomogenizationCalculus

end Papers.arxiv_2303_02185
