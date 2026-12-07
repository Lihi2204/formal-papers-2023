module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorii Veviurko, Wendelin Böhmer, Mathijs
   de Weerdt, "You Shall Pass: Dealing with the Zero-Gradient Problem in Predict and Optimize
   for Convex Optimization", arXiv:2307.16304 (v2), https://arxiv.org/abs/2307.16304. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16304.ZeroGradient

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Parametric KKT Sensitivity Analysis and Second-Order Sufficient Condition

This module formalizes the parametric sensitivity analysis of internal convex optimization
solutions from Section 3.1 of Grigorii Veviurko, Wendelin
Böhmer, and Mathijs de Weerdt, *You Shall Pass: Dealing with the Zero-Gradient Problem in Predict
and Optimize for Convex Optimization* (`arXiv:2307.16304v2`).

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16304.counterexampleObj`,
  `Papers.arxiv_2307_16304.counterexampleCon`,
  `Papers.arxiv_2307_16304.realCubeRoot`,
  `Papers.arxiv_2307_16304.counterexampleSol`,
  `Papers.arxiv_2307_16304.satisfiesAssumption1_counterexampleObj`,
  `Papers.arxiv_2307_16304.satisfiesAssumption2_counterexampleCon`,
  `Papers.arxiv_2307_16304.satisfiesAssumption3_counterexampleObj`,
  `Papers.arxiv_2307_16304.isInternalSolution_counterexample_iff`,
  `Papers.arxiv_2307_16304.not_differentiableAt_internalSolution_of_assumptions123_strictCompl`:
  concrete $C^\infty$ concave counterexample $f(x, w) = x_0 + w_0 x_1 - x_1^4$ on
  $\mathcal{C} = \{x \in \mathbb{R}^2 \mid x_0 \le 0\}$ satisfying the standing concavity,
  smoothness, LICQ, and strict complementary slackness assumptions at $\hat{w} = 0$, $\hat{x} = 0$,
  yet whose unique internal solution map $x^\ast(w) = (0, (w_0 / 4)^{1/3})$ fails to be
  differentiable at $\hat{w} = 0$.
* `Papers.arxiv_2307_16304.continuousAt_kktMultiplier_of_continuousAt_solution`:
  continuity of KKT multipliers along continuous solution paths under LICQ and $C^1$ regularity.
* `Papers.arxiv_2307_16304.HasLagrangeSOSC`,
  `Papers.arxiv_2307_16304.hasLagrangeSOSC_def`,
  `Papers.arxiv_2307_16304.hasLagrangeSOSC_iff`:
  Lagrangian second-order sufficient optimality condition (strict negative definiteness of the
  reduced Lagrangian Hessian on the orthogonal complement $\mathcal{N}(\hat{x})^\perp$ of the
  active constraint normals).
* `Papers.arxiv_2307_16304.exists_differentiableAt_and_continuousAt_kktMultiplier_of_sosc`:
  repaired Fiacco parametric sensitivity theorem establishing local existence, Fréchet
  differentiability of $x^\ast$, and continuity of KKT multipliers under `HasLagrangeSOSC` and
  joint $C^2$ regularity.
* `Papers.arxiv_2307_16304.exists_hasLagrangeSOSC_witness_fin2`:
  concrete two-dimensional intended-domain non-vacuity witness with one active constraint and one
  nontrivial free tangential direction jointly satisfying every hypothesis of
  `exists_differentiableAt_and_continuousAt_kktMultiplier_of_sosc`.

## Source correspondence

* Section 3.1 (`\label{lemma:differentiability}`, Lemma 3.6):
  `not_differentiableAt_internalSolution_of_assumptions123_strictCompl`,
  `continuousAt_kktMultiplier_of_continuousAt_solution`, `HasLagrangeSOSC`,
  `exists_differentiableAt_and_continuousAt_kktMultiplier_of_sosc`,
  `exists_hasLagrangeSOSC_witness_fin2`.

## Formalization Notes

In Section 3.1 (`arXiv:2307.16304v2`, Lemma 3.6 `\label{lemma:differentiability}`), the authors
restate Fiacco (1976, Theorem 2.1) by asserting that Assumptions 3.1–3.3 together with strict
complementary slackness at $(\hat{x}, \hat{w})$ are sufficient for the solution Jacobian
$\nabla_{\hat{w}} x^\ast(\hat{w})$ to exist at $\hat{w}$. Fiacco's sensitivity theorem additionally
requires the second-order sufficient optimality condition (nonsingularity of the reduced Lagrangian
Hessian on the tangent space to the active constraints) and joint $C^2$ regularity. Without the
second-order condition, `not_differentiableAt_internalSolution_of_assumptions123_strictCompl`
exhibits a concave polynomial problem $f(x, w) = x_0 + w_0 x_1 - x_1^4$ on $x_0 \le 0$ satisfying
all of Assumptions 3.1–3.3 and strict complementary slackness at $\hat{w} = 0$, $\hat{x} = 0$ whose
unique optimal solution $x^\ast(w) = (0, (w_0 / 4)^{1/3})$ is not differentiable at $\hat{w} = 0$.
The repaired sensitivity theorem is proved in
`exists_differentiableAt_and_continuousAt_kktMultiplier_of_sosc` under `HasLagrangeSOSC`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_16304

open Filter Set Finset InnerProductSpace
open scoped Topology Gradient RealInnerProductSpace BigOperators

private lemma sum_active_smul_eq_sum' {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    [DecidablePred fun i : Fin l ↦ i ∈ activeIndices g x]
    (α : Fin l → ℝ) (v : Fin l → EuclideanSpace ℝ (Fin n))
    (hzero : ∀ i, i ∉ activeIndices g x → α i = 0) :
    (∑ i : activeIndices g x, α i.1 • v i.1) = ∑ i : Fin l, α i • v i := by
  have hi : ∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ i ∉ activeIndices g x), α i • v i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hzero i (Finset.mem_filter.1 hi).2, zero_smul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin l ↦ i ∈ activeIndices g x),
    hi, add_zero]
  exact (Finset.sum_subtype (Finset.univ.filter (fun i : Fin l ↦ i ∈ activeIndices g x))
    (p := fun i : Fin l ↦ i ∈ activeIndices g x) (fun _ ↦ by simp) (fun i ↦ α i • v i)).symm

/-! ### Section 3.1: Fiacco Sensitivity Counterexample -/

/-- Concrete polynomial internal objective $f(x, w) = x_0 + w_0 x_1 - x_1^4$ on
$\mathbb{R}^2 \times \mathbb{R}^1$ demonstrating that strict complementary slackness together with
`SatisfiesAssumption1`, `SatisfiesAssumption2`, and `SatisfiesAssumption3` without the second-order
sufficient condition do not ensure differentiability of $x^\ast(w)$ at $\hat{w} = 0$. -/
noncomputable def counterexampleObj (x : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x 0 + w 0 * x 1 - (x 1) ^ 4

/-- Definitional unfolding of `counterexampleObj`. -/
theorem counterexampleObj_def (x : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)) :
    counterexampleObj x w = x 0 + w 0 * x 1 - (x 1) ^ 4 := by rfl

/-- Evaluation of `counterexampleObj` at $(x, w)$. -/
@[simp, grind =]
theorem counterexampleObj_apply (x : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)) :
    counterexampleObj x w = x 0 + w 0 * x 1 - (x 1) ^ 4 := by rfl

/-- Concrete single linear constraint $g_0(x) = x_0 \le 0$ on $\mathbb{R}^2$ for the sensitivity
counterexample. -/
noncomputable def counterexampleCon : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ x 0

/-- Definitional unfolding of `counterexampleCon`. -/
theorem counterexampleCon_def (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    counterexampleCon i x = x 0 := by rfl

/-- Evaluation of `counterexampleCon` at $(i, x)$. -/
@[simp, grind =]
theorem counterexampleCon_apply (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    counterexampleCon i x = x 0 := by rfl

/-- Real cube root function $r \mapsto \mathrm{sgn}(r)\, |r|^{1/3}$ satisfying
$(\mathrm{realCubeRoot}(r))^3 = r$ for all $r \in \mathbb{R}$. -/
noncomputable def realCubeRoot (r : ℝ) : ℝ :=
  if 0 ≤ r then r ^ (1 / 3 : ℝ) else -((-r) ^ (1 / 3 : ℝ))

private lemma realCubeRoot_pow_three (r : ℝ) : (realCubeRoot r) ^ 3 = r := by
  dsimp [realCubeRoot]; split_ifs with hr
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hr]; norm_num
  · push Not at hr
    have hpow : ((-r) ^ (1 / 3 : ℝ)) ^ 3 = -r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ -r)]; norm_num
    calc (-((-r) ^ (1 / 3 : ℝ))) ^ 3 = -(((-r) ^ (1 / 3 : ℝ)) ^ 3) := by ring
      _ = r := by linarith

/-- Explicit global optimal solution map $x^\ast(w) = (0, (w_0 / 4)^{1/3})$ for the counterexample
problem $\max_{x_0 \le 0} (x_0 + w_0 x_1 - x_1^4)$. -/
noncomputable def counterexampleSol (w : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, realCubeRoot (w 0 / 4)]

@[simp]
private lemma counterexampleSol_zero (w : EuclideanSpace ℝ (Fin 1)) :
    counterexampleSol w 0 = 0 := by simp [counterexampleSol]

@[simp]
private lemma counterexampleSol_one (w : EuclideanSpace ℝ (Fin 1)) :
    counterexampleSol w 1 = realCubeRoot (w 0 / 4) := by simp [counterexampleSol]

/-- The counterexample objective $f(x, w) = x_0 + w_0 x_1 - x_1^4$ satisfies
`SatisfiesAssumption1`. -/
theorem satisfiesAssumption1_counterexampleObj : SatisfiesAssumption1 counterexampleObj := by
  intro w; refine ⟨⟨convex_univ, ?_⟩, ?_⟩
  · intro x _ y _ a b ha hb hab
    simp only [counterexampleObj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hpow : (a * x 1 + b * y 1) ^ 4 ≤ a * (x 1) ^ 4 + b * (y 1) ^ 4 := by
      have hid : (a + b) ^ 3 * (a * (x 1) ^ 4 + b * (y 1) ^ 4) - (a * x 1 + b * y 1) ^ 4 =
          (a + b) ^ 2 * a * b * ((x 1) ^ 2 - (y 1) ^ 2) ^ 2 +
            ((a + b) * (a * (x 1) ^ 2 + b * (y 1) ^ 2) + (a * x 1 + b * y 1) ^ 2) *
              a * b * (x 1 - y 1) ^ 2 := by ring
      have hnn : 0 ≤ (a + b) ^ 3 * (a * (x 1) ^ 4 + b * (y 1) ^ 4) - (a * x 1 + b * y 1) ^ 4 := by
        rw [hid]; positivity
      rw [hab, one_pow, one_mul] at hnn; linarith
    linarith
  · have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := 2)
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := 2)
    exact (h0.add (contDiff_const.mul h1)).sub (h1.pow 4)

/-- The counterexample constraint $g_0(x) = x_0$ satisfies `SatisfiesAssumption2`. -/
theorem satisfiesAssumption2_counterexampleCon : SatisfiesAssumption2 counterexampleCon := by
  classical
  refine ⟨fun i ↦ ⟨⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by simp [counterexampleCon_apply]⟩,
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiable⟩, fun x _ ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hgrad : ∀ j : Fin 1,
      constraintNormal counterexampleCon j x = WithLp.toLp 2 ![1, 0] := fun j ↦ by
    have hd : HasGradientAt (counterexampleCon j) (WithLp.toLp 2 ![1, 0]) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.congr_fderiv ?_
      ext v; simp [PiLp.inner_apply, Fin.sum_univ_two]
    exact hd.gradient
  have hsum : (∑ j : activeIndices counterexampleCon x,
      c j • constraintNormal counterexampleCon j.1 x) 0 = c i := by
    rw [Finset.sum_eq_single i]
    · rw [hgrad i.1]; simp
    · intro j _ hji; exact (hji (Subtype.ext (Subsingleton.elim j.1 i.1))).elim
    · intro hi'; exact (hi' (Finset.mem_univ i)).elim
  have hzero : (∑ j : activeIndices counterexampleCon x,
      c j • constraintNormal counterexampleCon j.1 x) 0 = 0 := by rw [hc]; rfl
  linarith

/-- The counterexample objective $f(x, w) = x_0 + w_0 x_1 - x_1^4$ satisfies
`SatisfiesAssumption3`. -/
theorem satisfiesAssumption3_counterexampleObj : SatisfiesAssumption3 counterexampleObj :=
  fun _ ↦ ((contDiff_const.add
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).mul contDiff_const)).sub contDiff_const)

/-- For every parameter $w \in \mathbb{R}^1$, a point $x \in \mathbb{R}^2$ is an internal optimal
solution of `(counterexampleObj, counterexampleCon)` at $w$ if and only if
$x = \mathrm{counterexampleSol}(w) = (0, (w_0 / 4)^{1/3})$. -/
theorem isInternalSolution_counterexample_iff (w : EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsInternalSolution counterexampleObj counterexampleCon w x ↔ x = counterexampleSol w := by
  set c : ℝ := realCubeRoot (w 0 / 4)
  have hc3 : 4 * c ^ 3 = w 0 := by dsimp [c]; rw [realCubeRoot_pow_three]; ring
  have hsol_feas : counterexampleSol w ∈ feasibleSet counterexampleCon := fun _ ↦ by simp
  have hid : ∀ y : EuclideanSpace ℝ (Fin 2),
      counterexampleObj y w - counterexampleObj (counterexampleSol w) w =
        y 0 - (y 1 - c) ^ 2 * ((y 1 + c) ^ 2 + 2 * c ^ 2) := fun y ↦ by
    simp only [counterexampleObj_apply, counterexampleSol_zero, counterexampleSol_one]
    change y 0 + w 0 * y 1 - (y 1) ^ 4 - (0 + w 0 * c - c ^ 4) =
      y 0 - (y 1 - c) ^ 2 * ((y 1 + c) ^ 2 + 2 * c ^ 2)
    rw [← hc3]; ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx0 : x 0 ≤ 0 := h.1 0
    have hge : 0 ≤ counterexampleObj x w - counterexampleObj (counterexampleSol w) w :=
      sub_nonneg.2 (h.2 (counterexampleSol w) hsol_feas)
    rw [hid x] at hge
    have hsq_nn : 0 ≤ (x 1 - c) ^ 2 * ((x 1 + c) ^ 2 + 2 * c ^ 2) := by positivity
    have hx0_eq : x 0 = 0 := by linarith
    have hprod_eq : (x 1 - c) ^ 2 * ((x 1 + c) ^ 2 + 2 * c ^ 2) = 0 := by linarith
    have hx1_eq : x 1 = c := by
      rcases mul_eq_zero.1 hprod_eq with h1 | h2
      · exact sub_eq_zero.1 (sq_eq_zero_iff.1 h1)
      · have h2' : c ^ 2 = 0 := by linarith [sq_nonneg (x 1 + c), sq_nonneg c]
        have h1' : (x 1 + c) ^ 2 = 0 := by linarith [sq_nonneg (x 1 + c), sq_nonneg c]
        linarith [sq_eq_zero_iff.1 h1', sq_eq_zero_iff.1 h2']
    ext i; fin_cases i
    · simpa using hx0_eq
    · simpa [c] using hx1_eq
  · subst h; refine ⟨hsol_feas, fun y hy ↦ ?_⟩
    have hy0 : y 0 ≤ 0 := hy 0
    have hsq_nn : 0 ≤ (y 1 - c) ^ 2 * ((y 1 + c) ^ 2 + 2 * c ^ 2) := by positivity
    linarith [hid y]

/-- Counterexample to unmodified Fiacco sensitivity without the second-order sufficient condition:
`counterexampleObj` and `counterexampleCon` satisfy `SatisfiesAssumption1`, `SatisfiesAssumption2`,
and `SatisfiesAssumption3`; at $\hat{w} = 0$, $\hat{x} = 0$ is the unique internal solution and
satisfies `HasStrictComplementarySlackness` with active constraint $0 \in I(0)$ and multiplier
$\alpha_0 = 1 > 0$; every parameter $w$ has a unique internal solution `counterexampleSol w`; yet no
local solution selection $x^\ast$ satisfying $\forallᶠ w \in \mathcal{N}(0),\,
\mathrm{IsInternalSolution}(f, g, w, x^\ast(w))$ is differentiable at $\hat{w} = 0$. -/
theorem not_differentiableAt_internalSolution_of_assumptions123_strictCompl :
    SatisfiesAssumption1 counterexampleObj ∧
    SatisfiesAssumption2 counterexampleCon ∧
    SatisfiesAssumption3 counterexampleObj ∧
    IsInternalSolution counterexampleObj counterexampleCon 0 0 ∧
    (0 : Fin 1) ∈ activeIndices counterexampleCon 0 ∧
    HasStrictComplementarySlackness counterexampleObj counterexampleCon 0 0 (fun _ ↦ 1) ∧
    (∀ w, ∃! x, IsInternalSolution counterexampleObj counterexampleCon w x) ∧
    ∀ xStar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2),
      (∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin 1)),
        IsInternalSolution counterexampleObj counterexampleCon w (xStar w)) →
      ¬ DifferentiableAt ℝ xStar 0 := by
  have hsol0 : IsInternalSolution counterexampleObj counterexampleCon 0 0 := by
    rw [isInternalSolution_counterexample_iff]; ext i; fin_cases i
    · simp
    · change (0 : ℝ) = counterexampleSol 0 1; simp [realCubeRoot]
  have hact0 : (0 : Fin 1) ∈ activeIndices counterexampleCon 0 := by simp
  have hgrad_con0 : constraintNormal counterexampleCon 0 0 = WithLp.toLp 2 ![1, 0] := by
    have hd : HasGradientAt (counterexampleCon 0) (WithLp.toLp 2 ![1, 0]) 0 := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.congr_fderiv ?_
      ext v; simp [PiLp.inner_apply, Fin.sum_univ_two]
    exact hd.gradient
  have hgrad_obj0 : ∇ (fun y ↦ counterexampleObj y 0) 0 = WithLp.toLp 2 ![1, 0] := by
    have hd : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ counterexampleObj y 0)
        (WithLp.toLp 2 ![1, 0]) 0 := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := 0)
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := 0)
      have hpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 4)
          ((4 * ((0 : EuclideanSpace ℝ (Fin 2)) 1) ^ 3) •
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by simpa using h1.pow 4
      have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ counterexampleObj y 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
            (4 * ((0 : EuclideanSpace ℝ (Fin 2)) 1) ^ 3) •
              EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
        have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ counterexampleObj y 0) =
            fun y ↦ y 0 - (y 1) ^ 4 := by ext y; simp [counterexampleObj]
        rw [heq]; exact h0.sub hpow
      refine hsub.congr_fderiv ?_; ext v; simp [PiLp.inner_apply, Fin.sum_univ_two]
    exact hd.gradient
  have hstrict0 :
      HasStrictComplementarySlackness counterexampleObj counterexampleCon 0 0 (fun _ ↦ 1) := by
    refine ⟨⟨hsol0.1, fun _ ↦ zero_le_one, fun _ ↦ by simp [counterexampleCon], ?_⟩,
      fun _ _ ↦ zero_lt_one⟩
    rw [hgrad_obj0, Fin.sum_univ_one, one_smul, hgrad_con0]
  refine ⟨satisfiesAssumption1_counterexampleObj, satisfiesAssumption2_counterexampleCon,
    satisfiesAssumption3_counterexampleObj, hsol0, hact0, hstrict0,
    fun w ↦ ⟨counterexampleSol w, (isInternalSolution_counterexample_iff w _).2 rfl,
      fun x hx ↦ (isInternalSolution_counterexample_iff w x).1 hx⟩,
    fun xStar hxStar hdiff ↦ ?_⟩
  have hxStar0 : xStar 0 = 0 :=
    ((isInternalSolution_counterexample_iff 0 (xStar 0)).1 hxStar.self_of_nhds).trans
      ((isInternalSolution_counterexample_iff 0 0).1 hsol0).symm
  have hcube_ev : (fun w : EuclideanSpace ℝ (Fin 1) ↦ 4 * (xStar w 1) ^ 3) =ᶠ[𝓝 0]
      fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0 := by
    filter_upwards [hxStar] with w hw
    rw [(isInternalSolution_counterexample_iff w (xStar w)).1 hw, counterexampleSol_one,
      realCubeRoot_pow_three]; ring
  have hx1_diff : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ xStar w 1) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.comp 0 hdiff
  have hx1_0 : xStar 0 1 = 0 := by rw [hxStar0]; rfl
  have hpow_fderiv : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ 4 * (xStar w 1) ^ 3)
      (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) 0 := by
    refine ((hx1_diff.hasFDerivAt.pow 3).const_mul 4).congr_fderiv ?_; ext v; simp [hx1_0]
  have hw0_fderiv : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) 0 = 0 := by
    rw [← hcube_ev.fderiv_eq]; exact hpow_fderiv.fderiv
  have hw0_one : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) 0 (WithLp.toLp 2 ![1]) = 1 := by
    change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) 0 (WithLp.toLp 2 ![1]) = 1
    rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.fderiv]; rfl
  rw [hw0_fderiv, zero_apply] at hw0_one; exact zero_ne_one hw0_one

/-! ### Section 3.1: Multiplier Continuity and Repaired Fiacco Sensitivity Theorem -/

/-- Under `SatisfiesAssumption2 g` and $C^1$ constraint regularity at $\hat{x} = x^\ast(\hat{w})$,
if the solution map $x^\ast$ is continuous at $\hat{w}$, the objective gradient
$(x, w) \mapsto \nabla_x f(x, w)$ is continuous at $(\hat{x}, \hat{w})$, and $\alpha(w)$ is a KKT
multiplier vector for $(x^\ast(w), w)$ on a neighborhood of $\hat{w}$, then each multiplier
component $w \mapsto \alpha_i(w)$ is continuous at $\hat{w}$. -/
theorem continuousAt_kktMultiplier_of_continuousAt_solution {n l : ℕ} {W : Type*}
    [TopologicalSpace W]
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : W → EuclideanSpace ℝ (Fin n)} {αMap : W → Fin l → ℝ} {what : W}
    (hg : SatisfiesAssumption2 g)
    (hg_c1 : ∀ i : Fin l, ContDiffAt ℝ 1 (g i) (xStar what))
    (hf_grad_cont : ContinuousAt
      (fun p : EuclideanSpace ℝ (Fin n) × W ↦ ∇ (fun y ↦ f y p.2) p.1) (xStar what, what))
    (hx_cont : ContinuousAt xStar what)
    (hkkt : ∀ᶠ w in 𝓝 what, IsKKTMultiplier f g (xStar w) w (αMap w)) :
    ∀ i : Fin l, ContinuousAt (fun w ↦ αMap w i) what := by
  classical
  let xhat := xStar what
  let A := activeIndices g xhat
  have hkkt0 : IsKKTMultiplier f g xhat what (αMap what) := hkkt.self_of_nhds
  have hinact_zero : ∀ᶠ w in 𝓝 what, ∀ j : Fin l, j ∉ A → αMap w j = 0 := by
    have hall : ∀ᶠ w in 𝓝 what, ∀ j : Fin l, j ∉ A → g j (xStar w) ≠ 0 := by
      refine Filter.eventually_all.2 fun j ↦ ?_
      by_cases hj : j ∈ A
      · exact Eventually.of_forall fun _ hnot ↦ (hnot hj).elim
      · have hcg : ContinuousAt (fun w ↦ g j (xStar w)) what :=
          ((hg.1 j).2 xhat).continuousAt.comp hx_cont
        filter_upwards [hcg.eventually (isOpen_ne.mem_nhds hj)] with w hw _ using hw
    filter_upwards [hkkt, hall] with w hkw hw j hj
    exact hkw.eq_zero_of_not_mem_activeIndices (hw j hj)
  have hnorm_cont : ∀ i : Fin l, ContinuousAt (fun x ↦ constraintNormal g i x) xhat := fun i ↦
    (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.continuousAt.comp
      ((hg_c1 i).continuousAt_fderiv one_ne_zero)
  let T : (A → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun c ↦ ∑ i : A, c i • constraintNormal g i.1 xhat
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [mul_smul, Finset.smul_sum] }
  have hT_ker : LinearMap.ker T = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun c hc ↦
      funext (Fintype.linearIndependent_iff.1 (hg.2 xhat hkkt0.1) c hc)
  obtain ⟨K, hKpos, hK⟩ := LinearMap.exists_antilipschitzWith T hT_ker
  have hKR : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.2 hKpos
  have hT_bound : ∀ c : A → ℝ, ‖c‖ ≤ (K : ℝ) * ‖T c‖ := fun c ↦ by
    simpa [dist_zero_right] using hK.le_mul_dist c 0
  let res : W → EuclideanSpace ℝ (Fin n) := fun w ↦
    (∇ (fun y ↦ f y w) (xStar w) - ∇ (fun y ↦ f y what) xhat) -
      ∑ i : A, αMap what i.1 • (constraintNormal g i.1 (xStar w) - constraintNormal g i.1 xhat)
  have hres_tend : Tendsto res (𝓝 what) (𝓝 0) := by
    have h1 : Tendsto (fun w ↦ ∇ (fun y ↦ f y w) (xStar w) - ∇ (fun y ↦ f y what) xhat)
        (𝓝 what) (𝓝 0) := by
      have hpair : Tendsto (fun w ↦ (xStar w, w)) (𝓝 what) (𝓝 (xhat, what)) :=
        hx_cont.tendsto.prodMk_nhds tendsto_id
      simpa [xhat, sub_self] using
        (hf_grad_cont.tendsto.comp hpair).sub_const (∇ (fun y ↦ f y what) xhat)
    have h2 : Tendsto
        (fun w ↦ ∑ i : A,
          αMap what i.1 • (constraintNormal g i.1 (xStar w) - constraintNormal g i.1 xhat))
        (𝓝 what) (𝓝 0) := by
      simpa [xhat, sub_self] using tendsto_finsetSum (Finset.univ : Finset A) fun (i : A) _ ↦
        (((hnorm_cont i.1).comp hx_cont).tendsto.sub_const
          (constraintNormal g i.1 xhat)).const_smul (αMap what i.1)
    simpa [res] using h1.sub h2
  have hdiff_small : ∀ᶠ w in 𝓝 what,
      ∑ i : A, ‖constraintNormal g i.1 xhat - constraintNormal g i.1 (xStar w)‖ ≤
        1 / (2 * (K : ℝ)) := by
    have hsum_tend : Tendsto
        (fun w ↦ ∑ i : A, ‖constraintNormal g i.1 xhat - constraintNormal g i.1 (xStar w)‖)
        (𝓝 what) (𝓝 0) := by
      simpa [xhat, sub_self] using tendsto_finsetSum (Finset.univ : Finset A) fun (i : A) _ ↦
        ((tendsto_const_nhds (x := constraintNormal g i.1 xhat)).sub
          ((hnorm_cont i.1).comp hx_cont).tendsto).norm
    exact hsum_tend.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * (K : ℝ))))
  have hA_tend : Tendsto (fun w ↦ fun i : A ↦ αMap w i.1 - αMap what i.1) (𝓝 what) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun w ↦ le_refl ‖(fun i : A ↦ αMap w i.1 - αMap what i.1) - 0‖) ?_
    have hbd_ev : ∀ᶠ w in 𝓝 what,
        ‖(fun i : A ↦ αMap w i.1 - αMap what i.1) - 0‖ ≤ 2 * (K : ℝ) * ‖res w‖ := by
      filter_upwards [hkkt, hinact_zero, hdiff_small] with w hkw hinw hsm
      let c : A → ℝ := fun i ↦ αMap w i.1 - αMap what i.1
      change ‖c - 0‖ ≤ 2 * (K : ℝ) * ‖res w‖; rw [sub_zero]
      have hTc_eq : (∑ i : A, c i • constraintNormal g i.1 (xStar w)) = res w := by
        have hw_sum : (∑ i : A, αMap w i.1 • constraintNormal g i.1 (xStar w)) =
            ∇ (fun y ↦ f y w) (xStar w) := by
          rw [sum_active_smul_eq_sum' (αMap w) (fun i ↦ constraintNormal g i (xStar w)) hinw]
          exact hkw.2.2.2.symm
        have h0_sum : (∑ i : A, αMap what i.1 • constraintNormal g i.1 xhat) =
            ∇ (fun y ↦ f y what) xhat := by
          rw [sum_active_smul_eq_sum' (αMap what) (fun i ↦ constraintNormal g i xhat)
            (fun j hj ↦ hkkt0.eq_zero_of_not_mem_activeIndices hj)]
          exact hkkt0.2.2.2.symm
        dsimp only [c, res]; simp only [sub_smul, smul_sub, Finset.sum_sub_distrib]
        rw [hw_sum, h0_sum]; abel
      have hTc_diff : ‖T c - ∑ i : A, c i • constraintNormal g i.1 (xStar w)‖ ≤
          (1 / (2 * (K : ℝ))) * ‖c‖ := by
        have h1 : T c - ∑ i : A, c i • constraintNormal g i.1 (xStar w) =
            ∑ i : A, c i • (constraintNormal g i.1 xhat - constraintNormal g i.1 (xStar w)) := by
          change (∑ i : A, c i • constraintNormal g i.1 xhat) -
            (∑ i : A, c i • constraintNormal g i.1 (xStar w)) = _
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (smul_sub (c i) _ _).symm
        rw [h1]
        calc ‖∑ i : A, c i • (constraintNormal g i.1 xhat - constraintNormal g i.1 (xStar w))‖
            ≤ ∑ i : A, ‖c i • (constraintNormal g i.1 xhat - constraintNormal g i.1 (xStar w))‖ :=
              norm_sum_le _ _
          _ = ∑ i : A, |c i| * ‖constraintNormal g i.1 xhat - constraintNormal g i.1 (xStar w)‖ :=
              Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ∑ i : A, ‖c‖ * ‖constraintNormal g i.1 xhat - constraintNormal g i.1 (xStar w)‖ :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
                (by simpa [Real.norm_eq_abs] using norm_le_pi_norm c i) (norm_nonneg _)
          _ = (∑ i : A, ‖constraintNormal g i.1 xhat - constraintNormal g i.1 (xStar w)‖) *
              ‖c‖ := by rw [← Finset.mul_sum, mul_comm]
          _ ≤ (1 / (2 * (K : ℝ))) * ‖c‖ := mul_le_mul_of_nonneg_right hsm (norm_nonneg c)
      have hTc_le : ‖T c‖ ≤ ‖res w‖ + (1 / (2 * (K : ℝ))) * ‖c‖ := by
        have htri := norm_le_insert' (T c) (∑ i : A, c i • constraintNormal g i.1 (xStar w))
        rw [hTc_eq] at hTc_diff htri; linarith
      have hc_le : ‖c‖ ≤ (K : ℝ) * ‖res w‖ + (K : ℝ) * ((1 / (2 * (K : ℝ))) * ‖c‖) := by
        calc ‖c‖ ≤ (K : ℝ) * ‖T c‖ := hT_bound c
          _ ≤ (K : ℝ) * (‖res w‖ + (1 / (2 * (K : ℝ))) * ‖c‖) :=
              mul_le_mul_of_nonneg_left hTc_le hKR.le
          _ = (K : ℝ) * ‖res w‖ + (K : ℝ) * ((1 / (2 * (K : ℝ))) * ‖c‖) := by ring
      have hK_half : (K : ℝ) * ((1 / (2 * (K : ℝ))) * ‖c‖) = ‖c‖ / 2 := by
        have hKne : (K : ℝ) ≠ 0 := hKR.ne'; field_simp [hKne]
      linarith
    have h0 : Tendsto (fun w ↦ 2 * (K : ℝ) * ‖res w‖) (𝓝 what) (𝓝 0) := by
      simpa using hres_tend.norm.const_mul (2 * (K : ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd_ev
  intro i; by_cases hi : i ∈ A
  · have hproj : Tendsto (fun w ↦ αMap w i - αMap what i) (𝓝 what) (𝓝 0) :=
      (continuous_apply (⟨i, hi⟩ : A)).tendsto 0 |>.comp hA_tend
    simpa [ContinuousAt] using hproj.add_const (αMap what i)
  · have hev : (fun w ↦ αMap w i) =ᶠ[𝓝 what] fun _ ↦ 0 := hinact_zero.mono fun w hw ↦ hw i hi
    have h0 : αMap what i = 0 := hkkt0.eq_zero_of_not_mem_activeIndices hi
    rw [ContinuousAt, h0]; exact tendsto_const_nhds.congr' hev.symm

/-- Second-order sufficient optimality condition (SOSC) for the internal maximization problem
$\max_{x \in \mathcal{C}} f(x, \hat{w})$ at $(\hat{x}, \hat{w}, \hat{\alpha})$: the Fréchet
derivative of the Lagrangian gradient $y \mapsto \nabla_x f(y, \hat{w}) - \sum_{i=1}^l
\hat{\alpha}_i n_i(y)$ at $\hat{x}$ is strictly negative definite on the orthogonal complement
$\mathcal{N}(\hat{x})^\perp$ of the active constraint normals. -/
def HasLagrangeSOSC {n l : ℕ} {W : Type*} (f : EuclideanSpace ℝ (Fin n) → W → ℝ)
    (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ) (xhat : EuclideanSpace ℝ (Fin n))
    (what : W) (αhat : Fin l → ℝ) : Prop :=
  ∀ v ∈ (gradientConeSpan g xhat)ᗮ, v ≠ 0 →
    ⟪v, fderiv ℝ (fun y ↦ ∇ (fun z ↦ f z what) y -
      ∑ i : Fin l, αhat i • constraintNormal g i y) xhat v⟫_ℝ < 0

/-- Definitional characterization of `HasLagrangeSOSC`. -/
theorem hasLagrangeSOSC_def {n l : ℕ} {W : Type*} (f : EuclideanSpace ℝ (Fin n) → W → ℝ)
    (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ) (xhat : EuclideanSpace ℝ (Fin n))
    (what : W) (αhat : Fin l → ℝ) :
    HasLagrangeSOSC f g xhat what αhat ↔
      ∀ v ∈ (gradientConeSpan g xhat)ᗮ, v ≠ 0 →
        ⟪v, fderiv ℝ (fun y ↦ ∇ (fun z ↦ f z what) y -
          ∑ i : Fin l, αhat i • constraintNormal g i y) xhat v⟫_ℝ < 0 := Iff.rfl

/-- Characterization of `HasLagrangeSOSC` as strict negative definiteness of the reduced
Lagrangian Hessian on $\mathcal{N}(\hat{x})^\perp$. -/
@[simp, grind =]
theorem hasLagrangeSOSC_iff {n l : ℕ} {W : Type*} {f : EuclideanSpace ℝ (Fin n) → W → ℝ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} {xhat : EuclideanSpace ℝ (Fin n)}
    {what : W} {αhat : Fin l → ℝ} :
    HasLagrangeSOSC f g xhat what αhat ↔
      ∀ v ∈ (gradientConeSpan g xhat)ᗮ, v ≠ 0 →
        ⟪v, fderiv ℝ (fun y ↦ ∇ (fun z ↦ f z what) y -
          ∑ i : Fin l, αhat i • constraintNormal g i y) xhat v⟫_ℝ < 0 := Iff.rfl

/-- Repaired Fiacco parametric sensitivity theorem: under `SatisfiesAssumption1 f`,
`SatisfiesAssumption2 g`, joint $C^2$ regularity of $f$ at $(\hat{x}, \hat{w})$ and of each $g_i$
at $\hat{x}$, strict complementary slackness `HasStrictComplementarySlackness f g xhat what αhat`,
and the second-order sufficient condition `HasLagrangeSOSC f g xhat what αhat`, there exist a
parameterized solution map $x^\ast : \mathbb{R}^u \to \mathbb{R}^n$ and a multiplier map
$\alpha : \mathbb{R}^u \to \mathbb{R}^l$ with $x^\ast(\hat{w}) = \hat{x}$ and
$\alpha(\hat{w}) = \hat{\alpha}$ such that $x^\ast(w)$ is an internal optimal solution with KKT
multiplier vector $\alpha(w)$ for all $w$ in a neighborhood of $\hat{w}$, $x^\ast$ is Fréchet
differentiable at $\hat{w}$, and each multiplier component $w \mapsto \alpha_i(w)$ is continuous at
$\hat{w}$. -/
theorem exists_differentiableAt_and_continuousAt_kktMultiplier_of_sosc {n u l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin u) → ℝ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {xhat : EuclideanSpace ℝ (Fin n)} {what : EuclideanSpace ℝ (Fin u)} {αhat : Fin l → ℝ}
    (hf1 : SatisfiesAssumption1 f) (hg2 : SatisfiesAssumption2 g)
    (hf_c2 : ContDiffAt ℝ 2
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin u) ↦ f p.1 p.2) (xhat, what))
    (hg_c2 : ∀ i : Fin l, ContDiffAt ℝ 2 (g i) xhat)
    (hstrict : HasStrictComplementarySlackness f g xhat what αhat)
    (hsosc : HasLagrangeSOSC f g xhat what αhat) :
    ∃ (xStar : EuclideanSpace ℝ (Fin u) → EuclideanSpace ℝ (Fin n))
      (αMap : EuclideanSpace ℝ (Fin u) → Fin l → ℝ),
      xStar what = xhat ∧ αMap what = αhat ∧
      (∀ᶠ w in 𝓝 what,
        IsInternalSolution f g w (xStar w) ∧ IsKKTMultiplier f g (xStar w) w (αMap w)) ∧
      DifferentiableAt ℝ xStar what ∧
      ∀ i : Fin l, ContinuousAt (fun w ↦ αMap w i) what := by
  classical
  let E := EuclideanSpace ℝ (Fin n); let W := EuclideanSpace ℝ (Fin u)
  let A := activeIndices g xhat; let Z := E × (A → ℝ)
  let αhatA : A → ℝ := fun i ↦ αhat i.1; let z₀ : Z := (xhat, αhatA)
  let F : W × Z → Z := fun p ↦
    (∇ (fun z ↦ f z p.1) p.2.1 - ∑ i : A, p.2.2 i • constraintNormal g i.1 p.2.1,
      fun i : A ↦ g i.1 p.2.1)
  have hsum_αhat : (∑ i : A, αhat i.1 • constraintNormal g i.1 xhat) =
      ∑ i : Fin l, αhat i • constraintNormal g i xhat :=
    sum_active_smul_eq_sum' αhat (fun i ↦ constraintNormal g i xhat)
      (fun i hi ↦ hstrict.1.eq_zero_of_not_mem_activeIndices hi)
  have hF0 : F (what, z₀) = 0 := by
    refine Prod.ext ?_ (funext fun i ↦ i.2)
    change ∇ (fun z ↦ f z what) xhat - ∑ i : A, αhat i.1 • constraintNormal g i.1 xhat = 0
    rw [hsum_αhat, ← hstrict.1.2.2.2, sub_self]
  let fGrad : E × W → E := fun q ↦ ∇ (fun z ↦ f z q.2) q.1
  have hf_grad_c1 : ContDiffAt ℝ 1 fGrad (xhat, what) := by
    let fProd : E × W → ℝ := fun q ↦ f q.1 q.2
    let LpartLin : StrongDual ℝ (E × W) →ₗ[ℝ] E :=
      { toFun := fun L ↦ (toDual ℝ E).symm (L.comp (ContinuousLinearMap.inl ℝ E W))
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    let Lpart : StrongDual ℝ (E × W) →L[ℝ] E := LpartLin.toContinuousLinearMap
    have hcd : ContDiffAt ℝ 1 (Lpart ∘ fderiv ℝ fProd) (xhat, what) :=
      ContDiffAt.comp (xhat, what) Lpart.contDiff.contDiffAt
        (hf_c2.fderiv_right (m := 1) (by norm_num))
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [(hf_c2.eventually (by norm_num)).mono
      fun q hq ↦ hq.differentiableAt (by norm_num)] with q hq
    have hinl : HasFDerivAt (fun z : E ↦ (z, q.2)) (ContinuousLinearMap.inl ℝ E W) q.1 :=
      (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
    have hpart : HasFDerivAt (fProd ∘ fun z : E ↦ (z, q.2))
        ((fderiv ℝ fProd q).comp (ContinuousLinearMap.inl ℝ E W)) q.1 :=
      hq.hasFDerivAt.comp q.1 hinl
    change ∇ (fun z ↦ f z q.2) q.1 = (toDual ℝ E).symm
      ((fderiv ℝ fProd q).comp (ContinuousLinearMap.inl ℝ E W))
    rw [gradient]; exact congr_arg (toDual ℝ E).symm hpart.fderiv
  have hg_grad_c1 : ∀ i : Fin l, ContDiffAt ℝ 1 (constraintNormal g i) xhat := fun i ↦ by
    let dualSymm : StrongDual ℝ E →L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearMap
    have hcd : ContDiffAt ℝ 1 (dualSymm ∘ fderiv ℝ (g i)) xhat :=
      ContDiffAt.comp xhat dualSymm.contDiff.contDiffAt
        ((hg_c2 i).fderiv_right (m := 1) (by norm_num))
    exact hcd
  have hF_c1 : ContDiffAt ℝ 1 F (what, z₀) := by
    let swapProj : W × Z →L[ℝ] E × W :=
      ((ContinuousLinearMap.fst ℝ E (A → ℝ)).comp (ContinuousLinearMap.snd ℝ W Z)).prod
        (ContinuousLinearMap.fst ℝ W Z)
    let xProj : W × Z →L[ℝ] E :=
      (ContinuousLinearMap.fst ℝ E (A → ℝ)).comp (ContinuousLinearMap.snd ℝ W Z)
    let αProj : W × Z →L[ℝ] (A → ℝ) :=
      (ContinuousLinearMap.snd ℝ E (A → ℝ)).comp (ContinuousLinearMap.snd ℝ W Z)
    have h1 : ContDiffAt ℝ 1 (fGrad ∘ swapProj) (what, z₀) :=
      ContDiffAt.comp (what, z₀) hf_grad_c1 swapProj.contDiff.contDiffAt
    have h2 : ContDiffAt ℝ 1
        (fun p : W × Z ↦ ∑ i : A, p.2.2 i • constraintNormal g i.1 p.2.1) (what, z₀) :=
      ContDiffAt.sum fun i _ ↦
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) i).comp
          αProj).contDiff.contDiffAt).smul
            (ContDiffAt.comp (what, z₀) (hg_grad_c1 i.1) xProj.contDiff.contDiffAt)
    have h3 : ContDiffAt ℝ 1 (fun p : W × Z ↦ fun i : A ↦ g i.1 p.2.1) (what, z₀) :=
      contDiffAt_pi.2 fun i ↦
        ContDiffAt.comp (what, z₀) ((hg_c2 i.1).of_le one_le_two) xProj.contDiff.contDiffAt
    exact (h1.sub h2).prodMk h3
  have hF_strict : HasStrictFDerivAt F (fderiv ℝ F (what, z₀)) (what, z₀) :=
    hF_c1.hasStrictFDerivAt_fderiv one_ne_zero
  let Φ : W × Z → W × Z := fun p ↦ (p.1, F p)
  let DΦ : W × Z →L[ℝ] W × Z := (ContinuousLinearMap.fst ℝ W Z).prod (fderiv ℝ F (what, z₀))
  have hΦ_strict : HasStrictFDerivAt Φ DΦ (what, z₀) :=
    (ContinuousLinearMap.fst ℝ W Z).hasStrictFDerivAt.prodMk hF_strict
  let G : E → E := fun y ↦
    ∇ (fun z ↦ f z what) y - ∑ i : Fin l, αhat i • constraintNormal g i y
  have hG_diff : DifferentiableAt ℝ G xhat := by
    have h1 : ContDiffAt ℝ 1 (fGrad ∘ fun y : E ↦ (y, what)) xhat :=
      ContDiffAt.comp xhat hf_grad_c1 (contDiffAt_id.prodMk contDiffAt_const)
    have h2 : DifferentiableAt ℝ (fun y : E ↦ ∑ i : Fin l, αhat i • constraintNormal g i y) xhat :=
      DifferentiableAt.fun_sum fun i _ ↦
        ((hg_grad_c1 i).differentiableAt one_ne_zero).const_smul (αhat i)
    exact (h1.differentiableAt one_ne_zero).sub h2
  have hFz_deriv : ∀ v : E, ∀ dα : A → ℝ,
      fderiv ℝ F (what, z₀) (0, (v, dα)) =
        (fderiv ℝ G xhat v - ∑ i : A, dα i • constraintNormal g i.1 xhat,
          fun i : A ↦ ⟪constraintNormal g i.1 xhat, v⟫_ℝ) := by
    intro v dα
    let fstZ := ContinuousLinearMap.fst ℝ E (A → ℝ)
    let sndZ := ContinuousLinearMap.snd ℝ E (A → ℝ)
    have hcomp_inr : HasFDerivAt (fun z : Z ↦ F (what, z))
        ((fderiv ℝ F (what, z₀)).comp (ContinuousLinearMap.inr ℝ W Z)) z₀ :=
      hF_strict.hasFDerivAt.comp z₀ ((hasFDerivAt_const what z₀).prodMk (hasFDerivAt_id z₀))
    have hF1_eq : (fun z : Z ↦ ∇ (fun y ↦ f y what) z.1 -
        ∑ i : A, z.2 i • constraintNormal g i.1 z.1) =
        fun z : Z ↦ G z.1 - ∑ i : A, (z.2 i - αhat i.1) • constraintNormal g i.1 z.1 :=
      funext fun z ↦ by
        have hsum_z : (∑ i : A, αhat i.1 • constraintNormal g i.1 z.1) =
            ∑ i : Fin l, αhat i • constraintNormal g i z.1 :=
          sum_active_smul_eq_sum' αhat (fun i ↦ constraintNormal g i z.1)
            (fun i hi ↦ hstrict.1.eq_zero_of_not_mem_activeIndices hi)
        dsimp only [G]; simp only [sub_smul, Finset.sum_sub_distrib]; rw [hsum_z]; abel
    have hG_z : HasFDerivAt (G ∘ fstZ) ((fderiv ℝ G xhat).comp fstZ) z₀ :=
      hG_diff.hasFDerivAt.comp z₀ fstZ.hasFDerivAt
    have hsum_z : HasFDerivAt
        (fun z : Z ↦ ∑ i : A, (z.2 i - αhat i.1) • constraintNormal g i.1 z.1)
        (∑ i : A, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) i).comp sndZ).smulRight
          (constraintNormal g i.1 xhat)) z₀ := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hsc : HasFDerivAt (fun z : Z ↦ z.2 i - αhat i.1)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) i).comp sndZ) z₀ :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) i).comp
          sndZ).hasFDerivAt).sub_const (αhat i.1)
      have hvec : DifferentiableAt ℝ ((constraintNormal g i.1) ∘ fstZ) z₀ :=
        ((hg_grad_c1 i.1).differentiableAt one_ne_zero).comp z₀ fstZ.differentiableAt
      have hsm := hsc.smul hvec.hasFDerivAt
      have hzero_sc : z₀.2 i - αhat i.1 = 0 := sub_self (αhat i.1)
      rw [hzero_sc, zero_smul, zero_add] at hsm; exact hsm
    have hF1 : HasFDerivAt
        (fun z : Z ↦ ∇ (fun y ↦ f y what) z.1 - ∑ i : A, z.2 i • constraintNormal g i.1 z.1)
        ((fderiv ℝ G xhat).comp fstZ -
          ∑ i : A, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) i).comp sndZ).smulRight
            (constraintNormal g i.1 xhat)) z₀ := by rw [hF1_eq]; exact hG_z.sub hsum_z
    have hF2 : HasFDerivAt (fun z : Z ↦ fun i : A ↦ g i.1 z.1)
        (ContinuousLinearMap.pi fun i : A ↦
          (toDual ℝ E (constraintNormal g i.1 xhat)).comp fstZ) z₀ :=
      hasFDerivAt_pi.2 fun i ↦
        (hasGradientAt_iff_hasFDerivAt.1 ((hg2.1 i.1).2 xhat).hasGradientAt).comp z₀
          fstZ.hasFDerivAt
    have heq := hcomp_inr.unique (hF1.prodMk hF2)
    have heval := DFunLike.congr_fun heq (v, dα)
    refine heval.trans (Prod.ext ?_ rfl)
    change (fderiv ℝ G xhat) v -
      (∑ i : A, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) i).comp sndZ).smulRight
        (constraintNormal g i.1 xhat)) (v, dα) = _
    rw [sum_apply]; rfl
  have hDΦ_inj : Function.Injective DΦ := by
    refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 ?_)
    rintro ⟨dw, v, dα⟩ hker
    have hdw : dw = 0 := congr_arg Prod.fst hker
    have hF_ker : fderiv ℝ F (what, z₀) (0, (v, dα)) = 0 := by
      have h2 := congr_arg Prod.snd hker; simpa [DΦ, hdw] using h2
    rw [hFz_deriv v dα] at hF_ker
    have hv_orth_A : ∀ i : A, ⟪constraintNormal g i.1 xhat, v⟫_ℝ = 0 :=
      fun i ↦ congr_fun (congr_arg Prod.snd hF_ker) i
    have hv_orth : v ∈ (gradientConeSpan g xhat)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      induction hu using Submodule.span_induction with
      | mem w hw => rcases hw with ⟨i, hi, rfl⟩; exact hv_orth_A ⟨i, hi⟩
      | zero => exact inner_zero_left _
      | add u₁ u₂ _ _ hu₁ hu₂ => rw [inner_add_left, hu₁, hu₂, add_zero]
      | smul r u _ hu => rw [real_inner_smul_left, hu, mul_zero]
    have hG_eq : fderiv ℝ G xhat v = ∑ i : A, dα i • constraintNormal g i.1 xhat :=
      sub_eq_zero.1 (congr_arg Prod.fst hF_ker)
    have hv_zero : v = 0 := by
      by_contra hv_ne
      have hneg : ⟪v, fderiv ℝ G xhat v⟫_ℝ < 0 := hsosc v hv_orth hv_ne
      have hzero_inner : ⟪v, fderiv ℝ G xhat v⟫_ℝ = 0 := by
        rw [hG_eq, inner_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [real_inner_smul_right, real_inner_comm, hv_orth_A i, mul_zero]
      linarith
    rw [hv_zero, map_zero] at hG_eq
    have hdα : dα = 0 :=
      funext (Fintype.linearIndependent_iff.1 (hg2.2 xhat hstrict.1.1) dα hG_eq.symm)
    exact Prod.ext hdw (Prod.ext hv_zero hdα)
  let L : (W × Z) ≃L[ℝ] (W × Z) :=
    (LinearEquiv.ofInjectiveEndo DΦ.toLinearMap hDΦ_inj).toContinuousLinearEquiv
  have hL_coe : (L : W × Z →L[ℝ] W × Z) = DΦ := ContinuousLinearMap.ext fun _ ↦ rfl
  have hΦ_strict' : HasStrictFDerivAt Φ (L : W × Z →L[ℝ] W × Z) (what, z₀) :=
    hL_coe.symm ▸ hΦ_strict
  let inv := hΦ_strict'.localInverse Φ L (what, z₀)
  have hΦ0 : Φ (what, z₀) = (what, 0) := Prod.ext rfl hF0
  have hinv0 : inv (what, 0) = (what, z₀) := by
    rw [← hΦ0]; exact hΦ_strict'.localInverse_apply_image
  have hinv_diff : DifferentiableAt ℝ (fun w : W ↦ inv (w, 0)) what := by
    have hd : HasFDerivAt inv (L.symm : W × Z →L[ℝ] W × Z) (what, 0) := by
      rw [← hΦ0]; exact hΦ_strict'.to_localInverse.hasFDerivAt
    exact hd.differentiableAt.comp what (differentiableAt_id.prodMk (differentiableAt_const 0))
  let xStar : W → E := fun w ↦ (inv (w, 0)).2.1
  let αMap : W → Fin l → ℝ :=
    fun w i ↦ if hi : i ∈ A then (inv (w, 0)).2.2 ⟨i, hi⟩ else 0
  have hxStar0 : xStar what = xhat := by dsimp [xStar]; rw [hinv0]
  have hαMap0 : αMap what = αhat := by
    ext i; dsimp [αMap]; split_ifs with hi
    · rw [hinv0]
    · exact (hstrict.1.eq_zero_of_not_mem_activeIndices hi).symm
  have hxStar_diff : DifferentiableAt ℝ xStar what :=
    ((ContinuousLinearMap.fst ℝ E (A → ℝ)).comp
      (ContinuousLinearMap.snd ℝ W Z)).differentiableAt.comp what hinv_diff
  have hαMap_cont : ∀ i : Fin l, ContinuousAt (fun w ↦ αMap w i) what := by
    intro i; by_cases hi : i ∈ A
    · have heq : (fun w ↦ αMap w i) = fun w ↦ (inv (w, 0)).2.2 ⟨i, hi⟩ := by
        ext w; simp [αMap, hi]
      rw [heq]
      exact ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) ⟨i, hi⟩).comp
        (ContinuousLinearMap.snd ℝ E (A → ℝ))).comp
          (ContinuousLinearMap.snd ℝ W Z)).differentiableAt.comp what hinv_diff).continuousAt
    · have heq : (fun w ↦ αMap w i) = fun _ ↦ 0 := by ext w; simp [αMap, hi]
      rw [heq]; exact continuousAt_const
  have hF_ev : ∀ᶠ w in 𝓝 what,
      F (w, (xStar w, fun i : A ↦ αMap w i.1)) = 0 := by
    have htend : Tendsto (fun w : W ↦ (w, (0 : Z))) (𝓝 what) (𝓝 (Φ (what, z₀))) := by
      rw [hΦ0]; exact tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [htend.eventually hΦ_strict'.eventually_right_inverse] with w hw
    have hfst : (inv (w, 0)).1 = w := congr_arg Prod.fst hw
    have hsnd : F (inv (w, 0)) = 0 := congr_arg Prod.snd hw
    have hinv_eq : inv (w, 0) = (w, (xStar w, fun i : A ↦ αMap w i.1)) := by
      refine Prod.ext hfst (Prod.ext rfl (funext fun i ↦ ?_)); simp [αMap, i.2]
    rwa [hinv_eq] at hsnd
  have hα_pos_ev : ∀ᶠ w in 𝓝 what, ∀ i : A, 0 < αMap w i.1 :=
    Filter.eventually_all.2 fun i ↦ (hαMap_cont i.1).eventually
      (Ioi_mem_nhds (by dsimp only; rw [hαMap0]; exact hstrict.2 i.1 i.2))
  have hg_neg_ev : ∀ᶠ w in 𝓝 what, ∀ i : Fin l, i ∉ A → g i (xStar w) < 0 := by
    refine Filter.eventually_all.2 fun i ↦ ?_
    by_cases hi : i ∈ A
    · exact Eventually.of_forall fun _ hnot ↦ (hnot hi).elim
    · have hneg0 : g i (xStar what) < 0 := by
        rw [hxStar0]; exact lt_of_le_of_ne (hstrict.1.1 i) hi
      have hcont : ContinuousAt (fun w ↦ g i (xStar w)) what := by
        have hgi_cont : ContinuousAt (g i) (xStar what) := by
          rw [hxStar0]; exact ((hg2.1 i).2 xhat).continuousAt
        exact hgi_cont.comp hxStar_diff.continuousAt
      filter_upwards [hcont.eventually (Iio_mem_nhds hneg0)] with w hw _ using hw
  have hkkt_ev : ∀ᶠ w in 𝓝 what,
      IsInternalSolution f g w (xStar w) ∧ IsKKTMultiplier f g (xStar w) w (αMap w) := by
    filter_upwards [hF_ev, hα_pos_ev, hg_neg_ev] with w hFw hαw hgw
    have hstat_A : ∇ (fun z ↦ f z w) (xStar w) =
        ∑ i : A, αMap w i.1 • constraintNormal g i.1 (xStar w) :=
      sub_eq_zero.1 (congr_arg Prod.fst hFw)
    have hg_act : ∀ i : A, g i.1 (xStar w) = 0 :=
      fun i ↦ congr_fun (congr_arg Prod.snd hFw) i
    have hinact_zero : ∀ i : Fin l, i ∉ activeIndices g (xStar w) → αMap w i = 0 := fun i hi ↦
      if hiA : i ∈ A then (hi (hg_act ⟨i, hiA⟩)).elim else by simp [αMap, hiA]
    have hfeas : xStar w ∈ feasibleSet g := fun i ↦
      if hiA : i ∈ A then (hg_act ⟨i, hiA⟩).le else (hgw i hiA).le
    have hα_nonneg : ∀ i : Fin l, 0 ≤ αMap w i := fun i ↦
      if hiA : i ∈ A then (hαw ⟨i, hiA⟩).le else by simp [αMap, hiA]
    have hstat : ∇ (fun z ↦ f z w) (xStar w) =
        ∑ i : Fin l, αMap w i • constraintNormal g i (xStar w) := by
      rw [hstat_A, ← sum_active_smul_eq_sum' (g := g) (x := xhat) (αMap w)
        (fun i ↦ constraintNormal g i (xStar w))
        (fun i hi ↦ dite_eq_right_iff.2 fun h ↦ (hi h).elim)]
    have hcs : ∀ i : Fin l, αMap w i * g i (xStar w) = 0 := fun i ↦
      if hiA : i ∈ A then by rw [hg_act ⟨i, hiA⟩, mul_zero] else by simp [αMap, hiA]
    have hkkt : IsKKTMultiplier f g (xStar w) w (αMap w) := ⟨hfeas, hα_nonneg, hcs, hstat⟩
    have hcone : ∇ (fun z ↦ f z w) (xStar w) ∈ gradientCone g (xStar w) :=
      ⟨αMap w, hα_nonneg, hinact_zero, hstat⟩
    have hsol : IsInternalSolution f g w (xStar w) :=
      isInternalSolution_of_gradient_mem_gradientCone (hf1 w).1
        ((hf1 w).2.contDiffAt.differentiableAt (by norm_num))
        (fun i ↦ ⟨(hg2.1 i).1, (hg2.1 i).2 (xStar w)⟩) hfeas hcone
    exact ⟨hsol, hkkt⟩
  exact ⟨xStar, αMap, hxStar0, hαMap0, hkkt_ev, hxStar_diff, hαMap_cont⟩

/-- Concrete intended-domain non-vacuity witness for the repaired Fiacco sensitivity theorem
`exists_differentiableAt_and_continuousAt_kktMultiplier_of_sosc`: on $\mathbb{R}^2$ with the
strictly concave quadratic objective $f(x, w) = \langle w, x \rangle - \frac{1}{2} \|x\|_2^2$ and
single linear constraint $g_0(x) = x_0 \le 0$ at $\hat{x} = (0, 0)$, $\hat{w} = (1, 0)$, and
$\hat{\alpha} = (1)$, all hypotheses (`SatisfiesAssumption1`, `SatisfiesAssumption2`, joint $C^2$
regularity of $f$ and $g$, `HasStrictComplementarySlackness`, and `HasLagrangeSOSC`) hold jointly
with active constraint $0 \in I(\hat{x})$ and a nontrivial free tangential direction
$(0, 1) \in \mathcal{N}(\hat{x})^\perp$. -/
theorem exists_hasLagrangeSOSC_witness_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (xhat what : EuclideanSpace ℝ (Fin 2)) (αhat : Fin 1 → ℝ),
      SatisfiesAssumption1 f ∧
      SatisfiesAssumption2 g ∧
      ContDiffAt ℝ 2
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ f p.1 p.2)
        (xhat, what) ∧
      (∀ i : Fin 1, ContDiffAt ℝ 2 (g i) xhat) ∧
      (0 : Fin 1) ∈ activeIndices g xhat ∧
      (∃ v ∈ (gradientConeSpan g xhat)ᗮ, v ≠ 0) ∧
      HasStrictComplementarySlackness f g xhat what αhat ∧
      HasLagrangeSOSC f g xhat what αhat := by
  let E := EuclideanSpace ℝ (Fin 2)
  let f : E → E → ℝ := fun x w ↦ ⟪w, x⟫_ℝ - (1 / 2 : ℝ) * ⟪x, x⟫_ℝ
  let xhat : E := 0
  let what : E := WithLp.toLp 2 ![1, 0]
  let αhat : Fin 1 → ℝ := fun _ ↦ 1
  have hf1 : SatisfiesAssumption1 f := by
    intro w; refine ⟨⟨convex_univ, ?_⟩, ?_⟩
    · intro x _ y _ a b ha hb hab
      dsimp only [f]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm y x]
      have hnn : 0 ≤ a * b * ⟪x - y, x - y⟫_ℝ :=
        mul_nonneg (mul_nonneg ha hb) (real_inner_self_nonneg)
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y x] at hnn
      have hid : a * ⟪x, x⟫_ℝ + b * ⟪y, y⟫_ℝ -
          (a * (a * ⟪x, x⟫_ℝ) + a * (b * ⟪x, y⟫_ℝ) +
            (b * (a * ⟪x, y⟫_ℝ) + b * (b * ⟪y, y⟫_ℝ))) =
          (1 - (a + b)) * (a * ⟪x, x⟫_ℝ + b * ⟪y, y⟫_ℝ) +
            a * b * (⟪x, x⟫_ℝ - ⟪x, y⟫_ℝ - (⟪x, y⟫_ℝ - ⟪y, y⟫_ℝ)) := by ring
      rw [hab, sub_self, zero_mul, zero_add] at hid
      simp only [smul_eq_mul]; linarith
    · exact (contDiff_const.inner ℝ contDiff_id).sub
        (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id))
  have hf_c2 : ContDiffAt ℝ 2 (fun p : E × E ↦ f p.1 p.2) (xhat, what) :=
    ((contDiff_snd.inner ℝ contDiff_fst).sub
      (contDiff_const.mul (contDiff_fst.inner ℝ contDiff_fst))).contDiffAt
  have hg_c2 : ∀ i : Fin 1, ContDiffAt ℝ 2 (counterexampleCon i) xhat := fun _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
  have hgrad_con : ∀ (i : Fin 1) (y : E), constraintNormal counterexampleCon i y = what := by
    intro i y
    have hd : HasGradientAt (counterexampleCon i) what y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.congr_fderiv ?_
      ext v; simp [what, PiLp.inner_apply, Fin.sum_univ_two]
    exact hd.gradient
  have hgrad_f : ∀ (w y : E), ∇ (fun z ↦ f z w) y = w - y := by
    intro w y
    have hd : HasGradientAt (fun z ↦ f z w) (w - y) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h1 : HasFDerivAt (fun z : E ↦ ⟪w, z⟫_ℝ) (toDual ℝ E w) y :=
        (innerSL ℝ w).hasFDerivAt
      have h2 : HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ⟪z, z⟫_ℝ) (toDual ℝ E y) y := by
        refine (((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).const_mul (1 / 2 : ℝ)).congr_fderiv
          ?_
        ext v; simp [real_inner_comm v y]; ring
      rw [map_sub]; exact h1.sub h2
    exact hd.gradient
  have hact0 : (0 : Fin 1) ∈ activeIndices counterexampleCon xhat := by simp [xhat]
  have horth_nontriv : ∃ v ∈ (gradientConeSpan counterexampleCon xhat)ᗮ, v ≠ 0 := by
    refine ⟨WithLp.toLp 2 ![0, 1], ?_, ?_⟩
    · rw [Submodule.mem_orthogonal]; intro u hu
      induction hu using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨i, _, rfl⟩
        dsimp only; rw [hgrad_con i xhat]
        simp [what, PiLp.inner_apply, Fin.sum_univ_two]
      | zero => exact inner_zero_left _
      | add u₁ u₂ _ _ hu₁ hu₂ => rw [inner_add_left, hu₁, hu₂, add_zero]
      | smul r u _ hu => rw [real_inner_smul_left, hu, mul_zero]
    · intro h0
      have h1 : (WithLp.toLp 2 ![0, 1] : E) 1 = (0 : E) 1 := congr_arg (fun z : E ↦ z 1) h0
      norm_num at h1
  have hstrict : HasStrictComplementarySlackness f counterexampleCon xhat what αhat := by
    refine ⟨⟨fun _ ↦ by simp [xhat], fun _ ↦ zero_le_one, fun _ ↦ by simp [xhat], ?_⟩,
      fun _ _ ↦ zero_lt_one⟩
    rw [hgrad_f what xhat, Fin.sum_univ_one, hgrad_con 0 xhat]
    simp [αhat, xhat]
  have hsosc : HasLagrangeSOSC f counterexampleCon xhat what αhat := by
    intro v _ hv_ne
    have hlag_eq : (fun y : E ↦ ∇ (fun z ↦ f z what) y -
        ∑ i : Fin 1, αhat i • constraintNormal counterexampleCon i y) = fun y ↦ -y := by
      ext y; rw [hgrad_f what y, Fin.sum_univ_one, hgrad_con 0 y]
      simp [αhat]
    rw [hlag_eq]
    have hd : HasFDerivAt (fun y : E ↦ -y) (-ContinuousLinearMap.id ℝ E) xhat :=
      (hasFDerivAt_id xhat).neg
    rw [hd.fderiv]
    change ⟪v, -v⟫_ℝ < 0
    rw [inner_neg_right, neg_lt_zero]
    exact real_inner_self_pos.2 hv_ne
  exact ⟨f, counterexampleCon, xhat, what, αhat, hf1, satisfiesAssumption2_counterexampleCon,
    hf_c2, hg_c2, hact0, horth_nontriv, hstrict, hsosc⟩

end Papers.arxiv_2307_16304
