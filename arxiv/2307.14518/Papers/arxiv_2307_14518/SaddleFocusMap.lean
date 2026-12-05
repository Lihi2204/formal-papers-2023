module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carter Hinsley, James Scully,
Andrey L. Shilnikov, "Bifurcation structure of interval maps with orbits homoclinic to a
saddle-focus", arXiv:2307.14518 (v1), https://arxiv.org/abs/2307.14518v1. Original paper
copyright (c) 2023 Carter Hinsley, James Scully, Andrey L. Shilnikov, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Saddle-Focus Vector Field and One-Dimensional Return Maps

Formalization of the $\mathbb{Z}_2$-symmetric three-dimensional Arneodo–Coullet–Tresser
saddle-focus vector field, the spectral saddle index and Belyakov bifurcation parameter, and the
one-sided and $\mathbb{Z}_2$-symmetric one-dimensional saddle-focus return maps studied in
Carter Hinsley, James Scully, and Andrey L. Shilnikov, *Bifurcation structure of interval maps
with orbits homoclinic to a saddle-focus* (`arXiv:2307.14518v1`).

We establish coordinate evaluations, odd $\mathbb{Z}_2$ symmetry, and equilibrium classification
for the three-dimensional vector field; symmetries, splitting-sign / phase-shift conjugation,
envelope bounds, branchwise continuity, and the jump discontinuity at the origin for the
one-dimensional saddle-focus map; the exact derivative on $\mathbb{R} \setminus \{0\}$ together
with a concrete comparison against the displayed derivative formula on negative branches; and the
primary homoclinic ($\mu = 0$) dichotomy between superstable contraction ($\rho > 1$) and the
existence of infinitely many unstable fixed points accumulating at the origin in the Shilnikov
regime ($0 < \rho < 1$, $\omega > 0$).

## Main declarations

- `Papers.arxiv_2307_14518.actVectorField`, `Papers.arxiv_2307_14518.actVectorField_neg`,
  `Papers.arxiv_2307_14518.actVectorField_zero`,
  `Papers.arxiv_2307_14518.actVectorField_eq_zero_iff`: three-dimensional
  $\mathbb{Z}_2$-symmetric saddle-focus ODE vector field $(y, z, -bz + cy + ax - x^3)$, odd
  symmetry, and equilibrium locus $\{0, (\pm\sqrt{a}, 0, 0)\}$ for $a > 0$.
- `Papers.arxiv_2307_14518.saddleIndex`, `Papers.arxiv_2307_14518.belyakovParam`: saddle index
  $\rho = \lambda_3 / \alpha$ and Belyakov parameter $\mu_1 = 1 - \rho$ with sign and threshold
  characterizations around $\rho = 1$.
- `Papers.arxiv_2307_14518.oneSidedSaddleFocusMap`,
  `Papers.arxiv_2307_14518.continuousOn_oneSidedSaddleFocusMap`: one-sided saddle-focus return
  map $x \mapsto \mu + x^\rho \cos(\omega \ln x + \phi)$ and right-continuity on $[0, \infty)$ for
  $\rho > 0$.
- `Papers.arxiv_2307_14518.saddleFocusMap`, `Papers.arxiv_2307_14518.saddleFocusMap_neg`,
  `Papers.arxiv_2307_14518.iterate_saddleFocusMap_neg`,
  `Papers.arxiv_2307_14518.saddleFocusMap_neg_mu`,
  `Papers.arxiv_2307_14518.iterate_saddleFocusMap_neg_mu`,
  `Papers.arxiv_2307_14518.abs_saddleFocusMap_sub_sign_mul_le`,
  `Papers.arxiv_2307_14518.abs_saddleFocusMap_le`: $\mathbb{Z}_2$-symmetric saddle-focus map
  $x \mapsto \mathrm{sign}(x)(\mu + |x|^\rho \cos(\omega \ln |x| + \phi))$, odd iterate symmetry,
  $\mu \mapsto -\mu$ phase-shift conjugation, and envelope bounds.
- `Papers.arxiv_2307_14518.continuousAt_saddleFocusMap_of_ne_zero`,
  `Papers.arxiv_2307_14518.tendsto_saddleFocusMap_nhdsGT_zero`,
  `Papers.arxiv_2307_14518.tendsto_saddleFocusMap_nhdsLT_zero`,
  `Papers.arxiv_2307_14518.continuousAt_saddleFocusMap_zero_iff`: continuity off $0$, one-sided
  limits $\pm \mu$ at $0$, and continuity at $0$ if and only if $\mu = 0$ (for $\rho > 0$).
- `Papers.arxiv_2307_14518.hasDerivAt_saddleFocusMap`,
  `Papers.arxiv_2307_14518.deriv_saddleFocusMap`,
  `Papers.arxiv_2307_14518.abs_deriv_saddleFocusMap_le`,
  `Papers.arxiv_2307_14518.paperDerivFormula`,
  `Papers.arxiv_2307_14518.deriv_saddleFocusMap_eq_paperDerivFormula_of_pos`,
  `Papers.arxiv_2307_14518.deriv_saddleFocusMap_ne_paperDerivFormula_neg_one`: exact derivative
  on $\mathbb{R} \setminus \{0\}$, amplitude bound, positive-branch agreement with the displayed
  formula at $\phi = 0$, and negative-branch sign witness at $x = -1$.
- `Papers.arxiv_2307_14518.hasDerivAt_saddleFocusMap_zero`,
  `Papers.arxiv_2307_14518.deriv_saddleFocusMap_zero`,
  `Papers.arxiv_2307_14518.isFixedPt_saddleFocusMap_zero_mu_iff`,
  `Papers.arxiv_2307_14518.tendsto_iterate_saddleFocusMap_zero_mu`,
  `Papers.arxiv_2307_14518.infinite_unstable_pos_fixedPts_of_lt_one`,
  `Papers.arxiv_2307_14518.infinite_unstable_neg_fixedPts_of_lt_one`: primary homoclinic
  ($\mu = 0$) dichotomy between superstable convergence on $(-1, 1)$ for $\rho > 1$ and infinitely
  many repelling fixed points in $(0, \varepsilon)$ and $(-\varepsilon, 0)$ for $0 < \rho < 1$,
  $\omega > 0$.

## Source correspondence

Corresponds to `sharkovsky_submission.tex` (`arXiv:2307.14518v1`):
- Characteristic $\mathbb{Z}_2$-symmetric 3D ODE (`\label{eqn:act1}`, lines 68–72):
  `actVectorField`, `actVectorField_neg`, `actVectorField_zero`, `actVectorField_eq_zero_iff`.
- Saddle index $\rho = \lambda_3 / \alpha$ and Belyakov parameter $\mu_1 = 1 - \rho$
  (lines 103, 110, 156): `saddleIndex`, `saddleIndex_pos`, `saddleIndex_lt_one_iff`,
  `one_lt_saddleIndex_iff`, `belyakovParam`, `belyakovParam_pos_iff`, `belyakovParam_neg_iff`,
  `belyakovParam_eq_zero_iff`.
- One-sided and $\mathbb{Z}_2$-symmetric 1D return maps (`\label{eqn:1dmap}`, lines 114–120,
  196–198, 341, 357):
  `oneSidedSaddleFocusMap`, `continuousOn_oneSidedSaddleFocusMap`, `saddleFocusMap`,
  `saddleFocusMap_neg`, `iterate_saddleFocusMap_neg`, `saddleFocusMap_neg_mu`,
  `iterate_saddleFocusMap_neg_mu`, `abs_saddleFocusMap_sub_sign_mul_le`, `abs_saddleFocusMap_le`,
  `continuousAt_saddleFocusMap_of_ne_zero`, `tendsto_saddleFocusMap_nhdsGT_zero`,
  `tendsto_saddleFocusMap_nhdsLT_zero`, `continuousAt_saddleFocusMap_zero_iff`.
- Derivative of the 1D return map and amplitude bound (`\label{eqn:1dmapderivative}`,
  lines 310–313, 352): `hasDerivAt_saddleFocusMap`, `deriv_saddleFocusMap`,
  `abs_deriv_saddleFocusMap_le`, `paperDerivFormula`,
  `deriv_saddleFocusMap_eq_paperDerivFormula_of_pos`.
- Primary homoclinic ($\mu = 0$) superstable contraction vs Shilnikov countable unstable fixed
  points (lines 134–138, 315, 339–340): `hasDerivAt_saddleFocusMap_zero`,
  `deriv_saddleFocusMap_zero`, `isFixedPt_saddleFocusMap_zero_mu_iff`,
  `tendsto_iterate_saddleFocusMap_zero_mu`, `infinite_unstable_pos_fixedPts_of_lt_one`,
  `infinite_unstable_neg_fixedPts_of_lt_one`.

## Formalization Notes

- **Negative-branch sign in `\label{eqn:1dmapderivative}` (lines 310–313 of `arXiv:2307.14518v1`)**:
  Because `saddleFocusMap` is an odd function of $x_n$, its derivative on
  $\mathbb{R} \setminus \{0\}$ is an even function of $x_n$: for $\rho > 0$ and $x_n \neq 0$,
  differentiating $x_{n+1} = \mathrm{sign}(x_n)(\mu + |x_n|^\rho \cos(\omega \ln |x_n| + \phi))$
  produces two cancelling factors of $\mathrm{sign}(x_n)$ (one from the outer factor and one from
  $\frac{\mathrm{d}}{\mathrm{d}x_n}|x_n| = \mathrm{sign}(x_n)$), giving
  $|x_n|^{\rho - 1}\sqrt{\rho^2 + \omega^2}\cos(\omega \ln |x_n| + \phi + \arctan(\omega/\rho))$
  (`hasDerivAt_saddleFocusMap`, `deriv_saddleFocusMap`). The expression
  $\frac{|x_n|^\rho}{x_n}\sqrt{\rho^2 + \omega^2}\cos(\omega \ln |x_n| + \tan^{-1}(\omega/\rho))$
  displayed in `\label{eqn:1dmapderivative}` (`paperDerivFormula`, written with $\phi = 0$)
  retains a factor of $\mathrm{sign}(x_n) = |x_n| / x_n$: it agrees with the derivative for all
  $x_n > 0$ when $\phi = 0$ (`deriv_saddleFocusMap_eq_paperDerivFormula_of_pos`), whereas
  for $x_n < 0$ it has the opposite sign whenever the cosine factor is nonzero. At the admissible
  parameter choice $\mu = 0, \rho = 2, \omega = 1, \phi = 0$ and $x_n = -1$, the derivative equals
  $2$ (`deriv_saddleFocusMap_zero_two_one_neg_one`) while `paperDerivFormula`
  evaluates to $-2$ (`paperDerivFormula_two_one_neg_one`,
  `deriv_saddleFocusMap_ne_paperDerivFormula_neg_one`). Note that taking absolute values
  leaves the amplitude bound $|f'(x_n)| \le |x_n|^{\rho - 1}\sqrt{\rho^2 + \omega^2}$ (line 352)
  unaffected (`abs_deriv_saddleFocusMap_le`).
-/

@[expose] public section

namespace Papers.arxiv_2307_14518

open Filter Function Set
open scoped Topology

/-! ### 1. Characteristic $\mathbb{Z}_2$-symmetric 3D saddle-focus ODE vector field -/

section ActVectorField

/-- The $\mathbb{Z}_2$-symmetric three-dimensional Arneodo–Coullet–Tresser vector field
$(v_0, v_1, v_2) \mapsto (v_1, v_2, -b v_2 + c v_1 + a v_0 - v_0^3)$ on Euclidean $3$-space. -/
noncomputable def actVectorField (a b c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![v 1, v 2, -b * v 2 + c * v 1 + a * v 0 - v 0 ^ 3]

/-- Definitional expansion of `actVectorField`. -/
theorem actVectorField_def (a b c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    actVectorField a b c v =
      WithLp.toLp 2 ![v 1, v 2, -b * v 2 + c * v 1 + a * v 0 - v 0 ^ 3] :=
  rfl

/-- First coordinate of `actVectorField`. -/
@[simp, grind =]
theorem actVectorField_apply_zero (a b c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    actVectorField a b c v 0 = v 1 :=
  rfl

/-- Second coordinate of `actVectorField`. -/
@[simp, grind =]
theorem actVectorField_apply_one (a b c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    actVectorField a b c v 1 = v 2 :=
  rfl

/-- Third coordinate of `actVectorField`. -/
@[simp, grind =]
theorem actVectorField_apply_two (a b c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    actVectorField a b c v 2 = -b * v 2 + c * v 1 + a * v 0 - v 0 ^ 3 :=
  rfl

/-- Reflective $\mathbb{Z}_2$ (odd) symmetry of `actVectorField` under $v \mapsto -v$. -/
@[simp]
theorem actVectorField_neg (a b c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    actVectorField a b c (-v) = -actVectorField a b c v := by
  ext i
  fin_cases i <;> simp
  ring

/-- The origin is an equilibrium point of `actVectorField`. -/
@[simp]
theorem actVectorField_zero (a b c : ℝ) : actVectorField a b c 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- For $a > 0$, the equilibria of `actVectorField a b c` are precisely the origin and
the symmetric pair $(\pm\sqrt{a}, 0, 0)$. -/
theorem actVectorField_eq_zero_iff {a : ℝ} (ha : 0 < a) (b c : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    actVectorField a b c v = 0 ↔
      v = 0 ∨ v = WithLp.toLp 2 ![√a, 0, 0] ∨ v = WithLp.toLp 2 ![-√a, 0, 0] := by
  have hsq : √a ^ 2 = a := Real.sq_sqrt ha.le
  constructor
  · intro hv
    have hv1 : v 1 = 0 := by simpa using congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hv
    have hv2 : v 2 = 0 := by simpa using congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hv
    have hv0 : a * v 0 - v 0 ^ 3 = 0 := by
      have h2 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hv
      simp only [actVectorField_apply_two, hv1, hv2, mul_zero, add_zero, zero_add,
        PiLp.zero_apply] at h2
      exact h2
    have hfac : v 0 * ((v 0 - √a) * (v 0 + √a)) = 0 := by
      calc v 0 * ((v 0 - √a) * (v 0 + √a))
          = v 0 ^ 3 - √a ^ 2 * v 0 := by ring
        _ = -(a * v 0 - v 0 ^ 3) := by rw [hsq]; ring
        _ = 0 := by rw [hv0, neg_zero]
    rcases mul_eq_zero.mp hfac with h0 | hpm
    · left
      ext i
      fin_cases i <;> simp [h0, hv1, hv2]
    · rcases mul_eq_zero.mp hpm with hp | hm
      · right; left
        have hx : v 0 = √a := sub_eq_zero.mp hp
        ext i
        fin_cases i <;> simp [hx, hv1, hv2]
      · right; right
        have hx : v 0 = -√a := eq_neg_of_add_eq_zero_left hm
        ext i
        fin_cases i <;> simp [hx, hv1, hv2]
  · rintro (rfl | rfl | rfl)
    · exact actVectorField_zero a b c
    · ext i
      fin_cases i
      · simp
      · simp
      · change actVectorField a b c (WithLp.toLp 2 ![√a, 0, 0]) 2 = 0
        rw [actVectorField_apply_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        calc -b * 0 + c * 0 + a * √a - √a ^ 3 = √a * (a - √a ^ 2) := by ring
          _ = 0 := by rw [hsq, sub_self, mul_zero]
    · ext i
      fin_cases i
      · simp
      · simp
      · change actVectorField a b c (WithLp.toLp 2 ![-√a, 0, 0]) 2 = 0
        rw [actVectorField_apply_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        calc -b * 0 + c * 0 + a * -√a - (-√a) ^ 3 = -√a * (a - √a ^ 2) := by ring
          _ = 0 := by rw [hsq, sub_self, mul_zero]

end ActVectorField

/-! ### 2. Saddle-focus spectral quantities -/

section SpectralParameters

/-- The saddle index $\rho = \lambda_3 / \alpha$ of a $(2, 1)$-type saddle-focus with stable
complex-conjugate eigenvalues $-\alpha \pm i\omega$ ($\alpha > 0$) and unstable real eigenvalue
$\lambda_3 > 0$. -/
noncomputable def saddleIndex (α lam3 : ℝ) : ℝ :=
  lam3 / α

/-- Definitional expansion of `saddleIndex`. -/
theorem saddleIndex_def : saddleIndex = fun α lam3 ↦ lam3 / α :=
  rfl

/-- Pointwise evaluation of `saddleIndex`. -/
@[simp, grind =]
theorem saddleIndex_apply (α lam3 : ℝ) : saddleIndex α lam3 = lam3 / α :=
  rfl

/-- For positive contraction rate $\alpha > 0$ and expansion rate $\lambda_3 > 0$, the saddle
index $\lambda_3 / \alpha$ is strictly positive. -/
theorem saddleIndex_pos {α lam3 : ℝ} (hα : 0 < α) (hlam : 0 < lam3) :
    0 < saddleIndex α lam3 :=
  div_pos hlam hα

/-- For $\alpha > 0$, the Shilnikov condition $\rho < 1$ holds if and only if
$\lambda_3 < \alpha$. -/
theorem saddleIndex_lt_one_iff {α lam3 : ℝ} (hα : 0 < α) :
    saddleIndex α lam3 < 1 ↔ lam3 < α :=
  div_lt_one hα

/-- For $\alpha > 0$, the contractive condition $1 < \rho$ holds if and only if
$\alpha < \lambda_3$. -/
theorem one_lt_saddleIndex_iff {α lam3 : ℝ} (hα : 0 < α) :
    1 < saddleIndex α lam3 ↔ α < lam3 :=
  one_lt_div hα

/-- The Belyakov unfolding parameter $\mu_1 = 1 - \rho$ measuring signed departure of the saddle
index $\rho$ from the codimension-two threshold $\rho = 1$. -/
noncomputable def belyakovParam (ρ : ℝ) : ℝ :=
  1 - ρ

/-- Definitional expansion of `belyakovParam`. -/
theorem belyakovParam_def : belyakovParam = fun ρ ↦ 1 - ρ :=
  rfl

/-- Pointwise evaluation of `belyakovParam`. -/
@[simp, grind =]
theorem belyakovParam_apply (ρ : ℝ) : belyakovParam ρ = 1 - ρ :=
  rfl

/-- The Belyakov parameter is positive if and only if $\rho < 1$ (Shilnikov regime). -/
theorem belyakovParam_pos_iff {ρ : ℝ} : 0 < belyakovParam ρ ↔ ρ < 1 :=
  sub_pos

/-- The Belyakov parameter is negative if and only if $1 < \rho$ (contractive regime). -/
theorem belyakovParam_neg_iff {ρ : ℝ} : belyakovParam ρ < 0 ↔ 1 < ρ :=
  sub_neg

/-- The Belyakov parameter vanishes if and only if $\rho = 1$. -/
theorem belyakovParam_eq_zero_iff {ρ : ℝ} : belyakovParam ρ = 0 ↔ ρ = 1 :=
  sub_eq_zero.trans eq_comm

end SpectralParameters

/-! ### 3. One-sided and $\mathbb{Z}_2$-symmetric 1D saddle-focus return maps -/

section ReturnMaps

/-- The truncated one-sided one-dimensional saddle-focus return map
$x \mapsto \mu + x^\rho \cos(\omega \ln x + \phi)$ on $[0, \infty)$. -/
noncomputable def oneSidedSaddleFocusMap (μ ρ ω φ x : ℝ) : ℝ :=
  μ + x ^ ρ * Real.cos (ω * Real.log x + φ)

/-- Definitional expansion of `oneSidedSaddleFocusMap`. -/
theorem oneSidedSaddleFocusMap_def (μ ρ ω φ : ℝ) :
    oneSidedSaddleFocusMap μ ρ ω φ = fun x ↦ μ + x ^ ρ * Real.cos (ω * Real.log x + φ) :=
  rfl

/-- Pointwise evaluation of `oneSidedSaddleFocusMap`. -/
@[simp, grind =]
theorem oneSidedSaddleFocusMap_apply (μ ρ ω φ x : ℝ) :
    oneSidedSaddleFocusMap μ ρ ω φ x = μ + x ^ ρ * Real.cos (ω * Real.log x + φ) :=
  rfl

/-- For $\rho > 0$, the one-sided saddle-focus map sends $0$ to the splitting parameter $\mu$. -/
theorem oneSidedSaddleFocusMap_zero_of_pos {μ ρ ω φ : ℝ} (hρ : 0 < ρ) :
    oneSidedSaddleFocusMap μ ρ ω φ 0 = μ := by
  simp [Real.zero_rpow hρ.ne']

/-- Helper: $|x|^\rho \cos(\omega \ln |x| + \phi) \to 0$ as $x \to 0$ when $\rho > 0$. -/
private lemma tendsto_abs_rpow_mul_cos_zero {ρ : ℝ} (hρ : 0 < ρ) (ω φ : ℝ) :
    Tendsto (fun x : ℝ ↦ |x| ^ ρ * Real.cos (ω * Real.log |x| + φ)) (𝓝 0) (𝓝 0) := by
  have hrpow : Tendsto (fun x : ℝ ↦ |x| ^ ρ) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ ↦ |x| ^ ρ) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hρ.le
    simpa [Real.zero_rpow hρ.ne'] using hc.tendsto 0
  refine squeeze_zero_norm (fun x ↦ ?_) hrpow
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) ρ)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg x) ρ) (Real.abs_cos_le_one _)

/-- For $\rho > 0$, `oneSidedSaddleFocusMap μ ρ ω φ` is continuous on $[0, \infty)$. -/
theorem continuousOn_oneSidedSaddleFocusMap {μ ρ ω φ : ℝ} (hρ : 0 < ρ) :
    ContinuousOn (oneSidedSaddleFocusMap μ ρ ω φ) (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hxpos
  · rw [ContinuousWithinAt, oneSidedSaddleFocusMap_zero_of_pos hρ]
    have h0 : Tendsto (fun y : ℝ ↦ μ + |y| ^ ρ * Real.cos (ω * Real.log |y| + φ))
        (𝓝[≥] 0) (𝓝 μ) := by
      simpa using (tendsto_const_nhds.add (tendsto_abs_rpow_mul_cos_zero hρ ω φ)).mono_left
        nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [abs_of_nonneg (mem_Ici.mp hy)]
  · refine ContinuousAt.continuousWithinAt ?_
    have hrpow : ContinuousAt (fun y : ℝ ↦ y ^ ρ) x :=
      Real.continuousAt_rpow_const x ρ (Or.inl hxpos.ne')
    have hcos : ContinuousAt (fun y : ℝ ↦ Real.cos (ω * Real.log y + φ)) x :=
      Real.continuous_cos.continuousAt.comp
        (((continuousAt_const.mul (Real.continuousAt_log hxpos.ne')).add continuousAt_const))
    exact continuousAt_const.add (hrpow.mul hcos)

/-- The $\mathbb{Z}_2$-symmetric one-dimensional saddle-focus return map
$x \mapsto \mathrm{sign}(x)(\mu + |x|^\rho \cos(\omega \ln |x| + \phi))$. -/
noncomputable def saddleFocusMap (μ ρ ω φ x : ℝ) : ℝ :=
  Real.sign x * (μ + |x| ^ ρ * Real.cos (ω * Real.log |x| + φ))

/-- Definitional expansion of `saddleFocusMap`. -/
theorem saddleFocusMap_def (μ ρ ω φ : ℝ) :
    saddleFocusMap μ ρ ω φ =
      fun x ↦ Real.sign x * (μ + |x| ^ ρ * Real.cos (ω * Real.log |x| + φ)) :=
  rfl

/-- Pointwise evaluation of `saddleFocusMap`. -/
@[simp low, grind =]
theorem saddleFocusMap_apply (μ ρ ω φ x : ℝ) :
    saddleFocusMap μ ρ ω φ x =
      Real.sign x * (μ + |x| ^ ρ * Real.cos (ω * Real.log |x| + φ)) :=
  rfl

/-- The origin $x = 0$ is mapped to $0$ by `saddleFocusMap` for all parameter values. -/
@[simp, grind =]
theorem saddleFocusMap_zero (μ ρ ω φ : ℝ) : saddleFocusMap μ ρ ω φ 0 = 0 := by
  simp

/-- The origin $x = 0$ is a fixed point of `saddleFocusMap` for all parameter values. -/
theorem isFixedPt_saddleFocusMap_zero (μ ρ ω φ : ℝ) :
    IsFixedPt (saddleFocusMap μ ρ ω φ) 0 :=
  saddleFocusMap_zero μ ρ ω φ

/-- On the positive half-line $x > 0$, `saddleFocusMap` agrees with
`oneSidedSaddleFocusMap`. -/
theorem saddleFocusMap_of_pos {μ ρ ω φ x : ℝ} (hx : 0 < x) :
    saddleFocusMap μ ρ ω φ x = oneSidedSaddleFocusMap μ ρ ω φ x := by
  simp [Real.sign_of_pos hx, abs_of_pos hx]

/-- On the negative half-line $x < 0$, `saddleFocusMap` evaluates to
$-(\mu + (-x)^\rho \cos(\omega \ln(-x) + \phi))$. -/
theorem saddleFocusMap_of_neg {μ ρ ω φ x : ℝ} (hx : x < 0) :
    saddleFocusMap μ ρ ω φ x = -(μ + (-x) ^ ρ * Real.cos (ω * Real.log (-x) + φ)) := by
  simp [Real.sign_of_neg hx, abs_of_neg hx]

/-- Odd $\mathbb{Z}_2$ symmetry of `saddleFocusMap`: $f(-x) = -f(x)$. -/
@[simp]
theorem saddleFocusMap_neg (μ ρ ω φ x : ℝ) :
    saddleFocusMap μ ρ ω φ (-x) = -saddleFocusMap μ ρ ω φ x := by
  simp [Real.sign_neg, neg_mul]

/-- Every forward iterate of `saddleFocusMap` commutes with negation $x \mapsto -x$. -/
theorem iterate_saddleFocusMap_neg (μ ρ ω φ : ℝ) (n : ℕ) (x : ℝ) :
    (saddleFocusMap μ ρ ω φ)^[n] (-x) = -(saddleFocusMap μ ρ ω φ)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, saddleFocusMap_neg]

/-- Reversing the sign of the splitting parameter $\mu$ conjugates `saddleFocusMap` up to
sign with a $\pi$ shift of the focal phase $\phi$. -/
theorem saddleFocusMap_neg_mu (μ ρ ω φ x : ℝ) :
    saddleFocusMap (-μ) ρ ω φ x = -saddleFocusMap μ ρ ω (φ + Real.pi) x := by
  simp only [saddleFocusMap_apply]
  have hcos : Real.cos (ω * Real.log |x| + (φ + Real.pi)) = -Real.cos (ω * Real.log |x| + φ) := by
    rw [← add_assoc, Real.cos_add_pi]
  rw [hcos]
  ring

private lemma saddleFocusMap_neg_one_pow_mul (μ ρ ω φ : ℝ) (n : ℕ) (y : ℝ) :
    saddleFocusMap μ ρ ω φ ((-1 : ℝ) ^ n * y) = (-1 : ℝ) ^ n * saddleFocusMap μ ρ ω φ y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : (-1 : ℝ) ^ (n + 1) * y = -((-1 : ℝ) ^ n * y) := by
      rw [pow_succ']; ring
    rw [hmul, saddleFocusMap_neg, ih, pow_succ']
    ring

/-- Iterating `saddleFocusMap` at $-\mu$ equals $(-1)^n$ times the $n$-th iterate at
$(\mu, \phi + \pi)$. -/
theorem iterate_saddleFocusMap_neg_mu (μ ρ ω φ : ℝ) (n : ℕ) (x : ℝ) :
    (saddleFocusMap (-μ) ρ ω φ)^[n] x =
      (-1 : ℝ) ^ n * (saddleFocusMap μ ρ ω (φ + Real.pi))^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, saddleFocusMap_neg_mu,
      saddleFocusMap_neg_one_pow_mul, pow_succ']
    ring

/-- Envelope bound around the piecewise-constant offset $\mathrm{sign}(x)\mu$ for $\rho > 0$. -/
theorem abs_saddleFocusMap_sub_sign_mul_le {ρ : ℝ} (hρ : 0 < ρ) (μ ω φ x : ℝ) :
    |saddleFocusMap μ ρ ω φ x - Real.sign x * μ| ≤ |x| ^ ρ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow hρ.ne']
  · have hsign : |Real.sign x| = 1 := by
      rcases Real.sign_apply_eq_of_ne_zero x hx with hs | hs <;> simp [hs]
    have hexpr : saddleFocusMap μ ρ ω φ x - Real.sign x * μ =
        Real.sign x * (|x| ^ ρ * Real.cos (ω * Real.log |x| + φ)) := by
      simp only [saddleFocusMap_apply]; ring
    rw [hexpr, abs_mul, hsign, one_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) ρ)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg x) ρ) (Real.abs_cos_le_one _)

/-- Global upper envelope bound $|f(x)| \le |\mu| + |x|^\rho$ for $\rho \ge 0$. -/
theorem abs_saddleFocusMap_le {ρ : ℝ} (hρ : 0 ≤ ρ) (μ ω φ x : ℝ) :
    |saddleFocusMap μ ρ ω φ x| ≤ |μ| + |x| ^ ρ := by
  rcases hρ.eq_or_lt with rfl | hρpos
  · rcases eq_or_ne x 0 with rfl | hx
    · simp only [saddleFocusMap_zero, abs_zero, Real.rpow_zero]
      positivity
    · have hsign : |Real.sign x| = 1 := by
        rcases Real.sign_apply_eq_of_ne_zero x hx with hs | hs <;> simp [hs]
      rw [saddleFocusMap_apply, abs_mul, hsign, one_mul, Real.rpow_zero]
      exact (abs_add_le _ _).trans (by gcongr; simpa using Real.abs_cos_le_one _)
  · have hsub := abs_saddleFocusMap_sub_sign_mul_le hρpos μ ω φ x
    have hsm : |Real.sign x * μ| ≤ |μ| := by
      rw [abs_mul]
      rcases Real.sign_apply_eq x with hs | hs | hs <;> simp [hs]
    calc |saddleFocusMap μ ρ ω φ x|
        = |(saddleFocusMap μ ρ ω φ x - Real.sign x * μ) + Real.sign x * μ| := by ring_nf
      _ ≤ |saddleFocusMap μ ρ ω φ x - Real.sign x * μ| + |Real.sign x * μ| := abs_add_le _ _
      _ ≤ |x| ^ ρ + |μ| := add_le_add hsub hsm
      _ = |μ| + |x| ^ ρ := add_comm _ _

end ReturnMaps

/-! ### 4. Branchwise continuity and jump discontinuity at the origin -/

section Continuity

/-- `saddleFocusMap` is continuous at every nonzero point $x \neq 0$. -/
theorem continuousAt_saddleFocusMap_of_ne_zero {μ ρ ω φ x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (saddleFocusMap μ ρ ω φ) x := by
  have hsign : ContinuousAt Real.sign x := by
    rcases hx.lt_or_gt with hneg | hpos
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (-1 : ℝ)) x).congr ?_
      filter_upwards [Iio_mem_nhds hneg] with y hy
      exact (Real.sign_of_neg hy).symm
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) x).congr ?_
      filter_upwards [Ioi_mem_nhds hpos] with y hy
      exact (Real.sign_of_pos hy).symm
  have habs : |x| ≠ 0 := abs_ne_zero.mpr hx
  have hrpow : ContinuousAt (fun y : ℝ ↦ |y| ^ ρ) x :=
    (Real.continuousAt_rpow_const |x| ρ (Or.inl habs)).comp continuous_abs.continuousAt
  have hcos : ContinuousAt (fun y : ℝ ↦ Real.cos (ω * Real.log |y| + φ)) x :=
    Real.continuous_cos.continuousAt.comp
      ((continuousAt_const.mul ((Real.continuousAt_log habs).comp continuous_abs.continuousAt)).add
        continuousAt_const)
  exact hsign.mul (continuousAt_const.add (hrpow.mul hcos))

/-- For $\rho > 0$, `saddleFocusMap` approaches $\mu$ from the right at $0$. -/
theorem tendsto_saddleFocusMap_nhdsGT_zero {μ ρ ω φ : ℝ} (hρ : 0 < ρ) :
    Tendsto (saddleFocusMap μ ρ ω φ) (𝓝[>] 0) (𝓝 μ) := by
  have hc := (continuousOn_oneSidedSaddleFocusMap (μ := μ) (ω := ω) (φ := φ) hρ 0
    (le_rfl : (0 : ℝ) ∈ Ici 0)).mono Ioi_subset_Ici_self
  rw [ContinuousWithinAt, oneSidedSaddleFocusMap_zero_of_pos hρ] at hc
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (saddleFocusMap_of_pos hx).symm

/-- For $\rho > 0$, `saddleFocusMap` approaches $-\mu$ from the left at $0$. -/
theorem tendsto_saddleFocusMap_nhdsLT_zero {μ ρ ω φ : ℝ} (hρ : 0 < ρ) :
    Tendsto (saddleFocusMap μ ρ ω φ) (𝓝[<] 0) (𝓝 (-μ)) := by
  have hneg_map : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_neg (G := ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact neg_pos.mpr hx
  have hcomp := (tendsto_saddleFocusMap_nhdsGT_zero (μ := μ) (ω := ω) (φ := φ) hρ).comp
    hneg_map
  refine hcomp.neg.congr fun x ↦ ?_
  simp only [Function.comp_apply]
  rw [saddleFocusMap_neg, neg_neg]

/-- For $\rho > 0$, `saddleFocusMap` is continuous at $0$ if and only if $\mu = 0$. -/
theorem continuousAt_saddleFocusMap_zero_iff {μ ρ ω φ : ℝ} (hρ : 0 < ρ) :
    ContinuousAt (saddleFocusMap μ ρ ω φ) 0 ↔ μ = 0 := by
  constructor
  · intro hc
    have h0 : Tendsto (saddleFocusMap μ ρ ω φ) (𝓝[>] 0) (𝓝 0) := by
      simpa [saddleFocusMap_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (tendsto_saddleFocusMap_nhdsGT_zero hρ) h0
  · rintro rfl
    rw [ContinuousAt, saddleFocusMap_zero]
    have hc : Continuous (fun x : ℝ ↦ |x| ^ ρ) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hρ.le
    refine squeeze_zero_norm (fun x ↦ ?_) (by simpa [Real.zero_rpow hρ.ne'] using hc.tendsto 0)
    simpa [Real.norm_eq_abs] using abs_saddleFocusMap_sub_sign_mul_le hρ 0 ω φ x

end Continuity

/-! ### 5. Exact derivative off the origin and negative-branch comparison -/

section Derivative

/-- Phase-amplitude identity $\sqrt{\rho^2 + \omega^2}\cos(\theta + \arctan(\omega / \rho)) =
\rho \cos\theta - \omega \sin\theta$ for $\rho > 0$. -/
private lemma sqrt_mul_cos_add_arctan {ρ : ℝ} (hρ : 0 < ρ) (ω θ : ℝ) :
    √(ρ ^ 2 + ω ^ 2) * Real.cos (θ + Real.arctan (ω / ρ)) =
      ρ * Real.cos θ - ω * Real.sin θ := by
  have hrad_pos : 0 < 1 + (ω / ρ) ^ 2 := by positivity
  have hsqrt_ne : √(1 + (ω / ρ) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  have hdecomp : √(ρ ^ 2 + ω ^ 2) = ρ * √(1 + (ω / ρ) ^ 2) := by
    have hsq : ρ ^ 2 + ω ^ 2 = ρ ^ 2 * (1 + (ω / ρ) ^ 2) := by
      field_simp [hρ.ne']
    rw [hsq, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le]
  rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan, hdecomp]
  field_simp [hρ.ne', hsqrt_ne]

/-- Positive-branch `HasDerivAt` for `saddleFocusMap` when $\rho > 0$ and $x > 0$. -/
private lemma hasDerivAt_saddleFocusMap_of_pos {μ ρ ω φ x : ℝ} (hρ : 0 < ρ) (hx : 0 < x) :
    HasDerivAt (saddleFocusMap μ ρ ω φ)
      (|x| ^ (ρ - 1) * √(ρ ^ 2 + ω ^ 2) *
        Real.cos (ω * Real.log |x| + φ + Real.arctan (ω / ρ))) x := by
  have hrpow : HasDerivAt (fun y : ℝ ↦ y ^ ρ) (ρ * x ^ (ρ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hphase : HasDerivAt (fun y : ℝ ↦ ω * Real.log y + φ) (ω * x⁻¹) x :=
    ((Real.hasDerivAt_log hx.ne').const_mul ω).add_const φ
  have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (ω * Real.log y + φ))
      (-Real.sin (ω * Real.log x + φ) * (ω * x⁻¹)) x :=
    hphase.cos
  have h1d : HasDerivAt (oneSidedSaddleFocusMap μ ρ ω φ)
      (ρ * x ^ (ρ - 1) * Real.cos (ω * Real.log x + φ) +
        x ^ ρ * (-Real.sin (ω * Real.log x + φ) * (ω * x⁻¹))) x := by
    simpa [oneSidedSaddleFocusMap_def] using (hrpow.mul hcos).const_add μ
  have hev : oneSidedSaddleFocusMap μ ρ ω φ =ᶠ[𝓝 x] saddleFocusMap μ ρ ω φ := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (saddleFocusMap_of_pos hy).symm
  have hderiv_eq :
      ρ * x ^ (ρ - 1) * Real.cos (ω * Real.log x + φ) +
        x ^ ρ * (-Real.sin (ω * Real.log x + φ) * (ω * x⁻¹)) =
      |x| ^ (ρ - 1) * √(ρ ^ 2 + ω ^ 2) *
        Real.cos (ω * Real.log |x| + φ + Real.arctan (ω / ρ)) := by
    have hpow : x ^ ρ * x⁻¹ = x ^ (ρ - 1) := by
      rw [Real.rpow_sub hx, Real.rpow_one, div_eq_mul_inv]
    rw [abs_of_pos hx, mul_assoc (x ^ (ρ - 1)),
      sqrt_mul_cos_add_arctan hρ ω (ω * Real.log x + φ)]
    calc ρ * x ^ (ρ - 1) * Real.cos (ω * Real.log x + φ) +
          x ^ ρ * (-Real.sin (ω * Real.log x + φ) * (ω * x⁻¹))
        = ρ * x ^ (ρ - 1) * Real.cos (ω * Real.log x + φ) -
          ω * (x ^ ρ * x⁻¹) * Real.sin (ω * Real.log x + φ) := by ring
      _ = x ^ (ρ - 1) * (ρ * Real.cos (ω * Real.log x + φ) -
          ω * Real.sin (ω * Real.log x + φ)) := by rw [hpow]; ring
  rw [← hderiv_eq]
  exact h1d.congr_of_eventuallyEq hev.symm

/-- For $\rho > 0$ and $x \neq 0$, `saddleFocusMap μ ρ ω φ` is differentiable at $x$ with
derivative $|x|^{\rho - 1}\sqrt{\rho^2 + \omega^2}\cos(\omega \ln |x| + \phi +
\arctan(\omega/\rho))$. -/
theorem hasDerivAt_saddleFocusMap {μ ρ ω φ : ℝ} (hρ : 0 < ρ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (saddleFocusMap μ ρ ω φ)
      (|x| ^ (ρ - 1) * √(ρ ^ 2 + ω ^ 2) *
        Real.cos (ω * Real.log |x| + φ + Real.arctan (ω / ρ))) x := by
  rcases hx.lt_or_gt with hneg | hpos
  · have hpos' := hasDerivAt_saddleFocusMap_of_pos (μ := μ) (ω := ω) (φ := φ) hρ
      (neg_pos.mpr hneg)
    have hcomp : HasDerivAt (fun y : ℝ ↦ -saddleFocusMap μ ρ ω φ (-y))
        (-(|-x| ^ (ρ - 1) * √(ρ ^ 2 + ω ^ 2) *
          Real.cos (ω * Real.log |-x| + φ + Real.arctan (ω / ρ)) * -1)) x :=
      (hpos'.comp x (hasDerivAt_neg x)).neg
    have hfun : (fun y : ℝ ↦ -saddleFocusMap μ ρ ω φ (-y)) = saddleFocusMap μ ρ ω φ := by
      ext y
      rw [saddleFocusMap_neg, neg_neg]
    rw [hfun, abs_neg] at hcomp
    simpa using hcomp
  · exact hasDerivAt_saddleFocusMap_of_pos hρ hpos

/-- Closed-form `deriv` of `saddleFocusMap` at any nonzero point $x \neq 0$ for
$\rho > 0$. -/
theorem deriv_saddleFocusMap {μ ρ ω φ : ℝ} (hρ : 0 < ρ) {x : ℝ} (hx : x ≠ 0) :
    deriv (saddleFocusMap μ ρ ω φ) x =
      |x| ^ (ρ - 1) * √(ρ ^ 2 + ω ^ 2) *
        Real.cos (ω * Real.log |x| + φ + Real.arctan (ω / ρ)) :=
  (hasDerivAt_saddleFocusMap hρ hx).deriv

/-- Amplitude bound $|f'(x)| \le |x|^{\rho - 1}\sqrt{\rho^2 + \omega^2}$ for $\rho > 0$ and
$x \neq 0$. -/
theorem abs_deriv_saddleFocusMap_le {μ ρ ω φ : ℝ} (hρ : 0 < ρ) {x : ℝ} (hx : x ≠ 0) :
    |deriv (saddleFocusMap μ ρ ω φ) x| ≤ |x| ^ (ρ - 1) * √(ρ ^ 2 + ω ^ 2) := by
  rw [deriv_saddleFocusMap hρ hx, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) (ρ - 1)),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right
    (mul_nonneg (Real.rpow_nonneg (abs_nonneg x) (ρ - 1)) (Real.sqrt_nonneg _))
    (Real.abs_cos_le_one _)

/-- The expression $\frac{|x|^\rho}{x}\sqrt{\rho^2 + \omega^2}\cos(\omega \ln |x| +
\arctan(\omega / \rho))$ written for the derivative of the $\mathbb{Z}_2$-symmetric saddle-focus
map (at $\phi = 0$). -/
noncomputable def paperDerivFormula (ρ ω x : ℝ) : ℝ :=
  (|x| ^ ρ / x) * √(ρ ^ 2 + ω ^ 2) * Real.cos (ω * Real.log |x| + Real.arctan (ω / ρ))

/-- Definitional expansion of `paperDerivFormula`. -/
theorem paperDerivFormula_def (ρ ω : ℝ) :
    paperDerivFormula ρ ω = fun x ↦
      (|x| ^ ρ / x) * √(ρ ^ 2 + ω ^ 2) * Real.cos (ω * Real.log |x| + Real.arctan (ω / ρ)) :=
  rfl

/-- Pointwise evaluation of `paperDerivFormula`. -/
@[simp, grind =]
theorem paperDerivFormula_apply (ρ ω x : ℝ) :
    paperDerivFormula ρ ω x =
      (|x| ^ ρ / x) * √(ρ ^ 2 + ω ^ 2) * Real.cos (ω * Real.log |x| + Real.arctan (ω / ρ)) :=
  rfl

/-- On the positive branch $x > 0$ with $\phi = 0$ and $\rho > 0$, the derivative of
`saddleFocusMap` agrees with `paperDerivFormula`. -/
theorem deriv_saddleFocusMap_eq_paperDerivFormula_of_pos {μ ρ ω x : ℝ} (hρ : 0 < ρ)
    (hx : 0 < x) :
    deriv (saddleFocusMap μ ρ ω 0) x = paperDerivFormula ρ ω x := by
  rw [deriv_saddleFocusMap hρ hx.ne', paperDerivFormula_apply, abs_of_pos hx,
    Real.rpow_sub hx, Real.rpow_one, add_zero]

/-- At $\mu = 0, \rho = 2, \omega = 1, \phi = 0$ and $x = -1 < 0$, the derivative of
`saddleFocusMap` equals $2$. -/
theorem deriv_saddleFocusMap_zero_two_one_neg_one :
    deriv (saddleFocusMap 0 2 1 0) (-1) = 2 := by
  rw [deriv_saddleFocusMap (by norm_num : (0 : ℝ) < 2) (by norm_num : (-1 : ℝ) ≠ 0)]
  have h := sqrt_mul_cos_add_arctan (by norm_num : (0 : ℝ) < 2) 1 0
  simp only [abs_neg, abs_one, Real.one_rpow, one_mul, Real.log_one, mul_zero, add_zero,
    zero_add] at h ⊢
  rw [h]
  simp

/-- At $\rho = 2, \omega = 1$ and $x = -1 < 0$, `paperDerivFormula` evaluates to $-2$. -/
theorem paperDerivFormula_two_one_neg_one :
    paperDerivFormula 2 1 (-1) = -2 := by
  rw [paperDerivFormula_apply]
  have h := sqrt_mul_cos_add_arctan (by norm_num : (0 : ℝ) < 2) 1 0
  simp only [abs_neg, abs_one, Real.one_rpow, Real.log_one, mul_zero, zero_add] at h ⊢
  calc (1 / (-1 : ℝ)) * √(2 ^ 2 + 1 ^ 2) * Real.cos (Real.arctan (1 / 2))
      = -1 * (√(2 ^ 2 + 1 ^ 2) * Real.cos (Real.arctan (1 / 2))) := by ring
    _ = -1 * (2 * Real.cos 0 - 1 * Real.sin 0) := by rw [h]
    _ = -2 := by simp

/-- On the negative branch at $\mu = 0, \rho = 2 > 0, \omega = 1 > 0, \phi = 0, x = -1 < 0$, the
derivative of `saddleFocusMap` disagrees in sign with `paperDerivFormula`. -/
theorem deriv_saddleFocusMap_ne_paperDerivFormula_neg_one :
    deriv (saddleFocusMap 0 2 1 0) (-1) ≠ paperDerivFormula 2 1 (-1) := by
  rw [deriv_saddleFocusMap_zero_two_one_neg_one, paperDerivFormula_two_one_neg_one]
  norm_num

end Derivative

/-! ### 6. Primary homoclinic ($\mu = 0$) superstable vs Shilnikov fixed-point dichotomy -/

section PrimaryHomoclinicDichotomy

/-- In the contractive regime $\rho > 1$ at primary homoclinic splitting $\mu = 0$,
`saddleFocusMap 0 ρ ω φ` is differentiable at $0$ with zero derivative. -/
theorem hasDerivAt_saddleFocusMap_zero {ρ : ℝ} (hρ : 1 < ρ) (ω φ : ℝ) :
    HasDerivAt (saddleFocusMap 0 ρ ω φ) 0 0 := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  have hρ₁ : 0 < ρ - 1 := sub_pos.mpr hρ
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hrpow : Tendsto (fun t : ℝ ↦ |t| ^ (ρ - 1)) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ |t| ^ (ρ - 1)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hρ₁.le
    simpa [Real.zero_rpow hρ₁.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hrpow
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  have hle := abs_saddleFocusMap_sub_sign_mul_le hρ₀ 0 ω φ t
  simp only [mul_zero, sub_zero] at hle
  simp only [zero_add, saddleFocusMap_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_inv]
  calc |t|⁻¹ * |saddleFocusMap 0 ρ ω φ t|
      ≤ |t|⁻¹ * |t| ^ ρ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht_pos.le)
    _ = |t| ^ (ρ - 1) := by
        rw [Real.rpow_sub ht_pos, Real.rpow_one, div_eq_inv_mul]

/-- Superstability of the origin ($f'(0) = 0$) for `saddleFocusMap 0 ρ ω φ` when
$\rho > 1$. -/
theorem deriv_saddleFocusMap_zero {ρ : ℝ} (hρ : 1 < ρ) (ω φ : ℝ) :
    deriv (saddleFocusMap 0 ρ ω φ) 0 = 0 :=
  (hasDerivAt_saddleFocusMap_zero hρ ω φ).deriv

/-- For $\rho > 1$ and $\mu = 0$, the origin $x = 0$ is the unique fixed point of
`saddleFocusMap 0 ρ ω φ` in $(-1, 1)$. -/
theorem isFixedPt_saddleFocusMap_zero_mu_iff {ρ ω φ : ℝ} (hρ : 1 < ρ) {x : ℝ}
    (hx : x ∈ Ioo (-1) 1) :
    IsFixedPt (saddleFocusMap 0 ρ ω φ) x ↔ x = 0 := by
  constructor
  · intro hfix
    by_contra hx0
    have hle : |x| ≤ |x| ^ ρ := by
      have h := abs_saddleFocusMap_sub_sign_mul_le (zero_lt_one.trans hρ) 0 ω φ x
      rwa [mul_zero, sub_zero, hfix.eq] at h
    have hlt : |x| ^ ρ < |x| := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt (abs_pos.mpr hx0) (abs_lt.mpr hx) hρ
    exact not_lt_of_ge hle hlt
  · rintro rfl
    exact isFixedPt_saddleFocusMap_zero 0 ρ ω φ

/-- For $\rho > 1$ and $\mu = 0$, every orbit of `saddleFocusMap 0 ρ ω φ` starting in
$(-1, 1)$ converges to $0$. -/
theorem tendsto_iterate_saddleFocusMap_zero_mu {ρ ω φ : ℝ} (hρ : 1 < ρ) {x : ℝ}
    (hx : x ∈ Ioo (-1) 1) :
    Tendsto (fun n ↦ (saddleFocusMap 0 ρ ω φ)^[n] x) atTop (𝓝 0) := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  have hρ₁ : 0 < ρ - 1 := sub_pos.mpr hρ
  let r : ℝ := |x| ^ (ρ - 1)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (abs_nonneg x) (ρ - 1)
  have hr1 : r < 1 := Real.rpow_lt_one (abs_nonneg x) (abs_lt.mpr hx) hρ₁
  have hbound : ∀ n : ℕ, |(saddleFocusMap 0 ρ ω φ)^[n] x| ≤ r ^ n * |x| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      set y := (saddleFocusMap 0 ρ ω φ)^[n] x
      have hy_le_x : |y| ≤ |x| :=
        ih.trans (mul_le_of_le_one_left (abs_nonneg x) (pow_le_one₀ hr0 hr1.le))
      rcases eq_or_ne y 0 with hy0 | hy0
      · rw [Function.iterate_succ_apply', show (saddleFocusMap 0 ρ ω φ)^[n] x = y from rfl, hy0,
          saddleFocusMap_zero, abs_zero]
        exact mul_nonneg (pow_nonneg hr0 _) (abs_nonneg x)
      · have hy_pos : 0 < |y| := abs_pos.mpr hy0
        have hstep : |saddleFocusMap 0 ρ ω φ y| ≤ |y| ^ ρ := by
          simpa using abs_saddleFocusMap_sub_sign_mul_le hρ₀ 0 ω φ y
        have hrpow_y : |y| ^ ρ = |y| ^ (ρ - 1) * |y| := by
          rw [Real.rpow_sub hy_pos, Real.rpow_one, div_mul_cancel₀ _ hy_pos.ne']
        have hmon : |y| ^ (ρ - 1) ≤ r :=
          Real.rpow_le_rpow (abs_nonneg y) hy_le_x hρ₁.le
        rw [Function.iterate_succ_apply']
        calc |saddleFocusMap 0 ρ ω φ y|
            ≤ |y| ^ (ρ - 1) * |y| := hstep.trans_eq hrpow_y
          _ ≤ r * (r ^ n * |x|) :=
              mul_le_mul hmon ih (abs_nonneg y) hr0
          _ = r ^ (n + 1) * |x| := by rw [pow_succ']; ring
  have hlim : Tendsto (fun n : ℕ ↦ r ^ n * |x|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const |x|
  exact squeeze_zero_norm (fun n ↦ by simpa [Real.norm_eq_abs] using hbound n) hlim

/-- In the Shilnikov regime $0 < \rho < 1$ with $\omega > 0$ at primary homoclinic splitting
$\mu = 0$, every interval $(0, \varepsilon)$ ($\varepsilon > 0$) contains infinitely many unstable
fixed points $x$ of `saddleFocusMap 0 ρ ω φ` with $|f'(x)| > 1$. -/
theorem infinite_unstable_pos_fixedPts_of_lt_one {ρ ω : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hω : 0 < ω) (φ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    {x : ℝ | x ∈ Ioo 0 ε ∧ IsFixedPt (saddleFocusMap 0 ρ ω φ) x ∧
      1 < |deriv (saddleFocusMap 0 ρ ω φ) x|}.Infinite := by
  set g := saddleFocusMap 0 ρ ω φ
  let d : ℕ → ℝ := fun k ↦ Real.exp ((-2 * Real.pi * k + Real.pi / 6 - φ) / ω)
  let b : ℕ → ℝ := fun k ↦ Real.exp ((-2 * Real.pi * k + Real.pi / 2 - φ) / ω)
  have hd_pos : ∀ k, 0 < d k := fun k ↦ Real.exp_pos _
  have hb_pos : ∀ k, 0 < b k := fun k ↦ Real.exp_pos _
  have hdb : ∀ k, d k < b k := by
    intro k
    refine Real.exp_lt_exp.mpr (div_lt_div_of_pos_right ?_ hω)
    linarith [Real.pi_pos]
  have hb_next : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → b k₂ < d k₁ := by
    intro k₁ k₂ hk
    have hk_cast : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    refine Real.exp_lt_exp.mpr (div_lt_div_of_pos_right ?_ hω)
    nlinarith [Real.pi_pos]
  have hb_tendsto : Tendsto b atTop (𝓝 0) := by
    have hlin : Tendsto (fun k : ℕ ↦ (-2 * Real.pi / ω) * (k : ℝ) + (Real.pi / 2 - φ) / ω)
        atTop atBot := by
      refine Tendsto.atBot_add ?_ tendsto_const_nhds
      exact Tendsto.const_mul_atTop_of_neg
        (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hω) tendsto_natCast_atTop_atTop
    refine (Real.tendsto_exp_atBot.comp hlin).congr fun k ↦ ?_
    simp only [Function.comp_def, b]
    congr 1
    ring
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hb_rpow : Tendsto (fun k : ℕ ↦ b k ^ (1 - ρ)) atTop (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ t ^ (1 - ρ)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr h1mρ.le
    have hcomp := (hc.tendsto 0).comp hb_tendsto
    rwa [Real.zero_rpow h1mρ.ne'] at hcomp
  have hsqrt3_pos : (0 : ℝ) < √3 / 2 := by positivity
  have hthresh_pos : 0 < ω / (2 * (ρ + 1)) := by positivity
  have hev : ∀ᶠ k : ℕ in atTop,
      b k < ε ∧ b k ^ (1 - ρ) < √3 / 2 ∧ b k ^ (1 - ρ) < ω / (2 * (ρ + 1)) :=
    (hb_tendsto.eventually (gt_mem_nhds hε)).and
      ((hb_rpow.eventually (gt_mem_nhds hsqrt3_pos)).and
        (hb_rpow.eventually (gt_mem_nhds hthresh_pos)))
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  have hex_k : ∀ k ≥ K, ∃ x ∈ Ioo (d k) (b k),
      x ∈ Ioo 0 ε ∧ IsFixedPt g x ∧ 1 < |deriv g x| := by
    intro k hk
    obtain ⟨hbε, hb_sq3, hb_om⟩ := hK k hk
    have hcont : ContinuousOn (fun x ↦ g x - x) (Icc (d k) (b k)) := by
      intro x hx
      have hx_pos : 0 < x := (hd_pos k).trans_le hx.1
      exact ((continuousAt_saddleFocusMap_of_ne_zero hx_pos.ne').sub
        continuousAt_id).continuousWithinAt
    have hθ_d : ω * Real.log (d k) + φ = Real.pi / 6 - k * (2 * Real.pi) := by
      simp only [d, Real.log_exp]
      rw [mul_div_cancel₀ _ hω.ne']
      ring
    have hθ_b : ω * Real.log (b k) + φ = Real.pi / 2 - k * (2 * Real.pi) := by
      simp only [b, Real.log_exp]
      rw [mul_div_cancel₀ _ hω.ne']
      ring
    have hgd : 0 < g (d k) - d k := by
      have hd_rpow : d k ^ (1 - ρ) < √3 / 2 :=
        (Real.rpow_lt_rpow (hd_pos k).le (hdb k) h1mρ).trans hb_sq3
      have hprod : d k ^ ρ * d k ^ (1 - ρ) = d k := by
        rw [← Real.rpow_add (hd_pos k), add_sub_cancel, Real.rpow_one]
      have hcos_d : Real.cos (ω * Real.log (d k) + φ) = √3 / 2 := by
        rw [hθ_d, Real.cos_sub_nat_mul_two_pi, Real.cos_pi_div_six]
      dsimp only [g]
      rw [saddleFocusMap_of_pos (hd_pos k), oneSidedSaddleFocusMap_apply, zero_add, hcos_d]
      have hd_lt : d k < d k ^ ρ * (√3 / 2) := by
        calc d k = d k ^ ρ * d k ^ (1 - ρ) := hprod.symm
          _ < d k ^ ρ * (√3 / 2) :=
              mul_lt_mul_of_pos_left hd_rpow (Real.rpow_pos_of_pos (hd_pos k) ρ)
      linarith
    have hgb : g (b k) - b k < 0 := by
      have hcos_b : Real.cos (ω * Real.log (b k) + φ) = 0 := by
        rw [hθ_b, Real.cos_sub_nat_mul_two_pi, Real.cos_pi_div_two]
      dsimp only [g]
      rw [saddleFocusMap_of_pos (hb_pos k), oneSidedSaddleFocusMap_apply, zero_add, hcos_b,
        mul_zero, zero_sub, neg_lt_zero]
      exact hb_pos k
    have h0_mem : (0 : ℝ) ∈ Icc (g (b k) - b k) (g (d k) - d k) := ⟨hgb.le, hgd.le⟩
    obtain ⟨x, hx_Icc, hx_zero⟩ := intermediate_value_Icc' (hdb k).le hcont h0_mem
    have hx_ne_d : x ≠ d k := by
      rintro rfl; exact hgd.ne' hx_zero
    have hx_ne_b : x ≠ b k := by
      rintro rfl; exact hgb.ne hx_zero
    have hx_Ioo : x ∈ Ioo (d k) (b k) :=
      ⟨lt_of_le_of_ne hx_Icc.1 hx_ne_d.symm, lt_of_le_of_ne hx_Icc.2 hx_ne_b⟩
    have hx_pos : 0 < x := (hd_pos k).trans hx_Ioo.1
    have hx_fix : IsFixedPt g x := sub_eq_zero.mp hx_zero
    set θ := ω * Real.log x + φ
    have hθ_low : Real.pi / 6 < θ + k * (2 * Real.pi) := by
      have hlog : Real.log (d k) < Real.log x := Real.log_lt_log (hd_pos k) hx_Ioo.1
      have hmul : ω * Real.log (d k) + φ < θ := add_lt_add_left (mul_lt_mul_of_pos_left hlog hω) φ
      linarith
    have hθ_high : θ + k * (2 * Real.pi) < Real.pi / 2 := by
      have hlog : Real.log x < Real.log (b k) := Real.log_lt_log hx_pos hx_Ioo.2
      have hmul : θ < ω * Real.log (b k) + φ := add_lt_add_left (mul_lt_mul_of_pos_left hlog hω) φ
      linarith
    have hsin_ge : 1 / 2 ≤ Real.sin θ := by
      have hper : Real.sin (θ + k * (2 * Real.pi)) = Real.sin θ := Real.sin_add_nat_mul_two_pi θ k
      rw [← hper, ← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) hθ_high.le hθ_low.le
    have hcos_eq : x ^ (ρ - 1) * Real.cos θ = 1 := by
      have hgx : x ^ ρ * Real.cos θ = x := by
        have h : saddleFocusMap 0 ρ ω φ x = x := hx_fix.eq
        rwa [saddleFocusMap_of_pos hx_pos, oneSidedSaddleFocusMap_apply, zero_add] at h
      calc x ^ (ρ - 1) * Real.cos θ
          = (x ^ ρ / x) * Real.cos θ := by rw [Real.rpow_sub hx_pos, Real.rpow_one]
        _ = (x ^ ρ * Real.cos θ) / x := by ring
        _ = 1 := by rw [hgx, div_self hx_pos.ne']
    have hderiv_val : deriv g x = ρ - ω * x ^ (ρ - 1) * Real.sin θ := by
      dsimp only [g]
      rw [deriv_saddleFocusMap hρ₀ hx_pos.ne', abs_of_pos hx_pos,
        mul_assoc (x ^ (ρ - 1)), sqrt_mul_cos_add_arctan hρ₀ ω θ]
      calc x ^ (ρ - 1) * (ρ * Real.cos θ - ω * Real.sin θ)
          = ρ * (x ^ (ρ - 1) * Real.cos θ) - ω * x ^ (ρ - 1) * Real.sin θ := by ring
        _ = ρ - ω * x ^ (ρ - 1) * Real.sin θ := by rw [hcos_eq, mul_one]
    have hx_rpow_lt : x ^ (1 - ρ) < ω / (2 * (ρ + 1)) :=
      (Real.rpow_lt_rpow hx_pos.le hx_Ioo.2 h1mρ).trans hb_om
    have hx_inv_gt : 2 * (ρ + 1) / ω < x ^ (ρ - 1) := by
      have hpos1 : 0 < x ^ (1 - ρ) := Real.rpow_pos_of_pos hx_pos (1 - ρ)
      have hneg_sub : ρ - 1 = -(1 - ρ) := by ring
      rw [hneg_sub, Real.rpow_neg hx_pos.le]
      have hinv := inv_strictAnti₀ hpos1 hx_rpow_lt
      simpa [inv_div] using hinv
    have hterm_gt : ρ + 1 < ω * x ^ (ρ - 1) * Real.sin θ := by
      calc ρ + 1
          = (ω / 2) * (2 * (ρ + 1) / ω) := by field_simp [hω.ne']
        _ < (ω / 2) * x ^ (ρ - 1) := mul_lt_mul_of_pos_left hx_inv_gt (by positivity)
        _ = ω * x ^ (ρ - 1) * (1 / 2) := by ring
        _ ≤ ω * x ^ (ρ - 1) * Real.sin θ :=
            mul_le_mul_of_nonneg_left hsin_ge
              (mul_nonneg hω.le (Real.rpow_nonneg hx_pos.le (ρ - 1)))
    have hderiv_lt : deriv g x < -1 := by linarith
    refine ⟨x, hx_Ioo, ⟨hx_pos, hx_Ioo.2.trans hbε⟩, hx_fix, lt_abs.mpr (Or.inr ?_)⟩
    linarith
  choose f hf_Ioo hf_mem using fun j : ℕ ↦ hex_k (K + j) (Nat.le_add_right K j)
  have hf_anti : StrictAnti f := by
    intro i j hij
    exact (hf_Ioo j).2.trans ((hb_next (Nat.add_lt_add_left hij K)).trans (hf_Ioo i).1)
  exact (infinite_range_of_injective hf_anti.injective).mono (by
    rintro _ ⟨j, rfl⟩
    exact hf_mem j)

/-- Symmetric negative-branch counterpart: in the Shilnikov regime $0 < \rho < 1$ with
$\omega > 0$ at $\mu = 0$, every interval $(-\varepsilon, 0)$ ($\varepsilon > 0$) contains
infinitely many unstable fixed points $x$ of `saddleFocusMap 0 ρ ω φ` with
$|f'(x)| > 1$. -/
theorem infinite_unstable_neg_fixedPts_of_lt_one {ρ ω : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hω : 0 < ω) (φ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    {x : ℝ | x ∈ Ioo (-ε) 0 ∧ IsFixedPt (saddleFocusMap 0 ρ ω φ) x ∧
      1 < |deriv (saddleFocusMap 0 ρ ω φ) x|}.Infinite := by
  have hpos := infinite_unstable_pos_fixedPts_of_lt_one hρ₀ hρ₁ hω φ hε
  refine (hpos.image neg_injective.injOn).mono ?_
  rintro _ ⟨x, ⟨hx_Ioo, hx_fix, hx_deriv⟩, rfl⟩
  refine ⟨⟨neg_lt_neg hx_Ioo.2, neg_lt_zero.mpr hx_Ioo.1⟩, ?_, ?_⟩
  · rw [IsFixedPt, saddleFocusMap_neg, hx_fix.eq]
  · have hderiv_eq : deriv (saddleFocusMap 0 ρ ω φ) (-x) = deriv (saddleFocusMap 0 ρ ω φ) x := by
      rw [deriv_saddleFocusMap hρ₀ (neg_ne_zero.mpr hx_Ioo.1.ne'),
        deriv_saddleFocusMap hρ₀ hx_Ioo.1.ne', abs_neg]
    rwa [hderiv_eq]

end PrimaryHomoclinicDichotomy

end Papers.arxiv_2307_14518
end
