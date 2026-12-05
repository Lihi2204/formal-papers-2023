module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Constantinou, C. Xenophontos, "Analytic
   regularity for a singularly perturbed fourth order reaction-diffusion boundary value
   problem", arXiv:2311.06849, https://arxiv.org/abs/2311.06849. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact

/-!
# Definitions for Singularly Perturbed Fourth-Order Reaction-Diffusion BVP

This module defines the norms, differential operators, analytic data conditions, asymptotic
expansion systems, boundary-layer expansions, and remainder decomposition for the fourth-order
singularly perturbed reaction-diffusion boundary value problem on $I = (0, 1)$.

## Main declarations

- `supNormI`: supremum norm $\|g\|_{\infty, I}$ on $\overline{I} = [0, 1]$.
- `l2InnerI`, `l2NormI`: $L^2(I)$ inner product and norm on $I = (0, 1)$.
- `boundarySupNorm`, `distBoundaryI`: boundary supremum norm and distance to
  $\partial I = \{0, 1\}$.
- `IsAnalyticBoundOnI`: real-analytic derivative bound
  $\|g^{(n)}\|_{\infty, I} \le C \gamma^n n!$.
- `FourthOrderOp`, `SturmLiouvilleOp`: fourth-order singularly perturbed operator
  $L_\varepsilon$ and reduced second-order Sturm-Liouville operator.
- `IsModelBVPData`, `IsModelBVPSolution`: analytic data and classical solution predicates.
- `leftLayerRHS`, `rightLayerRHS`, `IsAsymptoticTriple`: matched asymptotic expansion
  BVP system.
- `smoothExpansion`, `leftLayerExpansion`, `rightLayerExpansion`, `remainderExpansion`:
  asymptotic decomposition $u = u_M^S + \tilde{u}_M^{BL} + \hat{u}_M^{BL} + r_M$.

## Source correspondence

- `supNormI`, `l2InnerI`, `l2NormI`, `boundarySupNorm`, `distBoundaryI`: Section 1
  (`\label{intro}`).
- `FourthOrderOp`, `IsModelBVPData`, `IsModelBVPSolution`, `IsAnalyticBoundOnI`: Section 2
  (`\label{bvp}`, `\label{analytic}`).
- `leftLayerRHS`, `rightLayerRHS`, `IsAsymptoticTriple`: Section 2 (`\label{eq:Uj}`,
  `\label{eq:Utj}`, `\label{bc_ij}`, Table 1).
- `smoothExpansion`, `leftLayerExpansion`, `rightLayerExpansion`, `remainderExpansion`:
  Section 2 (`\label{uSM}`, `\label{utM}`, `\label{uhM}`, `\label{rM}`, `\label{decomp}`).
-/

namespace Papers.arxiv_2311_06849

open scoped BigOperators
open Filter MeasureTheory Set Topology

public section

/-- Supremum norm $\|g\|_{\infty, I} = \sup_{x \in [0, 1]} |g(x)|$ on $\overline{I} = [0, 1]$. -/
noncomputable def supNormI (g : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |g x|) '' Icc (0 : ℝ) 1)

/-- Definition lemma for `supNormI`. -/
theorem supNormI_def (g : ℝ → ℝ) :
    supNormI g = sSup ((fun x ↦ |g x|) '' Icc (0 : ℝ) 1) := by
  unfold supNormI; rfl

/-- Nonnegativity of `supNormI` for any function. -/
@[simp]
theorem supNormI_nonneg (g : ℝ → ℝ) : 0 ≤ supNormI g := by
  rw [supNormI_def]
  apply Real.sSup_nonneg
  rintro _ ⟨x, _, rfl⟩
  exact abs_nonneg _

/-- Pointwise bound $|g(x)| \le \|g\|_{\infty, I}$ on $[0, 1]$ for continuous functions. -/
theorem abs_le_supNormI {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |g x| ≤ supNormI g := by
  rw [supNormI_def]
  apply le_csSup
  · exact (isCompact_Icc.image_of_continuousOn hg.abs).bddAbove
  · exact ⟨x, hx, rfl⟩

/-- Upper bound criterion for `supNormI`. -/
theorem supNormI_le {g : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M) : supNormI g ≤ M := by
  rw [supNormI_def]
  apply csSup_le
  · exact ⟨|g 0|, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact h x hx

/-- Triangle inequality for `supNormI` on continuous functions. -/
theorem supNormI_add_le {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    supNormI (f + g) ≤ supNormI f + supNormI g := by
  apply supNormI_le (add_nonneg (supNormI_nonneg f) (supNormI_nonneg g))
  intro x hx
  calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ supNormI f + supNormI g := add_le_add (abs_le_supNormI hf hx) (abs_le_supNormI hg hx)

/-- Scalar multiplication bound for `supNormI` on continuous functions. -/
theorem supNormI_smul_le (c : ℝ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    supNormI (fun x ↦ c * g x) ≤ |c| * supNormI g := by
  apply supNormI_le (mul_nonneg (abs_nonneg c) (supNormI_nonneg g))
  intro x hx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le_supNormI hg hx) (abs_nonneg c)

/-- Standard $L^2(I)$ inner product on $I = (0, 1)$. -/
noncomputable def l2InnerI (u v : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, u x * v x

/-- Definition lemma for `l2InnerI`. -/
theorem l2InnerI_def (u v : ℝ → ℝ) :
    l2InnerI u v = ∫ x in (0 : ℝ)..1, u x * v x := by
  unfold l2InnerI; rfl

/-- Standard $L^2(I)$ norm $\|u\|_{0, I} = \left(\int_0^1 u(x)^2\,dx\right)^{1/2}$
on $I = (0, 1)$. -/
noncomputable def l2NormI (u : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in (0 : ℝ)..1, (u x) ^ 2)

/-- Definition lemma for `l2NormI`. -/
theorem l2NormI_def (u : ℝ → ℝ) :
    l2NormI u = Real.sqrt (∫ x in (0 : ℝ)..1, (u x) ^ 2) := by
  unfold l2NormI; rfl

/-- Nonnegativity of `l2NormI`. -/
@[simp]
theorem l2NormI_nonneg (u : ℝ → ℝ) : 0 ≤ l2NormI u :=
  Real.sqrt_nonneg _

/-- Squared $L^2(I)$ norm equals the integral of $u^2$ on $[0, 1]$. -/
theorem l2NormI_sq {u : ℝ → ℝ} (_hu : ContinuousOn u (Icc (0 : ℝ) 1)) :
    (l2NormI u) ^ 2 = ∫ x in (0 : ℝ)..1, (u x) ^ 2 := by
  rw [l2NormI_def, Real.sq_sqrt]
  exact intervalIntegral.integral_nonneg zero_le_one (fun x _ ↦ sq_nonneg (u x))

/-- On $I = (0, 1)$ of length $1$, $\|u\|_{0, I} \le \|u\|_{\infty, I}$
for continuous functions. -/
theorem l2NormI_le_supNormI {u : ℝ → ℝ} (hu : ContinuousOn u (Icc (0 : ℝ) 1)) :
    l2NormI u ≤ supNormI u := by
  rw [l2NormI_def, Real.sqrt_le_iff]
  refine ⟨supNormI_nonneg u, ?_⟩
  have hint : IntervalIntegrable (fun x ↦ (u x) ^ 2) volume 0 1 :=
    (hu.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hconst : IntervalIntegrable (fun _ : ℝ ↦ (supNormI u) ^ 2) volume 0 1 :=
    intervalIntegrable_const
  calc ∫ x in (0 : ℝ)..1, (u x) ^ 2
      ≤ ∫ _ in (0 : ℝ)..1, (supNormI u) ^ 2 := by
        refine intervalIntegral.integral_mono_on zero_le_one hint hconst ?_
        intro x hx
        have h1 : |u x| ≤ supNormI u := abs_le_supNormI hu hx
        nlinarith [abs_nonneg (u x), sq_abs (u x)]
    _ = (supNormI u) ^ 2 := by simp

/-- Boundary supremum norm $\|u\|_{L^\infty(\partial I)} = \max(|u(0)|, |u(1)|)$
on $\partial I = \{0, 1\}$. -/
def boundarySupNorm (u : ℝ → ℝ) : ℝ :=
  max |u 0| |u 1|

/-- Definition lemma for `boundarySupNorm`. -/
theorem boundarySupNorm_def (u : ℝ → ℝ) :
    boundarySupNorm u = max |u 0| |u 1| := by
  unfold boundarySupNorm; rfl

/-- Nonnegativity of `boundarySupNorm`. -/
@[simp]
theorem boundarySupNorm_nonneg (u : ℝ → ℝ) : 0 ≤ boundarySupNorm u :=
  le_max_of_le_left (abs_nonneg _)

/-- Distance $\mathrm{dist}(x, \partial I) = \min(x, 1 - x)$ from $x \in [0, 1]$
to $\partial I = \{0, 1\}$. -/
def distBoundaryI (x : ℝ) : ℝ :=
  min x (1 - x)

/-- Definition lemma for `distBoundaryI`. -/
theorem distBoundaryI_def (x : ℝ) :
    distBoundaryI x = min x (1 - x) := by
  unfold distBoundaryI; rfl

/-- Nonnegativity of `distBoundaryI` on $[0, 1]$. -/
theorem distBoundaryI_nonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ distBoundaryI x :=
  le_min hx.1 (sub_nonneg.mpr hx.2)

/-- Analytic derivative growth bound $\|g^{(n)}\|_{\infty, I} \le C \gamma^n n!$
on $\overline{I} = [0, 1]$ for all $n \in \mathbb{N}$. -/
def IsAnalyticBoundOnI (g : ℝ → ℝ) (C γ : ℝ) : Prop :=
  ContDiffOn ℝ ⊤ g (Icc (0 : ℝ) 1) ∧
    ∀ n : ℕ, supNormI (iteratedDerivWithin n g (Icc (0 : ℝ) 1)) ≤ C * γ ^ n * (n.factorial : ℝ)

/-- Equivalence lemma for `IsAnalyticBoundOnI`. -/
theorem isAnalyticBoundOnI_def (g : ℝ → ℝ) (C γ : ℝ) :
    IsAnalyticBoundOnI g C γ ↔
      ContDiffOn ℝ ⊤ g (Icc (0 : ℝ) 1) ∧
        ∀ n : ℕ, supNormI (iteratedDerivWithin n g (Icc (0 : ℝ) 1)) ≤
          C * γ ^ n * (n.factorial : ℝ) := by
  unfold IsAnalyticBoundOnI; rfl

/-- Smoothness projection for `IsAnalyticBoundOnI`. -/
theorem IsAnalyticBoundOnI.contDiffOn {g : ℝ → ℝ} {C γ : ℝ} (hg : IsAnalyticBoundOnI g C γ) :
    ContDiffOn ℝ ⊤ g (Icc (0 : ℝ) 1) :=
  (isAnalyticBoundOnI_def g C γ).mp hg |>.1

/-- Derivative bound projection for `IsAnalyticBoundOnI`. -/
theorem IsAnalyticBoundOnI.bound {g : ℝ → ℝ} {C γ : ℝ} (hg : IsAnalyticBoundOnI g C γ) (n : ℕ) :
    supNormI (iteratedDerivWithin n g (Icc (0 : ℝ) 1)) ≤ C * γ ^ n * (n.factorial : ℝ) :=
  ((isAnalyticBoundOnI_def g C γ).mp hg).2 n

/-- Fourth-order singularly perturbed differential operator
$L_\varepsilon u = \varepsilon^2 u^{(4)} - (\alpha u')' + \beta u$. -/
noncomputable def FourthOrderOp (ε : ℝ) (α β u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ε ^ 2 * iteratedDeriv 4 u x - deriv (fun t ↦ α t * deriv u t) x + β x * u x

/-- Definition lemma for `FourthOrderOp`. -/
theorem fourthOrderOp_def (ε : ℝ) (α β u : ℝ → ℝ) (x : ℝ) :
    FourthOrderOp ε α β u x =
      ε ^ 2 * iteratedDeriv 4 u x - deriv (fun t ↦ α t * deriv u t) x + β x * u x := by
  unfold FourthOrderOp; rfl

/-- Reduced second-order Sturm-Liouville differential operator $-(\alpha w')' + \beta w$. -/
noncomputable def SturmLiouvilleOp (α β w : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun t ↦ α t * deriv w t) x + β x * w x

/-- Definition lemma for `SturmLiouvilleOp`. -/
theorem sturmLiouvilleOp_def (α β w : ℝ → ℝ) (x : ℝ) :
    SturmLiouvilleOp α β w x = -deriv (fun t ↦ α t * deriv w t) x + β x * w x := by
  unfold SturmLiouvilleOp; rfl

/-- Analyticity and positivity hypotheses on the BVP coefficients $(\alpha, \beta, f)$
on $\overline{I}$. -/
def IsModelBVPData (α β f : ℝ → ℝ) (Cα γα Cβ γβ Cf γf : ℝ) : Prop :=
  0 < Cα ∧ 0 < γα ∧ 0 < Cβ ∧ 0 < γβ ∧ 0 < Cf ∧ 0 < γf ∧
    IsAnalyticBoundOnI α Cα γα ∧
    IsAnalyticBoundOnI β Cβ γβ ∧
    IsAnalyticBoundOnI f Cf γf ∧
    (∃ αmin : ℝ, 0 < αmin ∧ ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x

/-- Classical $C^4(\overline{I})$ solution predicate for the clamped fourth-order BVP,
with boundary slopes evaluated within $\overline{I} = [0, 1]$. -/
def IsModelBVPSolution (ε : ℝ) (α β f u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 4 u (Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, FourthOrderOp ε α β u x = f x) ∧
    u 0 = 0 ∧ derivWithin u (Icc (0 : ℝ) 1) 0 = 0 ∧
    u 1 = 0 ∧ derivWithin u (Icc (0 : ℝ) 1) 1 = 0

/-- Taylor monomial $\tilde{\alpha}_k(z) = \frac{\alpha^{(k)}(0)}{k!} z^k$
at the left endpoint $x = 0$. -/
noncomputable def leftTaylorAlpha (α : ℝ → ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ((iteratedDerivWithin k α (Icc (0 : ℝ) 1) 0 / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ k

/-- Taylor monomial $\tilde{\beta}_k(z) = \frac{\beta^{(k)}(0)}{k!} z^k$
at the left endpoint $x = 0$. -/
noncomputable def leftTaylorBeta (β : ℝ → ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ((iteratedDerivWithin k β (Icc (0 : ℝ) 1) 0 / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ k

/-- Taylor monomial $\hat{\alpha}_k(z) = (-1)^k \frac{\alpha^{(k)}(1)}{k!} z^k$
from expanding $\alpha(1 - \varepsilon \hat{x})$ at the right endpoint $x = 1$. -/
noncomputable def rightTaylorAlpha (α : ℝ → ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  (((-1 : ℝ) ^ k *
    (iteratedDerivWithin k α (Icc (0 : ℝ) 1) 1 / (k.factorial : ℝ)) : ℝ) : ℂ) * z ^ k

/-- Taylor monomial $\hat{\beta}_k(z) = (-1)^k \frac{\beta^{(k)}(1)}{k!} z^k$
from expanding $\beta(1 - \varepsilon \hat{x})$ at the right endpoint $x = 1$. -/
noncomputable def rightTaylorBeta (β : ℝ → ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  (((-1 : ℝ) ^ k *
    (iteratedDerivWithin k β (Icc (0 : ℝ) 1) 1 / (k.factorial : ℝ)) : ℝ) : ℂ) * z ^ k

/-- Literal right Taylor monomial $\frac{\alpha^{(k)}(1)}{k!} z^k$ printed in eq. (`\ref{eq:Utj}`)
without the $(-1)^k$ sign from $x = 1 - \varepsilon \hat{x}$. -/
noncomputable def rawRightTaylorAlpha (α : ℝ → ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ((iteratedDerivWithin k α (Icc (0 : ℝ) 1) 1 / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ k

/-- Literal right Taylor monomial $\frac{\beta^{(k)}(1)}{k!} z^k$ printed in eq. (`\ref{eq:Utj}`)
without the $(-1)^k$ sign from $x = 1 - \varepsilon \hat{x}$. -/
noncomputable def rawRightTaylorBeta (β : ℝ → ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ((iteratedDerivWithin k β (Icc (0 : ℝ) 1) 1 / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ k

/-- Left boundary-layer right-hand side $\tilde{F}_j(z)$ for $j \ge 2$
using the full Cauchy product. -/
noncomputable def leftLayerRHS (α β : ℝ → ℝ) (Utilde : ℕ → ℂ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 j, leftTaylorAlpha α k z * iteratedDeriv 2 (Utilde (j - k)) z +
    ∑ k ∈ Finset.Icc 1 j, deriv (leftTaylorAlpha α k) z * deriv (Utilde (j - k)) z -
    ∑ k ∈ Finset.Icc 0 (j - 2), leftTaylorBeta β k z * Utilde (j - 2 - k) z

/-- Right boundary-layer right-hand side $\hat{F}_j(z)$ for $j \ge 2$
using the full Cauchy product. -/
noncomputable def rightLayerRHS (α β : ℝ → ℝ) (Uhat : ℕ → ℂ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 j, rightTaylorAlpha α k z * iteratedDeriv 2 (Uhat (j - k)) z +
    ∑ k ∈ Finset.Icc 1 j, deriv (rightTaylorAlpha α k) z * deriv (Uhat (j - k)) z -
    ∑ k ∈ Finset.Icc 0 (j - 2), rightTaylorBeta β k z * Uhat (j - 2 - k) z

/-- Truncation index $A_j = \lfloor j / 2 \rfloor$ printed in eq. (`\ref{eq:Utj}`). -/
def paperTruncA (j : ℕ) : ℕ := j / 2

/-- Truncation index $B_j = \lfloor (j - 2) / 2 \rfloor$ printed in eq. (`\ref{eq:Utj}`). -/
def paperTruncB (j : ℕ) : ℕ := (j - 2) / 2

/-- Literal truncated formula for $\tilde{F}_j$ printed in eq. (`\ref{eq:Utj}`). -/
noncomputable def paperTruncLeftRHS (α β : ℝ → ℝ) (Utilde : ℕ → ℂ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 (paperTruncA j),
      leftTaylorAlpha α k z * iteratedDeriv 2 (Utilde (j - k)) z +
    ∑ k ∈ Finset.Icc 1 (paperTruncA j),
      deriv (leftTaylorAlpha α k) z * deriv (Utilde (j - k)) z -
    ∑ k ∈ Finset.Icc 0 (paperTruncB j), leftTaylorBeta β k z * Utilde (j - 2 - k) z

/-- Coupled system of outer and left/right boundary-layer BVPs
in Table 1 (`\ref{eq:Uj}`-`\ref{bc_ij}`), with the corrected matching condition
$\hat{U}_j'(0) = U_{j-1}'(1)$ and right-layer expansion signs. -/
def IsAsymptoticTriple (α β f : ℝ → ℝ) (U : ℕ → ℝ → ℝ) (Utilde Uhat : ℕ → ℂ → ℂ) : Prop :=
  (∀ j : ℕ, ContDiffOn ℝ ⊤ (U j) (Icc (0 : ℝ) 1)) ∧
  (∀ j : ℕ, Differentiable ℂ (Utilde j)) ∧
  (∀ j : ℕ, Differentiable ℂ (Uhat j)) ∧
  (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β (U 0) x = f x) ∧
  (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β (U 1) x = 0) ∧
  (∀ j : ℕ, 2 ≤ j → ∀ x ∈ Ioo (0 : ℝ) 1,
    SturmLiouvilleOp α β (U j) x = -iteratedDeriv 4 (U (j - 2)) x) ∧
  (∀ z : ℂ, Utilde 0 z = 0) ∧
  (∀ z : ℂ, Uhat 0 z = 0) ∧
  (∀ z : ℂ, iteratedDeriv 4 (Utilde 1) z - (α 0 : ℂ) * iteratedDeriv 2 (Utilde 1) z = 0) ∧
  (∀ j : ℕ, 2 ≤ j → ∀ z : ℂ,
    iteratedDeriv 4 (Utilde j) z - (α 0 : ℂ) * iteratedDeriv 2 (Utilde j) z =
      leftLayerRHS α β Utilde j z) ∧
  (∀ z : ℂ, iteratedDeriv 4 (Uhat 1) z - (α 1 : ℂ) * iteratedDeriv 2 (Uhat 1) z = 0) ∧
  (∀ j : ℕ, 2 ≤ j → ∀ z : ℂ,
    iteratedDeriv 4 (Uhat j) z - (α 1 : ℂ) * iteratedDeriv 2 (Uhat j) z =
      rightLayerRHS α β Uhat j z) ∧
  U 0 0 = 0 ∧
  U 0 1 = 0 ∧
  (∀ j : ℕ, 1 ≤ j → (U j 0 : ℂ) = -Utilde j 0) ∧
  (∀ j : ℕ, 1 ≤ j → (U j 1 : ℂ) = -Uhat j 0) ∧
  (∀ j : ℕ, 1 ≤ j → deriv (Utilde j) 0 = -((derivWithin (U (j - 1)) (Icc (0 : ℝ) 1) 0 : ℝ) : ℂ)) ∧
  (∀ j : ℕ, 1 ≤ j → deriv (Uhat j) 0 = ((derivWithin (U (j - 1)) (Icc (0 : ℝ) 1) 1 : ℝ) : ℂ)) ∧
  (∀ j : ℕ, Tendsto (fun x : ℝ ↦ Utilde j x) atTop (nhds 0)) ∧
  (∀ j : ℕ, Tendsto (fun x : ℝ ↦ Uhat j x) atTop (nhds 0))

/-- Equivalence lemma for `IsModelBVPData`. -/
theorem isModelBVPData_iff (α β f : ℝ → ℝ) (Cα γα Cβ γβ Cf γf : ℝ) :
    IsModelBVPData α β f Cα γα Cβ γβ Cf γf ↔
      0 < Cα ∧ 0 < γα ∧ 0 < Cβ ∧ 0 < γβ ∧ 0 < Cf ∧ 0 < γf ∧
        IsAnalyticBoundOnI α Cα γα ∧
        IsAnalyticBoundOnI β Cβ γβ ∧
        IsAnalyticBoundOnI f Cf γf ∧
        (∃ αmin : ℝ, 0 < αmin ∧ ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x) ∧
        ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x := by
  unfold IsModelBVPData; rfl

/-- Equivalence lemma for `IsModelBVPSolution`. -/
theorem isModelBVPSolution_iff (ε : ℝ) (α β f u : ℝ → ℝ) :
    IsModelBVPSolution ε α β f u ↔
      ContDiffOn ℝ 4 u (Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, FourthOrderOp ε α β u x = f x) ∧
        u 0 = 0 ∧ derivWithin u (Icc (0 : ℝ) 1) 0 = 0 ∧
        u 1 = 0 ∧ derivWithin u (Icc (0 : ℝ) 1) 1 = 0 := by
  unfold IsModelBVPSolution; rfl

/-- Definition lemma for `leftTaylorAlpha`. -/
theorem leftTaylorAlpha_def (α : ℝ → ℝ) (k : ℕ) (z : ℂ) :
    leftTaylorAlpha α k z =
      ((iteratedDerivWithin k α (Icc (0 : ℝ) 1) 0 / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ k := by
  unfold leftTaylorAlpha; rfl

/-- Definition lemma for `leftTaylorBeta`. -/
theorem leftTaylorBeta_def (β : ℝ → ℝ) (k : ℕ) (z : ℂ) :
    leftTaylorBeta β k z =
      ((iteratedDerivWithin k β (Icc (0 : ℝ) 1) 0 / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ k := by
  unfold leftTaylorBeta; rfl

/-- Definition lemma for `rightTaylorAlpha`. -/
theorem rightTaylorAlpha_def (α : ℝ → ℝ) (k : ℕ) (z : ℂ) :
    rightTaylorAlpha α k z =
      (((-1 : ℝ) ^ k *
        (iteratedDerivWithin k α (Icc (0 : ℝ) 1) 1 / (k.factorial : ℝ)) : ℝ) : ℂ) * z ^ k := by
  unfold rightTaylorAlpha; rfl

/-- Definition lemma for `rightTaylorBeta`. -/
theorem rightTaylorBeta_def (β : ℝ → ℝ) (k : ℕ) (z : ℂ) :
    rightTaylorBeta β k z =
      (((-1 : ℝ) ^ k *
        (iteratedDerivWithin k β (Icc (0 : ℝ) 1) 1 / (k.factorial : ℝ)) : ℝ) : ℂ) * z ^ k := by
  unfold rightTaylorBeta; rfl

/-- Definition lemma for `rawRightTaylorAlpha`. -/
theorem rawRightTaylorAlpha_def (α : ℝ → ℝ) (k : ℕ) (z : ℂ) :
    rawRightTaylorAlpha α k z =
      ((iteratedDerivWithin k α (Icc (0 : ℝ) 1) 1 / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ k := by
  unfold rawRightTaylorAlpha; rfl

/-- Definition lemma for `rawRightTaylorBeta`. -/
theorem rawRightTaylorBeta_def (β : ℝ → ℝ) (k : ℕ) (z : ℂ) :
    rawRightTaylorBeta β k z =
      ((iteratedDerivWithin k β (Icc (0 : ℝ) 1) 1 / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ k := by
  unfold rawRightTaylorBeta; rfl

/-- Definition lemma for `leftLayerRHS`. -/
theorem leftLayerRHS_def (α β : ℝ → ℝ) (Utilde : ℕ → ℂ → ℂ) (j : ℕ) (z : ℂ) :
    leftLayerRHS α β Utilde j z =
      ∑ k ∈ Finset.Icc 1 j, leftTaylorAlpha α k z * iteratedDeriv 2 (Utilde (j - k)) z +
        ∑ k ∈ Finset.Icc 1 j, deriv (leftTaylorAlpha α k) z * deriv (Utilde (j - k)) z -
        ∑ k ∈ Finset.Icc 0 (j - 2), leftTaylorBeta β k z * Utilde (j - 2 - k) z := by
  unfold leftLayerRHS; rfl

/-- Definition lemma for `rightLayerRHS`. -/
theorem rightLayerRHS_def (α β : ℝ → ℝ) (Uhat : ℕ → ℂ → ℂ) (j : ℕ) (z : ℂ) :
    rightLayerRHS α β Uhat j z =
      ∑ k ∈ Finset.Icc 1 j, rightTaylorAlpha α k z * iteratedDeriv 2 (Uhat (j - k)) z +
        ∑ k ∈ Finset.Icc 1 j, deriv (rightTaylorAlpha α k) z * deriv (Uhat (j - k)) z -
        ∑ k ∈ Finset.Icc 0 (j - 2), rightTaylorBeta β k z * Uhat (j - 2 - k) z := by
  unfold rightLayerRHS; rfl

/-- Definition lemma for `paperTruncA`. -/
theorem paperTruncA_def (j : ℕ) : paperTruncA j = j / 2 := by
  unfold paperTruncA; rfl

/-- Definition lemma for `paperTruncB`. -/
theorem paperTruncB_def (j : ℕ) : paperTruncB j = (j - 2) / 2 := by
  unfold paperTruncB; rfl

/-- Definition lemma for `paperTruncLeftRHS`. -/
theorem paperTruncLeftRHS_def (α β : ℝ → ℝ) (Utilde : ℕ → ℂ → ℂ) (j : ℕ) (z : ℂ) :
    paperTruncLeftRHS α β Utilde j z =
      ∑ k ∈ Finset.Icc 1 (paperTruncA j),
          leftTaylorAlpha α k z * iteratedDeriv 2 (Utilde (j - k)) z +
        ∑ k ∈ Finset.Icc 1 (paperTruncA j),
          deriv (leftTaylorAlpha α k) z * deriv (Utilde (j - k)) z -
        ∑ k ∈ Finset.Icc 0 (paperTruncB j), leftTaylorBeta β k z * Utilde (j - 2 - k) z := by
  unfold paperTruncLeftRHS; rfl

/-- Equivalence lemma for `IsAsymptoticTriple`. -/
theorem isAsymptoticTriple_iff (α β f : ℝ → ℝ) (U : ℕ → ℝ → ℝ) (Utilde Uhat : ℕ → ℂ → ℂ) :
    IsAsymptoticTriple α β f U Utilde Uhat ↔
      (∀ j : ℕ, ContDiffOn ℝ ⊤ (U j) (Icc (0 : ℝ) 1)) ∧
      (∀ j : ℕ, Differentiable ℂ (Utilde j)) ∧
      (∀ j : ℕ, Differentiable ℂ (Uhat j)) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β (U 0) x = f x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β (U 1) x = 0) ∧
      (∀ j : ℕ, 2 ≤ j → ∀ x ∈ Ioo (0 : ℝ) 1,
        SturmLiouvilleOp α β (U j) x = -iteratedDeriv 4 (U (j - 2)) x) ∧
      (∀ z : ℂ, Utilde 0 z = 0) ∧
      (∀ z : ℂ, Uhat 0 z = 0) ∧
      (∀ z : ℂ, iteratedDeriv 4 (Utilde 1) z - (α 0 : ℂ) * iteratedDeriv 2 (Utilde 1) z = 0) ∧
      (∀ j : ℕ, 2 ≤ j → ∀ z : ℂ,
        iteratedDeriv 4 (Utilde j) z - (α 0 : ℂ) * iteratedDeriv 2 (Utilde j) z =
          leftLayerRHS α β Utilde j z) ∧
      (∀ z : ℂ, iteratedDeriv 4 (Uhat 1) z - (α 1 : ℂ) * iteratedDeriv 2 (Uhat 1) z = 0) ∧
      (∀ j : ℕ, 2 ≤ j → ∀ z : ℂ,
        iteratedDeriv 4 (Uhat j) z - (α 1 : ℂ) * iteratedDeriv 2 (Uhat j) z =
          rightLayerRHS α β Uhat j z) ∧
      U 0 0 = 0 ∧
      U 0 1 = 0 ∧
      (∀ j : ℕ, 1 ≤ j → (U j 0 : ℂ) = -Utilde j 0) ∧
      (∀ j : ℕ, 1 ≤ j → (U j 1 : ℂ) = -Uhat j 0) ∧
      (∀ j : ℕ, 1 ≤ j → deriv (Utilde j) 0 =
        -((derivWithin (U (j - 1)) (Icc (0 : ℝ) 1) 0 : ℝ) : ℂ)) ∧
      (∀ j : ℕ, 1 ≤ j → deriv (Uhat j) 0 =
        ((derivWithin (U (j - 1)) (Icc (0 : ℝ) 1) 1 : ℝ) : ℂ)) ∧
      (∀ j : ℕ, Tendsto (fun x : ℝ ↦ Utilde j x) atTop (nhds 0)) ∧
      (∀ j : ℕ, Tendsto (fun x : ℝ ↦ Uhat j x) atTop (nhds 0)) := by
  unfold IsAsymptoticTriple; rfl

/-- Smooth outer asymptotic expansion $u_M^S(x) = \sum_{j=0}^M \varepsilon^j U_j(x)$. -/
noncomputable def smoothExpansion (U : ℕ → ℝ → ℝ) (M : ℕ) (ε x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (M + 1), ε ^ j * U j x

/-- Definition lemma for `smoothExpansion`. -/
theorem smoothExpansion_def (U : ℕ → ℝ → ℝ) (M : ℕ) (ε x : ℝ) :
    smoothExpansion U M ε x = ∑ j ∈ Finset.range (M + 1), ε ^ j * U j x := by
  unfold smoothExpansion; rfl

/-- Left boundary-layer expansion
$\tilde{u}_M^{BL}(x) = \sum_{j=0}^{M+1} \varepsilon^j \mathrm{Re}\,\tilde{U}_j(x/\varepsilon)$. -/
noncomputable def leftLayerExpansion (Utilde : ℕ → ℂ → ℂ) (M : ℕ) (ε x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (M + 2), ε ^ j * (Utilde j ((x / ε : ℝ) : ℂ)).re

/-- Definition lemma for `leftLayerExpansion`. -/
theorem leftLayerExpansion_def (Utilde : ℕ → ℂ → ℂ) (M : ℕ) (ε x : ℝ) :
    leftLayerExpansion Utilde M ε x =
      ∑ j ∈ Finset.range (M + 2), ε ^ j * (Utilde j ((x / ε : ℝ) : ℂ)).re := by
  unfold leftLayerExpansion; rfl

/-- Literal left boundary-layer expansion summing only to $M$ as printed in eq. (`\ref{utM}`). -/
noncomputable def rawLeftLayerExpansion (Utilde : ℕ → ℂ → ℂ) (M : ℕ) (ε x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (M + 1), ε ^ j * (Utilde j ((x / ε : ℝ) : ℂ)).re

/-- Definition lemma for `rawLeftLayerExpansion`. -/
theorem rawLeftLayerExpansion_def (Utilde : ℕ → ℂ → ℂ) (M : ℕ) (ε x : ℝ) :
    rawLeftLayerExpansion Utilde M ε x =
      ∑ j ∈ Finset.range (M + 1), ε ^ j * (Utilde j ((x / ε : ℝ) : ℂ)).re := by
  unfold rawLeftLayerExpansion; rfl

/-- Right boundary-layer expansion
$\hat{u}_M^{BL}(x) = \sum_{j=0}^{M+1} \varepsilon^j \mathrm{Re}\,\hat{U}_j((1-x)/\varepsilon)$. -/
noncomputable def rightLayerExpansion (Uhat : ℕ → ℂ → ℂ) (M : ℕ) (ε x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (M + 2), ε ^ j * (Uhat j (((1 - x) / ε : ℝ) : ℂ)).re

/-- Definition lemma for `rightLayerExpansion`. -/
theorem rightLayerExpansion_def (Uhat : ℕ → ℂ → ℂ) (M : ℕ) (ε x : ℝ) :
    rightLayerExpansion Uhat M ε x =
      ∑ j ∈ Finset.range (M + 2), ε ^ j * (Uhat j (((1 - x) / ε : ℝ) : ℂ)).re := by
  unfold rightLayerExpansion; rfl

/-- Literal right boundary-layer expansion summing only to $M$ as printed in eq. (`\ref{uhM}`). -/
noncomputable def rawRightLayerExpansion (Uhat : ℕ → ℂ → ℂ) (M : ℕ) (ε x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (M + 1), ε ^ j * (Uhat j (((1 - x) / ε : ℝ) : ℂ)).re

/-- Definition lemma for `rawRightLayerExpansion`. -/
theorem rawRightLayerExpansion_def (Uhat : ℕ → ℂ → ℂ) (M : ℕ) (ε x : ℝ) :
    rawRightLayerExpansion Uhat M ε x =
      ∑ j ∈ Finset.range (M + 1), ε ^ j * (Uhat j (((1 - x) / ε : ℝ) : ℂ)).re := by
  unfold rawRightLayerExpansion; rfl

/-- Remainder term $r_M = u - (u_M^S + \tilde{u}_M^{BL} + \hat{u}_M^{BL})$
in eq. (`\ref{rM}`). -/
noncomputable def remainderExpansion (u : ℝ → ℝ) (U : ℕ → ℝ → ℝ)
    (Utilde Uhat : ℕ → ℂ → ℂ) (M : ℕ) (ε x : ℝ) : ℝ :=
  u x - (smoothExpansion U M ε x + leftLayerExpansion Utilde M ε x +
    rightLayerExpansion Uhat M ε x)

/-- Definition lemma for `remainderExpansion`. -/
theorem remainderExpansion_def (u : ℝ → ℝ) (U : ℕ → ℝ → ℝ)
    (Utilde Uhat : ℕ → ℂ → ℂ) (M : ℕ) (ε x : ℝ) :
    remainderExpansion u U Utilde Uhat M ε x =
      u x - (smoothExpansion U M ε x + leftLayerExpansion Utilde M ε x +
        rightLayerExpansion Uhat M ε x) := by
  unfold remainderExpansion; rfl

/-- Exact asymptotic decomposition identity
$u = u_M^S + \tilde{u}_M^{BL} + \hat{u}_M^{BL} + r_M$. -/
theorem decomposition_eq (u : ℝ → ℝ) (U : ℕ → ℝ → ℝ)
    (Utilde Uhat : ℕ → ℂ → ℂ) (M : ℕ) (ε x : ℝ) :
    u x = smoothExpansion U M ε x + leftLayerExpansion Utilde M ε x +
      rightLayerExpansion Uhat M ε x + remainderExpansion u U Utilde Uhat M ε x := by
  rw [remainderExpansion_def]
  ring

end

end Papers.arxiv_2311_06849
