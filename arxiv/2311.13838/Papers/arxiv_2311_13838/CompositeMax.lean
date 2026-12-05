module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Primal subgradient methods
   with predefined stepsizes", arXiv:2311.13838 (v1), https://arxiv.org/abs/2311.13838v1. Original
   paper copyright (c) 2023 Yurii Nesterov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.SionMinimax
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2311_13838.Defs
public import Papers.arxiv_2311_13838.DivergenceDelay

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Max-Type Composite Linearization and Sublevel Bregman Projections

Section 3 (`\label{sc-Conv}`, lines 478–618) of Yurii Nesterov, *Primal subgradient methods with
predefined stepsizes* (`arXiv:2311.13838v1`), formalized under standard Lean axioms. Covers the
max-type composite objective, max-linearized model, composite univariate dual step operator and
envelope derivative, Lemma 4 one-step Bregman recurrence, primal linearized sublevel Bregman
projection, Sion minimax value equality, Lemma 5 primal-dual step equivalence, Slater attainment,
and a boundary-degenerate dual non-attainment counterexample. Convergence rates (Theorem 1, Example
2, and Section 4 Theorem 2) are proved in `Papers.arxiv_2311_13838.CompositeSmoothRate`.

## Main declarations

- `Papers.arxiv_2311_13838.maxCompObj`, `Papers.arxiv_2311_13838.compositeObj`,
  `Papers.arxiv_2311_13838.maxLinearModel`: finite max-component objective, additive composite
  objective, and max-linearized model with convex minorization.
- `Papers.arxiv_2311_13838.compProxObj`, `Papers.arxiv_2311_13838.compStepPoint`,
  `Papers.arxiv_2311_13838.compStepVal`: composite univariate dual step operator and value
  function, uniqueness, Lipschitz stability, envelope derivative `hasDerivAt_compStepVal`,
  first-order optimality `variational_compStepPoint_of_exists`, and one-step Bregman recurrence
  `nesterovBregman_compStepPoint_le_of_exists`.
- `Papers.arxiv_2311_13838.sublevelBregmanProj`,
  `Papers.arxiv_2311_13838.sInf_compStepVal_sub_eq_neg_nesterovBregman`,
  `Papers.arxiv_2311_13838.compStepPoint_eq_sublevelBregmanProj_of_isMinOn`: primal linearized
  sublevel Bregman projection, Sion minimax value identity, primal-dual step equivalence, Slater
  attainment `exists_isMinOn_compStepRule_of_slater`, non-attainment counterexample
  `exists_compStepRule_no_minimizer_counterexample`, and Bregman decrease
  `nesterovBregman_sublevelBregmanProj_le_of_exists`.

## Source correspondence

- `main.tex`, Section 3 (`\label{sc-Conv}`, lines 478–618):
  - `\label{prob-Comp}` `(3.1)`, `\label{def-FMax}` `(3.2)`, linearization (lines 494–498):
    `maxCompObj`, `compositeObj`, `maxLinearModel`, `maxLinearModel_le_maxCompObj`.
  - `\label{def-Phi1}` `(3.3)`, `\label{eq-DerPhi1}` `(3.4)`, `\label{lm-Step1}` (Lemma 4,
    `\label{eq-Step1}` `(3.5)`), `\label{eq-COpt1}` `(3.6)`, `\label{met-SGM1}` `(3.7)`,
    `\label{eq-Step2}` `(3.8)`: `compProxObj`,
    `compStepPoint`, `compStepVal`, `hasDerivAt_compStepVal`,
    `variational_compStepPoint_of_exists`, `nesterovBregman_compStepPoint_le_of_exists`,
    `nesterovBregman_compStepPoint_le_sub_of_isSubgradOn`.
  - `\label{eq-Size2}` `(3.9)`, `\label{lm-Inter}` (Lemma 5, `\label{def-THat}` `(3.10)`),
    `\label{eq-DecStep}` `(3.11)`, `\label{eq-NewF}` `(3.12)`: `sublevelBregmanProj`,
    `sInf_compStepVal_sub_eq_neg_nesterovBregman`,
    `compStepPoint_eq_sublevelBregmanProj_of_isMinOn`, `exists_isMinOn_compStepRule_of_slater`,
    `exists_compStepRule_no_minimizer_counterexample`,
    `nesterovBregman_sublevelBregmanProj_le_of_exists`, `sublevelBregmanProj_mem_of_exists`.

## Formalization Notes

- **Univariate dual step attainment in `(3.9)` / Lemma 5 (`arXiv:2311.13838v1`, lines 579–606)**:
  On compact convex `dom_ψ`, the minimax value equality holds unconditionally via Sion's theorem
  and every dual minimizer `λ_k ≥ 0` maps to `sublevelBregmanProj`, whereas attainment of a finite
  dual minimizer can fail without a strict linearized Slater point
  (`exists_compStepRule_no_minimizer_counterexample`); the primal rule `(3.10)` is always
  well-defined on compact convex `dom_ψ` and satisfies `(3.11)`–`(3.12)` directly.
-/

public section

namespace Papers.arxiv_2311_13838

open Filter Finset Optimization Set
open scoped InnerProductSpace Topology

/-! ### Max-type composite objective and linearized model -/

section MaxModelBasic

variable {E : Type*} {m : ℕ} [NeZero m]

/-- Pointwise maximum `max_{i : Fin m} f i x` of a nonempty finite family of component functions. -/
noncomputable def maxCompObj (f : Fin m → E → ℝ) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i x)

theorem maxCompObj_def (f : Fin m → E → ℝ) :
    maxCompObj f = fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i x) := by rfl

@[grind =]
theorem maxCompObj_apply (f : Fin m → E → ℝ) (x : E) :
    maxCompObj f x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i x) := by rfl

/-- Each component `f i x` is bounded above by `maxCompObj f x`. -/
theorem le_maxCompObj (f : Fin m → E → ℝ) (x : E) (i : Fin m) :
    f i x ≤ maxCompObj f x :=
  Finset.le_sup' (fun j ↦ f j x) (Finset.mem_univ i)

@[simp, grind =]
theorem maxCompObj_le_iff {f : Fin m → E → ℝ} {x : E} {c : ℝ} :
    maxCompObj f x ≤ c ↔ ∀ i : Fin m, f i x ≤ c := by simp [maxCompObj_apply]

/-- Additive composite objective `F(x) = maxCompObj f x + ψ x`. -/
noncomputable def compositeObj (f : Fin m → E → ℝ) (ψ : E → ℝ) (x : E) : ℝ :=
  maxCompObj f x + ψ x

theorem compositeObj_def (f : Fin m → E → ℝ) (ψ : E → ℝ) :
    compositeObj f ψ = fun x ↦ maxCompObj f x + ψ x := by rfl

@[grind =]
theorem compositeObj_apply (f : Fin m → E → ℝ) (ψ : E → ℝ) (x : E) :
    compositeObj f ψ x = maxCompObj f x + ψ x := by rfl

end MaxModelBasic

section MaxModelTop

variable {E : Type*} [TopologicalSpace E] {m : ℕ} [NeZero m]

/-- Continuity of `maxCompObj f` on `s` when every component `f i` is continuous on `s`. -/
theorem continuousOn_maxCompObj {s : Set E} {f : Fin m → E → ℝ}
    (hf : ∀ i : Fin m, ContinuousOn (f i) s) : ContinuousOn (maxCompObj f) s := by
  have heq : maxCompObj f = Finset.univ.sup' Finset.univ_nonempty f := by
    ext x; rw [maxCompObj_apply, Finset.sup'_apply]
  exact heq ▸ ContinuousOn.finset_sup' Finset.univ_nonempty fun i _ ↦ hf i

/-- Continuity of `compositeObj f ψ` on `s` from component and regularizer continuity. -/
theorem continuousOn_compositeObj {s : Set E} {f : Fin m → E → ℝ} {ψ : E → ℝ}
    (hf : ∀ i : Fin m, ContinuousOn (f i) s) (hψ : ContinuousOn ψ s) :
    ContinuousOn (compositeObj f ψ) s :=
  (continuousOn_maxCompObj hf).add hψ

end MaxModelTop

section MaxModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} [NeZero m]

/-- Convexity of `maxCompObj f` on `s` when every component `f i` is convex on `s`. -/
theorem convexOn_maxCompObj {s : Set E} {f : Fin m → E → ℝ}
    (hf : ∀ i : Fin m, ConvexOn ℝ s (f i)) : ConvexOn ℝ s (maxCompObj f) := by
  refine ⟨(hf 0).1, fun x hx y hy a b ha hb hab ↦ maxCompObj_le_iff.mpr fun i ↦ ?_⟩
  refine ((hf i).2 hx hy ha hb hab).trans ?_
  simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_maxCompObj f x i) ha)
    (mul_le_mul_of_nonneg_left (le_maxCompObj f y i) hb)

/-- Convexity of `compositeObj f ψ` on `s` from component and regularizer convexity. -/
theorem convexOn_compositeObj {s : Set E} {f : Fin m → E → ℝ} {ψ : E → ℝ}
    (hf : ∀ i : Fin m, ConvexOn ℝ s (f i)) (hψ : ConvexOn ℝ s ψ) :
    ConvexOn ℝ s (compositeObj f ψ) :=
  (convexOn_maxCompObj hf).add hψ

/-- Max-linearized model `ℓ_{xBar}(x) = max_i (f i xBar + df i xBar (x - xBar))`. -/
noncomputable def maxLinearModel (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (xBar x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i xBar + df i xBar (x - xBar))

theorem maxLinearModel_def (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E) (xBar : E) :
    maxLinearModel f df xBar =
      fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i xBar + df i xBar (x - xBar)) := by
  rfl

@[grind =]
theorem maxLinearModel_apply (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (xBar x : E) :
    maxLinearModel f df xBar x =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i xBar + df i xBar (x - xBar)) := by
  rfl

/-- Lower bound of `maxLinearModel` by each affine component linearization. -/
theorem le_maxLinearModel (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (xBar x : E) (i : Fin m) :
    f i xBar + df i xBar (x - xBar) ≤ maxLinearModel f df xBar x :=
  Finset.le_sup' (fun j ↦ f j xBar + df j xBar (x - xBar)) (Finset.mem_univ i)

@[simp, grind =]
theorem maxLinearModel_le_iff {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {xBar x : E} {c : ℝ} :
    maxLinearModel f df xBar x ≤ c ↔ ∀ i : Fin m, f i xBar + df i xBar (x - xBar) ≤ c := by
  simp [maxLinearModel_apply]

@[simp, grind =]
theorem maxLinearModel_self (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E) (xBar : E) :
    maxLinearModel f df xBar xBar = maxCompObj f xBar := by
  simp [maxLinearModel_apply, maxCompObj_apply]

/-- Convex minorization `maxLinearModel f df xBar x ≤ maxCompObj f x` when each `df i xBar` is a
subgradient of `f i` on `dom_ψ` at `xBar` and `x ∈ dom_ψ`. -/
theorem maxLinearModel_le_maxCompObj {dom_ψ : Set E} {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {xBar x : E}
    (hsub : ∀ i : Fin m, IsSubgradOn dom_ψ (f i) (df i xBar) xBar) (hx : x ∈ dom_ψ) :
    maxLinearModel f df xBar x ≤ maxCompObj f x :=
  maxLinearModel_le_iff.mpr fun i ↦ (isSubgradOn_iff.mp (hsub i) x hx).trans (le_maxCompObj f x i)

/-- Convexity of `maxLinearModel f df xBar` on any convex set `s`. -/
theorem convexOn_maxLinearModel (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (xBar : E) {s : Set E} (hs : Convex ℝ s) :
    ConvexOn ℝ s (maxLinearModel f df xBar) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ maxLinearModel_le_iff.mpr fun i ↦ ?_⟩
  have hsub : (a • x + b • y) - xBar = a • (x - xBar) + b • (y - xBar) := by
    calc (a • x + b • y) - xBar = a • x + b • y - (a + b) • xBar := by rw [hab, one_smul]
      _ = a • (x - xBar) + b • (y - xBar) := by module
  have haff : f i xBar + df i xBar ((a • x + b • y) - xBar) =
      a * (f i xBar + df i xBar (x - xBar)) + b * (f i xBar + df i xBar (y - xBar)) := by
    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : f i xBar = (a + b) * f i xBar := by rw [hab, one_mul]
    linarith
  rw [haff]; simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_maxLinearModel f df xBar x i) ha)
    (mul_le_mul_of_nonneg_left (le_maxLinearModel f df xBar y i) hb)

/-- Global continuity of `maxLinearModel f df xBar`. -/
theorem continuous_maxLinearModel (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (xBar : E) : Continuous (maxLinearModel f df xBar) := by
  rw [← continuousOn_univ]
  have heq : maxLinearModel f df xBar =
      Finset.univ.sup' Finset.univ_nonempty (fun i x ↦ f i xBar + df i xBar (x - xBar)) := by
    ext x; rw [maxLinearModel_apply, Finset.sup'_apply]
  rw [heq]
  exact ContinuousOn.finset_sup' Finset.univ_nonempty fun i _ ↦
    (continuous_const.add ((df i xBar).continuous.comp
      (continuous_id.sub continuous_const))).continuousOn

/-- Global Lipschitz bound for `maxLinearModel f df xBar` with constant `max_i ‖df i xBar‖`. -/
theorem abs_maxLinearModel_sub_le (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (xBar x y : E) :
    |maxLinearModel f df xBar x - maxLinearModel f df xBar y| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖df i xBar‖) * ‖x - y‖ := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖df i xBar‖)
  have hle : ∀ u v : E, maxLinearModel f df xBar u - maxLinearModel f df xBar v ≤ M * ‖u - v‖ := by
    intro u v
    rw [sub_le_iff_le_add, maxLinearModel_le_iff]
    intro i
    have hv : (u - xBar) - (v - xBar) = u - v := by abel
    have hdiff : (f i xBar + df i xBar (u - xBar)) - (f i xBar + df i xBar (v - xBar)) =
        df i xBar (u - v) := by
      linarith [map_sub (df i xBar) (u - xBar) (v - xBar), congrArg (df i xBar) hv]
    have hop : df i xBar (u - v) ≤ M * ‖u - v‖ :=
      (le_abs_self _).trans <| (Real.norm_eq_abs _).symm ▸ ((df i xBar).le_opNorm (u - v)).trans
        (mul_le_mul_of_nonneg_right (Finset.le_sup' (fun j ↦ ‖df j xBar‖) (Finset.mem_univ i))
          (norm_nonneg _))
    linarith [le_maxLinearModel f df xBar v i]
  exact abs_sub_le_iff.mpr ⟨hle x y, norm_sub_rev x y ▸ hle y x⟩

end MaxModel

/-! ### Composite univariate dual step and one-step Bregman recurrence -/

section CompositeDualStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} [NeZero m]

/-- Composite proximal objective `λ * (ℓ_{xBar}(x) + ψ(x) - F(xBar)) + β_d(xBar, x)`. -/
noncomputable def compProxObj (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (ψ d : E → ℝ) (xBar : E) (lam : ℝ) (x : E) : ℝ :=
  lam * (maxLinearModel f df xBar x + ψ x - compositeObj f ψ xBar) + nesterovBregman d xBar x

theorem compProxObj_def (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (ψ d : E → ℝ) (xBar : E) (lam : ℝ) :
    compProxObj f df ψ d xBar lam =
      fun x ↦ lam * (maxLinearModel f df xBar x + ψ x - compositeObj f ψ xBar) +
        nesterovBregman d xBar x := by rfl

@[grind =]
theorem compProxObj_apply (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (ψ d : E → ℝ) (xBar : E) (lam : ℝ) (x : E) :
    compProxObj f df ψ d xBar lam x =
      lam * (maxLinearModel f df xBar x + ψ x - compositeObj f ψ xBar) +
        nesterovBregman d xBar x := by rfl

@[simp, grind =]
theorem compProxObj_self (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (ψ d : E → ℝ) (xBar : E) (lam : ℝ) :
    compProxObj f df ψ d xBar lam xBar = 0 := by simp [compProxObj_apply, compositeObj_apply]

private lemma bregmanProxObj_zero_one_eq_nesterovBregman (d : E → ℝ) (xBar : E) :
    bregmanProxObj d 0 1 xBar = nesterovBregman d xBar := by
  ext x; rw [bregmanProxObj_zero_left, one_mul, nesterovBregman_eq_bregmanDivergence]

/-- Continuity of `compProxObj` on `dom_ψ` when `ψ` and `d` are continuous on `dom_ψ`. -/
theorem continuousOn_compProxObj (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    {ψ d : E → ℝ} {dom_ψ : Set E} (xBar : E) (lam : ℝ)
    (hψ_cont : ContinuousOn ψ dom_ψ) (hd_cont : ContinuousOn d dom_ψ) :
    ContinuousOn (compProxObj f df ψ d xBar lam) dom_ψ := by
  refine (continuousOn_const.mul (((continuous_maxLinearModel f df xBar).continuousOn.add
    hψ_cont).sub continuousOn_const)).add ?_
  rw [← bregmanProxObj_zero_one_eq_nesterovBregman]
  exact continuousOn_bregmanProxObj 0 1 xBar hd_cont

/-- Unit strong convexity of `compProxObj` on `dom_ψ` for `0 ≤ lam`, convex `ψ`, and
`1`-strongly convex `d`. -/
theorem strongConvexOn_compProxObj (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    {ψ d : E → ℝ} {dom_ψ : Set E} (xBar : E) {lam : ℝ} (hlam : 0 ≤ lam)
    (hψ : ConvexOn ℝ dom_ψ ψ) (hd : StrongConvexOn dom_ψ 1 d) :
    StrongConvexOn dom_ψ 1 (compProxObj f df ψ d xBar lam) := by
  have hbreg_sc : StrongConvexOn dom_ψ 1 (nesterovBregman d xBar) := by
    rw [← bregmanProxObj_zero_one_eq_nesterovBregman]
    simpa only [one_mul] using strongConvexOn_bregmanProxObj 0 xBar hd zero_le_one
  have hmodel_conv : ConvexOn ℝ dom_ψ
      (fun x ↦ lam * (maxLinearModel f df xBar x + ψ x - compositeObj f ψ xBar)) :=
    (((convexOn_maxLinearModel f df xBar hd.1).add hψ).sub
      (concaveOn_const (compositeObj f ψ xBar) hd.1)).smul hlam
  refine ⟨hd.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hmodel_conv.2 hx hy ha hb hab
  have h2 := hbreg_sc.2 hx hy ha hb hab
  simp only [smul_eq_mul, compProxObj_apply] at h1 h2 ⊢; linarith

private lemma eq_of_isMinOn_strictConvexOn {X : Set E} {F : E → ℝ} {x₁ x₂ : E}
    (hF : StrictConvexOn ℝ X F) (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hmin₁ : IsMinOn F X x₁) (hmin₂ : IsMinOn F X x₂) : x₁ = x₂ := by
  by_contra hne
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hlt := hF.2 hx₁ hx₂ hne hhalf hhalf hsum
  simp only [smul_eq_mul] at hlt
  have h1 : F x₁ ≤ F ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) :=
    hmin₁ (hF.1 hx₁ hx₂ hhalf.le hhalf.le hsum)
  have h2 : F x₁ ≤ F x₂ := hmin₁ hx₂
  have h3 : F x₂ ≤ F x₁ := hmin₂ hx₁
  linarith

private lemma quad_growth_of_isMinOn_strongConvexOn {X : Set E} {F : E → ℝ} {z x : E}
    (hF : StrongConvexOn X 1 F) (hz : z ∈ X) (hmin : IsMinOn F X z) (hx : x ∈ X) :
    F z + (1 / 2 : ℝ) * ‖z - x‖ ^ 2 ≤ F x := by
  let A : ℝ := (1 / 2 : ℝ) * ‖z - x‖ ^ 2
  let B : ℝ := F x - F z
  suffices hAB : A ≤ B by dsimp only [A, B] at hAB; linarith
  have hB_nn : 0 ≤ B := sub_nonneg.mpr (hmin hx)
  by_contra! hlt
  have hA_pos : 0 < A := hB_nn.trans_lt hlt
  let t : ℝ := min (1 / 2) ((A - B) / (2 * A))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) (by positivity))
  have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ((min_le_left _ _).trans (by norm_num))
  have hsum : (1 - t) + t = 1 := by ring
  have hF_le : F z ≤ F ((1 - t) • z + t • x) := hmin (hF.1 hz hx h1t_nn ht_pos.le hsum)
  have hsc_ineq := hF.2 hz hx h1t_nn ht_pos.le hsum
  simp only [smul_eq_mul] at hsc_ineq
  have h1tA_le : (1 - t) * A ≤ B :=
    le_of_mul_le_mul_left (by dsimp only [A, B]; nlinarith : t * ((1 - t) * A) ≤ t * B) ht_pos
  have htA_le : t * A ≤ (A - B) / 2 := by
    have hmul := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) ((A - B) / (2 * A))) hA_pos.le
    have hA0 : A ≠ 0 := hA_pos.ne'
    have hrhs : (A - B) / (2 * A) * A = (A - B) / 2 := by field_simp
    rwa [hrhs] at hmul
  linarith

/-- Existence and uniqueness of the composite proximal minimizer on nonempty compact convex `dom_ψ`
for `0 ≤ lam`. -/
theorem existsUnique_isMinOn_compProxObj (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    {ψ d : E → ℝ} {dom_ψ : Set E} (xBar : E) {lam : ℝ} (hlam : 0 ≤ lam)
    (hcomp : IsCompact dom_ψ) (hne : dom_ψ.Nonempty)
    (hψ_cont : ContinuousOn ψ dom_ψ) (hψ_conv : ConvexOn ℝ dom_ψ ψ)
    (hd_cont : ContinuousOn d dom_ψ) (hd_sc : StrongConvexOn dom_ψ 1 d) :
    ∃! z, z ∈ dom_ψ ∧ IsMinOn (compProxObj f df ψ d xBar lam) dom_ψ z := by
  obtain ⟨z, hz, hmin⟩ :=
    hcomp.exists_isMinOn hne (continuousOn_compProxObj f df xBar lam hψ_cont hd_cont)
  refine ⟨z, ⟨hz, hmin⟩, fun y ⟨hy, hmin_y⟩ ↦ eq_of_isMinOn_strictConvexOn
    ((strongConvexOn_compProxObj f df xBar hlam hψ_conv hd_sc).strictConvexOn zero_lt_one)
    hy hz hmin_y hmin⟩

/-- Composite proximal step point `\hat T_{xBar}(lam)`, selecting a minimizer of `compProxObj` on
`dom_ψ` when one exists and defaulting to `xBar` otherwise. -/
noncomputable def compStepPoint (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (ψ d : E → ℝ) (dom_ψ : Set E) (xBar : E) (lam : ℝ) : E :=
  @dite E (∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar lam) dom_ψ z)
    (Classical.propDecidable _) Classical.choose (fun _ ↦ xBar)

theorem compStepPoint_def (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (ψ d : E → ℝ) (dom_ψ : Set E) (xBar : E) (lam : ℝ) :
    compStepPoint f df ψ d dom_ψ xBar lam =
      @dite E (∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar lam) dom_ψ z)
        (Classical.propDecidable _) Classical.choose (fun _ ↦ xBar) := by rfl

/-- Composite univariate dual value function
`\hat φ_{xBar}(lam) = lam * (F(xBar) - ℓ_{xBar}(\hat T) - ψ(\hat T)) - β_d(xBar, \hat T)`. -/
noncomputable def compStepVal (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (ψ d : E → ℝ) (dom_ψ : Set E) (xBar : E) (lam : ℝ) : ℝ :=
  lam * (compositeObj f ψ xBar -
      maxLinearModel f df xBar (compStepPoint f df ψ d dom_ψ xBar lam) -
      ψ (compStepPoint f df ψ d dom_ψ xBar lam)) -
    nesterovBregman d xBar (compStepPoint f df ψ d dom_ψ xBar lam)

theorem compStepVal_def (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (ψ d : E → ℝ) (dom_ψ : Set E) (xBar : E) (lam : ℝ) :
    compStepVal f df ψ d dom_ψ xBar lam =
      lam * (compositeObj f ψ xBar -
          maxLinearModel f df xBar (compStepPoint f df ψ d dom_ψ xBar lam) -
          ψ (compStepPoint f df ψ d dom_ψ xBar lam)) -
        nesterovBregman d xBar (compStepPoint f df ψ d dom_ψ xBar lam) := by rfl

private lemma compStepVal_eq_neg_compProxObj (f : Fin m → E → ℝ)
    (df : Fin m → E → StrongDual ℝ E) (ψ d : E → ℝ) (dom_ψ : Set E) (xBar : E) (lam : ℝ) :
    compStepVal f df ψ d dom_ψ xBar lam =
      -compProxObj f df ψ d xBar lam (compStepPoint f df ψ d dom_ψ xBar lam) := by
  rw [compStepVal_def, compProxObj_apply]; ring

/-- Membership `compStepPoint ... lam ∈ dom_ψ` whenever a minimizer exists. -/
theorem compStepPoint_mem_of_exists {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} {lam : ℝ}
    (hex : ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar lam) dom_ψ z) :
    compStepPoint f df ψ d dom_ψ xBar lam ∈ dom_ψ := by
  rw [compStepPoint_def]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec.1

/-- Optimality of `compStepPoint ... lam` on `dom_ψ` whenever a minimizer exists. -/
theorem isMinOn_compStepPoint_of_exists {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} {lam : ℝ}
    (hex : ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar lam) dom_ψ z) :
    IsMinOn (compProxObj f df ψ d xBar lam) dom_ψ (compStepPoint f df ψ d dom_ψ xBar lam) := by
  rw [compStepPoint_def]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec.2

/-- Uniqueness characterization `compStepPoint ... lam = z` under `0 ≤ lam`, convex `ψ`, and
`1`-strongly convex `d`. -/
theorem compStepPoint_eq_of_isMinOn {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {ψ d : E → ℝ} {dom_ψ : Set E} {xBar z : E} {lam : ℝ} (hlam : 0 ≤ lam)
    (hψ : ConvexOn ℝ dom_ψ ψ) (hd : StrongConvexOn dom_ψ 1 d)
    (hz : z ∈ dom_ψ) (hmin : IsMinOn (compProxObj f df ψ d xBar lam) dom_ψ z) :
    compStepPoint f df ψ d dom_ψ xBar lam = z :=
  eq_of_isMinOn_strictConvexOn
    ((strongConvexOn_compProxObj f df xBar hlam hψ hd).strictConvexOn zero_lt_one)
    (compStepPoint_mem_of_exists ⟨z, hz, hmin⟩) hz
    (isMinOn_compStepPoint_of_exists ⟨z, hz, hmin⟩) hmin

/-- Maximality bound for `compStepVal` over `x ∈ dom_ψ` whenever a minimizer exists. -/
theorem compStepVal_ge_of_exists {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} {lam : ℝ}
    (hex : ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar lam) dom_ψ z) {x : E}
    (hx : x ∈ dom_ψ) :
    lam * (compositeObj f ψ xBar - maxLinearModel f df xBar x - ψ x) -
        nesterovBregman d xBar x ≤
      compStepVal f df ψ d dom_ψ xBar lam := by
  have hle : compProxObj f df ψ d xBar lam (compStepPoint f df ψ d dom_ψ xBar lam) ≤
      compProxObj f df ψ d xBar lam x := isMinOn_compStepPoint_of_exists hex hx
  rw [compStepVal_eq_neg_compProxObj]
  rw [compProxObj_apply f df ψ d xBar lam x] at hle; linarith

/-- Supremum characterization of `compStepVal` from existence of a minimizer. -/
theorem compStepVal_eq_sSup_of_exists {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} {lam : ℝ}
    (hex : ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar lam) dom_ψ z) :
    compStepVal f df ψ d dom_ψ xBar lam =
      sSup ((fun x ↦ lam * (compositeObj f ψ xBar - maxLinearModel f df xBar x - ψ x) -
        nesterovBregman d xBar x) '' dom_ψ) := by
  let S : Set ℝ := (fun x ↦ lam * (compositeObj f ψ xBar - maxLinearModel f df xBar x - ψ x) -
    nesterovBregman d xBar x) '' dom_ψ
  have hmem : compStepVal f df ψ d dom_ψ xBar lam ∈ S :=
    ⟨compStepPoint f df ψ d dom_ψ xBar lam, compStepPoint_mem_of_exists hex,
      (compStepVal_def ..).symm⟩
  have hle : ∀ r ∈ S, r ≤ compStepVal f df ψ d dom_ψ xBar lam := by
    rintro _ ⟨x, hx, rfl⟩; exact compStepVal_ge_of_exists hex hx
  exact le_antisymm (le_csSup ⟨_, hle⟩ hmem) (csSup_le ⟨_, hmem⟩ hle)

/-- Base value `compStepPoint ... 0 = xBar` for convex `ψ` and `1`-strongly convex `d`
differentiable at `xBar ∈ dom_ψ`. -/
theorem compStepPoint_zero (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} (hψ : ConvexOn ℝ dom_ψ ψ)
    (hd : StrongConvexOn dom_ψ 1 d) (hxBar : xBar ∈ dom_ψ) (hdiff : DifferentiableAt ℝ d xBar) :
    compStepPoint f df ψ d dom_ψ xBar 0 = xBar := by
  refine compStepPoint_eq_of_isMinOn le_rfl hψ hd hxBar fun x hx ↦ ?_
  change compProxObj f df ψ d xBar 0 xBar ≤ compProxObj f df ψ d xBar 0 x
  rw [compProxObj_self, compProxObj_apply, zero_mul, zero_add]
  exact nesterovBregman_nonneg (strongConvexOn_zero.mp (hd.mono zero_le_one)) hxBar hx hdiff

/-- Base value `compStepVal ... 0 = 0` for convex `d` differentiable at `xBar ∈ dom_ψ`. -/
theorem compStepVal_zero (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} (hd : ConvexOn ℝ dom_ψ d)
    (hxBar : xBar ∈ dom_ψ) (hdiff : DifferentiableAt ℝ d xBar) :
    compStepVal f df ψ d dom_ψ xBar 0 = 0 := by
  have hex0 : ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar 0) dom_ψ z := by
    refine ⟨xBar, hxBar, fun x hx ↦ ?_⟩
    change compProxObj f df ψ d xBar 0 xBar ≤ compProxObj f df ψ d xBar 0 x
    rw [compProxObj_self, compProxObj_apply, zero_mul, zero_add]
    exact nesterovBregman_nonneg hd hxBar hx hdiff
  have hge := compStepVal_ge_of_exists hex0 hxBar
  have hnn := nesterovBregman_nonneg hd hxBar (compStepPoint_mem_of_exists hex0) hdiff
  rw [compStepVal_def] at hge ⊢
  simp only [zero_mul, zero_sub, nesterovBregman_self, neg_zero] at hge ⊢; linarith

/-- Nonnegativity `0 ≤ compStepVal ... lam` whenever `xBar ∈ dom_ψ` and a minimizer exists. -/
theorem compStepVal_nonneg {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} {lam : ℝ} (hxBar : xBar ∈ dom_ψ)
    (hex : ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar lam) dom_ψ z) :
    0 ≤ compStepVal f df ψ d dom_ψ xBar lam := by
  simpa [compositeObj_apply] using compStepVal_ge_of_exists hex hxBar

/-- Convexity of `compStepVal` on any convex set `s : Set ℝ` where minimizers exist. -/
theorem convexOn_compStepVal_of_exists {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} {s : Set ℝ} (hs : Convex ℝ s)
    (hex : ∀ lam ∈ s, ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar lam) dom_ψ z) :
    ConvexOn ℝ s (compStepVal f df ψ d dom_ψ xBar) := by
  refine ⟨hs, fun lam₁ h₁ lam₂ h₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let lam := a * lam₁ + b * lam₂
  let T := compStepPoint f df ψ d dom_ψ xBar lam
  have hT_mem : T ∈ dom_ψ := compStepPoint_mem_of_exists (hex lam (hs h₁ h₂ ha hb hab))
  have hmul₁ := mul_le_mul_of_nonneg_left (compStepVal_ge_of_exists (hex lam₁ h₁) hT_mem) ha
  have hmul₂ := mul_le_mul_of_nonneg_left (compStepVal_ge_of_exists (hex lam₂ h₂) hT_mem) hb
  have hval := compStepVal_def f df ψ d dom_ψ xBar lam
  have hcomb : (a + b) * nesterovBregman d xBar T = nesterovBregman d xBar T := by
    rw [hab, one_mul]
  change compStepVal f df ψ d dom_ψ xBar lam ≤
    a * compStepVal f df ψ d dom_ψ xBar lam₁ + b * compStepVal f df ψ d dom_ψ xBar lam₂
  dsimp only [T] at hmul₁ hmul₂ hcomb; nlinarith

/-- Supporting-hyperplane inequality for `compStepVal` between parameters `lam` and `mu` admitting
minimizers. -/
theorem mul_sub_le_compStepVal_sub_of_exists {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} {lam mu : ℝ}
    (hex_lam : ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar lam) dom_ψ z)
    (hex_mu : ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar mu) dom_ψ z) :
    (mu - lam) * (compositeObj f ψ xBar -
        maxLinearModel f df xBar (compStepPoint f df ψ d dom_ψ xBar lam) -
        ψ (compStepPoint f df ψ d dom_ψ xBar lam)) ≤
      compStepVal f df ψ d dom_ψ xBar mu - compStepVal f df ψ d dom_ψ xBar lam := by
  have hge := compStepVal_ge_of_exists hex_mu (compStepPoint_mem_of_exists hex_lam)
  rw [compStepVal_def f df ψ d dom_ψ xBar lam]; linarith

private lemma two_point_compStepPoint_sq_le {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hψ : ConvexOn ℝ dom_ψ ψ) (hd : StrongConvexOn dom_ψ 1 d)
    (hex_lam : ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar lam) dom_ψ z)
    (hex_mu : ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar mu) dom_ψ z) :
    ‖compStepPoint f df ψ d dom_ψ xBar lam - compStepPoint f df ψ d dom_ψ xBar mu‖ ^ 2 ≤
      (lam - mu) * ((maxLinearModel f df xBar (compStepPoint f df ψ d dom_ψ xBar mu) +
          ψ (compStepPoint f df ψ d dom_ψ xBar mu)) -
        (maxLinearModel f df xBar (compStepPoint f df ψ d dom_ψ xBar lam) +
          ψ (compStepPoint f df ψ d dom_ψ xBar lam))) := by
  let T₁ := compStepPoint f df ψ d dom_ψ xBar lam
  let T₂ := compStepPoint f df ψ d dom_ψ xBar mu
  have h₁ := quad_growth_of_isMinOn_strongConvexOn
    (strongConvexOn_compProxObj f df xBar hlam hψ hd)
    (compStepPoint_mem_of_exists hex_lam) (isMinOn_compStepPoint_of_exists hex_lam)
    (compStepPoint_mem_of_exists hex_mu)
  have h₂ := quad_growth_of_isMinOn_strongConvexOn
    (strongConvexOn_compProxObj f df xBar hmu hψ hd)
    (compStepPoint_mem_of_exists hex_mu) (isMinOn_compStepPoint_of_exists hex_mu)
    (compStepPoint_mem_of_exists hex_lam)
  change compProxObj f df ψ d xBar lam T₁ + (1 / 2 : ℝ) * ‖T₁ - T₂‖ ^ 2 ≤
    compProxObj f df ψ d xBar lam T₂ at h₁
  change compProxObj f df ψ d xBar mu T₂ + (1 / 2 : ℝ) * ‖T₂ - T₁‖ ^ 2 ≤
    compProxObj f df ψ d xBar mu T₁ at h₂
  rw [norm_sub_rev T₂ T₁] at h₂
  rw [compProxObj_apply, compProxObj_apply] at h₁ h₂; linarith

/-- Antitonicity of `lam ↦ maxLinearModel f df xBar (T lam) + ψ (T lam)` on `Set.Ici 0`. -/
theorem compStepPoint_model_antitone_of_exists {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hle : lam ≤ mu)
    (hψ : ConvexOn ℝ dom_ψ ψ) (hd : StrongConvexOn dom_ψ 1 d)
    (hex_lam : ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar lam) dom_ψ z)
    (hex_mu : ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar mu) dom_ψ z) :
    maxLinearModel f df xBar (compStepPoint f df ψ d dom_ψ xBar mu) +
        ψ (compStepPoint f df ψ d dom_ψ xBar mu) ≤
      maxLinearModel f df xBar (compStepPoint f df ψ d dom_ψ xBar lam) +
        ψ (compStepPoint f df ψ d dom_ψ xBar lam) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have h2 := two_point_compStepPoint_sq_le hlam hmu hψ hd hex_lam hex_mu
    have hnn : 0 ≤ (mu - lam) *
        ((maxLinearModel f df xBar (compStepPoint f df ψ d dom_ψ xBar lam) +
            ψ (compStepPoint f df ψ d dom_ψ xBar lam)) -
          (maxLinearModel f df xBar (compStepPoint f df ψ d dom_ψ xBar mu) +
            ψ (compStepPoint f df ψ d dom_ψ xBar mu))) := by
      nlinarith [sq_nonneg ‖compStepPoint f df ψ d dom_ψ xBar lam -
        compStepPoint f df ψ d dom_ψ xBar mu‖]
    linarith [nonneg_of_mul_nonneg_right hnn (sub_pos.mpr hlt)]

/-- Lipschitz continuity of `lam ↦ compStepPoint f df ψ d dom_ψ xBar lam` on `Set.Ici 0` when `ψ`
is `L_ψ`-Lipschitz on `dom_ψ` (`0 ≤ L_ψ`). -/
theorem norm_compStepPoint_sub_le_of_exists {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E}
    {lam mu L_ψ : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hL_ψ : 0 ≤ L_ψ)
    (hψ : ConvexOn ℝ dom_ψ ψ)
    (hψ_lip : ∀ x ∈ dom_ψ, ∀ y ∈ dom_ψ, |ψ x - ψ y| ≤ L_ψ * ‖x - y‖)
    (hd : StrongConvexOn dom_ψ 1 d)
    (hex_lam : ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar lam) dom_ψ z)
    (hex_mu : ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar mu) dom_ψ z) :
    ‖compStepPoint f df ψ d dom_ψ xBar lam - compStepPoint f df ψ d dom_ψ xBar mu‖ ≤
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖df i xBar‖) + L_ψ) * |lam - mu| := by
  let T₁ := compStepPoint f df ψ d dom_ψ xBar lam
  let T₂ := compStepPoint f df ψ d dom_ψ xBar mu
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖df i xBar‖) + L_ψ
  have hM_nn : 0 ≤ M := add_nonneg ((norm_nonneg (df 0 xBar)).trans
    (Finset.le_sup' (fun i ↦ ‖df i xBar‖) (Finset.mem_univ 0))) hL_ψ
  have h2 := two_point_compStepPoint_sq_le hlam hmu hψ hd hex_lam hex_mu
  have hℓ := abs_maxLinearModel_sub_le f df xBar T₂ T₁
  have hψ_b := hψ_lip T₂ (compStepPoint_mem_of_exists hex_mu)
    T₁ (compStepPoint_mem_of_exists hex_lam)
  rw [norm_sub_rev T₂ T₁] at hℓ hψ_b
  have hdiff_le : |(maxLinearModel f df xBar T₂ + ψ T₂) -
      (maxLinearModel f df xBar T₁ + ψ T₁)| ≤ M * ‖T₁ - T₂‖ := by
    have hsplit : (maxLinearModel f df xBar T₂ + ψ T₂) - (maxLinearModel f df xBar T₁ + ψ T₁) =
        (maxLinearModel f df xBar T₂ - maxLinearModel f df xBar T₁) + (ψ T₂ - ψ T₁) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by dsimp only [M]; linarith)
  have hsq : ‖T₁ - T₂‖ ^ 2 ≤ (M * |lam - mu|) * ‖T₁ - T₂‖ := by
    have h1 := (le_abs_self ((lam - mu) * ((maxLinearModel f df xBar T₂ + ψ T₂) -
      (maxLinearModel f df xBar T₁ + ψ T₁)))).trans_eq (abs_mul _ _)
    have hm := mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg (lam - mu))
    exact h2.trans (h1.trans (by linarith))
  by_cases h0 : ‖T₁ - T₂‖ = 0
  · rw [h0]; exact mul_nonneg hM_nn (abs_nonneg _)
  · exact le_of_mul_le_mul_right (by simpa only [sq] using hsq)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- Continuity of `lam ↦ compStepPoint f df ψ d dom_ψ xBar lam` within `Set.Ici 0`. -/
theorem continuousWithinAt_compStepPoint_Ici_of_exists {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} {lam : ℝ}
    (hlam : 0 ≤ lam) (hψ : ConvexOn ℝ dom_ψ ψ) (hd : StrongConvexOn dom_ψ 1 d)
    (hxBar : xBar ∈ dom_ψ) (hdiff : DifferentiableAt ℝ d xBar)
    (hex : ∀ mu : ℝ, 0 ≤ mu → ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar mu) dom_ψ z) :
    ContinuousWithinAt (compStepPoint f df ψ d dom_ψ xBar) (Set.Ici 0) lam := by
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let g : E → ℝ := fun x ↦ maxLinearModel f df xBar x + ψ x - compositeObj f ψ xBar
  let T : ℝ → E := compStepPoint f df ψ d dom_ψ xBar
  let C : ℝ := -g (T (lam + 1)) + 1
  have hg0 : g (T 0) = 0 := by
    dsimp only [g, T]
    rw [compStepPoint_zero f df hψ hd hxBar hdiff, maxLinearModel_self, compositeObj_apply]
    ring
  have hg_anti : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ b → g (T b) ≤ g (T a) := fun ha hb hab ↦ by
    have h := compStepPoint_model_antitone_of_exists ha hb hab hψ hd (hex _ ha) (hex _ hb)
    dsimp only [g, T]; linarith
  have hbound : ∀ᶠ mu in 𝓝[Set.Ici 0] lam, ‖T mu - T lam‖ ≤ Real.sqrt (C * |mu - lam|) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_le_nhds (by linarith : lam < lam + 1))] with mu hmu hmu1
    have hmu0 : 0 ≤ mu := hmu
    have h2 := two_point_compStepPoint_sq_le hmu0 hlam hψ hd (hex mu hmu0) (hex lam hlam)
    have hdiff_g : |g (T lam) - g (T mu)| ≤ C := abs_le.mpr
      ⟨by dsimp only [C]; linarith [hg_anti hlam (by linarith) (by linarith : lam ≤ lam + 1),
            hg0 ▸ hg_anti le_rfl hmu0 hmu0],
       by dsimp only [C]; linarith [hg_anti hmu0 (by linarith) hmu1,
            hg0 ▸ hg_anti le_rfl hlam hlam]⟩
    have hrew : (maxLinearModel f df xBar (T lam) + ψ (T lam)) -
        (maxLinearModel f df xBar (T mu) + ψ (T mu)) = g (T lam) - g (T mu) := by
      dsimp only [g]; ring
    rw [hrew] at h2
    have hsq : ‖T mu - T lam‖ ^ 2 ≤ C * |mu - lam| := by
      have h1 := (le_abs_self ((mu - lam) * (g (T lam) - g (T mu)))).trans_eq (abs_mul _ _)
      have hm := mul_le_mul_of_nonneg_left hdiff_g (abs_nonneg (mu - lam))
      exact h2.trans (h1.trans (by linarith))
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hcont : Continuous (fun mu : ℝ ↦ Real.sqrt (C * |mu - lam|)) := by fun_prop
  have h0 : Real.sqrt (C * |lam - lam|) = 0 := by simp
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
    (h0 ▸ tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto lam))

/-- Right-sided envelope derivative of `compStepVal` within `Set.Ici 0`: for `0 ≤ lam`,
`\hat φ_{xBar}'(lam) = -(ℓ_{xBar}(\hat T_{xBar}(lam)) + ψ(\hat T_{xBar}(lam)) - F(xBar))`. -/
theorem hasDerivWithinAt_compStepVal_Ici_of_exists {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} {lam : ℝ}
    (hlam : 0 ≤ lam) (hψ_conv : ConvexOn ℝ dom_ψ ψ)
    (hψ_cont : ContinuousWithinAt ψ dom_ψ (compStepPoint f df ψ d dom_ψ xBar lam))
    (hd : StrongConvexOn dom_ψ 1 d) (hxBar : xBar ∈ dom_ψ) (hdiff : DifferentiableAt ℝ d xBar)
    (hex : ∀ mu : ℝ, 0 ≤ mu → ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar mu) dom_ψ z) :
    HasDerivWithinAt (compStepVal f df ψ d dom_ψ xBar)
      (-(maxLinearModel f df xBar (compStepPoint f df ψ d dom_ψ xBar lam) +
        ψ (compStepPoint f df ψ d dom_ψ xBar lam) - compositeObj f ψ xBar))
      (Set.Ici 0) lam := by
  let φ := compStepVal f df ψ d dom_ψ xBar
  let T := compStepPoint f df ψ d dom_ψ xBar
  let D : E → ℝ := fun x ↦ compositeObj f ψ xBar - maxLinearModel f df xBar x - ψ x
  have hD_eq : -(maxLinearModel f df xBar (T lam) + ψ (T lam) - compositeObj f ψ xBar) =
      D (T lam) := by dsimp only [D]; ring
  rw [hD_eq, hasDerivWithinAt_iff_tendsto_slope]
  have hT_tend : Tendsto T (𝓝[Set.Ici 0 \ {lam}] lam) (𝓝[dom_ψ] (T lam)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuousWithinAt_compStepPoint_Ici_of_exists hlam hψ_conv hd hxBar hdiff hex).mono
        sdiff_subset,
       eventually_nhdsWithin_of_forall fun mu hmu ↦ compStepPoint_mem_of_exists (hex mu hmu.1)⟩
  have hD_tend : Tendsto (fun mu ↦ D (T mu)) (𝓝[Set.Ici 0 \ {lam}] lam) (𝓝 (D (T lam))) :=
    ((continuousWithinAt_const.sub
      (continuous_maxLinearModel f df xBar).continuousAt.continuousWithinAt).sub
      hψ_cont).tendsto.comp hT_tend
  have hlow : ∀ᶠ mu in 𝓝[Set.Ici 0 \ {lam}] lam,
      min (D (T lam)) (D (T mu)) ≤ slope φ lam mu := by
    refine eventually_nhdsWithin_of_forall fun mu ⟨hmu0, hne⟩ ↦ ?_
    have hsup1 := mul_sub_le_compStepVal_sub_of_exists (hex lam hlam) (hex mu hmu0)
    have hsup2 := mul_sub_le_compStepVal_sub_of_exists (hex mu hmu0) (hex lam hlam)
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show mu ≠ lam from hne) with hlt | hgt
    · exact (min_le_right _ _).trans ((le_div_iff_of_neg (sub_neg.mpr hlt)).mpr
        (by dsimp only [φ, D, T]; linarith))
    · exact (min_le_left _ _).trans ((le_div_iff₀ (sub_pos.mpr hgt)).mpr
        (by dsimp only [φ, D, T]; linarith))
  have hupp : ∀ᶠ mu in 𝓝[Set.Ici 0 \ {lam}] lam,
      slope φ lam mu ≤ max (D (T lam)) (D (T mu)) := by
    refine eventually_nhdsWithin_of_forall fun mu ⟨hmu0, hne⟩ ↦ ?_
    have hsup1 := mul_sub_le_compStepVal_sub_of_exists (hex lam hlam) (hex mu hmu0)
    have hsup2 := mul_sub_le_compStepVal_sub_of_exists (hex mu hmu0) (hex lam hlam)
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show mu ≠ lam from hne) with hlt | hgt
    · exact ((div_le_iff_of_neg (sub_neg.mpr hlt)).mpr (by dsimp only [φ, D, T]; linarith)).trans
        (le_max_left _ _)
    · exact ((div_le_iff₀ (sub_pos.mpr hgt)).mpr (by dsimp only [φ, D, T]; linarith)).trans
        (le_max_right _ _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [min_self] using (tendsto_const_nhds (x := D (T lam))).min hD_tend)
    (by simpa only [max_self] using (tendsto_const_nhds (x := D (T lam))).max hD_tend) hlow hupp

/-- Compact-domain envelope derivative of `compStepVal` within `Set.Ici 0` for `0 ≤ lam`. -/
theorem hasDerivWithinAt_compStepVal_Ici (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} {lam : ℝ} (hlam : 0 ≤ lam)
    (hcomp : IsCompact dom_ψ) (hψ_cont : ContinuousOn ψ dom_ψ) (hψ_conv : ConvexOn ℝ dom_ψ ψ)
    (hd_cont : ContinuousOn d dom_ψ) (hd_sc : StrongConvexOn dom_ψ 1 d)
    (hxBar : xBar ∈ dom_ψ) (hdiff : DifferentiableAt ℝ d xBar) :
    HasDerivWithinAt (compStepVal f df ψ d dom_ψ xBar)
      (-(maxLinearModel f df xBar (compStepPoint f df ψ d dom_ψ xBar lam) +
        ψ (compStepPoint f df ψ d dom_ψ xBar lam) - compositeObj f ψ xBar))
      (Set.Ici 0) lam := by
  have hex_all : ∀ mu : ℝ, 0 ≤ mu → ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar mu) dom_ψ z :=
    fun mu _ ↦ hcomp.exists_isMinOn ⟨xBar, hxBar⟩
      (continuousOn_compProxObj f df xBar mu hψ_cont hd_cont)
  exact hasDerivWithinAt_compStepVal_Ici_of_exists hlam hψ_conv
    (hψ_cont _ (compStepPoint_mem_of_exists (hex_all lam hlam))) hd_sc hxBar hdiff hex_all

/-- Compact-domain two-sided envelope derivative of `compStepVal` at `0 < lam`. -/
theorem hasDerivAt_compStepVal (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} {lam : ℝ} (hlam : 0 < lam)
    (hcomp : IsCompact dom_ψ) (hψ_cont : ContinuousOn ψ dom_ψ) (hψ_conv : ConvexOn ℝ dom_ψ ψ)
    (hd_cont : ContinuousOn d dom_ψ) (hd_sc : StrongConvexOn dom_ψ 1 d)
    (hxBar : xBar ∈ dom_ψ) (hdiff : DifferentiableAt ℝ d xBar) :
    HasDerivAt (compStepVal f df ψ d dom_ψ xBar)
      (-(maxLinearModel f df xBar (compStepPoint f df ψ d dom_ψ xBar lam) +
        ψ (compStepPoint f df ψ d dom_ψ xBar lam) - compositeObj f ψ xBar)) lam :=
  (hasDerivWithinAt_compStepVal_Ici f df hlam.le hcomp hψ_cont hψ_conv hd_cont hd_sc hxBar
    hdiff).hasDerivAt (Ici_mem_nhds hlam)

/-- First-order variational optimality inequality for `compStepPoint`: for every `x ∈ dom_ψ` and
`0 ≤ lam`, `0 ≤ (Dd(T) - Dd(xBar))(x - T) + lam * (ℓ_{xBar}(x) + ψ(x) - ℓ_{xBar}(T) - ψ(T))`. -/
theorem variational_compStepPoint_of_exists {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} {lam : ℝ}
    (hlam : 0 ≤ lam) (hψ : ConvexOn ℝ dom_ψ ψ)
    (hex : ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar lam) dom_ψ z)
    (hdiff : DifferentiableAt ℝ d (compStepPoint f df ψ d dom_ψ xBar lam))
    {x : E} (hx : x ∈ dom_ψ) :
    0 ≤ (fderiv ℝ d (compStepPoint f df ψ d dom_ψ xBar lam) - fderiv ℝ d xBar)
        (x - compStepPoint f df ψ d dom_ψ xBar lam) +
      lam * (maxLinearModel f df xBar x + ψ x -
        maxLinearModel f df xBar (compStepPoint f df ψ d dom_ψ xBar lam) -
        ψ (compStepPoint f df ψ d dom_ψ xBar lam)) := by
  let T := compStepPoint f df ψ d dom_ψ xBar lam
  have hT_mem : T ∈ dom_ψ := compStepPoint_mem_of_exists hex
  have hmin : IsMinOn (compProxObj f df ψ d xBar lam) dom_ψ T :=
    isMinOn_compStepPoint_of_exists hex
  let h : E → ℝ := fun y ↦ maxLinearModel f df xBar y + ψ y
  have hh_conv : ConvexOn ℝ dom_ψ h := (convexOn_maxLinearModel f df xBar hψ.1).add hψ
  let g : ℝ → ℝ := fun t ↦ d (T + t • (x - T))
  have hg_deriv : HasDerivAt g (fderiv ℝ d T (x - T)) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ T + t • (x - T)) (x - T) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - T)).const_add T
    have hdT : HasFDerivAt d (fderiv ℝ d T) (T + (0 : ℝ) • (x - T)) := by
      simpa using hdiff.hasFDerivAt
    exact hdT.comp_hasDerivAt 0 hline
  have hslope : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 (fderiv ℝ d T (x - T))) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hg_deriv.hasDerivWithinAt
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      fderiv ℝ d xBar (x - T) - lam * (h x - h T) ≤ slope g 0 t := by
    refine mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
    have hz_eq : T + t • (x - T) = (1 - t) • T + t • x := by module
    have hz_mem : T + t • (x - T) ∈ dom_ψ := by
      rw [hz_eq]; exact hψ.1 hT_mem hx (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have hopt : compProxObj f df ψ d xBar lam T ≤
        compProxObj f df ψ d xBar lam (T + t • (x - T)) := hmin hz_mem
    have hcvx : h (T + t • (x - T)) ≤ (1 - t) * h T + t * h x := by
      rw [hz_eq]
      simpa only [smul_eq_mul] using hh_conv.2 hT_mem hx (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have hlin : lam * (h (T + t • (x - T)) - h T) ≤ t * (lam * (h x - h T)) := by
      have hm := mul_le_mul_of_nonneg_left (by linarith : h (T + t • (x - T)) - h T ≤
        t * (h x - h T)) hlam
      linarith
    have hbreg : nesterovBregman d xBar (T + t • (x - T)) - nesterovBregman d xBar T =
        d (T + t • (x - T)) - d T - t * fderiv ℝ d xBar (x - T) := by
      rw [nesterovBregman_def, nesterovBregman_def]
      have hvec : T + t • (x - T) - xBar = (T - xBar) + t • (x - T) := by abel
      rw [hvec, map_add, map_smul, smul_eq_mul]; ring
    have hcomp_diff : compProxObj f df ψ d xBar lam (T + t • (x - T)) -
        compProxObj f df ψ d xBar lam T =
        lam * (h (T + t • (x - T)) - h T) +
          (nesterovBregman d xBar (T + t • (x - T)) - nesterovBregman d xBar T) := by
      simp only [compProxObj_apply, h]; ring
    change fderiv ℝ d xBar (x - T) - lam * (h x - h T) ≤ slope g 0 t
    rw [slope_def_field, sub_zero, le_div_iff₀ ht.1]
    simp only [g, zero_smul, add_zero]; linarith
  have hlim := ge_of_tendsto hslope hbound
  simp only [sub_apply]; dsimp only [h] at hlim; linarith

/-- One-step Bregman recurrence for `compStepPoint`: for `x ∈ dom_ψ`,
`β_d(\hat T_{xBar}(lam), x) ≤ β_d(xBar, x) + lam * (ℓ_{xBar}(x) + ψ(x) - F(xBar)) +
  \hat φ_{xBar}(lam)`. -/
theorem nesterovBregman_compStepPoint_le_of_exists {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} {lam : ℝ}
    (hlam : 0 ≤ lam) (hψ : ConvexOn ℝ dom_ψ ψ)
    (hex : ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar lam) dom_ψ z)
    (hdiff : DifferentiableAt ℝ d (compStepPoint f df ψ d dom_ψ xBar lam))
    {x : E} (hx : x ∈ dom_ψ) :
    nesterovBregman d (compStepPoint f df ψ d dom_ψ xBar lam) x ≤
      nesterovBregman d xBar x +
        lam * (maxLinearModel f df xBar x + ψ x - compositeObj f ψ xBar) +
        compStepVal f df ψ d dom_ψ xBar lam := by
  have hvi := variational_compStepPoint_of_exists hlam hψ hex hdiff hx
  have h3 := nesterovBregman_three_point d xBar (compStepPoint f df ψ d dom_ψ xBar lam) x
  rw [compStepVal_def]; linarith

/-- Composite subgradient one-step Bregman recurrence: when each `df i xBar` is a subgradient of
`f i` on `dom_ψ` at `xBar` and `compositeObj f ψ x_star ≤ F_star`,
`β_d(\hat T_{xBar}(lam), x_star) ≤ β_d(xBar, x_star) +
  (\hat φ_{xBar}(lam) - lam * (F(xBar) - F_star))`. -/
theorem nesterovBregman_compStepPoint_le_sub_of_isSubgradOn {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {ψ d : E → ℝ} {dom_ψ : Set E} {xBar x_star : E}
    {lam F_star : ℝ} (hlam : 0 ≤ lam) (hψ : ConvexOn ℝ dom_ψ ψ)
    (hsub : ∀ i : Fin m, IsSubgradOn dom_ψ (f i) (df i xBar) xBar)
    (hex : ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d xBar lam) dom_ψ z)
    (hdiff : DifferentiableAt ℝ d (compStepPoint f df ψ d dom_ψ xBar lam))
    (hx_star : x_star ∈ dom_ψ) (hopt : compositeObj f ψ x_star ≤ F_star) :
    nesterovBregman d (compStepPoint f df ψ d dom_ψ xBar lam) x_star ≤
      nesterovBregman d xBar x_star +
        (compStepVal f df ψ d dom_ψ xBar lam - lam * (compositeObj f ψ xBar - F_star)) := by
  have hstep := nesterovBregman_compStepPoint_le_of_exists hlam hψ hex hdiff hx_star
  have h1 := maxLinearModel_le_maxCompObj hsub hx_star
  rw [compositeObj_apply] at hopt
  have hm := mul_le_mul_of_nonneg_left (by linarith :
    maxLinearModel f df xBar x_star + ψ x_star - compositeObj f ψ xBar ≤
      F_star - compositeObj f ψ xBar) hlam
  linarith

end CompositeDualStep

/-! ### Step-size rule `(3.9)`, sublevel Bregman projection `(3.10)`, and Sion minimax -/

section SublevelProj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} [NeZero m]

/-- Linearized composite sublevel set `{x ∈ dom_ψ | ℓ_{xBar}(x) + ψ(x) ≤ F_star}`. -/
def compLinearSublevel (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (ψ : E → ℝ) (dom_ψ : Set E) (xBar : E) (F_star : ℝ) : Set E :=
  {x ∈ dom_ψ | maxLinearModel f df xBar x + ψ x ≤ F_star}

theorem compLinearSublevel_def (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (ψ : E → ℝ) (dom_ψ : Set E) (xBar : E) (F_star : ℝ) :
    compLinearSublevel f df ψ dom_ψ xBar F_star =
      {x ∈ dom_ψ | maxLinearModel f df xBar x + ψ x ≤ F_star} := by rfl

@[simp, grind =]
theorem mem_compLinearSublevel_iff {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {ψ : E → ℝ} {dom_ψ : Set E} {xBar x : E} {F_star : ℝ} :
    x ∈ compLinearSublevel f df ψ dom_ψ xBar F_star ↔
      x ∈ dom_ψ ∧ maxLinearModel f df xBar x + ψ x ≤ F_star := by rfl

/-- Convexity of `compLinearSublevel` when `ψ` is convex on `dom_ψ`. -/
theorem convex_compLinearSublevel (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    {ψ : E → ℝ} {dom_ψ : Set E} (xBar : E) (F_star : ℝ) (hψ : ConvexOn ℝ dom_ψ ψ) :
    Convex ℝ (compLinearSublevel f df ψ dom_ψ xBar F_star) :=
  ((convexOn_maxLinearModel f df xBar hψ.1).add hψ).convex_le F_star

/-- Compactness of `compLinearSublevel` when `dom_ψ` is compact and `ψ` is continuous on `dom_ψ`. -/
theorem isCompact_compLinearSublevel (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    {ψ : E → ℝ} {dom_ψ : Set E} (xBar : E) (F_star : ℝ)
    (hcomp : IsCompact dom_ψ) (hψ_cont : ContinuousOn ψ dom_ψ) :
    IsCompact (compLinearSublevel f df ψ dom_ψ xBar F_star) := by
  have hcont : ContinuousOn (fun x ↦ maxLinearModel f df xBar x + ψ x) dom_ψ :=
    (continuous_maxLinearModel f df xBar).continuousOn.add hψ_cont
  rw [isCompact_iff_compactSpace] at hcomp
  have hclosed : IsClosed {z : dom_ψ | maxLinearModel f df xBar z.1 + ψ z.1 ≤ F_star} :=
    isClosed_le (continuousOn_iff_continuous_domRestrict.mp hcont) continuous_const
  have heq : compLinearSublevel f df ψ dom_ψ xBar F_star =
      Subtype.val '' {z : dom_ψ | maxLinearModel f df xBar z.1 + ψ z.1 ≤ F_star} := by
    ext x; simp only [mem_compLinearSublevel_iff, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨hx, hle⟩ ↦ ⟨x, hx, hle, rfl⟩, fun ⟨_, hx, hle, rfl⟩ ↦ ⟨hx, hle⟩⟩
  exact heq ▸ hclosed.isCompact.image continuous_subtype_val

/-- Primal linearized sublevel Bregman projection `\hat T(xBar)`,
minimizing `x ↦ β_d(xBar, x)` over `compLinearSublevel f df ψ dom_ψ xBar F_star` and defaulting to
`xBar` when no minimizer exists. -/
noncomputable def sublevelBregmanProj (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (ψ d : E → ℝ) (dom_ψ : Set E) (xBar : E) (F_star : ℝ) : E :=
  bregmanProx (compLinearSublevel f df ψ dom_ψ xBar F_star) d 0 1 xBar

theorem sublevelBregmanProj_def (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (ψ d : E → ℝ) (dom_ψ : Set E) (xBar : E) (F_star : ℝ) :
    sublevelBregmanProj f df ψ d dom_ψ xBar F_star =
      bregmanProx (compLinearSublevel f df ψ dom_ψ xBar F_star) d 0 1 xBar := by rfl

/-- Membership and linearized sublevel feasibility of `sublevelBregmanProj` from
existence of a minimizer. -/
theorem sublevelBregmanProj_mem_of_exists {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} {F_star : ℝ}
    (hex : ∃ z ∈ compLinearSublevel f df ψ dom_ψ xBar F_star,
      IsMinOn (nesterovBregman d xBar) (compLinearSublevel f df ψ dom_ψ xBar F_star) z) :
    sublevelBregmanProj f df ψ d dom_ψ xBar F_star ∈ dom_ψ ∧
      maxLinearModel f df xBar (sublevelBregmanProj f df ψ d dom_ψ xBar F_star) +
        ψ (sublevelBregmanProj f df ψ d dom_ψ xBar F_star) ≤ F_star := by
  rw [← mem_compLinearSublevel_iff, sublevelBregmanProj_def]
  exact bregmanProx_mem_of_exists (by rwa [bregmanProxObj_zero_one_eq_nesterovBregman])

/-- Optimality of `sublevelBregmanProj` on `compLinearSublevel` from existence of a minimizer. -/
theorem isMinOn_sublevelBregmanProj_of_exists {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} {F_star : ℝ}
    (hex : ∃ z ∈ compLinearSublevel f df ψ dom_ψ xBar F_star,
      IsMinOn (nesterovBregman d xBar) (compLinearSublevel f df ψ dom_ψ xBar F_star) z) :
    IsMinOn (nesterovBregman d xBar) (compLinearSublevel f df ψ dom_ψ xBar F_star)
      (sublevelBregmanProj f df ψ d dom_ψ xBar F_star) := by
  rw [sublevelBregmanProj_def, ← bregmanProxObj_zero_one_eq_nesterovBregman]
  exact isMinOn_bregmanProx_of_exists (by rwa [bregmanProxObj_zero_one_eq_nesterovBregman])

/-- Uniqueness characterization `sublevelBregmanProj ... = z` under convex `ψ` and `1`-strongly
convex `d` on `dom_ψ`. -/
theorem sublevelBregmanProj_eq_of_isMinOn {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {ψ d : E → ℝ} {dom_ψ : Set E} {xBar z : E} {F_star : ℝ}
    (hψ : ConvexOn ℝ dom_ψ ψ) (hd : StrongConvexOn dom_ψ 1 d)
    (hz : z ∈ compLinearSublevel f df ψ dom_ψ xBar F_star)
    (hmin : IsMinOn (nesterovBregman d xBar) (compLinearSublevel f df ψ dom_ψ xBar F_star) z) :
    sublevelBregmanProj f df ψ d dom_ψ xBar F_star = z := by
  rw [sublevelBregmanProj_def]
  have hd_sub : StrongConvexOn (compLinearSublevel f df ψ dom_ψ xBar F_star) 1 d :=
    ⟨convex_compLinearSublevel f df xBar F_star hψ,
      fun _ hx _ hy a b ha hb hab ↦ hd.2 hx.1 hy.1 ha hb hab⟩
  exact bregmanProx_eq_of_isMinOn hd_sub zero_lt_one zero_lt_one hz
    (by rwa [bregmanProxObj_zero_one_eq_nesterovBregman])

/-- Fixed-point property `sublevelBregmanProj ... = xBar` whenever
`compositeObj f ψ xBar ≤ F_star`. -/
theorem sublevelBregmanProj_eq_self_of_le {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} {F_star : ℝ}
    (hψ : ConvexOn ℝ dom_ψ ψ) (hd : StrongConvexOn dom_ψ 1 d)
    (hxBar : xBar ∈ dom_ψ) (hdiff : DifferentiableAt ℝ d xBar)
    (hle : compositeObj f ψ xBar ≤ F_star) :
    sublevelBregmanProj f df ψ d dom_ψ xBar F_star = xBar := by
  have hx_mem : xBar ∈ compLinearSublevel f df ψ dom_ψ xBar F_star := by
    rw [mem_compLinearSublevel_iff, maxLinearModel_self, ← compositeObj_apply]
    exact ⟨hxBar, hle⟩
  refine sublevelBregmanProj_eq_of_isMinOn hψ hd hx_mem fun x hx ↦ ?_
  change nesterovBregman d xBar xBar ≤ nesterovBregman d xBar x
  rw [nesterovBregman_self]
  exact nesterovBregman_nonneg (strongConvexOn_zero.mp (hd.mono zero_le_one)) hxBar hx.1 hdiff

/-- Existence of a minimizer on `compLinearSublevel` for compact `dom_ψ` whenever the sublevel set
is nonempty. -/
theorem exists_isMinOn_sublevelBregman (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    {ψ d : E → ℝ} {dom_ψ : Set E} (xBar : E) (F_star : ℝ)
    (hcomp : IsCompact dom_ψ) (hψ_cont : ContinuousOn ψ dom_ψ) (hd_cont : ContinuousOn d dom_ψ)
    (hne : (compLinearSublevel f df ψ dom_ψ xBar F_star).Nonempty) :
    ∃ z ∈ compLinearSublevel f df ψ dom_ψ xBar F_star,
      IsMinOn (nesterovBregman d xBar) (compLinearSublevel f df ψ dom_ψ xBar F_star) z := by
  refine (isCompact_compLinearSublevel f df xBar F_star hcomp hψ_cont).exists_isMinOn hne ?_
  rw [← bregmanProxObj_zero_one_eq_nesterovBregman]
  exact (continuousOn_bregmanProxObj 0 1 xBar hd_cont).mono fun _ h ↦ h.1

/-- Bregman Fejér decrease directly for `sublevelBregmanProj`:
for any `x_star ∈ compLinearSublevel f df ψ dom_ψ xBar F_star`,
`β_d(sublevelBregmanProj ..., x_star) ≤ β_d(xBar, x_star) - β_d(xBar, sublevelBregmanProj ...)`. -/
theorem nesterovBregman_sublevelBregmanProj_le_of_exists {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {ψ d : E → ℝ} {dom_ψ : Set E} {xBar x_star : E}
    {F_star : ℝ} (hψ : ConvexOn ℝ dom_ψ ψ) (hd : ConvexOn ℝ dom_ψ d)
    (hex : ∃ z ∈ compLinearSublevel f df ψ dom_ψ xBar F_star,
      IsMinOn (nesterovBregman d xBar) (compLinearSublevel f df ψ dom_ψ xBar F_star) z)
    (hdiff : DifferentiableAt ℝ d (sublevelBregmanProj f df ψ d dom_ψ xBar F_star))
    (hx_star : x_star ∈ compLinearSublevel f df ψ dom_ψ xBar F_star) :
    nesterovBregman d (sublevelBregmanProj f df ψ d dom_ψ xBar F_star) x_star ≤
      nesterovBregman d xBar x_star -
        nesterovBregman d xBar (sublevelBregmanProj f df ψ d dom_ψ xBar F_star) := by
  let S := compLinearSublevel f df ψ dom_ψ xBar F_star
  have hd_S : ConvexOn ℝ S d :=
    hd.subset (fun _ h ↦ h.1) (convex_compLinearSublevel f df xBar F_star hψ)
  have hex' : ∃ z ∈ S, IsMinOn (bregmanProxObj d 0 1 xBar) S z := by
    rwa [bregmanProxObj_zero_one_eq_nesterovBregman]
  have h3 := bregman_three_point_prox_le hd_S zero_le_one
    (bregmanProx_mem_of_exists hex') hx_star (isMinOn_bregmanProx_of_exists hex')
    (by simpa [sublevelBregmanProj_def, S] using hdiff)
  simp only [zero_apply, one_mul,
    ← nesterovBregman_eq_bregmanDivergence] at h3
  rw [sublevelBregmanProj_def]; dsimp only [S] at h3; linarith

/-- Sion minimax value equality for the composite step-size objective: on compact convex `dom_ψ`
with `xBar ∈ dom_ψ` and `d` differentiable at `xBar`, both `sInf` and `⨅` over `lam ∈ Set.Ici 0` of
`compStepVal ... lam - lam * (F(xBar) - F_star)` equal
`-nesterovBregman d xBar (sublevelBregmanProj ...)`. -/
theorem sInf_compStepVal_sub_eq_neg_nesterovBregman (f : Fin m → E → ℝ)
    (df : Fin m → E → StrongDual ℝ E) {ψ d : E → ℝ} {dom_ψ : Set E} {xBar : E} (F_star : ℝ)
    (hcomp : IsCompact dom_ψ) (hψ_cont : ContinuousOn ψ dom_ψ) (hψ_conv : ConvexOn ℝ dom_ψ ψ)
    (hd_cont : ContinuousOn d dom_ψ) (hd_conv : ConvexOn ℝ dom_ψ d)
    (hxBar : xBar ∈ dom_ψ) (hdiff : DifferentiableAt ℝ d xBar)
    (hne_sub : (compLinearSublevel f df ψ dom_ψ xBar F_star).Nonempty) :
    sInf ((fun lam ↦ compStepVal f df ψ d dom_ψ xBar lam -
        lam * (compositeObj f ψ xBar - F_star)) '' Set.Ici (0 : ℝ)) =
      -nesterovBregman d xBar (sublevelBregmanProj f df ψ d dom_ψ xBar F_star) ∧
    (⨅ lam ∈ Set.Ici (0 : ℝ),
        (compStepVal f df ψ d dom_ψ xBar lam - lam * (compositeObj f ψ xBar - F_star))) =
      -nesterovBregman d xBar (sublevelBregmanProj f df ψ d dom_ψ xBar F_star) := by
  let L : ℝ → E → ℝ := fun lam x ↦
    -nesterovBregman d xBar x + lam * (F_star - maxLinearModel f df xBar x - ψ x)
  let Φ : ℝ → ℝ := fun lam ↦
    compStepVal f df ψ d dom_ψ xBar lam - lam * (compositeObj f ψ xBar - F_star)
  let P := sublevelBregmanProj f df ψ d dom_ψ xBar F_star
  obtain ⟨z₀, hz₀⟩ := hne_sub
  have hY_ne : dom_ψ.Nonempty := ⟨z₀, hz₀.1⟩
  have hex_P := exists_isMinOn_sublevelBregman f df xBar F_star hcomp hψ_cont hd_cont ⟨z₀, hz₀⟩
  have hP_mem := sublevelBregmanProj_mem_of_exists hex_P
  have hP_min := isMinOn_sublevelBregmanProj_of_exists hex_P
  have hbreg_cont : ContinuousOn (nesterovBregman d xBar) dom_ψ := by
    rw [← bregmanProxObj_zero_one_eq_nesterovBregman]
    exact continuousOn_bregmanProxObj 0 1 xBar hd_cont
  have hbreg_conv : ConvexOn ℝ dom_ψ (nesterovBregman d xBar) := by
    rw [← bregmanProxObj_zero_one_eq_nesterovBregman]
    exact convexOn_bregmanProxObj 0 xBar hd_conv zero_le_one
  have hsion := iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn (X := Set.Ici (0 : ℝ)) (Y := dom_ψ)
    (L := L) hY_ne hψ_conv.1 hcomp
    (fun y _ ↦ (continuous_const.add (continuous_id.mul continuous_const)).continuousOn)
    (fun y _ ↦ ⟨convex_Ici 0, fun a _ b _ u v _ _ huv ↦ by
      simp only [L, smul_eq_mul]
      have h1 : -nesterovBregman d xBar y = (u + v) * (-nesterovBregman d xBar y) := by
        rw [huv, one_mul]
      linarith⟩)
    (fun lam _ ↦ hbreg_cont.neg.add <| continuousOn_const.mul <|
      (continuousOn_const.sub (continuous_maxLinearModel f df xBar).continuousOn).sub hψ_cont)
    (fun lam hlam ↦ hbreg_conv.neg.add <|
      (((concaveOn_const F_star hψ_conv.1).sub
        (convexOn_maxLinearModel f df xBar hψ_conv.1)).sub hψ_conv).smul hlam)
  have hinner_sup : ∀ lam : ℝ, (⨆ y ∈ dom_ψ, (L lam y : EReal)) = (Φ lam : EReal) := by
    intro lam
    have hex_lam := hcomp.exists_isMinOn hY_ne
      (continuousOn_compProxObj f df xBar lam hψ_cont hd_cont)
    refine le_antisymm (iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_)
      (le_iSup₂_of_le (compStepPoint f df ψ d dom_ψ xBar lam)
        (compStepPoint_mem_of_exists hex_lam) (EReal.coe_le_coe_iff.mpr ?_))
    · have hge := compStepVal_ge_of_exists hex_lam hy
      dsimp only [L, Φ]; linarith
    · dsimp only [L, Φ]; rw [compStepVal_def]; linarith
  have hinner_inf : ∀ y ∈ dom_ψ, (⨅ lam ∈ Set.Ici (0 : ℝ), (L lam y : EReal)) =
      if maxLinearModel f df xBar y + ψ y ≤ F_star then (-nesterovBregman d xBar y : EReal)
      else ⊥ := by
    intro y _
    split_ifs with hle
    · refine le_antisymm (iInf₂_le_of_le 0 le_rfl (EReal.coe_le_coe_iff.mpr ?_))
        (le_iInf₂ fun lam hlam ↦ EReal.coe_le_coe_iff.mpr ?_)
      · dsimp only [L]; linarith
      · dsimp only [L]; linarith [mul_nonneg hlam (by linarith :
          0 ≤ F_star - maxLinearModel f df xBar y - ψ y)]
    · push Not at hle
      rw [eq_bot_iff]
      by_contra! hgt
      set q : EReal := ⨅ lam ∈ Set.Ici (0 : ℝ), (L lam y : EReal) with hq_def
      have hq_lt_top : q < ⊤ := lt_of_le_of_lt (iInf₂_le 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0))
        (EReal.coe_lt_top (L 0 y))
      cases hq : q with
      | bot => rw [hq] at hgt; exact lt_irrefl ⊥ hgt
      | top => rw [hq] at hq_lt_top; exact lt_irrefl ⊤ hq_lt_top
      | coe r =>
          let δ : ℝ := maxLinearModel f df xBar y + ψ y - F_star
          have hδ : 0 < δ := by dsimp only [δ]; linarith
          let lam : ℝ := max 0 ((-nesterovBregman d xBar y - r + 1) / δ)
          have hlam0 : lam ∈ Set.Ici (0 : ℝ) := le_max_left _ _
          have hmul := mul_le_mul_of_nonneg_right (le_max_right 0
            ((-nesterovBregman d xBar y - r + 1) / δ)) hδ.le
          rw [div_mul_cancel₀ _ hδ.ne'] at hmul
          have hle_lam : (r : EReal) ≤ (L lam y : EReal) := by
            rw [← hq, hq_def]
            exact iInf₂_le (f := fun lam (_ : lam ∈ Set.Ici (0 : ℝ)) ↦ (L lam y : EReal))
              lam hlam0
          have hlt_r : L lam y < r := by dsimp only [L, δ] at hmul ⊢; linarith
          linarith [EReal.coe_le_coe_iff.mp hle_lam]
  have hlhs_ereal : (⨆ y ∈ dom_ψ, ⨅ lam ∈ Set.Ici (0 : ℝ), (L lam y : EReal)) =
      ((-nesterovBregman d xBar P : ℝ) : EReal) := by
    refine le_antisymm (iSup₂_le fun y hy ↦ ?_) (le_iSup₂_of_le P hP_mem.1 ?_)
    · rw [hinner_inf y hy]; split_ifs with hle
      · exact EReal.coe_le_coe_iff.mpr (neg_le_neg (hP_min ⟨hy, hle⟩))
      · exact bot_le
    · rw [hinner_inf P hP_mem.1]; split_ifs with hle
      · exact le_rfl
      · exact (hle hP_mem.2).elim
  have hrhs_eq : (⨅ lam ∈ Set.Ici (0 : ℝ), (Φ lam : EReal)) =
      ((-nesterovBregman d xBar P : ℝ) : EReal) := by
    calc (⨅ lam ∈ Set.Ici (0 : ℝ), (Φ lam : EReal))
        = ⨅ lam ∈ Set.Ici (0 : ℝ), ⨆ y ∈ dom_ψ, (L lam y : EReal) :=
          iInf_congr fun lam ↦ iInf_congr fun _ ↦ (hinner_sup lam).symm
      _ = ⨆ y ∈ dom_ψ, ⨅ lam ∈ Set.Ici (0 : ℝ), (L lam y : EReal) := hsion.symm
      _ = ((-nesterovBregman d xBar P : ℝ) : EReal) := hlhs_ereal
  have hΦ_ge : ∀ lam ∈ Set.Ici (0 : ℝ), -nesterovBregman d xBar P ≤ Φ lam := fun lam hlam ↦
    EReal.coe_le_coe_iff.mp (hrhs_eq.symm.trans_le (iInf₂_le lam hlam))
  have hbdd_Φ : BddBelow (Φ '' Set.Ici (0 : ℝ)) :=
    ⟨-nesterovBregman d xBar P, by rintro _ ⟨lam, hlam, rfl⟩; exact hΦ_ge lam hlam⟩
  have hsInf_eq : sInf (Φ '' Set.Ici (0 : ℝ)) = -nesterovBregman d xBar P := by
    refine le_antisymm ?_ (le_csInf ⟨Φ 0, 0, le_rfl, rfl⟩
      (by rintro _ ⟨lam, hlam, rfl⟩; exact hΦ_ge lam hlam))
    by_contra! hgt
    have hle_ereal : ((sInf (Φ '' Set.Ici (0 : ℝ)) : ℝ) : EReal) ≤
        ⨅ lam ∈ Set.Ici (0 : ℝ), (Φ lam : EReal) :=
      le_iInf₂ fun lam hlam ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd_Φ ⟨lam, hlam, rfl⟩)
    rw [hrhs_eq] at hle_ereal; linarith [EReal.coe_le_coe_iff.mp hle_ereal]
  refine ⟨hsInf_eq, ?_⟩
  have hP_nonpos : -nesterovBregman d xBar P ≤ 0 :=
    neg_nonpos.mpr (nesterovBregman_nonneg hd_conv hxBar hP_mem.1 hdiff)
  have hrow_ge : ∀ lam : ℝ, -nesterovBregman d xBar P ≤ ⨅ (_ : lam ∈ Set.Ici (0 : ℝ)), Φ lam := by
    intro lam
    by_cases hlam : lam ∈ Set.Ici (0 : ℝ)
    · rw [ciInf_pos hlam]; exact hΦ_ge lam hlam
    · have hemp : IsEmpty (lam ∈ Set.Ici (0 : ℝ)) := ⟨hlam⟩
      rw [Real.iInf_of_isEmpty]; exact hP_nonpos
  refine le_antisymm ?_ (le_ciInf hrow_ge)
  rw [← hsInf_eq]
  refine le_csInf ⟨Φ 0, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact (ciInf_le ⟨-nesterovBregman d xBar P, by rintro _ ⟨mu, rfl⟩; exact hrow_ge mu⟩
    lam).trans_eq (ciInf_pos hlam)

/-- Primal-dual step equivalence: whenever `lam_k ∈ Set.Ici 0` minimizes
`lam ↦ compStepVal ... lam - lam * (F(x_k) - F_star)` on `Set.Ici 0`, the composite dual step
`compStepPoint ... x_k lam_k` equals `sublevelBregmanProj ... x_k F_star`. -/
theorem compStepPoint_eq_sublevelBregmanProj_of_isMinOn {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {ψ d : E → ℝ} {dom_ψ : Set E} {x_k : E}
    {F_star lam_k : ℝ} (hlam_k : 0 ≤ lam_k) (hψ_conv : ConvexOn ℝ dom_ψ ψ)
    (hψ_cont : ContinuousWithinAt ψ dom_ψ (compStepPoint f df ψ d dom_ψ x_k lam_k))
    (hd : StrongConvexOn dom_ψ 1 d) (hx_k : x_k ∈ dom_ψ) (hdiff : DifferentiableAt ℝ d x_k)
    (hex : ∀ mu : ℝ, 0 ≤ mu → ∃ z ∈ dom_ψ, IsMinOn (compProxObj f df ψ d x_k mu) dom_ψ z)
    (hmin_lam : IsMinOn (fun lam ↦ compStepVal f df ψ d dom_ψ x_k lam -
        lam * (compositeObj f ψ x_k - F_star)) (Set.Ici (0 : ℝ)) lam_k) :
    compStepPoint f df ψ d dom_ψ x_k lam_k =
      sublevelBregmanProj f df ψ d dom_ψ x_k F_star := by
  let T := compStepPoint f df ψ d dom_ψ x_k lam_k
  let Φ : ℝ → ℝ := fun lam ↦
    compStepVal f df ψ d dom_ψ x_k lam - lam * (compositeObj f ψ x_k - F_star)
  let D_val : ℝ := F_star - maxLinearModel f df x_k T - ψ T
  have hT_dom : T ∈ dom_ψ := compStepPoint_mem_of_exists (hex lam_k hlam_k)
  have hΦ_deriv : HasDerivWithinAt Φ D_val (Set.Ici 0) lam_k := by
    have hd1 := hasDerivWithinAt_compStepVal_Ici_of_exists hlam_k hψ_conv hψ_cont hd hx_k
      hdiff hex
    have hd2 : HasDerivWithinAt (fun lam : ℝ ↦ lam * (compositeObj f ψ x_k - F_star))
        (compositeObj f ψ x_k - F_star) (Set.Ici 0) lam_k := by
      simpa using (hasDerivWithinAt_id lam_k (Set.Ici (0 : ℝ))).mul_const
        (compositeObj f ψ x_k - F_star)
    exact (hd1.sub hd2).congr_deriv (by dsimp only [D_val, T]; ring)
  have hD_nn : 0 ≤ D_val := by
    have hslope : Tendsto (slope Φ lam_k) (𝓝[>] lam_k) (𝓝 D_val) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
        (hΦ_deriv.mono fun mu (hmu : lam_k < mu) ↦ hlam_k.trans hmu.le)
    refine ge_of_tendsto hslope (eventually_nhdsWithin_of_forall fun mu (hmu : lam_k < mu) ↦ ?_)
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmin_lam (hlam_k.trans hmu.le))) (sub_pos.mpr hmu).le
  have hT_sub : T ∈ compLinearSublevel f df ψ dom_ψ x_k F_star :=
    ⟨hT_dom, by dsimp only [D_val] at hD_nn; linarith⟩
  have hcomp_zero : lam_k * D_val = 0 := by
    rcases eq_or_lt_of_le hlam_k with rfl | hpos
    · simp
    · have htwo : HasDerivAt Φ D_val lam_k := hΦ_deriv.hasDerivAt (Ici_mem_nhds hpos)
      have hloc : IsLocalMin Φ lam_k := hmin_lam.isLocalMin (Ici_mem_nhds hpos)
      have hd0 : D_val = 0 := htwo.deriv.symm.trans hloc.deriv_eq_zero
      rw [hd0, mul_zero]
  refine (sublevelBregmanProj_eq_of_isMinOn hψ_conv hd hT_sub fun x hx ↦ ?_).symm
  change nesterovBregman d x_k T ≤ nesterovBregman d x_k x
  have hopt := isMinOn_compStepPoint_of_exists (hex lam_k hlam_k) hx.1
  change compProxObj f df ψ d x_k lam_k T ≤ compProxObj f df ψ d x_k lam_k x at hopt
  rw [compProxObj_apply, compProxObj_apply] at hopt
  have hmul_np : lam_k * (maxLinearModel f df x_k x + ψ x - F_star) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam_k (by linarith [hx.2])
  have hrewT : lam_k * (maxLinearModel f df x_k T + ψ T - compositeObj f ψ x_k) =
      lam_k * (F_star - compositeObj f ψ x_k) - lam_k * D_val := by dsimp only [D_val]; ring
  have hrewx : lam_k * (maxLinearModel f df x_k x + ψ x - compositeObj f ψ x_k) =
      lam_k * (F_star - compositeObj f ψ x_k) +
        lam_k * (maxLinearModel f df x_k x + ψ x - F_star) := by ring
  linarith

/-- Existence of a dual step-size minimizer `lam_k ≥ 0` whenever either
`compositeObj f ψ x_k ≤ F_star` or a strict linearized Slater point exists. -/
theorem exists_isMinOn_compStepRule_of_slater (f : Fin m → E → ℝ)
    (df : Fin m → E → StrongDual ℝ E) {ψ d : E → ℝ} {dom_ψ : Set E} {x_k : E} (F_star : ℝ)
    (hcomp : IsCompact dom_ψ) (hψ_cont : ContinuousOn ψ dom_ψ) (hψ_conv : ConvexOn ℝ dom_ψ ψ)
    (hd_cont : ContinuousOn d dom_ψ) (hd_sc : StrongConvexOn dom_ψ 1 d)
    (hx_k : x_k ∈ dom_ψ) (hdiff : DifferentiableAt ℝ d x_k)
    (hslater : compositeObj f ψ x_k ≤ F_star ∨
      ∃ xHat ∈ dom_ψ, maxLinearModel f df x_k xHat + ψ xHat < F_star) :
    ∃ lam_k ∈ Set.Ici (0 : ℝ),
      IsMinOn (fun lam ↦ compStepVal f df ψ d dom_ψ x_k lam -
        lam * (compositeObj f ψ x_k - F_star)) (Set.Ici (0 : ℝ)) lam_k := by
  let Φ : ℝ → ℝ := fun lam ↦
    compStepVal f df ψ d dom_ψ x_k lam - lam * (compositeObj f ψ x_k - F_star)
  have hd_conv : ConvexOn ℝ dom_ψ d := strongConvexOn_zero.mp (hd_sc.mono zero_le_one)
  have hΦ0 : Φ 0 = 0 := by simp [Φ, compStepVal_zero f df hd_conv hx_k hdiff]
  rcases hslater with hfeas | ⟨xHat, hxHat, hstrict⟩
  · refine ⟨0, le_rfl, fun lam (hlam : 0 ≤ lam) ↦ ?_⟩
    change Φ 0 ≤ Φ lam; rw [hΦ0]
    have hnn := compStepVal_nonneg hx_k
      (hcomp.exists_isMinOn ⟨x_k, hx_k⟩ (continuousOn_compProxObj f df x_k lam hψ_cont hd_cont))
    have hmul : lam * (compositeObj f ψ x_k - F_star) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam (by linarith)
    dsimp only [Φ]; linarith
  · let δ : ℝ := F_star - maxLinearModel f df x_k xHat - ψ xHat
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    let M : ℝ := max 0 (nesterovBregman d x_k xHat / δ)
    have hM0 : 0 ≤ M := le_max_left _ _
    have hΦ_Ici : ContinuousOn Φ (Set.Ici 0) := fun lam (hlam : 0 ≤ lam) ↦ by
      have hd1 := hasDerivWithinAt_compStepVal_Ici f df hlam hcomp hψ_cont hψ_conv hd_cont hd_sc
        hx_k hdiff
      have hd2 : HasDerivWithinAt (fun mu : ℝ ↦ mu * (compositeObj f ψ x_k - F_star))
          (compositeObj f ψ x_k - F_star) (Set.Ici 0) lam := by
        simpa using (hasDerivWithinAt_id lam (Set.Ici (0 : ℝ))).mul_const
          (compositeObj f ψ x_k - F_star)
      exact (hd1.sub hd2).continuousWithinAt
    obtain ⟨lam_k, hlam_mem, hmin_Icc⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hM0⟩ (hΦ_Ici.mono Icc_subset_Ici_self)
    refine ⟨lam_k, hlam_mem.1, fun lam (hlam : 0 ≤ lam) ↦ ?_⟩
    by_cases hleM : lam ≤ M
    · exact hmin_Icc ⟨hlam, hleM⟩
    · push Not at hleM
      have h0_le : Φ lam_k ≤ 0 := hΦ0 ▸ hmin_Icc ⟨le_rfl, hM0⟩
      have hge_hat := compStepVal_ge_of_exists
        (hcomp.exists_isMinOn ⟨x_k, hx_k⟩ (continuousOn_compProxObj f df x_k lam hψ_cont hd_cont))
        hxHat
      have hmul := mul_lt_mul_of_pos_right ((le_max_right 0 _).trans_lt hleM) hδ
      rw [div_mul_cancel₀ _ hδ.ne'] at hmul
      change Φ lam_k ≤ Φ lam; dsimp only [Φ, δ] at hmul ⊢; linarith

end SublevelProj

section CounterexampleNoMinimizer

/-- Boundary-degenerate non-attainment counterexample for the dual composite step-size objective:
on `EuclideanSpace ℝ (Fin 2)` with `dom_ψ = Metric.closedBall 0 1`, `ψ = 0`, `m = 1`,
`f 0 x = 1 - x 0`, `d x = (1 / 2) * ‖x‖ ^ 2`, `F_star = 0`, and `x_0 = (0, 1)`, the dual objective
equals `√(lam ^ 2 + 1) - lam - 1` for all `lam ≥ 0` and has no minimizer in `Set.Ici 0`. -/
theorem exists_compStepRule_no_minimizer_counterexample :
    let dom_ψ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let f : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ 1 - x.ofLp 0
    let df : Fin 1 → EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun _ _ ↦ innerSL ℝ (WithLp.toLp 2 ![-1, 0])
    let d : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let x_0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    IsCompact dom_ψ ∧ Convex ℝ dom_ψ ∧ x_0 ∈ dom_ψ ∧ StrongConvexOn dom_ψ 1 d ∧
      (∀ i : Fin 1, IsSubgradOn dom_ψ (f i) (df i x_0) x_0) ∧
      (∀ lam : ℝ, 0 ≤ lam →
        compStepVal f df ψ d dom_ψ x_0 lam - lam * (compositeObj f ψ x_0 - 0) =
          Real.sqrt (lam ^ 2 + 1) - lam - 1) ∧
      ¬ ∃ lam ∈ Set.Ici (0 : ℝ),
        IsMinOn (fun mu ↦ compStepVal f df ψ d dom_ψ x_0 mu -
          mu * (compositeObj f ψ x_0 - 0)) (Set.Ici (0 : ℝ)) lam := by
  intro dom_ψ ψ f df d x_0
  have hcomp : IsCompact dom_ψ := ProperSpace.isCompact_closedBall 0 1
  have hconv_dom : Convex ℝ dom_ψ := convex_closedBall 0 1
  have hnorm2 : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
    intro v; rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hx0_mem : x_0 ∈ dom_ψ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x_0‖ ^ 2 = 1 := by rw [hnorm2]; simp [x_0]
    exact (abs_le_of_sq_le_sq' (by linarith) zero_le_one).2
  have hd_sc : StrongConvexOn dom_ψ 1 d := strongConvexOn_half_norm_sq hconv_dom
  have hlin_eval : ∀ x : EuclideanSpace ℝ (Fin 2),
      maxLinearModel f df x_0 x = 1 - x.ofLp 0 := by
    intro x; rw [maxLinearModel_apply]
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
    simp only [huniv, Finset.sup'_singleton, f, df, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      x_0, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hF_x0 : compositeObj f ψ x_0 = 1 := by
    rw [compositeObj_apply, maxCompObj_apply]; simp [f, ψ, x_0]
  have hsub : ∀ i : Fin 1, IsSubgradOn dom_ψ (f i) (df i x_0) x_0 := by
    intro i; rw [isSubgradOn_iff]; intro y _
    fin_cases i
    simp only [f, df, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, x_0, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  have hval : ∀ lam : ℝ, 0 ≤ lam →
      compStepVal f df ψ d dom_ψ x_0 lam - lam * (compositeObj f ψ x_0 - 0) =
        Real.sqrt (lam ^ 2 + 1) - lam - 1 := by
    intro lam hlam
    let R : ℝ := Real.sqrt (lam ^ 2 + 1)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR_sq : R ^ 2 = lam ^ 2 + 1 := Real.sq_sqrt (by positivity)
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![lam / R, 1 / R]
    have hz_sq : ‖z‖ ^ 2 = 1 := by
      rw [hnorm2]; simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hR0 : R ≠ 0 := hR_pos.ne'
      field_simp; linarith [hR_sq]
    have hz_mem : z ∈ dom_ψ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (abs_le_of_sq_le_sq' (by linarith [hz_sq]) zero_le_one).2
    have hprox_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
        compProxObj f df ψ d x_0 lam x =
          -lam * x.ofLp 0 - x.ofLp 1 + (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) := by
      intro x
      rw [compProxObj_apply, hlin_eval x, hF_x0, nesterovBregman_half_norm_sq, hnorm2 (x_0 - x),
        hnorm2 x]
      simp only [x_0, ψ, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    have hz_min : IsMinOn (compProxObj f df ψ d x_0 lam) dom_ψ z := by
      intro x hx
      change compProxObj f df ψ d x_0 lam z ≤ compProxObj f df ψ d x_0 lam x
      rw [hprox_eq z, hprox_eq x, hz_sq]
      have hx_norm_le : ‖x‖ ≤ 1 := by simpa [dom_ψ, Metric.mem_closedBall, dist_zero_right] using hx
      have hcs : |lam * x.ofLp 0 + x.ofLp 1| ^ 2 ≤ (R * ‖x‖) ^ 2 := by
        rw [sq_abs, mul_pow, hR_sq, hnorm2 x]
        nlinarith [sq_nonneg (lam * x.ofLp 1 - x.ofLp 0)]
      have hlin_x : lam * x.ofLp 0 + x.ofLp 1 ≤ R * ‖x‖ :=
        (le_abs_self _).trans ((abs_le_of_sq_le_sq' hcs (mul_nonneg hR_pos.le (norm_nonneg x))).2)
      have hz_val : -lam * z.ofLp 0 - z.ofLp 1 = -R := by
        simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hR0 : R ≠ 0 := hR_pos.ne'
        field_simp; linarith [hR_sq]
      rw [hz_val]
      have hR_ge1 : 1 ≤ R :=
        (abs_le_of_sq_le_sq' (by linarith [hR_sq, sq_nonneg lam] : 1 ^ 2 ≤ R ^ 2) hR_pos.le).2
      nlinarith [sq_nonneg (1 - ‖x‖)]
    have hT_eq : compStepPoint f df ψ d dom_ψ x_0 lam = z :=
      compStepPoint_eq_of_isMinOn hlam (convexOn_const 0 hconv_dom) hd_sc hz_mem hz_min
    rw [compStepVal_eq_neg_compProxObj, hT_eq, hprox_eq z, hz_sq, hF_x0]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hR0 : R ≠ 0 := hR_pos.ne'
    field_simp; linarith [hR_sq]
  refine ⟨hcomp, hconv_dom, hx0_mem, hd_sc, hsub, hval, ?_⟩
  rintro ⟨lam, hlam, hmin⟩
  have hlam0 : 0 ≤ lam := hlam
  have hlam1 : (lam + 1 : ℝ) ∈ Set.Ici 0 := by change 0 ≤ lam + 1; linarith
  have h1 := hmin hlam1
  change compStepVal f df ψ d dom_ψ x_0 lam - lam * (compositeObj f ψ x_0 - 0) ≤
    compStepVal f df ψ d dom_ψ x_0 (lam + 1) - (lam + 1) * (compositeObj f ψ x_0 - 0) at h1
  rw [hval lam hlam0, hval (lam + 1) (by linarith)] at h1
  let a : ℝ := Real.sqrt (lam ^ 2 + 1)
  let b : ℝ := Real.sqrt ((lam + 1) ^ 2 + 1)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = lam ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = (lam + 1) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hab : a < b := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  change a - lam - 1 ≤ b - (lam + 1) - 1 at h1
  have hab1 : a + 1 ≤ b := by linarith
  have hab1_sq : (a + 1) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) hab1 2
  have ha_le_lam : a ≤ lam := by linarith
  have ha_le_sq : a ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ ha_pos.le ha_le_lam 2
  linarith

end CounterexampleNoMinimizer

end Papers.arxiv_2311_13838
