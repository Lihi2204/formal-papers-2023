module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanaa Zitane, Delfim F. M. Torres, "Finite
   time stability of tempered fractional systems with time delays", arXiv:2311.06608,
   https://arxiv.org/abs/2311.06608, DOI: https://doi.org/10.1016/j.chaos.2023.114265. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.Tempered

import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Delayed Tempered Fractional Equations, Mild Solutions, and Finite-Time Stability

Formalizes the delayed tempered fractional differential equations, solution concepts, Volterra
equivalence, Picard–Mittag-Leffler existence and uniqueness theory, and finite-time stability
definitions of Section 3.0 of Hanaa Zitane and Delfim F. M. Torres, *Finite time stability of
tempered fractional systems with time delays* (`arXiv:2311.06608v1`,
`Zitane_Torres-rv3.tex`), generalized to arbitrary normed and
Banach spaces over $\mathbb{R}$ with bounded linear state and delay operators
$A, B : E \to_L E$.

## Main declarations

- `Papers.arxiv_2311_06608.norm_history_apply_le`,
  `Papers.arxiv_2311_06608.norm_history_zero_le`,
  `Papers.arxiv_2311_06608.norm_history_eq_sSup`: pointwise and supremum norm characterizations on
  the
  initial-history space $C([-\tau, 0], E)$.
- `Papers.arxiv_2311_06608.tfsForcing`, `Papers.arxiv_2311_06608.IsMildSolution`,
  `Papers.arxiv_2311_06608.IsCaputoSolution`,
  `Papers.arxiv_2311_06608.IsClassicalSolution`: forcing operator and mild (Volterra),
  Caputo–Dzhrbashyan,
  and classical $C^1([0, T]; E)$ Caputo solution predicates for delayed tempered fractional
  equations, together with
  `Papers.arxiv_2311_06608.IsMildSolution.eq_exp_smul_add_temperedRLIntegral` and
  `Papers.arxiv_2311_06608.IsMildSolution.eq_exp_smul_riemannLiouvilleIntegral`.
- `Papers.arxiv_2311_06608.IsClassicalSolution.isCaputoSolution`,
  `Papers.arxiv_2311_06608.IsClassicalSolution.isMildSolution`,
  `Papers.arxiv_2311_06608.isCaputoSolution_iff_isMildSolution`,
  `Papers.arxiv_2311_06608.exists_mildSolution_not_contDiffOn_and_temperedCaputoDeriv_zero_ne`:
  classical-to-
  Caputo–Dzhrbashyan-to-mild hierarchy, exact equivalence of Caputo–Dzhrbashyan and mild solutions
  for continuous forcing, and an explicit scalar delayed counterexample showing that mild solutions
  for smooth constant initial histories need not belong to $C^1([0, T]; \mathbb{R})$ or satisfy the
  pointwise differential equation at $t = 0^+$.
- `Papers.arxiv_2311_06608.IsTrajectoryLipschitz`,
  `Papers.arxiv_2311_06608.isTrajectoryLipschitz_iff_pointwise`,
  `Papers.arxiv_2311_06608.isMildSolution_eqOn_Icc_of_temperedRLIntegrable`,
  `Papers.arxiv_2311_06608.isMildSolution_eqOn_Icc`,
  `Papers.arxiv_2311_06608.exists_isMildSolution`,
  `Papers.arxiv_2311_06608.existsUnique_continuousMap_isMildSolution`,
  `Papers.arxiv_2311_06608.exists_isCaputoSolution`: trajectory-level and pointwise Lipschitz
  conditions,
  uniqueness on $[-\tau, T]$ via the fractional Gronwall inequality, and global existence and
  uniqueness via a contracting iterate of the Volterra Picard operator.
- `Papers.arxiv_2311_06608.IsFiniteTimeStable`,
  `Papers.arxiv_2311_06608.IsFiniteTimeStable.norm_lt_of_isClassicalSolution`,
  `Papers.arxiv_2311_06608.IsFiniteTimeStable.xi_le_eps`: finite-time stability with respect to
  $(\xi, \varepsilon, [0, T])$, transfer to classical solutions, and necessity of
  $\xi \le \varepsilon$ on nontrivial Banach spaces.

## Source correspondence

- Section 3.0, initial-history norm (`Zitane_Torres-rv3.tex`, lines 341–343):
  `norm_history_apply_le`, `norm_history_zero_le`, `norm_history_eq_sSup`.
- Equations `\label{system2}` and `\label{system1}` (`Zitane_Torres-rv3.tex`, lines 317–345):
  `tfsForcing`, `tfsForcing_def`, `tfsForcing_zero_nonlinearity`, `IsCaputoSolution`,
  `IsClassicalSolution`.
- Definition 3 and Remarks 3–4 (`Zitane_Torres-rv3.tex`, lines 350–380):
  `IsFiniteTimeStable`, `IsFiniteTimeStable.norm_lt_of_isClassicalSolution`,
  `IsFiniteTimeStable.xi_le_eps`, `isMildSolution_zero_rho`, `isClassicalSolution_zero_rho`.
- Lemma 4 with `\label{system-2}` and `\label{condLipch}`
  (`Zitane_Torres-rv3.tex`, lines 385–420): `IsMildSolution`,
  `IsMildSolution.eq_exp_smul_add_temperedRLIntegral`,
  `IsMildSolution.eq_exp_smul_riemannLiouvilleIntegral`, `IsClassicalSolution.isCaputoSolution`,
  `IsClassicalSolution.isMildSolution`, `isCaputoSolution_iff_isMildSolution`,
  `IsTrajectoryLipschitz`, `isTrajectoryLipschitz_iff_pointwise`, `isMildSolution_eqOn_Icc`,
  `exists_isMildSolution`, `existsUnique_continuousMap_isMildSolution`, `exists_isCaputoSolution`.

## Formalization Notes

- **Regularity in Lemma 4 and Definition 2**: Definition 2
  defines the Caputo tempered fractional derivative ${}^T D_a^{\alpha, \rho} v$ for
  $v \in C^1([a, b], \mathbb{R})$, whereas Lemma 4 states that $y : [-\tau, T] \to \mathbb{R}^n$
  solves `\eqref{system2}` if and only if it satisfies the Volterra integral equation
  `\eqref{system-2}`. Even for the linear homogeneous delayed equation with $\alpha = \rho = 1/2$,
  $\tau = T = 1$, $A = 0$, $B = I$, and smooth constant history $\omega \equiv 1$, the unique
  mild solution $y(t) = \mathrm{e}^{-t/2}(1 + t^{1/2}/\Gamma(3/2))$ on $[0, 1]$ has an unbounded
  right derivative at $t = 0$ ($y \notin C^1([0, 1])$) and fails the pointwise Caputo equation at
  $t = 0$ (`exists_mildSolution_not_contDiffOn_and_temperedCaputoDeriv_zero_ne`). The exact
  continuous Volterra equivalence holds on $(0, T)$ for the Caputo–Dzhrbashyan tempered fractional
  derivative (`isCaputoSolution_iff_isMildSolution`), while every $C^1([0, T]; E)$ classical
  solution is both a Caputo–Dzhrbashyan solution and a mild solution
  (`IsClassicalSolution.isCaputoSolution`, `IsClassicalSolution.isMildSolution`).
- **Dummy integration variable in `\eqref{system-2}`**: Equation `\eqref{system-2}` writes
  ${}^T I_0^{\alpha, \rho} \mathrm{e}^{-\rho s}[A y(t) + B y(t - \tau) +
  f(t, y(t), y(t - \tau))]$, reusing the outer variable $t$ inside the integrand; as confirmed by
  the explicit integral expansions in the proofs of Theorems 1 and 2 (lines 465–470 and 664–669),
  the intended integrand is $s \mapsto \mathrm{e}^{-\rho s}[A y(s) + B y(s - \tau) +
  f(s, y(s), y(s - \tau))]$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2311_06608

/-! ### 1. Continuous Initial History Norm Helpers -/

section HistoryNorm

variable {E : Type*} [NormedAddCommGroup E]

/-- Pointwise norm bound on an initial history $\omega \in C([-\tau, 0], E)$:
$\|\omega(t)\| \le \|\omega\|$ for every $t \in [-\tau, 0]$. -/
theorem norm_history_apply_le {τ : ℝ} (ω : C(Icc (-τ) 0, E)) (t : Icc (-τ) 0) :
    ‖ω t‖ ≤ ‖ω‖ :=
  ω.norm_coe_le_norm t

/-- Norm bound at $t = 0$ on an initial history $\omega \in C([-\tau, 0], E)$ for $\tau \ge 0$:
$\|\omega(0)\| \le \|\omega\|$. -/
theorem norm_history_zero_le {τ : ℝ} (hτ : 0 ≤ τ) (ω : C(Icc (-τ) 0, E)) :
    ‖ω ⟨0, ⟨by linarith, le_rfl⟩⟩‖ ≤ ‖ω‖ :=
  norm_history_apply_le ω ⟨0, ⟨by linarith, le_rfl⟩⟩

/-- Supremum characterization of the uniform norm on $C([-\tau, 0], E)$ when $\tau \ge 0$:
$\|\omega\| = \sup_{t \in [-\tau, 0]} \|\omega(t)\|$. -/
theorem norm_history_eq_sSup {τ : ℝ} (hτ : 0 ≤ τ) (ω : C(Icc (-τ) 0, E)) :
    ‖ω‖ = sSup (Set.range fun t : Icc (-τ) 0 ↦ ‖ω t‖) := by
  have hne : Nonempty (Icc (-τ) 0) := ⟨⟨0, ⟨by linarith, le_rfl⟩⟩⟩
  have hbdd : BddAbove (Set.range fun t : Icc (-τ) 0 ↦ ‖ω t‖) :=
    ⟨‖ω‖, by rintro _ ⟨t, rfl⟩; exact norm_history_apply_le ω t⟩
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le_of_nonempty]
    exact fun t ↦ le_csSup hbdd ⟨t, rfl⟩
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact norm_history_apply_le ω t)

end HistoryNorm

/-! ### 2. Delayed Tempered Fractional Forcing and Solution Predicates -/

section SolutionDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Untempered right-hand side forcing
$A(y(t)) + B(y(t - \tau)) + f(t, y(t), y(t - \tau))$ of a delayed tempered fractional
differential equation on a real normed space $E$. -/
noncomputable def tfsForcing (A B : E →L[ℝ] E) (f : ℝ → E → E → E) (τ : ℝ) (y : ℝ → E)
    (t : ℝ) : E :=
  A (y t) + B (y (t - τ)) + f t (y t) (y (t - τ))

/-- Definitional unfolding of `Papers.arxiv_2311_06608.tfsForcing`. -/
lemma tfsForcing_def (A B : E →L[ℝ] E) (f : ℝ → E → E → E) (τ : ℝ) (y : ℝ → E) (t : ℝ) :
    tfsForcing A B f τ y t = A (y t) + B (y (t - τ)) + f t (y t) (y (t - τ)) :=
  rfl

/-- Homogeneous specialization of `tfsForcing` when $f = 0$:
`tfsForcing A B 0 τ y t = A (y t) + B (y (t - τ))`. -/
@[simp, grind =]
theorem tfsForcing_zero_nonlinearity (A B : E →L[ℝ] E) (τ : ℝ) (y : ℝ → E) (t : ℝ) :
    tfsForcing A B 0 τ y t = A (y t) + B (y (t - τ)) := by
  simp [tfsForcing_def]

/-- Continuity of `tfsForcing A B f τ y` on $[0, T]$ when $\tau \ge 0$, $y$ is continuous on
$[-\tau, T]$, and $f$ is continuous on $[0, T] \times E \times E$. -/
theorem continuousOn_tfsForcing {τ T : ℝ} {A B : E →L[ℝ] E} {f : ℝ → E → E → E} {y : ℝ → E}
    (hτ : 0 ≤ τ)
    (hf : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ ×ˢ univ))
    (hy : ContinuousOn y (Icc (-τ) T)) :
    ContinuousOn (tfsForcing A B f τ y) (Icc 0 T) := by
  have hy0 : ContinuousOn y (Icc 0 T) :=
    hy.mono (Icc_subset_Icc_left (by linarith))
  have hy_del : ContinuousOn (fun s ↦ y (s - τ)) (Icc 0 T) :=
    hy.comp (continuousOn_id.sub continuousOn_const) fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hf_comp : ContinuousOn (fun s ↦ f s (y s) (y (s - τ))) (Icc 0 T) :=
    hf.comp (continuousOn_id.prodMk (hy0.prodMk hy_del)) fun s hs ↦ ⟨hs, trivial, trivial⟩
  exact ((A.continuous.comp_continuousOn hy0).add (B.continuous.comp_continuousOn hy_del)).add
    hf_comp

/-- Mild (Volterra integral) solution predicate for the delayed tempered fractional equation:
$y$ is continuous on $[-\tau, T]$, agrees with the initial history $\omega \in C([-\tau, 0], E)$
on $[-\tau, 0]$, and satisfies
$y(t) = \mathrm{e}^{-\rho t} y(0) + ({}^T I_{0^+}^{\alpha, \rho}
(s \mapsto \mathrm{e}^{-\rho s} F_y(s)))(t)$ for all $t \in [0, T]$. -/
def IsMildSolution (α ρ τ T : ℝ) (A B : E →L[ℝ] E) (f : ℝ → E → E → E)
    (ω : C(Icc (-τ) 0, E)) (y : ℝ → E) : Prop :=
  ContinuousOn y (Icc (-τ) T) ∧
    (∀ t (ht : t ∈ Icc (-τ) 0), y t = ω ⟨t, ht⟩) ∧
    (∀ t ∈ Icc 0 T,
      y t = Real.exp (-ρ * t) • y 0 +
        MeasureTheory.temperedRLIntegral α ρ 0
          (fun s ↦ Real.exp (-ρ * s) • tfsForcing A B f τ y s) t)

@[simp, grind =]
theorem isMildSolution_iff {α ρ τ T : ℝ} {A B : E →L[ℝ] E} {f : ℝ → E → E → E}
    {ω : C(Icc (-τ) 0, E)} {y : ℝ → E} :
    IsMildSolution α ρ τ T A B f ω y ↔
      ContinuousOn y (Icc (-τ) T) ∧
        (∀ t (ht : t ∈ Icc (-τ) 0), y t = ω ⟨t, ht⟩) ∧
        (∀ t ∈ Icc 0 T,
          y t = Real.exp (-ρ * t) • y 0 +
            MeasureTheory.temperedRLIntegral α ρ 0
              (fun s ↦ Real.exp (-ρ * s) • tfsForcing A B f τ y s) t) :=
  Iff.rfl

/-- `IsMildSolution` depends only on the values of $y$ on $[-\tau, T]$ when $\tau \ge 0$ and
$T \ge 0$. -/
theorem IsMildSolution.congr_of_eqOn {α ρ τ T : ℝ} {A B : E →L[ℝ] E} {f : ℝ → E → E → E}
    {ω : C(Icc (-τ) 0, E)} {y₁ y₂ : ℝ → E}
    (hy₁ : IsMildSolution α ρ τ T A B f ω y₁) (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (heq : EqOn y₁ y₂ (Icc (-τ) T)) :
    IsMildSolution α ρ τ T A B f ω y₂ := by
  refine ⟨hy₁.1.congr heq.symm, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [← heq ⟨ht.1, ht.2.trans hT⟩, hy₁.2.1 t ht]
  · have ht_full : t ∈ Icc (-τ) T := ⟨by linarith [ht.1], ht.2⟩
    have h0_full : (0 : ℝ) ∈ Icc (-τ) T := ⟨by linarith, hT⟩
    rw [← heq ht_full, ← heq h0_full, hy₁.2.2 t ht]
    congr 1
    refine MeasureTheory.temperedRLIntegral_congr fun s hs ↦ ?_
    have hs_full : s ∈ Icc (-τ) T := ⟨by linarith [hs.1], hs.2.le.trans ht.2⟩
    have hs_del : s - τ ∈ Icc (-τ) T := ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
    rw [tfsForcing_def, tfsForcing_def, heq hs_full, heq hs_del]

/-- Tempered Volterra integral representation of a mild solution on $[0, T]$ for $\tau \ge 0$ in
terms of $\omega(0)$:
$y(t) = \mathrm{e}^{-\rho t} \omega(0) + ({}^T I_{0^+}^{\alpha, \rho}
(s \mapsto \mathrm{e}^{-\rho s} F_y(s)))(t)$. -/
theorem IsMildSolution.eq_exp_smul_add_temperedRLIntegral {α ρ τ T : ℝ} {A B : E →L[ℝ] E}
    {f : ℝ → E → E → E} {ω : C(Icc (-τ) 0, E)} {y : ℝ → E}
    (hy : IsMildSolution α ρ τ T A B f ω y) (hτ : 0 ≤ τ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t = Real.exp (-ρ * t) • ω ⟨0, ⟨by linarith, le_rfl⟩⟩ +
      MeasureTheory.temperedRLIntegral α ρ 0
        (fun s ↦ Real.exp (-ρ * s) • tfsForcing A B f τ y s) t := by
  rw [hy.2.2 t ht, hy.2.1 0 ⟨by linarith, le_rfl⟩]

/-- Exponential-cancellation Riemann–Liouville representation of a mild solution on $[0, T]$ for
$\tau \ge 0$:
$y(t) = \mathrm{e}^{-\rho t} \omega(0) + \mathrm{e}^{-\rho t} (I_{0^+}^\alpha F_y)(t)$. -/
theorem IsMildSolution.eq_exp_smul_riemannLiouvilleIntegral {α ρ τ T : ℝ} {A B : E →L[ℝ] E}
    {f : ℝ → E → E → E} {ω : C(Icc (-τ) 0, E)} {y : ℝ → E}
    (hy : IsMildSolution α ρ τ T A B f ω y) (hτ : 0 ≤ τ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t = Real.exp (-ρ * t) • ω ⟨0, ⟨by linarith, le_rfl⟩⟩ +
      Real.exp (-ρ * t) •
        MeasureTheory.riemannLiouvilleIntegral α 0 (tfsForcing A B f τ y) t := by
  rw [hy.eq_exp_smul_add_temperedRLIntegral hτ ht,
    MeasureTheory.temperedRLIntegral_exp_neg_smul]

/-- At tempering parameter $\rho = 0$, `IsMildSolution` reduces to the untempered
Riemann–Liouville Volterra integral equation on $[0, T]$. -/
theorem isMildSolution_zero_rho {α τ T : ℝ} {A B : E →L[ℝ] E} {f : ℝ → E → E → E}
    {ω : C(Icc (-τ) 0, E)} {y : ℝ → E} :
    IsMildSolution α 0 τ T A B f ω y ↔
      ContinuousOn y (Icc (-τ) T) ∧
        (∀ t (ht : t ∈ Icc (-τ) 0), y t = ω ⟨t, ht⟩) ∧
        (∀ t ∈ Icc 0 T,
          y t = y 0 + MeasureTheory.riemannLiouvilleIntegral α 0 (tfsForcing A B f τ y) t) := by
  simp [isMildSolution_iff]

/-- Caputo–Dzhrbashyan solution predicate for the delayed tempered fractional equation:
$y$ is continuous on $[-\tau, T]$, agrees with $\omega$ on $[-\tau, 0]$, has
$I_{0^+}^{1 - \alpha}(s \mapsto \mathrm{e}^{\rho s} y(s) - y(0))$ differentiable on $(0, T)$,
and satisfies $({}^{CD, T} D_{0^+}^{\alpha, \rho} y)(t) = \mathrm{e}^{-\rho t} F_y(t)$ for all
$t \in (0, T)$. -/
def IsCaputoSolution (α ρ τ T : ℝ) (A B : E →L[ℝ] E) (f : ℝ → E → E → E)
    (ω : C(Icc (-τ) 0, E)) (y : ℝ → E) : Prop :=
  ContinuousOn y (Icc (-τ) T) ∧
    (∀ t (ht : t ∈ Icc (-τ) 0), y t = ω ⟨t, ht⟩) ∧
    DifferentiableOn ℝ
      (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
        (fun s ↦ Real.exp (ρ * s) • y s - y 0))
      (Ioo 0 T) ∧
    (∀ t ∈ Ioo 0 T,
      MeasureTheory.temperedCaputoDzhrbashyanDeriv α ρ 0 y t =
        Real.exp (-ρ * t) • tfsForcing A B f τ y t)

@[simp, grind =]
theorem isCaputoSolution_iff {α ρ τ T : ℝ} {A B : E →L[ℝ] E} {f : ℝ → E → E → E}
    {ω : C(Icc (-τ) 0, E)} {y : ℝ → E} :
    IsCaputoSolution α ρ τ T A B f ω y ↔
      ContinuousOn y (Icc (-τ) T) ∧
        (∀ t (ht : t ∈ Icc (-τ) 0), y t = ω ⟨t, ht⟩) ∧
        DifferentiableOn ℝ
          (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
            (fun s ↦ Real.exp (ρ * s) • y s - y 0))
          (Ioo 0 T) ∧
        (∀ t ∈ Ioo 0 T,
          MeasureTheory.temperedCaputoDzhrbashyanDeriv α ρ 0 y t =
            Real.exp (-ρ * t) • tfsForcing A B f τ y t) :=
  Iff.rfl

/-- Classical $C^1([0, T]; E)$ Caputo solution predicate for the delayed tempered fractional
equation: $y$ is continuous on $[-\tau, T]$, continuously differentiable on $[0, T]$, agrees with
$\omega$ on $[-\tau, 0]$, and satisfies
$({}^T D_{0^+}^{\alpha, \rho} y)(t) = \mathrm{e}^{-\rho t} F_y(t)$ for all $t \in (0, T)$. -/
def IsClassicalSolution (α ρ τ T : ℝ) (A B : E →L[ℝ] E) (f : ℝ → E → E → E)
    (ω : C(Icc (-τ) 0, E)) (y : ℝ → E) : Prop :=
  ContinuousOn y (Icc (-τ) T) ∧
    ContDiffOn ℝ 1 y (Icc 0 T) ∧
    (∀ t (ht : t ∈ Icc (-τ) 0), y t = ω ⟨t, ht⟩) ∧
    (∀ t ∈ Ioo 0 T,
      MeasureTheory.temperedCaputoDeriv α ρ 0 y t =
        Real.exp (-ρ * t) • tfsForcing A B f τ y t)

@[simp, grind =]
theorem isClassicalSolution_iff {α ρ τ T : ℝ} {A B : E →L[ℝ] E} {f : ℝ → E → E → E}
    {ω : C(Icc (-τ) 0, E)} {y : ℝ → E} :
    IsClassicalSolution α ρ τ T A B f ω y ↔
      ContinuousOn y (Icc (-τ) T) ∧
        ContDiffOn ℝ 1 y (Icc 0 T) ∧
        (∀ t (ht : t ∈ Icc (-τ) 0), y t = ω ⟨t, ht⟩) ∧
        (∀ t ∈ Ioo 0 T,
          MeasureTheory.temperedCaputoDeriv α ρ 0 y t =
            Real.exp (-ρ * t) • tfsForcing A B f τ y t) :=
  Iff.rfl

/-- At tempering parameter $\rho = 0$, `IsClassicalSolution` reduces to the untempered Caputo
fractional delayed differential equation on $(0, T)$. -/
theorem isClassicalSolution_zero_rho {α τ T : ℝ} {A B : E →L[ℝ] E} {f : ℝ → E → E → E}
    {ω : C(Icc (-τ) 0, E)} {y : ℝ → E} :
    IsClassicalSolution α 0 τ T A B f ω y ↔
      ContinuousOn y (Icc (-τ) T) ∧
        ContDiffOn ℝ 1 y (Icc 0 T) ∧
        (∀ t (ht : t ∈ Icc (-τ) 0), y t = ω ⟨t, ht⟩) ∧
        (∀ t ∈ Ioo 0 T, MeasureTheory.caputoDeriv α 0 y t = tfsForcing A B f τ y t) := by
  simp [isClassicalSolution_iff]

end SolutionDefs

/-! ### 3. Volterra Equivalence and Classical-$C^1$ Discrepancy Counterexample -/

section VolterraEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma differentiableOn_riemannLiouvilleIntegral_of_contDiffOn {α ρ T : ℝ} {y : ℝ → E}
    (hα1 : α < 1) (hy : ContDiffOn ℝ 1 y (Icc 0 T)) :
    DifferentiableOn ℝ
      (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
        (fun s ↦ Real.exp (ρ * s) • y s - y 0))
      (Ioo 0 T) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioo_eq_empty_of_le hT]; exact differentiableOn_empty
  · let u : ℝ → E := fun s ↦ Real.exp (ρ * s) • y s - y 0
    have hexp : ContDiff ℝ 1 fun s : ℝ ↦ Real.exp (ρ * s) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have hu : ContDiffOn ℝ 1 u (Icc 0 T) := (hexp.contDiffOn.smul hy).sub contDiffOn_const
    let g : ℝ → E := derivWithin u (Icc 0 T)
    have hg_cont : ContinuousOn g (Icc 0 T) :=
      hu.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
    have hu_int : ∀ s ∈ Icc 0 T, u s = MeasureTheory.riemannLiouvilleIntegral 1 0 g s := by
      intro s hs
      rw [MeasureTheory.riemannLiouvilleIntegral_one]
      have hcongr : ∫ ζ in Ioo 0 s, g ζ = ∫ ζ in Ioo 0 s, deriv u ζ :=
        setIntegral_congr_fun measurableSet_Ioo fun ζ hζ ↦
          derivWithin_of_mem_nhds (Icc_mem_nhds hζ.1 (hζ.2.trans_le hs.2))
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1]
      have hftc := intervalIntegral.integral_deriv_of_contDiffOn_Icc
        (hu.mono (Icc_subset_Icc_right hs.2)) hs.1
      have hu0 : u 0 = 0 := by simp [u]
      rw [hftc, hu0, sub_zero]
    let H : ℝ → E := MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 g
    have hH_cont : ContinuousOn H (Icc 0 T) :=
      MeasureTheory.continuousOn_riemannLiouvilleIntegral (by linarith) hT.le hg_cont
    let clamp : ℝ → ℝ := fun s ↦ max 0 (min T s)
    have hmem : ∀ s, clamp s ∈ Icc 0 T :=
      fun s ↦ ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
    let Hext : ℝ → E := fun s ↦ H (clamp s)
    have hHext : Continuous Hext :=
      hH_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
    have hHext_eq : EqOn Hext H (Icc 0 T) := fun s hs ↦ by
      simp [Hext, clamp, min_eq_right hs.2, max_eq_right hs.1]
    intro t ht
    have hderiv : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, Hext s) (Hext t) t :=
      intervalIntegral.integral_hasDerivAt_right (hHext.intervalIntegrable 0 t)
        hHext.aestronglyMeasurable.stronglyMeasurableAtFilter hHext.continuousAt
    have hev : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 u =ᶠ[𝓝 t]
        fun r ↦ ∫ s in (0 : ℝ)..r, Hext s := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      have hr_mem : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
      rw [MeasureTheory.riemannLiouvilleIntegral_congr
          (fun s hs ↦ hu_int s ⟨hs.1.le, hs.2.le.trans hr_mem.2⟩),
        MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral
          (by linarith) one_pos hg_cont hr_mem,
        add_comm (1 - α) 1,
        ← MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral
          one_pos (by linarith) hg_cont hr_mem,
        MeasureTheory.riemannLiouvilleIntegral_one,
        intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        (hHext_eq ⟨hs.1.le, hs.2.le.trans hr_mem.2⟩).symm
    exact (hderiv.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt

/-- Every classical $C^1([0, T]; E)$ solution on a real Banach space $E$ is a
Caputo–Dzhrbashyan solution whenever $\alpha < 1$. -/
theorem IsClassicalSolution.isCaputoSolution {α ρ τ T : ℝ} {A B : E →L[ℝ] E}
    {f : ℝ → E → E → E} {ω : C(Icc (-τ) 0, E)} {y : ℝ → E}
    (hy : IsClassicalSolution α ρ τ T A B f ω y) (hα1 : α < 1) :
    IsCaputoSolution α ρ τ T A B f ω y := by
  refine ⟨hy.1, hy.2.2.1,
    differentiableOn_riemannLiouvilleIntegral_of_contDiffOn hα1 hy.2.1, fun t ht ↦ ?_⟩
  rw [← MeasureTheory.temperedCaputoDeriv_eq_temperedCaputoDzhrbashyanDeriv hα1 hy.2.1 ht]
  exact hy.2.2.2 t ht

/-- Every classical $C^1([0, T]; E)$ solution on a real Banach space $E$ is a mild solution
whenever $0 < \alpha < 1$, with no continuity assumption on $f$. -/
theorem IsClassicalSolution.isMildSolution {α ρ τ T : ℝ} {A B : E →L[ℝ] E}
    {f : ℝ → E → E → E} {ω : C(Icc (-τ) 0, E)} {y : ℝ → E}
    (hy : IsClassicalSolution α ρ τ T A B f ω y) (hα0 : 0 < α) (hα1 : α < 1) :
    IsMildSolution α ρ τ T A B f ω y := by
  refine ⟨hy.1, hy.2.2.1, fun t ht ↦ ?_⟩
  have hinv := MeasureTheory.temperedRLIntegral_temperedCaputoDeriv
    (ρ := ρ) hα0 hα1 hy.2.1 ht
  rw [sub_zero] at hinv
  have hcongr : MeasureTheory.temperedRLIntegral α ρ 0
      (MeasureTheory.temperedCaputoDeriv α ρ 0 y) t =
      MeasureTheory.temperedRLIntegral α ρ 0
        (fun s ↦ Real.exp (-ρ * s) • tfsForcing A B f τ y s) t :=
    MeasureTheory.temperedRLIntegral_congr fun s hs ↦ hy.2.2.2 s ⟨hs.1, hs.2.trans_le ht.2⟩
  rw [← hcongr, hinv, add_sub_cancel]

/-- Equivalence of Caputo–Dzhrbashyan solutions and mild Volterra solutions on a real Banach space
$E$ for $0 < \alpha < 1$, $\tau \ge 0$, $T > 0$, and continuous $f$. -/
theorem isCaputoSolution_iff_isMildSolution {α ρ τ T : ℝ} {A B : E →L[ℝ] E}
    {f : ℝ → E → E → E} {ω : C(Icc (-τ) 0, E)} {y : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 ≤ τ) (hT : 0 < T)
    (hf : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ ×ˢ univ)) :
    IsCaputoSolution α ρ τ T A B f ω y ↔ IsMildSolution α ρ τ T A B f ω y := by
  constructor
  · rintro ⟨hy_cont, hy_init, hdiff, hcd⟩
    have hy0 : ContinuousOn y (Icc 0 T) :=
      hy_cont.mono (Icc_subset_Icc_left (by linarith))
    have hg : ContinuousOn (fun s ↦ Real.exp (-ρ * s) • tfsForcing A B f τ y s) (Icc 0 T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
        (continuousOn_tfsForcing hτ hf hy_cont)
    have hdiff' : DifferentiableOn ℝ
        (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
          (fun s ↦ Real.exp (ρ * s) • y s - Real.exp (ρ * 0) • y 0)) (Ioo 0 T) := by
      simpa using hdiff
    have hvolt := (MeasureTheory.temperedVolterra_iff_temperedCaputoDzhrbashyan
      hα0 hα1 hT hy0 hg).mpr ⟨hdiff', hcd⟩
    refine ⟨hy_cont, hy_init, fun t ht ↦ ?_⟩
    simpa [sub_zero] using hvolt t ht
  · rintro ⟨hy_cont, hy_init, hvolt⟩
    have hy0 : ContinuousOn y (Icc 0 T) :=
      hy_cont.mono (Icc_subset_Icc_left (by linarith))
    have hg : ContinuousOn (fun s ↦ Real.exp (-ρ * s) • tfsForcing A B f τ y s) (Icc 0 T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
        (continuousOn_tfsForcing hτ hf hy_cont)
    have hvolt' : ∀ t ∈ Icc 0 T, y t = Real.exp (-ρ * (t - 0)) • y 0 +
        MeasureTheory.temperedRLIntegral α ρ 0
          (fun s ↦ Real.exp (-ρ * s) • tfsForcing A B f τ y s) t := by
      simpa [sub_zero] using hvolt
    obtain ⟨hdiff, hcd⟩ := (MeasureTheory.temperedVolterra_iff_temperedCaputoDzhrbashyan
      hα0 hα1 hT hy0 hg).mp hvolt'
    exact ⟨hy_cont, hy_init, by simpa using hdiff, hcd⟩

/-- Explicit scalar counterexample at $\alpha = \rho = 1/2$, $\tau = T = 1$, $A = 0$,
$B = \mathrm{id}_{\mathbb{R}}$, $f = 0$, and smooth constant history $\omega \equiv 1$: there
exists a mild solution $y : \mathbb{R} \to \mathbb{R}$ that fails $C^1([0, 1]; \mathbb{R})$
regularity and violates the pointwise Caputo equation at $t = 0$. -/
theorem exists_mildSolution_not_contDiffOn_and_temperedCaputoDeriv_zero_ne :
    ∃ y : ℝ → ℝ,
      IsMildSolution (1 / 2) (1 / 2) 1 1 0 (ContinuousLinearMap.id ℝ ℝ) 0
        (ContinuousMap.const (Icc (-1 : ℝ) 0) (1 : ℝ)) y ∧
      ¬ ContDiffOn ℝ 1 y (Icc 0 1) ∧
      MeasureTheory.temperedCaputoDeriv (1 / 2) (1 / 2) 0 y 0 ≠
        Real.exp (-(1 / 2 : ℝ) * 0) •
          tfsForcing 0 (ContinuousLinearMap.id ℝ ℝ) 0 1 y 0 := by
  let y : ℝ → ℝ := fun t ↦
    if t ≤ 0 then 1
    else Real.exp (-(1 / 2 : ℝ) * t) * (1 + t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2 : ℝ))
  have hy_eq_sqrt : y = fun t ↦
      if t ≤ 0 then 1
      else Real.exp (-(1 / 2 : ℝ) * t) * (1 + Real.sqrt t / Real.Gamma (3 / 2 : ℝ)) := by
    ext t
    by_cases ht : t ≤ 0
    · simp [y, ht]
    · simp [y, ht, Real.sqrt_eq_rpow]
  have hy_cont : Continuous y := by
    rw [hy_eq_sqrt]
    refine continuous_if_le continuous_id continuous_const continuousOn_const ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.add (Real.continuous_sqrt.div_const _))).continuousOn
    · intro t ht
      simp [ht]
  refine ⟨y, ?_, ?_, ?_⟩
  · refine ⟨hy_cont.continuousOn, fun t ht ↦ by simp [y, ht.2], fun t ht ↦ ?_⟩
    rw [MeasureTheory.temperedRLIntegral_exp_neg_smul]
    have hcongr : MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
        (tfsForcing 0 (ContinuousLinearMap.id ℝ ℝ) 0 1 y) t =
        MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (fun _ : ℝ ↦ (1 : ℝ)) t := by
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      have hs1 : s - 1 ≤ 0 := by linarith [hs.2, ht.2]
      simp [tfsForcing_def, y, hs1]
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const (by norm_num) ht.1 (1 : ℝ)]
    have hy0 : y 0 = 1 := by simp [y]
    rw [hy0]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [y]
    · have hnot : ¬ t ≤ 0 := not_le.mpr ht_pos
      simp only [y, hnot, ↓reduceIte, sub_zero, smul_eq_mul, mul_one,
        show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
      ring
  · intro hc1
    have hy_diff : DifferentiableWithinAt ℝ y (Icc 0 1) 0 :=
      (hc1 0 ⟨le_rfl, zero_le_one⟩).differentiableWithinAt one_ne_zero
    have hexp_diff : DifferentiableWithinAt ℝ (fun t : ℝ ↦ Real.exp ((1 / 2 : ℝ) * t))
        (Icc 0 1) 0 :=
      ((Real.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id))
        0).differentiableWithinAt
    let h : ℝ → ℝ := fun t ↦ Real.exp ((1 / 2 : ℝ) * t) * y t - 1
    have hh_diff : DifferentiableWithinAt ℝ h (Icc 0 1) 0 :=
      (hexp_diff.mul hy_diff).sub (differentiableWithinAt_const 1)
    have hh_zero : h 0 = 0 := by simp [h, y]
    have hh_pos : ∀ t ∈ Ioc (0 : ℝ) 1, h t = Real.sqrt t / Real.Gamma (3 / 2 : ℝ) := by
      intro t ht
      have hnot : ¬ t ≤ 0 := not_le.mpr ht.1
      dsimp only [h]
      rw [hy_eq_sqrt]
      simp only [hnot, ↓reduceIte, ← mul_assoc, ← Real.exp_add]
      have hcancel : (1 / 2 : ℝ) * t + -(1 / 2 : ℝ) * t = 0 := by ring
      rw [hcancel, Real.exp_zero, one_mul, add_sub_cancel_left]
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hh_diff.hasDerivWithinAt
    let a : ℕ → ℝ := fun k ↦ ((k + 1 : ℝ)⁻¹) ^ 2
    have ha_pos : ∀ k, 0 < a k := fun k ↦ by dsimp [a]; positivity
    have ha_le : ∀ k, a k ≤ 1 := fun k ↦ by
      dsimp only [a]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hinv : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
      nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    have ha_tendsto_zero : Tendsto a atTop (𝓝 0) := by
      have hinv0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [a] using hinv0.pow 2
    have ha_nhdsWithin : Tendsto a atTop (𝓝[Icc 0 1 \ {0}] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha_tendsto_zero <|
        Eventually.of_forall fun k ↦ ⟨⟨(ha_pos k).le, ha_le k⟩, (ha_pos k).ne'⟩
    have hlim_fin := hslope.comp ha_nhdsWithin
    have hG_pos : 0 < Real.Gamma (3 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    have hcomp_eq : (slope h 0 ∘ a) = fun k : ℕ ↦ ((k : ℝ) + 1) / Real.Gamma (3 / 2 : ℝ) := by
      ext k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      simp only [Function.comp_apply, slope_def_field, hh_zero, sub_zero,
        hh_pos (a k) ⟨ha_pos k, ha_le k⟩]
      dsimp only [a]
      rw [Real.sqrt_sq (inv_nonneg.mpr hk_pos.le)]
      field_simp [hk_pos.ne', hG_pos.ne']
    rw [hcomp_eq] at hlim_fin
    have hlim_inf : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / Real.Gamma (3 / 2 : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const hG_pos
    exact not_tendsto_nhds_of_tendsto_atTop hlim_inf _ hlim_fin
  · rw [MeasureTheory.temperedCaputoDeriv_same]
    have hy_neg1 : y (-1) = 1 := by simp [y]
    simp [tfsForcing_def, hy_neg1]

end VolterraEquivalence

/-! ### 4. Trajectory Lipschitz Condition and Existence and Uniqueness of Mild Solutions -/

section TrajectoryLipschitz

variable {E : Type*} [NormedAddCommGroup E]

/-- Trajectory-level Lipschitz condition on $[0, T]$ with constant $L_f$:
for all $y, z : \mathbb{R} \to E$ and $t \in [0, T]$,
$\|f(t, y(t), y(t - \tau)) - f(t, z(t), z(t - \tau))\| \le
L_f (\|y(t) - z(t)\| + \|y(t - \tau) - z(t - \tau)\|)$. -/
def IsTrajectoryLipschitz (τ T Lf : ℝ) (f : ℝ → E → E → E) : Prop :=
  ∀ y z : ℝ → E, ∀ t ∈ Icc 0 T,
    ‖f t (y t) (y (t - τ)) - f t (z t) (z (t - τ))‖ ≤
      Lf * (‖y t - z t‖ + ‖y (t - τ) - z (t - τ)‖)

@[simp, grind =]
theorem isTrajectoryLipschitz_iff {τ T Lf : ℝ} {f : ℝ → E → E → E} :
    IsTrajectoryLipschitz τ T Lf f ↔
      ∀ y z : ℝ → E, ∀ t ∈ Icc 0 T,
        ‖f t (y t) (y (t - τ)) - f t (z t) (z (t - τ))‖ ≤
          Lf * (‖y t - z t‖ + ‖y (t - τ) - z (t - τ)‖) :=
  Iff.rfl

/-- For strictly positive delay $\tau > 0$, `IsTrajectoryLipschitz τ T Lf f` is equivalent to the
pointwise two-argument Lipschitz estimate on $[0, T] \times E \times E$. -/
theorem isTrajectoryLipschitz_iff_pointwise {τ T Lf : ℝ} {f : ℝ → E → E → E} (hτ : 0 < τ) :
    IsTrajectoryLipschitz τ T Lf f ↔
      ∀ t ∈ Icc 0 T, ∀ u₁ v₁ u₂ v₂ : E,
        ‖f t u₁ v₁ - f t u₂ v₂‖ ≤ Lf * (‖u₁ - u₂‖ + ‖v₁ - v₂‖) := by
  constructor
  · intro hlip t ht u₁ v₁ u₂ v₂
    classical
    let y : ℝ → E := fun s ↦ if s = t then u₁ else v₁
    let z : ℝ → E := fun s ↦ if s = t then u₂ else v₂
    have hne : t - τ ≠ t := by linarith
    simpa [y, z, hne] using hlip y z t ht
  · intro hpt y z t ht
    exact hpt t ht (y t) (y (t - τ)) (z t) (z (t - τ))

theorem isTrajectoryLipschitz_zero {τ T Lf : ℝ} (hLf : 0 ≤ Lf) :
    IsTrajectoryLipschitz τ T Lf (0 : ℝ → E → E → E) := by
  intro y z t _
  simp only [Pi.zero_apply, sub_zero, norm_zero]
  positivity

/-- Linear growth bound for $f(t, y(t), y(t - \tau))$ when $f$ satisfies
`IsTrajectoryLipschitz τ T Lf f` and $f(t, 0, 0) = 0$ on $[0, T]$. -/
theorem IsTrajectoryLipschitz.norm_apply_le {τ T Lf : ℝ} {f : ℝ → E → E → E}
    (hlip : IsTrajectoryLipschitz τ T Lf f) (hf0 : ∀ t ∈ Icc 0 T, f t 0 0 = 0)
    (y : ℝ → E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖f t (y t) (y (t - τ))‖ ≤ Lf * (‖y t‖ + ‖y (t - τ)‖) := by
  simpa [hf0 t ht] using hlip y 0 t ht

end TrajectoryLipschitz

section ExistenceAndUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_tfsForcing_sub_le {τ T Lf : ℝ} {A B : E →L[ℝ] E} {f : ℝ → E → E → E}
    (hlip : IsTrajectoryLipschitz τ T Lf f) (y z : ℝ → E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖tfsForcing A B f τ y t - tfsForcing A B f τ z t‖ ≤
      (‖A‖ + Lf) * ‖y t - z t‖ + (‖B‖ + Lf) * ‖y (t - τ) - z (t - τ)‖ := by
  have hsub : tfsForcing A B f τ y t - tfsForcing A B f τ z t =
      A (y t - z t) + B (y (t - τ) - z (t - τ)) +
        (f t (y t) (y (t - τ)) - f t (z t) (z (t - τ))) := by
    simp only [tfsForcing_def, map_sub]; abel
  rw [hsub]
  calc ‖A (y t - z t) + B (y (t - τ) - z (t - τ)) +
        (f t (y t) (y (t - τ)) - f t (z t) (z (t - τ)))‖
      ≤ ‖A (y t - z t) + B (y (t - τ) - z (t - τ))‖ +
          ‖f t (y t) (y (t - τ)) - f t (z t) (z (t - τ))‖ := norm_add_le _ _
    _ ≤ ‖A (y t - z t)‖ + ‖B (y (t - τ) - z (t - τ))‖ +
          ‖f t (y t) (y (t - τ)) - f t (z t) (z (t - τ))‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖A‖ * ‖y t - z t‖ + ‖B‖ * ‖y (t - τ) - z (t - τ)‖ +
          Lf * (‖y t - z t‖ + ‖y (t - τ) - z (t - τ)‖) := by
        gcongr
        · exact A.le_opNorm _
        · exact B.le_opNorm _
        · exact hlip y z t ht
    _ = (‖A‖ + Lf) * ‖y t - z t‖ + (‖B‖ + Lf) * ‖y (t - τ) - z (t - τ)‖ := by ring

/-- Pointwise norm bound on `tfsForcing A B f τ y t` when $f$ satisfies
`IsTrajectoryLipschitz τ T Lf f` and $f(t, 0, 0) = 0$ on $[0, T]$. -/
theorem norm_tfsForcing_le {τ T Lf : ℝ} {A B : E →L[ℝ] E} {f : ℝ → E → E → E}
    (hlip : IsTrajectoryLipschitz τ T Lf f) (hf0 : ∀ t ∈ Icc 0 T, f t 0 0 = 0)
    (y : ℝ → E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖tfsForcing A B f τ y t‖ ≤ (‖A‖ + Lf) * ‖y t‖ + (‖B‖ + Lf) * ‖y (t - τ)‖ := by
  have hz : tfsForcing A B f τ 0 t = 0 := by simp [tfsForcing_def, hf0 t ht]
  simpa [hz] using norm_tfsForcing_sub_le (A := A) (B := B) hlip y 0 ht

private lemma exp_neg_mul_le_exp_abs_mul {ρ T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    Real.exp (-ρ * t) ≤ Real.exp (|ρ| * T) :=
  Real.exp_le_exp.mpr <| (le_abs_self _).trans <| by
    rw [abs_mul, abs_neg, abs_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_left htT (abs_nonneg ρ)

private lemma riemannLiouvilleIntegrable_of_temperedRLIntegrable_exp_neg {α ρ t : ℝ} {g : ℝ → E}
    (h : MeasureTheory.TemperedRLIntegrable α ρ 0 (fun s ↦ Real.exp (-ρ * s) • g s) t) :
    MeasureTheory.RiemannLiouvilleIntegrable α 0 g t := by
  have h1 := MeasureTheory.temperedRLIntegrable_iff_riemannLiouvilleIntegrable.mp h
  have hcancel : (fun s ↦ Real.exp (ρ * s) • Real.exp (-ρ * s) • g s) = g := funext fun s ↦ by
    rw [smul_smul, ← Real.exp_add, show ρ * s + -ρ * s = 0 by ring, Real.exp_zero, one_smul]
  rwa [hcancel] at h1

private lemma continuousOn_runningSup_Icc {T : ℝ} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 T)) :
    ContinuousOn (fun r ↦ sSup (φ '' Icc 0 r)) (Icc 0 T) := by
  have huc := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hφ)
  rw [Metric.continuousOn_iff]
  intro r₁ hr₁ ε hε
  obtain ⟨δ, hδ, hmod⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun r₂ hr₂ hdist ↦ ?_⟩
  have hbdd : ∀ r ∈ Icc 0 T, BddAbove (φ '' Icc 0 r) := fun r hr ↦
    (isCompact_Icc.image_of_continuousOn (hφ.mono (Icc_subset_Icc_right hr.2))).bddAbove
  have hstep : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, dist a b < δ →
      sSup (φ '' Icc 0 a) ≤ sSup (φ '' Icc 0 b) + ε / 2 := by
    intro a ha b hb hab
    refine csSup_le ((nonempty_Icc.mpr ha.1).image φ) ?_
    rintro _ ⟨u, hu, rfl⟩
    let v : ℝ := min u b
    have hv_b : v ∈ Icc 0 b := ⟨le_min hu.1 hb.1, min_le_right _ _⟩
    have huv : dist u v < δ := by
      rcases le_total u b with hub | hbu
      · simp [v, min_eq_left hub, hδ]
      · rw [Real.dist_eq] at hab ⊢
        simp only [v, min_eq_right hbu]
        exact (abs_of_nonneg (sub_nonneg.mpr hbu)).trans_lt <|
          (sub_le_sub_right hu.2 b).trans_lt <| (le_abs_self _).trans_lt hab
    have hclose := hmod u ⟨hu.1, hu.2.trans ha.2⟩ v ⟨hv_b.1, hv_b.2.trans hb.2⟩ huv
    have hfv_le : φ v ≤ sSup (φ '' Icc 0 b) := le_csSup (hbdd b hb) ⟨v, hv_b, rfl⟩
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).2]
  have h1 := hstep r₁ hr₁ r₂ hr₂ (by rwa [dist_comm])
  have h2 := hstep r₂ hr₂ r₁ hr₁ hdist
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma integral_sub_rpow_mul_mono {α T ζ r : ℝ} {d : ℝ → ℝ} (hα : 0 < α)
    (hd_cont : ContinuousOn d (Icc 0 T)) (hd_nn : ∀ s ∈ Icc 0 T, 0 ≤ d s)
    (hd_mono : MonotoneOn d (Icc 0 T)) (hζ_pos : 0 < ζ) (hζr : ζ ≤ r) (hrT : r ≤ T) :
    (∫ s in (0 : ℝ)..ζ, (ζ - s) ^ (α - 1) * d s) ≤
      ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * d s := by
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hswap : ∀ u ∈ Ioc 0 T,
      (∫ s in (0 : ℝ)..u, (u - s) ^ (α - 1) * d s) = ∫ x in Ioo 0 u, x ^ (α - 1) * d (u - x) ∧
      IntegrableOn (fun x ↦ x ^ (α - 1) * d (u - x)) (Ioo 0 u) := by
    intro u hu
    have hc := intervalIntegral.integral_comp_sub_left
      (fun x ↦ x ^ (α - 1) * d (u - x)) u (a := 0) (b := u)
    simp only [sub_self, sub_zero, sub_sub_cancel] at hc
    have h2 := (MeasureTheory.riemannLiouvilleIntegrable_iff.mp <|
      MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα
        (hd_cont.mono (Icc_subset_Icc_right hu.2)))
    have h3 : IntegrableOn (fun s ↦ (u - s) ^ (α - 1) * d s) (Ioo 0 u) :=
      IntegrableOn.congr_fun (h2.smul (Real.Gamma α)) (fun s _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hG_pos.ne']) measurableSet_Ioo
    have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1.le).mpr h3
    have h4 : IntervalIntegrable (fun x ↦ x ^ (α - 1) * d (u - x)) volume 0 u := by
      simpa [sub_self, sub_sub_cancel] using (h1.comp_sub_left u).symm
    exact ⟨by rw [hc, intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo],
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1.le).mp h4⟩
  obtain ⟨hsub_ζ, hint_x_ζ⟩ := hswap ζ ⟨hζ_pos, hζr.trans hrT⟩
  obtain ⟨hsub_r, hint_x_r⟩ := hswap r ⟨hζ_pos.trans_le hζr, hrT⟩
  rw [hsub_ζ, hsub_r]
  calc (∫ x in Ioo 0 ζ, x ^ (α - 1) * d (ζ - x))
      ≤ ∫ x in Ioo 0 ζ, x ^ (α - 1) * d (r - x) :=
        setIntegral_mono_on hint_x_ζ (hint_x_r.mono_set (Ioo_subset_Ioo_right hζr))
          measurableSet_Ioo fun x hx ↦ mul_le_mul_of_nonneg_left
            (hd_mono ⟨by linarith [hx.2], by linarith [hx.1, hζr, hrT]⟩
              ⟨by linarith [hx.2, hζr], by linarith [hx.1, hrT]⟩ (by linarith))
            (Real.rpow_nonneg hx.1.le _)
    _ ≤ ∫ x in Ioo 0 r, x ^ (α - 1) * d (r - x) := by
        refine setIntegral_mono_set hint_x_r ?_ (Eventually.of_forall (Ioo_subset_Ioo_right hζr))
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact mul_nonneg (Real.rpow_nonneg hx.1.le _)
          (hd_nn (r - x) ⟨by linarith [hx.2], by linarith [hx.1, hrT]⟩)

/-- Uniqueness of mild solutions on $[-\tau, T]$ for integrable tempered forcings: any two mild
solutions sharing the initial history $\omega$ under `IsTrajectoryLipschitz τ T Lf f` agree on
$[-\tau, T]$. -/
theorem isMildSolution_eqOn_Icc_of_temperedRLIntegrable {α ρ τ T Lf : ℝ} {A B : E →L[ℝ] E}
    {f : ℝ → E → E → E} {ω : C(Icc (-τ) 0, E)} {y₁ y₂ : ℝ → E}
    (hα : 0 < α) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hLf : 0 ≤ Lf)
    (hlip : IsTrajectoryLipschitz τ T Lf f)
    (hy₁ : IsMildSolution α ρ τ T A B f ω y₁)
    (hy₂ : IsMildSolution α ρ τ T A B f ω y₂)
    (hint₁ : ∀ t ∈ Icc 0 T, MeasureTheory.TemperedRLIntegrable α ρ 0
      (fun s ↦ Real.exp (-ρ * s) • tfsForcing A B f τ y₁ s) t)
    (hint₂ : ∀ t ∈ Icc 0 T, MeasureTheory.TemperedRLIntegrable α ρ 0
      (fun s ↦ Real.exp (-ρ * s) • tfsForcing A B f τ y₂ s) t) :
    EqOn y₁ y₂ (Icc (-τ) T) := by
  let φ : ℝ → ℝ := fun s ↦ ‖y₁ s - y₂ s‖
  have hφ_hist : ∀ s ≤ 0, s ∈ Icc (-τ) T → φ s = 0 := fun s hs0 hs ↦ by
    simp [φ, hy₁.2.1 s ⟨hs.1, hs0⟩, hy₂.2.1 s ⟨hs.1, hs0⟩]
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    ((hy₁.1.sub hy₂.1).mono (Icc_subset_Icc_left (by linarith))).norm
  let d : ℝ → ℝ := fun r ↦ sSup (φ '' Icc 0 r)
  have hd_cont : ContinuousOn d (Icc 0 T) := continuousOn_runningSup_Icc hφ_cont
  have hd_bdd : ∀ r ∈ Icc 0 T, BddAbove (φ '' Icc 0 r) := fun r hr ↦
    (isCompact_Icc.image_of_continuousOn (hφ_cont.mono (Icc_subset_Icc_right hr.2))).bddAbove
  have hφ_le_d : ∀ r ∈ Icc 0 T, ∀ s ∈ Icc 0 r, φ s ≤ d r := fun r hr s hs ↦
    le_csSup (hd_bdd r hr) ⟨s, hs, rfl⟩
  have hd_zero : d 0 = 0 := by simp [d, hφ_hist 0 le_rfl ⟨by linarith, hT⟩]
  have hd_nn : ∀ r ∈ Icc 0 T, 0 ≤ d r := fun r hr ↦ by
    simpa [hφ_hist 0 le_rfl ⟨by linarith, hT⟩] using hφ_le_d r hr 0 ⟨le_rfl, hr.1⟩
  have hd_mono : MonotoneOn d (Icc 0 T) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦
    csSup_le_csSup (hd_bdd r₂ hr₂) ((nonempty_Icc.mpr hr₁.1).image φ)
      (image_mono (Icc_subset_Icc_right hr₁₂))
  let R : ℝ := Real.exp (|ρ| * T)
  let K : ℝ := ‖A‖ + ‖B‖ + 2 * Lf
  have hK_nn : 0 ≤ K := by positivity
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hstep : ∀ r ∈ Ioc 0 T,
      d r ≤ 0 + (R * K / Real.Gamma α) *
        ∫ s in (0 : ℝ)..r, Real.exp (-0 * (r - s)) * (r - s) ^ (α - 1) * d s := by
    intro r hr
    refine csSup_le ((nonempty_Icc.mpr hr.1.le).image φ) ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    rcases eq_or_lt_of_le hζ.1 with rfl | hζ_pos
    · have hrhs_nn : 0 ≤ (R * K / Real.Gamma α) *
          ∫ s in (0 : ℝ)..r, Real.exp (-0 * (r - s)) * (r - s) ^ (α - 1) * d s := by
        refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hr.1.le fun s hs ↦ ?_)
        simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
        exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
          (hd_nn s ⟨hs.1, hs.2.trans hr.2⟩)
      simpa [hφ_hist 0 le_rfl ⟨by linarith, hT⟩] using hrhs_nn
    · have hζ_cc : ζ ∈ Icc 0 T := ⟨hζ.1, hζ.2.trans hr.2⟩
      have hdiff_eq : y₁ ζ - y₂ ζ = Real.exp (-ρ * ζ) • MeasureTheory.riemannLiouvilleIntegral α 0
          (tfsForcing A B f τ y₁ - tfsForcing A B f τ y₂) ζ := by
        rw [hy₁.eq_exp_smul_riemannLiouvilleIntegral hτ hζ_cc,
          hy₂.eq_exp_smul_riemannLiouvilleIntegral hτ hζ_cc, add_sub_add_left_eq_sub, ← smul_sub,
          MeasureTheory.riemannLiouvilleIntegral_sub
            (riemannLiouvilleIntegrable_of_temperedRLIntegrable_exp_neg (hint₁ ζ hζ_cc))
            (riemannLiouvilleIntegrable_of_temperedRLIntegrable_exp_neg (hint₂ ζ hζ_cc))]
      have hF_le : ∀ s ∈ Ioo 0 ζ,
          ‖(tfsForcing A B f τ y₁ - tfsForcing A B f τ y₂) s‖ ≤ K * d s := by
        intro s hs
        have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, (hs.2.le.trans hζ.2).trans hr.2⟩
        have hs_del_le : φ (s - τ) ≤ d s := by
          rcases le_or_gt (s - τ) 0 with hdel0 | hdel_pos
          · rw [hφ_hist (s - τ) hdel0 ⟨by linarith [hs.1], by linarith [hs_cc.2]⟩]
            exact hd_nn s hs_cc
          · exact hφ_le_d s hs_cc (s - τ) ⟨hdel_pos.le, by linarith⟩
        have hs_le : φ s ≤ d s := hφ_le_d s hs_cc s ⟨hs.1.le, le_rfl⟩
        calc ‖tfsForcing A B f τ y₁ s - tfsForcing A B f τ y₂ s‖
            ≤ (‖A‖ + Lf) * φ s + (‖B‖ + Lf) * φ (s - τ) := norm_tfsForcing_sub_le hlip y₁ y₂ hs_cc
          _ ≤ (‖A‖ + Lf) * d s + (‖B‖ + Lf) * d s := by gcongr
          _ = K * d s := by dsimp [K]; ring
      have hd_int_ζ : MeasureTheory.TemperedRLIntegrable α 0 0 (fun s ↦ K * d s) ζ :=
        MeasureTheory.ContinuousOn.temperedRLIntegrable hα
          (continuousOn_const.mul (hd_cont.mono (Icc_subset_Icc_right hζ_cc.2)))
      have hnorm_rl : ‖MeasureTheory.riemannLiouvilleIntegral α 0
          (tfsForcing A B f τ y₁ - tfsForcing A B f τ y₂) ζ‖ ≤
          (K / Real.Gamma α) * ∫ s in (0 : ℝ)..ζ, (ζ - s) ^ (α - 1) * d s := by
        have hbnd := MeasureTheory.norm_temperedRLIntegral_le_of_norm_le hα hd_int_ζ hF_le
        rw [MeasureTheory.temperedRLIntegral_zero_rho,
          MeasureTheory.temperedRLIntegral_zero_rho] at hbnd
        refine hbnd.trans_eq ?_
        rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hζ_pos.le, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by rw [smul_eq_mul]; ring
      have hint_mono :=
        integral_sub_rpow_mul_mono hα hd_cont hd_nn hd_mono hζ_pos hζ.2 hr.2
      calc φ ζ = Real.exp (-ρ * ζ) * ‖MeasureTheory.riemannLiouvilleIntegral α 0
              (tfsForcing A B f τ y₁ - tfsForcing A B f τ y₂) ζ‖ := by
            dsimp [φ]; rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        _ ≤ R * ((K / Real.Gamma α) * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * d s) :=
            mul_le_mul (exp_neg_mul_le_exp_abs_mul hζ.1 hζ_cc.2)
              (hnorm_rl.trans (mul_le_mul_of_nonneg_left hint_mono (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = 0 + (R * K / Real.Gamma α) *
              ∫ s in (0 : ℝ)..r, Real.exp (-0 * (r - s)) * (r - s) ^ (α - 1) * d s := by
            simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_add]; ring
  have hd_le_zero : ∀ t ∈ Icc 0 T, d t ≤ 0 := fun t ht ↦ by
    simpa using MeasureTheory.tempered_fractional_gronwall_mittagLeffler_Icc
      (f := fun _ ↦ 0) (g := d) (h := fun _ ↦ R * K / Real.Gamma α)
      hα le_rfl (fun s hs ↦ hd_nn s (Ioc_subset_Icc_self hs))
      (hd_cont.intervalIntegrable_of_Icc hT) (fun _ _ ↦ le_rfl) monotoneOn_const
      (fun _ _ ↦ by positivity) monotoneOn_const hd_zero.le hstep ht
  intro t ht
  rcases le_or_gt t 0 with ht0 | ht_pos
  · exact sub_eq_zero.mp (norm_eq_zero.mp (hφ_hist t ht0 ht))
  · have ht_cc : t ∈ Icc 0 T := ⟨ht_pos.le, ht.2⟩
    have hle : φ t ≤ 0 := (hφ_le_d t ht_cc t ⟨ht_pos.le, le_rfl⟩).trans (hd_le_zero t ht_cc)
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-- Uniqueness of mild solutions on $[-\tau, T]$ under continuous forcing $f$ and
`IsTrajectoryLipschitz τ T Lf f`: any two mild solutions sharing $\omega$ agree on $[-\tau, T]$. -/
theorem isMildSolution_eqOn_Icc {α ρ τ T Lf : ℝ} {A B : E →L[ℝ] E}
    {f : ℝ → E → E → E} {ω : C(Icc (-τ) 0, E)} {y₁ y₂ : ℝ → E}
    (hα : 0 < α) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hLf : 0 ≤ Lf)
    (hf : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ ×ˢ univ))
    (hlip : IsTrajectoryLipschitz τ T Lf f)
    (hy₁ : IsMildSolution α ρ τ T A B f ω y₁)
    (hy₂ : IsMildSolution α ρ τ T A B f ω y₂) :
    EqOn y₁ y₂ (Icc (-τ) T) := by
  have hexp_cont : Continuous fun s : ℝ ↦ Real.exp (-ρ * s) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  exact isMildSolution_eqOn_Icc_of_temperedRLIntegrable hα hτ hT hLf hlip hy₁ hy₂
    (fun t ht ↦ MeasureTheory.ContinuousOn.temperedRLIntegrable hα
      ((hexp_cont.continuousOn.smul (continuousOn_tfsForcing hτ hf hy₁.1)).mono
        (Icc_subset_Icc_right ht.2)))
    (fun t ht ↦ MeasureTheory.ContinuousOn.temperedRLIntegrable hα
      ((hexp_cont.continuousOn.smul (continuousOn_tfsForcing hτ hf hy₂.1)).mono
        (Icc_subset_Icc_right ht.2)))

private lemma norm_volterraStep_sub_le {α ρ τ T Lf C : ℝ} {k : ℕ} {A B : E →L[ℝ] E}
    {f : ℝ → E → E → E} {y₁ y₂ : ℝ → E}
    (hα : 0 < α) (hτ : 0 ≤ τ) (hLf : 0 ≤ Lf) (hC : 0 ≤ C)
    (hlip : IsTrajectoryLipschitz τ T Lf f)
    (hF₁ : ContinuousOn (tfsForcing A B f τ y₁) (Icc 0 T))
    (hF₂ : ContinuousOn (tfsForcing A B f τ y₂) (Icc 0 T))
    (hneg : ∀ s ≤ 0, y₁ s = y₂ s)
    (hcurr : ∀ s ∈ Icc 0 T, ‖y₁ s - y₂ s‖ ≤ C * s ^ (α * (k : ℝ)))
    {t : ℝ} (ht_pos : 0 < t) (htT : t ≤ T) :
    ‖Real.exp (-ρ * t) • MeasureTheory.riemannLiouvilleIntegral α 0
        (tfsForcing A B f τ y₁) t -
      Real.exp (-ρ * t) • MeasureTheory.riemannLiouvilleIntegral α 0
        (tfsForcing A B f τ y₂) t‖ ≤
      Real.exp (|ρ| * T) * ((‖A‖ + ‖B‖ + 2 * Lf) * C *
        (Real.Gamma (α * (k : ℝ) + 1) / Real.Gamma (α + α * (k : ℝ) + 1) *
          t ^ (α + α * (k : ℝ)))) := by
  let K : ℝ := ‖A‖ + ‖B‖ + 2 * Lf
  have hrl₁ := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα
    (hF₁.mono (Icc_subset_Icc_right htT))
  have hrl₂ := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα
    (hF₂.mono (Icc_subset_Icc_right htT))
  rw [← smul_sub, ← MeasureTheory.riemannLiouvilleIntegral_sub hrl₁ hrl₂,
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hF_diff : ∀ s ∈ Ioo 0 t,
      ‖(tfsForcing A B f τ y₁ - tfsForcing A B f τ y₂) s‖ ≤
        (K * C) * (s - 0) ^ (α * (k : ℝ)) := by
    intro s hs
    have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans htT⟩
    have hs_del : ‖y₁ (s - τ) - y₂ (s - τ)‖ ≤ C * s ^ (α * (k : ℝ)) := by
      rcases le_or_gt (s - τ) 0 with hdel0 | hdel_pos
      · rw [hneg (s - τ) hdel0, sub_self, norm_zero]
        exact mul_nonneg hC (Real.rpow_nonneg hs.1.le _)
      · exact (hcurr (s - τ) ⟨hdel_pos.le, by linarith [hs_cc.2]⟩).trans <|
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hdel_pos.le (by linarith) (by positivity)) hC
    calc ‖tfsForcing A B f τ y₁ s - tfsForcing A B f τ y₂ s‖
        ≤ (‖A‖ + Lf) * ‖y₁ s - y₂ s‖ + (‖B‖ + Lf) * ‖y₁ (s - τ) - y₂ (s - τ)‖ :=
          norm_tfsForcing_sub_le hlip y₁ y₂ hs_cc
      _ ≤ (‖A‖ + Lf) * (C * s ^ (α * (k : ℝ))) + (‖B‖ + Lf) * (C * s ^ (α * (k : ℝ))) := by
          have hs_c := hcurr s hs_cc; gcongr
      _ = (K * C) * (s - 0) ^ (α * (k : ℝ)) := by dsimp [K]; rw [sub_zero]; ring
  have hmaj_cont : ContinuousOn (fun s : ℝ ↦ (K * C) * (s - 0) ^ (α * (k : ℝ))) (Icc 0 t) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]; exact continuousOn_const
    · have hk_pos : 0 < α * (k : ℝ) := mul_pos hα (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0))
      exact continuousOn_const.mul <|
        (continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hk_pos.le
  have hrl_bnd := MeasureTheory.norm_temperedRLIntegral_le_of_norm_le (ρ := 0) hα
    (MeasureTheory.ContinuousOn.temperedRLIntegrable (ρ := 0) hα hmaj_cont) hF_diff
  rw [MeasureTheory.temperedRLIntegral_zero_rho, MeasureTheory.temperedRLIntegral_zero_rho,
    show (fun s : ℝ ↦ (K * C) * (s - 0) ^ (α * (k : ℝ))) =
      (K * C) • fun s : ℝ ↦ (s - 0) ^ (α * (k : ℝ)) from rfl,
    MeasureTheory.riemannLiouvilleIntegral_const_smul,
    MeasureTheory.riemannLiouvilleIntegral_sub_rpow hα
      (by linarith [mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) k)]) ht_pos,
    smul_eq_mul, sub_zero] at hrl_bnd
  exact mul_le_mul (exp_neg_mul_le_exp_abs_mul ht_pos.le htT) hrl_bnd
    (norm_nonneg _) (by positivity)

/-- Global existence of a mild solution on $[-\tau, T]$ on a real Banach space $E$ for
$\alpha > 0$, $\tau \ge 0$, $T \ge 0$, $L_f \ge 0$, continuous $f$ satisfying
`IsTrajectoryLipschitz τ T Lf f`, and $\omega \in C([-\tau, 0], E)$. -/
theorem exists_isMildSolution [CompleteSpace E] {α ρ τ T Lf : ℝ} (A B : E →L[ℝ] E)
    (f : ℝ → E → E → E) (hα : 0 < α) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hLf : 0 ≤ Lf)
    (hf : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ ×ˢ univ))
    (hlip : IsTrajectoryLipschitz τ T Lf f) (ω : C(Icc (-τ) 0, E)) :
    ∃ y : ℝ → E, IsMildSolution α ρ τ T A B f ω y := by
  let clampNeg : ℝ → Icc (-τ) 0 := fun t ↦
    ⟨max (-τ) (min 0 t), ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩
  have hclampNeg_cont : Continuous clampNeg :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · refine ⟨fun t ↦ ω (clampNeg t), (ω.continuous.comp hclampNeg_cont).continuousOn,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · apply congrArg ω; ext; simp [clampNeg, min_eq_right ht.2, max_eq_right ht.1]
    · have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0; simp
  · let z₀ : Icc (-τ) 0 := ⟨0, ⟨by linarith, le_rfl⟩⟩
    let t₀ : Icc 0 T := ⟨0, ⟨le_rfl, hT_pos.le⟩⟩
    let S : Set C(Icc 0 T, E) := {u | u t₀ = ω z₀}
    have hS_closed : IsClosed S := isClosed_eq
      ((LipschitzWith.mk_one fun u v : C(Icc 0 T, E) ↦
        ContinuousMap.dist_apply_le_dist t₀).continuous) continuous_const
    have hS_complete : CompleteSpace S := hS_closed.completeSpace_coe
    have hS_nonempty : Nonempty S := ⟨⟨ContinuousMap.const (Icc 0 T) (ω z₀), rfl⟩⟩
    let clampPos : ℝ → Icc 0 T := fun t ↦
      ⟨max 0 (min T t), ⟨le_max_left _ _, max_le hT_pos.le (min_le_left _ _)⟩⟩
    have hclampPos_cont : Continuous clampPos :=
      Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
    let ext : S → ℝ → E := fun u t ↦ if t ≤ 0 then ω (clampNeg t) else u.1 (clampPos t)
    have hext_cont : ∀ u : S, Continuous (ext u) := fun u ↦ by
      refine continuous_if_le continuous_id continuous_const
        (ω.continuous.comp hclampNeg_cont).continuousOn
        (u.1.continuous.comp hclampPos_cont).continuousOn fun t ht ↦ ?_
      subst ht
      have hc1 : clampNeg 0 = z₀ := by ext; simp [clampNeg, z₀, hτ]
      have hc2 : clampPos 0 = t₀ := by ext; simp [clampPos, t₀, hT_pos.le]
      rw [hc1, hc2, u.2]
    have hext_neg : ∀ (u : S) {t : ℝ} (ht : t ∈ Icc (-τ) 0), ext u t = ω ⟨t, ht⟩ := by
      intro u t ht; simp only [ext, ht.2, ↓reduceIte]
      congr 1; ext; simp [clampNeg, min_eq_right ht.2, max_eq_right ht.1]
    have hext_pos : ∀ (u : S) {t : ℝ} (ht : t ∈ Icc 0 T), ext u t = u.1 ⟨t, ht⟩ := by
      intro u t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos'
      · simp only [ext, le_rfl, ↓reduceIte]
        have hc1 : clampNeg 0 = z₀ := by ext; simp [clampNeg, z₀, hτ]
        rw [hc1, ← u.2]
      · simp only [ext, not_le.mpr ht_pos', ↓reduceIte]
        congr 1; ext; simp [clampPos, min_eq_right ht.2, max_eq_right ht.1]
    let F : S → ℝ → E := fun u ↦ tfsForcing A B f τ (ext u)
    have hF_cont : ∀ u : S, ContinuousOn (F u) (Icc 0 T) := fun u ↦
      continuousOn_tfsForcing hτ hf (hext_cont u).continuousOn
    let g : S → ℝ → E := fun u t ↦
      Real.exp (-ρ * t) • ω z₀ +
        Real.exp (-ρ * t) • MeasureTheory.riemannLiouvilleIntegral α 0 (F u) t
    have hexp_cont : Continuous fun s : ℝ ↦ Real.exp (-ρ * s) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hg_cont : ∀ u : S, ContinuousOn (g u) (Icc 0 T) := fun u ↦
      (hexp_cont.continuousOn.smul continuousOn_const).add
        (hexp_cont.continuousOn.smul
          (MeasureTheory.continuousOn_riemannLiouvilleIntegral hα hT_pos.le (hF_cont u)))
    let Φ : S → S := fun u ↦
      ⟨⟨fun t ↦ g u t.1, (hg_cont u).comp_continuous continuous_subtype_val Subtype.prop⟩, by
        change g u 0 = ω z₀; simp [g]⟩
    let M : ℝ := Real.exp (|ρ| * T) * (‖A‖ + ‖B‖ + 2 * Lf)
    have hM_nn : 0 ≤ M := by positivity
    have hiter : ∀ (k : ℕ) (u v : S) (t : Icc 0 T),
        ‖(Φ^[k] u).1 t - (Φ^[k] v).1 t‖ ≤
          (M ^ k / Real.Gamma (α * (k : ℝ) + 1) * dist u v) * (t.1) ^ (α * (k : ℝ)) := by
      intro k
      induction k with
      | zero =>
        intro u v t
        simp only [Function.iterate_zero, id_eq, pow_zero, Nat.cast_zero, mul_zero, zero_add,
          Real.Gamma_one, div_one, one_mul, Real.rpow_zero, mul_one, ← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist t
      | succ k ih =>
        intro u v t
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hG_k : 0 < Real.Gamma (α * (k : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
        have hG_k1 : 0 < Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1) :=
          Real.Gamma_pos_of_pos (by positivity)
        rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos'
        · have ht_eq : t = t₀ := Subtype.ext ht0.symm
          rw [ht_eq, (Φ (Φ^[k] u)).2, (Φ (Φ^[k] v)).2, sub_self, norm_zero]
          exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
        · have hstep := norm_volterraStep_sub_le (ρ := ρ)
            (C := M ^ k / Real.Gamma (α * (k : ℝ) + 1) * dist u v) (k := k)
            hα hτ hLf (by positivity) hlip
            (hF_cont (Φ^[k] u)) (hF_cont (Φ^[k] v))
            (fun s hs0 ↦ by simp [ext, hs0])
            (fun s hs ↦ by rw [hext_pos _ hs, hext_pos _ hs]; exact ih u v ⟨s, hs⟩)
            ht_pos' t.2.2
          have hsub : (Φ (Φ^[k] u)).1 t - (Φ (Φ^[k] v)).1 t =
              Real.exp (-ρ * t.1) • MeasureTheory.riemannLiouvilleIntegral α 0 (F (Φ^[k] u)) t.1 -
                Real.exp (-ρ * t.1) • MeasureTheory.riemannLiouvilleIntegral α 0
                  (F (Φ^[k] v)) t.1 := by
            change g (Φ^[k] u) t.1 - g (Φ^[k] v) t.1 = _
            dsimp [g]; exact add_sub_add_left_eq_sub ..
          rw [hsub]
          refine hstep.trans_eq ?_
          dsimp only [M]
          rw [show α + α * (k : ℝ) = α * ((k + 1 : ℕ) : ℝ) by push_cast; ring, pow_succ]
          field_simp [hG_k.ne', hG_k1.ne']
    obtain ⟨k, hk⟩ := ((Real.hasSum_mittagLeffler hα 1 (M * T ^ α)).summable.tendsto_atTop_zero
      |>.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    have hdist_le : ∀ u v : S, dist (Φ^[k] u) (Φ^[k] v) ≤ (1 / 2 : ℝ) * dist u v := by
      intro u v
      change dist (Φ^[k] u).1 (Φ^[k] v).1 ≤ _
      rw [ContinuousMap.dist_le (by positivity)]
      intro t; rw [dist_eq_norm]
      have ht_rpow : t.1 ^ (α * (k : ℝ)) ≤ (T ^ α) ^ k :=
        (Real.rpow_le_rpow t.2.1 t.2.2 (by positivity)).trans_eq <|
          (Real.rpow_mul hT_pos.le α (k : ℝ)).trans (Real.rpow_natCast (T ^ α) k)
      have hG_k : 0 < Real.Gamma (α * (k : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
      calc ‖(Φ^[k] u).1 t - (Φ^[k] v).1 t‖
          ≤ (M ^ k / Real.Gamma (α * (k : ℝ) + 1) * dist u v) * (T ^ α) ^ k :=
            (hiter k u v t).trans (mul_le_mul_of_nonneg_left ht_rpow (by positivity))
        _ = ((M * T ^ α) ^ k / Real.Gamma (α * (k : ℝ) + 1)) * dist u v := by
            rw [mul_pow M (T ^ α) k]; ring
        _ ≤ (1 / 2 : ℝ) * dist u v := mul_le_mul_of_nonneg_right hk.le dist_nonneg
    have hcontr : ContractingWith (1 / 2 : ℝ≥0) (Φ^[k]) :=
      ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ by simpa using hdist_le u v⟩
    let u_star : S := hcontr.fixedPoint (Φ^[k])
    have hfix : Φ u_star = u_star := hcontr.isFixedPt_fixedPoint_iterate
    refine ⟨ext u_star, (hext_cont u_star).continuousOn, fun t ht ↦ hext_neg u_star ht,
      fun t ht ↦ ?_⟩
    have hy0 : ext u_star 0 = ω z₀ := hext_neg u_star ⟨by linarith, le_rfl⟩
    have hpt : u_star.1 ⟨t, ht⟩ = g u_star t :=
      (congrArg (fun w : S ↦ w.1 ⟨t, ht⟩) hfix).symm
    rw [hext_pos u_star ht, hpt, hy0, MeasureTheory.temperedRLIntegral_exp_neg_smul]

/-- Existence and uniqueness of a bundled continuous trajectory $Y \in C([-\tau, T], E)$ whose
clamped extension is a mild solution on a real Banach space $E$. -/
theorem existsUnique_continuousMap_isMildSolution [CompleteSpace E] {α ρ τ T Lf : ℝ}
    (A B : E →L[ℝ] E) (f : ℝ → E → E → E)
    (hα : 0 < α) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hLf : 0 ≤ Lf)
    (hf : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ ×ˢ univ))
    (hlip : IsTrajectoryLipschitz τ T Lf f) (ω : C(Icc (-τ) 0, E)) :
    ∃! Y : C(Icc (-τ) T, E),
      IsMildSolution α ρ τ T A B f ω (fun t ↦
        Y ⟨max (-τ) (min T t), ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩) := by
  obtain ⟨y, hy⟩ := exists_isMildSolution (ρ := ρ) A B f hα hτ hT hLf hf hlip ω
  let Y₀ : C(Icc (-τ) T, E) :=
    ⟨fun t ↦ y t.1, hy.1.comp_continuous continuous_subtype_val Subtype.prop⟩
  have hY₀ : IsMildSolution α ρ τ T A B f ω (fun t ↦
      Y₀ ⟨max (-τ) (min T t), ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩) := by
    refine hy.congr_of_eqOn hτ hT fun t ht ↦ ?_
    change y t = y (max (-τ) (min T t))
    rw [min_eq_right ht.2, max_eq_right ht.1]
  refine ⟨Y₀, hY₀, fun Y hY ↦ ?_⟩
  have heq := isMildSolution_eqOn_Icc hα hτ hT hLf hf hlip hY hY₀
  ext t
  have ht := heq t.2
  have hclamp : (⟨max (-τ) (min T t.1),
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩ : Icc (-τ) T) = t := by
    ext; simp [min_eq_right t.2.2, max_eq_right t.2.1]
  simpa [hclamp] using ht

/-- Global existence of a Caputo–Dzhrbashyan solution on $[-\tau, T]$ on a real Banach space $E$
for $0 < \alpha < 1$, $\tau \ge 0$, $T > 0$, $L_f \ge 0$, continuous $f$ satisfying
`IsTrajectoryLipschitz τ T Lf f`, and $\omega \in C([-\tau, 0], E)$. -/
theorem exists_isCaputoSolution [CompleteSpace E] {α ρ τ T Lf : ℝ} (A B : E →L[ℝ] E)
    (f : ℝ → E → E → E) (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 ≤ τ) (hT : 0 < T) (hLf : 0 ≤ Lf)
    (hf : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ ×ˢ univ))
    (hlip : IsTrajectoryLipschitz τ T Lf f) (ω : C(Icc (-τ) 0, E)) :
    ∃ y : ℝ → E, IsCaputoSolution α ρ τ T A B f ω y := by
  obtain ⟨y, hy⟩ := exists_isMildSolution (ρ := ρ) A B f hα0 hτ hT.le hLf hf hlip ω
  exact ⟨y, (isCaputoSolution_iff_isMildSolution hα0 hα1 hτ hT hf).mpr hy⟩

end ExistenceAndUniqueness

/-! ### 5. Finite-Time Stability -/

section FiniteTimeStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite-time stability of the delayed tempered fractional equation with respect to
$(\xi, \varepsilon, [0, T])$: every mild solution $y$ starting from an initial history
$\omega \in C([-\tau, 0], E)$ with $\|\omega\| < \xi$ satisfies $\|y(t)\| < \varepsilon$ for all
$t \in [0, T]$. -/
def IsFiniteTimeStable (α ρ τ T ξ ε : ℝ) (A B : E →L[ℝ] E) (f : ℝ → E → E → E) : Prop :=
  ∀ ω : C(Icc (-τ) 0, E), ‖ω‖ < ξ →
    ∀ y : ℝ → E, IsMildSolution α ρ τ T A B f ω y → ∀ t ∈ Icc 0 T, ‖y t‖ < ε

@[simp, grind =]
theorem isFiniteTimeStable_iff {α ρ τ T ξ ε : ℝ} {A B : E →L[ℝ] E} {f : ℝ → E → E → E} :
    IsFiniteTimeStable α ρ τ T ξ ε A B f ↔
      ∀ ω : C(Icc (-τ) 0, E), ‖ω‖ < ξ →
        ∀ y : ℝ → E, IsMildSolution α ρ τ T A B f ω y → ∀ t ∈ Icc 0 T, ‖y t‖ < ε :=
  Iff.rfl

/-- Finite-time stability transfers automatically to classical $C^1([0, T]; E)$ solutions on a
real Banach space $E$ whenever $0 < \alpha < 1$. -/
theorem IsFiniteTimeStable.norm_lt_of_isClassicalSolution [CompleteSpace E]
    {α ρ τ T ξ ε : ℝ} {A B : E →L[ℝ] E} {f : ℝ → E → E → E}
    (hstab : IsFiniteTimeStable α ρ τ T ξ ε A B f) (hα0 : 0 < α) (hα1 : α < 1)
    {ω : C(Icc (-τ) 0, E)} (hω : ‖ω‖ < ξ) {y : ℝ → E}
    (hy : IsClassicalSolution α ρ τ T A B f ω y) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖y t‖ < ε :=
  hstab ω hω y (hy.isMildSolution hα0 hα1) t ht

/-- On any nontrivial real Banach space $E$, finite-time stability with $\xi > 0$, $\alpha > 0$,
$\tau \ge 0$, $T \ge 0$, and continuous trajectory-Lipschitz $f$ forces $\xi \le \varepsilon$. -/
theorem IsFiniteTimeStable.xi_le_eps [Nontrivial E] [CompleteSpace E]
    {α ρ τ T ξ ε Lf : ℝ} {A B : E →L[ℝ] E} {f : ℝ → E → E → E}
    (hstab : IsFiniteTimeStable α ρ τ T ξ ε A B f)
    (hα : 0 < α) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hξ : 0 < ξ) (hLf : 0 ≤ Lf)
    (hf : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ ×ˢ univ))
    (hlip : IsTrajectoryLipschitz τ T Lf f) :
    ξ ≤ ε := by
  by_contra! hlt
  let r : ℝ := (max ε 0 + ξ) / 2
  have hmax_lt : max ε 0 < ξ := max_lt hlt hξ
  have hr_pos : 0 < r := by dsimp [r]; linarith [le_max_right ε 0]
  have hr_lt_ξ : r < ξ := by dsimp [r]; linarith
  have hε_lt_r : ε < r := by dsimp [r]; linarith [le_max_left ε 0]
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v : E := (r / ‖w‖) • w
  have hv_norm : ‖v‖ = r := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr_pos hw_pos),
      div_mul_cancel₀ _ hw_pos.ne']
  let ω : C(Icc (-τ) 0, E) := ContinuousMap.const (Icc (-τ) 0) v
  have hω_lt : ‖ω‖ < ξ :=
    (ContinuousMap.norm_lt_iff ω hξ).mpr fun _ ↦ by simp [ω, hv_norm, hr_lt_ξ]
  obtain ⟨y, hy⟩ := exists_isMildSolution (ρ := ρ) A B f hα hτ hT hLf hf hlip ω
  have hy0_lt : ‖y 0‖ < ε := hstab ω hω_lt y hy 0 ⟨le_rfl, hT⟩
  have hy0_eq : y 0 = v := hy.2.1 0 ⟨by linarith, le_rfl⟩
  rw [hy0_eq, hv_norm] at hy0_lt
  linarith

end FiniteTimeStability

end Papers.arxiv_2311_06608
