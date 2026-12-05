module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Wu, "Simple blow-up solutions of
   singular Liouville equations", arXiv:2305.07264v1, https://arxiv.org/abs/2305.07264v1, DOI:
   https://doi.org/10.1090/proc/16639. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Distribution.TestFunction.Dilation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Singular Liouville Equations, Blow-Up Definitions, and Rescaling Bridges

Foundational definitions, calculus identities, and rescaling bridges for planar singular Liouville
equations $\Delta u + |x|^{2\alpha} h(x) e^{u(x)} = 0$ on $B_1 \subset \mathbb{C}$ ($\alpha > -1$),
proved under standard Lean axioms.

## Main declarations

* `openBall`, `dilateOpenBallTestFunction`, `isC3CoeffBound`: discs, dilation, smooth $C^3$ bounds.
* `isClassicalSingularLiouvilleSol`, `isDistributionalSingularLiouvilleSol`,
  `isSingularLiouvilleSol`, `laplacian_eq_at_zero_of_nonneg`: classical/distributional solutions.
* `hasBoundedBoundaryOscillation`, `hasUniformEnergyBound`, `circleAverage`,
  `isHarmonicOscillationEliminator`, `hasNonVanishingCoeffAndEliminator`, `gradient_log_eq`,
  `laplacian_log_eq`: boundary oscillation, energy, circle average, $\psi_k$, and $\log$ rules.
* `isOnlyOriginBlowUp`, `satisfiesSphericalHarnack`, `standardBubble`, `blowUpScale`, `rescaledSol`,
  `isSimpleBlowUp`: blow-up definitions and rescaling bridges from $B(0, \varepsilon_k^{-1})$.

## Source correspondence

`main.tex` (`arXiv:2305.07264`) §§1–2: `\label{main-2}`,
`\label{h-assump}`, `\label{BOF}`, `\label{unif-en}`, `\label{psi-eq}`, `\label{h-assum-2}`,
blow-up scaling, standard bubble $U_k$, simple blow-up, and rescaling bridges.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_07264

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Distributions Gradient Pointwise Topology

/-! ### Open Balls and Test-Function Dilation -/

/-- The open disc in `ℂ` of center `c` and radius `r`, bundled as `Opens ℂ`. -/
@[expose] def openBall (c : ℂ) (r : ℝ) : Opens ℂ := ⟨ball c r, isOpen_ball⟩
/-- Definitional unfolding of `openBall`. -/
theorem openBall_def (c : ℂ) (r : ℝ) : openBall c r = ⟨ball c r, isOpen_ball⟩ := rfl
@[simp] theorem coe_openBall (c : ℂ) (r : ℝ) : (openBall c r : Set ℂ) = ball c r := rfl
@[simp] theorem mem_openBall {c z : ℂ} {r : ℝ} : z ∈ openBall c r ↔ z ∈ ball c r := Iff.rfl

/-- Dilation of a test function on `openBall 0 R₁` to `openBall 0 R₂` for `0 < c`, `c * R₁ ≤ R₂`. -/
def dilateOpenBallTestFunction {R₁ R₂ c : ℝ} (hc : 0 < c) (hR : c * R₁ ≤ R₂)
    (φ : 𝓓(openBall 0 R₁, ℝ)) : 𝓓(openBall 0 R₂, ℝ) :=
  TauCeti.dilateTestFunction hc.ne' (fun y hy ↦ by
    rw [coe_openBall, mem_ball, dist_zero_right] at hy ⊢; rw [norm_smul, Real.norm_of_nonneg hc.le]
    exact (mul_lt_mul_of_pos_left hy hc).trans_le hR) φ
@[simp] theorem dilateOpenBallTestFunction_apply {R₁ R₂ c : ℝ} (hc : 0 < c) (hR : c * R₁ ≤ R₂)
    (φ : 𝓓(openBall 0 R₁, ℝ)) (y : ℂ) : dilateOpenBallTestFunction hc hR φ y = φ (c⁻¹ • y) :=
  TauCeti.dilateTestFunction_apply hc.ne' _ φ y

/-! ### Coefficient Regularity and Uniform Bounds -/

/-- Smoothness (`C^∞`) and uniform positive lower/upper and $C^3$ bounds on `h` on `ball 0 1`. -/
def isC3CoeffBound (h : ℕ → ℂ → ℝ) (c₁ : ℝ) : Prop :=
  0 < c₁ ∧ ∀ k : ℕ, ContDiffOn ℝ ⊤ (h k) (ball 0 1) ∧ ∀ x ∈ ball (0 : ℂ) 1, c₁⁻¹ ≤ h k x ∧
    h k x ≤ c₁ ∧ ‖iteratedFDeriv ℝ 1 (h k) x‖ ≤ c₁ ∧ ‖iteratedFDeriv ℝ 2 (h k) x‖ ≤ c₁ ∧
    ‖iteratedFDeriv ℝ 3 (h k) x‖ ≤ c₁
/-- Definitional unfolding of `isC3CoeffBound`. -/
theorem isC3CoeffBound_def (h : ℕ → ℂ → ℝ) (c₁ : ℝ) : isC3CoeffBound h c₁ ↔ 0 < c₁ ∧
    ∀ k : ℕ, ContDiffOn ℝ ⊤ (h k) (ball 0 1) ∧ ∀ x ∈ ball (0 : ℂ) 1, c₁⁻¹ ≤ h k x ∧
      h k x ≤ c₁ ∧ ‖iteratedFDeriv ℝ 1 (h k) x‖ ≤ c₁ ∧ ‖iteratedFDeriv ℝ 2 (h k) x‖ ≤ c₁ ∧
      ‖iteratedFDeriv ℝ 3 (h k) x‖ ≤ c₁ := Iff.rfl
@[simp] theorem isC3CoeffBound_iff (h : ℕ → ℂ → ℝ) (c₁ : ℝ) : isC3CoeffBound h c₁ ↔ 0 < c₁ ∧
    ∀ k : ℕ, ContDiffOn ℝ ⊤ (h k) (ball 0 1) ∧ ∀ x ∈ ball (0 : ℂ) 1, c₁⁻¹ ≤ h k x ∧
      h k x ≤ c₁ ∧ ‖iteratedFDeriv ℝ 1 (h k) x‖ ≤ c₁ ∧ ‖iteratedFDeriv ℝ 2 (h k) x‖ ≤ c₁ ∧
      ‖iteratedFDeriv ℝ 3 (h k) x‖ ≤ c₁ := Iff.rfl
/-- `C^3` regularity on `ball 0 1` under `isC3CoeffBound`. -/
theorem isC3CoeffBound.contDiffOn_three {h : ℕ → ℂ → ℝ} {c₁ : ℝ} (hh : isC3CoeffBound h c₁)
    (k : ℕ) : ContDiffOn ℝ 3 (h k) (ball 0 1) :=
  (hh.2 k).1.of_le le_top
/-- Strict positivity `0 < h k x` on `ball 0 1` under `isC3CoeffBound`. -/
theorem isC3CoeffBound.h_pos {h : ℕ → ℂ → ℝ} {c₁ : ℝ} (hh : isC3CoeffBound h c₁) (k : ℕ)
    {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) : 0 < h k x :=
  (inv_pos.mpr hh.1).trans_le ((hh.2 k).2 x hx).1
/-- Directional derivative bound `|iteratedFDeriv ℝ m (h k) x v| ≤ c₁` for `m ∈ {1, 2, 3}`
and vectors `v : Fin m → ℂ` with `‖v i‖ ≤ 1`. -/
theorem isC3CoeffBound.abs_iteratedFDeriv_apply_le {h : ℕ → ℂ → ℝ} {c₁ : ℝ}
    (hh : isC3CoeffBound h c₁) {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3) (k : ℕ)
    {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) (v : Fin m → ℂ) (hv : ∀ i : Fin m, ‖v i‖ ≤ 1) :
    |iteratedFDeriv ℝ m (h k) x v| ≤ c₁ := by
  have hn : ‖iteratedFDeriv ℝ m (h k) x‖ ≤ c₁ := by
    rcases hm with rfl | rfl | rfl
    exacts [((hh.2 k).2 x hx).2.2.1, ((hh.2 k).2 x hx).2.2.2.1, ((hh.2 k).2 x hx).2.2.2.2]
  rw [← Real.norm_eq_abs]
  exact ((iteratedFDeriv ℝ m (h k) x).le_opNorm v).trans ((mul_le_mul_of_nonneg_left
    (Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hv i)) (norm_nonneg _)).trans
    (by simpa using hn))
/-- Directional derivative bound `|iteratedFDeriv ℝ m (h k) x v| ≤ c₁` for unit vectors. -/
theorem isC3CoeffBound.abs_iteratedFDeriv_apply_le_of_norm_eq_one {h : ℕ → ℂ → ℝ} {c₁ : ℝ}
    (hh : isC3CoeffBound h c₁) {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3) (k : ℕ)
    {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) (v : Fin m → ℂ) (hv : ∀ i : Fin m, ‖v i‖ = 1) :
    |iteratedFDeriv ℝ m (h k) x v| ≤ c₁ :=
  hh.abs_iteratedFDeriv_apply_le hm k hx v (fun i ↦ (hv i).le)

/-! ### Classical and Distributional Singular Liouville Solutions -/

/-- Classical singular Liouville solution on `B_1`: continuous on `closedBall 0 1`, `C²` on
`ball 0 1 \ {0}` (and `ball 0 1` when `0 ≤ α`), solving `laplacian u + ‖x‖^(2α) h e^u = 0`. -/
def isClassicalSingularLiouvilleSol (α : ℝ) (h u : ℂ → ℝ) : Prop :=
  ContinuousOn u (closedBall 0 1) ∧ ContDiffOn ℝ 2 u (ball 0 1 \ {0}) ∧
  (0 ≤ α → ContDiffOn ℝ 2 u (ball 0 1)) ∧ ∀ x ∈ ball (0 : ℂ) 1 \ {0},
    laplacian u x + ‖x‖ ^ (2 * α) * h x * Real.exp (u x) = 0
/-- Definitional unfolding of `isClassicalSingularLiouvilleSol`. -/
theorem isClassicalSingularLiouvilleSol_def (α : ℝ) (h u : ℂ → ℝ) :
    isClassicalSingularLiouvilleSol α h u ↔ ContinuousOn u (closedBall 0 1) ∧
      ContDiffOn ℝ 2 u (ball 0 1 \ {0}) ∧ (0 ≤ α → ContDiffOn ℝ 2 u (ball 0 1)) ∧
      ∀ x ∈ ball (0 : ℂ) 1 \ {0}, laplacian u x + ‖x‖ ^ (2 * α) * h x * Real.exp (u x) = 0 :=
  Iff.rfl
@[simp] theorem isClassicalSingularLiouvilleSol_iff (α : ℝ) (h u : ℂ → ℝ) :
    isClassicalSingularLiouvilleSol α h u ↔ ContinuousOn u (closedBall 0 1) ∧
      ContDiffOn ℝ 2 u (ball 0 1 \ {0}) ∧ (0 ≤ α → ContDiffOn ℝ 2 u (ball 0 1)) ∧
      ∀ x ∈ ball (0 : ℂ) 1 \ {0}, laplacian u x + ‖x‖ ^ (2 * α) * h x * Real.exp (u x) = 0 :=
  Iff.rfl
/-- When `0 ≤ α` and `h` is continuous on `ball 0 1`, a classical solution solves the PDE at `0`. -/
theorem laplacian_eq_at_zero_of_nonneg {α : ℝ} {h u : ℂ → ℝ}
    (hu : isClassicalSingularLiouvilleSol α h u) (hα : 0 ≤ α) (hh : ContinuousOn h (ball 0 1)) :
    laplacian u 0 + ‖(0 : ℂ)‖ ^ (2 * α) * h 0 * Real.exp (u 0) = 0 := by
  let F : ℂ → ℝ := fun x ↦ laplacian u x + ‖x‖ ^ (2 * α) * h x * Real.exp (u x)
  have hr : Continuous (fun x : ℂ ↦ ‖x‖ ^ (2 * α)) := by
    rcases eq_or_lt_of_le hα with rfl | _
    · simpa only [mul_zero, Real.rpow_zero] using continuous_const
    · exact continuous_norm.rpow continuous_const fun _ ↦ Or.inr (by positivity)
  have hF : ContinuousOn F (ball 0 1) := ((hu.2.2.1 hα).continuousOn_laplacian isOpen_ball).add
    ((hr.continuousOn.mul hh).mul (Real.continuous_exp.comp_continuousOn
      (hu.1.mono ball_subset_closedBall)))
  have hne : NeBot (𝓝[≠] (0 : ℂ)) := inferInstance
  exact tendsto_nhds_unique ((hF.continuousAt (isOpen_ball.mem_nhds
    (mem_ball_self zero_lt_one))).tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ)))
    (tendsto_const_nhds.congr' (by
      filter_upwards [nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ) (ball_mem_nhds (0 : ℂ) zero_lt_one),
        self_mem_nhdsWithin (a := (0 : ℂ)) (s := {(0 : ℂ)}ᶜ)] with x hx1 hx2
      exact (hu.2.2.2 x ⟨hx1, hx2⟩).symm))

/-- Distributional singular Liouville solution on `B_1`: continuous on `closedBall 0 1`,
integrable nonlinearity on `ball 0 1`, and `∫ Δφ · u + ∫ |x|^{2α} h e^u φ = 0`. -/
def isDistributionalSingularLiouvilleSol (α : ℝ) (h u : ℂ → ℝ) : Prop :=
  ContinuousOn u (closedBall 0 1) ∧
  IntegrableOn (fun x : ℂ ↦ ‖x‖ ^ (2 * α) * h x * Real.exp (u x)) (ball 0 1) ∧
  ∀ φ : 𝓓(openBall (0 : ℂ) 1, ℝ), (∫ x : ℂ, laplacian (φ : ℂ → ℝ) x * u x) +
    (∫ x : ℂ, ‖x‖ ^ (2 * α) * h x * Real.exp (u x) * φ x) = 0
/-- Definitional unfolding of `isDistributionalSingularLiouvilleSol`. -/
theorem isDistributionalSingularLiouvilleSol_def (α : ℝ) (h u : ℂ → ℝ) :
    isDistributionalSingularLiouvilleSol α h u ↔ ContinuousOn u (closedBall 0 1) ∧
      IntegrableOn (fun x : ℂ ↦ ‖x‖ ^ (2 * α) * h x * Real.exp (u x)) (ball 0 1) ∧
      ∀ φ : 𝓓(openBall (0 : ℂ) 1, ℝ), (∫ x : ℂ, laplacian (φ : ℂ → ℝ) x * u x) +
        (∫ x : ℂ, ‖x‖ ^ (2 * α) * h x * Real.exp (u x) * φ x) = 0 := Iff.rfl
theorem isDistributionalSingularLiouvilleSol_iff (α : ℝ) (h u : ℂ → ℝ) :
    isDistributionalSingularLiouvilleSol α h u ↔ ContinuousOn u (closedBall 0 1) ∧
      IntegrableOn (fun x : ℂ ↦ ‖x‖ ^ (2 * α) * h x * Real.exp (u x)) (ball 0 1) ∧
      ∀ φ : 𝓓(openBall (0 : ℂ) 1, ℝ), (∫ x : ℂ, laplacian (φ : ℂ → ℝ) x * u x) +
        (∫ x : ℂ, ‖x‖ ^ (2 * α) * h x * Real.exp (u x) * φ x) = 0 := Iff.rfl

/-- Singular Liouville solution on `B_1`: both classical and distributional. -/
def isSingularLiouvilleSol (α : ℝ) (h u : ℂ → ℝ) : Prop :=
  isClassicalSingularLiouvilleSol α h u ∧ isDistributionalSingularLiouvilleSol α h u
/-- Definitional unfolding of `isSingularLiouvilleSol`. -/
theorem isSingularLiouvilleSol_def (α : ℝ) (h u : ℂ → ℝ) : isSingularLiouvilleSol α h u ↔
    isClassicalSingularLiouvilleSol α h u ∧ isDistributionalSingularLiouvilleSol α h u := Iff.rfl
theorem isSingularLiouvilleSol_iff (α : ℝ) (h u : ℂ → ℝ) : isSingularLiouvilleSol α h u ↔
    isClassicalSingularLiouvilleSol α h u ∧ isDistributionalSingularLiouvilleSol α h u := Iff.rfl
/-- For `-1 < α` and continuous `g, w` on `closedBall 0 R`, `‖y‖^(2α) g(y) e^{w(y)}` is
integrable on `ball 0 R`. -/
theorem integrableOn_singular_liouville_rhs {α R : ℝ} {g w : ℂ → ℝ}
    (hα : -1 < α) (hg : ContinuousOn g (closedBall 0 R)) (hw : ContinuousOn w (closedBall 0 R)) :
    IntegrableOn (fun y : ℂ ↦ ‖y‖ ^ (2 * α) * g y * Real.exp (w y)) (ball 0 R) := by
  have hgw := hg.mul (Real.continuous_exp.comp_continuousOn hw)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hgw
  refine ((TauCeti.integrableOn_norm_rpow_ball (E := ℂ) (mu := volume) (s := 2 * α)
    (by rw [Complex.finrank_real_complex]; norm_num; linarith) (R := R)).const_mul M).mono'
    (((continuous_norm.measurable.pow_const (2 * α)).aestronglyMeasurable.mul
      ((hgw.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet)).congr
        (ae_of_all _ fun y ↦ (mul_assoc _ _ _).symm)) ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
  have hr : 0 ≤ ‖y‖ ^ (2 * α) := Real.rpow_nonneg (norm_nonneg y) _
  rw [mul_assoc, norm_mul, Real.norm_of_nonneg hr, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM y (ball_subset_closedBall hy)) hr
/-- When `0 ≤ α` and `h` is continuous on `closedBall 0 1`, classical implies full solution. -/
theorem isSingularLiouvilleSol_of_classical_of_nonneg {α : ℝ} {h u : ℂ → ℝ}
    (hα : 0 ≤ α) (hh : ContinuousOn h (closedBall 0 1))
    (hu : isClassicalSingularLiouvilleSol α h u) : isSingularLiouvilleSol α h u := by
  refine ⟨hu, hu.1, integrableOn_singular_liouville_rhs (by linarith) hh hu.1, fun φ ↦ ?_⟩
  have hgreen := (hu.2.2.1 hα).integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
  simp only [smul_eq_mul] at hgreen
  have hpt : (fun x : ℂ ↦ (φ : ℂ → ℝ) x * laplacian u x) =
      fun x : ℂ ↦ -(‖x‖ ^ (2 * α) * h x * Real.exp (u x) * φ x) := funext fun x ↦ by
    by_cases hx : x ∈ ball (0 : ℂ) 1
    · by_cases hx0 : x = 0
      · subst hx0; linear_combination (φ 0) *
          laplacian_eq_at_zero_of_nonneg hu hα (hh.mono ball_subset_closedBall)
      · linear_combination (φ x) * hu.2.2.2 x ⟨hx, hx0⟩
    · simp [φ.zero_on_compl hx]
  rw [hgreen, hpt, integral_neg, neg_add_cancel]

/-! ### Boundary Oscillation, Uniform Energy, and Harmonic Eliminator -/

/-- Uniform boundary oscillation bound `|u k x - u k y| ≤ C` on `sphere 0 1`. -/
def hasBoundedBoundaryOscillation (u : ℕ → ℂ → ℝ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ k : ℕ, ∀ x ∈ sphere (0 : ℂ) 1, ∀ y ∈ sphere (0 : ℂ) 1, |u k x - u k y| ≤ C
/-- Definitional unfolding of `hasBoundedBoundaryOscillation`. -/
theorem hasBoundedBoundaryOscillation_def (u : ℕ → ℂ → ℝ) (C : ℝ) :
    hasBoundedBoundaryOscillation u C ↔ 0 < C ∧ ∀ k : ℕ, ∀ x ∈ sphere (0 : ℂ) 1,
      ∀ y ∈ sphere (0 : ℂ) 1, |u k x - u k y| ≤ C := Iff.rfl
theorem hasBoundedBoundaryOscillation_iff (u : ℕ → ℂ → ℝ) (C : ℝ) :
    hasBoundedBoundaryOscillation u C ↔ 0 < C ∧ ∀ k : ℕ, ∀ x ∈ sphere (0 : ℂ) 1,
      ∀ y ∈ sphere (0 : ℂ) 1, |u k x - u k y| ≤ C := Iff.rfl
/-- Monotonicity of `hasBoundedBoundaryOscillation` in `C`. -/
theorem hasBoundedBoundaryOscillation.mono {u : ℕ → ℂ → ℝ} {C C' : ℝ}
    (hu : hasBoundedBoundaryOscillation u C) (hCC' : C ≤ C') :
    hasBoundedBoundaryOscillation u C' :=
  ⟨hu.1.trans_le hCC', fun k x hx y hy ↦ (hu.2 k x hx y hy).trans hCC'⟩

/-- Uniform energy bound `∫ x in ball 0 1, ‖x‖ ^ (2 * α) * h k x * Real.exp (u k x) < C`. -/
def hasUniformEnergyBound (α : ℝ) (h u : ℕ → ℂ → ℝ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ k : ℕ, IntegrableOn (fun x : ℂ ↦ ‖x‖ ^ (2 * α) * h k x * Real.exp (u k x))
    (ball 0 1) ∧ ∫ x in ball (0 : ℂ) 1, ‖x‖ ^ (2 * α) * h k x * Real.exp (u k x) < C
/-- Definitional unfolding of `hasUniformEnergyBound`. -/
theorem hasUniformEnergyBound_def (α : ℝ) (h u : ℕ → ℂ → ℝ) (C : ℝ) :
    hasUniformEnergyBound α h u C ↔ 0 < C ∧ ∀ k : ℕ,
      IntegrableOn (fun x : ℂ ↦ ‖x‖ ^ (2 * α) * h k x * Real.exp (u k x)) (ball 0 1) ∧
      ∫ x in ball (0 : ℂ) 1, ‖x‖ ^ (2 * α) * h k x * Real.exp (u k x) < C := Iff.rfl
theorem hasUniformEnergyBound_iff (α : ℝ) (h u : ℕ → ℂ → ℝ) (C : ℝ) :
    hasUniformEnergyBound α h u C ↔ 0 < C ∧ ∀ k : ℕ,
      IntegrableOn (fun x : ℂ ↦ ‖x‖ ^ (2 * α) * h k x * Real.exp (u k x)) (ball 0 1) ∧
      ∫ x in ball (0 : ℂ) 1, ‖x‖ ^ (2 * α) * h k x * Real.exp (u k x) < C := Iff.rfl
/-- Monotonicity of `hasUniformEnergyBound` in `C`. -/
theorem hasUniformEnergyBound.mono {α : ℝ} {h u : ℕ → ℂ → ℝ} {C C' : ℝ}
    (hu : hasUniformEnergyBound α h u C) (hCC' : C ≤ C') : hasUniformEnergyBound α h u C' :=
  ⟨hu.1.trans_le hCC', fun k ↦ ⟨(hu.2 k).1, (hu.2 k).2.trans_le hCC'⟩⟩

/-- The average `(2 * π)⁻¹ ∫_0^{2π} f(e^{iθ}) dθ` of `f : ℂ → ℝ` on the unit circle. -/
def circleAverage (f : ℂ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (θ * Complex.I))
/-- Definitional unfolding of `circleAverage`. -/
theorem circleAverage_def (f : ℂ → ℝ) : circleAverage f =
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (θ * Complex.I)) := by rfl
@[simp] theorem circleAverage_const (c : ℝ) : circleAverage (fun _ : ℂ ↦ c) = c := by
  rw [circleAverage_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
/-- Oscillation bound between boundary values on `sphere 0 1` and `circleAverage f`. -/
theorem abs_sub_circleAverage_le {f : ℂ → ℝ} {C : ℝ} (hf : ContinuousOn f (sphere 0 1))
    (hosc : ∀ x ∈ sphere (0 : ℂ) 1, ∀ y ∈ sphere (0 : ℂ) 1, |f x - f y| ≤ C)
    {x : ℂ} (hx : x ∈ sphere (0 : ℂ) 1) : |f x - circleAverage f| ≤ C := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hmap : MapsTo (fun θ : ℝ ↦ Complex.exp (θ * Complex.I)) (uIcc 0 (2 * Real.pi))
      (sphere 0 1) := fun θ _ ↦ by simp [Complex.norm_exp_ofReal_mul_I]
  have hint : IntervalIntegrable (fun θ : ℝ ↦ f (Complex.exp (θ * Complex.I))) volume 0
      (2 * Real.pi) := (hf.comp (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (θ * Complex.I)).continuousOn hmap).intervalIntegrable
  rw [show f x - circleAverage f =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (f x - f (Complex.exp (θ * Complex.I))) by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hpi.ne', circleAverage_def], abs_mul, abs_of_pos (inv_pos.mpr hpi)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
    (C := C) (f := fun θ ↦ f x - f (Complex.exp (θ * Complex.I))) fun θ hθ ↦ by
      rw [Real.norm_eq_abs]; exact hosc x hx _ (hmap (uIoc_subset_uIcc hθ))
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hpi] at hb
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hpi.le)).trans_eq
    (by rw [mul_comm C, inv_mul_cancel_left₀ hpi.ne'])

/-- Harmonic boundary-oscillation eliminator `ψ_k` on `B_1`: harmonic on `ball 0 1`, continuous
on `closedBall 0 1`, and equal to `u k x - circleAverage (u k)` on `sphere 0 1`. -/
def isHarmonicOscillationEliminator (u ψ : ℕ → ℂ → ℝ) : Prop :=
  ∀ k : ℕ, HarmonicOnNhd (ψ k) (ball 0 1) ∧ ContinuousOn (ψ k) (closedBall 0 1) ∧
    ∀ x ∈ sphere (0 : ℂ) 1, ψ k x = u k x - circleAverage (u k)
/-- Definitional unfolding of `isHarmonicOscillationEliminator`. -/
theorem isHarmonicOscillationEliminator_def (u ψ : ℕ → ℂ → ℝ) :
    isHarmonicOscillationEliminator u ψ ↔ ∀ k : ℕ, HarmonicOnNhd (ψ k) (ball 0 1) ∧
      ContinuousOn (ψ k) (closedBall 0 1) ∧
      ∀ x ∈ sphere (0 : ℂ) 1, ψ k x = u k x - circleAverage (u k) := Iff.rfl
theorem isHarmonicOscillationEliminator_iff (u ψ : ℕ → ℂ → ℝ) :
    isHarmonicOscillationEliminator u ψ ↔ ∀ k : ℕ, HarmonicOnNhd (ψ k) (ball 0 1) ∧
      ContinuousOn (ψ k) (closedBall 0 1) ∧
      ∀ x ∈ sphere (0 : ℂ) 1, ψ k x = u k x - circleAverage (u k) := Iff.rfl
/-- Uniform boundary bound `|ψ k x| ≤ C` on `sphere 0 1` under bounded oscillation `C`. -/
theorem isHarmonicOscillationEliminator.abs_le_of_boundedBoundaryOscillation {u ψ : ℕ → ℂ → ℝ}
    {C : ℝ} (hψ : isHarmonicOscillationEliminator u ψ) (hosc : hasBoundedBoundaryOscillation u C)
    (k : ℕ) (hu_cont : ContinuousOn (u k) (sphere 0 1))
    {x : ℂ} (hx : x ∈ sphere (0 : ℂ) 1) : |ψ k x| ≤ C := by
  rw [(hψ k).2.2 x hx]; exact abs_sub_circleAverage_le hu_cont (hosc.2 k) hx

/-- Non-vanishing gradient and Laplacian bounds on `Real.log ∘ h k` and `ψ k` at `0`. -/
def hasNonVanishingCoeffAndEliminator (h ψ : ℕ → ℂ → ℝ) (c₁ : ℝ) : Prop :=
  0 < c₁ ∧ ∀ k : ℕ, c₁ ≤ ‖gradient (fun x ↦ Real.log (h k x)) 0 + gradient (ψ k) 0‖ ∧
    c₁ ≤ |laplacian (fun x ↦ Real.log (h k x)) 0|
/-- Definitional unfolding of `hasNonVanishingCoeffAndEliminator`. -/
theorem hasNonVanishingCoeffAndEliminator_def (h ψ : ℕ → ℂ → ℝ) (c₁ : ℝ) :
    hasNonVanishingCoeffAndEliminator h ψ c₁ ↔ 0 < c₁ ∧ ∀ k : ℕ,
      c₁ ≤ ‖gradient (fun x ↦ Real.log (h k x)) 0 + gradient (ψ k) 0‖ ∧
      c₁ ≤ |laplacian (fun x ↦ Real.log (h k x)) 0| := Iff.rfl
theorem hasNonVanishingCoeffAndEliminator_iff (h ψ : ℕ → ℂ → ℝ) (c₁ : ℝ) :
    hasNonVanishingCoeffAndEliminator h ψ c₁ ↔ 0 < c₁ ∧ ∀ k : ℕ,
      c₁ ≤ ‖gradient (fun x ↦ Real.log (h k x)) 0 + gradient (ψ k) 0‖ ∧
      c₁ ≤ |laplacian (fun x ↦ Real.log (h k x)) 0| := Iff.rfl
/-- Chain rule for the gradient of `Real.log ∘ f` at a `C²` point with `f x ≠ 0`. -/
theorem gradient_log_eq {f : ℂ → ℝ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x) (hfx : f x ≠ 0) :
    gradient (fun y ↦ Real.log (f y)) x = (f x)⁻¹ • gradient f x :=
  ((Real.hasDerivAt_log hfx).comp_hasGradientAt
    (hf.differentiableAt (by norm_num)).hasGradientAt).gradient
/-- Chain rule for the Laplacian of `Real.log ∘ f` at a `C²` point with `f x ≠ 0`. -/
theorem laplacian_log_eq {f : ℂ → ℝ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x) (hfx : f x ≠ 0) :
    laplacian (fun y ↦ Real.log (f y)) x = laplacian f x / f x - ‖gradient f x‖ ^ 2 / f x ^ 2 := by
  have hd2 : deriv (deriv Real.log) (f x) = -(f x ^ 2)⁻¹ := by
    have hev : deriv Real.log =ᶠ[𝓝 (f x)] Inv.inv := by
      filter_upwards [isOpen_ne.mem_nhds hfx] with t _
      exact Real.deriv_log t
    rw [hev.deriv_eq, (hasDerivAt_inv hfx).deriv]
  have hc : laplacian (fun y ↦ Real.log (f y)) x =
      deriv (deriv Real.log) (f x) * ‖gradient f x‖ ^ 2 + deriv Real.log (f x) * laplacian f x :=
    (Real.contDiffAt_log.mpr hfx).laplacian_comp hf
  rw [hc, Real.deriv_log (f x), hd2]; ring

/-! ### Blow-Up Profile, Spherical Harnack, and Simple Blow-Up -/

/-- `0` is the only blow-up point of `u` in `ball 0 1`. -/
def isOnlyOriginBlowUp (u : ℕ → ℂ → ℝ) : Prop :=
  Tendsto (fun k ↦ u k 0) atTop atTop ∧ ∀ x₀ ∈ ball (0 : ℂ) 1 \ {0},
    ∃ r > 0, ball x₀ r ⊆ ball 0 1 \ {0} ∧ ∃ M : ℝ, ∀ k : ℕ, ∀ x ∈ ball x₀ r, u k x ≤ M
/-- Definitional unfolding of `isOnlyOriginBlowUp`. -/
theorem isOnlyOriginBlowUp_def (u : ℕ → ℂ → ℝ) : isOnlyOriginBlowUp u ↔
    Tendsto (fun k ↦ u k 0) atTop atTop ∧ ∀ x₀ ∈ ball (0 : ℂ) 1 \ {0},
      ∃ r > 0, ball x₀ r ⊆ ball 0 1 \ {0} ∧ ∃ M : ℝ, ∀ k : ℕ, ∀ x ∈ ball x₀ r, u k x ≤ M :=
  Iff.rfl
theorem isOnlyOriginBlowUp_iff (u : ℕ → ℂ → ℝ) : isOnlyOriginBlowUp u ↔
    Tendsto (fun k ↦ u k 0) atTop atTop ∧ ∀ x₀ ∈ ball (0 : ℂ) 1 \ {0},
      ∃ r > 0, ball x₀ r ⊆ ball 0 1 \ {0} ∧ ∃ M : ℝ, ∀ k : ℕ, ∀ x ∈ ball x₀ r, u k x ≤ M :=
  Iff.rfl

/-- Spherical Harnack inequality around `0`: uniform oscillation bound `≤ C` on `sphere 0 r`. -/
def satisfiesSphericalHarnack (u : ℕ → ℂ → ℝ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ k : ℕ, ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∀ x ∈ sphere (0 : ℂ) r, ∀ y ∈ sphere (0 : ℂ) r, |u k x - u k y| ≤ C
/-- Definitional unfolding of `satisfiesSphericalHarnack`. -/
theorem satisfiesSphericalHarnack_def (u : ℕ → ℂ → ℝ) (C : ℝ) :
    satisfiesSphericalHarnack u C ↔ 0 < C ∧ ∀ k : ℕ, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ x ∈ sphere (0 : ℂ) r, ∀ y ∈ sphere (0 : ℂ) r, |u k x - u k y| ≤ C := Iff.rfl
theorem satisfiesSphericalHarnack_iff (u : ℕ → ℂ → ℝ) (C : ℝ) :
    satisfiesSphericalHarnack u C ↔ 0 < C ∧ ∀ k : ℕ, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ x ∈ sphere (0 : ℂ) r, ∀ y ∈ sphere (0 : ℂ) r, |u k x - u k y| ≤ C := Iff.rfl
/-- Monotonicity of `satisfiesSphericalHarnack` in `C`. -/
theorem satisfiesSphericalHarnack.mono {u : ℕ → ℂ → ℝ} {C C' : ℝ}
    (hu : satisfiesSphericalHarnack u C) (hCC' : C ≤ C') : satisfiesSphericalHarnack u C' :=
  ⟨hu.1.trans_le hCC', fun k r hr0 hr1 x hx y hy ↦ (hu.2 k r hr0 hr1 x hx y hy).trans hCC'⟩
/-- Spherical Harnack implies bounded oscillation on the outer boundary `sphere 0 1`. -/
theorem satisfiesSphericalHarnack.hasBoundedBoundaryOscillation {u : ℕ → ℂ → ℝ} {C : ℝ}
    (hu : satisfiesSphericalHarnack u C) : hasBoundedBoundaryOscillation u C :=
  ⟨hu.1, fun k x hx y hy ↦ hu.2 k 1 zero_lt_one le_rfl x hx y hy⟩

/-- The standard radial bubble `U_α(y) = -2 * log (1 + ‖y‖ ^ (2 + 2 * α))`. -/
def standardBubble (α : ℝ) (y : ℂ) : ℝ := -2 * Real.log (1 + ‖y‖ ^ (2 + 2 * α))
/-- Definitional unfolding of `standardBubble`. -/
theorem standardBubble_def (α : ℝ) (y : ℂ) :
    standardBubble α y = -2 * Real.log (1 + ‖y‖ ^ (2 + 2 * α)) := by rfl
@[simp] theorem standardBubble_zero {α : ℝ} (hα : -1 < α) : standardBubble α 0 = 0 := by
  rw [standardBubble_def, norm_zero, Real.zero_rpow (by linarith)]; simp
/-- `standardBubble α y ≤ 0` everywhere. -/
theorem standardBubble_nonpos (α : ℝ) (y : ℂ) : standardBubble α y ≤ 0 := by
  rw [standardBubble_def]
  linarith [Real.log_nonneg (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg y) (2 + 2 * α)))]
/-- Radial symmetry of `standardBubble`: points of equal norm have equal value. -/
theorem standardBubble_eq_of_norm_eq (α : ℝ) {y₁ y₂ : ℂ} (hnorm : ‖y₁‖ = ‖y₂‖) :
    standardBubble α y₁ = standardBubble α y₂ := by simp only [standardBubble_def, hnorm]
/-- Continuity of `standardBubble α` on all of `ℂ` when `-1 < α`. -/
theorem continuous_standardBubble {α : ℝ} (hα : -1 < α) : Continuous (standardBubble α) :=
  continuous_const.mul ((continuous_const.add
    (continuous_norm.rpow continuous_const fun _ ↦ Or.inr (by linarith))).log fun y ↦ by
      rw [Pi.add_apply]; linarith [Real.rpow_nonneg (norm_nonneg y) (2 + 2 * α)])

/-- The blow-up scale parameter `ε_k = exp (-u_k(0) / (2 * (1 + α)))`. -/
def blowUpScale (α : ℝ) (uk0 : ℝ) : ℝ := Real.exp (-uk0 / (2 * (1 + α)))
/-- Definitional unfolding of `blowUpScale`. -/
theorem blowUpScale_def (α : ℝ) (uk0 : ℝ) :
    blowUpScale α uk0 = Real.exp (-uk0 / (2 * (1 + α))) := by rfl
/-- Strict positivity of `blowUpScale α uk0`. -/
theorem blowUpScale_pos (α : ℝ) (uk0 : ℝ) : 0 < blowUpScale α uk0 := Real.exp_pos _
/-- Recovering `ε` from `blowUpScale α (-2 * (1 + α) * Real.log ε)` when `-1 < α` and `0 < ε`. -/
theorem blowUpScale_neg_two_mul_log {α ε : ℝ} (hα : -1 < α) (hε : 0 < ε) :
    blowUpScale α (-2 * (1 + α) * Real.log ε) = ε := by
  rw [blowUpScale_def, neg_mul, neg_mul, neg_neg,
    mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero (by linarith)), Real.exp_log hε]

/-- The rescaled solution `v_k(y) = u_k(ε • y) + 2 * (1 + α) * Real.log ε`. -/
def rescaledSol (α : ℝ) (uk : ℂ → ℝ) (ε : ℝ) (y : ℂ) : ℝ :=
  uk (ε • y) + 2 * (1 + α) * Real.log ε
/-- Definitional unfolding of `rescaledSol`. -/
theorem rescaledSol_def (α : ℝ) (uk : ℂ → ℝ) (ε : ℝ) (y : ℂ) :
    rescaledSol α uk ε y = uk (ε • y) + 2 * (1 + α) * Real.log ε := by rfl
/-- Rescaling `x ↦ v (ε⁻¹ • x) - 2 * (1 + α) * Real.log ε` by `ε > 0` recovers `v`. -/
theorem rescaledSol_sub_two_mul_log {α ε : ℝ} {v : ℂ → ℝ} (hε : 0 < ε) (y : ℂ) :
    rescaledSol α (fun x ↦ v (ε⁻¹ • x) - 2 * (1 + α) * Real.log ε) ε y = v y := by
  rw [rescaledSol_def, inv_smul_smul₀ hε.ne', sub_add_cancel]

/-- Simple blow-up sequence with constant `C`. -/
def isSimpleBlowUp (α : ℝ) (u : ℕ → ℂ → ℝ) (C : ℝ) : Prop :=
  satisfiesSphericalHarnack u C ∧ ∀ k : ℕ, ∀ y ∈ ball (0 : ℂ) (blowUpScale α (u k 0))⁻¹,
    |rescaledSol α (u k) (blowUpScale α (u k 0)) y - standardBubble α y| ≤ C
/-- Definitional unfolding of `isSimpleBlowUp`. -/
theorem isSimpleBlowUp_def (α : ℝ) (u : ℕ → ℂ → ℝ) (C : ℝ) : isSimpleBlowUp α u C ↔
    satisfiesSphericalHarnack u C ∧ ∀ k : ℕ, ∀ y ∈ ball (0 : ℂ) (blowUpScale α (u k 0))⁻¹,
      |rescaledSol α (u k) (blowUpScale α (u k 0)) y - standardBubble α y| ≤ C := Iff.rfl
theorem isSimpleBlowUp_iff (α : ℝ) (u : ℕ → ℂ → ℝ) (C : ℝ) : isSimpleBlowUp α u C ↔
    satisfiesSphericalHarnack u C ∧ ∀ k : ℕ, ∀ y ∈ ball (0 : ℂ) (blowUpScale α (u k 0))⁻¹,
      |rescaledSol α (u k) (blowUpScale α (u k 0)) y - standardBubble α y| ≤ C := Iff.rfl
/-- Monotonicity of `isSimpleBlowUp` in `C`. -/
theorem isSimpleBlowUp.mono {α : ℝ} {u : ℕ → ℂ → ℝ} {C C' : ℝ}
    (hu : isSimpleBlowUp α u C) (hCC' : C ≤ C') : isSimpleBlowUp α u C' :=
  ⟨hu.1.mono hCC', fun k y hy ↦ (hu.2 k y hy).trans hCC'⟩

/-! ### Rescaling Bridge Theorems -/

private lemma mapsTo_smul_ball {c R₁ R₂ : ℝ} (hc : 0 < c) (hR : c * R₁ ≤ R₂) :
    MapsTo (fun x : ℂ ↦ c • x) (ball 0 R₁) (ball 0 R₂) := fun _ hx ↦ by
  rw [mem_ball, dist_zero_right] at hx ⊢; rw [norm_smul, Real.norm_of_nonneg hc.le]
  exact (mul_lt_mul_of_pos_left hx hc).trans_le hR

private lemma mapsTo_smul_closedBall {c R₁ R₂ : ℝ} (hc : 0 < c) (hR : c * R₁ ≤ R₂) :
    MapsTo (fun x : ℂ ↦ c • x) (closedBall 0 R₁) (closedBall 0 R₂) := fun _ hx ↦ by
  rw [mem_closedBall, dist_zero_right] at hx ⊢; rw [norm_smul, Real.norm_of_nonneg hc.le]
  exact (mul_le_mul_of_nonneg_left hx hc.le).trans hR

private lemma rpow_smul_exp_sub_two_mul_log {α ε : ℝ} (hε : 0 < ε) (h v : ℂ → ℝ) (y : ℂ) :
    ‖ε • y‖ ^ (2 * α) * h (ε • y) * Real.exp (v y - 2 * (1 + α) * Real.log ε) =
      (ε⁻¹) ^ 2 * (‖y‖ ^ (2 * α) * h (ε • y) * Real.exp (v y)) := by
  have hexp : Real.exp (v y - 2 * (1 + α) * Real.log ε) = Real.exp (v y) * ε ^ (-(2 * (1 + α))) :=
    by rw [sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos hε]; ring_nf
  have hrp : ε ^ (2 * α) * ε ^ (-(2 * (1 + α))) = (ε⁻¹) ^ 2 := by
    rw [← Real.rpow_add hε, show 2 * α + -(2 * (1 + α)) = (-2 : ℝ) by ring,
      Real.rpow_neg hε.le, Real.rpow_two, inv_pow]
  rw [norm_smul, Real.norm_of_nonneg hε.le, Real.mul_rpow hε.le (norm_nonneg y), hexp, ← hrp]; ring

private lemma rescaled_pde_pointwise {α ε : ℝ} {h v : ℂ → ℝ} (hε : 0 < ε)
    (hv_pde : ∀ y ∈ ball (0 : ℂ) ε⁻¹ \ {0},
      laplacian v y + ‖y‖ ^ (2 * α) * h (ε • y) * Real.exp (v y) = 0)
    {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1 \ {0}) :
    laplacian (fun z ↦ v (ε⁻¹ • z) - 2 * (1 + α) * Real.log ε) x +
      ‖x‖ ^ (2 * α) * h x * Real.exp (v (ε⁻¹ • x) - 2 * (1 + α) * Real.log ε) = 0 := by
  have hlap : laplacian (fun z ↦ v (ε⁻¹ • z) - 2 * (1 + α) * Real.log ε) x =
      (ε⁻¹) ^ 2 * laplacian v (ε⁻¹ • x) := by
    rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ (fun z ↦ v (ε⁻¹ • z) - 2 * (1 + α) * Real.log ε)
        = fderiv ℝ (fun z ↦ v (ε⁻¹ • z)) from funext fun _ ↦ fderiv_sub_const _,
      ← TauCeti.laplacian_eq_traceL, congr_fun (TauCeti.laplacian_comp_smul_right ε⁻¹ v) x,
      smul_eq_mul]
  have hnl : ‖x‖ ^ (2 * α) * h x * Real.exp (v (ε⁻¹ • x) - 2 * (1 + α) * Real.log ε) =
      (ε⁻¹) ^ 2 * (‖ε⁻¹ • x‖ ^ (2 * α) * h (ε • (ε⁻¹ • x)) * Real.exp (v (ε⁻¹ • x))) := by
    simpa only [smul_inv_smul₀ hε.ne'] using rpow_smul_exp_sub_two_mul_log hε h v (ε⁻¹ • x)
  rw [hlap, hnl, ← mul_add, hv_pde (ε⁻¹ • x) ⟨mapsTo_smul_ball (inv_pos.mpr hε) (mul_one _).le
    hx.1, fun h0 ↦ (smul_eq_zero.mp h0).elim (inv_ne_zero hε.ne') hx.2⟩, mul_zero]

private lemma smul_ball_inv {ε : ℝ} (hε : 0 < ε) : ε • ball (0 : ℂ) ε⁻¹ = ball (0 : ℂ) 1 := by
  ext x; rw [mem_smul_set_iff_inv_smul_mem₀ hε.ne']
  simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
  exact mul_lt_iff_lt_one_right (inv_pos.mpr hε)

private lemma integrableOn_rescaled_rhs {α ε : ℝ} {h v : ℂ → ℝ} (hε : 0 < ε)
    (hv_int : IntegrableOn (fun y : ℂ ↦ ‖y‖ ^ (2 * α) * h (ε • y) * Real.exp (v y))
      (ball 0 ε⁻¹)) :
    IntegrableOn (fun x : ℂ ↦
      ‖x‖ ^ (2 * α) * h x * Real.exp (v (ε⁻¹ • x) - 2 * (1 + α) * Real.log ε)) (ball 0 1) := by
  let e : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 ε hε.ne')
  have he : (fun y : ℂ ↦ (0 : ℂ) + e y) = (ε • ·) := funext fun y ↦ zero_add (ε • y)
  have hey : ∀ y : ℂ, (0 : ℂ) + e y = ε • y := fun y ↦ zero_add (ε • y)
  rw [← smul_ball_inv hε, ← image_smul, ← he, e.integrableOn_image_affine_iff 0 _ (ball 0 ε⁻¹)]
  rw [show (fun y : ℂ ↦ ‖(0 : ℂ) + e y‖ ^ (2 * α) * h ((0 : ℂ) + e y) *
      Real.exp (v (ε⁻¹ • ((0 : ℂ) + e y)) - 2 * (1 + α) * Real.log ε)) =
      fun y : ℂ ↦ (ε⁻¹) ^ 2 * (‖y‖ ^ (2 * α) * h (ε • y) * Real.exp (v y)) from
    funext fun y ↦ by
      rw [hey y, inv_smul_smul₀ hε.ne']
      exact rpow_smul_exp_sub_two_mul_log hε h v y]
  exact hv_int.const_mul _

private lemma setIntegral_rescaled_rhs {α ε : ℝ} (hε : 0 < ε) (g v : ℂ → ℝ) :
    ∫ x in ball (0 : ℂ) 1,
      ‖x‖ ^ (2 * α) * g x * Real.exp (v (ε⁻¹ • x) - 2 * (1 + α) * Real.log ε) =
    ∫ y in ball (0 : ℂ) ε⁻¹, ‖y‖ ^ (2 * α) * g (ε • y) * Real.exp (v y) := by
  have h1 := Measure.setIntegral_comp_smul_of_pos volume
    (fun x : ℂ ↦ ‖x‖ ^ (2 * α) * g x * Real.exp (v (ε⁻¹ • x) - 2 * (1 + α) * Real.log ε))
    (ball (0 : ℂ) ε⁻¹) hε
  rw [smul_ball_inv hε, Complex.finrank_real_complex, smul_eq_mul] at h1
  rw [show ∫ x in ball (0 : ℂ) 1, ‖x‖ ^ (2 * α) * g x * Real.exp (v (ε⁻¹ • x) - 2 * (1 + α) *
      Real.log ε) = ε ^ 2 * ∫ y in ball (0 : ℂ) ε⁻¹, ‖ε • y‖ ^ (2 * α) * g (ε • y) *
        Real.exp (v (ε⁻¹ • (ε • y)) - 2 * (1 + α) * Real.log ε) by
    rw [h1, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hε.ne'), one_mul], ← integral_const_mul]
  refine setIntegral_congr_fun isOpen_ball.measurableSet fun y _ ↦ ?_
  rw [inv_smul_smul₀ hε.ne', rpow_smul_exp_sub_two_mul_log hε g v y, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hε.ne', one_pow, one_mul]

private lemma integrable_standardBubble_density {α : ℝ} (hα : -1 < α) :
    Integrable (fun y : ℂ ↦ ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y)) volume := by
  let g : ℂ → ℝ := fun y ↦ ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y)
  have hgm : AEStronglyMeasurable g volume := (continuous_norm.measurable.pow_const
    (2 * α)).aestronglyMeasurable.mul
      (Real.continuous_exp.comp (continuous_standardBubble hα)).aestronglyMeasurable
  have hge : ∀ y : ℂ, g y = ‖y‖ ^ (2 * α) * ((1 + ‖y‖ ^ (2 + 2 * α))⁻¹) ^ 2 := fun y ↦ by
    have hb : 0 < 1 + ‖y‖ ^ (2 + 2 * α) := by
      linarith [Real.rpow_nonneg (norm_nonneg y) (2 + 2 * α)]
    dsimp only [g]; rw [standardBubble_def, show -2 * Real.log (1 + ‖y‖ ^ (2 + 2 * α)) =
      Real.log (1 + ‖y‖ ^ (2 + 2 * α)) * (-2 : ℝ) by ring,
      ← Real.rpow_def_of_pos hb, Real.rpow_neg hb.le, Real.rpow_two, inv_pow]
  have hib : IntegrableOn g (ball 0 1) volume := by
    refine (TauCeti.integrableOn_norm_rpow_ball (E := ℂ) (mu := volume) (s := 2 * α)
      (by rw [Complex.finrank_real_complex]; norm_num; linarith) (R := 1)).mono'
      hgm.restrict (ae_of_all _ fun y ↦ ?_)
    have hb : 1 ≤ 1 + ‖y‖ ^ (2 + 2 * α) :=
      le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg y) _)
    rw [hge y, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg y) _) (sq_nonneg _))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg y) _)
      (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hb)) (inv_le_one_of_one_le₀ hb))
  have hic : IntegrableOn g (closedBall 0 1)ᶜ volume := by
    refine ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := ℂ) (mu := volume)
      zero_lt_one).mpr (by rw [Complex.finrank_real_complex]; norm_num; linarith :
        -4 - 2 * α < _)).mono' hgm.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hy
    have hy0 : 0 < ‖y‖ := zero_lt_one.trans hy
    rw [hge y, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hy0.le _) (sq_nonneg _))]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (by positivity))
      (inv_anti₀ (Real.rpow_pos_of_pos hy0 _) (le_add_of_nonneg_left zero_le_one)) 2)
      (Real.rpow_nonneg hy0.le _)).trans_eq ?_
    rw [inv_pow, ← Real.rpow_two, ← Real.rpow_mul hy0.le, ← Real.rpow_neg hy0.le,
      ← Real.rpow_add hy0]; congr 1; ring
  simpa only [← integrableOn_univ, ← union_compl_self (closedBall (0 : ℂ) 1)] using
    (hib.congr_set_ae ((volume : Measure ℂ).addHaar_closedBall_ae_eq_ball 0 1)).union hic

/-- **Rescaling bridge for singular Liouville solutions**: classical and distributional solutions
on `ball 0 ε⁻¹` rescale to solutions on `ball 0 1`. -/
theorem isSingularLiouvilleSol_of_rescaled {α ε : ℝ} {h v : ℂ → ℝ}
    (hα : -1 < α) (hε : 0 < ε) (hv_cont : ContinuousOn v (closedBall 0 ε⁻¹))
    (hv_c2 : ContDiffOn ℝ 2 v (ball 0 ε⁻¹ \ {0}))
    (hv_c2_nonneg : 0 ≤ α → ContDiffOn ℝ 2 v (ball 0 ε⁻¹))
    (hv_pde : ∀ y ∈ ball (0 : ℂ) ε⁻¹ \ {0},
      laplacian v y + ‖y‖ ^ (2 * α) * h (ε • y) * Real.exp (v y) = 0)
    (hv_int : IntegrableOn (fun y : ℂ ↦ ‖y‖ ^ (2 * α) * h (ε • y) * Real.exp (v y)) (ball 0 ε⁻¹))
    (hv_dist : ∀ ψ : 𝓓(openBall (0 : ℂ) ε⁻¹, ℝ), (∫ y : ℂ, laplacian (ψ : ℂ → ℝ) y * v y) +
      (∫ y : ℂ, ‖y‖ ^ (2 * α) * h (ε • y) * Real.exp (v y) * ψ y) = 0) :
    isSingularLiouvilleSol α h (fun x ↦ v (ε⁻¹ • x) - 2 * (1 + α) * Real.log ε) := by
  have _ := hα; let u : ℂ → ℝ := fun x ↦ v (ε⁻¹ • x) - 2 * (1 + α) * Real.log ε
  have hεi : 0 < ε⁻¹ := inv_pos.mpr hε; have hsc : ContDiff ℝ 2 (fun x : ℂ ↦ ε⁻¹ • x) :=
    contDiff_id.const_smul ε⁻¹
  have hu_cont : ContinuousOn u (closedBall 0 1) := (hv_cont.comp
    (continuous_const_smul ε⁻¹).continuousOn (mapsTo_smul_closedBall hεi (mul_one _).le)).sub
    continuousOn_const
  have hmaps0 : MapsTo (fun x : ℂ ↦ ε⁻¹ • x) (ball 0 1 \ {0}) (ball 0 ε⁻¹ \ {0}) :=
    fun _ hx ↦ ⟨mapsTo_smul_ball hεi (mul_one _).le hx.1,
      fun h0 ↦ (smul_eq_zero.mp h0).elim (inv_ne_zero hε.ne') hx.2⟩
  refine ⟨⟨hu_cont, (hv_c2.comp hsc.contDiffOn hmaps0).sub contDiffOn_const,
    fun hα0 ↦ ((hv_c2_nonneg hα0).comp hsc.contDiffOn
      (mapsTo_smul_ball hεi (mul_one _).le)).sub contDiffOn_const,
    fun _ hx ↦ rescaled_pde_pointwise hε hv_pde hx⟩,
    hu_cont, integrableOn_rescaled_rhs hε hv_int, fun φ ↦ ?_⟩
  let ψ : 𝓓(openBall (0 : ℂ) ε⁻¹, ℝ) := dilateOpenBallTestFunction hεi (by simp) φ
  have hψa : ∀ y : ℂ, (ψ : ℂ → ℝ) y = (φ : ℂ → ℝ) (ε • y) := fun y ↦ by simp [ψ, inv_inv]
  have hu0 : ∀ y : ℂ, u (ε • y) = v y - 2 * (1 + α) * Real.log ε := fun y ↦ by
    dsimp only [u]; rw [inv_smul_smul₀ hε.ne']
  have hint_c : ∀ f : ℂ → ℝ, ∫ x : ℂ, f x = ε ^ 2 * ∫ y : ℂ, f (ε • y) := fun f ↦ by
    have h1 := Measure.integral_comp_smul_of_nonneg volume f ε (hR := hε.le)
    rw [Complex.finrank_real_complex, smul_eq_mul] at h1
    rw [h1, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hε.ne'), one_mul]
  have hchg1 : ∫ x : ℂ, laplacian (φ : ℂ → ℝ) x * u x = ∫ y : ℂ, laplacian (ψ : ℂ → ℝ) y * v y := by
    rw [hint_c, ← integral_const_mul]
    have hsp : (fun y : ℂ ↦ ε ^ 2 * (laplacian (φ : ℂ → ℝ) (ε • y) * u (ε • y))) = fun y : ℂ ↦
        laplacian (ψ : ℂ → ℝ) y * v y - (2 * (1 + α) * Real.log ε) * laplacian (ψ : ℂ → ℝ) y :=
      funext fun y ↦ by
        have hlp : laplacian (ψ : ℂ → ℝ) y = ε ^ 2 * laplacian (φ : ℂ → ℝ) (ε • y) := by
          rw [show (ψ : ℂ → ℝ) = fun z ↦ (φ : ℂ → ℝ) (ε • z) from funext hψa,
            congr_fun (TauCeti.laplacian_comp_smul_right ε (φ : ℂ → ℝ)) y, smul_eq_mul]
        rw [hu0 y, hlp]; ring
    have hi1 : Integrable (fun y : ℂ ↦ laplacian (ψ : ℂ → ℝ) y * v y) volume :=
      (integrableOn_iff_integrable_of_support_subset fun y hy ↦ ball_subset_closedBall
        (ψ.tsupport_subset (TauCeti.tsupport_laplacian_subset _
          (subset_tsupport _ (left_ne_zero_of_mul hy))))).mp
        ((((ψ.contDiff.of_le (by simp)).continuous_laplacian.continuousOn).mul
          hv_cont).integrableOn_compact (isCompact_closedBall 0 ε⁻¹))
    have hi2 : Integrable (fun y : ℂ ↦ (2 * (1 + α) * Real.log ε) * laplacian (ψ : ℂ → ℝ) y)
        volume := ((ψ.contDiff.of_le (by simp)).continuous_laplacian.integrable_of_hasCompactSupport
      ψ.hasCompactSupport.laplacian).const_mul _
    rw [hsp, integral_sub hi1 hi2, integral_const_mul,
      TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport (ψ.contDiff.of_le (by simp))
        ψ.hasCompactSupport, mul_zero, sub_zero]
  have hchg2 : ∫ x : ℂ, ‖x‖ ^ (2 * α) * h x * Real.exp (u x) * φ x =
      ∫ y : ℂ, ‖y‖ ^ (2 * α) * h (ε • y) * Real.exp (v y) * ψ y := by
    rw [hint_c, ← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
    rw [hu0 y, ← hψa y, ← mul_assoc, rpow_smul_exp_sub_two_mul_log hε h v y, ← mul_assoc,
      ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hε.ne', one_pow, one_mul]
  rw [hchg1, hchg2]; exact hv_dist ψ

/-- Rescaling bridge for `0 ≤ α` and continuous `h`: classical regularity and pointwise PDE on
`ball 0 ε⁻¹` suffice for `isSingularLiouvilleSol α h`. -/
theorem isSingularLiouvilleSol_of_rescaled_of_nonneg {α ε : ℝ} {h v : ℂ → ℝ}
    (hα : 0 ≤ α) (hε : 0 < ε) (hh : ContinuousOn h (closedBall 0 1))
    (hv_cont : ContinuousOn v (closedBall 0 ε⁻¹)) (hv_c2 : ContDiffOn ℝ 2 v (ball 0 ε⁻¹))
    (hv_pde : ∀ y ∈ ball (0 : ℂ) ε⁻¹ \ {0},
      laplacian v y + ‖y‖ ^ (2 * α) * h (ε • y) * Real.exp (v y) = 0) :
    isSingularLiouvilleSol α h (fun x ↦ v (ε⁻¹ • x) - 2 * (1 + α) * Real.log ε) := by
  have hεi : 0 < ε⁻¹ := inv_pos.mpr hε
  have hsc : ContDiff ℝ 2 (fun x : ℂ ↦ ε⁻¹ • x) := contDiff_id.const_smul ε⁻¹
  have hmaps0 : MapsTo (fun x : ℂ ↦ ε⁻¹ • x) (ball 0 1 \ {0}) (ball 0 ε⁻¹ \ {0}) :=
    fun _ hx ↦ ⟨mapsTo_smul_ball hεi (mul_one _).le hx.1,
      fun h0 ↦ (smul_eq_zero.mp h0).elim (inv_ne_zero hε.ne') hx.2⟩
  exact isSingularLiouvilleSol_of_classical_of_nonneg hα hh
    ⟨(hv_cont.comp (continuous_const_smul ε⁻¹).continuousOn
      (mapsTo_smul_closedBall hεi (mul_one _).le)).sub continuousOn_const,
     ((hv_c2.mono sdiff_subset).comp hsc.contDiffOn hmaps0).sub contDiffOn_const,
     fun _ ↦ (hv_c2.comp hsc.contDiffOn (mapsTo_smul_ball hεi (mul_one _).le)).sub contDiffOn_const,
     fun _ hx ↦ rescaled_pde_pointwise hε hv_pde hx⟩

/-- Extending bubble proximity `|v y - standardBubble α y| ≤ C₀` from `ball 0 R` to
`closedBall 0 R` when `-1 < α`, `0 < R`, and `v` is continuous on `closedBall 0 R`. -/
theorem abs_sub_standardBubble_le_closedBall {α R C₀ : ℝ} {v : ℂ → ℝ} (hα : -1 < α) (hR : 0 < R)
    (hv_cont : ContinuousOn v (closedBall 0 R))
    (hv_close : ∀ y ∈ ball (0 : ℂ) R, |v y - standardBubble α y| ≤ C₀) :
    ∀ y ∈ closedBall (0 : ℂ) R, |v y - standardBubble α y| ≤ C₀ := fun y hy ↦ by
  have : NeBot (𝓝[ball (0 : ℂ) R] y) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_ball (0 : ℂ) hR.ne'])
  exact le_of_tendsto (((hv_cont.sub (continuous_standardBubble hα).continuousOn
    ).abs.continuousWithinAt hy).mono_left (nhdsWithin_mono y ball_subset_closedBall))
    (eventually_nhdsWithin_of_forall hv_close)

/-- Rescaling bridge for isolated blow-up at the origin. -/
theorem isOnlyOriginBlowUp_of_rescaled_close {α C₀ : ℝ} {ε : ℕ → ℝ} {v : ℕ → ℂ → ℝ}
    (hα : -1 < α) (hε_pos : ∀ k : ℕ, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hv0 : ∀ k : ℕ, v k 0 = 0)
    (hv_close : ∀ k : ℕ, ∀ y ∈ ball (0 : ℂ) (ε k)⁻¹, |v k y - standardBubble α y| ≤ C₀) :
    isOnlyOriginBlowUp (fun k x ↦ v k ((ε k)⁻¹ • x) - 2 * (1 + α) * Real.log (ε k)) := by
  let u : ℕ → ℂ → ℝ := fun k x ↦ v k ((ε k)⁻¹ • x) - 2 * (1 + α) * Real.log (ε k)
  have h1α : 0 < 1 + α := by linarith
  refine ⟨((tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
        (.of_forall hε_pos)))).const_mul_atTop (by positivity : 0 < 2 * (1 + α))).congr
      fun k ↦ by change 2 * (1 + α) * -Real.log (ε k) = u k 0; dsimp only [u]
                 rw [smul_zero, hv0 k]; ring, ?_⟩
  obtain ⟨M, hM⟩ := hε_lim.bddAbove_range; let E₀ : ℝ := max M 1; intro x₀ hx₀
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀.2
  have hx₀_lt1 : ‖x₀‖ < 1 := by simpa [mem_ball] using hx₀.1
  let r : ℝ := min (‖x₀‖ / 2) ((1 - ‖x₀‖) / 2)
  have hxb : ∀ x ∈ ball x₀ r, ‖x₀‖ / 2 < ‖x‖ ∧ ‖x‖ < 1 := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx
    have h1 : ‖x₀‖ - ‖x‖ ≤ ‖x - x₀‖ := (norm_sub_norm_le x₀ x).trans_eq (norm_sub_rev x₀ x)
    have h2 : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := (norm_add_le (x - x₀) x₀).trans_eq' (by simp)
    refine ⟨by linarith [hx.trans_le (min_le_left _ _)], ?_⟩
    linarith [hx.trans_le (min_le_right _ _)]
  refine ⟨r, lt_min (half_pos hx₀_pos) (half_pos (sub_pos.mpr hx₀_lt1)), fun x hx ↦
    ⟨by simpa [mem_ball] using (hxb x hx).2, norm_pos_iff.mp ((half_pos hx₀_pos).trans
      (hxb x hx).1)⟩, 2 * (1 + α) * Real.log E₀ - 4 * (1 + α) * Real.log (‖x₀‖ / 2) + C₀,
    fun k x hx ↦ ?_⟩
  obtain ⟨hx_gt, hx_lt⟩ := hxb x hx
  have hx_pos : 0 < ‖x‖ := (half_pos hx₀_pos).trans hx_gt; have hεk : 0 < ε k := hε_pos k
  have hyn : ‖(ε k)⁻¹ • x‖ = (ε k)⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hεk.le)]
  have hyp : 0 < ‖(ε k)⁻¹ • x‖ := by rw [hyn]; exact mul_pos (inv_pos.mpr hεk) hx_pos
  have hvl : v k ((ε k)⁻¹ • x) ≤ standardBubble α ((ε k)⁻¹ • x) + C₀ := by
    linarith [(abs_le.mp (hv_close k _ (mapsTo_smul_ball (inv_pos.mpr hεk) (mul_one _).le
      (mem_ball_zero_iff.mpr hx_lt)))).2]
  have hbub : standardBubble α ((ε k)⁻¹ • x) ≤
      2 * (1 + α) * (2 * Real.log (ε k) - 2 * Real.log ‖x‖) := by
    rw [standardBubble_def]
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hyp (2 + 2 * α))
      (le_add_of_nonneg_left zero_le_one)
    have h2 : Real.log (‖(ε k)⁻¹ • x‖ ^ (2 + 2 * α)) =
        2 * (1 + α) * (-Real.log (ε k) + Real.log ‖x‖) := by
      rw [Real.log_rpow hyp, hyn, Real.log_mul (inv_ne_zero hεk.ne') hx_pos.ne', Real.log_inv]; ring
    linarith
  have hlε : Real.log (ε k) ≤ Real.log E₀ :=
    Real.log_le_log hεk ((hM ⟨k, rfl⟩).trans (le_max_left M 1))
  have hlx : Real.log (‖x₀‖ / 2) ≤ Real.log ‖x‖ := Real.log_le_log (half_pos hx₀_pos) hx_gt.le
  dsimp only [u]; change v k ((ε k)⁻¹ • x) - 2 * (1 + α) * Real.log (ε k) ≤ _; nlinarith

/-- Rescaling bridge for uniform energy bounds. -/
theorem hasUniformEnergyBound_of_rescaled_close {α c₁ C₀ : ℝ} {h : ℕ → ℂ → ℝ}
    {ε : ℕ → ℝ} {v : ℕ → ℂ → ℝ} (hα : -1 < α) (hh : isC3CoeffBound h c₁)
    (hε_pos : ∀ k : ℕ, 0 < ε k) (hv_cont : ∀ k : ℕ, ContinuousOn (v k) (ball 0 (ε k)⁻¹))
    (hv_close : ∀ k : ℕ, ∀ y ∈ ball (0 : ℂ) (ε k)⁻¹, |v k y - standardBubble α y| ≤ C₀) :
    hasUniformEnergyBound α h (fun k x ↦ v k ((ε k)⁻¹ • x) - 2 * (1 + α) * Real.log (ε k))
      (c₁ * Real.exp C₀ * (∫ y : ℂ, ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y)) + 1) := by
  let I₀ : ℝ := ∫ y : ℂ, ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y)
  have hint_bub := integrable_standardBubble_density hα
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun y ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg y) _) (Real.exp_pos _).le
  refine ⟨by have : 0 < c₁ := hh.1; positivity, fun k ↦ ?_⟩
  have hεk : 0 < ε k := hε_pos k; have hmaps := mapsTo_smul_ball hεk (mul_inv_cancel₀ hεk.ne').le
  have hpt : ∀ y ∈ ball (0 : ℂ) (ε k)⁻¹, ‖y‖ ^ (2 * α) * h k (ε k • y) * Real.exp (v k y) ≤
      c₁ * Real.exp C₀ * (‖y‖ ^ (2 * α) * Real.exp (standardBubble α y)) := fun y hy ↦ by
    have hv_le : v k y ≤ standardBubble α y + C₀ := by linarith [(abs_le.mp (hv_close k y hy)).2]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ((hh.2 k).2 _ (hmaps hy)).2.1
      (Real.rpow_nonneg (norm_nonneg y) _)) ((Real.exp_le_exp.mpr hv_le).trans_eq
        (by rw [Real.exp_add, mul_comm])) (Real.exp_pos _).le
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg y) _) hh.1.le)).trans_eq (by ring)
  have hint_v : IntegrableOn (fun y : ℂ ↦ ‖y‖ ^ (2 * α) * h k (ε k • y) * Real.exp (v k y))
      (ball 0 (ε k)⁻¹) := by
    have hh_on := (hh.2 k).1.continuousOn.comp (continuous_const_smul (ε k)).continuousOn hmaps
    refine (hint_bub.integrableOn.const_mul (c₁ * Real.exp C₀)).mono'
      (((continuous_norm.measurable.pow_const (2 * α)).aestronglyMeasurable.mul
        ((hh_on.mul (Real.continuous_exp.comp_continuousOn (hv_cont k))).aestronglyMeasurable
          isOpen_ball.measurableSet)).congr (ae_of_all _ fun y ↦ (mul_assoc _ _ _).symm)) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg y) _)
      (hh.h_pos k (hmaps hy)).le) (Real.exp_pos _).le)]; exact hpt y hy
  refine ⟨integrableOn_rescaled_rhs hεk hint_v, ?_⟩
  rw [setIntegral_rescaled_rhs hεk (h k) (v k)]
  have h1 := setIntegral_mono_on hint_v (hint_bub.integrableOn.const_mul _)
    isOpen_ball.measurableSet hpt
  rw [integral_const_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (s := ball (0 : ℂ) (ε k)⁻¹) hint_bub (ae_of_all _ fun y ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg y) _) (Real.exp_pos _).le))
    (mul_nonneg hh.1.le (Real.exp_pos C₀).le)
  linarith

/-- Rescaling bridge for the spherical Harnack inequality. -/
theorem satisfiesSphericalHarnack_of_rescaled_close {α C₀ : ℝ} {ε : ℕ → ℝ} {v : ℕ → ℂ → ℝ}
    (hα : -1 < α) (hε_pos : ∀ k : ℕ, 0 < ε k)
    (hv_cont : ∀ k : ℕ, ContinuousOn (v k) (closedBall 0 (ε k)⁻¹))
    (hv_close : ∀ k : ℕ, ∀ y ∈ ball (0 : ℂ) (ε k)⁻¹, |v k y - standardBubble α y| ≤ C₀) :
    satisfiesSphericalHarnack (fun k x ↦ v k ((ε k)⁻¹ • x) - 2 * (1 + α) * Real.log (ε k))
      (2 * max C₀ 0 + 1) := by
  refine ⟨by linarith [le_max_right C₀ 0], fun k r _ hr1 x hx y hy ↦ ?_⟩
  have hεi : 0 < (ε k)⁻¹ := inv_pos.mpr (hε_pos k)
  have hcl := abs_sub_standardBubble_le_closedBall hα hεi (hv_cont k) (hv_close k)
  have hn : ∀ z ∈ sphere (0 : ℂ) r, ‖(ε k)⁻¹ • z‖ = (ε k)⁻¹ * r := fun z hz ↦ by
    rw [norm_smul, Real.norm_of_nonneg hεi.le, show ‖z‖ = r by simpa using hz]
  have hm : ∀ z ∈ sphere (0 : ℂ) r, (ε k)⁻¹ • z ∈ closedBall (0 : ℂ) (ε k)⁻¹ := fun z hz ↦ by
    rw [mem_closedBall, dist_zero_right, hn z hz]; exact mul_le_of_le_one_right hεi.le hr1
  rw [show (v k ((ε k)⁻¹ • x) - 2 * (1 + α) * Real.log (ε k)) -
      (v k ((ε k)⁻¹ • y) - 2 * (1 + α) * Real.log (ε k)) =
      (v k ((ε k)⁻¹ • x) - standardBubble α ((ε k)⁻¹ • x)) -
        (v k ((ε k)⁻¹ • y) - standardBubble α ((ε k)⁻¹ • y)) by
    rw [standardBubble_eq_of_norm_eq α ((hn x hx).trans (hn y hy).symm)]; ring]
  exact (abs_sub _ _).trans ((add_le_add (hcl _ (hm x hx)) (hcl _ (hm y hy))).trans
    (by linarith [le_max_left C₀ 0, le_max_right C₀ 0]))

/-- Rescaling bridge for bounded boundary oscillation on `sphere 0 1`. -/
theorem hasBoundedBoundaryOscillation_of_rescaled_close {α C₀ : ℝ} {ε : ℕ → ℝ} {v : ℕ → ℂ → ℝ}
    (hα : -1 < α) (hε_pos : ∀ k : ℕ, 0 < ε k)
    (hv_cont : ∀ k : ℕ, ContinuousOn (v k) (closedBall 0 (ε k)⁻¹))
    (hv_close : ∀ k : ℕ, ∀ y ∈ ball (0 : ℂ) (ε k)⁻¹, |v k y - standardBubble α y| ≤ C₀) :
    hasBoundedBoundaryOscillation (fun k x ↦ v k ((ε k)⁻¹ • x) - 2 * (1 + α) * Real.log (ε k))
      (2 * max C₀ 0 + 1) :=
  (satisfiesSphericalHarnack_of_rescaled_close hα hε_pos hv_cont hv_close
    ).hasBoundedBoundaryOscillation

/-- Rescaling bridge for simple blow-up sequences. -/
theorem isSimpleBlowUp_of_rescaled_close {α C₀ : ℝ} {ε : ℕ → ℝ} {v : ℕ → ℂ → ℝ}
    (hα : -1 < α) (hε_pos : ∀ k : ℕ, 0 < ε k) (hv0 : ∀ k : ℕ, v k 0 = 0)
    (hv_cont : ∀ k : ℕ, ContinuousOn (v k) (closedBall 0 (ε k)⁻¹))
    (hv_close : ∀ k : ℕ, ∀ y ∈ ball (0 : ℂ) (ε k)⁻¹, |v k y - standardBubble α y| ≤ C₀) :
    isSimpleBlowUp α (fun k x ↦ v k ((ε k)⁻¹ • x) - 2 * (1 + α) * Real.log (ε k))
      (2 * max C₀ 0 + 1) := by
  let u : ℕ → ℂ → ℝ := fun k x ↦ v k ((ε k)⁻¹ • x) - 2 * (1 + α) * Real.log (ε k)
  refine ⟨satisfiesSphericalHarnack_of_rescaled_close hα hε_pos hv_cont hv_close, fun k y hy ↦ ?_⟩
  have hu0 : u k 0 = -2 * (1 + α) * Real.log (ε k) := by
    dsimp only [u]; rw [smul_zero, hv0 k]; ring
  change y ∈ ball (0 : ℂ) (blowUpScale α (u k 0))⁻¹ at hy
  change |rescaledSol α (u k) (blowUpScale α (u k 0)) y - standardBubble α y| ≤ _
  rw [hu0, blowUpScale_neg_two_mul_log hα (hε_pos k)] at hy ⊢
  rw [rescaledSol_sub_two_mul_log (hε_pos k) y]
  exact (hv_close k y hy).trans (by linarith [le_max_left C₀ 0, le_max_right C₀ 0])

end Papers.arxiv_2305_07264
