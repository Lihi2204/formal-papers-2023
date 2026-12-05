module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pritpal Matharu, Bartosz Protas,
   "Adjoint-Based Enforcement of State Constraints in PDE Optimization Problems",
   arXiv:2312.01929 (v2), https://arxiv.org/abs/2312.01929v2, DOI:
   https://doi.org/10.1016/j.jcp.2024.113298. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01929.HelmholtzRieszBVP
public import Papers.arxiv_2312_01929.RetractionAndKappa

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 1D Heat Conduction Control, Energy Homogeneity, and Explicit Perturbation Solutions

Formalizes the 1D heat conduction IBVP, thermal energy manifold, boundary-tracking objective,
benchmark profiles, and smooth reflected heat-kernel perturbation solutions (`arXiv:2312.01929v2`,
Sections 2.1, 3.1, 4.1, and 5.1) under standard Lean axioms.

## Main declarations
* `ContDiffParabolicOn`, `heatOp`, `SolvesHeatIBVP`, `SolvesHeatPerturbation`, `heatEnergy`,
  `heatAvgEnergy`, `SolvesHeatIBVP.unique`, `isHomogeneousDeg2_heatAvgEnergy_of_zero_ic`,
  `cosModeHeatSol`, `not_isHomogeneousDeg2_heatAvgEnergy_of_nonzero_ic`.
* `heatObjective`, `heatEnergyConstraintMap`, `IsUnconstrainedHeatMinimizer`,
  `IsConstrainedHeatMinimizer`, `heat_trueFlux_exact_unconstrained_and_infeasible_constrained`,
  `shiftedHeatKernel1D`, `reflectedHeatPerturbation`,
  `solvesHeatPerturbation_reflectedHeatPerturbation`.

## Source correspondence
* `mp23a_v14x.tex` (`arXiv:2312.01929v2`): Sec. 2.1, Sec. 3.1, Sec. 4.1, Sec. 5.1.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2312_01929
open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Matrix Topology

/-! ### Section 1: Forward 1D Heat Operator, Classical IBVP, and Superposition -/
private theorem ibp_secondDerivWithin_mul {a b : ℝ} (hab : a < b) {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc a b)) (hv : ContDiffOn ℝ 1 v (Icc a b)) :
    ∫ x in a..b, iteratedDerivWithin 2 u (Icc a b) x * v x =
      derivWithin u (Icc a b) b * v b - derivWithin u (Icc a b) a * v a -
        ∫ x in a..b, derivWithin u (Icc a b) x * derivWithin v (Icc a b) x := by
  have hs := uniqueDiffOn_Icc hab
  have hd : ∀ {j : ℕ} {f : ℝ → ℝ}, ContDiffOn ℝ (j + 1 : ℕ) f (Icc a b) → ∀ x ∈ uIcc a b,
      HasDerivWithinAt (iteratedDerivWithin j f (Icc a b))
        (iteratedDerivWithin (j + 1) f (Icc a b) x) (uIcc a b) x := fun {j _} hf x hx ↦ by
    rw [uIcc_of_le hab.le] at hx ⊢; rw [iteratedDerivWithin_succ]
    exact (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self j) hs x
      hx).hasDerivWithinAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt (hd (j := 0) hv)
    (hd (j := 1) hu) ((hv.continuousOn_iteratedDerivWithin le_rfl hs).intervalIntegrable_of_Icc
      hab.le) ((hu.continuousOn_iteratedDerivWithin le_rfl hs).intervalIntegrable_of_Icc hab.le)
  simp only [Nat.reduceAdd, iteratedDerivWithin_zero, iteratedDerivWithin_one] at h
  rw [intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _, h,
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm (derivWithin v _ _) _]; ring
private theorem eqOn_Icc_of_integral_sq_zero {a b : ℝ} (hab : a < b) {d : ℝ → ℝ}
    (hd : ContinuousOn d (Icc a b)) (hint : ∫ x in a..b, d x ^ 2 = 0) : ∀ x ∈ Icc a b, d x = 0 := by
  intro x₀ hx₀; by_contra hne
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    continuousOn_const (hd.pow 2) (fun _ _ ↦ sq_nonneg _) ⟨x₀, hx₀, sq_pos_of_ne_zero hne⟩
  simp only [intervalIntegral.integral_zero, Pi.pow_apply] at hlt; linarith

/-- Classical $C^{1, 2}([0, T] \times [a, b])$ parabolic space-time regularity. -/
def ContDiffParabolicOn (a b T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc a b) ∧
    (∀ x ∈ Icc a b, ContDiffOn ℝ 1 (fun t ↦ u t x) (Icc 0 T)) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun s ↦ u s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ Icc a b) ∧ (∀ t ∈ Icc 0 T, ContDiffOn ℝ 2 (u t) (Icc a b)) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (u p.1) (Icc a b) p.2) (Icc 0 T ×ˢ Icc a b) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 2 (u p.1) (Icc a b) p.2) (Icc 0 T ×ˢ Icc a b)
/-- Unfolding characterization of `ContDiffParabolicOn`. -/
theorem contDiffParabolicOn_def (a b T : ℝ) (u : ℝ → ℝ → ℝ) :
    ContDiffParabolicOn a b T u ↔ ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc a b) ∧
      (∀ x ∈ Icc a b, ContDiffOn ℝ 1 (fun t ↦ u t x) (Icc 0 T)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun s ↦ u s p.2) (Icc 0 T) p.1)
        (Icc 0 T ×ˢ Icc a b) ∧ (∀ t ∈ Icc 0 T, ContDiffOn ℝ 2 (u t) (Icc a b)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (u p.1) (Icc a b) p.2) (Icc 0 T ×ˢ Icc a b) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 2 (u p.1) (Icc a b) p.2)
        (Icc 0 T ×ˢ Icc a b) := by rfl
private theorem contDiffParabolicOn_const (a b T c : ℝ) : ContDiffParabolicOn a b T (fun _ _ ↦ c) :=
  ⟨continuousOn_const, fun _ _ ↦ contDiffOn_const,
    (continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ by simp, fun _ _ ↦ contDiffOn_const,
    (continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ by simp,
    (continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]; simp⟩
/-- `ContDiffParabolicOn` is closed under addition on $a < b$, $T > 0$. -/
theorem ContDiffParabolicOn.add {a b T : ℝ} (hab : a < b) (hT : 0 < T) {u v : ℝ → ℝ → ℝ}
    (hu : ContDiffParabolicOn a b T u) (hv : ContDiffParabolicOn a b T v) :
    ContDiffParabolicOn a b T (u + v) := by
  have hsT := uniqueDiffOn_Icc hT; have hsX := uniqueDiffOn_Icc hab
  refine ⟨hu.1.add hv.1, fun x hx ↦ (hu.2.1 x hx).add (hv.2.1 x hx), ?_,
    fun t ht ↦ (hu.2.2.2.1 t ht).add (hv.2.2.2.1 t ht), ?_,
    (hu.2.2.2.2.2.add hv.2.2.2.2.2).congr fun p hp ↦ iteratedDerivWithin_add hp.2 hsX
      (hu.2.2.2.1 p.1 hp.1 p.2 hp.2) (hv.2.2.2.1 p.1 hp.1 p.2 hp.2)⟩
  · refine (hu.2.2.1.add hv.2.2.1).congr fun p hp ↦ ?_
    have h := iteratedDerivWithin_add (n := 1) hp.1 hsT (hu.2.1 p.2 hp.2 p.1 hp.1)
      (hv.2.1 p.2 hp.2 p.1 hp.1); simp only [iteratedDerivWithin_one] at h; exact h
  · refine (hu.2.2.2.2.1.add hv.2.2.2.2.1).congr fun p hp ↦ ?_
    have h := iteratedDerivWithin_add (n := 1) hp.2 hsX
      ((hu.2.2.2.1 p.1 hp.1).of_le (by norm_num) p.2 hp.2)
      ((hv.2.2.2.1 p.1 hp.1).of_le (by norm_num) p.2 hp.2)
    simp only [iteratedDerivWithin_one] at h; exact h
/-- `ContDiffParabolicOn` is closed under scalar multiplication. -/
theorem ContDiffParabolicOn.smul {a b T : ℝ} (c : ℝ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffParabolicOn a b T u) : ContDiffParabolicOn a b T (c • u) :=
  ⟨(continuousOn_const (c := c)).mul hu.1, fun x hx ↦ contDiffOn_const.mul (hu.2.1 x hx),
    ((continuousOn_const (c := c)).mul hu.2.2.1).congr fun _ _ ↦ derivWithin_const_mul_field c,
    fun t ht ↦ contDiffOn_const.mul (hu.2.2.2.1 t ht),
    ((continuousOn_const (c := c)).mul hu.2.2.2.2.1).congr fun _ _ ↦ derivWithin_const_mul_field c,
    ((continuousOn_const (c := c)).mul hu.2.2.2.2.2).congr fun p _ ↦
      iteratedDerivWithin_const_mul_field c (u p.1)⟩
/-- Forward 1D heat operator $\mathcal{K} u = \partial_t u - \partial_{xx} u$. -/
def heatOp (a b T : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  derivWithin (fun s ↦ u s x) (Icc 0 T) t - iteratedDerivWithin 2 (u t) (Icc a b) x
/-- Definitional formula for `heatOp`. -/
theorem heatOp_def (a b T : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : heatOp a b T u t x =
    derivWithin (fun s ↦ u s x) (Icc 0 T) t - iteratedDerivWithin 2 (u t) (Icc a b) x := by rfl
/-- Joint continuity of `heatOp` on $[0, T] \times [a, b]$ for $C^{1, 2}$ parabolic fields. -/
theorem ContDiffParabolicOn.continuousOn_heatOp {a b T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffParabolicOn a b T u) :
    ContinuousOn (Function.uncurry (heatOp a b T u)) (Icc 0 T ×ˢ Icc a b) :=
  hu.2.2.1.sub hu.2.2.2.2.2
private theorem heatOp_add {a b T : ℝ} (hab : a < b) (hT : 0 < T) {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : ContDiffParabolicOn a b T u₁) (hu₂ : ContDiffParabolicOn a b T u₂)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc a b) :
    heatOp a b T (u₁ + u₂) t x = heatOp a b T u₁ t x + heatOp a b T u₂ t x := by
  have hdT := iteratedDerivWithin_add (n := 1) ht (uniqueDiffOn_Icc hT)
    (hu₁.2.1 x hx t ht) (hu₂.2.1 x hx t ht)
  have hdX := iteratedDerivWithin_add hx (uniqueDiffOn_Icc hab)
    (hu₁.2.2.2.1 t ht x hx) (hu₂.2.2.2.1 t ht x hx)
  simp only [iteratedDerivWithin_one] at hdT; rw [heatOp_def, heatOp_def, heatOp_def]
  change derivWithin ((fun s ↦ u₁ s x) + fun s ↦ u₂ s x) (Icc 0 T) t -
    iteratedDerivWithin 2 (u₁ t + u₂ t) (Icc a b) x = _; rw [hdT, hdX]; ring
/-- Classical $C^{1, 2}([0, T] \times [a, b])$ IBVP for 1D heat conduction with left flux $\phi$,
insulated right boundary at $x = b$, and initial temperature $u_0$. -/
def SolvesHeatIBVP (a b T : ℝ) (u₀ φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiffParabolicOn a b T u ∧ (∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo a b, heatOp a b T u t x = 0) ∧
    (∀ t ∈ Ioc 0 T, derivWithin (u t) (Icc a b) a = φ t) ∧
    (∀ t ∈ Ioc 0 T, derivWithin (u t) (Icc a b) b = 0) ∧ (∀ x ∈ Icc a b, u 0 x = u₀ x)
/-- Unfolding characterization of `SolvesHeatIBVP`. -/
theorem solvesHeatIBVP_def (a b T : ℝ) (u₀ φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    SolvesHeatIBVP a b T u₀ φ u ↔ ContDiffParabolicOn a b T u ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo a b, heatOp a b T u t x = 0) ∧
      (∀ t ∈ Ioc 0 T, derivWithin (u t) (Icc a b) a = φ t) ∧
      (∀ t ∈ Ioc 0 T, derivWithin (u t) (Icc a b) b = 0) ∧ (∀ x ∈ Icc a b, u 0 x = u₀ x) := by rfl
/-- By joint continuity, `heatOp a b T u = 0` extends to $[0, T] \times [a, b]$ ($a < b, T > 0$). -/
theorem SolvesHeatIBVP.heatOp_eq_zero_on_Icc {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : SolvesHeatIBVP a b T u₀ φ u) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, heatOp a b T u t x = 0 := by
  have heq : EqOn (Function.uncurry (heatOp a b T u)) (fun _ ↦ 0) (Ioc 0 T ×ˢ Ioo a b) :=
    fun p hp ↦ hu.2.1 p.1 hp.1 p.2 hp.2
  have hcl : closure (Ioc 0 T ×ˢ Ioo a b) = Icc 0 T ×ˢ Icc a b := by
    rw [closure_prod_eq, closure_Ioc hT.ne, closure_Ioo hab.ne]
  have hall := Set.EqOn.of_subset_closure heq hu.1.continuousOn_heatOp continuousOn_const
    (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self) (hcl ▸ subset_rfl)
  exact fun t ht x hx ↦ @hall (t, x) ⟨ht, hx⟩
private theorem derivWithin_eqOn_Icc {a b T : ℝ} (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffParabolicOn a b T u) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (heq : ∀ t ∈ Ioc 0 T, derivWithin (u t) (Icc a b) x₀ = g t) :
    ∀ t ∈ Icc 0 T, derivWithin (u t) (Icc a b) x₀ = g t :=
  Set.EqOn.of_subset_closure heq (hu.2.2.2.2.1.comp (continuousOn_id.prodMk continuousOn_const)
    fun _ ht ↦ (⟨ht, hx₀⟩ : (_, x₀) ∈ Icc 0 T ×ˢ Icc a b)) hg Ioc_subset_Icc_self
    ((closure_Ioc hT.ne) ▸ subset_rfl)

/-- Linearized perturbation 1D heat IBVP with zero initial temperature and left flux $\phi'$. -/
def SolvesHeatPerturbation (a b T : ℝ) (φ' : ℝ → ℝ) (u' : ℝ → ℝ → ℝ) : Prop :=
  SolvesHeatIBVP a b T (fun _ ↦ 0) φ' u'
/-- Definitional unfolding of `SolvesHeatPerturbation`. -/
theorem solvesHeatPerturbation_def (a b T : ℝ) (φ' : ℝ → ℝ) (u' : ℝ → ℝ → ℝ) :
    SolvesHeatPerturbation a b T φ' u' ↔ SolvesHeatIBVP a b T (fun _ ↦ 0) φ' u' := by rfl
/-- Constant spatial temperature $u(t, x) = c$ solves `SolvesHeatIBVP` with zero flux. -/
theorem solvesHeatIBVP_const (a b T c : ℝ) :
    SolvesHeatIBVP a b T (fun _ ↦ c) (fun _ ↦ 0) (fun _ _ ↦ c) := by
  refine ⟨contDiffParabolicOn_const a b T c, fun _ _ _ _ ↦ ?_,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ rfl⟩
  rw [heatOp_def, show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  simp
/-- The identically zero field solves the homogeneous 1D heat IBVP. -/
theorem SolvesHeatIBVP.zero (a b T : ℝ) :
    SolvesHeatIBVP a b T (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) := solvesHeatIBVP_const a b T 0
/-- Superposition of two classical solutions of `SolvesHeatIBVP` on $a < b$, $T > 0$. -/
theorem SolvesHeatIBVP.add {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀₁ u₀₂ φ₁ φ₂ : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : SolvesHeatIBVP a b T u₀₁ φ₁ u₁) (hu₂ : SolvesHeatIBVP a b T u₀₂ φ₂ u₂) :
    SolvesHeatIBVP a b T (u₀₁ + u₀₂) (φ₁ + φ₂) (u₁ + u₂) := by
  have hsX := uniqueDiffOn_Icc hab; refine ⟨hu₁.1.add hab hT hu₂.1, fun t ht x hx ↦ by
    rw [heatOp_add hab hT hu₁.1 hu₂.1 (Ioc_subset_Icc_self ht) (Ioo_subset_Icc_self hx),
      hu₁.2.1 t ht x hx, hu₂.2.1 t ht x hx, add_zero], ?_, ?_,
    fun x hx ↦ by simp [hu₁.2.2.2.2 x hx, hu₂.2.2.2.2 x hx]⟩
  · intro t ht; have htI := Ioc_subset_Icc_self ht; have haI : a ∈ Icc a b := left_mem_Icc.2 hab.le
    simpa [hu₁.2.2.1 t ht, hu₂.2.2.1 t ht] using iteratedDerivWithin_add (n := 1) haI hsX
      ((hu₁.1.2.2.2.1 t htI).of_le (by norm_num) a haI)
      ((hu₂.1.2.2.2.1 t htI).of_le (by norm_num) a haI)
  · intro t ht; have htI := Ioc_subset_Icc_self ht; have hbI : b ∈ Icc a b := right_mem_Icc.2 hab.le
    simpa [hu₁.2.2.2.1 t ht, hu₂.2.2.2.1 t ht] using iteratedDerivWithin_add (n := 1) hbI hsX
      ((hu₁.1.2.2.2.1 t htI).of_le (by norm_num) b hbI)
      ((hu₂.1.2.2.2.1 t htI).of_le (by norm_num) b hbI)
/-- Scalar multiplication of a classical solution of `SolvesHeatIBVP`. -/
theorem SolvesHeatIBVP.smul {a b T : ℝ} (c : ℝ) {u₀ φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : SolvesHeatIBVP a b T u₀ φ u) : SolvesHeatIBVP a b T (c • u₀) (c • φ) (c • u) :=
  ⟨hu.1.smul c, fun t ht x hx ↦ by
    rw [heatOp_def]; change derivWithin (fun s ↦ c * u s x) (Icc 0 T) t -
      iteratedDerivWithin 2 (fun y ↦ c * u t y) (Icc a b) x = 0
    rw [derivWithin_const_mul_field, iteratedDerivWithin_const_mul_field, ← mul_sub, ← heatOp_def,
      hu.2.1 t ht x hx, mul_zero],
    fun t ht ↦ (derivWithin_const_mul_field c).trans (congrArg (c * ·) (hu.2.2.1 t ht)),
    fun t ht ↦ (derivWithin_const_mul_field c).trans (by simp [hu.2.2.2.1 t ht]),
    fun x hx ↦ by simp [hu.2.2.2.2 x hx]⟩
/-- Difference of two classical solutions of `SolvesHeatIBVP` on $a < b$, $T > 0$. -/
theorem SolvesHeatIBVP.sub {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀₁ u₀₂ φ₁ φ₂ : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : SolvesHeatIBVP a b T u₀₁ φ₁ u₁) (hu₂ : SolvesHeatIBVP a b T u₀₂ φ₂ u₂) :
    SolvesHeatIBVP a b T (u₀₁ - u₀₂) (φ₁ - φ₂) (u₁ - u₂) := by
  simpa [sub_eq_add_neg, neg_one_smul] using hu₁.add hab hT (hu₂.smul (-1))
/-- Affine perturbation superposition: $u + \epsilon u'$ solves `SolvesHeatIBVP` with initial
temperature $u_0$ and perturbed left flux $\phi + \epsilon \phi'$. -/
theorem SolvesHeatIBVP.add_smul_perturbation {a b T : ℝ} (hab : a < b) (hT : 0 < T) (ε : ℝ)
    {u₀ φ φ' : ℝ → ℝ} {u u' : ℝ → ℝ → ℝ}
    (hu : SolvesHeatIBVP a b T u₀ φ u) (hu' : SolvesHeatPerturbation a b T φ' u') :
    SolvesHeatIBVP a b T u₀ (φ + ε • φ') (u + ε • u') := by
  have h := hu.add hab hT (hu'.smul ε)
  rwa [show u₀ + ε • (fun _ : ℝ ↦ (0 : ℝ)) = u₀ from funext fun _ ↦ by simp] at h

/-! ### Section 2: Thermal Energy, Dissipation, Uniqueness, and Homogeneity Dichotomy -/
/-- Instantaneous thermal energy $E(t) = \frac{1}{2} \int_a^b u(t, x)^2\,dx$. -/
def heatEnergy (a b : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := (1 / 2 : ℝ) * ∫ x in a..b, (u t x) ^ 2
/-- Definitional formula for `heatEnergy`. -/
theorem heatEnergy_def (a b : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    heatEnergy a b u t = (1 / 2 : ℝ) * ∫ x in a..b, (u t x) ^ 2 := by rfl
/-- Nonnegativity of `heatEnergy` on $a \le b$. -/
theorem heatEnergy_nonneg {a b : ℝ} (hab : a ≤ b) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ heatEnergy a b u t :=
  mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)
/-- Quadratic scaling of `heatEnergy` under scalar multiplication. -/
@[simp] theorem heatEnergy_smul (a b c : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    heatEnergy a b (c • u) t = c ^ 2 * heatEnergy a b u t := by
  simp only [heatEnergy_def, Pi.smul_apply, smul_eq_mul, mul_pow,
    intervalIntegral.integral_const_mul]; ring
/-- Continuity of `heatEnergy a b u` on $[0, T]$ for $u$ continuous on $[0, T] \times [a, b]$. -/
theorem continuousOn_heatEnergy {a b T : ℝ} (hab : a ≤ b) {u : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc a b)) :
    ContinuousOn (heatEnergy a b u) (Icc 0 T) := by
  have hF : ContinuousOn (Function.uncurry fun x t ↦ (u t x) ^ 2) (Icc a b ×ˢ Icc 0 T) :=
    (hu.comp continuous_swap.continuousOn fun p (hp : p ∈ Icc a b ×ˢ Icc 0 T) ↦ ⟨hp.2, hp.1⟩).pow 2
  exact continuousOn_const.mul (intervalIntegral.continuousOn_integral_of_continuousOn hF
    continuousOn_const continuousOn_const (fun _ _ ↦ left_mem_Icc.2 hab)
    (fun _ _ ↦ right_mem_Icc.2 hab))
/-- Time-averaged thermal energy $[E]_T = T^{-1} \int_0^T E(t)\,dt$. -/
def heatAvgEnergy (a b T : ℝ) (u : ℝ → ℝ → ℝ) : ℝ := timeAvg T (heatEnergy a b u)
/-- Definitional formula for `heatAvgEnergy`. -/
theorem heatAvgEnergy_def (a b T : ℝ) (u : ℝ → ℝ → ℝ) :
    heatAvgEnergy a b T u = timeAvg T (heatEnergy a b u) := by rfl
/-- Double-integral representation $[E]_T = (2T)^{-1} \int_0^T \int_a^b u(t, x)^2\,dx\,dt$. -/
theorem heatAvgEnergy_eq_double_integral (a b T : ℝ) (u : ℝ → ℝ → ℝ) :
    heatAvgEnergy a b T u = (2 * T)⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x in a..b, (u t x) ^ 2 := by
  rw [heatAvgEnergy_def, timeAvg_def]
  simp only [heatEnergy_def, intervalIntegral.integral_const_mul, mul_inv]; ring
/-- Nonnegativity of `heatAvgEnergy` for $a \le b$ and $0 \le T$. -/
theorem heatAvgEnergy_nonneg {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T) (u : ℝ → ℝ → ℝ) :
    0 ≤ heatAvgEnergy a b T u := timeAvg_nonneg hT fun t _ ↦ heatEnergy_nonneg hab u t
/-- Quadratic scaling of `heatAvgEnergy` under scalar multiplication. -/
@[simp] theorem heatAvgEnergy_smul (a b T β : ℝ) (u : ℝ → ℝ → ℝ) :
    heatAvgEnergy a b T (β • u) = β ^ 2 * heatAvgEnergy a b T u := by
  rw [heatAvgEnergy_def, heatAvgEnergy_def, show heatEnergy a b (β • u) =
    fun t ↦ β ^ 2 * heatEnergy a b u t from funext (heatEnergy_smul a b β u), timeAvg_smul]
/-- Energy dissipation under zero left flux ($a < b$, $T > 0$): `heatEnergy a b d` has derivative
$-\int_a^b (\partial_x d(t, x))^2\,dx \le 0$ within $[0, T]$ at every $t \in [0, T]$. -/
theorem SolvesHeatIBVP.hasDerivWithinAt_heatEnergy_zero_flux {a b T : ℝ} (hab : a < b)
    (hT : 0 < T) {u₀ : ℝ → ℝ} {d : ℝ → ℝ → ℝ}
    (hd : SolvesHeatIBVP a b T u₀ (fun _ ↦ 0) d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (heatEnergy a b d)
      (-∫ x in a..b, derivWithin (d t) (Icc a b) x ^ 2) (Icc 0 T) t := by
  have hswap : ContinuousOn (Prod.swap : ℝ × ℝ → ℝ × ℝ) (Icc a b ×ˢ Icc 0 T) :=
    continuous_swap.continuousOn
  have hm : MapsTo (Prod.swap : ℝ × ℝ → ℝ × ℝ) (Icc a b ×ˢ Icc 0 T) (Icc 0 T ×ˢ Icc a b) :=
    fun p hp ↦ ⟨hp.2, hp.1⟩
  set F : ℝ → ℝ → ℝ := fun x s ↦ (d s x) ^ 2
  set Ft : ℝ → ℝ → ℝ := fun x s ↦ 2 * (d s x * derivWithin (fun r ↦ d r x) (Icc 0 T) s)
  have hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc 0 T) := (hd.1.1.comp hswap hm).pow 2
  have hFt : ContinuousOn (Function.uncurry Ft) (Icc a b ×ˢ Icc 0 T) :=
    continuousOn_const.mul ((hd.1.1.comp hswap hm).mul (hd.1.2.2.1.comp hswap hm))
  have hderiv : ∀ x ∈ Icc a b, ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun τ ↦ F x τ) (Ft x s) (Icc 0 T) s := fun x hx s hs ↦ by
    have hd_s := (((hd.1.2.1 x hx).differentiableOn one_ne_zero) s hs).hasDerivWithinAt
    exact ((hd_s.mul hd_s).congr (fun τ _ ↦ sq (d τ x)) (sq (d s x))).congr_deriv (by ring)
  have hint := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn hF hFt hderiv ht
    (Eventually.of_forall fun _ ↦ left_mem_Icc.2 hab.le)
    (Eventually.of_forall fun _ ↦ right_mem_Icc.2 hab.le)
    (hasDerivWithinAt_const t (Icc 0 T) a) (hasDerivWithinAt_const t (Icc 0 T) b)
  refine ((hint.const_mul (1 / 2 : ℝ)).congr_deriv (by
    simp only [mul_zero, sub_self, zero_add, Ft, intervalIntegral.integral_const_mul]; ring
  )).congr_deriv ?_
  have hheat : ∫ x in a..b, d t x * derivWithin (fun r ↦ d r x) (Icc 0 T) t =
      ∫ x in a..b, iteratedDerivWithin 2 (d t) (Icc a b) x * d t x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le hab.le] at hx; have h0 := hd.heatOp_eq_zero_on_Icc hab hT t ht x hx
      rw [heatOp_def, sub_eq_zero] at h0; rw [h0, mul_comm]
  rw [hheat, ibp_secondDerivWithin_mul hab (hd.1.2.2.2.1 t ht)
    ((hd.1.2.2.2.1 t ht).of_le (by norm_num)),
    derivWithin_eqOn_Icc hT hd.1 (left_mem_Icc.2 hab.le) continuousOn_const hd.2.2.1 t ht,
    derivWithin_eqOn_Icc hT hd.1 (right_mem_Icc.2 hab.le) continuousOn_const hd.2.2.2.1 t ht,
    intervalIntegral.integral_congr fun _ _ ↦ (sq _).symm]; ring
/-- Classical uniqueness on $[0, T] \times [a, b]$ ($a < b$, $T > 0$) for `SolvesHeatIBVP`. -/
theorem SolvesHeatIBVP.unique {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ φ : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : SolvesHeatIBVP a b T u₀ φ u₁) (hu₂ : SolvesHeatIBVP a b T u₀ φ u₂) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, u₁ t x = u₂ t x := by
  set d := u₁ - u₂; have hd : SolvesHeatIBVP a b T (fun _ ↦ 0) (fun _ ↦ 0) d := by
    have hs := hu₁.sub hab hT hu₂; rwa [sub_self u₀, sub_self φ] at hs
  have hant := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (continuousOn_heatEnergy hab.le hd.1.1)
    (fun t ht ↦ (hd.hasDerivWithinAt_heatEnergy_zero_flux hab hT
      (interior_subset ht)).mono interior_subset)
    (fun _ _ ↦ neg_nonpos.2 (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _))
  have hE0 : heatEnergy a b d 0 = 0 := by
    have hz : ∫ x in a..b, (d 0 x) ^ 2 = ∫ _ in a..b, (0 : ℝ) := intervalIntegral.integral_congr
      fun x hx ↦ by rw [uIcc_of_le hab.le] at hx; simp [hd.2.2.2.2 x hx]
    rw [heatEnergy_def, hz, intervalIntegral.integral_zero, mul_zero]
  intro t ht x hx
  have h0 := le_antisymm (hE0 ▸ hant (left_mem_Icc.2 hT.le) ht ht.1) (heatEnergy_nonneg hab.le d t)
  have hEt : ∫ y in a..b, (d t y) ^ 2 = 0 := by rw [heatEnergy_def] at h0; linarith
  exact sub_eq_zero.1 (eqOn_Icc_of_integral_sq_zero hab (hd.1.2.2.2.1 t ht).continuousOn hEt x hx)
private theorem heatAvgEnergy_pos_of_ic_ne_zero {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : SolvesHeatIBVP a b T u₀ φ u)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) (hu₀ : u₀ x₀ ≠ 0) : 0 < heatAvgEnergy a b T u := by
  refine timeAvg_pos hT (continuousOn_heatEnergy hab.le hu.1.1)
    (fun t _ ↦ heatEnergy_nonneg hab.le _ t) (left_mem_Icc.2 hT.le) (mul_pos (by positivity) ?_)
  have hx_pos : 0 < (u 0 ^ 2) x₀ := by
    simp only [Pi.pow_apply, hu.2.2.2.2 x₀ hx₀]; exact sq_pos_of_ne_zero hu₀
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    continuousOn_const (((hu.1.2.2.2.1 0 (left_mem_Icc.2 hT.le)).continuousOn).pow 2)
    (fun _ _ ↦ sq_nonneg _) ⟨x₀, hx₀, hx_pos⟩
/-- Under homogeneous initial condition $u_0 \equiv 0$, $\phi \mapsto [E(\cdot; \phi)]_T$ is
homogeneous of degree 2 across any linear boundary-flux parameterization. -/
theorem isHomogeneousDeg2_heatAvgEnergy_of_zero_ic {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (fluxMap : Y →ₗ[ℝ] (ℝ → ℝ)) (uSol : Y → ℝ → ℝ → ℝ)
    (huSol : ∀ φ : Y, SolvesHeatIBVP a b T (fun _ ↦ 0) (fluxMap φ) (uSol φ)) :
    IsHomogeneousDeg2 (fun φ : Y ↦ heatAvgEnergy a b T (uSol φ)) := by
  rw [isHomogeneousDeg2_iff]; intro β φ
  have hsmul : SolvesHeatIBVP a b T (fun _ ↦ 0) (fluxMap (β • φ)) (β • uSol φ) := by
    have hs := (huSol φ).smul β
    rwa [show (β • fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ smul_zero β,
      ← map_smul] at hs
  have heq := SolvesHeatIBVP.unique hab hT (huSol (β • φ)) hsmul
  have havg : heatAvgEnergy a b T (uSol (β • φ)) = heatAvgEnergy a b T (β • uSol φ) := by
    rw [heatAvgEnergy_def, heatAvgEnergy_def, timeAvg_def, timeAvg_def]; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT.le] at ht; rw [heatEnergy_def, heatEnergy_def]; congr 1
    exact intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le hab.le] at hx; exact congrArg (· ^ 2) (heq t ht x hx)
  rw [havg, heatAvgEnergy_smul]
/-- Decaying cosine mode $u(t, x) = e^{-(\pi / (b - a))^2 t} \cos(\pi (x - a) / (b - a))$. -/
def cosModeHeatSol (a b : ℝ) (t x : ℝ) : ℝ :=
  Real.exp (-((Real.pi / (b - a)) ^ 2) * t) * Real.cos (Real.pi * (x - a) / (b - a))
/-- For $a < b$, $T > 0$, `cosModeHeatSol a b` solves `SolvesHeatIBVP` with zero flux. -/
theorem solvesHeatIBVP_cosModeHeatSol {a b T : ℝ} (hab : a < b) (hT : 0 < T) :
    SolvesHeatIBVP a b T (fun x ↦ Real.cos (Real.pi * (x - a) / (b - a))) (fun _ ↦ 0)
      (cosModeHeatSol a b) := by
  set k : ℝ := Real.pi / (b - a)
  have hrew : ∀ t x, cosModeHeatSol a b t x = Real.exp (-(k ^ 2) * t) * Real.cos (k * (x - a)) :=
    fun t x ↦ by dsimp only [cosModeHeatSol, k]; congr 2; ring
  have hd_t : ∀ t x, HasDerivAt (fun s ↦ cosModeHeatSol a b s x)
      (-(k ^ 2) * cosModeHeatSol a b t x) t := fun t x ↦ by
    simp_rw [hrew]; exact (((((hasDerivAt_id' t).const_mul (-(k ^ 2))).exp).mul_const
      _)).congr_deriv (by ring)
  have hd_x1 : ∀ t x, HasDerivAt (cosModeHeatSol a b t)
      (-k * Real.exp (-(k ^ 2) * t) * Real.sin (k * (x - a))) x := fun t x ↦ by
    rw [funext (hrew t)]; exact ((((((hasDerivAt_id' x).sub_const a).const_mul k).cos).const_mul
      _)).congr_deriv (by ring)
  have hd_x2 : ∀ t x, HasDerivAt (fun y ↦ -k * Real.exp (-(k ^ 2) * t) * Real.sin (k * (y - a)))
      (-(k ^ 2) * cosModeHeatSol a b t x) x := fun t x ↦
    ((((((hasDerivAt_id' x).sub_const a).const_mul k).sin).const_mul _)).congr_deriv
      (by rw [hrew]; ring)
  have hsT := uniqueDiffOn_Icc hT; have hsX := uniqueDiffOn_Icc hab
  have hdt_eq : ∀ p ∈ Icc 0 T ×ˢ Icc a b,
      derivWithin (fun s ↦ cosModeHeatSol a b s p.2) (Icc 0 T) p.1 =
        -(k ^ 2) * cosModeHeatSol a b p.1 p.2 :=
    fun p hp ↦ (hd_t p.1 p.2).hasDerivWithinAt.derivWithin (hsT p.1 hp.1)
  have hdx1_eq : ∀ p ∈ Icc 0 T ×ˢ Icc a b, derivWithin (cosModeHeatSol a b p.1) (Icc a b) p.2 =
      -k * Real.exp (-(k ^ 2) * p.1) * Real.sin (k * (p.2 - a)) :=
    fun p hp ↦ (hd_x1 p.1 p.2).hasDerivWithinAt.derivWithin (hsX p.2 hp.2)
  have hdx2_eq : ∀ p ∈ Icc 0 T ×ˢ Icc a b,
      iteratedDerivWithin 2 (cosModeHeatSol a b p.1) (Icc a b) p.2 =
        -(k ^ 2) * cosModeHeatSol a b p.1 p.2 := fun p hp ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    have hcongr : EqOn (derivWithin (cosModeHeatSol a b p.1) (Icc a b))
        (fun y ↦ -k * Real.exp (-(k ^ 2) * p.1) * Real.sin (k * (y - a))) (Icc a b) :=
      fun y hy ↦ hdx1_eq (p.1, y) ⟨hp.1, hy⟩
    exact (((hd_x2 p.1 p.2).hasDerivWithinAt).congr hcongr (hcongr hp.2)).derivWithin (hsX p.2 hp.2)
  have hc_u : Continuous (Function.uncurry (cosModeHeatSol a b)) := by
    unfold Function.uncurry cosModeHeatSol; fun_prop
  exact ⟨⟨hc_u.continuousOn,
    fun _ _ ↦ (by unfold cosModeHeatSol; fun_prop : ContDiff ℝ 1 _).contDiffOn,
    (continuous_const.mul hc_u).continuousOn.congr hdt_eq,
    fun _ _ ↦ (by unfold cosModeHeatSol; fun_prop : ContDiff ℝ 2 _).contDiffOn,
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      -k * Real.exp (-(k ^ 2) * p.1) * Real.sin (k * (p.2 - a))).continuousOn.congr hdx1_eq,
    (continuous_const.mul hc_u).continuousOn.congr hdx2_eq⟩,
    fun t ht x hx ↦ by
      rw [heatOp_def, hdt_eq (t, x) ⟨Ioc_subset_Icc_self ht, Ioo_subset_Icc_self hx⟩,
        hdx2_eq (t, x) ⟨Ioc_subset_Icc_self ht, Ioo_subset_Icc_self hx⟩, sub_self],
    fun t ht ↦ by rw [hdx1_eq (t, a) ⟨Ioc_subset_Icc_self ht, left_mem_Icc.2 hab.le⟩]; simp,
    fun t ht ↦ by rw [hdx1_eq (t, b) ⟨Ioc_subset_Icc_self ht, right_mem_Icc.2 hab.le⟩,
      div_mul_cancel₀ Real.pi (sub_ne_zero.2 hab.ne'), Real.sin_pi, mul_zero],
    fun _ _ ↦ by simp [cosModeHeatSol]⟩
/-- Strict positivity of the time-averaged energy of `cosModeHeatSol a b` on $a < b$, $T > 0$. -/
theorem heatAvgEnergy_cosModeHeatSol_pos {a b T : ℝ} (hab : a < b) (hT : 0 < T) :
    0 < heatAvgEnergy a b T (cosModeHeatSol a b) :=
  heatAvgEnergy_pos_of_ic_ne_zero hab hT (solvesHeatIBVP_cosModeHeatSol hab hT)
    (left_mem_Icc.2 hab.le) (by simp)
/-- Under any nonzero initial condition $u_0 \not\equiv 0$ on $[a, b]$ ($a < b$, $T > 0$),
$\phi \mapsto [E(\cdot; \phi)]_T$ is not homogeneous of degree 2. -/
theorem not_isHomogeneousDeg2_heatAvgEnergy_of_nonzero_ic {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {u₀ : ℝ → ℝ} {fluxMap : Y → ℝ → ℝ} {uSol : Y → ℝ → ℝ → ℝ}
    (huSol : ∀ φ : Y, SolvesHeatIBVP a b T u₀ (fluxMap φ) (uSol φ))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) (hu₀ : u₀ x₀ ≠ 0) :
    ¬ IsHomogeneousDeg2 (fun φ : Y ↦ heatAvgEnergy a b T (uSol φ)) := by
  rw [isHomogeneousDeg2_iff]; intro hhom
  have h0 := hhom 0 0; rw [zero_smul, zero_pow two_ne_zero, zero_mul] at h0
  linarith [heatAvgEnergy_pos_of_ic_ne_zero hab hT (huSol 0) hx₀ hu₀]

/-! ### Section 3: Objective Functional, Optimization Problems, and Benchmark Profiles -/
/-- Boundary-tracking cost $\mathcal{J}(u) = \frac{1}{2}\int_0^T (u(t,b)-\bar{u}_b(t))^2 dt$. -/
def heatObjective (b T : ℝ) (ub : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, (u t b - ub t) ^ 2
/-- Definitional formula for `heatObjective`. -/
theorem heatObjective_def (b T : ℝ) (ub : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    heatObjective b T ub u = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, (u t b - ub t) ^ 2 := by rfl
/-- Nonnegativity of `heatObjective` for $0 \le T$. -/
theorem heatObjective_nonneg {b T : ℝ} (hT : 0 ≤ T) (ub : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    0 ≤ heatObjective b T ub u :=
  mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
/-- Zero-error characterization of `heatObjective` on $[0, T]$ ($T > 0$). -/
theorem heatObjective_eq_zero_iff {b T : ℝ} (hT : 0 < T) {ub : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (fun t ↦ u t b) (Icc 0 T)) (hub : ContinuousOn ub (Icc 0 T)) :
    heatObjective b T ub u = 0 ↔ EqOn (fun t ↦ u t b) ub (Icc 0 T) := by
  rw [heatObjective_def]; refine ⟨fun hz t ht ↦ sub_eq_zero.1 (eqOn_Icc_of_integral_sq_zero
    (d := fun s ↦ u s b - ub s) hT (hu.sub hub) (by linarith) t ht), fun heq ↦ ?_⟩
  have hz : ∫ t in (0 : ℝ)..T, (u t b - ub t) ^ 2 = ∫ _ in (0 : ℝ)..T, (0 : ℝ) :=
    intervalIntegral.integral_congr fun t ht ↦ by rw [uIcc_of_le hT.le] at ht; simp [heq ht]
  rw [hz, intervalIntegral.integral_zero, mul_zero]
/-- Codimension-1 scalar thermal energy constraint map defining the manifold $\mathcal{M}$. -/
def heatEnergyConstraintMap {Y : Type*} (a b T E₀ : ℝ) (u : ℝ → ℝ → ℝ) (_φ : Y) :
    EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ heatAvgEnergy a b T u - E₀)
@[simp, grind =]
theorem heatEnergyConstraintMap_apply {Y : Type*} (a b T E₀ : ℝ) (u : ℝ → ℝ → ℝ) (φ : Y)
    (i : Fin 1) : heatEnergyConstraintMap a b T E₀ u φ i = heatAvgEnergy a b T u - E₀ := by
  rfl
/-- Membership in the heat constraint manifold holds iff $[E(\cdot; \phi)]_T = E_0$. -/
theorem mem_heatConstraintManifold_iff {Y : Type*} (a b T E₀ : ℝ) (uSol : Y → ℝ → ℝ → ℝ) (φ : Y) :
    φ ∈ constraintManifold (heatEnergyConstraintMap a b T E₀) uSol ↔
      heatAvgEnergy a b T (uSol φ) = E₀ := by
  rw [mem_constraintManifold_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [heatEnergyConstraintMap, sub_eq_zero] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  · ext i; fin_cases i; simp [heatEnergyConstraintMap, h]
/-- Global minimizer of the unconstrained 1D heat control problem over `Y`. -/
def IsUnconstrainedHeatMinimizer {Y : Type*} (b T : ℝ) (ub : ℝ → ℝ) (uSol : Y → ℝ → ℝ → ℝ)
    (φ₀ : Y) : Prop := ∀ φ : Y, heatObjective b T ub (uSol φ₀) ≤ heatObjective b T ub (uSol φ)
theorem isUnconstrainedHeatMinimizer_iff {Y : Type*} (b T : ℝ) (ub : ℝ → ℝ)
    (uSol : Y → ℝ → ℝ → ℝ) (φ₀ : Y) :
    IsUnconstrainedHeatMinimizer b T ub uSol φ₀ ↔
      ∀ φ : Y, heatObjective b T ub (uSol φ₀) ≤ heatObjective b T ub (uSol φ) := by rfl
/-- Global minimizer of the state-constrained 1D heat control problem over $\mathcal{M}$. -/
def IsConstrainedHeatMinimizer {Y : Type*} (a b T E₀ : ℝ) (ub : ℝ → ℝ)
    (uSol : Y → ℝ → ℝ → ℝ) (φ₀ : Y) : Prop :=
  IsGlobalMinimizerC (fun u (_ : Y) ↦ heatObjective b T ub u)
    (heatEnergyConstraintMap a b T E₀) uSol φ₀
theorem isConstrainedHeatMinimizer_iff {Y : Type*} (a b T E₀ : ℝ) (ub : ℝ → ℝ)
    (uSol : Y → ℝ → ℝ → ℝ) (φ₀ : Y) :
    IsConstrainedHeatMinimizer a b T E₀ ub uSol φ₀ ↔
      IsGlobalMinimizerC (fun u (_ : Y) ↦ heatObjective b T ub u)
        (heatEnergyConstraintMap a b T E₀) uSol φ₀ := by rfl
/-- Exact-reconstruction dichotomy: when $\bar{u}_b(t) = u(t, b; \bar{\phi})$ is generated by a
true flux $\bar{\phi}$ with $[E(\cdot; \bar{\phi})]_T \neq E_0$, $\bar{\phi}$ is an unconstrained
global minimizer with zero objective error yet is infeasible on $\mathcal{M}$. -/
theorem heat_trueFlux_exact_unconstrained_and_infeasible_constrained {Y : Type*}
    {a b T E₀ : ℝ} (hT : 0 ≤ T) (uSol : Y → ℝ → ℝ → ℝ) (φTrue : Y)
    (hE : heatAvgEnergy a b T (uSol φTrue) ≠ E₀) :
    let ub := fun t ↦ uSol φTrue t b
    heatObjective b T ub (uSol φTrue) = 0 ∧ IsUnconstrainedHeatMinimizer b T ub uSol φTrue ∧
      φTrue ∉ constraintManifold (heatEnergyConstraintMap a b T E₀) uSol ∧
      ¬ IsConstrainedHeatMinimizer a b T E₀ ub uSol φTrue := by
  intro ub; have hz : heatObjective b T ub (uSol φTrue) = 0 := by simp [heatObjective_def, ub]
  have hnotmem : φTrue ∉ constraintManifold (heatEnergyConstraintMap a b T E₀) uSol := by
    rwa [mem_heatConstraintManifold_iff]
  refine ⟨hz, fun φ ↦ hz ▸ heatObjective_nonneg hT ub (uSol φ), hnotmem, fun hc ↦ hnotmem ?_⟩
  rw [IsConstrainedHeatMinimizer, isGlobalMinimizerC_iff] at hc; exact hc.1
/-- Benchmark initial temperature profile $u_0(x) = 10 \cos(\pi x)$ on $[0, 1]$. -/
def heatBenchmarkU0 (x : ℝ) : ℝ := 10 * Real.cos (Real.pi * x)
/-- Benchmark true heat flux $\bar{\phi}(t) = e^{-4} t (18 - 1000 \cos(\frac{15\pi}{2} t))$. -/
def heatBenchmarkTrueFlux (t : ℝ) : ℝ :=
  Real.exp (-4) * t * (18 - 1000 * Real.cos (15 * Real.pi * t / 2))
/-- Benchmark base heat flux $\phi_0(t) = 18 \sin(\frac{\pi}{2} t) e^{-4 t}$. -/
def heatBenchmarkPhi0 (t : ℝ) : ℝ := 18 * Real.sin (Real.pi * t / 2) * Real.exp (-4 * t)
/-- Benchmark flux perturbation $\phi'(t) = 4 t e^{(-4 + \pi) t}$. -/
def heatBenchmarkPhiPrime (t : ℝ) : ℝ := 4 * t * Real.exp ((-4 + Real.pi) * t)
/-- Global $C^\infty$ smoothness of all four benchmark profiles. -/
theorem contDiff_heatBenchmarkProfiles :
    ContDiff ℝ ∞ heatBenchmarkU0 ∧ ContDiff ℝ ∞ heatBenchmarkTrueFlux ∧
      ContDiff ℝ ∞ heatBenchmarkPhi0 ∧ ContDiff ℝ ∞ heatBenchmarkPhiPrime :=
  ⟨by unfold heatBenchmarkU0; fun_prop, by unfold heatBenchmarkTrueFlux; fun_prop,
   by unfold heatBenchmarkPhi0; fun_prop, by unfold heatBenchmarkPhiPrime; fun_prop⟩
/-- Canonical embedding of `heatBenchmarkTrueFlux` into `WeightedH1 T ℓ` ($T > 0$). -/
def heatBenchmarkTrueFluxH1 {T : ℝ} (hT : 0 < T) (ℓ : ℝ) : WeightedH1 T ℓ :=
  ofContDiffWeightedHp hT ![1, ℓ] heatBenchmarkTrueFlux
    (contDiff_heatBenchmarkProfiles.2.1.of_le (by simp))
/-- Canonical embedding of `heatBenchmarkPhi0` into `WeightedH1 T ℓ` ($T > 0$). -/
def heatBenchmarkPhi0H1 {T : ℝ} (hT : 0 < T) (ℓ : ℝ) : WeightedH1 T ℓ :=
  ofContDiffWeightedHp hT ![1, ℓ] heatBenchmarkPhi0
    (contDiff_heatBenchmarkProfiles.2.2.1.of_le (by simp))
/-- Canonical embedding of `heatBenchmarkPhiPrime` into `WeightedH1 T ℓ` ($T > 0$). -/
def heatBenchmarkPhiPrimeH1 {T : ℝ} (hT : 0 < T) (ℓ : ℝ) : WeightedH1 T ℓ :=
  ofContDiffWeightedHp hT ![1, ℓ] heatBenchmarkPhiPrime
    (contDiff_heatBenchmarkProfiles.2.2.2.of_le (by simp))
/-- Exact classical solution $10 \cdot \mathrm{cosModeHeatSol}(0, 1)$ of `SolvesHeatIBVP` on
$[0, 1]$ with benchmark initial condition `heatBenchmarkU0` and zero flux ($T > 0$). -/
theorem solvesHeatIBVP_heatBenchmarkU0_zeroFlux {T : ℝ} (hT : 0 < T) :
    SolvesHeatIBVP 0 1 T heatBenchmarkU0 (fun _ ↦ 0) ((10 : ℝ) • cosModeHeatSol 0 1) := by
  have h := (solvesHeatIBVP_cosModeHeatSol zero_lt_one hT).smul 10
  rwa [show ((10 : ℝ) • fun x : ℝ ↦ Real.cos (Real.pi * (x - 0) / (1 - 0))) = heatBenchmarkU0 from
    funext fun _ ↦ by simp [heatBenchmarkU0],
    show ((10 : ℝ) • fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ by simp] at h

/-! ### Section 4: Explicit Smooth Reflected Shifted 1D Heat-Kernel Perturbation Solution -/
private def heatKernelTerm (r t y : ℝ) : ℝ :=
  if 0 < t then t ^ (-r) * Real.exp (-y ^ 2 / (4 * t)) else 0
private theorem continuousAt_heatKernelTerm (r : ℝ) {p₀ : ℝ × ℝ} (hy₀ : p₀.2 ≠ 0) :
    ContinuousAt (Function.uncurry (heatKernelTerm r)) p₀ := by
  rcases lt_trichotomy 0 p₀.1 with htpos | ht0 | htneg
  · let U : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (-r) * Real.exp (-p.2 ^ 2 / (4 * p.1))) U :=
      (ContinuousOn.rpow_const continuousOn_fst fun p (hp : p ∈ U) ↦ Or.inl hp.1.ne').mul
        (Real.continuous_exp.comp_continuousOn ((continuousOn_snd.pow 2).neg.div
          (continuousOn_const.mul continuousOn_fst) fun p (hp : p ∈ U) ↦
            mul_ne_zero (by norm_num) hp.1.ne'))
    exact (hcont.congr fun p (hp : p ∈ U) ↦ by
      have hpt : 0 < p.1 := hp.1; simp [Function.uncurry, heatKernelTerm, hpt]).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨htpos, trivial⟩)
  · rw [ContinuousAt, show Function.uncurry (heatKernelTerm r) p₀ = 0 by
      simp [Function.uncurry, heatKernelTerm, ← ht0], Metric.tendsto_nhds]
    intro ε hε; set δy : ℝ := |p₀.2| / 2; have hδy : 0 < δy := half_pos (abs_pos.2 hy₀)
    set c : ℝ := δy ^ 2 / 4; obtain ⟨δt, hδt, hB⟩ := Metric.tendsto_nhdsWithin_nhds.1
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r c (by positivity)).comp
        tendsto_inv_nhdsGT_zero) ε hε
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ (lt_min hδt hδy)) fun p hp ↦ ?_
    rw [Metric.mem_ball, Prod.dist_eq] at hp
    have hpt : dist p.1 p₀.1 < δt := (le_max_left _ _).trans_lt (hp.trans_le (min_le_left _ _))
    have hpy : dist p.2 p₀.2 < δy := (le_max_right _ _).trans_lt (hp.trans_le (min_le_right _ _))
    by_cases hpos : 0 < p.1
    · have hBt := hB hpos (by simpa [← ht0] using hpt)
      rw [Function.comp_apply, Real.dist_eq, sub_zero] at hBt; have hy_ge : δy ≤ |p.2| := by
        rw [Real.dist_eq] at hpy; have htri := abs_sub_abs_le_abs_sub p₀.2 p.2
        rw [abs_sub_comm] at htri; dsimp only [δy] at hpy ⊢; linarith
      have hsq : δy ^ 2 ≤ p.2 ^ 2 := by
        have := pow_le_pow_left₀ hδy.le hy_ge 2; rwa [sq_abs] at this
      have hexp_le : Real.exp (-p.2 ^ 2 / (4 * p.1)) ≤ Real.exp (-c * p.1⁻¹) :=
        Real.exp_le_exp.2 (by
          have hm := mul_le_mul_of_nonneg_right (show c ≤ p.2 ^ 2 / 4 by dsimp only [c]; linarith)
            (inv_nonneg.2 hpos.le)
          linarith [show -p.2 ^ 2 / (4 * p.1) = -(p.2 ^ 2 / 4 * p.1⁻¹) by ring])
      rw [Real.dist_eq, sub_zero]; simp only [Function.uncurry, heatKernelTerm, hpos, ↓reduceIte]
      rw [abs_of_nonneg (by positivity),
        (Real.rpow_neg hpos.le r).trans (Real.inv_rpow hpos.le r).symm]
      exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_lt
        ((le_abs_self _).trans_lt hBt)
    · simp [Function.uncurry, heatKernelTerm, hpos, hε]
  · exact (((continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦ by
      simp [Function.uncurry, heatKernelTerm, not_lt.2 (le_of_lt hp.1)]).continuousAt
      ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨htneg, trivial⟩))
private theorem hasDerivAt_time_heatKernelTerm (r : ℝ) {y : ℝ} (hy : y ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ heatKernelTerm r s y)
      ((y ^ 2 / 4) * heatKernelTerm (r + 2) t y - r * heatKernelTerm (r + 1) t y) t := by
  rcases lt_trichotomy 0 t with htpos | ht0 | htneg
  · have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (-r)) (-r * t ^ (-r - 1)) t := by
      simpa using Real.hasDerivAt_rpow_const (p := -r) (x := t) (Or.inl htpos.ne')
    have hinv : HasDerivAt (fun s : ℝ ↦ (-y ^ 2 / 4) * s⁻¹) ((y ^ 2 / 4) * (t ^ 2)⁻¹) t := by
      convert (hasDerivAt_inv htpos.ne').const_mul (-y ^ 2 / 4) using 1; ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-y ^ 2 / (4 * s)))
        (Real.exp (-y ^ 2 / (4 * t)) * ((y ^ 2 / 4) * (t ^ 2)⁻¹)) t := by
      convert hinv.exp using 1; · (ext s; congr 1; ring)
      · ring
    have hev : (fun s ↦ s ^ (-r) * Real.exp (-y ^ 2 / (4 * s))) =ᶠ[𝓝 t]
        fun s ↦ heatKernelTerm r s y := by
      filter_upwards [Ioi_mem_nhds htpos] with s (hs : 0 < s); simp [heatKernelTerm, hs]
    refine ((hd1.mul hd2 : HasDerivAt (fun s ↦ s ^ (-r) * Real.exp (-y ^ 2 / (4 * s))) _ t
      ).congr_of_eventuallyEq hev.symm).congr_deriv ?_
    simp only [heatKernelTerm, htpos, ↓reduceIte]
    have hp2 : t ^ (-r) * (t ^ 2)⁻¹ = t ^ (-(r + 2)) := by
      rw [show (t ^ 2)⁻¹ = t ^ (-2 : ℝ) by rw [Real.rpow_neg htpos.le, Real.rpow_two],
        ← Real.rpow_add htpos]; congr 1; ring
    rw [show t ^ (-r - 1) = t ^ (-(r + 1)) by congr 1; ring]
    linear_combination (y ^ 2 / 4 * Real.exp (-y ^ 2 / (4 * t))) * hp2
  · subst ht0; simp only [heatKernelTerm, lt_irrefl, ↓reduceIte, mul_zero, sub_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero, show (fun s : ℝ ↦ s⁻¹ •
        ((if 0 < 0 + s then (0 + s) ^ (-r) * Real.exp (-y ^ 2 / (4 * (0 + s))) else 0) -
          if 0 < (0 : ℝ) then (0 : ℝ) ^ (-r) * Real.exp (-y ^ 2 / (4 * 0)) else 0)) =
        fun s ↦ heatKernelTerm (r + 1) s y from funext fun s ↦ by
      simp only [zero_add, lt_irrefl, ↓reduceIte, sub_zero, smul_eq_mul]; by_cases hs : 0 < s
      · simp only [heatKernelTerm, hs, ↓reduceIte, ← mul_assoc]; congr 1
        rw [← Real.rpow_neg_one s, ← Real.rpow_add hs]; congr 1; ring
      · simp [heatKernelTerm, hs]]
    have hc : ContinuousAt (Function.uncurry (heatKernelTerm (r + 1)) ∘ fun s : ℝ ↦ (s, y)) 0 :=
      ContinuousAt.comp (continuousAt_heatKernelTerm (r + 1) (p₀ := (0, y)) hy)
        (continuousAt_id.prodMk (continuousAt_const (y := y)))
    exact (by simpa [Function.comp_def, Function.uncurry, heatKernelTerm] using
      hc.tendsto : Tendsto (fun s ↦ heatKernelTerm (r + 1) s y) (𝓝 0) (𝓝 0)).mono_left
      nhdsWithin_le_nhds
  · simp only [heatKernelTerm, not_lt.2 htneg.le, ↓reduceIte, mul_zero, sub_zero]
    have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 t] fun s ↦ heatKernelTerm r s y := by
      filter_upwards [Iio_mem_nhds htneg] with s hs; simp [heatKernelTerm, not_lt.2 (le_of_lt hs)]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev.symm
private theorem contDiff_time_heatKernelTerm_nat :
    ∀ (n : ℕ) (r : ℝ) {y : ℝ}, y ≠ 0 → ContDiff ℝ n (fun s ↦ heatKernelTerm r s y)
  | 0, r, y, hy => contDiff_zero.2 <| continuous_iff_continuousAt.2 fun t ↦
      show ContinuousAt (Function.uncurry (heatKernelTerm r) ∘ fun s : ℝ ↦ (s, y)) t from
        ContinuousAt.comp (continuousAt_heatKernelTerm r (p₀ := (t, y)) hy)
          (continuousAt_id.prodMk (continuousAt_const (y := y)))
  | n + 1, r, y, hy => by
      rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by push_cast; rfl, contDiff_succ_iff_deriv]
      refine ⟨fun s ↦ (hasDerivAt_time_heatKernelTerm r hy s).differentiableAt, by simp, ?_⟩
      rw [funext fun s ↦ (hasDerivAt_time_heatKernelTerm r hy s).deriv]
      exact ((contDiff_const (c := y ^ 2 / 4)).mul
        (contDiff_time_heatKernelTerm_nat n (r + 2) hy)).sub
        ((contDiff_const (c := r)).mul (contDiff_time_heatKernelTerm_nat n (r + 1) hy))
private theorem hasDerivAt_space_affine_heatKernelTerm (r t c s x : ℝ) :
    HasDerivAt (fun z ↦ heatKernelTerm r t (c + s * z))
      ((-s * (c + s * x) / 2) * heatKernelTerm (r + 1) t (c + s * x)) x := by
  by_cases ht : 0 < t
  · rw [show (fun z ↦ heatKernelTerm r t (c + s * z)) =
        fun z ↦ t ^ (-r) * Real.exp (-(c + s * z) ^ 2 / (4 * t)) from
      funext fun _ ↦ by simp [heatKernelTerm, ht]]
    have hq : HasDerivAt (fun z : ℝ ↦ -(c + s * z) ^ 2 / (4 * t))
        (-s * (c + s * x) / (2 * t)) x := by
      convert (((((hasDerivAt_id' x).const_mul s).const_add c).pow 2).neg.div_const (4 * t))
        using 1; norm_num; ring
    refine (hq.exp.const_mul (t ^ (-r))).congr_deriv ?_; simp only [heatKernelTerm, ht, ↓reduceIte]
    have hp1 : t ^ (-r) * t⁻¹ = t ^ (-(r + 1)) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]; congr 1; ring
    linear_combination (-s * (c + s * x) / 2 * Real.exp (-(c + s * x) ^ 2 / (4 * t))) * hp1
  · rw [show (fun z ↦ heatKernelTerm r t (c + s * z)) = fun _ ↦ 0 from
      funext fun _ ↦ by simp [heatKernelTerm, ht]]
    simpa [heatKernelTerm, ht] using hasDerivAt_const x (0 : ℝ)
private theorem solves_affine_heatKernel {a b T : ℝ} (hab : a < b) (hT : 0 < T) (c s : ℝ)
    (hs : s ^ 2 = 1) (hy : ∀ x ∈ Icc a b, c + s * x ≠ 0) :
    let w : ℝ → ℝ → ℝ := fun t x ↦ heatKernelTerm (1 / 2) t (c + s * x)
    ContDiffParabolicOn a b T w ∧ (∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, heatOp a b T w t x = 0) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, derivWithin (w t) (Icc a b) x =
        (-s * (c + s * x) / 2) * heatKernelTerm (3 / 2) t (c + s * x)) := by
  intro w; have hsT := uniqueDiffOn_Icc hT; have hsX := uniqueDiffOn_Icc hab
  have hcont : ∀ r : ℝ,
      ContinuousOn (fun p : ℝ × ℝ ↦ heatKernelTerm r p.1 (c + s * p.2)) (Icc 0 T ×ˢ Icc a b) :=
    fun r p hp ↦ (show ContinuousAt (Function.uncurry (heatKernelTerm r) ∘
        fun q : ℝ × ℝ ↦ (q.1, c + s * q.2)) p from
      ContinuousAt.comp (continuousAt_heatKernelTerm r (p₀ := (p.1, c + s * p.2)) (hy p.2 hp.2))
        (continuousAt_fst.prodMk ((continuousAt_const (y := c)).add
          ((continuousAt_const (y := s)).mul continuousAt_snd)))).continuousWithinAt
  have hcd_x : ∀ t, ContDiff ℝ ∞ (w t) := fun t ↦ by
    by_cases ht : 0 < t
    · rw [show w t = fun z ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-(c + s * z) ^ 2 / (4 * t)) from
        funext fun _ ↦ by simp [w, heatKernelTerm, ht]]; fun_prop
    · rw [show w t = fun _ ↦ 0 from funext fun _ ↦ by simp [w, heatKernelTerm, ht]]
      exact contDiff_const
  have hdx1 : ∀ p ∈ Icc 0 T ×ˢ Icc a b, derivWithin (w p.1) (Icc a b) p.2 =
      (-s * (c + s * p.2) / 2) * heatKernelTerm (3 / 2) p.1 (c + s * p.2) := fun p hp ↦ by
    dsimp only [w]; rw [(hasDerivAt_space_affine_heatKernelTerm (1 / 2) p.1 c s
      p.2).hasDerivWithinAt.derivWithin (hsX p.2 hp.2)]; norm_num
  have hdx2 : ∀ p ∈ Icc 0 T ×ˢ Icc a b, iteratedDerivWithin 2 (w p.1) (Icc a b) p.2 =
      ((c + s * p.2) ^ 2 / 4) * heatKernelTerm (5 / 2) p.1 (c + s * p.2) -
        (1 / 2 : ℝ) * heatKernelTerm (3 / 2) p.1 (c + s * p.2) := fun p hp ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv hsX ((hcd_x p.1).of_le (by simp)).contDiffAt hp.2]
    conv_lhs => rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hdw : deriv (w p.1) =
        fun z ↦ (-s * (c + s * z) / 2) * heatKernelTerm (3 / 2) p.1 (c + s * z) := funext fun z ↦ by
      dsimp only [w]
      rw [(hasDerivAt_space_affine_heatKernelTerm (1 / 2) p.1 c s z).deriv]; norm_num
    rw [hdw]
    have hl : HasDerivAt (fun z : ℝ ↦ -s * (c + s * z) / 2) (-s ^ 2 / 2 : ℝ) p.2 := by
      convert (((((hasDerivAt_id' p.2).const_mul s).const_add c).const_mul (-s)).div_const 2)
        using 1; ring
    refine (hl.mul (hasDerivAt_space_affine_heatKernelTerm (3 / 2) p.1 c s p.2)).deriv.trans ?_
    rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num]
    linear_combination ((c + s * p.2) ^ 2 / 4 * heatKernelTerm (5 / 2) p.1 (c + s * p.2) -
      (1 / 2 : ℝ) * heatKernelTerm (3 / 2) p.1 (c + s * p.2)) * hs
  have hdt : ∀ p ∈ Icc 0 T ×ˢ Icc a b, derivWithin (fun τ ↦ w τ p.2) (Icc 0 T) p.1 =
      ((c + s * p.2) ^ 2 / 4) * heatKernelTerm (5 / 2) p.1 (c + s * p.2) -
        (1 / 2 : ℝ) * heatKernelTerm (3 / 2) p.1 (c + s * p.2) := fun p hp ↦ by
    dsimp only [w]; rw [(hasDerivAt_time_heatKernelTerm (1 / 2) (hy p.2 hp.2)
      p.1).hasDerivWithinAt.derivWithin (hsT p.1 hp.1)]; norm_num
  have hc_y : ContinuousOn (fun p : ℝ × ℝ ↦ c + s * p.2) (Icc 0 T ×ˢ Icc a b) :=
    (continuousOn_const (c := c)).add ((continuousOn_const (c := s)).mul continuousOn_snd)
  have hc_d2 := (((hc_y.pow 2).div_const 4).mul (hcont (5 / 2))).sub
    ((continuousOn_const (c := (1 / 2 : ℝ))).mul (hcont (3 / 2)))
  exact ⟨⟨hcont (1 / 2),
    fun x hx ↦ (contDiff_time_heatKernelTerm_nat 1 (1 / 2) (hy x hx)).contDiffOn,
    hc_d2.congr hdt, fun t _ ↦ ((hcd_x t).of_le (by simp)).contDiffOn,
    (((((continuousOn_const (c := -s)).mul hc_y).div_const 2)).mul (hcont (3 / 2))).congr hdx1,
    hc_d2.congr hdx2⟩,
    fun t ht x hx ↦ by rw [heatOp_def, hdt (t, x) ⟨ht, hx⟩, hdx2 (t, x) ⟨ht, hx⟩, sub_self],
    fun t ht x hx ↦ hdx1 (t, x) ⟨ht, hx⟩⟩
/-- Shifted 1D heat kernel $K(t, y) = t^{-1/2} e^{-y^2 / (4 t)}$ for $t > 0$ ($0$ for $t \le 0$). -/
def shiftedHeatKernel1D (t y : ℝ) : ℝ :=
  if 0 < t then t ^ (-1 / 2 : ℝ) * Real.exp (-y ^ 2 / (4 * t)) else 0
/-- Definitional formula for `shiftedHeatKernel1D`. -/
theorem shiftedHeatKernel1D_def (t y : ℝ) : shiftedHeatKernel1D t y =
    if 0 < t then t ^ (-1 / 2 : ℝ) * Real.exp (-y ^ 2 / (4 * t)) else 0 := by rfl
private theorem shiftedHeatKernel1D_eq_term (t y : ℝ) :
    shiftedHeatKernel1D t y = heatKernelTerm (1 / 2) t y := by
  simp only [shiftedHeatKernel1D_def, heatKernelTerm]; norm_num
/-- Nonnegativity of `shiftedHeatKernel1D` for all $t, y \in \mathbb{R}$. -/
theorem shiftedHeatKernel1D_nonneg (t y : ℝ) : 0 ≤ shiftedHeatKernel1D t y := by
  rw [shiftedHeatKernel1D_def]; split_ifs with ht; · positivity
  · exact le_rfl
/-- Strict positivity of `shiftedHeatKernel1D` for $t > 0$ and all $y \in \mathbb{R}$. -/
theorem shiftedHeatKernel1D_pos {t : ℝ} (ht : 0 < t) (y : ℝ) : 0 < shiftedHeatKernel1D t y := by
  rw [shiftedHeatKernel1D_def]; simp only [ht, ↓reduceIte]; positivity
/-- Reflected 1D heat perturbation $K(t, x - (a - 1)) + K(t, (2 b - a + 1) - x)$. -/
def reflectedHeatPerturbation (a b t x : ℝ) : ℝ :=
  shiftedHeatKernel1D t (x - (a - 1)) + shiftedHeatKernel1D t ((2 * b - a + 1) - x)
/-- Definitional formula for `reflectedHeatPerturbation`. -/
theorem reflectedHeatPerturbation_def (a b t x : ℝ) : reflectedHeatPerturbation a b t x =
    shiftedHeatKernel1D t (x - (a - 1)) + shiftedHeatKernel1D t ((2 * b - a + 1) - x) := by rfl
/-- Nonnegativity of `reflectedHeatPerturbation` for all $a, b, t, x \in \mathbb{R}$. -/
theorem reflectedHeatPerturbation_nonneg (a b t x : ℝ) : 0 ≤ reflectedHeatPerturbation a b t x :=
  add_nonneg (shiftedHeatKernel1D_nonneg _ _) (shiftedHeatKernel1D_nonneg _ _)
/-- Strict positivity of `reflectedHeatPerturbation a b t x` for $t > 0$ and $x \in \mathbb{R}$. -/
theorem reflectedHeatPerturbation_pos (a b : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < reflectedHeatPerturbation a b t x :=
  add_pos (shiftedHeatKernel1D_pos ht _) (shiftedHeatKernel1D_pos ht _)
/-- Left-boundary Neumann flux $\phi'_{\mathrm{ref}}(t) = \partial_x u'(t, a)$. -/
def reflectedHeatFlux (a b t : ℝ) : ℝ := derivWithin (reflectedHeatPerturbation a b t) (Icc a b) a
/-- Closed-form formula for `reflectedHeatFlux a b` ($a < b$) across $t \in \mathbb{R}$. -/
theorem reflectedHeatFlux_eq {a b : ℝ} (hab : a < b) (t : ℝ) :
    reflectedHeatFlux a b t = if 0 < t then (1 / 2 : ℝ) * t ^ (-3 / 2 : ℝ) *
      (-Real.exp (-1 / (4 * t)) +
        (2 * b - 2 * a + 1) * Real.exp (-(2 * b - 2 * a + 1) ^ 2 / (4 * t))) else 0 := by
  have hd1 := hasDerivAt_space_affine_heatKernelTerm (1 / 2) t (1 - a) 1 a
  have hd2 := hasDerivAt_space_affine_heatKernelTerm (1 / 2) t (2 * b - a + 1) (-1) a
  have hev : reflectedHeatPerturbation a b t =ᶠ[𝓝 a]
      ((fun z ↦ heatKernelTerm (1 / 2) t (1 - a + 1 * z)) +
        fun z ↦ heatKernelTerm (1 / 2) t ((2 * b - a + 1) + -1 * z)) :=
    Filter.Eventually.of_forall fun z ↦ by
      simp only [Pi.add_apply, reflectedHeatPerturbation_def, shiftedHeatKernel1D_eq_term]
      congr 2 <;> ring
  rw [reflectedHeatFlux, ((hd1.add hd2).congr_of_eventuallyEq hev).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hab a (left_mem_Icc.2 hab.le))]
  simp only [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, heatKernelTerm,
    show 1 - a + 1 * a = 1 by ring, show (2 * b - a + 1) + -1 * a = 2 * b - 2 * a + 1 by ring]
  split_ifs with ht <;> [norm_num; skip] <;> ring
/-- For $a < b$, `reflectedHeatFlux a b` is $C^\infty$ on $\mathbb{R}$ and vanishes at $0$. -/
theorem contDiff_reflectedHeatFlux {a b : ℝ} (hab : a < b) :
    ContDiff ℝ ∞ (reflectedHeatFlux a b) ∧ reflectedHeatFlux a b 0 = 0 := by
  have hEq : reflectedHeatFlux a b = fun t ↦ (-1 / 2 : ℝ) * heatKernelTerm (3 / 2) t 1 +
      ((2 * b - 2 * a + 1) / 2) * heatKernelTerm (3 / 2) t (2 * b - 2 * a + 1) := by
    ext t; rw [reflectedHeatFlux_eq hab t]; simp only [heatKernelTerm]
    split_ifs with ht <;> [norm_num; skip] <;> ring
  refine ⟨?_, by rw [reflectedHeatFlux_eq hab]; simp⟩; rw [hEq]
  exact ((contDiff_const (c := (-1 / 2 : ℝ))).mul
    (contDiff_infty.2 fun n ↦ contDiff_time_heatKernelTerm_nat n (3 / 2) one_ne_zero)).add
    ((contDiff_const (c := (2 * b - 2 * a + 1) / 2)).mul
      (contDiff_infty.2 fun n ↦ contDiff_time_heatKernelTerm_nat n (3 / 2) (by linarith)))
/-- Canonical embedding of `reflectedHeatFlux a b` into `WeightedH1 T ℓ` ($a < b$, $T > 0$). -/
def reflectedHeatFluxH1 {a b T : ℝ} (hab : a < b) (hT : 0 < T) (ℓ : ℝ) : WeightedH1 T ℓ :=
  ofContDiffWeightedHp hT ![1, ℓ] (reflectedHeatFlux a b)
    ((contDiff_reflectedHeatFlux hab).1.of_le (by simp))
/-- `reflectedHeatPerturbation a b` solves `SolvesHeatPerturbation` with `reflectedHeatFlux a b`. -/
theorem solvesHeatPerturbation_reflectedHeatPerturbation {a b T : ℝ} (hab : a < b) (hT : 0 < T) :
    SolvesHeatPerturbation a b T (reflectedHeatFlux a b) (reflectedHeatPerturbation a b) := by
  have hw1 := solves_affine_heatKernel hab hT (1 - a) 1 (by norm_num)
    (fun _ hx ↦ by linarith [hx.1])
  have hw2 := solves_affine_heatKernel hab hT (2 * b - a + 1) (-1) (by norm_num)
    (fun _ hx ↦ by linarith [hx.2])
  set w₁ : ℝ → ℝ → ℝ := fun t x ↦ heatKernelTerm (1 / 2) t (1 - a + 1 * x)
  set w₂ : ℝ → ℝ → ℝ := fun t x ↦ heatKernelTerm (1 / 2) t ((2 * b - a + 1) + -1 * x)
  have hEq : reflectedHeatPerturbation a b = w₁ + w₂ := funext fun t ↦ funext fun x ↦ by
    simp only [Pi.add_apply, reflectedHeatPerturbation_def, shiftedHeatKernel1D_eq_term, w₁, w₂]
    congr 2 <;> ring
  refine ⟨hEq ▸ hw1.1.add hab hT hw2.1, fun t ht x hx ↦ by
    have htI := Ioc_subset_Icc_self ht; have hxI := Ioo_subset_Icc_self hx
    rw [hEq, heatOp_add hab hT hw1.1 hw2.1 htI hxI, hw1.2.1 t htI x hxI, hw2.2.1 t htI x hxI,
      add_zero], fun _ _ ↦ rfl, ?_,
    fun _ _ ↦ by simp [reflectedHeatPerturbation_def, shiftedHeatKernel1D_def]⟩
  intro t ht; have htI := Ioc_subset_Icc_self ht; have hbI : b ∈ Icc a b := right_mem_Icc.2 hab.le
  rw [hEq]; have hd := iteratedDerivWithin_add (n := 1) hbI (uniqueDiffOn_Icc hab)
    ((hw1.1.2.2.2.1 t htI).of_le (by norm_num) b hbI)
    ((hw2.1.2.2.2.1 t htI).of_le (by norm_num) b hbI); simp only [iteratedDerivWithin_one] at hd
  change derivWithin (w₁ t + w₂ t) (Icc a b) b = 0
  rw [hd, hw1.2.2 t htI b hbI, hw2.2.2 t htI b hbI,
    show (2 * b - a + 1) + -1 * b = 1 - a + 1 * b by ring]; ring
end Papers.arxiv_2312_01929
