module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, Gerd Wachsmuth,
   "Stability and Genericity of Bang-Bang Controls in Affine Problems", arXiv:2307.05418,
   https://arxiv.org/abs/2307.05418, DOI: https://doi.org/10.1137/23m1586446. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2307_05418.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Monoid
import Papers.arxiv_2307_05418.WeakCompactness
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Affine ODE Optimal Control Example and Joint Non-Vacuity Witness

This module formalizes Section 6.1 of Domínguez Corella and Wachsmuth (`arXiv:2307.05418`) and
constructs a concrete affine ODE optimal control witness simultaneously satisfying all main
assumptions of the paper.

## Main declarations

* `AffineODEData`: problem data on $[0, T]$ for an affine ODE optimal control problem with compact
  convex nontrivial control set $U \subseteq \mathbb R^m$, uniformly bounded and globally
  state-Lipschitz Carathéodory vector fields $f_0, \dots, f_m$, locally bounded Carathéodory cost
  functions $g_0, \dots, g_m$, and continuous terminal scrap $s_T$.
* `integral_gronwall`: integral form of Grönwall's inequality on $[0, T]$.
* `existsUnique_affineODEState`, `affineODEState`, `affineODEState_eq`, `affineODEState_unique`:
  existence, uniqueness, and integral characterization of the state trajectory $y_u \in C([0, T];
  \mathbb R^n)$ for each feasible control $u \in \mathcal U$.
* `tendsto_affineODEState_of_tendsto_toWeakSpace`: weak-to-uniform continuity of the
  control-to-state mapping $u \mapsto y_u$ from $L^1(0, T)^m$ into $C([0, T]; \mathbb R^n)$.
* `affineODEObj`, `affineODE_standingAssumption`: weak sequential continuity of the objective
  $\mathcal J$ and verification of `StandingAssumption`.
* `odeWitnessMeasure`, `odeWitnessU`, `odeWitnessData`, `odeWitnessJ`, `odeWitnessQ`,
  `odeWitnessUStar`: concrete 1D affine ODE witness establishing joint non-vacuity of
  `StandingAssumption`, `SwitchingAssumption`, `IsBangBang`, `IsStrictGlobalMinimizer`, and
  `IsStronglySubregular`.

## Source correspondence

* `stability_bang_bang.tex` (`arXiv:2307.05418`, Section 6.1):
  - Problem (`\label{costexa1}`)--(`\label{consetexa1}`): `AffineODEData`,
    `existsUnique_affineODEState`, `affineODEState`, `affineODEObj`.
  - Section 6.1 verification of Assumption `\label{standingass}`:
    `tendsto_affineODEState_of_tendsto_toWeakSpace`, `affineODE_standingAssumption`.
  - Non-vacuity witness across Sections 2--5: `odeWitness_standingAssumption`,
    `odeWitness_switchingAssumption`, `odeWitness_isBangBang`,
    `odeWitness_isStrictGlobalMinimizer`, `odeWitness_isStronglySubregular`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2307_05418

section AffineODEModel

/-- Data for an affine ODE optimal control problem on $[0, T]$ with control dimension `m` and
state dimension `n`, matching Section 6.1 of `arXiv:2307.05418`. -/
structure AffineODEData (T : ℝ) (m n : ℕ) where
  /-- Pointwise control constraint set $U \subseteq \mathbb R^m$. -/
  U : Set (EuclideanSpace ℝ (Fin m))
  /-- Compactness of $U$. -/
  hU_compact : IsCompact U
  /-- Convexity of $U$. -/
  hU_convex : Convex ℝ U
  /-- Non-triviality of $U$ (at least two distinct elements). -/
  hU_nontrivial : Nontrivial U
  /-- Initial state $y_0 \in \mathbb R^n$. -/
  y₀ : EuclideanSpace ℝ (Fin n)
  /-- Autonomous drift vector field $f_0 : \mathbb R \times \mathbb R^n \to \mathbb R^n$. -/
  f₀ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Control vector fields $f_1, \dots, f_m : \mathbb R \times \mathbb R^n \to \mathbb R^n$. -/
  f : Fin m → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Uniform essential bound on $f_0, \dots, f_m$. -/
  M : ℝ
  /-- Nonnegativity of the bound `M`. -/
  hM_nonneg : 0 ≤ M
  /-- Uniform global state-Lipschitz constant on $f_0, \dots, f_m$. -/
  L : ℝ
  /-- Nonnegativity of the Lipschitz constant `L`. -/
  hL_nonneg : 0 ≤ L
  /-- Measurability of $t \mapsto f_0(t, x)$ on $[0, T]$ for each $x$. -/
  hf₀_meas : ∀ x, AEStronglyMeasurable (fun t ↦ f₀ t x) (volume.restrict (Icc 0 T))
  /-- Measurability of $t \mapsto f_i(t, x)$ on $[0, T]$ for each $i, x$. -/
  hf_meas : ∀ i x, AEStronglyMeasurable (fun t ↦ f i t x) (volume.restrict (Icc 0 T))
  /-- Uniform essential bound $\|f_0(t, x)\| \le M$ on $[0, T] \times \mathbb R^n$. -/
  hf₀_bound : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x, ‖f₀ t x‖ ≤ M
  /-- Uniform essential bound $\|f_i(t, x)\| \le M$ on $[0, T] \times \mathbb R^n$. -/
  hf_bound : ∀ i, ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x, ‖f i t x‖ ≤ M
  /-- Uniform global state-Lipschitz bound on $f_0$. -/
  hf₀_lip : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x₁ x₂, ‖f₀ t x₁ - f₀ t x₂‖ ≤ L * ‖x₁ - x₂‖
  /-- Uniform global state-Lipschitz bound on $f_i$. -/
  hf_lip : ∀ i, ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x₁ x₂, ‖f i t x₁ - f i t x₂‖ ≤ L * ‖x₁ - x₂‖
  /-- Drift running cost $g_0 : \mathbb R \times \mathbb R^n \to \mathbb R$. -/
  g₀ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Control running costs $g_1, \dots, g_m : \mathbb R \times \mathbb R^n \to \mathbb R$. -/
  g : Fin m → ℝ → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Measurability of $t \mapsto g_0(t, x)$ on $[0, T]$ for each $x$. -/
  hg₀_meas : ∀ x, AEStronglyMeasurable (fun t ↦ g₀ t x) (volume.restrict (Icc 0 T))
  /-- Measurability of $t \mapsto g_i(t, x)$ on $[0, T]$ for each $i, x$. -/
  hg_meas : ∀ i x, AEStronglyMeasurable (fun t ↦ g i t x) (volume.restrict (Icc 0 T))
  /-- Continuity of $x \mapsto g_0(t, x)$ for a.e. $t \in [0, T]$. -/
  hg₀_cont : ∀ᵐ t ∂volume.restrict (Icc 0 T), Continuous (g₀ t)
  /-- Continuity of $x \mapsto g_i(t, x)$ for a.e. $t \in [0, T]$. -/
  hg_cont : ∀ i, ∀ᵐ t ∂volume.restrict (Icc 0 T), Continuous (g i t)
  /-- Uniform essential bound of $g_0, \dots, g_m$ on $[0, T] \times \overline{B(0, R)}$. -/
  hg_bound : ∀ R : ℝ, ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x,
    ‖x‖ ≤ R → |g₀ t x| ≤ C ∧ ∀ i, |g i t x| ≤ C
  /-- Terminal scrap cost $s_T : \mathbb R^n \to \mathbb R$. -/
  sT : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Continuity of $s_T$. -/
  hsT_cont : Continuous sT

private lemma isFiniteMeasure_restrict_Icc (T : ℝ) :
    IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) :=
  isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

private lemma isAtomless_restrict_Icc (T : ℝ) :
    IsAtomless (volume.restrict (Icc (0 : ℝ) T)) :=
  MeasureTheory.IsAtomless.restrict measurableSet_Icc

private noncomputable def controlBound {T : ℝ} {m n : ℕ} (d : AffineODEData T m n) : ℝ :=
  max (Classical.choose d.hU_compact.isBounded.exists_norm_le) 0

private lemma controlBound_nonneg {T : ℝ} {m n : ℕ} (d : AffineODEData T m n) :
    0 ≤ controlBound d :=
  le_max_right _ _

private lemma norm_le_controlBound {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    {v : EuclideanSpace ℝ (Fin m)} (hv : v ∈ d.U) :
    ‖v‖ ≤ controlBound d :=
  (Classical.choose_spec d.hU_compact.isBounded.exists_norm_le v hv).trans (le_max_left _ _)

private lemma ae_norm_le_controlBound {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T))) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ‖(u.1 : ℝ → EuclideanSpace ℝ (Fin m)) t‖ ≤ controlBound d := by
  filter_upwards [u.2] with t ht
  exact norm_le_controlBound d ht

private lemma ae_abs_coord_le_controlBound {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T))) (i : Fin m) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      |(u.1 : ℝ → EuclideanSpace ℝ (Fin m)) t i| ≤ controlBound d := by
  filter_upwards [ae_norm_le_controlBound d u] with t ht
  have hi : ‖((u.1 : ℝ → EuclideanSpace ℝ (Fin m)) t).ofLp i‖ ≤
      ‖(u.1 : ℝ → EuclideanSpace ℝ (Fin m)) t‖ := PiLp.norm_apply_le _ i
  exact hi.trans ht

private noncomputable def affineRHS {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T)))
    (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  d.f₀ s x + ∑ i : Fin m, (u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i • d.f i s x

private lemma aestronglyMeasurable_u_coord {T : ℝ} {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (u : feasibleSet U (volume.restrict (Icc (0 : ℝ) T))) (i : Fin m) :
    AEStronglyMeasurable (fun s ↦ (u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i)
      (volume.restrict (Icc (0 : ℝ) T)) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable u.1)

private lemma affineRHS_ae_norm_le {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T))) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ∀ x,
      ‖affineRHS d u t x‖ ≤ d.M * (1 + (m : ℝ) * controlBound d) := by
  filter_upwards [d.hf₀_bound, ae_all_iff.mpr d.hf_bound, ae_norm_le_controlBound d u]
    with t ht0 htf htu x
  refine (norm_add_le _ _).trans ((add_le_add (ht0 x) (norm_sum_le _ _)).trans ?_)
  have hsum : ∑ i : Fin m, ‖(u.1 : ℝ → EuclideanSpace ℝ (Fin m)) t i • d.f i t x‖ ≤
      ∑ _i : Fin m, controlBound d * d.M := Finset.sum_le_sum fun i _ ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ((PiLp.norm_apply_le ((u.1 : ℝ → EuclideanSpace ℝ (Fin m)) t) i).trans htu)
      (htf i x) (norm_nonneg _) (controlBound_nonneg d)
  exact (add_le_add le_rfl hsum).trans_eq (by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring)

private lemma affineRHS_isCaratheodoryLipschitzOn {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (hT : 0 ≤ T) (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T))) :
    ODE.IsCaratheodoryLipschitzOn (affineRHS d u) 0 T
      (fun _ ↦ d.L * (1 + (m : ℝ) * controlBound d)) := by
  set K : ℝ := d.L * (1 + (m : ℝ) * controlBound d)
  have hK_nonneg : 0 ≤ K := mul_nonneg d.hL_nonneg
    (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg m) (controlBound_nonneg d)))
  have hmeas : ∀ x, AEStronglyMeasurable (fun t ↦ affineRHS d u t x)
      (volume.restrict (Icc (0 : ℝ) T)) := fun x ↦
    (d.hf₀_meas x).add (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (aestronglyMeasurable_u_coord u i).smul (d.hf_meas i x))
  have hint0 : IntegrableOn (fun t ↦ affineRHS d u t 0) (Icc (0 : ℝ) T) :=
    (integrableOn_const (C := d.M * (1 + (m : ℝ) * controlBound d))
      (hs := measure_Icc_lt_top.ne)).mono' (hmeas 0)
      (by filter_upwards [affineRHS_ae_norm_le d u] with t ht; exact ht 0)
  have hlip : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ∀ x₁ x₂, ‖affineRHS d u t x₁ - affineRHS d u t x₂‖ ≤ K * ‖x₁ - x₂‖ := by
    filter_upwards [d.hf₀_lip, ae_all_iff.mpr d.hf_lip, ae_norm_le_controlBound d u]
      with t ht0 htf htu x₁ x₂
    have hsub : affineRHS d u t x₁ - affineRHS d u t x₂ = (d.f₀ t x₁ - d.f₀ t x₂) +
        ∑ i : Fin m, (u.1 : ℝ → EuclideanSpace ℝ (Fin m)) t i • (d.f i t x₁ - d.f i t x₂) := by
      simp only [affineRHS, add_sub_add_comm, ← Finset.sum_sub_distrib, ← smul_sub]
    rw [hsub]
    refine (norm_add_le _ _).trans ((add_le_add (ht0 x₁ x₂) (norm_sum_le _ _)).trans ?_)
    have hsum : ∑ i : Fin m,
        ‖(u.1 : ℝ → EuclideanSpace ℝ (Fin m)) t i • (d.f i t x₁ - d.f i t x₂)‖ ≤
        ∑ _i : Fin m, controlBound d * (d.L * ‖x₁ - x₂‖) := Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((PiLp.norm_apply_le ((u.1 : ℝ → EuclideanSpace ℝ (Fin m)) t) i).trans htu)
        (htf i x₁ x₂) (norm_nonneg _) (controlBound_nonneg d)
    exact (add_le_add le_rfl hsum).trans_eq (by
      simp [K, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring)
  exact ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hK_nonneg, hmeas, hint0, hlip⟩

end AffineODEModel

section StateEquation

/-- Integral form of Grönwall's inequality on $[0, T]$: if $\varphi$ is continuous on $[0, T]$,
$C \ge 0$, and $\varphi(t) \le \varepsilon + C \int_0^t \varphi(s)\,ds$ for all $t \in [0, T]$,
then $\varphi(t) \le \varepsilon e^{Ct}$ for all $t \in [0, T]$. -/
theorem integral_gronwall {T ε C : ℝ} {φ : ℝ → ℝ} (hC : 0 ≤ C)
    (hφ_cont : ContinuousOn φ (Icc 0 T))
    (hle : ∀ t ∈ Icc 0 T, φ t ≤ ε + C * ∫ s in (0 : ℝ)..t, φ s) :
    ∀ t ∈ Icc 0 T, φ t ≤ ε * Real.exp (C * t) := by
  have hk_int : IntegrableOn (fun _ : ℝ ↦ C) (Icc 0 T) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hle' : ∀ t ∈ Icc 0 T, φ t ≤ ε + ∫ s in (0 : ℝ)..t, C * φ s := fun t ht ↦ by
    rw [intervalIntegral.integral_const_mul]
    exact hle t ht
  intro t ht
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hφ_cont hk_int
    (Eventually.of_forall fun _ ↦ hC) hle' t ht
  simpa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] using hres

private lemma integral_state_congr {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T)))
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hy : ∀ s ∈ Icc 0 T, y₁ s = y₂ s) :
    (∫ s in (0 : ℝ)..t, affineRHS d u s (y₁ s)) =
      ∫ s in (0 : ℝ)..t, affineRHS d u s (y₂ s) := by
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs_Icc : s ∈ Icc 0 T := by
    rw [uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  rw [hy s hs_Icc]

/-- Existence and uniqueness of the global Carathéodory state trajectory
$y_u \in C([0, T]; \mathbb R^n)$ solving the affine ODE integral equation for every feasible
control $u \in \mathcal U$. -/
theorem existsUnique_affineODEState {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T))) :
    ∃! y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)),
      ∀ t : Icc (0 : ℝ) T,
        y t = d.y₀ + ∫ s in (0 : ℝ)..t.1,
          (d.f₀ s (if hs : s ∈ Icc (0 : ℝ) T then y ⟨s, hs⟩ else d.y₀) +
            ∑ i : Fin m, (u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i •
              d.f i s (if hs : s ∈ Icc (0 : ℝ) T then y ⟨s, hs⟩ else d.y₀)) := by
  by_cases hT : 0 ≤ T
  · have hCL := affineRHS_isCaratheodoryLipschitzOn d hT u
    let ySol : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) :=
      ⟨fun t ↦ hCL.forwardSol d.y₀ t.1,
        (hCL.continuousOn_forwardSol d.y₀).comp_continuous continuous_subtype_val Subtype.prop⟩
    refine ⟨ySol, ?_, ?_⟩
    · intro t
      have heq := hCL.forwardSol_eq_add_intervalIntegral d.y₀ t.1 t.2
      have hcongr := integral_state_congr d u t.2 (y₁ := hCL.forwardSol d.y₀)
        (y₂ := fun s ↦ if hs : s ∈ Icc (0 : ℝ) T then ySol ⟨s, hs⟩ else d.y₀) fun s hs ↦ by
        simp [ySol, hs]
      change hCL.forwardSol d.y₀ t.1 = _
      rw [heq, hcongr]
      rfl
    · intro z hz
      refine ContinuousMap.ext fun t ↦ ?_
      let zExt : ℝ → EuclideanSpace ℝ (Fin n) := IccExtend hT z
      have hz_sol : ∀ r ∈ Icc (0 : ℝ) T,
          zExt r = d.y₀ + ∫ s in (0 : ℝ)..r, affineRHS d u s (zExt s) := by
        intro r hr
        have hcongr_r := integral_state_congr d u hr
          (y₁ := fun s ↦ if hs : s ∈ Icc (0 : ℝ) T then z ⟨s, hs⟩ else d.y₀)
          (y₂ := zExt) fun s hs ↦ by
          simp [zExt, hs, IccExtend_of_mem hT]
        have hzr := hz ⟨r, hr⟩
        change z ⟨r, hr⟩ = d.y₀ +
          ∫ s in (0 : ℝ)..r, affineRHS d u s
            (if hs : s ∈ Icc (0 : ℝ) T then z ⟨s, hs⟩ else d.y₀) at hzr
        dsimp [zExt]
        rw [IccExtend_of_mem hT _ hr, hzr, hcongr_r]
      have heqOn := hCL.eqOn_forwardSol_of_eq_add_intervalIntegral
        (Continuous.Icc_extend' z.continuous).continuousOn hz_sol
      have ht_eq := heqOn t.2
      simpa [zExt, IccExtend_of_mem hT, ySol] using ht_eq
  · have : IsEmpty (Icc (0 : ℝ) T) := ⟨fun t ↦ hT (t.2.1.trans t.2.2)⟩
    refine ⟨ContinuousMap.const _ d.y₀, fun t ↦ (IsEmpty.false t).elim, fun z _ ↦ ?_⟩
    exact ContinuousMap.ext fun t ↦ (IsEmpty.false t).elim

/-- The unique continuous state trajectory $y_u \in C([0, T]; \mathbb R^n)$ associated to a
feasible control $u \in \mathcal U$. -/
noncomputable def affineODEState {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T))) :
    C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) :=
  Classical.choose (existsUnique_affineODEState d u)

/-- Integral equation satisfied by `affineODEState d u` on $[0, T]$. -/
theorem affineODEState_eq {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T))) (t : Icc (0 : ℝ) T) :
    affineODEState d u t = d.y₀ + ∫ s in (0 : ℝ)..t.1,
      (d.f₀ s (if hs : s ∈ Icc (0 : ℝ) T then affineODEState d u ⟨s, hs⟩ else d.y₀) +
        ∑ i : Fin m, (u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i •
          d.f i s (if hs : s ∈ Icc (0 : ℝ) T then affineODEState d u ⟨s, hs⟩ else d.y₀)) :=
  (Classical.choose_spec (existsUnique_affineODEState d u)).1 t

/-- Uniqueness of solutions to the affine ODE integral equation: any continuous trajectory on
$[0, T]$ satisfying the integral equation coincides with `affineODEState d u`. -/
theorem affineODEState_unique {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T)))
    {y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))}
    (hy : ∀ t : Icc (0 : ℝ) T,
      y t = d.y₀ + ∫ s in (0 : ℝ)..t.1,
        (d.f₀ s (if hs : s ∈ Icc (0 : ℝ) T then y ⟨s, hs⟩ else d.y₀) +
          ∑ i : Fin m, (u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i •
            d.f i s (if hs : s ∈ Icc (0 : ℝ) T then y ⟨s, hs⟩ else d.y₀))) :
    y = affineODEState d u :=
  (Classical.choose_spec (existsUnique_affineODEState d u)).2 y hy

/-- Initial value of `affineODEState d u` at $t = 0$. -/
@[simp]
theorem affineODEState_zero {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T))) (hT : 0 ≤ T) :
    affineODEState d u ⟨0, left_mem_Icc.mpr hT⟩ = d.y₀ := by
  simpa using affineODEState_eq d u ⟨0, left_mem_Icc.mpr hT⟩

private lemma affineODEState_eq_IccExtend {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (hT : 0 ≤ T) (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T)))
    (t : Icc (0 : ℝ) T) :
    affineODEState d u t =
      d.y₀ + ∫ s in (0 : ℝ)..t.1, affineRHS d u s (IccExtend hT (affineODEState d u) s) := by
  have hcongr := integral_state_congr d u t.2
    (y₁ := fun s ↦ if hs : s ∈ Icc (0 : ℝ) T then affineODEState d u ⟨s, hs⟩ else d.y₀)
    (y₂ := IccExtend hT (affineODEState d u)) fun s hs ↦ by simp [hs, IccExtend_of_mem hT]
  have heq := affineODEState_eq d u t
  change affineODEState d u t = d.y₀ + ∫ s in (0 : ℝ)..t.1, affineRHS d u s
    (if hs : s ∈ Icc (0 : ℝ) T then affineODEState d u ⟨s, hs⟩ else d.y₀) at heq
  rw [heq, hcongr]

private lemma norm_affineODEState_le {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (hT : 0 ≤ T) (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T))) (t : Icc (0 : ℝ) T) :
    ‖affineODEState d u t‖ ≤ ‖d.y₀‖ + d.M * (1 + (m : ℝ) * controlBound d) * T := by
  set M_rhs : ℝ := d.M * (1 + (m : ℝ) * controlBound d)
  have hM_rhs : 0 ≤ M_rhs := mul_nonneg d.hM_nonneg
    (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg m) (controlBound_nonneg d)))
  have hpt : ∀ᵐ s, s ∈ Ioc (0 : ℝ) t.1 →
      ‖affineRHS d u s (IccExtend hT (affineODEState d u) s)‖ ≤ M_rhs := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (affineRHS_ae_norm_le d u)]
      with s hs hst
    exact hs ⟨hst.1.le, hst.2.trans t.2.2⟩ _
  have hnorm_int : ‖∫ s in (0 : ℝ)..t.1,
      affineRHS d u s (IccExtend hT (affineODEState d u) s)‖ ≤ M_rhs * T := calc
    ‖∫ s in (0 : ℝ)..t.1, affineRHS d u s (IccExtend hT (affineODEState d u) s)‖
      ≤ ∫ _ in (0 : ℝ)..t.1, M_rhs :=
        intervalIntegral.norm_integral_le_of_norm_le t.2.1 hpt intervalIntegrable_const
    _ = M_rhs * t.1 := by simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    _ ≤ M_rhs * T := mul_le_mul_of_nonneg_left t.2.2 hM_rhs
  rw [affineODEState_eq_IccExtend d hT u t]
  exact (norm_add_le _ _).trans (add_le_add le_rfl hnorm_int)

end StateEquation

section WeakToUniformState

private lemma integrableOn_caratheodory_comp {T : ℝ} {n : ℕ} {M L : ℝ} (hT : 0 ≤ T)
    (hL : 0 ≤ L) (g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hmeas : ∀ x, AEStronglyMeasurable (fun t ↦ g t x) (volume.restrict (Icc 0 T)))
    (hbd : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x, ‖g t x‖ ≤ M)
    (hlip : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x₁ x₂, ‖g t x₁ - g t x₂‖ ≤ L * ‖x₁ - x₂‖)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy : ContinuousOn y (Icc 0 T)) :
    IntegrableOn (fun s ↦ g s (y s)) (Icc 0 T) :=
  ODE.IsCaratheodoryLipschitzOn.integrableOn_comp
    ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne), Eventually.of_forall fun _ ↦ hL,
      hmeas, (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono' (hmeas 0)
        (hbd.mono fun _ hs ↦ hs 0), hlip⟩ hy

private lemma integrableOn_f₀_comp {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (hT : 0 ≤ T) {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy : ContinuousOn y (Icc 0 T)) :
    IntegrableOn (fun s ↦ d.f₀ s (y s)) (Icc 0 T) :=
  integrableOn_caratheodory_comp hT d.hL_nonneg d.f₀ d.hf₀_meas d.hf₀_bound d.hf₀_lip hy

private lemma integrableOn_f_comp {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (hT : 0 ≤ T) (i : Fin m) {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy : ContinuousOn y (Icc 0 T)) :
    IntegrableOn (fun s ↦ d.f i s (y s)) (Icc 0 T) :=
  integrableOn_caratheodory_comp hT d.hL_nonneg (d.f i) (d.hf_meas i) (d.hf_bound i)
    (d.hf_lip i) hy

private lemma integrableOn_u_coord_smul_f {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (hT : 0 ≤ T) (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T))) (i : Fin m)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy : ContinuousOn y (Icc 0 T)) :
    IntegrableOn (fun s ↦ (u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i • d.f i s (y s))
      (Icc 0 T) := by
  have hmeas : AEStronglyMeasurable
      (fun s ↦ (u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i • d.f i s (y s))
      (volume.restrict (Icc 0 T)) :=
    (aestronglyMeasurable_u_coord u i).smul (integrableOn_f_comp d hT i hy).aestronglyMeasurable
  refine (integrableOn_const (C := controlBound d * d.M)
    (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_abs_coord_le_controlBound d u i, d.hf_bound i] with s hsu hsf
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hsu (hsf (y s)) (norm_nonneg _) (controlBound_nonneg d)

private lemma continuousOn_finset_sum {ι E : Type*} [NormedAddCommGroup E]
    {s : Finset ι} {f : ι → ℝ → E} {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_sum {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → E} {a : ι → E} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegrable_finset_sum_fun {ι E : Type*} [NormedAddCommGroup E]
    {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ} {μ : Measure ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) μ a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) μ a b := by
  have h : (∑ i ∈ s, f i) = fun x ↦ ∑ i ∈ s, f i x := by ext x; simp
  exact h ▸ IntervalIntegrable.sum s hf

private lemma intervalIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ} {μ : Measure ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) μ a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x in a..b, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, IntervalIntegrable (f j) μ a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add h1 (intervalIntegrable_finset_sum_fun hs), ih hs]

private lemma intervalIntegrable_u_coord_smul_f {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (hT : 0 ≤ T) (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T)))
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy : ContinuousOn y (Icc 0 T))
    {r : ℝ} (hr : r ∈ Icc 0 T) (i : Fin m) :
    IntervalIntegrable
      (fun s ↦ (u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i • d.f i s (y s)) volume 0 r :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
    ((integrableOn_u_coord_smul_f d hT u i hy).mono_set (Icc_subset_Icc_right hr.2))

private lemma intervalIntegrable_u_coord_mul_f {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (hT : 0 ≤ T) (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T)))
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy : ContinuousOn y (Icc 0 T))
    {r : ℝ} (hr : r ∈ Icc 0 T) (i : Fin m) (j : Fin n) :
    IntervalIntegrable
      (fun s ↦ (u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i * (d.f i s (y s)) j) volume 0 r := by
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr ?_
  exact (((EuclideanSpace.proj (𝕜 := ℝ) j).integrableOn_comp
    (integrableOn_u_coord_smul_f d hT u i hy)).mono_set
      (Icc_subset_Icc_right hr.2)).congr_fun
    (fun _ _ ↦ by simp) measurableSet_Icc

private noncomputable def weakPerturbFun {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (u u₀ : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T)))
    (y₀ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin m, ∫ s in (0 : ℝ)..t,
    ((u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i -
      (u₀.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i) • d.f i s (y₀ s)

private lemma integrableOn_u_sub_u₀_smul_f {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (hT : 0 ≤ T) (u u₀ : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T))) (i : Fin m)
    {y₀ : ℝ → EuclideanSpace ℝ (Fin n)} (hy₀ : ContinuousOn y₀ (Icc 0 T)) :
    IntegrableOn (fun s ↦
      ((u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i -
        (u₀.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i) • d.f i s (y₀ s)) (Icc 0 T) :=
  ((integrableOn_u_coord_smul_f d hT u i hy₀).sub
    (integrableOn_u_coord_smul_f d hT u₀ i hy₀)).congr_fun
    (fun _ _ ↦ (sub_smul _ _ _).symm) measurableSet_Icc

private lemma weakPerturbFun_continuousOn {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (hT : 0 ≤ T) (u u₀ : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T)))
    {y₀ : ℝ → EuclideanSpace ℝ (Fin n)} (hy₀ : ContinuousOn y₀ (Icc 0 T)) :
    ContinuousOn (weakPerturbFun d u u₀ y₀) (Icc 0 T) := by
  refine continuousOn_finset_sum fun i _ ↦ ?_
  have hint : IntegrableOn (fun s ↦
      ((u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i -
        (u₀.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i) • d.f i s (y₀ s)) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact integrableOn_u_sub_u₀_smul_f d hT u u₀ i hy₀
  simpa [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hint

private lemma weakPerturbFun_norm_sub_le {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (hT : 0 ≤ T) (u u₀ : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T)))
    {y₀ : ℝ → EuclideanSpace ℝ (Fin n)} (hy₀ : ContinuousOn y₀ (Icc 0 T))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    ‖weakPerturbFun d u u₀ y₀ t₁ - weakPerturbFun d u u₀ y₀ t₂‖ ≤
      (2 * (m : ℝ) * controlBound d * d.M) * |t₁ - t₂| := by
  have hi_int : ∀ i : Fin m, ∀ {r : ℝ}, r ∈ Icc 0 T →
      IntervalIntegrable (fun s ↦
        ((u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i -
          (u₀.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i) • d.f i s (y₀ s)) volume 0 r :=
    fun i _ hr ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
      ((integrableOn_u_sub_u₀_smul_f d hT u u₀ i hy₀).mono_set (Icc_subset_Icc_right hr.2))
  have hpiece : ∀ i : Fin m,
      ‖(∫ s in (0 : ℝ)..t₁, ((u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i -
            (u₀.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i) • d.f i s (y₀ s)) -
        (∫ s in (0 : ℝ)..t₂, ((u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i -
            (u₀.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i) • d.f i s (y₀ s))‖ ≤
        (2 * controlBound d * d.M) * |t₁ - t₂| := by
    intro i
    let g := fun s ↦ ((u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i -
      (u₀.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i) • d.f i s (y₀ s)
    rw [intervalIntegral.integral_interval_sub_left (hi_int i ht₁) (hi_int i ht₂)]
    have hpt : ∀ᵐ s, s ∈ uIoc t₂ t₁ → ‖g s‖ ≤ 2 * controlBound d * d.M := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (ae_abs_coord_le_controlBound d u i),
        (ae_restrict_iff' measurableSet_Icc).mp (ae_abs_coord_le_controlBound d u₀ i),
        (ae_restrict_iff' measurableSet_Icc).mp (d.hf_bound i)] with s hsu hsu₀ hsf hst
      have hsIcc : s ∈ Icc 0 T := Ioc_subset_Icc_self.trans (uIcc_subset_Icc ht₂ ht₁) hst
      have hdiff : |(u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i -
          (u₀.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i| ≤ 2 * controlBound d := by
        have h := abs_sub_le ((u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i) 0
          ((u₀.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i)
        simp only [sub_zero, zero_sub, abs_neg] at h
        linarith [hsu hsIcc, hsu₀ hsIcc]
      rw [show g s = _ from rfl, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hdiff (hsf hsIcc (y₀ s)) (norm_nonneg _)
        (by have := controlBound_nonneg d; positivity)).trans_eq (by ring)
    exact intervalIntegral.norm_integral_le_of_norm_le_const_ae hpt
  rw [weakPerturbFun, weakPerturbFun, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hpiece i).trans_eq ?_)
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

private lemma weakPerturbFun_coord_eq_duality {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (hT : 0 ≤ T) {y₀ : ℝ → EuclideanSpace ℝ (Fin n)} (hy₀ : ContinuousOn y₀ (Icc 0 T))
    (t : Icc (0 : ℝ) T) (j : Fin n) :
    ∃ ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ (volume.restrict (Icc (0 : ℝ) T)),
      ∀ u u₀ : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T)),
        weakPerturbFun d u u₀ y₀ t.1 j = dualityPairing ξ u.1 - dualityPairing ξ u₀.1 := by
  let μ := volume.restrict (Icc (0 : ℝ) T)
  let ψ : ℝ → EuclideanSpace ℝ (Fin m) := (Ioc 0 t.1).indicator fun s ↦
    ∑ i : Fin m, ((d.f i s (y₀ s)) j) • EuclideanSpace.single i (1 : ℝ)
  have hψ_meas : AEStronglyMeasurable ψ μ := by
    refine AEStronglyMeasurable.indicator (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_)
      measurableSet_Ioc
    exact ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable
      (integrableOn_f_comp d hT i hy₀).aestronglyMeasurable).smul aestronglyMeasurable_const
  have hf_all : ∀ᵐ s ∂μ, ∀ i x, ‖d.f i s x‖ ≤ d.M := ae_all_iff.mpr d.hf_bound
  have hψ_bound : ∀ᵐ s ∂μ, ‖ψ s‖ ≤ (m : ℝ) * d.M := by
    filter_upwards [hf_all] with s hs
    refine (norm_indicator_le_norm_self _ _).trans ((norm_sum_le _ _).trans ?_)
    have hle : ∑ i : Fin m, ‖((d.f i s (y₀ s)) j) • EuclideanSpace.single i (1 : ℝ)‖ ≤
        ∑ _i : Fin m, d.M := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by simp
      have hj : |(d.f i s (y₀ s)) j| ≤ ‖d.f i s (y₀ s)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (d.f i s (y₀ s)) j
      exact (mul_le_mul (hj.trans (hs i (y₀ s))) h1 (norm_nonneg _) d.hM_nonneg).trans_eq
        (mul_one d.M)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hle
  have hψ_mem : MemLp ψ ∞ μ := MemLp.of_bound hψ_meas ((m : ℝ) * d.M) hψ_bound
  refine ⟨hψ_mem.toLp ψ, fun u u₀ ↦ ?_⟩
  have hpair : ∀ w : feasibleSet d.U μ,
      dualityPairing (hψ_mem.toLp ψ) w.1 =
        ∑ i : Fin m, ∫ s in (0 : ℝ)..t.1,
          (w.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i * (d.f i s (y₀ s)) j := by
    intro w
    rw [dualityPairing_def]
    have hcongr : (fun s ↦ ⟪((hψ_mem.toLp ψ : ℝ → EuclideanSpace ℝ (Fin m)) s),
        (w.1 : ℝ → EuclideanSpace ℝ (Fin m)) s⟫_ℝ) =ᵐ[μ]
        (Ioc 0 t.1).indicator fun s ↦
          ∑ i : Fin m, (w.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i * (d.f i s (y₀ s)) j := by
      filter_upwards [hψ_mem.coeFn_toLp] with s hs
      rw [hs]
      by_cases hst : s ∈ Ioc 0 t.1
      · simp only [ψ, indicator_of_mem hst, sum_inner, real_inner_smul_left,
          EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul, mul_comm]
      · simp only [ψ, indicator_of_notMem hst, inner_zero_left]
    rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioc]
    have hres : μ.restrict (Ioc 0 t.1) = volume.restrict (Ioc 0 t.1) := by
      rw [Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2))]
    rw [hres, ← intervalIntegral.integral_of_le t.2.1]
    exact intervalIntegral_finset_sum fun i _ ↦
      intervalIntegrable_u_coord_mul_f d hT w hy₀ t.2 i j
  rw [hpair u, hpair u₀, ← Finset.sum_sub_distrib]
  have hw_proj : weakPerturbFun d u u₀ y₀ t.1 j =
      (EuclideanSpace.proj (𝕜 := ℝ) j) (weakPerturbFun d u u₀ y₀ t.1) := by simp
  rw [hw_proj, weakPerturbFun, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := intervalIntegrable_u_coord_smul_f d hT u hy₀ t.2 i
  have h2 := intervalIntegrable_u_coord_smul_f d hT u₀ hy₀ t.2 i
  have hsub_int : IntervalIntegrable (fun s ↦ ((u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i -
      (u₀.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i) • d.f i s (y₀ s)) volume 0 t.1 := by
    simpa [sub_smul] using h1.sub h2
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) j) hsub_int]
  have hcongr_sub : (∫ s in (0 : ℝ)..t.1,
      (EuclideanSpace.proj (𝕜 := ℝ) j) (((u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i -
        (u₀.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i) • d.f i s (y₀ s))) =
      ∫ s in (0 : ℝ)..t.1,
        ((u.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i * (d.f i s (y₀ s)) j -
          (u₀.1 : ℝ → EuclideanSpace ℝ (Fin m)) s i * (d.f i s (y₀ s)) j) :=
    intervalIntegral.integral_congr fun s _ ↦ by simp [sub_mul]
  rw [hcongr_sub, intervalIntegral.integral_sub
    (intervalIntegrable_u_coord_mul_f d hT u hy₀ t.2 i j)
    (intervalIntegrable_u_coord_mul_f d hT u₀ hy₀ t.2 i j)]

private lemma tendsto_weakPerturbMap_zero {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (hT : 0 ≤ T) (uSeq : ℕ → feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T)))
    (u₀ : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T)))
    (hlim : Tendsto
      (fun k ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1
        (volume.restrict (Icc (0 : ℝ) T))) (uSeq k).1)
      atTop
      (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1
        (volume.restrict (Icc (0 : ℝ) T))) u₀.1))) :
    let y₀Ext := IccExtend hT (affineODEState d u₀)
    Tendsto
      (fun k ↦ (⟨fun t ↦ weakPerturbFun d (uSeq k) u₀ y₀Ext t.1,
        (weakPerturbFun_continuousOn d hT (uSeq k) u₀
          (Continuous.Icc_extend' (affineODEState d u₀).continuous).continuousOn).comp_continuous
          continuous_subtype_val Subtype.prop⟩ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))))
      atTop (𝓝 0) := by
  intro y₀Ext
  have hy₀_cont : ContinuousOn y₀Ext (Icc 0 T) :=
    (Continuous.Icc_extend' (affineODEState d u₀).continuous).continuousOn
  let zMap (k : ℕ) : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun t ↦ weakPerturbFun d (uSeq k) u₀ y₀Ext t.1,
      (weakPerturbFun_continuousOn d hT (uSeq k) u₀ hy₀_cont).comp_continuous
        continuous_subtype_val Subtype.prop⟩
  have hz_pt : ∀ t : Icc (0 : ℝ) T, Tendsto (fun k ↦ zMap k t) atTop (𝓝 0) := by
    intro t
    have hcoord : ∀ j : Fin n, Tendsto (fun k ↦ zMap k t j) atTop (𝓝 0) := by
      intro j
      obtain ⟨ξ, hξ⟩ := weakPerturbFun_coord_eq_duality d hT hy₀_cont t j
      have hpair := tendsto_dualityPairing_of_tendsto_toWeakSpace ξ hlim
      have hsub : Tendsto (fun k ↦ dualityPairing ξ (uSeq k).1 - dualityPairing ξ u₀.1)
          atTop (𝓝 0) := by
        simpa [sub_self] using hpair.sub (tendsto_const_nhds (x := dualityPairing ξ u₀.1))
      exact hsub.congr fun k ↦ (hξ (uSeq k) u₀).symm
    have hcomp := ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.tendsto 0).comp
      (tendsto_pi_nhds.mpr hcoord)
    rw [map_zero] at hcomp
    exact hcomp.congr fun k ↦ WithLp.toLp_ofLp 2 (zMap k t)
  let K_z : ℝ := 2 * (m : ℝ) * controlBound d * d.M
  have hK_z : 0 ≤ K_z := by have := controlBound_nonneg d; have := d.hM_nonneg; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r : ℝ := ε / (2 * (K_z + 1))
  have hr : 0 < r := div_pos hε (by positivity)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun c : Icc (0 : ℝ) T ↦ Metric.ball c r) (fun _ ↦ Metric.isOpen_ball)
    (fun t _ ↦ mem_iUnion.mpr ⟨t, Metric.mem_ball_self hr⟩)
  have hN : ∀ c : Icc (0 : ℝ) T, ∃ N : ℕ, ∀ k ≥ N, ‖zMap k c‖ < ε / 2 := fun c ↦ by
    simpa [dist_zero_right] using Metric.tendsto_atTop.mp (hz_pt c) (ε / 2) (half_pos hε)
  choose N hN_spec using hN
  refine ⟨s.sup N, fun k hk ↦ ?_⟩
  rw [dist_zero_right]
  have hle : ‖zMap k‖ ≤ K_z * r + ε / 2 := by
    rw [← dist_zero_right (zMap k), ContinuousMap.dist_le (by positivity)]
    intro t
    simp only [ContinuousMap.coe_zero, Pi.zero_apply, dist_zero_right]
    obtain ⟨c, hcs, htc⟩ := mem_iUnion₂.mp (hs (mem_univ t))
    have hkc : ‖zMap k c‖ < ε / 2 := hN_spec c k ((Finset.le_sup hcs).trans hk)
    have hdiff := weakPerturbFun_norm_sub_le d hT (uSeq k) u₀ hy₀_cont t.2 c.2
    have hdist : |t.1 - c.1| < r := by
      simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp htc
    calc ‖zMap k t‖
      _ ≤ ‖zMap k t - zMap k c‖ + ‖zMap k c‖ := by
          simpa using norm_sub_le_norm_sub_add_norm_sub (zMap k t) (zMap k c) 0
      _ ≤ K_z * |t.1 - c.1| + ‖zMap k c‖ := add_le_add hdiff le_rfl
      _ ≤ K_z * r + ε / 2 := add_le_add (mul_le_mul_of_nonneg_left hdist.le hK_z) hkc.le
  have hr_lt : K_z * r + ε / 2 < ε := by
    have h1 : K_z * r ≤ (K_z + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
    have h2 : (K_z + 1) * r = ε / 2 := by
      dsimp [r]; field_simp [show (K_z + 1) ≠ 0 by positivity]
    linarith
  exact hle.trans_lt hr_lt

/-- **Weak-to-uniform continuity of the control-to-state map**: if a sequence of feasible controls
`uSeq` converges weakly in $L^1([0, T]; \mathbb R^m)$ to `u₀`, then the corresponding state
trajectories `affineODEState d (uSeq k)` converge uniformly on $[0, T]$ to
`affineODEState d u₀`. -/
theorem tendsto_affineODEState_of_tendsto_toWeakSpace {T : ℝ} {m n : ℕ}
    (d : AffineODEData T m n)
    (uSeq : ℕ → feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T)))
    (u₀ : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T)))
    (hlim : Tendsto
      (fun k ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1
        (volume.restrict (Icc (0 : ℝ) T))) (uSeq k).1)
      atTop
      (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1
        (volume.restrict (Icc (0 : ℝ) T))) u₀.1))) :
    Tendsto (fun k ↦ affineODEState d (uSeq k)) atTop (𝓝 (affineODEState d u₀)) := by
  by_cases hT : 0 ≤ T
  · let y₀ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) := affineODEState d u₀
    let y₀Ext : ℝ → EuclideanSpace ℝ (Fin n) := IccExtend hT y₀
    have hy₀_cont : ContinuousOn y₀Ext (Icc 0 T) :=
      (Continuous.Icc_extend' y₀.continuous).continuousOn
    let zMap (k : ℕ) : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) :=
      ⟨fun t ↦ weakPerturbFun d (uSeq k) u₀ y₀Ext t.1,
        (weakPerturbFun_continuousOn d hT (uSeq k) u₀ hy₀_cont).comp_continuous
          continuous_subtype_val Subtype.prop⟩
    have hz_tend : Tendsto (fun k ↦ ‖zMap k‖) atTop (𝓝 0) := by
      simpa using (tendsto_weakPerturbMap_zero d hT uSeq u₀ hlim).norm
    let C : ℝ := d.L * (1 + (m : ℝ) * controlBound d)
    have hC : 0 ≤ C :=
      mul_nonneg d.hL_nonneg (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg m)
        (controlBound_nonneg d)))
    have hgr : ∀ k, ∀ t : Icc (0 : ℝ) T,
        ‖affineODEState d (uSeq k) t - y₀ t‖ ≤ ‖zMap k‖ * Real.exp (C * T) := by
      intro k t
      let yk := affineODEState d (uSeq k)
      let ykExt : ℝ → EuclideanSpace ℝ (Fin n) := IccExtend hT yk
      have hyk_cont : ContinuousOn ykExt (Icc 0 T) :=
        (Continuous.Icc_extend' yk.continuous).continuousOn
      let φ : ℝ → ℝ := IccExtend hT fun r : Icc (0 : ℝ) T ↦ ‖yk r - y₀ r‖
      have hφ_cont : ContinuousOn φ (Icc 0 T) :=
        (Continuous.Icc_extend' (yk.continuous.sub y₀.continuous).norm).continuousOn
      have hle_φ : ∀ r ∈ Icc (0 : ℝ) T, φ r ≤ ‖zMap k‖ + C * ∫ s in (0 : ℝ)..r, φ s := by
        intro r hr
        let rt : Icc (0 : ℝ) T := ⟨r, hr⟩
        rw [show φ r = ‖yk rt - y₀ rt‖ from IccExtend_of_mem hT _ hr]
        have hf0_k := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((integrableOn_f₀_comp d hT hyk_cont).mono_set (Icc_subset_Icc_right hr.2))
        have hf0_0 := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((integrableOn_f₀_comp d hT hy₀_cont).mono_set (Icc_subset_Icc_right hr.2))
        have hfi_k := fun i ↦ intervalIntegrable_u_coord_smul_f d hT (uSeq k) hyk_cont hr i
        have hfi_k0 := fun i ↦ intervalIntegrable_u_coord_smul_f d hT (uSeq k) hy₀_cont hr i
        have hfi_0 := fun i ↦ intervalIntegrable_u_coord_smul_f d hT u₀ hy₀_cont hr i
        have hsplit : yk rt - y₀ rt =
            (∫ s in (0 : ℝ)..r, (d.f₀ s (ykExt s) - d.f₀ s (y₀Ext s))) +
            (∑ i : Fin m, ∫ s in (0 : ℝ)..r,
              (uSeq k).1 s i • (d.f i s (ykExt s) - d.f i s (y₀Ext s))) +
            zMap k rt := by
          rw [affineODEState_eq_IccExtend d hT (uSeq k) rt,
            affineODEState_eq_IccExtend d hT u₀ rt]
          simp only [affineRHS, add_sub_add_left_eq_sub]
          change (∫ s in (0 : ℝ)..r, (d.f₀ s (ykExt s) +
                ∑ i : Fin m, (uSeq k).1 s i • d.f i s (ykExt s))) -
              (∫ s in (0 : ℝ)..r, (d.f₀ s (y₀Ext s) +
                ∑ i : Fin m, u₀.1 s i • d.f i s (y₀Ext s))) = _
          rw [intervalIntegral.integral_add hf0_k
              (intervalIntegrable_finset_sum_fun fun i _ ↦ hfi_k i),
            intervalIntegral.integral_add hf0_0
              (intervalIntegrable_finset_sum_fun fun i _ ↦ hfi_0 i),
            intervalIntegral_finset_sum fun i _ ↦ hfi_k i,
            intervalIntegral_finset_sum fun i _ ↦ hfi_0 i,
            intervalIntegral.integral_sub hf0_k hf0_0]
          have hsum_eq : (∑ i : Fin m, ∫ s in (0 : ℝ)..r, (uSeq k).1 s i • d.f i s (ykExt s)) -
              (∑ i : Fin m, ∫ s in (0 : ℝ)..r, u₀.1 s i • d.f i s (y₀Ext s)) =
              (∑ i : Fin m, ∫ s in (0 : ℝ)..r,
                (uSeq k).1 s i • (d.f i s (ykExt s) - d.f i s (y₀Ext s))) + zMap k rt := by
            rw [← Finset.sum_sub_distrib]
            change _ = _ + weakPerturbFun d (uSeq k) u₀ y₀Ext r
            rw [weakPerturbFun, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hsub1 := (intervalIntegral.integral_sub (hfi_k i) (hfi_0 i)).symm
            have hadd2 : (∫ s in (0 : ℝ)..r,
                  (uSeq k).1 s i • (d.f i s (ykExt s) - d.f i s (y₀Ext s))) +
                (∫ s in (0 : ℝ)..r, ((uSeq k).1 s i - u₀.1 s i) • d.f i s (y₀Ext s)) =
                ∫ s in (0 : ℝ)..r,
                  ((uSeq k).1 s i • (d.f i s (ykExt s) - d.f i s (y₀Ext s)) +
                    ((uSeq k).1 s i - u₀.1 s i) • d.f i s (y₀Ext s)) :=
              (intervalIntegral.integral_add
                (by simpa [smul_sub] using (hfi_k i).sub (hfi_k0 i))
                (by simpa [sub_smul] using (hfi_k0 i).sub (hfi_0 i))).symm
            rw [hsub1, hadd2]
            exact intervalIntegral.integral_congr fun s _ ↦ by rw [smul_sub, sub_smul]; abel
          rw [add_sub_add_comm, hsum_eq, add_assoc]
        have h0_int : ‖∫ s in (0 : ℝ)..r, (d.f₀ s (ykExt s) - d.f₀ s (y₀Ext s))‖ ≤
            d.L * ∫ s in (0 : ℝ)..r, φ s := by
          have hpt : ∀ᵐ s, s ∈ Ioc 0 r → ‖d.f₀ s (ykExt s) - d.f₀ s (y₀Ext s)‖ ≤ d.L * φ s := by
            filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp d.hf₀_lip] with s hslip hsr
            have hsIcc : s ∈ Icc 0 T := ⟨hsr.1.le, hsr.2.trans hr.2⟩
            simpa [φ, ykExt, y₀Ext, IccExtend_of_mem hT _ hsIcc] using
              hslip hsIcc (ykExt s) (y₀Ext s)
          simpa [intervalIntegral.integral_const_mul] using
            intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt
              (((hφ_cont.mono (Icc_subset_Icc_right hr.2)).const_mul d.L).intervalIntegrable_of_Icc
                hr.1)
        have hi_bound : ∀ i : Fin m,
            ‖∫ s in (0 : ℝ)..r, (uSeq k).1 s i • (d.f i s (ykExt s) - d.f i s (y₀Ext s))‖ ≤
              controlBound d * d.L * ∫ s in (0 : ℝ)..r, φ s := by
          intro i
          have hpt : ∀ᵐ s, s ∈ Ioc 0 r →
              ‖(uSeq k).1 s i • (d.f i s (ykExt s) - d.f i s (y₀Ext s))‖ ≤
                controlBound d * d.L * φ s := by
            filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
                (ae_abs_coord_le_controlBound d (uSeq k) i),
              (ae_restrict_iff' measurableSet_Icc).mp (d.hf_lip i)] with s hsu hslip hsr
            have hsIcc : s ∈ Icc 0 T := ⟨hsr.1.le, hsr.2.trans hr.2⟩
            rw [norm_smul, Real.norm_eq_abs]
            have hlip_s : ‖d.f i s (ykExt s) - d.f i s (y₀Ext s)‖ ≤ d.L * φ s := by
              simpa [φ, ykExt, y₀Ext, IccExtend_of_mem hT _ hsIcc] using
                hslip hsIcc (ykExt s) (y₀Ext s)
            exact (mul_le_mul (hsu hsIcc) hlip_s (norm_nonneg _)
              (controlBound_nonneg d)).trans_eq (by ring)
          simpa [intervalIntegral.integral_const_mul] using
            intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt
              (((hφ_cont.mono (Icc_subset_Icc_right hr.2)).const_mul
                (controlBound d * d.L)).intervalIntegrable_of_Icc hr.1)
        have hz_le : ‖zMap k rt‖ ≤ ‖zMap k‖ := ContinuousMap.norm_coe_le_norm (zMap k) rt
        have hsum_int_le : ∑ i : Fin m,
            ‖∫ s in (0 : ℝ)..r, (uSeq k).1 s i • (d.f i s (ykExt s) - d.f i s (y₀Ext s))‖ ≤
            ((m : ℝ) * controlBound d * d.L) * ∫ s in (0 : ℝ)..r, φ s := by
          refine (Finset.sum_le_sum fun i _ ↦ hi_bound i).trans_eq ?_
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
        calc ‖yk rt - y₀ rt‖
          _ ≤ ‖(∫ s in (0 : ℝ)..r, (d.f₀ s (ykExt s) - d.f₀ s (y₀Ext s))) +
                (∑ i : Fin m, ∫ s in (0 : ℝ)..r,
                  (uSeq k).1 s i • (d.f i s (ykExt s) - d.f i s (y₀Ext s)))‖ +
                ‖zMap k rt‖ := by rw [hsplit]; exact norm_add_le _ _
          _ ≤ (‖∫ s in (0 : ℝ)..r, (d.f₀ s (ykExt s) - d.f₀ s (y₀Ext s))‖ +
                ∑ i : Fin m, ‖∫ s in (0 : ℝ)..r,
                  (uSeq k).1 s i • (d.f i s (ykExt s) - d.f i s (y₀Ext s))‖) + ‖zMap k‖ :=
              add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))) hz_le
          _ ≤ (d.L * (∫ s in (0 : ℝ)..r, φ s) +
                ((m : ℝ) * controlBound d * d.L) * (∫ s in (0 : ℝ)..r, φ s)) + ‖zMap k‖ :=
              add_le_add (add_le_add h0_int hsum_int_le) le_rfl
          _ = ‖zMap k‖ + C * ∫ s in (0 : ℝ)..r, φ s := by simp [C]; ring
      have hres := integral_gronwall hC hφ_cont hle_φ t.1 t.2
      have hφ_t : φ t.1 = ‖yk t - y₀ t‖ := IccExtend_of_mem hT _ t.2
      rw [hφ_t] at hres
      have hexp : Real.exp (C * t.1) ≤ Real.exp (C * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hC)
      exact hres.trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg (zMap k)))
    have hnorm_tend : Tendsto (fun k ↦ ‖zMap k‖ * Real.exp (C * T)) atTop (𝓝 0) := by
      simpa using hz_tend.mul_const (Real.exp (C * T))
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hnorm_tend
    rw [ContinuousMap.dist_le (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]
    intro t; rw [dist_eq_norm]; exact hgr k t
  · have : IsEmpty (Icc (0 : ℝ) T) := ⟨fun t ↦ hT (t.2.1.trans t.2.2)⟩
    have hsub : ∀ k, affineODEState d (uSeq k) = affineODEState d u₀ := fun k ↦
      ContinuousMap.ext fun t ↦ (IsEmpty.false t).elim
    simp only [hsub]; exact tendsto_const_nhds

end WeakToUniformState

section ObjectiveAndStandingAssumption

/-- The affine ODE optimal control objective functional $\mathcal J : \mathcal U \to \mathbb R$
of Section 6.1 (`\label{costexa1}`):
$\mathcal J(u) = s_T(y_u(T)) + \int_0^T \big[ g_0(t, y_u(t)) + \sum_{i=1}^m g_i(t, y_u(t)) u_i(t)
\big]\,dt$. -/
noncomputable def affineODEObj {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T))) : ℝ :=
  (if hT : 0 ≤ T then d.sT (affineODEState d u ⟨T, right_mem_Icc.mpr hT⟩) else 0) +
    ∫ t in (0 : ℝ)..T,
      (d.g₀ t (if ht : t ∈ Icc (0 : ℝ) T then affineODEState d u ⟨t, ht⟩ else d.y₀) +
        ∑ i : Fin m,
          d.g i t (if ht : t ∈ Icc (0 : ℝ) T then affineODEState d u ⟨t, ht⟩ else d.y₀) *
            (u.1 : ℝ → EuclideanSpace ℝ (Fin m)) t i)

/-- Definitional unfolding of `affineODEObj`. -/
theorem affineODEObj_def {T : ℝ} {m n : ℕ} (d : AffineODEData T m n) :
    affineODEObj d = fun u ↦
      (if hT : 0 ≤ T then d.sT (affineODEState d u ⟨T, right_mem_Icc.mpr hT⟩) else 0) +
        ∫ t in (0 : ℝ)..T,
          (d.g₀ t (if ht : t ∈ Icc (0 : ℝ) T then affineODEState d u ⟨t, ht⟩ else d.y₀) +
            ∑ i : Fin m,
              d.g i t (if ht : t ∈ Icc (0 : ℝ) T then affineODEState d u ⟨t, ht⟩ else d.y₀) *
                (u.1 : ℝ → EuclideanSpace ℝ (Fin m)) t i) := by
  funext u; rw [affineODEObj]

/-- Evaluation formula for `affineODEObj`. -/
@[simp]
theorem affineODEObj_apply {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T))) :
    affineODEObj d u =
      (if hT : 0 ≤ T then d.sT (affineODEState d u ⟨T, right_mem_Icc.mpr hT⟩) else 0) +
        ∫ t in (0 : ℝ)..T,
          (d.g₀ t (if ht : t ∈ Icc (0 : ℝ) T then affineODEState d u ⟨t, ht⟩ else d.y₀) +
            ∑ i : Fin m,
              d.g i t (if ht : t ∈ Icc (0 : ℝ) T then affineODEState d u ⟨t, ht⟩ else d.y₀) *
                (u.1 : ℝ → EuclideanSpace ℝ (Fin m)) t i) := by
  rw [affineODEObj]

/-- Simplified evaluation formula for `affineODEObj` when `0 ≤ T`. -/
theorem affineODEObj_eq_of_nonneg {T : ℝ} {m n : ℕ} (d : AffineODEData T m n) (hT : 0 ≤ T)
    (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T))) :
    affineODEObj d u =
      d.sT (affineODEState d u ⟨T, right_mem_Icc.mpr hT⟩) +
        ∫ t in (0 : ℝ)..T,
          (d.g₀ t (IccExtend hT (affineODEState d u) t) +
            ∑ i : Fin m,
              d.g i t (IccExtend hT (affineODEState d u) t) *
                (u.1 : ℝ → EuclideanSpace ℝ (Fin m)) t i) := by
  rw [affineODEObj_apply, dite_eq_left hT]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hT] at ht; simp [ht, IccExtend_of_mem hT]

private lemma aestronglyMeasurable_g₀_comp {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (hT : 0 ≤ T) (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T))) :
    AEStronglyMeasurable (fun t ↦ d.g₀ t (IccExtend hT (affineODEState d u) t))
      (volume.restrict (Icc (0 : ℝ) T)) :=
  (Continuous.Icc_extend' (affineODEState d u).continuous).aestronglyMeasurable
    |>.apply_of_forall_of_continuousAt d.hg₀_meas (d.hg₀_cont.mono fun _ ht ↦ ht.continuousAt)

private lemma aestronglyMeasurable_g_comp {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (hT : 0 ≤ T) (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T))) (i : Fin m) :
    AEStronglyMeasurable (fun t ↦ d.g i t (IccExtend hT (affineODEState d u) t))
      (volume.restrict (Icc (0 : ℝ) T)) :=
  (Continuous.Icc_extend' (affineODEState d u).continuous).aestronglyMeasurable
    |>.apply_of_forall_of_continuousAt (d.hg_meas i) ((d.hg_cont i).mono fun _ ht ↦ ht.continuousAt)

private lemma norm_IccExtend_state_le {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (hT : 0 ≤ T) (u : feasibleSet d.U (volume.restrict (Icc (0 : ℝ) T))) (t : ℝ) :
    ‖IccExtend hT (affineODEState d u) t‖ ≤
      ‖d.y₀‖ + d.M * (1 + (m : ℝ) * controlBound d) * T :=
  norm_affineODEState_le d hT u _

/-- **Section 6.1 verification of Assumption 1 (`standingass`)**: the affine ODE optimal control
problem on $[0, T]$ ($T > 0$) satisfies `StandingAssumption`. -/
theorem affineODE_standingAssumption {T : ℝ} {m n : ℕ} (d : AffineODEData T m n)
    (hT : 0 < T) :
    StandingAssumption d.U (volume.restrict (Icc (0 : ℝ) T)) (affineODEObj d) := by
  let μ := volume.restrict (Icc (0 : ℝ) T)
  refine ⟨isFiniteMeasure_restrict_Icc T, isAtomless_restrict_Icc T, d.hU_compact, d.hU_convex,
    d.hU_nontrivial, ?_⟩
  rw [isWeakSeqContinuousOn_def]
  intro uSeq u₀ hlim
  have hy_tend := tendsto_affineODEState_of_tendsto_toWeakSpace d uSeq u₀ hlim
  have hy_pt : ∀ t : Icc (0 : ℝ) T,
      Tendsto (fun k ↦ affineODEState d (uSeq k) t) atTop (𝓝 (affineODEState d u₀ t)) := fun t ↦
    ((continuous_eval_const t).tendsto _).comp hy_tend
  have hsT_tend : Tendsto
      (fun k ↦ d.sT (affineODEState d (uSeq k) ⟨T, right_mem_Icc.mpr hT.le⟩))
      atTop (𝓝 (d.sT (affineODEState d u₀ ⟨T, right_mem_Icc.mpr hT.le⟩))) :=
    (d.hsT_cont.tendsto _).comp (hy_pt ⟨T, right_mem_Icc.mpr hT.le⟩)
  set R : ℝ := ‖d.y₀‖ + d.M * (1 + (m : ℝ) * controlBound d) * T
  obtain ⟨C₀, hC₀⟩ := d.hg_bound R
  set C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  have hC : ∀ᵐ t ∂μ, ∀ x, ‖x‖ ≤ R → |d.g₀ t x| ≤ C ∧ ∀ i, |d.g i t x| ≤ C := by
    filter_upwards [hC₀] with t ht x hx
    exact ⟨(ht x hx).1.trans (le_max_left C₀ 0), fun i ↦ (ht x hx).2 i |>.trans (le_max_left C₀ 0)⟩
  have hg₀_tend : Tendsto
      (fun k ↦ ∫ t in (0 : ℝ)..T, d.g₀ t (IccExtend hT.le (affineODEState d (uSeq k)) t))
      atTop (𝓝 (∫ t in (0 : ℝ)..T, d.g₀ t (IccExtend hT.le (affineODEState d u₀) t))) := by
    have hrw : ∀ u : feasibleSet d.U μ,
        (∫ t in (0 : ℝ)..T, d.g₀ t (IccExtend hT.le (affineODEState d u) t)) =
          ∫ t, d.g₀ t (IccExtend hT.le (affineODEState d u) t) ∂μ := fun u ↦ by
      rw [intervalIntegral.integral_of_le hT.le, setIntegral_congr_set Ioc_ae_eq_Icc]
    simp_rw [hrw]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun k ↦ aestronglyMeasurable_g₀_comp d hT.le (uSeq k)) (integrable_const C)
      (fun k ↦ hC.mono fun t ht ↦ (ht _ (norm_IccExtend_state_le d hT.le (uSeq k) t)).1)
      (by
        filter_upwards [d.hg₀_cont, ae_restrict_mem measurableSet_Icc] with t ht_cont ht
        have h1 : Tendsto (fun k ↦ IccExtend hT.le (affineODEState d (uSeq k)) t) atTop
            (𝓝 (IccExtend hT.le (affineODEState d u₀) t)) := by
          simpa [IccExtend_of_mem hT.le _ ht] using hy_pt ⟨t, ht⟩
        exact (ht_cont.tendsto _).comp h1)
  have hgi_tend : ∀ i : Fin m, Tendsto
      (fun k ↦ ∫ t in (0 : ℝ)..T,
        d.g i t (IccExtend hT.le (affineODEState d (uSeq k)) t) * (uSeq k).1 t i)
      atTop
      (𝓝 (∫ t in (0 : ℝ)..T, d.g i t (IccExtend hT.le (affineODEState d u₀) t) * u₀.1 t i)) := by
    intro i
    have hrw : ∀ u : feasibleSet d.U μ,
        (∫ t in (0 : ℝ)..T, d.g i t (IccExtend hT.le (affineODEState d u) t) * u.1 t i) =
          ∫ t, d.g i t (IccExtend hT.le (affineODEState d u) t) * u.1 t i ∂μ := fun u ↦ by
      rw [intervalIntegral.integral_of_le hT.le, setIntegral_congr_set Ioc_ae_eq_Icc]
    simp_rw [hrw]
    let ψ : ℝ → EuclideanSpace ℝ (Fin m) :=
      fun t ↦ d.g i t (IccExtend hT.le (affineODEState d u₀) t) • EuclideanSpace.single i (1 : ℝ)
    have hψ_meas : AEStronglyMeasurable ψ μ :=
      (aestronglyMeasurable_g_comp d hT.le u₀ i).smul aestronglyMeasurable_const
    have hψ_bd : ∀ᵐ t ∂μ, ‖ψ t‖ ≤ C := by
      filter_upwards [hC] with t ht
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by simp
      exact (mul_le_mul ((ht _ (norm_IccExtend_state_le d hT.le u₀ t)).2 i)
        h1 (norm_nonneg _) hC_nonneg).trans_eq (mul_one C)
    have hψ_mem : MemLp ψ ∞ μ := MemLp.of_bound hψ_meas C hψ_bd
    let ξ := hψ_mem.toLp ψ
    have hpair : ∀ u : feasibleSet d.U μ,
        dualityPairing ξ u.1 =
          ∫ t, d.g i t (IccExtend hT.le (affineODEState d u₀) t) * u.1 t i ∂μ := fun u ↦ by
      rw [dualityPairing_def]
      refine integral_congr_ae (hψ_mem.coeFn_toLp.mono fun t ht ↦ ?_)
      dsimp only [ξ]; rw [ht]; simp [ψ, real_inner_smul_left, EuclideanSpace.inner_single_left]
    have hdiff_bd : ∀ k, ∀ᵐ t ∂μ,
        ‖(d.g i t (IccExtend hT.le (affineODEState d (uSeq k)) t) -
          d.g i t (IccExtend hT.le (affineODEState d u₀) t)) * (uSeq k).1 t i‖ ≤
          2 * C * controlBound d := fun k ↦ by
      filter_upwards [hC, ae_abs_coord_le_controlBound d (uSeq k) i] with t ht htu
      rw [Real.norm_eq_abs, abs_mul]
      have h := abs_sub_le (d.g i t (IccExtend hT.le (affineODEState d (uSeq k)) t)) 0
        (d.g i t (IccExtend hT.le (affineODEState d u₀) t))
      simp only [sub_zero, zero_sub, abs_neg] at h
      exact mul_le_mul (by linarith [(ht _ (norm_IccExtend_state_le d hT.le (uSeq k) t)).2 i,
        (ht _ (norm_IccExtend_state_le d hT.le u₀ t)).2 i]) htu (abs_nonneg _) (by positivity)
    have hterm1 : Tendsto
        (fun k ↦ ∫ t, (d.g i t (IccExtend hT.le (affineODEState d (uSeq k)) t) -
          d.g i t (IccExtend hT.le (affineODEState d u₀) t)) * (uSeq k).1 t i ∂μ)
        atTop (𝓝 0) := by
      have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * C * controlBound d)
        (fun k ↦ ((aestronglyMeasurable_g_comp d hT.le (uSeq k) i).sub
          (aestronglyMeasurable_g_comp d hT.le u₀ i)).mul (aestronglyMeasurable_u_coord (uSeq k) i))
        (integrable_const _)
        (fun k ↦ (hdiff_bd k).mono fun t ht ↦ by simpa only [Pi.mul_apply, Pi.sub_apply] using ht)
        (by
          have hbdd_all : ∀ᵐ t ∂μ, ∀ k, |(uSeq k).1 t i| ≤ controlBound d :=
            ae_all_iff.mpr fun k ↦ ae_abs_coord_le_controlBound d (uSeq k) i
          filter_upwards [d.hg_cont i, hbdd_all, ae_restrict_mem measurableSet_Icc]
            with t ht_cont htu ht
          have h1 : Tendsto (fun k ↦ IccExtend hT.le (affineODEState d (uSeq k)) t) atTop
              (𝓝 (IccExtend hT.le (affineODEState d u₀) t)) := by
            simpa [IccExtend_of_mem hT.le _ ht] using hy_pt ⟨t, ht⟩
          have hdiff : Tendsto
              (fun k ↦ d.g i t (IccExtend hT.le (affineODEState d (uSeq k)) t) -
                d.g i t (IccExtend hT.le (affineODEState d u₀) t)) atTop (𝓝 0) := by
            simpa [sub_self] using ((ht_cont.tendsto _).comp h1).sub
              (tendsto_const_nhds (x := d.g i t (IccExtend hT.le (affineODEState d u₀) t)))
          refine squeeze_zero_norm (fun k ↦ ?_)
            (by simpa using hdiff.abs.mul_const (controlBound d))
          simp only [Pi.mul_apply, Pi.sub_apply, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (htu k) (abs_nonneg _))
      simpa using hdom
    have hsum_tend := hterm1.add (tendsto_dualityPairing_of_tendsto_toWeakSpace ξ hlim)
    rw [zero_add, hpair u₀] at hsum_tend
    refine hsum_tend.congr fun k ↦ ?_
    rw [hpair (uSeq k)]
    have hi_int1 : Integrable (fun t ↦
        (d.g i t (IccExtend hT.le (affineODEState d (uSeq k)) t) -
          d.g i t (IccExtend hT.le (affineODEState d u₀) t)) * (uSeq k).1 t i) μ :=
      (integrable_const (2 * C * controlBound d)).mono'
        (((aestronglyMeasurable_g_comp d hT.le (uSeq k) i).sub
          (aestronglyMeasurable_g_comp d hT.le u₀ i)).mul (aestronglyMeasurable_u_coord (uSeq k) i))
        (hdiff_bd k)
    have hi_int2 : Integrable (fun t ↦
        d.g i t (IccExtend hT.le (affineODEState d u₀) t) * (uSeq k).1 t i) μ := by
      refine (integrable_const (C * controlBound d)).mono'
        ((aestronglyMeasurable_g_comp d hT.le u₀ i).mul
          (aestronglyMeasurable_u_coord (uSeq k) i)) ?_
      filter_upwards [hC, ae_abs_coord_le_controlBound d (uSeq k) i] with t ht htu
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((ht _ (norm_IccExtend_state_le d hT.le u₀ t)).2 i) htu (abs_nonneg _)
        hC_nonneg
    rw [← integral_add hi_int1 hi_int2]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
  have hint_eq : ∀ u : feasibleSet d.U μ,
      (∫ t in (0 : ℝ)..T, (d.g₀ t (IccExtend hT.le (affineODEState d u) t) +
        ∑ i : Fin m, d.g i t (IccExtend hT.le (affineODEState d u) t) * u.1 t i)) =
      (∫ t in (0 : ℝ)..T, d.g₀ t (IccExtend hT.le (affineODEState d u) t)) +
        ∑ i : Fin m, ∫ t in (0 : ℝ)..T,
          d.g i t (IccExtend hT.le (affineODEState d u) t) * u.1 t i := fun u ↦ by
    have hg0_int : IntervalIntegrable
        (fun t ↦ d.g₀ t (IccExtend hT.le (affineODEState d u) t)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr <|
        (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne)).mono'
          (aestronglyMeasurable_g₀_comp d hT.le u)
          (hC.mono fun t ht ↦ (ht _ (norm_IccExtend_state_le d hT.le u t)).1)
    have hgi_int : ∀ i : Fin m, IntervalIntegrable
        (fun t ↦ d.g i t (IccExtend hT.le (affineODEState d u) t) * u.1 t i) volume 0 T := by
      intro i
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr <|
        (integrableOn_const (C := C * controlBound d) (hs := measure_Icc_lt_top.ne)).mono'
          ((aestronglyMeasurable_g_comp d hT.le u i).mul (aestronglyMeasurable_u_coord u i)) ?_
      filter_upwards [hC, ae_abs_coord_le_controlBound d u i] with t ht htu
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((ht _ (norm_IccExtend_state_le d hT.le u t)).2 i) htu (abs_nonneg _)
        hC_nonneg
    rw [intervalIntegral.integral_add hg0_int
        (intervalIntegrable_finset_sum_fun fun i _ ↦ hgi_int i),
      intervalIntegral_finset_sum fun i _ ↦ hgi_int i]
  have hobj_tend := hsT_tend.add
    (hg₀_tend.add (tendsto_finset_sum Finset.univ fun i _ ↦ hgi_tend i))
  have hobj₀ : affineODEObj d u₀ =
      d.sT (affineODEState d u₀ ⟨T, right_mem_Icc.mpr hT.le⟩) +
        ((∫ t in (0 : ℝ)..T, d.g₀ t (IccExtend hT.le (affineODEState d u₀) t)) +
          ∑ i : Fin m, ∫ t in (0 : ℝ)..T,
            d.g i t (IccExtend hT.le (affineODEState d u₀) t) * u₀.1 t i) := by
    rw [affineODEObj_eq_of_nonneg d hT.le u₀, hint_eq u₀]
  rw [← hobj₀] at hobj_tend
  refine hobj_tend.congr fun k ↦ ?_
  rw [affineODEObj_eq_of_nonneg d hT.le (uSeq k), hint_eq (uSeq k)]

end ObjectiveAndStandingAssumption

section ConcreteWitness

/-- Underlying measure $\lambda|_{[0, 1]}$ for the concrete 1D affine ODE witness. -/
noncomputable def odeWitnessMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- Definitional unfolding of `odeWitnessMeasure`. -/
theorem odeWitnessMeasure_def : odeWitnessMeasure = volume.restrict (Icc (0 : ℝ) 1) := by
  rw [odeWitnessMeasure]

private lemma isFiniteMeasure_odeWitnessMeasure : IsFiniteMeasure odeWitnessMeasure :=
  isFiniteMeasure_restrict_Icc 1

/-- Control constraint set $U = \{v \in \mathbb R^1 : v_0 \in [-1, 1]\}$ for the concrete witness.
-/
def odeWitnessU : Set (EuclideanSpace ℝ (Fin 1)) := {v | v 0 ∈ Icc (-1 : ℝ) 1}

/-- Membership characterization for `odeWitnessU`. -/
@[simp]
theorem mem_odeWitnessU_iff {v : EuclideanSpace ℝ (Fin 1)} :
    v ∈ odeWitnessU ↔ v 0 ∈ Icc (-1 : ℝ) 1 := by
  rw [odeWitnessU]; rfl

/-- Compactness of `odeWitnessU`. -/
theorem odeWitnessCompact : IsCompact odeWitnessU := by
  let e : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm
  have he : e '' Icc (-1 : ℝ) 1 = odeWitnessU := by
    ext v
    simp only [mem_image, mem_Icc, mem_odeWitnessU_iff, e, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.coe_funUnique_symm]
    constructor
    · rintro ⟨r, hr, rfl⟩; simpa using hr
    · intro hv; refine ⟨v 0, hv, ?_⟩; ext i; fin_cases i; simp
  rw [← he]
  exact isCompact_Icc.image e.continuous

/-- Convexity of `odeWitnessU`. -/
theorem odeWitnessConvex : Convex ℝ odeWitnessU := by
  intro u hu v hv a b ha hb hab
  rw [mem_odeWitnessU_iff] at hu hv ⊢
  exact convex_Icc (-1 : ℝ) 1 hu hv ha hb hab

/-- Non-triviality of `odeWitnessU`. -/
theorem odeWitnessNontrivial : Nontrivial odeWitnessU := by
  refine ⟨⟨⟨EuclideanSpace.single 0 (-1 : ℝ), by simp [mem_odeWitnessU_iff]⟩,
    ⟨EuclideanSpace.single 0 (1 : ℝ), by simp [mem_odeWitnessU_iff]⟩, ?_⟩⟩
  intro h
  have h0 := congrArg (fun x : odeWitnessU ↦ x.1 0) h
  norm_num at h0

/-- Concrete `AffineODEData 1 1 1` instance for $\dot y_u = u$, $y_u(0) = 0$,
$\mathcal J(u) = \frac{1}{2}(y_u(1) - 2)^2$. -/
noncomputable def odeWitnessData : AffineODEData 1 1 1 where
  U := odeWitnessU
  hU_compact := odeWitnessCompact
  hU_convex := odeWitnessConvex
  hU_nontrivial := odeWitnessNontrivial
  y₀ := 0
  f₀ := fun _ _ ↦ 0
  f := fun _ _ _ ↦ EuclideanSpace.single 0 (1 : ℝ)
  M := 1
  hM_nonneg := zero_le_one
  L := 0
  hL_nonneg := le_rfl
  hf₀_meas := fun _ ↦ aestronglyMeasurable_const
  hf_meas := fun _ _ ↦ aestronglyMeasurable_const
  hf₀_bound := Eventually.of_forall fun _ _ ↦ by simp
  hf_bound := fun _ ↦ Eventually.of_forall fun _ _ ↦ by simp
  hf₀_lip := Eventually.of_forall fun _ _ _ ↦ by simp
  hf_lip := fun _ ↦ Eventually.of_forall fun _ _ _ ↦ by simp
  g₀ := fun _ _ ↦ 0
  g := fun _ _ _ ↦ 0
  hg₀_meas := fun _ ↦ aestronglyMeasurable_const
  hg_meas := fun _ _ ↦ aestronglyMeasurable_const
  hg₀_cont := Eventually.of_forall fun _ ↦ continuous_const
  hg_cont := fun _ ↦ Eventually.of_forall fun _ ↦ continuous_const
  hg_bound := fun _ ↦ ⟨0, Eventually.of_forall fun _ _ _ ↦ by simp⟩
  sT := fun x ↦ (1 / 2 : ℝ) * (x 0 - 2) ^ 2
  hsT_cont :=
    (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.sub continuous_const).pow 2).const_mul _

/-- Objective functional $\mathcal J(u) = \frac{1}{2}(y_u(1) - 2)^2$ for the concrete witness. -/
noncomputable def odeWitnessJ (u : feasibleSet odeWitnessU odeWitnessMeasure) : ℝ :=
  affineODEObj odeWitnessData u

private lemma integrable_coord0 {μ : Measure ℝ} (v : Lp (EuclideanSpace ℝ (Fin 1)) 1 μ) :
    Integrable (fun s ↦ (v : ℝ → EuclideanSpace ℝ (Fin 1)) s 0) μ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp (L1.integrable_coeFn v)).congr
    (Eventually.of_forall fun _ ↦ rfl)

private noncomputable def witnessIntegral
    (u : feasibleSet odeWitnessU odeWitnessMeasure) : ℝ :=
  ∫ s in (0 : ℝ)..1, (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) s 0

private lemma witnessIntegral_eq_setIntegral
    (u : feasibleSet odeWitnessU odeWitnessMeasure) :
    witnessIntegral u =
      ∫ s, (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) s 0 ∂odeWitnessMeasure := by
  rw [witnessIntegral, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioc_ae_eq_Icc]
  rfl

private lemma odeWitnessJ_eq_aux (u : feasibleSet odeWitnessU odeWitnessMeasure) :
    odeWitnessJ u = (1 / 2 : ℝ) * (witnessIntegral u - 2) ^ 2 := by
  let u' : feasibleSet odeWitnessData.U (volume.restrict (Icc (0 : ℝ) 1)) := u
  have hobj : odeWitnessJ u = affineODEObj odeWitnessData u' := rfl
  rw [hobj, affineODEObj_eq_of_nonneg odeWitnessData zero_le_one u']
  have hzero_int : (∫ t in (0 : ℝ)..1,
      (odeWitnessData.g₀ t (IccExtend zero_le_one (affineODEState odeWitnessData u') t) +
        ∑ i : Fin 1,
          odeWitnessData.g i t (IccExtend zero_le_one (affineODEState odeWitnessData u') t) *
            u'.1 t i)) = 0 := by simp [odeWitnessData]
  have hstate : affineODEState odeWitnessData u' ⟨1, right_mem_Icc.mpr zero_le_one⟩ 0 =
      witnessIntegral u := by
    have heq := affineODEState_eq odeWitnessData u' ⟨1, right_mem_Icc.mpr zero_le_one⟩
    have hsimp : (∫ s in (0 : ℝ)..1,
        (odeWitnessData.f₀ s
            (if hs : s ∈ Icc 0 1 then affineODEState odeWitnessData u' ⟨s, hs⟩
              else odeWitnessData.y₀) +
          ∑ i : Fin 1, u'.1 s i • odeWitnessData.f i s
            (if hs : s ∈ Icc 0 1 then affineODEState odeWitnessData u' ⟨s, hs⟩
              else odeWitnessData.y₀))) =
        ∫ s in (0 : ℝ)..1, u'.1 s 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
      intervalIntegral.integral_congr fun s _ ↦ by simp [odeWitnessData]
    have hu_int : IntervalIntegrable
        (fun s ↦ u'.1 s 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        ((integrable_coord0 u'.1).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).intervalIntegral_comp_comm
      (a := 0) (b := 1) (μ := volume) hu_int
    have h0 : affineODEState odeWitnessData u' ⟨1, right_mem_Icc.mpr zero_le_one⟩ 0 =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
          (affineODEState odeWitnessData u' ⟨1, right_mem_Icc.mpr zero_le_one⟩) := rfl
    rw [h0, heq]
    change (EuclideanSpace.proj (𝕜 := ℝ) 0) (0 + ∫ s in (0 : ℝ)..1, _) = _
    rw [zero_add, hsimp, ← hproj, witnessIntegral]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp [u']; rfl
  rw [hzero_int, add_zero]
  change (1 / 2 : ℝ) *
      (affineODEState odeWitnessData u' ⟨1, right_mem_Icc.mpr zero_le_one⟩ 0 - 2) ^ 2 = _
  rw [hstate]

/-- Explicit integral evaluation of `odeWitnessJ`:
$\mathcal J(u) = \frac{1}{2}\big(\int_0^1 u(s)_0\,ds - 2\big)^2$. -/
theorem odeWitnessJ_eq (u : feasibleSet odeWitnessU odeWitnessMeasure) :
    odeWitnessJ u =
      (1 / 2 : ℝ) * ((∫ s in (0 : ℝ)..1, (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) s 0) - 2) ^ 2 :=
  odeWitnessJ_eq_aux u

private noncomputable def witnessConstOneInf :
    Lp (EuclideanSpace ℝ (Fin 1)) ∞ odeWitnessMeasure :=
  have : IsFiniteMeasure odeWitnessMeasure := isFiniteMeasure_odeWitnessMeasure
  (memLp_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).toLp _

private lemma witnessConstOneInf_coeFn_ae :
    (witnessConstOneInf : ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[odeWitnessMeasure]
      fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  have : IsFiniteMeasure odeWitnessMeasure := isFiniteMeasure_odeWitnessMeasure
  (memLp_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).coeFn_toLp

/-- Switching mapping $\mathcal Q(u) := (y_u(1) - 2) \cdot \mathbf 1_{[0, 1]} \in L^\infty$
for the concrete witness. -/
noncomputable def odeWitnessQ (u : feasibleSet odeWitnessU odeWitnessMeasure) :
    Lp (EuclideanSpace ℝ (Fin 1)) ∞ odeWitnessMeasure :=
  (witnessIntegral u - 2) • witnessConstOneInf

private lemma dualityPairing_witnessConstOneInf
    (v : Lp (EuclideanSpace ℝ (Fin 1)) 1 odeWitnessMeasure) :
    dualityPairing witnessConstOneInf v =
      ∫ s, (v : ℝ → EuclideanSpace ℝ (Fin 1)) s 0 ∂odeWitnessMeasure := by
  rw [dualityPairing_def]
  refine integral_congr_ae ?_
  filter_upwards [witnessConstOneInf_coeFn_ae] with s hs
  rw [hs]; simp [EuclideanSpace.inner_single_left]

private lemma dualityPairing_smul_witnessConstOneInf (c : ℝ)
    (v : Lp (EuclideanSpace ℝ (Fin 1)) 1 odeWitnessMeasure) :
    dualityPairing (c • witnessConstOneInf) v =
      c * ∫ s, (v : ℝ → EuclideanSpace ℝ (Fin 1)) s 0 ∂odeWitnessMeasure := by
  rw [dualityPairing_smul_left, dualityPairing_witnessConstOneInf]

/-- Explicit duality evaluation of the switching mapping `odeWitnessQ`. -/
theorem odeWitnessQ_duality (u : feasibleSet odeWitnessU odeWitnessMeasure)
    (v : Lp (EuclideanSpace ℝ (Fin 1)) 1 odeWitnessMeasure) :
    dualityPairing (odeWitnessQ u) v =
      ((∫ s in (0 : ℝ)..1, (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) s 0) - 2) *
        ∫ s, (v : ℝ → EuclideanSpace ℝ (Fin 1)) s 0 ∂odeWitnessMeasure := by
  rw [odeWitnessQ, dualityPairing_smul_witnessConstOneInf, witnessIntegral]

/-- Optimal bang-bang control $u^* \equiv 1$ on $[0, 1]$ for the concrete witness. -/
noncomputable def odeWitnessUStar : feasibleSet odeWitnessU odeWitnessMeasure :=
  have : IsFiniteMeasure odeWitnessMeasure := isFiniteMeasure_odeWitnessMeasure
  ⟨(memLp_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).toLp _, by
    rw [mem_feasibleSet_iff]
    filter_upwards [(memLp_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).coeFn_toLp]
      with s hs
    rw [hs, mem_odeWitnessU_iff]; simp⟩

private lemma odeWitnessUStar_coeFn_ae :
    (odeWitnessUStar.1 : ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[odeWitnessMeasure]
      fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  have : IsFiniteMeasure odeWitnessMeasure := isFiniteMeasure_odeWitnessMeasure
  (memLp_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).coeFn_toLp

/-- Joint non-vacuity check 1: the concrete witness satisfies `StandingAssumption`. -/
theorem odeWitness_standingAssumption :
    StandingAssumption odeWitnessU odeWitnessMeasure odeWitnessJ := by
  change StandingAssumption odeWitnessData.U (volume.restrict (Icc 0 1))
    (affineODEObj odeWitnessData)
  exact affineODE_standingAssumption odeWitnessData zero_lt_one

/-- Joint non-vacuity check 2: the concrete witness satisfies `SwitchingAssumption`. -/
theorem odeWitness_switchingAssumption :
    SwitchingAssumption odeWitnessConvex odeWitnessJ odeWitnessQ := by
  refine ⟨fun u v huv ↦ ?_, fun uSeq u₀ hlim ↦ ?_⟩
  · have hI_add : ∀ t : ℝ, (ht : t ∈ Icc (0 : ℝ) 1) →
        witnessIntegral ⟨u.1 + t • v, add_smul_mem_feasibleSet odeWitnessConvex huv ht.1 ht.2⟩ =
          witnessIntegral u +
            t * ∫ s, (v : ℝ → EuclideanSpace ℝ (Fin 1)) s 0 ∂odeWitnessMeasure := by
      intro t _
      have hcoe : ((u.1 + t • v : Lp (EuclideanSpace ℝ (Fin 1)) 1 odeWitnessMeasure) :
          ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[odeWitnessMeasure]
          fun s ↦ (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) s +
            t • (v : ℝ → EuclideanSpace ℝ (Fin 1)) s := by
        filter_upwards [Lp.coeFn_add u.1 (t • v), Lp.coeFn_smul t v] with s h1 h2
        rw [h1, Pi.add_apply, h2, Pi.smul_apply]
      rw [witnessIntegral_eq_setIntegral, witnessIntegral_eq_setIntegral]
      have hcongr : (∫ s, ((u.1 + t • v : Lp _ 1 odeWitnessMeasure) :
            ℝ → EuclideanSpace ℝ (Fin 1)) s 0 ∂odeWitnessMeasure) =
          ∫ s, ((u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) s 0 +
            t * (v : ℝ → EuclideanSpace ℝ (Fin 1)) s 0) ∂odeWitnessMeasure :=
        integral_congr_ae (hcoe.mono fun s hs ↦ by
          have hs0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hs
          simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hs0)
      rw [hcongr, integral_add (integrable_coord0 u.1) ((integrable_coord0 v).const_mul t),
        integral_const_mul]
    let Iv : ℝ := ∫ s, (v : ℝ → EuclideanSpace ℝ (Fin 1)) s 0 ∂odeWitnessMeasure
    have hduality : dualityPairing (odeWitnessQ u) v = (witnessIntegral u - 2) * Iv := by
      rw [odeWitnessQ, dualityPairing_smul_witnessConstOneInf]
    have hlim_poly : Tendsto (fun t : ℝ ↦ (witnessIntegral u - 2) * Iv + (1 / 2 : ℝ) * t * Iv ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (dualityPairing (odeWitnessQ u) v)) := by
      rw [hduality]
      have h0 : Continuous fun t : ℝ ↦ (witnessIntegral u - 2) * Iv + (1 / 2 : ℝ) * t * Iv ^ 2 := by
        fun_prop
      simpa using (h0.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hlim_poly.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    rw [dite_eq_left ht_Icc, odeWitnessJ_eq_aux, odeWitnessJ_eq_aux, hI_add t ht_Icc]
    have ht0 : t ≠ 0 := ht.1.ne'
    field_simp [ht0]; ring
  · have hI_tend : Tendsto (fun k ↦ witnessIntegral (uSeq k)) atTop (𝓝 (witnessIntegral u₀)) := by
      simpa [dualityPairing_witnessConstOneInf, ← witnessIntegral_eq_setIntegral] using
        tendsto_dualityPairing_of_tendsto_toWeakSpace witnessConstOneInf hlim
    simp only [odeWitnessQ]
    exact (hI_tend.sub_const 2).smul tendsto_const_nhds

/-- Joint non-vacuity check 3: `odeWitnessUStar` is bang-bang. -/
theorem odeWitness_isBangBang :
    IsBangBang odeWitnessU odeWitnessMeasure odeWitnessUStar.1 := by
  have hext : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ Set.extremePoints ℝ odeWitnessU := by
    refine ⟨by simp [mem_odeWitnessU_iff], fun x hx y hy hmem ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hmem
    have h0 : a * x 0 + b * y 0 = 1 := by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hcomb
    rw [mem_odeWitnessU_iff, mem_Icc] at hx hy
    have hx1 : x 0 = 1 := by nlinarith [hx.2, hy.2]
    ext i; fin_cases i; simp [hx1]
  rw [isBangBang_iff]
  filter_upwards [odeWitnessUStar_coeFn_ae] with s hs
  rw [hs]; exact hext

private lemma odeWitnessMeasure_univ : odeWitnessMeasure univ = 1 := by
  simp [odeWitnessMeasure_def, Real.volume_Icc]

private lemma odeWitness_norm_sub_eq (u : feasibleSet odeWitnessU odeWitnessMeasure) :
    ‖u.1 - odeWitnessUStar.1‖ = 1 - witnessIntegral u := by
  have hcoe : (fun s ↦ ‖((u.1 - odeWitnessUStar.1 :
      Lp (EuclideanSpace ℝ (Fin 1)) 1 odeWitnessMeasure) :
        ℝ → EuclideanSpace ℝ (Fin 1)) s‖) =ᵐ[odeWitnessMeasure]
      fun s ↦ 1 - (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) s 0 := by
    filter_upwards [Lp.coeFn_sub u.1 odeWitnessUStar.1, odeWitnessUStar_coeFn_ae, u.2]
      with s hsub hstar hu
    have h1 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v ↦ by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    have hsingle : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by
      simp [EuclideanSpace.single]
    rw [hsub, Pi.sub_apply, hstar, h1, PiLp.sub_apply, hsingle]
    rw [mem_odeWitnessU_iff, mem_Icc] at hu
    rw [abs_of_nonpos (sub_nonpos.mpr hu.2), neg_sub]
  have : IsFiniteMeasure odeWitnessMeasure := isFiniteMeasure_odeWitnessMeasure
  rw [L1.norm_eq_integral_norm, integral_congr_ae hcoe,
    integral_sub (integrable_const 1) (integrable_coord0 u.1), integral_const, smul_eq_mul,
    Measure.real_def, odeWitnessMeasure_univ, ENNReal.toReal_one, one_mul,
    witnessIntegral_eq_setIntegral]

private lemma witnessIntegral_odeWitnessUStar : witnessIntegral odeWitnessUStar = 1 := by
  have h0 := odeWitness_norm_sub_eq odeWitnessUStar
  simp only [sub_self, norm_zero] at h0
  linarith

/-- Joint non-vacuity check 4: `odeWitnessUStar` is the unique strict global minimizer of
`odeWitnessJ`. -/
theorem odeWitness_isStrictGlobalMinimizer :
    IsStrictGlobalMinimizer odeWitnessJ odeWitnessUStar := by
  rw [isStrictGlobalMinimizer_iff]
  intro u hu
  have hd_pos : 0 < ‖u.1 - odeWitnessUStar.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    intro heq; exact hu (Subtype.ext heq)))
  have hd_eq := odeWitness_norm_sub_eq u
  rw [odeWitnessJ_eq_aux, odeWitnessJ_eq_aux, witnessIntegral_odeWitnessUStar]
  nlinarith

/-- Joint non-vacuity check 5: `odeWitnessQ` is strongly subregular at `odeWitnessUStar`. -/
theorem odeWitness_isStronglySubregular :
    IsStronglySubregular odeWitnessQ odeWitnessUStar := by
  refine ⟨?_, 1, zero_lt_one, fun ε hε ↦ ⟨1, zero_lt_one, fun u ξ _ hξ_mem hξ_lt ↦ ?_⟩⟩
  · change (0 : Lp (EuclideanSpace ℝ (Fin 1)) ∞ odeWitnessMeasure) ∈
      optimalityMap odeWitnessQ odeWitnessUStar
    rw [mem_optimalityMap_iff]
    refine ⟨witnessConstOneInf, ?_, ?_⟩
    · rw [mem_normalConeFeasible_iff]
      refine ⟨odeWitnessUStar.2, fun w hw ↦ ?_⟩
      have hcoe : (fun s ↦ ⟪(witnessConstOneInf : ℝ → EuclideanSpace ℝ (Fin 1)) s,
          ((w - odeWitnessUStar.1 : Lp _ 1 odeWitnessMeasure) :
            ℝ → EuclideanSpace ℝ (Fin 1)) s⟫_ℝ) =ᵐ[odeWitnessMeasure]
          fun s ↦ (w : ℝ → EuclideanSpace ℝ (Fin 1)) s 0 - 1 := by
        filter_upwards [witnessConstOneInf_coeFn_ae, Lp.coeFn_sub w odeWitnessUStar.1,
          odeWitnessUStar_coeFn_ae] with s hs1 hsub hstar
        rw [hs1, hsub, Pi.sub_apply, hstar]; simp [EuclideanSpace.inner_single_left]
      rw [dualityPairing_def, integral_congr_ae hcoe]
      exact integral_nonpos_of_ae
        ((mem_feasibleSet_iff.mp hw).mono fun _ hs ↦
          sub_nonpos.mpr (mem_Icc.mp (mem_odeWitnessU_iff.mp hs)).2)
    · rw [odeWitnessQ, witnessIntegral_odeWitnessUStar]; norm_num
  · rw [mem_optimalityMap_iff] at hξ_mem
    obtain ⟨η, hη, rfl⟩ := hξ_mem
    rw [mem_normalConeFeasible_iff] at hη
    have hη_ge : 0 ≤ dualityPairing η (u.1 - odeWitnessUStar.1) := by
      have hneg : u.1 - odeWitnessUStar.1 = -(odeWitnessUStar.1 - u.1) := (neg_sub _ _).symm
      rw [hneg, ← neg_one_smul ℝ (odeWitnessUStar.1 - u.1), dualityPairing_smul_right]
      linarith [hη.2 odeWitnessUStar.1 odeWitnessUStar.2]
    have hQu : dualityPairing (odeWitnessQ u) (u.1 - odeWitnessUStar.1) =
        (1 + ‖u.1 - odeWitnessUStar.1‖) * ‖u.1 - odeWitnessUStar.1‖ := by
      have hcoe : ((u.1 - odeWitnessUStar.1 : Lp _ 1 odeWitnessMeasure) :
            ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[odeWitnessMeasure]
          fun s ↦ (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) s -
            EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        filter_upwards [Lp.coeFn_sub u.1 odeWitnessUStar.1, odeWitnessUStar_coeFn_ae]
          with s hsub hstar
        rw [hsub, Pi.sub_apply, hstar]
      have : IsFiniteMeasure odeWitnessMeasure := isFiniteMeasure_odeWitnessMeasure
      have hcongr : (∫ s, ((u.1 - odeWitnessUStar.1 : Lp _ 1 odeWitnessMeasure) :
            ℝ → EuclideanSpace ℝ (Fin 1)) s 0 ∂odeWitnessMeasure) =
          ∫ s, ((u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) s 0 - 1) ∂odeWitnessMeasure :=
        integral_congr_ae (hcoe.mono fun s hs ↦ by
          have hs0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hs
          simpa [PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply] using hs0)
      rw [odeWitnessQ, dualityPairing_smul_witnessConstOneInf, hcongr,
        integral_sub (integrable_coord0 u.1) (integrable_const 1), integral_const, smul_eq_mul,
        Measure.real_def, odeWitnessMeasure_univ, ENNReal.toReal_one, one_mul,
        ← witnessIntegral_eq_setIntegral, odeWitness_norm_sub_eq u]
      ring
    have hmain : (1 + ‖u.1 - odeWitnessUStar.1‖) * ‖u.1 - odeWitnessUStar.1‖ ≤
        ‖odeWitnessQ u + η‖ * ‖u.1 - odeWitnessUStar.1‖ := calc
      (1 + ‖u.1 - odeWitnessUStar.1‖) * ‖u.1 - odeWitnessUStar.1‖
        = dualityPairing (odeWitnessQ u) (u.1 - odeWitnessUStar.1) := hQu.symm
      _ ≤ dualityPairing (odeWitnessQ u) (u.1 - odeWitnessUStar.1) +
            dualityPairing η (u.1 - odeWitnessUStar.1) := le_add_of_nonneg_right hη_ge
      _ = dualityPairing (odeWitnessQ u + η) (u.1 - odeWitnessUStar.1) :=
          (dualityPairing_add_left _ _ _).symm
      _ ≤ |dualityPairing (odeWitnessQ u + η) (u.1 - odeWitnessUStar.1)| := le_abs_self _
      _ ≤ ‖odeWitnessQ u + η‖ * ‖u.1 - odeWitnessUStar.1‖ := abs_dualityPairing_le _ _
    have hd_zero : ‖u.1 - odeWitnessUStar.1‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖u.1 - odeWitnessUStar.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      nlinarith
    simpa [hd_zero] using hε

end ConcreteWitness

end Papers.arxiv_2307_05418
