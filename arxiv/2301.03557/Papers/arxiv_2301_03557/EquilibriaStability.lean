module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhangi Dwivedi, Nitu Kumari, Ranjit
   Kumar Upadhyay, "Chaos synchronization: Using prey abundance to synchronize two chaotic GLV
   models", arXiv:2301.03557 (v1), https://arxiv.org/abs/2301.03557. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.ODE.Basic
public import Papers.arxiv_2301_03557.Defs
public import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
public import TauCeti.Analysis.ODE.LyapunovPerron.VectorField

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.ODE.Transform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Equilibria Classification and Local Stability of the 3D GLV Model

This module formalizes Section 3.6 of Dwivedi, Kumari, and Upadhyay (`arXiv:2301.03557v1`):
the complete classification of equilibrium points of the three-dimensional linear-response
generalized Lotka–Volterra (GLV) system, ecological feasibility in the nonnegative octant, the
stable/unstable manifold theorem for hyperbolic equilibria, and local stability/instability
analyses of the three feasible equilibria $X_0^*$, $X_1^*$, and $X_2^*$.

## Main declarations

* `Papers.arxiv_2301_03557.glvField_eqX0`, `glvField_eqX1`, `glvField_eqX2`, `glvField_eqX3`,
  `glvField_eqX4`, `glvField_eq_zero_iff`: complete classification of all five equilibria for
  $p, q, r > 0$ with $p \neq q$.
* `Papers.arxiv_2301_03557.eqX0_mem_nonnegOctant`, `eqX1_mem_nonnegOctant`,
  `eqX2_mem_nonnegOctant`, `eqX3_notMem_nonnegOctant`, `eqX4_notMem_nonnegOctant`: ecological
  feasibility classification.
* `Papers.arxiv_2301_03557.exists_localStable_unstable_manifolds_of_hyperbolic`: local stable
  and unstable manifold theorem for $\dot{x} = Ax + f(x)$ at a hyperbolic equilibrium.
* `Papers.arxiv_2301_03557.glvOriginLinear`, `glvOriginRemainder`,
  `glvOrigin_saddle_manifolds`, `lyapunov_unstable_eqX0`: Case (I), proving $X_0^*$ is a
  hyperbolic saddle with 2D stable manifold, 1D unstable manifold, and Lyapunov instability.
* `Papers.arxiv_2301_03557.glvJacobian_eqX1`, `charpoly_glvJacobian_eqX1_bench`,
  `eigenvalues_glvJacobian_eqX1_bench`, `not_isHurwitzStable_glvJacobian_eqX1`,
  `lyapunov_unstable_eqX1`: Case (II), proving $X_1^*$ is linearly and nonlinearly unstable.
* `Papers.arxiv_2301_03557.glvJacobian_eqX2`, `charpoly_glvJacobian_eqX2`,
  `isHurwitzStable_glvJacobian_eqX2_iff`, `exists_ball_localExpDecay_eqX2_of_lt`,
  `erratum_eqX2_bench_unstable`: Case (III), establishing the exact Hurwitz threshold $q < p$,
  local exponential asymptotic stability for $0 < q < p$, and the benchmark instability
  counterexample at $(p, q, r) = (2.9851, 3, 2)$.

## Source correspondence

- `Manuscript_JDSGT.tex` (`arXiv:2301.03557v1`), Section
  `\label{sec3.6}` (L406–553):
  - Eqs. (27)–(29) (L407–446): `glvField_eq_zero_iff` and feasibility lemmas.
  - Case (I) & Theorem `\label{thm}` (L449–497):
    `exists_localStable_unstable_manifolds_of_hyperbolic`, `glvOrigin_saddle_manifolds`,
    `lyapunov_unstable_eqX0`.
  - Case (II) (Eqs. (31)–(34), L498–524): `glvJacobian_eqX1`, `charpoly_glvJacobian_eqX1_bench`,
    `eigenvalues_glvJacobian_eqX1_bench`, `not_isHurwitzStable_glvJacobian_eqX1`,
    `lyapunov_unstable_eqX1`.
  - Case (III) (Eqs. (35)–(38), L525–552): `glvJacobian_eqX2`, `charpoly_glvJacobian_eqX2`,
    `isHurwitzStable_glvJacobian_eqX2_iff`, `exists_ball_localExpDecay_eqX2_of_lt`,
    `erratum_eqX2_bench_unstable`.

## Formalization Notes

In `Manuscript_JDSGT.tex` (`arXiv:2301.03557v1`), Section `\label{sec3.6}`, Case (III)
(Eqs. (36)–(38), L535–552) evaluates the Jacobian at $X_2^*$ for $(p, q, r) = (2.9851, 3, 2)$
with sign errors in entries $(1,1)$ and $(1,3)$ and states that $\lambda_1 = -0.002493 < 0$ makes
$X_2^*$ locally asymptotically stable. The exact $(2,2)$ entry is $\sqrt{q/p} - 1$, so the
characteristic polynomial has a real eigenvalue $\lambda_1 = \sqrt{q/p} - 1 > 0$ whenever $q > p$
(at benchmark parameters, $\lambda_1 \in (0.00249, 0.00250)$), rendering $X_2^*$ linearly and
nonlinearly Lyapunov unstable (`erratum_eqX2_bench_unstable`). Local exponential asymptotic
stability holds if and only if $0 < q < p$ (`isHurwitzStable_glvJacobian_eqX2_iff`,
`exists_ball_localExpDecay_eqX2_of_lt`).
-/

public section

namespace Papers.arxiv_2301_03557

open Filter Metric Polynomial Set Topology
open scoped ContDiff Matrix NNReal Pointwise

private lemma hasDerivAt_pi_iff {ι : Type*} [Finite ι] {f : ℝ → ι → ℝ} {f' : ι → ℝ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t := by
  let _ := Fintype.ofFinite ι
  have hpi : ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i) := by
    ext i; simp
  simp only [hasDerivAt_iff_hasFDerivAt]
  rw [hpi, hasFDerivAt_pi]

private lemma algebraMap_real_complex (x : ℝ) : algebraMap ℝ ℂ x = (x : ℂ) := rfl

private lemma p_mul_sqrt_div_eq_sqrt_mul {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p * Real.sqrt (q / p) = Real.sqrt (p * q) := by
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  rw [Real.sqrt_div hq.le, Real.sqrt_mul hp.le, mul_div_assoc', div_eq_iff hsp.ne']
  calc p * Real.sqrt q = (Real.sqrt p * Real.sqrt p) * Real.sqrt q := by
        rw [Real.mul_self_sqrt hp.le]
    _ = Real.sqrt p * Real.sqrt q * Real.sqrt p := by ring

/-! ### 1. Classification and Ecological Feasibility of Equilibria -/

/-- The trivial state $X_0^* = (0, 0, 0)$ is an equilibrium of the 3D GLV system. -/
theorem glvField_eqX0 (p q r : ℝ) : glvField p q r eqX0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- The axial state $X_1^* = (1, 1 + r, 0)$ is an equilibrium of the 3D GLV system. -/
theorem glvField_eqX1 (p q r : ℝ) : glvField p q r (eqX1 r) = 0 := by
  ext i
  fin_cases i <;> simp

/-- The planar state $X_2^*$ is an equilibrium of the 3D GLV system whenever $p, q > 0$. -/
theorem glvField_eqX2 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (r : ℝ) :
    glvField p q r (eqX2 p q r) = 0 := by
  have hsq : Real.sqrt (q / p) ^ 2 = q / p := Real.sq_sqrt (div_nonneg hq.le hp.le)
  have hpm : p * Real.sqrt (q / p) = Real.sqrt (p * q) := p_mul_sqrt_div_eq_sqrt_mul hp hq
  have hpq : Real.sqrt (p * q) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hp hq)).ne'
  ext i
  fin_cases i
  · change glvField p q r (eqX2 p q r) 0 = 0
    rw [glvField_zero, eqX2_zero, eqX2_one, eqX2_two]
    have hmul :
        p * ((1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q)) * Real.sqrt (q / p) =
          1 + r * Real.sqrt (q / p) := by
      calc p * ((1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q)) * Real.sqrt (q / p)
          = (p * Real.sqrt (q / p)) * ((1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q)) := by ring
        _ = Real.sqrt (p * q) * ((1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q)) := by rw [hpm]
        _ = 1 + r * Real.sqrt (q / p) := mul_div_cancel₀ _ hpq
    rw [hmul]
    ring
  · simp
  · change glvField p q r (eqX2 p q r) 2 = 0
    rw [glvField_two, eqX2_zero, eqX2_two, hsq, mul_div_cancel₀ _ hp.ne']
    ring

/-- The state $X_3^* = (-1/r, 0, 0)$ is an equilibrium of the 3D GLV system whenever $r \neq 0$. -/
theorem glvField_eqX3 (p q : ℝ) {r : ℝ} (hr : r ≠ 0) : glvField p q r (eqX3 r) = 0 := by
  ext i
  fin_cases i
  · change glvField p q r (eqX3 r) 0 = 0
    rw [glvField_zero, eqX3_zero, eqX3_one, eqX3_two]
    field_simp [hr]
    ring
  · simp
  · simp

/-- The state $X_4^*$ is an equilibrium of the 3D GLV system whenever $p, q > 0$. -/
theorem glvField_eqX4 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (r : ℝ) :
    glvField p q r (eqX4 p q r) = 0 := by
  have hsq : (-Real.sqrt (q / p)) ^ 2 = q / p := by
    rw [neg_sq, Real.sq_sqrt (div_nonneg hq.le hp.le)]
  have hpm : p * Real.sqrt (q / p) = Real.sqrt (p * q) := p_mul_sqrt_div_eq_sqrt_mul hp hq
  have hpq : Real.sqrt (p * q) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hp hq)).ne'
  ext i
  fin_cases i
  · change glvField p q r (eqX4 p q r) 0 = 0
    rw [glvField_zero, eqX4_zero, eqX4_one, eqX4_two]
    have hmul :
        p * ((-1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q)) * -Real.sqrt (q / p) =
          -(-1 + r * Real.sqrt (q / p)) := by
      calc p * ((-1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q)) * -Real.sqrt (q / p)
          = -((p * Real.sqrt (q / p)) * ((-1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q))) := by
              ring
        _ = -(Real.sqrt (p * q) * ((-1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q))) := by
              rw [hpm]
        _ = -(-1 + r * Real.sqrt (q / p)) := by rw [mul_div_cancel₀ _ hpq]
    rw [hmul]
    ring
  · simp
  · change glvField p q r (eqX4 p q r) 2 = 0
    rw [glvField_two, eqX4_zero, eqX4_two, hsq, mul_div_cancel₀ _ hp.ne']
    ring

/-- Complete classification of equilibria of the 3D linear-response GLV system: for $p, q, r > 0$
with $p \neq q$, the equilibria are precisely $X_0^*, X_1^*, X_2^*, X_3^*, X_4^*$. -/
theorem glvField_eq_zero_iff {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hpq : p ≠ q)
    (x : Fin 3 → ℝ) :
    glvField p q r x = 0 ↔
      x = eqX0 ∨ x = eqX1 r ∨ x = eqX2 p q r ∨ x = eqX3 r ∨ x = eqX4 p q r := by
  constructor
  · intro hx
    have h0 : x 0 * (1 - x 1 + r * x 0 - p * x 2 * x 0) = 0 := by simpa using congrFun hx 0
    have h1 : x 1 * (-1 + x 0) = 0 := by simpa using congrFun hx 1
    have h2 : x 2 * (-q + p * (x 0) ^ 2) = 0 := by simpa using congrFun hx 2
    rcases mul_eq_zero.mp h1 with hx1 | hx0_one
    · rcases mul_eq_zero.mp h2 with hx2 | hx0_sq
      · rcases mul_eq_zero.mp h0 with hx0 | hlin
        · left; ext i; fin_cases i <;> simp [hx0, hx1, hx2]
        · right; right; right; left
          have hx0_val : x 0 = -(1 / r) := by
            have hlin' : 1 + r * x 0 = 0 := by rw [hx1, hx2] at hlin; linarith
            field_simp [hr.ne']
            linarith
          ext i; fin_cases i <;> simp [hx0_val, hx1, hx2]
      · have hsq : (x 0) ^ 2 = (Real.sqrt (q / p)) ^ 2 := by
          rw [Real.sq_sqrt (div_nonneg hq.le hp.le)]
          field_simp [hp.ne']
          linarith
        have hpm : p * Real.sqrt (q / p) = Real.sqrt (p * q) := p_mul_sqrt_div_eq_sqrt_mul hp hq
        have hpq_pos : 0 < Real.sqrt (p * q) := Real.sqrt_pos.mpr (mul_pos hp hq)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hx0_pos | hx0_neg
        · right; right; left
          have hx0_ne : x 0 ≠ 0 := by
            rw [hx0_pos]; exact (Real.sqrt_pos.mpr (div_pos hq hp)).ne'
          have hlin : 1 - x 1 + r * x 0 - p * x 2 * x 0 = 0 :=
            (mul_eq_zero.mp h0).resolve_left hx0_ne
          have hx2_val : x 2 = (1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q) := by
            rw [hx1, hx0_pos] at hlin
            have hmul : Real.sqrt (p * q) * x 2 = 1 + r * Real.sqrt (q / p) := by
              rw [← hpm]; linarith
            exact (eq_div_iff hpq_pos.ne').mpr (by linarith)
          ext i; fin_cases i <;> simp [hx0_pos, hx1, hx2_val]
        · right; right; right; right
          have hx0_ne : x 0 ≠ 0 := by
            rw [hx0_neg]; exact neg_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hq hp)).ne'
          have hlin : 1 - x 1 + r * x 0 - p * x 2 * x 0 = 0 :=
            (mul_eq_zero.mp h0).resolve_left hx0_ne
          have hx2_val : x 2 = (-1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q) := by
            rw [hx1, hx0_neg] at hlin
            have hmul : Real.sqrt (p * q) * x 2 = -1 + r * Real.sqrt (q / p) := by
              rw [← hpm]; linarith
            exact (eq_div_iff hpq_pos.ne').mpr (by linarith)
          ext i; fin_cases i <;> simp [hx0_neg, hx1, hx2_val]
    · have hx0 : x 0 = 1 := by linarith
      have hx2 : x 2 = 0 := by
        rw [hx0] at h2
        exact (mul_eq_zero.mp h2).resolve_right (fun h ↦ hpq (by linarith))
      have hx1 : x 1 = 1 + r := by rw [hx0, hx2] at h0; linarith
      right; left
      ext i; fin_cases i <;> simp [hx0, hx1, hx2]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact glvField_eqX0 p q r
    · exact glvField_eqX1 p q r
    · exact glvField_eqX2 hp hq r
    · exact glvField_eqX3 p q hr.ne'
    · exact glvField_eqX4 hp hq r

/-- $X_0^*$ lies in the ecologically feasible nonnegative octant $\mathbb{R}_+^3$. -/
theorem eqX0_mem_nonnegOctant : eqX0 ∈ nonnegOctant := by
  rw [mem_nonnegOctant_iff]
  intro i; fin_cases i <;> simp

/-- $X_1^*$ lies in the ecologically feasible nonnegative octant $\mathbb{R}_+^3$ for $r > 0$. -/
theorem eqX1_mem_nonnegOctant {r : ℝ} (hr : 0 < r) : eqX1 r ∈ nonnegOctant := by
  rw [mem_nonnegOctant_iff]
  intro i
  fin_cases i
  · simp
  · simp; linarith
  · simp

/-- $X_2^*$ lies in the ecologically feasible nonnegative octant $\mathbb{R}_+^3$ for
$p, q, r > 0$. -/
theorem eqX2_mem_nonnegOctant {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    eqX2 p q r ∈ nonnegOctant := by
  rw [mem_nonnegOctant_iff]
  intro i
  fin_cases i
  · change 0 ≤ eqX2 p q r 0
    rw [eqX2_zero]
    exact (Real.sqrt_pos.mpr (div_pos hq hp)).le
  · simp
  · change 0 ≤ eqX2 p q r 2
    rw [eqX2_two]
    have hs : 0 < Real.sqrt (q / p) := Real.sqrt_pos.mpr (div_pos hq hp)
    have hpq : 0 < Real.sqrt (p * q) := Real.sqrt_pos.mpr (mul_pos hp hq)
    exact (div_pos (by nlinarith) hpq).le

/-- $X_3^*$ is ecologically infeasible (has negative first coordinate) for $r > 0$. -/
theorem eqX3_notMem_nonnegOctant {r : ℝ} (hr : 0 < r) : eqX3 r ∉ nonnegOctant := by
  rw [mem_nonnegOctant_iff]
  intro h
  have h0 : 0 ≤ eqX3 r 0 := h 0
  rw [eqX3_zero] at h0
  linarith [div_pos one_pos hr]

/-- $X_4^*$ is ecologically infeasible (has negative first coordinate) for $p, q > 0$. -/
theorem eqX4_notMem_nonnegOctant {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (r : ℝ) :
    eqX4 p q r ∉ nonnegOctant := by
  rw [mem_nonnegOctant_iff]
  intro h
  have h0 : 0 ≤ eqX4 p q r 0 := h 0
  rw [eqX4_zero] at h0
  linarith [Real.sqrt_pos.mpr (div_pos hq hp)]

/-! ### 2. General Stable/Unstable Manifold Theorem and Lyapunov Instability Helper -/

private lemma hasFDerivAt_zero_of_tendsto_div_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E}
    (hf0 : f 0 = 0)
    (hlim : Tendsto (fun x ↦ ‖f x‖ / ‖x‖) (𝓝[≠] 0) (𝓝 0)) :
    HasFDerivAt f (0 : E →L[ℝ] E) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hmem : {x : E | ‖f x‖ / ‖x‖ < c} ∈ 𝓝[≠] (0 : E) := hlim.eventually (gt_mem_nhds hc)
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hmem
  obtain ⟨U, hU, hsub⟩ := hmem
  filter_upwards [hU] with x hx
  by_cases hx0 : x = 0
  · simp [hx0, hf0]
  · have hlt : ‖f x‖ / ‖x‖ < c := hsub ⟨hx, hx0⟩
    have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    simpa [hf0] using ((div_lt_iff₀ hnpos).mp hlt).le

/-- **Local stable and unstable manifold theorem for hyperbolic equilibria**: if $A$ is a
hyperbolic linear operator on a finite-dimensional real normed space $E$ (no complex root of its
characteristic polynomial lies on the imaginary axis), and $f : E \to E$ is $C^n$ ($n \ge 1$) at
$0$ with $f(0) = 0$ and $\lim_{\|x\| \to 0} \|f(x)\| / \|x\| = 0$, then $E$ splits along a
commuting idempotent $P$ into linear stable and unstable subspaces $\mathrm{range}(P)$ and
$\mathrm{range}(I - P)$ and $\dot{x} = Ax + f(x)$ admits local $C^n$ stable and unstable
manifold graphs $g_s, g_u$ tangent at $0$ to $\mathrm{range}(P)$ and $\mathrm{range}(I - P)$. -/
theorem exists_localStable_unstable_manifolds_of_hyperbolic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E)
    (hA : ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0)
    {f : E → E} {n : ℕ} (hn : 1 ≤ n) (hf_smooth : ContDiffAt ℝ n f 0)
    (hf0 : f 0 = 0)
    (hlim : Tendsto (fun x ↦ ‖f x‖ / ‖x‖) (𝓝[≠] 0) (𝓝 0)) :
    ∃ P : E →L[ℝ] E, IsIdempotentElem P ∧ Commute A P ∧
      (∃ r > 0, ∃ ρ > 0, ∃ g_s : E → E, ∃ C : ℝ≥0,
        LipschitzWith C g_s ∧ g_s 0 = 0 ∧ HasFDerivAt g_s (0 : E →L[ℝ] E) 0 ∧
        (∀ z ∈ closedBall (0 : E) ρ, ContDiffAt ℝ n g_s z) ∧
        (∀ z, P (g_s z) = 0) ∧ (∀ z, g_s (P z) = g_s z) ∧
        {z : E | (∃ y : ℝ → E, IsIntegralCurveOn y (fun _ w ↦ A w + f w) (Ici 0) ∧
          y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} =
          (fun z ↦ z + g_s z) '' (Set.range P ∩ closedBall 0 ρ) ∧
        (∀ y : ℝ → E, IsIntegralCurveOn y (fun _ w ↦ A w + f w) (Ici 0) →
          MapsTo y (Ici 0) (closedBall 0 r) → Tendsto y atTop (𝓝 0))) ∧
      (∃ r > 0, ∃ ρ > 0, ∃ g_u : E → E, ∃ C : ℝ≥0,
        LipschitzWith C g_u ∧ g_u 0 = 0 ∧ HasFDerivAt g_u (0 : E →L[ℝ] E) 0 ∧
        (∀ z ∈ closedBall (0 : E) ρ, ContDiffAt ℝ n g_u z) ∧
        (∀ z, (ContinuousLinearMap.id ℝ E - P) (g_u z) = 0) ∧
        (∀ z, g_u ((ContinuousLinearMap.id ℝ E - P) z) = g_u z) ∧
        {z : E | (∃ y : ℝ → E, IsIntegralCurveOn y (fun _ w ↦ A w + f w) (Iic 0) ∧
          y 0 = z ∧ MapsTo y (Iic 0) (closedBall 0 r)) ∧ ‖z - P z‖ ≤ ρ} =
          (fun z ↦ z + g_u z) ''
            (Set.range (ContinuousLinearMap.id ℝ E - P) ∩ closedBall 0 ρ) ∧
        (∀ y : ℝ → E, IsIntegralCurveOn y (fun _ w ↦ A w + f w) (Iic 0) →
          MapsTo y (Iic 0) (closedBall 0 r) → Tendsto y atBot (𝓝 0))) := by
  obtain ⟨P, hP, hAP, K, α, _, hα, hs, hu⟩ :=
    A.exists_projection_exponential_bounds_of_charpoly hA
  let V : E → E := fun x ↦ A x + f x
  have hV_smooth : ContDiffAt ℝ n V 0 := A.contDiff.contDiffAt.add hf_smooth
  have hV0 : V 0 = 0 := by simp [V, hf0]
  have hVfderiv : HasFDerivAt V A 0 := by
    have hadd := A.hasFDerivAt (x := (0 : E)) |>.add (hasFDerivAt_zero_of_tendsto_div_norm hf0 hlim)
    simpa [V, Pi.add_def] using hadd
  have hst := A.exists_localStableGraph_of_contDiffAt P hs hu hα hP hAP hn hV_smooth hV0 hVfderiv
  have hun := A.exists_localUnstableGraph_of_contDiffAt P hs hu hα hP hAP hn hV_smooth hV0 hVfderiv
  exact ⟨P, hP, hAP, by simpa [V] using hst, by simpa [V] using hun⟩

private theorem lyapunov_unstable_of_unstable_dichotomy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : E → E} {x₀ : E} {A P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ z : E,
      ‖NormedSpace.exp (t • A) (P z)‖ ≤ K * Real.exp (-α * t) * ‖z‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ z : E,
      ‖NormedSpace.exp (t • A) (z - P z)‖ ≤ K * Real.exp (α * t) * ‖z‖)
    (hα : 0 < α) (hP : IsIdempotentElem P) (hAP : Commute A P)
    (hV : ContDiffAt ℝ 1 V x₀) (hx₀ : V x₀ = 0) (hA : HasFDerivAt V A x₀)
    (hv_ex : ∃ v : E, v ∈ Set.range (ContinuousLinearMap.id ℝ E - P) ∧ v ≠ 0) :
    ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ T > (0 : ℝ), ∃ γ : ℝ → E,
      IsIntegralCurveOn γ (fun _ w ↦ V w) (Icc 0 T) ∧
      ‖γ 0 - x₀‖ < δ ∧ ε ≤ ‖γ T - x₀‖ := by
  obtain ⟨r, hr, ρ, hρ, g, _, _, _, _, _, hg_id, _, hset, htend⟩ :=
    A.exists_localUnstableGraph_of_contDiffAt P hs hu hα hP hAP le_rfl hV hx₀ hA
  obtain ⟨v, ⟨u, rfl⟩, hv0⟩ := hv_ex
  set v₁ : E := (ρ / (2 * ‖(ContinuousLinearMap.id ℝ E - P) u‖)) •
    ((ContinuousLinearMap.id ℝ E - P) u) with hv₁_def
  have hv₁_norm : ‖v₁‖ = ρ / 2 := by
    rw [hv₁_def, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hne : ‖(ContinuousLinearMap.id ℝ E - P) u‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
    field_simp [hne]
  have hv₁_mem : v₁ ∈ Set.range (ContinuousLinearMap.id ℝ E - P) ∩ closedBall 0 ρ := by
    refine ⟨⟨(ρ / (2 * ‖(ContinuousLinearMap.id ℝ E - P) u‖)) • u, by rw [map_smul, hv₁_def]⟩, ?_⟩
    rw [mem_closedBall_zero_iff, hv₁_norm]
    linarith
  have hz_in_img :
      v₁ + g v₁ ∈ (fun z ↦ z + g z) ''
        (Set.range (ContinuousLinearMap.id ℝ E - P) ∩ closedBall 0 ρ) := ⟨v₁, hv₁_mem, rfl⟩
  rw [← hset] at hz_in_img
  obtain ⟨⟨y, hy_curve, hy0, hymaps⟩, _⟩ := hz_in_img
  have hlim : Tendsto y atBot (𝓝 0) := htend y hy_curve hymaps
  have hz_ne : v₁ + g v₁ ≠ 0 := by
    intro h0
    have hcomp := congrArg (ContinuousLinearMap.id ℝ E - P) h0
    rw [map_add, map_zero, hg_id v₁, add_zero] at hcomp
    have hfix : (ContinuousLinearMap.id ℝ E - P) v₁ = v₁ := by
      rcases hv₁_mem.1 with ⟨w, hw⟩
      rw [← hw]
      have hidem : (ContinuousLinearMap.id ℝ E - P) * (ContinuousLinearMap.id ℝ E - P) =
          ContinuousLinearMap.id ℝ E - P := by
        simpa [ContinuousLinearMap.one_def] using hP.one_sub.eq
      have := congrArg (fun T : E →L[ℝ] E ↦ T w) hidem
      simpa [mul_apply_eq_comp] using this
    rw [hfix] at hcomp
    have : ‖v₁‖ = 0 := by rw [hcomp, norm_zero]
    linarith [hv₁_norm]
  refine ⟨‖v₁ + g v₁‖, norm_pos_iff.mpr hz_ne, fun δ hδ ↦ ?_⟩
  have hev : ∀ᶠ s in atBot, ‖y s‖ < δ := by
    filter_upwards [(Metric.tendsto_nhds.mp hlim) δ hδ] with s hs
    simpa [dist_zero_right] using hs
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atBot.mp hev
  let T : ℝ := max 1 (1 - s₀)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hy_negT : ‖y (-T)‖ < δ := hs₀ (-T) (by linarith [le_max_right (1 : ℝ) (1 - s₀)])
  let γ : ℝ → E := fun t ↦ x₀ + y (t - T)
  refine ⟨T, hT_pos, γ, ?_, ?_, ?_⟩
  · have hshift : IsIntegralCurveOn (y ∘ (· - T)) (fun _ w ↦ V (x₀ + w)) (Icc 0 T) := by
      have h1 : IsIntegralCurveOn (y ∘ (· - T)) ((fun (_ : ℝ) w ↦ V (x₀ + w)) ∘ (· - T))
          (T +ᵥ Iic (0 : ℝ)) := isIntegralCurveOn_comp_sub.mpr hy_curve
      refine h1.mono fun t ht ↦ ⟨t - T, ?_, ?_⟩
      · change t - T ≤ 0
        linarith [ht.2]
      · change T + (t - T) = t
        ring
    intro t ht
    have hdt : HasDerivWithinAt (fun s ↦ y (s - T)) (V (x₀ + y (t - T))) (Icc 0 T) t := hshift t ht
    simpa [γ] using hdt.const_add x₀
  · simpa [γ] using hy_negT
  · simp [γ, hy0]

private theorem exists_ne_zero_unstable_of_exists_pos_re
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {z : ℂ} (hz : aeval z M.charpoly = 0) (hz_pos : 0 < z.re)
    {P : (ι → ℝ) →L[ℝ] (ι → ℝ)} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : ι → ℝ,
      ‖NormedSpace.exp (t • LinearMap.toContinuousLinearMap M.mulVecLin) (P v)‖ ≤
        K * Real.exp (-α * t) * ‖v‖)
    (hα : 0 < α) :
    ∃ v : ι → ℝ, v ∈ Set.range (ContinuousLinearMap.id ℝ (ι → ℝ) - P) ∧ v ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hP_eq_id : ∀ v : ι → ℝ, P v = v := fun v ↦ by
    have h0 := hnone ((ContinuousLinearMap.id ℝ (ι → ℝ) - P) v) ⟨v, rfl⟩
    simp only [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at h0
    exact h0.symm
  set A : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap M.mulVecLin
  have haeval_ev : ∃ w : ι → ℂ, w ≠ 0 ∧ (M.map (algebraMap ℝ ℂ)) *ᵥ w = z • w := by
    have hmap : aeval z M.charpoly = (M.map (algebraMap ℝ ℂ)).charpoly.eval z := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [hmap, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hz
    obtain ⟨w, hw0, hmw⟩ := hz
    exact ⟨w, hw0, by
      simpa [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm] using hmw⟩
  obtain ⟨w, hw0, hmw⟩ := haeval_ev
  set u : ι → ℝ := fun i ↦ (w i).re
  set v : ι → ℝ := fun i ↦ (w i).im
  have hAu : A u = z.re • u - z.im • v := by
    ext i
    have hi := congrArg Complex.re (congrFun hmw i)
    simp only [A, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.re_sum,
      Complex.mul_re, Matrix.map_apply, algebraMap_real_complex, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hi
    simpa [u, v] using hi
  have hAv : A v = z.im • u + z.re • v := by
    ext i
    have hi := congrArg Complex.im (congrFun hmw i)
    simp only [A, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.im_sum,
      Complex.mul_im, Matrix.map_apply, algebraMap_real_complex, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] at hi
    simpa [u, v, add_comm, mul_comm] using hi
  let γ₁ : ℝ → (ι → ℝ) := fun t ↦
    (Real.exp (z.re * t) * Real.cos (z.im * t)) • u -
      (Real.exp (z.re * t) * Real.sin (z.im * t)) • v
  let γ₂ : ℝ → (ι → ℝ) := fun t ↦
    (Real.exp (z.re * t) * Real.sin (z.im * t)) • u +
      (Real.exp (z.re * t) * Real.cos (z.im * t)) • v
  have hsol₁ : ODE.IsLinearSol A 0 γ₁ := by
    rw [ODE.isLinearSol_iff]
    intro t
    have hexp : HasDerivAt (fun s ↦ Real.exp (z.re * s)) (z.re * Real.exp (z.re * t)) t := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (z.re * t)).comp t ((hasDerivAt_id t).const_mul z.re)
    have hcos : HasDerivAt (fun s ↦ Real.cos (z.im * s)) (-z.im * Real.sin (z.im * t)) t := by
      simpa [Function.comp_def, mul_comm, neg_mul] using
        (Real.hasDerivAt_cos (z.im * t)).comp t ((hasDerivAt_id t).const_mul z.im)
    have hsin : HasDerivAt (fun s ↦ Real.sin (z.im * s)) (z.im * Real.cos (z.im * t)) t := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_sin (z.im * t)).comp t ((hasDerivAt_id t).const_mul z.im)
    refine (((hexp.mul hcos).smul_const u).sub ((hexp.mul hsin).smul_const v)).congr_deriv ?_
    ext i
    simp only [γ₁, Pi.zero_apply, add_zero, map_sub, map_smul, hAu, hAv, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsol₂ : ODE.IsLinearSol A 0 γ₂ := by
    rw [ODE.isLinearSol_iff]
    intro t
    have hexp : HasDerivAt (fun s ↦ Real.exp (z.re * s)) (z.re * Real.exp (z.re * t)) t := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (z.re * t)).comp t ((hasDerivAt_id t).const_mul z.re)
    have hcos : HasDerivAt (fun s ↦ Real.cos (z.im * s)) (-z.im * Real.sin (z.im * t)) t := by
      simpa [Function.comp_def, mul_comm, neg_mul] using
        (Real.hasDerivAt_cos (z.im * t)).comp t ((hasDerivAt_id t).const_mul z.im)
    have hsin : HasDerivAt (fun s ↦ Real.sin (z.im * s)) (z.im * Real.cos (z.im * t)) t := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_sin (z.im * t)).comp t ((hasDerivAt_id t).const_mul z.im)
    refine (((hexp.mul hsin).smul_const u).add ((hexp.mul hcos).smul_const v)).congr_deriv ?_
    ext i
    simp only [γ₂, Pi.zero_apply, add_zero, map_add, map_smul, hAu, hAv, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdecay₁ : ∀ t ≥ (0 : ℝ), ‖γ₁ t‖ ≤ K * Real.exp (-α * t) * ‖u‖ := fun t ht ↦ by
    have heq := ODE.eq_exp_smul_of_isLinearSol_zero hsol₁ t 0
    have h0 : γ₁ 0 = u := by simp [γ₁]
    rw [sub_zero, h0] at heq
    calc ‖γ₁ t‖ = ‖NormedSpace.exp (t • A) (P u)‖ := by rw [heq, hP_eq_id u]
      _ ≤ K * Real.exp (-α * t) * ‖u‖ := hs t ht u
  have hdecay₂ : ∀ t ≥ (0 : ℝ), ‖γ₂ t‖ ≤ K * Real.exp (-α * t) * ‖v‖ := fun t ht ↦ by
    have heq := ODE.eq_exp_smul_of_isLinearSol_zero hsol₂ t 0
    have h0 : γ₂ 0 = v := by simp [γ₂]
    rw [sub_zero, h0] at heq
    calc ‖γ₂ t‖ = ‖NormedSpace.exp (t • A) (P v)‖ := by rw [heq, hP_eq_id v]
      _ ≤ K * Real.exp (-α * t) * ‖v‖ := hs t ht v
  have hex_i : ∃ i : ι, 0 < u i ^ 2 + v i ^ 2 := by
    by_contra hall
    push Not at hall
    apply hw0
    ext i
    have hle := hall i
    have hu0 : u i = 0 := by nlinarith [sq_nonneg (u i), sq_nonneg (v i)]
    have hv0 : v i = 0 := by nlinarith [sq_nonneg (u i), sq_nonneg (v i)]
    exact Complex.ext hu0 hv0
  obtain ⟨i, hi_pos⟩ := hex_i
  have hexp_tend : Tendsto (fun t : ℝ ↦ Real.exp (-(α : ℝ) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (NNReal.coe_pos.mpr hα)) tendsto_id)
  have hbd_tend : Tendsto (fun t : ℝ ↦
      ((K : ℝ) * Real.exp (-(α : ℝ) * t) * ‖u‖) ^ 2 +
        ((K : ℝ) * Real.exp (-(α : ℝ) * t) * ‖v‖) ^ 2) atTop (𝓝 0) := by
    have h1 := ((hexp_tend.const_mul (K : ℝ)).mul_const ‖u‖).pow 2
    have h2 := ((hexp_tend.const_mul (K : ℝ)).mul_const ‖v‖).pow 2
    simpa using h1.add h2
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hbd_tend (u i ^ 2 + v i ^ 2) hi_pos
  let t : ℝ := max T 0
  have ht0 : 0 ≤ t := le_max_right _ _
  have hsmall : ((K : ℝ) * Real.exp (-(α : ℝ) * t) * ‖u‖) ^ 2 +
      ((K : ℝ) * Real.exp (-(α : ℝ) * t) * ‖v‖) ^ 2 < u i ^ 2 + v i ^ 2 := by
    have h := hT t (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hsq_id : γ₁ t i ^ 2 + γ₂ t i ^ 2 = Real.exp (z.re * t) ^ 2 * (u i ^ 2 + v i ^ 2) := by
    have htrig : Real.sin (z.im * t) ^ 2 + Real.cos (z.im * t) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (z.im * t)
    dsimp [γ₁, γ₂]
    linear_combination Real.exp (z.re * t) ^ 2 * (u i ^ 2 + v i ^ 2) * htrig
  have hge1 : 1 ≤ Real.exp (z.re * t) := Real.one_le_exp (mul_nonneg hz_pos.le ht0)
  have hcoord₁ : γ₁ t i ^ 2 ≤ ((K : ℝ) * Real.exp (-(α : ℝ) * t) * ‖u‖) ^ 2 := by
    have hle : |γ₁ t i| ≤ (K : ℝ) * Real.exp (-(α : ℝ) * t) * ‖u‖ :=
      le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (γ₁ t) i) (hdecay₁ t ht0)
    rw [← sq_abs (γ₁ t i)]
    nlinarith [abs_nonneg (γ₁ t i)]
  have hcoord₂ : γ₂ t i ^ 2 ≤ ((K : ℝ) * Real.exp (-(α : ℝ) * t) * ‖v‖) ^ 2 := by
    have hle : |γ₂ t i| ≤ (K : ℝ) * Real.exp (-(α : ℝ) * t) * ‖v‖ :=
      le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (γ₂ t) i) (hdecay₂ t ht0)
    rw [← sq_abs (γ₂ t i)]
    nlinarith [abs_nonneg (γ₂ t i)]
  nlinarith [sq_nonneg (Real.exp (z.re * t) - 1)]

/-! ### 3. Case (I): Saddle Instability of the Trivial Equilibrium $X_0^*$ -/

/-- Linear part $A = \mathrm{diag}(1, -1, -q)$ of the 3D GLV vector field at $X_0^* = 0$. -/
noncomputable def glvOriginLinear (q : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.diagonal ![(1 : ℝ), -1, -q]).mulVecLin

lemma glvOriginLinear_def (q : ℝ) :
    glvOriginLinear q =
      LinearMap.toContinuousLinearMap (Matrix.diagonal ![(1 : ℝ), -1, -q]).mulVecLin := by rfl

@[simp] lemma glvOriginLinear_apply (q : ℝ) (x : Fin 3 → ℝ) :
    glvOriginLinear q x = ![x 0, -x 1, -q * x 2] := by
  ext i
  fin_cases i <;> simp [glvOriginLinear_def, Matrix.mulVec_diagonal]

/-- Nonlinear remainder $f(x) = H(x) - A x$ of the 3D GLV vector field at $X_0^* = 0$. -/
def glvOriginRemainder (p r : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * (-x 1 + r * x 0 - p * x 2 * x 0),
    x 1 * x 0,
    x 2 * (p * (x 0) ^ 2)]

lemma glvOriginRemainder_def (p r : ℝ) :
    glvOriginRemainder p r = fun x ↦
      ![x 0 * (-x 1 + r * x 0 - p * x 2 * x 0),
        x 1 * x 0,
        x 2 * (p * (x 0) ^ 2)] := by rfl

@[simp] lemma glvOriginRemainder_zero (p r : ℝ) (x : Fin 3 → ℝ) :
    glvOriginRemainder p r x 0 = x 0 * (-x 1 + r * x 0 - p * x 2 * x 0) := by rfl

@[simp] lemma glvOriginRemainder_one (p r : ℝ) (x : Fin 3 → ℝ) :
    glvOriginRemainder p r x 1 = x 1 * x 0 := by rfl

@[simp] lemma glvOriginRemainder_two (p r : ℝ) (x : Fin 3 → ℝ) :
    glvOriginRemainder p r x 2 = x 2 * (p * (x 0) ^ 2) := by rfl

/-- Decomposition $H(x) = A x + f(x)$ of the 3D GLV vector field at $X_0^* = 0$. -/
theorem glvField_eq_originLinear_add_remainder (p q r : ℝ) (x : Fin 3 → ℝ) :
    glvField p q r x = glvOriginLinear q x + glvOriginRemainder p r x := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Condition (i) at $X_0^*$: for $q > 0$, every eigenvalue of $A = \mathrm{diag}(1, -1, -q)$ has
nonzero real part (specifically, the eigenvalues are $1, -1, -q$). -/
theorem glvOriginLinear_hyperbolic {q : ℝ} (hq : 0 < q) :
    ∀ z : ℂ, aeval z (glvOriginLinear q : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)).charpoly = 0 →
      z.re ≠ 0 := by
  intro z hz
  have hchar : (glvOriginLinear q : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)).charpoly =
      (X - C 1) * (X - C (-1)) * (X - C (-q)) := by
    rw [glvOriginLinear_def]
    change (Matrix.diagonal ![(1 : ℝ), -1, -q]).mulVecLin.charpoly = _
    rw [Matrix.charpoly_mulVecLin, Matrix.charpoly_diagonal, Fin.prod_univ_three]
    simp [mul_assoc]
  rw [hchar] at hz
  simp only [map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero, sub_eq_zero] at hz
  rcases hz with (rfl | rfl) | rfl
  · norm_num
  · norm_num
  · simpa using hq.ne'

/-- Condition (ii) at $X_0^*$: the nonlinear remainder `glvOriginRemainder p r` is smooth
($C^\infty$) on $\mathbb{R}^3$. -/
theorem contDiff_glvOriginRemainder (p r : ℝ) {k : ℕ∞ω} :
    ContDiff ℝ k (glvOriginRemainder p r) := by
  rw [glvOriginRemainder_def, contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ k (fun x : Fin 3 → ℝ ↦ x 0 * (-x 1 + r * x 0 - p * x 2 * x 0))
    fun_prop
  · change ContDiff ℝ k (fun x : Fin 3 → ℝ ↦ x 1 * x 0)
    fun_prop
  · change ContDiff ℝ k (fun x : Fin 3 → ℝ ↦ x 2 * (p * (x 0) ^ 2))
    fun_prop

/-- Condition (iii) at $X_0^*$: $\lim_{\|x\| \to 0} \|f(x)\| / \|x\| = 0$. -/
theorem tendsto_glvOriginRemainder_div_norm (p r : ℝ) :
    Tendsto (fun x : Fin 3 → ℝ ↦ ‖glvOriginRemainder p r x‖ / ‖x‖) (𝓝[≠] 0) (𝓝 0) := by
  have hbd : ∀ x : Fin 3 → ℝ,
      ‖glvOriginRemainder p r x‖ ≤ (1 + |r| + |p| * ‖x‖) * ‖x‖ ^ 2 := fun x ↦ by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
    have h1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1
    have h2 : |x 2| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 2
    have hrest : 0 ≤ (|r| + |p| * ‖x‖) * ‖x‖ ^ 2 := by positivity
    fin_cases i
    · change ‖glvOriginRemainder p r x 0‖ ≤ _
      rw [glvOriginRemainder_zero, Real.norm_eq_abs]
      calc |x 0 * (-x 1 + r * x 0 - p * x 2 * x 0)|
          = |x 0| * |-x 1 + r * x 0 - p * x 2 * x 0| := abs_mul _ _
        _ ≤ |x 0| * (|-x 1 + r * x 0| + |p * x 2 * x 0|) := by gcongr; exact abs_sub _ _
        _ ≤ |x 0| * (|-x 1| + |r * x 0| + |p * x 2 * x 0|) := by gcongr; exact abs_add_le _ _
        _ = |x 0| * (|x 1| + |r| * |x 0| + |p| * |x 2| * |x 0|) := by simp [abs_mul, abs_neg]
        _ ≤ ‖x‖ * (‖x‖ + |r| * ‖x‖ + |p| * ‖x‖ * ‖x‖) := by gcongr
        _ = (1 + |r| + |p| * ‖x‖) * ‖x‖ ^ 2 := by ring
    · change ‖glvOriginRemainder p r x 1‖ ≤ _
      rw [glvOriginRemainder_one, Real.norm_eq_abs, abs_mul]
      calc |x 1| * |x 0| ≤ ‖x‖ * ‖x‖ := by gcongr
        _ = ‖x‖ ^ 2 := (sq ‖x‖).symm
        _ ≤ (1 + |r| + |p| * ‖x‖) * ‖x‖ ^ 2 := by linarith
    · change ‖glvOriginRemainder p r x 2‖ ≤ _
      rw [glvOriginRemainder_two, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
      calc |x 2| * (|p| * |x 0| ^ 2) ≤ ‖x‖ * (|p| * ‖x‖ ^ 2) := by gcongr
        _ ≤ (1 + |r| + |p| * ‖x‖) * ‖x‖ ^ 2 := by
            have h1' : 0 ≤ (1 + |r|) * ‖x‖ ^ 2 := by positivity
            linarith
  refine squeeze_zero' (g := fun x : Fin 3 → ℝ ↦ (1 + |r| + |p| * ‖x‖) * ‖x‖)
    (Eventually.of_forall fun x ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    calc ‖glvOriginRemainder p r x‖ / ‖x‖
        ≤ ((1 + |r| + |p| * ‖x‖) * ‖x‖ ^ 2) / ‖x‖ :=
          div_le_div_of_nonneg_right (hbd x) hnpos.le
      _ = (1 + |r| + |p| * ‖x‖) * ‖x‖ := by field_simp [hnpos.ne']
  · have hcont : Continuous (fun x : Fin 3 → ℝ ↦ (1 + |r| + |p| * ‖x‖) * ‖x‖) := by fun_prop
    have h0 : Tendsto (fun x : Fin 3 → ℝ ↦ (1 + |r| + |p| * ‖x‖) * ‖x‖) (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds

/-- Explicit stable projection $P_0 = \mathrm{diag}(0, 1, 1)$ for the linearization
$A = \mathrm{diag}(1, -1, -q)$ at $X_0^* = 0$. -/
noncomputable def glvOriginStableProj : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.diagonal ![(0 : ℝ), 1, 1]).mulVecLin

lemma glvOriginStableProj_def :
    glvOriginStableProj =
      LinearMap.toContinuousLinearMap (Matrix.diagonal ![(0 : ℝ), 1, 1]).mulVecLin := by rfl

@[simp] lemma glvOriginStableProj_apply (x : Fin 3 → ℝ) :
    glvOriginStableProj x = ![0, x 1, x 2] := by
  ext i
  fin_cases i <;> simp [glvOriginStableProj_def, Matrix.mulVec_diagonal]

private lemma exp_glvOriginLinear (q t : ℝ) (x : Fin 3 → ℝ) :
    NormedSpace.exp (t • glvOriginLinear q) x =
      ![Real.exp t * x 0, Real.exp (-t) * x 1, Real.exp (-q * t) * x 2] := by
  let γ : ℝ → Fin 3 → ℝ := fun s ↦
    ![Real.exp s * x 0, Real.exp (-s) * x 1, Real.exp (-q * s) * x 2]
  have hsol : ODE.IsLinearSol (glvOriginLinear q) 0 γ := by
    rw [ODE.isLinearSol_iff]
    intro s
    rw [Pi.zero_apply, add_zero, hasDerivAt_pi_iff]
    intro i
    fin_cases i
    · simpa [γ] using (Real.hasDerivAt_exp s).mul_const (x 0)
    · simpa [γ, Function.comp_def] using
        ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).mul_const (x 1)
    · refine (((Real.hasDerivAt_exp (-q * s)).comp s
        ((hasDerivAt_id s).const_mul (-q))).mul_const (x 2)).congr_deriv ?_
      simp [γ]
      ring
  have heq := ODE.eq_exp_smul_of_isLinearSol_zero hsol t 0
  have h0 : γ 0 = x := by ext i; fin_cases i <;> simp [γ]
  rw [sub_zero, h0] at heq
  exact heq.symm

private lemma glvOriginStableProj_dichotomy {q : ℝ} (hq : 0 < q) :
    IsIdempotentElem glvOriginStableProj ∧
    Commute (glvOriginLinear q) glvOriginStableProj ∧
    ∃ α : ℝ≥0, 0 < α ∧
      (∀ t : ℝ, 0 ≤ t → ∀ z : Fin 3 → ℝ,
        ‖NormedSpace.exp (t • glvOriginLinear q) (glvOriginStableProj z)‖ ≤
          (1 : ℝ≥0) * Real.exp (-α * t) * ‖z‖) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ z : Fin 3 → ℝ,
        ‖NormedSpace.exp (t • glvOriginLinear q) (z - glvOriginStableProj z)‖ ≤
          (1 : ℝ≥0) * Real.exp (α * t) * ‖z‖) := by
  have hP : IsIdempotentElem glvOriginStableProj := by
    rw [IsIdempotentElem]
    ext x i
    fin_cases i <;> simp [mul_apply_eq_comp]
  have hAP : Commute (glvOriginLinear q) glvOriginStableProj := by
    rw [Commute, SemiconjBy]
    ext x i
    fin_cases i <;> simp [mul_apply_eq_comp]
  let α : ℝ≥0 := ⟨min 1 q, le_min zero_le_one hq.le⟩
  have hα : 0 < α := lt_min zero_lt_one hq
  have hα_val : (α : ℝ) = min 1 q := rfl
  refine ⟨hP, hAP, α, hα, ?_, ?_⟩
  · intro t ht z
    rw [exp_glvOriginLinear, glvOriginStableProj_apply]
    simp only [NNReal.coe_one, one_mul]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h1 : |z 1| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 1
    have h2 : |z 2| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 2
    fin_cases i
    · change ‖Real.exp t * (0 : ℝ)‖ ≤ _
      rw [mul_zero, norm_zero]
      positivity
    · change ‖Real.exp (-t) * z 1‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-t) ≤ Real.exp (-(α : ℝ) * t) :=
        Real.exp_le_exp.mpr (by rw [hα_val]; nlinarith [min_le_left (1 : ℝ) q])
      exact mul_le_mul hexp h1 (abs_nonneg _) (Real.exp_nonneg _)
    · change ‖Real.exp (-q * t) * z 2‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-q * t) ≤ Real.exp (-(α : ℝ) * t) :=
        Real.exp_le_exp.mpr (by rw [hα_val]; nlinarith [min_le_right (1 : ℝ) q])
      exact mul_le_mul hexp h2 (abs_nonneg _) (Real.exp_nonneg _)
  · intro t ht z
    rw [exp_glvOriginLinear]
    simp only [NNReal.coe_one, one_mul]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hz0 : |z 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 0
    fin_cases i
    · change ‖Real.exp t * (z 0 - glvOriginStableProj z 0)‖ ≤ _
      rw [glvOriginStableProj_apply]
      change ‖Real.exp t * (z 0 - 0)‖ ≤ _
      rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp t ≤ Real.exp ((α : ℝ) * t) :=
        Real.exp_le_exp.mpr (by rw [hα_val]; nlinarith [min_le_left (1 : ℝ) q])
      exact mul_le_mul hexp hz0 (abs_nonneg _) (Real.exp_nonneg _)
    · change ‖Real.exp (-t) * (z 1 - glvOriginStableProj z 1)‖ ≤ _
      rw [glvOriginStableProj_apply]
      change ‖Real.exp (-t) * (z 1 - z 1)‖ ≤ _
      rw [sub_self, mul_zero, norm_zero]
      positivity
    · change ‖Real.exp (-q * t) * (z 2 - glvOriginStableProj z 2)‖ ≤ _
      rw [glvOriginStableProj_apply]
      change ‖Real.exp (-q * t) * (z 2 - z 2)‖ ≤ _
      rw [sub_self, mul_zero, norm_zero]
      positivity

/-- The linear stable subspace $\mathrm{range}(P_0)$ at $X_0^*$ has dimension $2$. -/
theorem finrank_range_glvOriginStableProj :
    Module.finrank ℝ (LinearMap.range glvOriginStableProj.toLinearMap) = 2 := by
  let f : (Fin 2 → ℝ) →ₗ[ℝ] LinearMap.range glvOriginStableProj.toLinearMap :=
    { toFun := fun v ↦ ⟨![0, v 0, v 1], ⟨![0, v 0, v 1], by ext i; fin_cases i <;> simp⟩⟩
      map_add' := fun u v ↦ by apply Subtype.ext; ext i; fin_cases i <;> simp
      map_smul' := fun c v ↦ by apply Subtype.ext; ext i; fin_cases i <;> simp }
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] LinearMap.range glvOriginStableProj.toLinearMap :=
    LinearEquiv.ofBijective f
      ⟨fun u v huv ↦ by
          have hval := congrArg Subtype.val huv
          ext j
          fin_cases j
          · simpa [f] using congrFun hval 1
          · simpa [f] using congrFun hval 2,
        fun ⟨y, x, hx⟩ ↦ ⟨![x 1, x 2], by
          apply Subtype.ext
          ext i
          have hxi := congrFun hx i
          fin_cases i <;> simpa [f] using hxi⟩⟩
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- The linear unstable subspace $\mathrm{range}(I - P_0)$ at $X_0^*$ has dimension $1$. -/
theorem finrank_range_one_sub_glvOriginStableProj :
    Module.finrank ℝ (LinearMap.range
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - glvOriginStableProj).toLinearMap) = 1 := by
  let f : ℝ →ₗ[ℝ] LinearMap.range
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - glvOriginStableProj).toLinearMap :=
    { toFun := fun c ↦ ⟨![c, 0, 0], ⟨![c, 0, 0], by ext i; fin_cases i <;> simp⟩⟩
      map_add' := fun a b ↦ by
        apply Subtype.ext
        change ![a + b, 0, 0] = ![a, 0, 0] + ![b, 0, 0]
        ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by
        apply Subtype.ext
        change ![c * a, 0, 0] = c • ![a, 0, 0]
        ext i; fin_cases i <;> simp }
  have hf : ∀ c : ℝ, (f c : Fin 3 → ℝ) = ![c, 0, 0] := fun _ ↦ rfl
  let e : ℝ ≃ₗ[ℝ] LinearMap.range
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - glvOriginStableProj).toLinearMap :=
    LinearEquiv.ofBijective f
      ⟨fun a b hab ↦ by
          have h0 := congrFun (congrArg Subtype.val hab) 0
          rw [hf, hf] at h0
          simpa using h0,
        fun ⟨y, x, hx⟩ ↦ ⟨x 0, by
          apply Subtype.ext
          rw [hf]
          ext i
          have hxi := congrFun hx i
          fin_cases i <;> simpa using hxi⟩⟩
  rw [← e.finrank_eq, Module.finrank_self]

private lemma hasFDerivAt_glvField_zero (p q r : ℝ) :
    HasFDerivAt (glvField p q r) (glvOriginLinear q) 0 := by
  have hfun : glvField p q r = fun x ↦ glvOriginLinear q x + glvOriginRemainder p r x :=
    funext (glvField_eq_originLinear_add_remainder p q r)
  have hrem0 : glvOriginRemainder p r 0 = 0 := by ext i; fin_cases i <;> simp
  have hadd := (glvOriginLinear q).hasFDerivAt (x := (0 : Fin 3 → ℝ)) |>.add
    (hasFDerivAt_zero_of_tendsto_div_norm hrem0 (tendsto_glvOriginRemainder_div_norm p r))
  rw [add_zero] at hadd
  simpa only [hfun, Pi.add_def] using hadd

/-- **Case (I): Saddle manifolds at $X_0^* = (0, 0, 0)$**: for any $p, r \in \mathbb{R}$, $q > 0$,
and regularity $n \ge 1$, the 3D GLV system admits a $C^n$ 2D local stable manifold graph tangent
to $\mathrm{range}(P_0)$ and a $C^n$ 1D local unstable manifold graph tangent to
$\mathrm{range}(I - P_0)$ at $X_0^* = 0$. -/
theorem glvOrigin_saddle_manifolds (p : ℝ) {q : ℝ} (hq : 0 < q) (r : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (LinearMap.range glvOriginStableProj.toLinearMap) = 2 ∧
    Module.finrank ℝ (LinearMap.range
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - glvOriginStableProj).toLinearMap) = 1 ∧
    (∃ r_s > 0, ∃ ρ_s > 0, ∃ g_s : (Fin 3 → ℝ) → (Fin 3 → ℝ), ∃ C : ℝ≥0,
      LipschitzWith C g_s ∧ g_s 0 = 0 ∧
      HasFDerivAt g_s (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) 0 ∧
      (∀ z ∈ closedBall (0 : Fin 3 → ℝ) ρ_s, ContDiffAt ℝ n g_s z) ∧
      (∀ z, glvOriginStableProj (g_s z) = 0) ∧
      (∀ z, g_s (glvOriginStableProj z) = g_s z) ∧
      {z : Fin 3 → ℝ | (∃ y : ℝ → Fin 3 → ℝ,
        IsIntegralCurveOn y (fun _ w ↦ glvField p q r w) (Ici 0) ∧
        y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r_s)) ∧
        ‖glvOriginStableProj z‖ ≤ ρ_s} =
        (fun z ↦ z + g_s z) '' (Set.range glvOriginStableProj ∩ closedBall 0 ρ_s) ∧
      (∀ y : ℝ → Fin 3 → ℝ, IsIntegralCurveOn y (fun _ w ↦ glvField p q r w) (Ici 0) →
        MapsTo y (Ici 0) (closedBall 0 r_s) → Tendsto y atTop (𝓝 0))) ∧
    (∃ r_u > 0, ∃ ρ_u > 0, ∃ g_u : (Fin 3 → ℝ) → (Fin 3 → ℝ), ∃ C : ℝ≥0,
      LipschitzWith C g_u ∧ g_u 0 = 0 ∧
      HasFDerivAt g_u (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) 0 ∧
      (∀ z ∈ closedBall (0 : Fin 3 → ℝ) ρ_u, ContDiffAt ℝ n g_u z) ∧
      (∀ z, (ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - glvOriginStableProj) (g_u z) = 0) ∧
      (∀ z, g_u ((ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - glvOriginStableProj) z) = g_u z) ∧
      {z : Fin 3 → ℝ | (∃ y : ℝ → Fin 3 → ℝ,
        IsIntegralCurveOn y (fun _ w ↦ glvField p q r w) (Iic 0) ∧
        y 0 = z ∧ MapsTo y (Iic 0) (closedBall 0 r_u)) ∧
        ‖z - glvOriginStableProj z‖ ≤ ρ_u} =
        (fun z ↦ z + g_u z) ''
          (Set.range (ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - glvOriginStableProj) ∩
            closedBall 0 ρ_u) ∧
      (∀ y : ℝ → Fin 3 → ℝ, IsIntegralCurveOn y (fun _ w ↦ glvField p q r w) (Iic 0) →
        MapsTo y (Iic 0) (closedBall 0 r_u) → Tendsto y atBot (𝓝 0))) := by
  obtain ⟨hP, hAP, α, hα, hs, hu⟩ := glvOriginStableProj_dichotomy hq
  have hV_smooth : ContDiffAt ℝ n (glvField p q r) 0 :=
    (contDiff_glvField p q r (k := (n : ℕ∞ω))).contDiffAt
  have hV0 : glvField p q r 0 = 0 := by
    calc glvField p q r 0 = glvField p q r eqX0 := by rw [eqX0_eq_zero]
      _ = 0 := glvField_eqX0 p q r
  have hVfderiv : HasFDerivAt (glvField p q r) (glvOriginLinear q) 0 :=
    hasFDerivAt_glvField_zero p q r
  have hst := (glvOriginLinear q).exists_localStableGraph_of_contDiffAt glvOriginStableProj
    hs hu hα hP hAP hn hV_smooth hV0 hVfderiv
  have hun := (glvOriginLinear q).exists_localUnstableGraph_of_contDiffAt glvOriginStableProj
    hs hu hα hP hAP hn hV_smooth hV0 hVfderiv
  exact ⟨finrank_range_glvOriginStableProj, finrank_range_one_sub_glvOriginStableProj,
    by simpa using hst, by simpa using hun⟩

/-- **Lyapunov instability of $X_0^*$**: for every $p, r \in \mathbb{R}$ and $q > 0$, the trivial
equilibrium $X_0^* = (0, 0, 0)$ is nonlinearly Lyapunov unstable for the 3D GLV system. -/
theorem lyapunov_unstable_eqX0 (p : ℝ) {q : ℝ} (hq : 0 < q) (r : ℝ) :
    ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ T > (0 : ℝ), ∃ γ : ℝ → Fin 3 → ℝ,
      IsIntegralCurveOn γ (fun _ w ↦ glvField p q r w) (Icc 0 T) ∧
      ‖γ 0 - eqX0‖ < δ ∧ ε ≤ ‖γ T - eqX0‖ := by
  obtain ⟨hP, hAP, α, hα, hs, hu⟩ := glvOriginStableProj_dichotomy hq
  have hV_smooth : ContDiffAt ℝ 1 (glvField p q r) eqX0 :=
    (contDiff_glvField p q r (k := (1 : ℕ∞ω))).contDiffAt
  have hVfderiv : HasFDerivAt (glvField p q r) (glvOriginLinear q) eqX0 := by
    rw [eqX0_eq_zero]
    exact hasFDerivAt_glvField_zero p q r
  refine lyapunov_unstable_of_unstable_dichotomy hs hu hα hP hAP hV_smooth (glvField_eqX0 p q r)
    hVfderiv ⟨![1, 0, 0], ⟨![1, 0, 0], by ext i; fin_cases i <;> simp⟩, fun h0 ↦ by
      simpa using congrFun h0 0⟩

/-! ### 4. Case (II): Instability of the Axial Equilibrium $X_1^*$ -/

/-- Exact $3 \times 3$ Jacobian matrix of the 3D GLV system at the axial equilibrium
$X_1^* = (1, 1 + r, 0)$. -/
theorem glvJacobian_eqX1 (p q r : ℝ) :
    glvJacobian p q r (eqX1 r) =
      Matrix.of ![![r, -1, -p], ![1 + r, 0, 0], ![0, 0, p - q]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Exact factored characteristic polynomial of the Jacobian at $X_1^* = (1, 1 + r, 0)$. -/
theorem charpoly_glvJacobian_eqX1 (p q r : ℝ) :
    (glvJacobian p q r (eqX1 r)).charpoly =
      (X - C (p - q)) * (X ^ 2 - C r * X + C (1 + r)) := by
  set M := glvJacobian p q r (eqX1 r)
  have h00 : M 0 0 = r := by dsimp [M]; simp; ring
  have h01 : M 0 1 = -1 := by dsimp [M]; simp
  have h02 : M 0 2 = -p := by dsimp [M]; simp
  have h10 : M 1 0 = 1 + r := by dsimp [M]; simp
  have h11 : M 1 1 = 0 := by dsimp [M]; simp
  have h12 : M 1 2 = 0 := by dsimp [M]; simp
  have h20 : M 2 0 = 0 := by dsimp [M]; simp
  have h21 : M 2 1 = 0 := by dsimp [M]; simp
  have h22 : M 2 2 = p - q := by dsimp [M]; simp; ring
  have htr : M.trace = r + (p - q) := by
    rw [Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag_apply, h00, h11, h22]
    ring
  have hmin : M.principalMinorSum 2 = (1 + r) + r * (p - q) := by
    rw [Matrix.principalMinorSum_two_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
    ring
  have hdet : M.det = (1 + r) * (p - q) := by
    rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
    ring
  rw [Matrix.charpoly_fin_three, htr, hmin, hdet]
  simp only [map_add, map_sub, map_mul, map_one]
  ring

/-- Characteristic polynomial of $J_{X_1^*}$ at benchmark parameters $(2.9851, 3, 2)$, matching
Eq. (33) of the paper. -/
theorem charpoly_glvJacobian_eqX1_bench :
    (glvJacobian glvBenchP glvBenchQ glvBenchR (eqX1 glvBenchR)).charpoly =
      X ^ 3 - C (19851 / 10000 : ℝ) * X ^ 2 + C (29702 / 10000 : ℝ) * X + C (447 / 10000 : ℝ) := by
  rw [charpoly_glvJacobian_eqX1, glvBenchP_def, glvBenchQ_def, glvBenchR_def]
  have h1 : (29851 / 10000 : ℝ) - 3 = -(149 / 10000 : ℝ) := by norm_num
  have h2 : (1 : ℝ) + 2 = 3 := by norm_num
  rw [h1, h2, map_neg]
  have hmul : (X - -C (149 / 10000 : ℝ)) * (X ^ 2 - C 2 * X + C 3) =
      X ^ 3 - (C 2 - C (149 / 10000 : ℝ)) * X ^ 2 +
        (C 3 - C (149 / 10000 : ℝ) * C 2) * X + C (149 / 10000 : ℝ) * C 3 := by ring
  rw [hmul, ← map_sub, ← map_mul, ← map_sub, ← map_mul]
  norm_num

/-- The three exact eigenvalues $\lambda_1 = -0.0149$ and $\lambda_{2,3} = 1 \pm \sqrt{2} i$ of
$J_{X_1^*}$ at benchmark parameters $(2.9851, 3, 2)$, matching Eq. (34). -/
theorem eigenvalues_glvJacobian_eqX1_bench :
    aeval (-149 / 10000 : ℂ) (glvJacobian glvBenchP glvBenchQ glvBenchR (eqX1 glvBenchR)).charpoly =
        0 ∧
    aeval (1 + (Real.sqrt 2 : ℂ) * Complex.I)
        (glvJacobian glvBenchP glvBenchQ glvBenchR (eqX1 glvBenchR)).charpoly = 0 ∧
    aeval (1 - (Real.sqrt 2 : ℂ) * Complex.I)
        (glvJacobian glvBenchP glvBenchQ glvBenchR (eqX1 glvBenchR)).charpoly = 0 := by
  rw [charpoly_glvJacobian_eqX1, glvBenchP_def, glvBenchQ_def, glvBenchR_def]
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_mul, map_sub, map_add, map_pow, aeval_X, aeval_C, algebraMap_real_complex]
    norm_num
  · simp only [map_mul, map_sub, map_add, map_pow, aeval_X, aeval_C, algebraMap_real_complex]
    apply mul_eq_zero_of_right
    push_cast
    linear_combination hsq2 * Complex.I ^ 2 + 2 * Complex.I_sq
  · simp only [map_mul, map_sub, map_add, map_pow, aeval_X, aeval_C, algebraMap_real_complex]
    apply mul_eq_zero_of_right
    push_cast
    linear_combination hsq2 * Complex.I ^ 2 + 2 * Complex.I_sq

private lemma exists_pos_re_eigenvalue_glvJacobian_eqX1 (p q : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ z : ℂ, aeval z (glvJacobian p q r (eqX1 r)).charpoly = 0 ∧ 0 < z.re := by
  by_cases hdisc : r ^ 2 - 4 * (1 + r) ≥ 0
  · let z : ℂ := ((r + Real.sqrt (r ^ 2 - 4 * (1 + r))) / 2 : ℝ)
    refine ⟨z, ?_, ?_⟩
    · rw [charpoly_glvJacobian_eqX1]
      simp only [map_mul, map_sub, map_add, map_pow, aeval_X, aeval_C, algebraMap_real_complex]
      apply mul_eq_zero_of_right
      dsimp [z]
      norm_cast
      have hsq : Real.sqrt (r ^ 2 - 4 * (1 + r)) ^ 2 = r ^ 2 - 4 * (1 + r) :=
        Real.sq_sqrt hdisc
      nlinarith
    · simp only [z, Complex.ofReal_re]
      linarith [Real.sqrt_nonneg (r ^ 2 - 4 * (1 + r))]
  · push Not at hdisc
    let z : ℂ := (r / 2 : ℝ) + (Real.sqrt (4 * (1 + r) - r ^ 2) / 2 : ℝ) * Complex.I
    refine ⟨z, ?_, ?_⟩
    · rw [charpoly_glvJacobian_eqX1]
      simp only [map_mul, map_sub, map_add, map_pow, aeval_X, aeval_C, algebraMap_real_complex]
      apply mul_eq_zero_of_right
      have hsq : ((Real.sqrt (4 * (1 + r) - r ^ 2) : ℝ) : ℂ) ^ 2 =
          ((4 * (1 + r) - r ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
      dsimp [z]
      push_cast at hsq ⊢
      linear_combination (1 / 4 : ℂ) * Complex.I ^ 2 * hsq +
        ((4 * (1 + r) - r ^ 2 : ℂ) / 4) * Complex.I_sq
    · simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      linarith

/-- For every $p, q \in \mathbb{R}$ and $r > 0$, the Jacobian at $X_1^*$ is not Hurwitz stable. -/
theorem not_isHurwitzStable_glvJacobian_eqX1 (p q : ℝ) {r : ℝ} (hr : 0 < r) :
    ¬ (glvJacobian p q r (eqX1 r)).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro h
  obtain ⟨z, hz, hpos⟩ := exists_pos_re_eigenvalue_glvJacobian_eqX1 p q hr
  linarith [h z hz]

/-- **Nonlinear Lyapunov instability of $X_1^*$**: for every $p, q \in \mathbb{R}$ with $p \neq q$
and $r > 0$, the axial equilibrium $X_1^* = (1, 1 + r, 0)$ is nonlinearly Lyapunov unstable for
the 3D GLV system. -/
theorem lyapunov_unstable_eqX1 {p q r : ℝ} (hr : 0 < r) (hpq : p ≠ q) :
    ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ T > (0 : ℝ), ∃ γ : ℝ → Fin 3 → ℝ,
      IsIntegralCurveOn γ (fun _ w ↦ glvField p q r w) (Icc 0 T) ∧
      ‖γ 0 - eqX1 r‖ < δ ∧ ε ≤ ‖γ T - eqX1 r‖ := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := glvJacobian p q r (eqX1 r)
  set A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := LinearMap.toContinuousLinearMap M.mulVecLin
  have hhyp : ∀ z : ℂ, aeval z (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)).charpoly = 0 → z.re ≠ 0 := by
    intro z hz
    have hch : (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)).charpoly = M.charpoly :=
      Matrix.charpoly_mulVecLin M
    rw [hch, charpoly_glvJacobian_eqX1] at hz
    simp only [map_mul, map_sub, map_add, map_pow, aeval_X, aeval_C, algebraMap_real_complex,
      mul_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | hqeq
    · simp only [Complex.sub_re, Complex.ofReal_re]
      exact sub_ne_zero.mpr hpq
    · intro hre
      have him := congrArg Complex.im hqeq
      have hre_eq := congrArg Complex.re hqeq
      simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, sq, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, hre, mul_zero, Complex.zero_im] at him
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, sq, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hre, mul_zero, zero_sub, Complex.zero_re] at hre_eq
      have him0 : z.im = 0 :=
        (mul_eq_zero.mp (show r * z.im = 0 by linarith)).resolve_left hr.ne'
      nlinarith
  obtain ⟨P, hP, hAP, K, α, _, hα, hs, hu⟩ :=
    A.exists_projection_exponential_bounds_of_charpoly hhyp
  obtain ⟨z, hz, hz_pos⟩ := exists_pos_re_eigenvalue_glvJacobian_eqX1 p q hr
  have hv_ex := exists_ne_zero_unstable_of_exists_pos_re hz hz_pos hs hα
  exact lyapunov_unstable_of_unstable_dichotomy hs hu hα hP hAP
    (contDiff_glvField p q r (k := (1 : ℕ∞ω))).contDiffAt (glvField_eqX1 p q r)
    (hasFDerivAt_glvField p q r (eqX1 r)) hv_ex

/-! ### 5. Case (III): Planar Equilibrium $X_2^*$, Stability Threshold, and Benchmark Erratum -/

/-- Exact $3 \times 3$ Jacobian matrix of the 3D GLV system at the planar equilibrium $X_2^*$ for
$p, q > 0$. -/
theorem glvJacobian_eqX2 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (r : ℝ) :
    glvJacobian p q r (eqX2 p q r) =
      Matrix.of
        ![![-1, -Real.sqrt (q / p), -q],
          ![0, Real.sqrt (q / p) - 1, 0],
          ![2 * (1 + r * Real.sqrt (q / p)), 0, 0]] := by
  have hsq : Real.sqrt (q / p) ^ 2 = q / p := Real.sq_sqrt (div_nonneg hq.le hp.le)
  have hpm : p * Real.sqrt (q / p) = Real.sqrt (p * q) := p_mul_sqrt_div_eq_sqrt_mul hp hq
  have hpq : Real.sqrt (p * q) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hp hq)).ne'
  have hprod :
      2 * p * Real.sqrt (q / p) * ((1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q)) =
        2 * (1 + r * Real.sqrt (q / p)) := by
    calc 2 * p * Real.sqrt (q / p) * ((1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q))
        = 2 * (p * Real.sqrt (q / p)) * ((1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q)) := by
            ring
      _ = 2 * Real.sqrt (p * q) * ((1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q)) := by rw [hpm]
      _ = 2 * (Real.sqrt (p * q) * ((1 + r * Real.sqrt (q / p)) / Real.sqrt (p * q))) := by ring
      _ = 2 * (1 + r * Real.sqrt (q / p)) := by rw [mul_div_cancel₀ _ hpq]
  ext i j
  fin_cases i <;> fin_cases j
  · change glvJacobian p q r (eqX2 p q r) 0 0 = -1
    rw [glvJacobian_00, eqX2_zero, eqX2_one, eqX2_two]
    linarith [hprod]
  · simp
  · change glvJacobian p q r (eqX2 p q r) 0 2 = -q
    rw [glvJacobian_02, eqX2_zero, hsq]
    field_simp [hp.ne']
  · simp
  · simp [sub_eq_add_neg, add_comm]
  · simp
  · change glvJacobian p q r (eqX2 p q r) 2 0 = 2 * (1 + r * Real.sqrt (q / p))
    rw [glvJacobian_20, eqX2_zero, eqX2_two]
    exact hprod
  · simp
  · change glvJacobian p q r (eqX2 p q r) 2 2 = 0
    rw [glvJacobian_22, eqX2_zero, hsq, mul_div_cancel₀ _ hp.ne']
    ring

/-- Exact factored characteristic polynomial of the Jacobian at $X_2^*$ for $p, q > 0$:
$$\chi(\lambda) = (\lambda - (\sqrt{q/p} - 1))
  (\lambda^2 + \lambda + 2q(1 + r\sqrt{q/p})).$$ -/
theorem charpoly_glvJacobian_eqX2 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (r : ℝ) :
    (glvJacobian p q r (eqX2 p q r)).charpoly =
      (X - C (Real.sqrt (q / p) - 1)) *
        (X ^ 2 + X + C (2 * q * (1 + r * Real.sqrt (q / p)))) := by
  set M := glvJacobian p q r (eqX2 p q r)
  set s : ℝ := Real.sqrt (q / p)
  set c : ℝ := 2 * (1 + r * s)
  have hM : M = Matrix.of ![![-1, -s, -q], ![0, s - 1, 0], ![c, 0, 0]] :=
    glvJacobian_eqX2 hp hq r
  have h00 : M 0 0 = -1 := by rw [hM]; rfl
  have h01 : M 0 1 = -s := by rw [hM]; rfl
  have h02 : M 0 2 = -q := by rw [hM]; rfl
  have h10 : M 1 0 = 0 := by rw [hM]; rfl
  have h11 : M 1 1 = s - 1 := by rw [hM]; rfl
  have h12 : M 1 2 = 0 := by rw [hM]; rfl
  have h20 : M 2 0 = c := by rw [hM]; rfl
  have h21 : M 2 1 = 0 := by rw [hM]; rfl
  have h22 : M 2 2 = 0 := by rw [hM]; rfl
  have htr : M.trace = s - 2 := by
    rw [Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag_apply, h00, h11, h22]
    ring
  have hmin : M.principalMinorSum 2 = -(s - 1) + q * c := by
    rw [Matrix.principalMinorSum_two_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
    ring
  have hdet : M.det = (s - 1) * (q * c) := by
    rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
    ring
  rw [Matrix.charpoly_fin_three, htr, hmin, hdet]
  have hqc : 2 * q * (1 + r * s) = q * c := by dsimp [c]; ring
  rw [hqc]
  simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat]
  ring

/-- **Sharp Hurwitz stability threshold for $X_2^*$**: for $p, q, r > 0$, the Jacobian at $X_2^*$
is Hurwitz stable if and only if $q < p$. -/
theorem isHurwitzStable_glvJacobian_eqX2_iff {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    (glvJacobian p q r (eqX2 p q r)).IsHurwitzStable ↔ q < p := by
  rw [Matrix.isHurwitzStable_iff, charpoly_glvJacobian_eqX2 hp hq r]
  set s : ℝ := Real.sqrt (q / p)
  set d : ℝ := 2 * q * (1 + r * s)
  have hd_pos : 0 < d := by
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have h1 : 0 < 1 + r * s := by nlinarith
    dsimp [d]
    positivity
  have hs_lt_one_iff : s - 1 < 0 ↔ q < p := by
    constructor
    · intro h
      have h1 : s < 1 := by linarith
      have h2 : s ^ 2 < 1 ^ 2 := by nlinarith [Real.sqrt_nonneg (q / p)]
      rw [Real.sq_sqrt (div_nonneg hq.le hp.le)] at h2
      exact (div_lt_one hp).mp (by linarith)
    · intro h
      have hdiv : q / p < 1 := (div_lt_one hp).mpr h
      have hsqrt : s < 1 := by
        have hlt : Real.sqrt (q / p) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (div_nonneg hq.le hp.le) hdiv
        simpa [s] using hlt
      linarith
  constructor
  · intro hall
    have hroot : aeval ((s - 1 : ℝ) : ℂ) ((X - C (s - 1)) * (X ^ 2 + X + C d)) = 0 := by simp
    have hneg := hall ((s - 1 : ℝ) : ℂ) hroot
    simp only [Complex.ofReal_re] at hneg
    exact hs_lt_one_iff.mp hneg
  · intro hqp z hz
    simp only [map_mul, map_sub, map_add, map_pow, aeval_X, aeval_C, algebraMap_real_complex,
      mul_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | hquad
    · simp only [Complex.sub_re, Complex.ofReal_re]
      exact hs_lt_one_iff.mpr hqp
    · have him := congrArg Complex.im hquad
      have hre := congrArg Complex.re hquad
      simp only [Complex.add_im, Complex.mul_im, sq, Complex.ofReal_im, add_zero,
        Complex.zero_im] at him
      simp only [Complex.add_re, Complex.mul_re, sq, Complex.ofReal_re, Complex.zero_re] at hre
      by_cases hzi : z.im = 0
      · have hquadR : z.re ^ 2 + z.re + d = 0 := by nlinarith [hzi, hre]
        nlinarith [sq_nonneg z.re]
      · have : 2 * z.re + 1 = 0 := by
          have : z.im * (2 * z.re + 1) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hzi
        linarith

/-- **Repaired Case (III) — local exponential asymptotic stability of $X_2^*$**: whenever
$0 < q < p$ and $0 < r$, the planar equilibrium $X_2^*$ is locally exponentially asymptotically
stable for the 3D GLV system. -/
theorem exists_ball_localExpDecay_eqX2_of_lt {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hqp : q < p) {R : ℝ} (hR : 0 < R) :
    ∃ δ ∈ Ioo (0 : ℝ) R, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (glvField p q r (x t)) (Ici 0) t) →
        ‖x 0 - eqX2 p q r‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - eqX2 p q r‖ < R ∧
          ‖x t - eqX2 p q r‖ ≤ K * Real.exp (-α * t) * ‖x 0 - eqX2 p q r‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hR
    (glvField_eqX2 hp hq r) (hasFDerivAt_glvField p q r (eqX2 p q r))
    ((isHurwitzStable_glvJacobian_eqX2_iff hp hq hr).mpr hqp)

/-- **Erratum counterexample for Case (III) at benchmark parameters $(p, q, r) = (2.9851, 3, 2)$**:
the planar equilibrium $X_2^*$ satisfies all standing assumptions ($p, q, r > 0$,
$X_2^* \in \mathbb{R}_+^3$), yet its Jacobian has the strictly positive real eigenvalue
$\lambda_1 = \sqrt{q/p} - 1 \in (0.00249, 0.00250)$, is not Hurwitz stable, and $X_2^*$ is
nonlinearly Lyapunov unstable (contrary to `Manuscript_JDSGT.tex`, Section `\label{sec3.6}`,
Case (III), Eqs. (36)–(38), L535–552). -/
theorem erratum_eqX2_bench_unstable :
    let J := glvJacobian glvBenchP glvBenchQ glvBenchR (eqX2 glvBenchP glvBenchQ glvBenchR)
    let lam₁ : ℝ := Real.sqrt (glvBenchQ / glvBenchP) - 1
    (249 / 100000 : ℝ) < lam₁ ∧ lam₁ < 250 / 100000 ∧
    aeval (lam₁ : ℂ) J.charpoly = 0 ∧
    ¬ J.IsHurwitzStable ∧
    (∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ T > (0 : ℝ), ∃ γ : ℝ → Fin 3 → ℝ,
      IsIntegralCurveOn γ (fun _ w ↦ glvField glvBenchP glvBenchQ glvBenchR w) (Icc 0 T) ∧
      ‖γ 0 - eqX2 glvBenchP glvBenchQ glvBenchR‖ < δ ∧
      ε ≤ ‖γ T - eqX2 glvBenchP glvBenchQ glvBenchR‖) := by
  dsimp only
  set J := glvJacobian glvBenchP glvBenchQ glvBenchR (eqX2 glvBenchP glvBenchQ glvBenchR)
  set lam₁ : ℝ := Real.sqrt (glvBenchQ / glvBenchP) - 1
  have hp : 0 < glvBenchP := glvBenchP_pos
  have hq : 0 < glvBenchQ := glvBenchQ_pos
  have hr : 0 < glvBenchR := glvBenchR_pos
  have hratio_lo : (1 + 249 / 100000 : ℝ) ^ 2 < glvBenchQ / glvBenchP := by
    rw [glvBenchP_def, glvBenchQ_def]; norm_num
  have hratio_hi : glvBenchQ / glvBenchP < (1 + 250 / 100000 : ℝ) ^ 2 := by
    rw [glvBenchP_def, glvBenchQ_def]; norm_num
  have hlam_lo : (249 / 100000 : ℝ) < lam₁ := by
    have h := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 + 249 / 100000)).mpr hratio_lo
    dsimp [lam₁]; linarith
  have hlam_hi : lam₁ < 250 / 100000 := by
    have h := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 + 250 / 100000)).mpr hratio_hi
    dsimp [lam₁]; linarith
  have hlam_pos : 0 < lam₁ := lt_trans (by norm_num) hlam_lo
  have hroot : aeval (lam₁ : ℂ) J.charpoly = 0 := by
    dsimp [J]
    rw [charpoly_glvJacobian_eqX2 hp hq glvBenchR]
    simp [lam₁]
  have hnotH : ¬ J.IsHurwitzStable := by
    dsimp [J]
    rw [isHurwitzStable_glvJacobian_eqX2_iff hp hq hr]
    exact not_lt.mpr glvBenchP_lt_glvBenchQ.le
  set A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := LinearMap.toContinuousLinearMap J.mulVecLin
  have hhyp : ∀ z : ℂ, aeval z (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)).charpoly = 0 → z.re ≠ 0 := by
    intro z hz
    have hch : (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)).charpoly = J.charpoly :=
      Matrix.charpoly_mulVecLin J
    rw [hch] at hz
    dsimp [J] at hz
    rw [charpoly_glvJacobian_eqX2 hp hq glvBenchR] at hz
    set d : ℝ := 2 * glvBenchQ * (1 + glvBenchR * Real.sqrt (glvBenchQ / glvBenchP))
    have hd_pos : 0 < d := by
      have hs0 : 0 ≤ Real.sqrt (glvBenchQ / glvBenchP) := Real.sqrt_nonneg _
      have h1 : 0 < 1 + glvBenchR * Real.sqrt (glvBenchQ / glvBenchP) := by nlinarith
      dsimp [d]
      positivity
    simp only [map_mul, map_sub, map_add, map_pow, aeval_X, aeval_C, algebraMap_real_complex,
      mul_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | hquad
    · simpa [lam₁] using hlam_pos.ne'
    · have him := congrArg Complex.im hquad
      have hre := congrArg Complex.re hquad
      simp only [Complex.add_im, Complex.mul_im, sq, Complex.ofReal_im, add_zero,
        Complex.zero_im] at him
      simp only [Complex.add_re, Complex.mul_re, sq, Complex.ofReal_re, Complex.zero_re] at hre
      by_cases hzi : z.im = 0
      · intro hzre; nlinarith [hre, hzi, hzre]
      · have h2 : 2 * z.re + 1 = 0 := by
          have : z.im * (2 * z.re + 1) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hzi
        linarith
  obtain ⟨P, hP, hAP, K, α, _, hα, hs, hu⟩ :=
    A.exists_projection_exponential_bounds_of_charpoly hhyp
  have hv_ex := exists_ne_zero_unstable_of_exists_pos_re hroot (by simpa using hlam_pos) hs hα
  have hunst := lyapunov_unstable_of_unstable_dichotomy hs hu hα hP hAP
    (contDiff_glvField glvBenchP glvBenchQ glvBenchR (k := (1 : ℕ∞ω))).contDiffAt
    (glvField_eqX2 hp hq glvBenchR)
    (hasFDerivAt_glvField glvBenchP glvBenchQ glvBenchR (eqX2 glvBenchP glvBenchQ glvBenchR))
    hv_ex
  exact ⟨hlam_lo, hlam_hi, hroot, hnotH, hunst⟩

end Papers.arxiv_2301_03557
