/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsuyoshi Mizohata, Tetsuya J. Kobayashi,
   Louis-S. Bouchard, Hideyuki Miyahara, "Information geometric bound on general chemical
   reaction networks", arXiv:2309.10334 (v1), https://arxiv.org/abs/2309.10334v1, DOI:
   https://doi.org/10.1103/PhysRevE.109.044308. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10334.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Natural Gradient Derivation, Comparison with Newton's Method, and Counterexample

Formalizes the natural gradient trust-region optimization and Lagrangian derivation (Section IV.A),
the comparison between the natural gradient update and Newton's method (Sections III.A and IV.B),
the squared Euclidean (`L^2`) Bregman divergence and Hessian analysis (Appendix B), and the
nonlinear reversible chemical reaction network counterexample `2 X_1 ⇌ 3 X_2` illustrating that a
single Newton step overshoots the chemical rate equation's Kullback--Leibler decrease
(Section III.B).

## Main declarations

- `Papers.arxiv_2309_10334.klHessian_mul_klInvHessian`,
  `Papers.arxiv_2309_10334.klInvHessian_mul_klHessian`: inverse identities for the diagonal
  Kullback--Leibler Hessian `G_{\phi_{\mathrm{KL}}}(x)` and `G_{\phi_{\mathrm{KL}}}(x)^{-1}`.
- `Papers.arxiv_2309_10334.secondDeriv_klPotentialAlpha_eq`: second derivative `s⁻¹` of the
  scalar parameterized KL potential `s ↦ s * (Real.log s - alpha)` for `0 < s`.
- `Papers.arxiv_2309_10334.bregmanDiv_l2Potential_eq`,
  `Papers.arxiv_2309_10334.bregmanDiv_l2Potential_step_indep_dir`,
  `Papers.arxiv_2309_10334.secondDeriv_l2Potential_eq`: exact squared Euclidean identity for the
  `L^2` Bregman divergence, direction-independence on unit vectors, and scalar second derivative
  `2`.
- `Papers.arxiv_2309_10334.naturalGradientLagrangian`,
  `Papers.arxiv_2309_10334.naturalGradientStep_stationarity`,
  `Papers.arxiv_2309_10334.naturalGradientStep_global_optimality`: Lagrangian function, first-
  and second-argument stationarity, and global trust-region optimality of `naturalGradientStep`.
- `Papers.arxiv_2309_10334.naturalGradientStep_eq_neg_inv_mulVec_of_eps_eq`,
  `Papers.arxiv_2309_10334.naturalGradient_add_eq_newtonUpdate_of_eps_eq`,
  `Papers.arxiv_2309_10334.naturalGradientStep_eq_neg_inv_mulVec`,
  `Papers.arxiv_2309_10334.naturalGradient_add_eq_newtonUpdate`,
  `Papers.arxiv_2309_10334.newtonStep_kl_apply`: specialization of the natural gradient step to
  Newton's method and coordinate formula for KL minimization.
- `Papers.arxiv_2309_10334.counterexampleCRN`,
  `Papers.arxiv_2309_10334.counterexampleCRN_reactionOrder`,
  `Papers.arxiv_2309_10334.counterexample_newton_step_klDiv_lt_euler`: the reversible reaction
  `2 X_1 ⇌ 3 X_2` and rigorous proof that one Newton step achieves strictly smaller KL divergence
  than the discretized CRN Euler step at `dt = 10⁻⁴` from `xIni = ![3/4, 11/8]`.

## Source correspondence

- `paper_speed-limit_CRN_000_001_main.tex` (`arXiv:2309.10334v1`):
  - Section III.A: `newtonStep_kl_apply`.
  - Section III.B (`\label{main_eq_numerical_simulations_example_CRNs_002_001}` and Figure 1):
    `counterexampleCRN`, `counterexampleCRN_reactionOrder`,
    `counterexampleCRN_hasDistinctEndpoints`, `counterexampleCRN_hasPosRates`,
    `counterexampleCRN_satisfiesDetailedBalance`, `counterexample_newton_step_klDiv_lt_euler`.
  - Section IV.A
    (`\label{main_optimization_problem_NG_001_001}`--`\label{main_eq_solution_NG_001_001}`):
    `klHessian_mul_klInvHessian`, `klInvHessian_mul_klHessian`, `secondDeriv_klPotentialAlpha_eq`,
    `naturalGradientLagrangian`, `naturalGradientStep_stationarity`,
    `naturalGradientStep_global_optimality`.
  - Section IV.B: `naturalGradientStep_eq_neg_inv_mulVec_of_eps_eq`,
    `naturalGradient_add_eq_newtonUpdate_of_eps_eq`, `naturalGradientStep_eq_neg_inv_mulVec`,
    `naturalGradient_add_eq_newtonUpdate`.
  - Appendix B: `bregmanDiv_l2Potential_eq`,
    `bregmanDiv_l2Potential_step_indep_dir`, `secondDeriv_l2Potential_eq`.

## Formalization Notes

See `README.md#formalization-notes`:
1. In Section IV.A, minimizing `gᵀ Δx` subject to `(1/2) Δxᵀ G Δx ≤ ε` has global minimizer
   `naturalGradientStep GInv g (2 * ε)`, whereas the Lagrangian in Eq. (4.9) encodes the constraint
   `Δxᵀ G Δx = ε`, yielding `naturalGradientStep GInv g ε` in Eq. (4.14). Both the Lagrangian
   stationarity at `ε` and global optimality under `(1/2) Δxᵀ G Δx ≤ ε` (attained at `2 * ε`) are
   proved explicitly.
2. In Appendix B, the scalar potential `s ↦ s^2` has second derivative `2`, so the Hessian of
   `\phi_{L^2}(x) = \sum_i x_i^2` is `2 I` rather than `I`.
-/

public section

namespace Papers.arxiv_2309_10334

open Matrix ODE Optimization Real

/-! ## Section 1: KL and `L^2` Hessians and Bregman Quadratic Expansions -/

section HessiansAndBregman

variable {n : ℕ}

/-- Right-inverse identity `G_{\phi_{\mathrm{KL}}}(x) G_{\phi_{\mathrm{KL}}}(x)^{-1} = I` for
nowhere-zero concentrations. -/
theorem klHessian_mul_klInvHessian {x : Fin n → ℝ} (hx : ∀ i, x i ≠ 0) :
    klHessian x * klInvHessian x = 1 := by
  rw [klHessian_def, klInvHessian_def, Matrix.diagonal_mul_diagonal]
  have h1 : (fun i ↦ (x i)⁻¹ * x i) = fun _ ↦ (1 : ℝ) := funext fun i ↦ inv_mul_cancel₀ (hx i)
  rw [h1, Matrix.diagonal_one]

/-- Left-inverse identity `G_{\phi_{\mathrm{KL}}}(x)^{-1} G_{\phi_{\mathrm{KL}}}(x) = I` for
nowhere-zero concentrations. -/
theorem klInvHessian_mul_klHessian {x : Fin n → ℝ} (hx : ∀ i, x i ≠ 0) :
    klInvHessian x * klHessian x = 1 := by
  rw [klHessian_def, klInvHessian_def, Matrix.diagonal_mul_diagonal]
  have h1 : (fun i ↦ x i * (x i)⁻¹) = fun _ ↦ (1 : ℝ) := funext fun i ↦ mul_inv_cancel₀ (hx i)
  rw [h1, Matrix.diagonal_one]

/-- The scalar KL potential `s ↦ s * (Real.log s - alpha)` has second derivative `s⁻¹` for `0 < s`,
independently of the linear shift parameter `alpha`. -/
theorem secondDeriv_klPotentialAlpha_eq (alpha : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv^[2] (fun u : ℝ ↦ u * (Real.log u - alpha)) s = s⁻¹ := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  have hd1 : ∀ u : ℝ, 0 < u →
      HasDerivAt (fun t : ℝ ↦ t * (Real.log t - alpha)) (Real.log u - alpha + 1) u := by
    intro u hu
    have hlin : HasDerivAt (fun t : ℝ ↦ alpha * t) alpha u := by
      simpa using (hasDerivAt_id u).const_mul alpha
    have hsub : (fun t : ℝ ↦ t * (Real.log t - alpha)) =
        fun t : ℝ ↦ t * Real.log t - alpha * t := by
      ext t; ring
    rw [hsub]
    convert (Real.hasDerivAt_mul_log hu.ne').sub hlin using 1
    ring
  have hev : deriv (fun u : ℝ ↦ u * (Real.log u - alpha)) =ᶠ[nhds s]
      fun u : ℝ ↦ Real.log u - alpha + 1 := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu
    exact (hd1 u hu).deriv
  rw [hev.deriv_eq]
  have hd2 : HasDerivAt (fun u : ℝ ↦ Real.log u - alpha + 1) s⁻¹ s := by
    simpa using ((Real.hasDerivAt_log hs.ne').sub_const alpha).add_const (1 : ℝ)
  exact hd2.deriv

/-- The Bregman divergence of the squared Euclidean potential `\phi_{L^2}(x) = \sum_i x_i^2`
equals the squared Euclidean distance `\sum_i (x_i - y_i)^2`. -/
theorem bregmanDiv_l2Potential_eq (x y : Fin n → ℝ) :
    bregmanDiv l2Potential (gradL2Potential y) x y = ∑ i : Fin n, (x i - y i) ^ 2 := by
  rw [bregmanDiv_def, l2Potential_def, l2Potential_def]
  simp only [gradL2Potential_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For any unit Euclidean direction `e` (`\sum_i e_i^2 = 1`), the `L^2` Bregman divergence of a
step `x + (speed * dt) • e` from `x` equals `(speed * dt)^2`, independently of `e`. -/
theorem bregmanDiv_l2Potential_step_indep_dir (x e : Fin n → ℝ) (speed dt : ℝ)
    (he : ∑ i : Fin n, (e i) ^ 2 = 1) :
    bregmanDiv l2Potential (gradL2Potential x) (x + (speed * dt) • e) x = (speed * dt) ^ 2 := by
  rw [bregmanDiv_l2Potential_eq]
  have hterm : ∀ i : Fin n,
      ((x + (speed * dt) • e) i - x i) ^ 2 = (speed * dt) ^ 2 * (e i) ^ 2 := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum, he, mul_one]

/-- The second derivative of the scalar `L^2` potential `s ↦ s^2` is identically `2`. -/
theorem secondDeriv_l2Potential_eq (s : ℝ) :
    deriv^[2] (fun u : ℝ ↦ u ^ 2) s = 2 := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  have hd1 : deriv (fun u : ℝ ↦ u ^ 2) = fun u : ℝ ↦ 2 * u := by
    ext u
    exact (by simpa using hasDerivAt_pow 2 u : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u).deriv
  rw [hd1]
  exact (by simpa using (hasDerivAt_id s).const_mul (2 : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 2 * u) 2 s).deriv

end HessiansAndBregman

/-! ## Section 2: Natural Gradient Lagrangian and Trust-Region Optimality -/

section NaturalGradientOptimality

variable {n : ℕ}

/-- Lagrangian `L(\Delta x, \lambda) = g^\intercal \Delta x - \frac{\lambda}{2} (\Delta x^\intercal
G \Delta x - \epsilon)` for the natural gradient optimization problem. -/
noncomputable def naturalGradientLagrangian (G : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
    (eps : ℝ) (dx : Fin n → ℝ) (lam : ℝ) : ℝ :=
  dotProduct g dx - (lam / 2) * (dotProduct dx (G *ᵥ dx) - eps)

theorem naturalGradientLagrangian_def (G : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (eps : ℝ) :
    naturalGradientLagrangian G g eps =
      fun dx lam ↦ dotProduct g dx - (lam / 2) * (dotProduct dx (G *ᵥ dx) - eps) := by
  ext dx lam
  rfl

@[simp, grind =]
theorem naturalGradientLagrangian_apply (G : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (eps : ℝ)
    (dx : Fin n → ℝ) (lam : ℝ) :
    naturalGradientLagrangian G g eps dx lam =
      dotProduct g dx - (lam / 2) * (dotProduct dx (G *ᵥ dx) - eps) := by
  rfl

/-- Stationarity of the natural gradient Lagrangian: for `G * GInv = 1`, `0 < eps`, and
`0 < g^\intercal G^{-1} g`, the displacement `dx = naturalGradientStep GInv g eps` and multiplier
`lam = -\sqrt{(g^\intercal G^{-1} g) / \epsilon}` satisfy both `g - \lambda G dx = 0`, the
quadratic constraint `dx^\intercal G dx = \epsilon` (`\partial_\lambda L = 0`), and objective value
`-\sqrt{\epsilon (g^\intercal G^{-1} g)}`. -/
theorem naturalGradientStep_stationarity {G GInv : Matrix (Fin n) (Fin n) ℝ} {g : Fin n → ℝ}
    {eps : ℝ} (hGGInv : G * GInv = 1) (heps : 0 < eps) (hg : 0 < dotProduct g (GInv *ᵥ g)) :
    let dx := naturalGradientStep GInv g eps
    let lam := -Real.sqrt (dotProduct g (GInv *ᵥ g) / eps)
    g - lam • (G *ᵥ dx) = 0 ∧
      dotProduct dx (G *ᵥ dx) = eps ∧
      dotProduct g dx = -Real.sqrt (eps * dotProduct g (GInv *ᵥ g)) := by
  set q := dotProduct g (GInv *ᵥ g)
  set s := Real.sqrt (eps / q)
  set lam := -Real.sqrt (q / eps)
  have hGmul : G *ᵥ (GInv *ᵥ g) = g := by
    rw [Matrix.mulVec_mulVec, hGGInv, Matrix.one_mulVec]
  have hGdx : G *ᵥ naturalGradientStep GInv g eps = (-s) • g := by
    rw [naturalGradientStep_def, Matrix.mulVec_smul, hGmul]
  have hslam : lam * (-s) = 1 := by
    have hprod : (q / eps) * (eps / q) = 1 := by field_simp [heps.ne', hg.ne']
    calc lam * (-s)
        = Real.sqrt (q / eps) * Real.sqrt (eps / q) := by simp [lam, s]
      _ = Real.sqrt ((q / eps) * (eps / q)) := (Real.sqrt_mul (div_nonneg hg.le heps.le) _).symm
      _ = 1 := by rw [hprod, Real.sqrt_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hGdx, smul_smul, hslam, one_smul, sub_self]
  · rw [hGdx, naturalGradientStep_def, dotProduct_smul, smul_dotProduct,
      dotProduct_comm (GInv *ᵥ g) g]
    have hsq : s * s = eps / q := Real.mul_self_sqrt (div_nonneg heps.le hg.le)
    calc (-s) * ((-s) * q) = (s * s) * q := by ring
      _ = (eps / q) * q := by rw [hsq]
      _ = eps := div_mul_cancel₀ eps hg.ne'
  · rw [naturalGradientStep_def, dotProduct_smul, smul_eq_mul]
    have hprod : (eps / q) * (q ^ 2) = eps * q := by field_simp [hg.ne']
    have hsq_q : Real.sqrt (q ^ 2) = q := Real.sqrt_sq hg.le
    calc (-s) * q = -(Real.sqrt (eps / q) * Real.sqrt (q ^ 2)) := by rw [hsq_q]; ring
      _ = -Real.sqrt ((eps / q) * q ^ 2) := by
          rw [← Real.sqrt_mul (div_nonneg heps.le hg.le)]
      _ = -Real.sqrt (eps * q) := by rw [hprod]

/-- Global trust-region optimality of the natural gradient step: for symmetric `GInv` with
`G * GInv = 1` and positive semidefinite quadratic form `0 ≤ v^\intercal G^{-1} v`, `0 < eps`, and
`0 < g^\intercal G^{-1} g`, every displacement `dx` satisfying `(1 / 2) dx^\intercal G dx ≤ eps`
obeys `-\sqrt{2 \epsilon (g^\intercal G^{-1} g)} ≤ g^\intercal dx`, with equality attained by the
feasible step `dx^* = naturalGradientStep GInv g (2 * eps)`. -/
theorem naturalGradientStep_global_optimality {G GInv : Matrix (Fin n) (Fin n) ℝ} {g : Fin n → ℝ}
    {eps : ℝ} (hSymm : GInv.IsSymm) (hGGInv : G * GInv = 1)
    (hPSD : ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (GInv *ᵥ v))
    (heps : 0 < eps) (hg : 0 < dotProduct g (GInv *ᵥ g)) :
    (∀ dx : Fin n → ℝ, (1 / 2 : ℝ) * dotProduct dx (G *ᵥ dx) ≤ eps →
      -Real.sqrt (2 * eps * dotProduct g (GInv *ᵥ g)) ≤ dotProduct g dx) ∧
    (1 / 2 : ℝ) * dotProduct (naturalGradientStep GInv g (2 * eps))
        (G *ᵥ naturalGradientStep GInv g (2 * eps)) = eps ∧
    dotProduct g (naturalGradientStep GInv g (2 * eps)) =
      -Real.sqrt (2 * eps * dotProduct g (GInv *ᵥ g)) := by
  have hInvG : GInv * G = 1 := mul_eq_one_comm.mp hGGInv
  have hstat := naturalGradientStep_stationarity hGGInv (by positivity : 0 < 2 * eps) hg
  refine ⟨?_, ?_, hstat.2.2⟩
  · intro dx hdx
    set q := dotProduct g (GInv *ᵥ g)
    set t := Real.sqrt (2 * eps / q)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos (by positivity) hg)
    have hnonneg := hPSD (t • g + G *ᵥ dx)
    have hGInvGdx : GInv *ᵥ (G *ᵥ dx) = dx := by
      rw [Matrix.mulVec_mulVec, hInvG, Matrix.one_mulVec]
    have h1 : GInv *ᵥ (t • g + G *ᵥ dx) = t • (GInv *ᵥ g) + dx := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hGInvGdx]
    rw [h1] at hnonneg
    have hcross : dotProduct (G *ᵥ dx) (GInv *ᵥ g) = dotProduct g dx := by
      calc dotProduct (G *ᵥ dx) (GInv *ᵥ g)
          = dotProduct g (GInv *ᵥ (G *ᵥ dx)) := by
            rw [hSymm.dotProduct_mulVec_comm, dotProduct_comm]
        _ = dotProduct g dx := by rw [hGInvGdx]
    have hexp : dotProduct (t • g + G *ᵥ dx) (t • (GInv *ᵥ g) + dx) =
        t ^ 2 * q + 2 * t * dotProduct g dx + dotProduct dx (G *ᵥ dx) := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hcross, dotProduct_comm (G *ᵥ dx) dx]
      ring
    rw [hexp] at hnonneg
    have ht2 : t ^ 2 * q = 2 * eps := by
      rw [sq, Real.mul_self_sqrt (div_nonneg (by positivity) hg.le), div_mul_cancel₀ _ hg.ne']
    have hbound : -2 * eps ≤ t * dotProduct g dx := by linarith
    have hdiv : -(2 * eps / t) ≤ dotProduct g dx := by
      have := (div_le_iff₀ ht_pos).mpr (show -(2 * eps) ≤ dotProduct g dx * t by linarith)
      rwa [neg_div] at this
    have hval : (2 * eps) / t = Real.sqrt (2 * eps * q) := by
      have hsq_eq : ((2 * eps) / t) ^ 2 = 2 * eps * q := by
        have ht_sq : t ^ 2 = 2 * eps / q :=
          Real.sq_sqrt (div_nonneg (by positivity) hg.le)
        rw [div_pow, ht_sq]
        field_simp [heps.ne', hg.ne']
      calc (2 * eps) / t
          = Real.sqrt (((2 * eps) / t) ^ 2) :=
            (Real.sqrt_sq (div_nonneg (by positivity) ht_pos.le)).symm
        _ = Real.sqrt (2 * eps * q) := by rw [hsq_eq]
    rwa [hval] at hdiv
  · rw [hstat.2.1]
    ring

end NaturalGradientOptimality

/-! ## Section 3: Specialization to Newton's Method -/

section ComparisonWithNewton

variable {n : ℕ}

/-- When the trust-region parameter equals `\epsilon = g^\intercal G^{-1} g` with `0 < \epsilon`,
the natural gradient displacement simplifies to the Newton step `-G^{-1} g`. -/
theorem naturalGradientStep_eq_neg_inv_mulVec_of_eps_eq (GInv : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) {eps : ℝ} (heps_eq : eps = dotProduct g (GInv *ᵥ g))
    (hpos : 0 < eps) :
    naturalGradientStep GInv g eps = -(GInv *ᵥ g) := by
  rw [naturalGradientStep_def, ← heps_eq, div_self hpos.ne', Real.sqrt_one, neg_one_smul]

/-- Under `\epsilon = g^\intercal G^{-1} g > 0`, updating `x` by `naturalGradientStep GInv g eps`
coincides with `newtonUpdate x GInv g`. -/
theorem naturalGradient_add_eq_newtonUpdate_of_eps_eq (x : Fin n → ℝ)
    (GInv : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) {eps : ℝ}
    (heps_eq : eps = dotProduct g (GInv *ᵥ g)) (hpos : 0 < eps) :
    x + naturalGradientStep GInv g eps = newtonUpdate x GInv g := by
  rw [naturalGradientStep_eq_neg_inv_mulVec_of_eps_eq GInv g heps_eq hpos, newtonUpdate_def,
    sub_eq_add_neg]

/-- When `\epsilon = g^\intercal G^{-1} g = 0` and `G^{-1} g = 0` (at an unconstrained stationary
point), `naturalGradientStep GInv g eps = -(G^{-1} g)` also holds, so the specialization holds for
every `0 ≤ \epsilon = g^\intercal G^{-1} g` under positive semidefinite symmetric `G^{-1}`. -/
theorem naturalGradientStep_eq_neg_inv_mulVec (GInv : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) {eps : ℝ} (heps_eq : eps = dotProduct g (GInv *ᵥ g))
    (hnonneg : 0 ≤ eps) (hzero : eps = 0 → GInv *ᵥ g = 0) :
    naturalGradientStep GInv g eps = -(GInv *ᵥ g) := by
  rcases eq_or_lt_of_le hnonneg with rfl | hpos
  · simp [naturalGradientStep_def, hzero rfl]
  · exact naturalGradientStep_eq_neg_inv_mulVec_of_eps_eq GInv g heps_eq hpos

/-- Updating `x` by `naturalGradientStep GInv g eps` at `\epsilon = g^\intercal G^{-1} g` coincides
with `newtonUpdate x GInv g`. -/
theorem naturalGradient_add_eq_newtonUpdate (x : Fin n → ℝ)
    (GInv : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) {eps : ℝ}
    (heps_eq : eps = dotProduct g (GInv *ᵥ g)) (hnonneg : 0 ≤ eps)
    (hzero : eps = 0 → GInv *ᵥ g = 0) :
    x + naturalGradientStep GInv g eps = newtonUpdate x GInv g := by
  rw [naturalGradientStep_eq_neg_inv_mulVec GInv g heps_eq hnonneg hzero, newtonUpdate_def,
    sub_eq_add_neg]

/-- Coordinate formula for one Newton update minimizing the KL divergence `D_{\mathrm{KL}}(x \Vert
\hat{x})`: for `x_i > 0` and `\hat{x}_i > 0`, the updated coordinate is
`x_i (1 - \ln(x_i / \hat{x}_i))`. -/
theorem newtonStep_kl_apply {x xHat : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hxHat : ∀ i, 0 < xHat i)
    (i : Fin n) :
    newtonUpdate x (klInvHessian x) (gradKlDivVec x xHat) i =
      x i * (1 - Real.log (x i / xHat i)) := by
  rw [newtonUpdate_def, klInvHessian_def, Pi.sub_apply, Matrix.mulVec_diagonal, gradKlDivVec_def,
    Real.log_div (hx i).ne' (hxHat i).ne']
  ring

end ComparisonWithNewton

/-! ## Section 4: Nonlinear CRN Counterexample (`2 X_1 ⇌ 3 X_2`) -/

section Counterexample

/-- Reversible nonlinear CRN `2 X_1 ⇌ 3 X_2` with `N_X = 2` species, `N_v = 2` complexes, `N_e = 1`
reversible reaction, and unit forward and reverse rate constants `k^+ = k^- = 1`. -/
def counterexampleCRN : HypergraphCRN 2 2 1 where
  gamma := ![![2, 0], ![0, 3]]
  head := fun _ ↦ 0
  tail := fun _ ↦ 1
  kPlus := fun _ ↦ 1
  kMinus := fun _ ↦ 1

theorem counterexampleCRN_def : counterexampleCRN =
    ⟨![![2, 0], ![0, 3]], fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩ := by rfl

/-- Initial concentration vector `x_{\mathrm{ini}} = [3/4, 11/8]^\intercal` for the two-species
nonlinear counterexample. -/
noncomputable def counterexampleXIni : Fin 2 → ℝ := ![3 / 4, 11 / 8]

theorem counterexampleXIni_def : counterexampleXIni = ![3 / 4, 11 / 8] := by rfl

@[simp, grind =]
theorem counterexampleXIni_apply (i : Fin 2) :
    counterexampleXIni i = (![3 / 4, 11 / 8] : Fin 2 → ℝ) i := by rfl

/-- Reference equilibrium concentration vector `\hat{x} = [1, 1]^\intercal` for the two-species
nonlinear counterexample. -/
def counterexampleXHat : Fin 2 → ℝ := ![1, 1]

theorem counterexampleXHat_def : counterexampleXHat = ![1, 1] := by rfl

@[simp, grind =]
theorem counterexampleXHat_apply (i : Fin 2) :
    counterexampleXHat i = (![1, 1] : Fin 2 → ℝ) i := by rfl

/-- Discretization time step `\Delta t = 10^{-4}` for the two-species nonlinear counterexample. -/
noncomputable def counterexampleDt : ℝ := 1 / 10000

theorem counterexampleDt_def : counterexampleDt = 1 / 10000 := by rfl

/-- Reaction order of `counterexampleCRN` (`2 X_1 ⇌ 3 X_2`) equals `3`. -/
theorem counterexampleCRN_reactionOrder : counterexampleCRN.reactionOrder = 3 := by decide

/-- `counterexampleCRN` has distinct head and tail hypervertices. -/
theorem counterexampleCRN_hasDistinctEndpoints : counterexampleCRN.HasDistinctEndpoints := by
  intro e; fin_cases e; decide

/-- `counterexampleCRN` has strictly positive forward and reverse reaction rates. -/
theorem counterexampleCRN_hasPosRates : counterexampleCRN.HasPosRates := by
  refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩ <;> (fin_cases e; norm_num [counterexampleCRN])

/-- `counterexampleCRN` satisfies detailed balance at `\hat{x} = [1, 1]^\intercal`. -/
theorem counterexampleCRN_satisfiesDetailedBalance :
    counterexampleCRN.SatisfiesDetailedBalance counterexampleXHat := by
  refine ⟨fun j ↦ ?_, fun e ↦ ?_⟩
  · fin_cases j <;> norm_num [counterexampleXHat]
  · fin_cases e
    simp [counterexampleCRN, Matrix.mulVec, dotProduct]

private lemma counterexampleXIni_pos : ∀ i : Fin 2, 0 < counterexampleXIni i := by
  intro i
  fin_cases i <;> norm_num [counterexampleXIni]

private lemma counterexampleXHat_pos : ∀ i : Fin 2, 0 < counterexampleXHat i := by
  intro i
  fin_cases i <;> norm_num [counterexampleXHat]

private lemma counterexample_creDrift_apply :
    counterexampleCRN.creDrift counterexampleXIni 0 = 1043 / 256 ∧
      counterexampleCRN.creDrift counterexampleXIni 1 = -3129 / 512 := by
  have hflux : counterexampleCRN.netFlux counterexampleXIni 0 = -1043 / 512 := by
    rw [HypergraphCRN.netFlux_def, HypergraphCRN.forwardFlux_def, HypergraphCRN.reverseFlux_def]
    simp only [Fin.sum_univ_two, Fin.isValue, HypergraphCRN.incidencePos_apply,
      HypergraphCRN.incidenceNeg_apply, HypergraphCRN.incidenceMatrix_apply,
      ODE.MassActionNetwork.complexMonomial_def, Fin.prod_univ_two,
      HypergraphCRN.forwardNetwork_def, counterexampleCRN, counterexampleXIni_apply]
    norm_num
  have hs0 : counterexampleCRN.stoichiometricMatrix 0 0 = -2 := by
    rw [HypergraphCRN.stoichiometricMatrix_apply]
    norm_num [counterexampleCRN]
  have hs1 : counterexampleCRN.stoichiometricMatrix 1 0 = 3 := by
    rw [HypergraphCRN.stoichiometricMatrix_apply]
    norm_num [counterexampleCRN]
  refine ⟨?_, ?_⟩
  · rw [HypergraphCRN.creDrift_def]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, hs0, hflux]
    norm_num
  · rw [HypergraphCRN.creDrift_def]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, hs1, hflux]
    norm_num

/-- For the reversible reaction `2 X_1 ⇌ 3 X_2` starting from `xIni = ![3/4, 11/8]` toward
`xHat = ![1, 1]` with `dt = 10⁻⁴`, one Newton iterate `xNewton1` stays strictly positive in every
species and achieves a strictly smaller KL divergence `D_{\mathrm{KL}}(xNewton1 \Vert \hat{x})`
than the discretized CRN Euler step `xIni + dt • creDrift xIni` (overshooting the single-step CRN
decrease). -/
theorem counterexample_newton_step_klDiv_lt_euler :
    let xNewton1 := newtonUpdate counterexampleXIni (klInvHessian counterexampleXIni)
      (gradKlDivVec counterexampleXIni counterexampleXHat)
    let xEuler := counterexampleXIni + counterexampleDt •
      counterexampleCRN.creDrift counterexampleXIni
    0 < xNewton1 0 ∧ 0 < xNewton1 1 ∧
      klDivVec xNewton1 counterexampleXHat < klDivVec xEuler counterexampleXHat := by
  intro xNewton1 xEuler
  have hxN0_eq : xNewton1 0 = (3 / 4 : ℝ) * (1 - Real.log (3 / 4)) := by
    have h := newtonStep_kl_apply counterexampleXIni_pos counterexampleXHat_pos 0
    simpa [xNewton1, counterexampleXIni, counterexampleXHat] using h
  have hxN1_eq : xNewton1 1 = (11 / 8 : ℝ) * (1 - Real.log (11 / 8)) := by
    have h := newtonStep_kl_apply counterexampleXIni_pos counterexampleXHat_pos 1
    simpa [xNewton1, counterexampleXIni, counterexampleXHat] using h
  have hlog34_lo : -(1 / 3 : ℝ) ≤ Real.log (3 / 4) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
    norm_num at h
    exact h
  have hlog34_hi : Real.log (3 / 4) ≤ -(1 / 4 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
    norm_num at h
    exact h
  have hlog118_lo : (3 / 11 : ℝ) ≤ Real.log (11 / 8) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 11 / 8)
    norm_num at h
    exact h
  have hlog118_hi : Real.log (11 / 8) ≤ (3 / 8 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 8)
    norm_num at h
    exact h
  have hxN0_lo : (15 / 16 : ℝ) ≤ xNewton1 0 := by rw [hxN0_eq]; linarith
  have hxN0_hi : xNewton1 0 ≤ 1 := by rw [hxN0_eq]; linarith
  have hxN1_lo : (55 / 64 : ℝ) ≤ xNewton1 1 := by rw [hxN1_eq]; linarith
  have hxN1_hi : xNewton1 1 ≤ 1 := by rw [hxN1_eq]; linarith
  refine ⟨by linarith, by linarith, ?_⟩
  have hklN0 : Optimization.klDivergenceScalar (xNewton1 0) 1 ≤ 1 / 440 := by
    have hq := Optimization.klDivergenceScalar_le_half_inv_mul_sq
      (m := 55 / 64) (a := xNewton1 0) (b := 1)
      (by norm_num) (by linarith) (by norm_num)
    have hsq : (1 - xNewton1 0) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hklN1 : Optimization.klDivergenceScalar (xNewton1 1) 1 ≤ 81 / 7040 := by
    have hq := Optimization.klDivergenceScalar_le_half_inv_mul_sq
      (m := 55 / 64) (a := xNewton1 1) (b := 1)
      (by norm_num) hxN1_lo (by norm_num)
    have hsq : (1 - xNewton1 1) ^ 2 ≤ (9 / 64 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hklN : klDivVec xNewton1 counterexampleXHat ≤ 97 / 7040 := by
    rw [klDivVec_def, Fin.sum_univ_two]
    simp only [Fin.isValue, counterexampleXHat, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hdr := counterexample_creDrift_apply
  have hxE0_eq : xEuler 0 = 1921043 / 2560000 := by
    change counterexampleXIni 0 + counterexampleDt *
      counterexampleCRN.creDrift counterexampleXIni 0 = _
    rw [hdr.1, counterexampleXIni_def, counterexampleDt_def]
    norm_num
  have hxE1_eq : xEuler 1 = 7036871 / 5120000 := by
    change counterexampleXIni 1 + counterexampleDt *
      counterexampleCRN.creDrift counterexampleXIni 1 = _
    rw [hdr.2, counterexampleXIni_def, counterexampleDt_def]
    norm_num
  have hklE0 : (3 / 100 : ℝ) ≤ Optimization.klDivergenceScalar (xEuler 0) 1 := by
    have hq := Optimization.klDivergenceScalar_ge_half_inv_mul_sq
      (M := 1) (a := xEuler 0) (b := 1)
      (by rw [hxE0_eq]; norm_num) (by rw [hxE0_eq]; norm_num) (by norm_num) (by norm_num)
    have hnum : (3 / 100 : ℝ) ≤ (1⁻¹ / 2) * (1 - xEuler 0) ^ 2 := by
      rw [hxE0_eq]; norm_num
    exact hnum.trans hq
  have hklE1 : (4 / 100 : ℝ) ≤ Optimization.klDivergenceScalar (xEuler 1) 1 := by
    have hq := Optimization.klDivergenceScalar_ge_half_inv_mul_sq
      (M := 3 / 2) (a := xEuler 1) (b := 1)
      (by rw [hxE1_eq]; norm_num) (by rw [hxE1_eq]; norm_num) (by norm_num) (by norm_num)
    have hnum : (4 / 100 : ℝ) ≤ ((3 / 2 : ℝ)⁻¹ / 2) * (1 - xEuler 1) ^ 2 := by
      rw [hxE1_eq]; norm_num
    exact hnum.trans hq
  have hklE : (7 / 100 : ℝ) ≤ klDivVec xEuler counterexampleXHat := by
    rw [klDivVec_def, Fin.sum_univ_two]
    simp only [Fin.isValue, counterexampleXHat, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  linarith

/-- Comparison at time `t = 1` for the Section III.B counterexample `2 X_1 ⇌ 3 X_2` (Fig. 1):
along any trajectory `x : ℝ → Fin 2 → ℝ` solving the chemical rate equation
`\dot{x}(t) = S j(x(t))` on `[0, 1]` from `x(0) = x_{\mathrm{ini}} = [3/4, 11/8]^\intercal`,
the first Newton iterate `x_{\mathrm{N}, 1}` fails to stay below the CRN divergence at `t = 1`:
`D_{\mathrm{KL}}(x(1) \Vert \hat{x}) < D_{\mathrm{KL}}(x_{\mathrm{N}, 1} \Vert \hat{x})`,
with `D_{\mathrm{KL}}(x(1) \Vert \hat{x}) ≤ 1 / 300000 < 81 / 46208 ≤
D_{\mathrm{KL}}(x_{\mathrm{N}, 1} \Vert \hat{x})`. -/
theorem counterexample_cre_solution_klDiv_lt_newton_step (x : ℝ → Fin 2 → ℝ)
    (hx0 : x 0 = counterexampleXIni)
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ x τ 0) (counterexampleCRN.creDrift (x t) 0) t ∧
      HasDerivAt (fun τ ↦ x τ 1) (counterexampleCRN.creDrift (x t) 1) t) :
    let xNewton1 := newtonUpdate counterexampleXIni (klInvHessian counterexampleXIni)
      (gradKlDivVec counterexampleXIni counterexampleXHat)
    klDivVec (x 1) counterexampleXHat < klDivVec xNewton1 counterexampleXHat := by
  intro xNewton1
  have hlog_ge : ∀ {u : ℝ}, 1 ≤ u → 2 * (u - 1) / (u + 1) ≤ Real.log u := by
    intro u hu
    let g : ℝ → ℝ := fun s ↦ Real.log s - 2 * (s - 1) / (s + 1)
    have hg0 : g 1 = 0 := by simp [g]
    have hg_deriv : ∀ s ∈ Set.Ici (1 : ℝ),
        HasDerivAt g (s⁻¹ - 4 / (s + 1) ^ 2) s := by
      intro s hs
      have hs0 : s ≠ 0 := by linarith [Set.mem_Ici.mp hs]
      have hs1 : s + 1 ≠ 0 := by linarith [Set.mem_Ici.mp hs]
      have hnum : HasDerivAt (fun t : ℝ ↦ 2 * (t - 1)) 2 s := by
        simpa using ((hasDerivAt_id s).sub_const 1).const_mul (2 : ℝ)
      have hden : HasDerivAt (fun t : ℝ ↦ t + 1) 1 s := (hasDerivAt_id s).add_const 1
      have hq' : HasDerivAt (fun t : ℝ ↦ 2 * (t - 1) / (t + 1)) (4 / (s + 1) ^ 2) s := by
        convert hnum.div hden hs1 using 1
        field_simp [hs1]
        ring
      exact (Real.hasDerivAt_log hs0).sub hq'
    have hg_nonneg : ∀ s ∈ Set.Ici (1 : ℝ), 0 ≤ s⁻¹ - 4 / (s + 1) ^ 2 := by
      intro s hs
      have hs_pos : 0 < s := by linarith [Set.mem_Ici.mp hs]
      have hs1_pos : 0 < s + 1 := by linarith
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      calc 4 ≤ 4 + (s - 1) ^ 2 / s := le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hs_pos.le)
        _ = (s + 1) ^ 2 * s⁻¹ := by field_simp [hs_pos.ne']; ring
        _ = s⁻¹ * (s + 1) ^ 2 := mul_comm _ _
    have hmono : MonotoneOn g (Set.Ici (1 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
      · intro s hs
        exact (hg_deriv s hs).continuousAt.continuousWithinAt
      · intro s hs
        exact (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hg_deriv s (interior_subset hs)).deriv]
        exact hg_nonneg s (interior_subset hs)
    have hge := hmono (show (1 : ℝ) ∈ Set.Ici (1 : ℝ) by norm_num) hu hu
    rw [hg0] at hge
    exact sub_nonneg.mp hge
  have hxN1_eq : xNewton1 1 = (11 / 8 : ℝ) * (1 - Real.log (11 / 8)) := by
    have h := newtonStep_kl_apply counterexampleXIni_pos counterexampleXHat_pos 1
    simpa [xNewton1, counterexampleXIni, counterexampleXHat] using h
  have hlog118_lo : (6 / 19 : ℝ) ≤ Real.log (11 / 8) := by
    have h := hlog_ge (by norm_num : (1 : ℝ) ≤ 11 / 8)
    norm_num at h
    exact h
  have hlog118_hi : Real.log (11 / 8) ≤ 3 / 8 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 8)
    norm_num at h
    exact h
  have hxN1_lo : 55 / 64 ≤ xNewton1 1 := by rw [hxN1_eq]; linarith
  have hxN1_hi : xNewton1 1 ≤ 143 / 152 := by rw [hxN1_eq]; linarith
  have hklN0_nn : 0 ≤ Optimization.klDivergenceScalar (xNewton1 0) 1 := by
    have hxN0_eq : xNewton1 0 = (3 / 4 : ℝ) * (1 - Real.log (3 / 4)) := by
      have h := newtonStep_kl_apply counterexampleXIni_pos counterexampleXHat_pos 0
      simpa [xNewton1, counterexampleXIni, counterexampleXHat] using h
    have hlog34_hi : Real.log (3 / 4) ≤ -(1 / 4 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
      norm_num at h
      exact h
    exact Optimization.klDivergenceScalar_nonneg (by rw [hxN0_eq]; linarith) (by norm_num)
  have hklN1_lo : 81 / 46208 ≤ Optimization.klDivergenceScalar (xNewton1 1) 1 := by
    have hq := Optimization.klDivergenceScalar_ge_half_inv_mul_sq
      (M := 1) (a := xNewton1 1) (b := 1)
      (by linarith) (by linarith) (by norm_num) (by norm_num)
    have hsq : (9 / 152 : ℝ) ^ 2 ≤ (1 - xNewton1 1) ^ 2 := by nlinarith
    nlinarith
  have hklN_lo : 81 / 46208 ≤ klDivVec xNewton1 counterexampleXHat := by
    rw [klDivVec_def, Fin.sum_univ_two]
    simp only [Fin.isValue, counterexampleXHat, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hdrift : ∀ z : Fin 2 → ℝ,
      counterexampleCRN.creDrift z 0 = -2 * ((z 0) ^ 2 - (z 1) ^ 3) ∧
      counterexampleCRN.creDrift z 1 = 3 * ((z 0) ^ 2 - (z 1) ^ 3) := by
    intro z
    have hflux : counterexampleCRN.netFlux z 0 = (z 0) ^ 2 - (z 1) ^ 3 := by
      rw [HypergraphCRN.netFlux_def, HypergraphCRN.forwardFlux_def, HypergraphCRN.reverseFlux_def]
      simp only [Fin.sum_univ_two, Fin.isValue, HypergraphCRN.incidencePos_apply,
        HypergraphCRN.incidenceNeg_apply, HypergraphCRN.incidenceMatrix_apply,
        ODE.MassActionNetwork.complexMonomial_def, Fin.prod_univ_two,
        HypergraphCRN.forwardNetwork_def, counterexampleCRN]
      norm_num
    have hs0 : counterexampleCRN.stoichiometricMatrix 0 0 = -2 := by
      rw [HypergraphCRN.stoichiometricMatrix_apply]; norm_num [counterexampleCRN]
    have hs1 : counterexampleCRN.stoichiometricMatrix 1 0 = 3 := by
      rw [HypergraphCRN.stoichiometricMatrix_apply]; norm_num [counterexampleCRN]
    refine ⟨?_, ?_⟩
    · rw [HypergraphCRN.creDrift_def]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, hs0, hflux]
    · rw [HypergraphCRN.creDrift_def]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, hs1, hflux]
  let c : ℝ → ℝ := fun t ↦ 3 * x t 0 + 2 * x t 1 - 5
  have hc0 : c 0 = 0 := by
    simp only [c, hx0, counterexampleXIni_apply]
    norm_num
  have hcd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt c 0 t := by
    intro t ht
    obtain ⟨hd0, hd1⟩ := hode t ht
    have hlin := ((hd0.const_mul 3).add (hd1.const_mul 2)).sub_const 5
    have hzero : 3 * counterexampleCRN.creDrift (x t) 0 +
        2 * counterexampleCRN.creDrift (x t) 1 = 0 := by
      rw [(hdrift (x t)).1, (hdrift (x t)).2]
      ring
    simpa [c, hzero] using hlin
  have hc_mono : MonotoneOn c (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · intro t ht; exact (hcd t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hcd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [(hcd t (interior_subset ht)).deriv]
  have hc_anti : AntitoneOn c (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · intro t ht; exact (hcd t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hcd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [(hcd t (interior_subset ht)).deriv]
  have hc_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, c t = 0 := fun t ht ↦ by
    have h1 := hc_mono ⟨le_rfl, zero_le_one⟩ ht ht.1
    have h2 := hc_anti ⟨le_rfl, zero_le_one⟩ ht ht.1
    linarith [hc0]
  let u : ℝ → ℝ := fun t ↦ (1 - x t 0) / 2
  have hu_coord : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      x t 0 = 1 - 2 * u t ∧ x t 1 = 1 + 3 * u t := by
    intro t ht
    have hct := hc_const t ht
    dsimp [c] at hct
    dsimp [u]
    refine ⟨by ring, by linarith⟩
  let E : ℝ → ℝ := fun t ↦ Real.exp (16 * t) * (u t) ^ 2
  have hE_anti : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt E (Real.exp (16 * t) * (-2 * (5 + 23 * u t + 27 * (u t) ^ 2) * (u t) ^ 2)) t := by
    intro t ht
    obtain ⟨hd0, _⟩ := hode t ht
    have hu_deriv : HasDerivAt u ((x t 0) ^ 2 - (x t 1) ^ 3) t := by
      have hlin := ((hasDerivAt_const t (1 : ℝ)).sub hd0).div_const 2
      have h0d := (hdrift (x t)).1
      convert hlin using 1
      rw [h0d]
      ring
    have hx_eq := hu_coord t ht
    have hu_poly : (x t 0) ^ 2 - (x t 1) ^ 3 =
        -(13 + 23 * u t + 27 * (u t) ^ 2) * u t := by
      rw [hx_eq.1, hx_eq.2]
      ring
    have hexp_d : HasDerivAt (fun τ ↦ Real.exp (16 * τ)) (16 * Real.exp (16 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (16 : ℝ)).exp
    have husq_d : HasDerivAt (fun τ ↦ (u τ) ^ 2)
        (2 * u t * ((x t 0) ^ 2 - (x t 1) ^ 3)) t := by
      convert hu_deriv.pow 2 using 1
      ring
    convert hexp_d.mul husq_d using 1
    rw [hu_poly]
    ring
  have hpoly_nn : ∀ r : ℝ, 0 ≤ 5 + 23 * r + 27 * r ^ 2 := fun r ↦ by
    nlinarith [sq_nonneg (27 * r + 23 / 2)]
  have hE_antitone : AntitoneOn E (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · intro t ht; exact (hE_anti t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hE_anti t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hE_anti t (interior_subset ht)).deriv]
      have hp := hpoly_nn (u t)
      have hexp := (Real.exp_pos (16 * t)).le
      have hsq := sq_nonneg (u t)
      have hneg : -2 * (5 + 23 * u t + 27 * (u t) ^ 2) * (u t) ^ 2 ≤ 0 := by
        nlinarith [mul_nonneg hp hsq]
      exact mul_nonpos_of_nonneg_of_nonpos hexp hneg
  have hu0 : u 0 = 1 / 8 := by
    simp only [u, hx0, counterexampleXIni_apply]
    norm_num
  have hE_le_any : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (u t) ^ 2 ≤ (1 / 64 : ℝ) * Real.exp (-(16 * t)) := by
    intro t ht
    have hE := hE_antitone ⟨le_rfl, zero_le_one⟩ ht ht.1
    simp only [E, mul_zero, Real.exp_zero, one_mul, hu0] at hE
    have hexp_pos : 0 < Real.exp (16 * t) := Real.exp_pos _
    rw [Real.exp_neg]
    have hdiv := (le_div_iff₀' hexp_pos).mpr
      (show Real.exp (16 * t) * (u t) ^ 2 ≤ 1 / 64 by linarith)
    simpa [div_eq_mul_inv] using hdiv
  have hu_abs_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, |u t| ≤ 1 / 8 := by
    intro t ht
    have h1 := hE_le_any t ht
    have hexp1 : Real.exp (-(16 * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have hsq : (u t) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))
  have hu1_sq : (u 1) ^ 2 ≤ 1 / 4194304 := by
    have h1 := hE_le_any 1 ⟨zero_le_one, le_rfl⟩
    have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hexp16 : (65536 : ℝ) ≤ Real.exp 16 := by
      calc (65536 : ℝ) = (2 : ℝ) ^ (16 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (16 : ℕ) := pow_le_pow_left₀ (by norm_num) hexp2 16
        _ = Real.exp 16 := by rw [← Real.exp_nat_mul]; norm_num
    have hinv : Real.exp (-(16 * 1)) ≤ 1 / 65536 := by
      rw [mul_one, Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hexp16
    nlinarith
  have hx1_coord := hu_coord 1 ⟨zero_le_one, le_rfl⟩
  have hu1_bound := abs_le.mp (hu_abs_le 1 ⟨zero_le_one, le_rfl⟩)
  have hx10_lo : 3 / 4 ≤ x 1 0 := by rw [hx1_coord.1]; linarith
  have hx11_lo : 5 / 8 ≤ x 1 1 := by rw [hx1_coord.2]; linarith
  have hkl10 : Optimization.klDivergenceScalar (x 1 0) 1 ≤ (16 / 5 : ℝ) * (u 1) ^ 2 := by
    have hq := Optimization.klDivergenceScalar_le_half_inv_mul_sq
      (m := 5 / 8) (a := x 1 0) (b := 1) (by norm_num) (by linarith) (by norm_num)
    have hdiff : (1 - x 1 0) ^ 2 = 4 * (u 1) ^ 2 := by rw [hx1_coord.1]; ring
    nlinarith
  have hkl11 : Optimization.klDivergenceScalar (x 1 1) 1 ≤ (36 / 5 : ℝ) * (u 1) ^ 2 := by
    have hq := Optimization.klDivergenceScalar_le_half_inv_mul_sq
      (m := 5 / 8) (a := x 1 1) (b := 1) (by norm_num) hx11_lo (by norm_num)
    have hdiff : (1 - x 1 1) ^ 2 = 9 * (u 1) ^ 2 := by rw [hx1_coord.2]; ring
    nlinarith
  have hkl1_hi : klDivVec (x 1) counterexampleXHat ≤ 1 / 300000 := by
    rw [klDivVec_def, Fin.sum_univ_two]
    simp only [Fin.isValue, counterexampleXHat, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  linarith

end Counterexample

end Papers.arxiv_2309_10334
