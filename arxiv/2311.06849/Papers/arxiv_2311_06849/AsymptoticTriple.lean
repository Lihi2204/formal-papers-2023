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

public import Papers.arxiv_2311_06849.Defs
public import Papers.arxiv_2311_06849.Preliminaries
public import Papers.arxiv_2311_06849.BoundaryLayerODE
public import Papers.arxiv_2311_06849.SturmLiouvilleExistence
public import Papers.arxiv_2311_06849.SturmLiouvilleComplex
public import Papers.arxiv_2311_06849.AsymptoticLayerIter

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Analytic Regularity of the Asymptotic Triple (Theorem 5 and Corollary 6)

This module constructs the coupled asymptotic triple $(U_j, \tilde{U}_j, \hat{U}_j)_{j \ge 0}$
of Table 1 (`\label{eq:Uj}`-`\label{bc_ij}`) for `IsModelBVPData`, proves its simultaneous
analytic derivative growth and exponential boundary-layer decay estimates (`thm_main0`,
`\label{thm:main0}`), and deduces the differentiated boundary-layer decay corollary (`cor_BLn`,
`\label{cor_BLn}` and generic `cor_BLn_single`).

## Main declarations

- `cor_BLn_single`: generic Cauchy derivative and exponential decay bound for an entire
  boundary-layer function.
- `exists_asymptoticTriple_regularity`: combined inductive construction and regularity theorem
  for `(U, Utilde, Uhat)` (both within-interval and global `iteratedDeriv` estimates, realness on
  `ℝ`, and `4 / √(α 0) < a`, `4 / √(α 1) < a`).
- `thm_main0`: Theorem 5 (`\label{thm:main0}`).
- `cor_BLn`: Corollary 6 (`\label{cor_BLn}`).

## Source correspondence

- `thm_main0`: Section 3.2, Theorem 5 (`\label{thm:main0}`).
- `cor_BLn`, `cor_BLn_single`: Section 3.2, Corollary 6 (`\label{cor_BLn}`).
-/

namespace Papers.arxiv_2311_06849

open scoped BigOperators ContDiff NNReal Topology
open Filter Metric Set

public section

/-! ### Section 1: Generic Boundary-Layer Derivative and Decay Corollary (`cor_BLn_single`) -/

/-- Generic Cauchy derivative and exponential decay estimate for an entire boundary-layer function
satisfying the complex weighted bound of Theorem `\label{thm:main0}`. -/
theorem cor_BLn_single {j : ℕ} (hj : 1 ≤ j) {C γ a α₀ : ℝ}
    (hC : 0 < C) (hγ : 0 < γ) (ha : 1 < a) (hα₀ : 0 < α₀)
    (haα : 4 / Real.sqrt α₀ < a) {W : ℂ → ℂ} (hW : Differentiable ℂ W)
    (hbound : ∀ z : ℂ, ‖W z‖ ≤ C * γ ^ j * (1 / ((j - 1).factorial : ℝ)) *
      (a * (j : ℝ) + ‖z‖) ^ (2 * (j - 1)) * Real.exp (-Real.sqrt α₀ * z.re))
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    let κ := Real.sqrt α₀
    let K_bl := κ * Real.exp (1 + 2 / (a * κ))
    let C_bl := C * Real.exp (1 + 2 / (a * κ)) / (a ^ 2 * Real.exp 1)
    ‖iteratedDeriv n W (x : ℂ)‖ ≤
      C_bl * K_bl ^ n * (a ^ 2 * Real.exp 1 * γ) ^ j * (j : ℝ) ^ (j - 1) *
        Real.exp (-(κ / 2) * x) := by
  intro κ K_bl C_bl
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hα₀
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound' : ∀ z : ℂ, ‖W z‖ ≤ C * γ ^ j / ((j - 1).factorial : ℝ) *
      (a * (j : ℝ) + ‖z‖) ^ (2 * (j - 1)) * Real.exp (-((κ : ℂ) * z).re) := fun z ↦ by
    have hre : -((κ : ℂ) * z).re = -Real.sqrt α₀ * z.re := by simp [κ, neg_mul]
    rw [hre, div_eq_mul_one_div (C * γ ^ j)]
    exact hbound z
  have hcauchy := lem_V_of_nonneg hj hα₀ hC.le hγ.le (by positivity) hW hbound' n (x : ℂ)
  rw [show ‖(x : ℂ)‖ = x by rw [Complex.norm_real, Real.norm_of_nonneg hx],
    show -((Real.sqrt α₀ : ℂ) * (x : ℂ)).re = -κ * x by simp [κ]] at hcauchy
  have hfac_n : (n.factorial : ℝ) / ((n + 1 : ℕ) : ℝ) ^ n ≤ 1 :=
    (div_le_one (by positivity)).mpr (nat_factorial_le_pow_succ n)
  set m : ℕ := 2 * (j - 1)
  set A : ℝ := a * (j : ℝ) + (n + 1 : ℝ) / κ
  have hA_pos : 0 < A := by positivity
  have hm_le : (m : ℝ) ≤ 2 * (j : ℝ) := by
    calc (m : ℝ) = 2 * ((j - 1 : ℕ) : ℝ) := by dsimp [m]; push_cast; ring
      _ ≤ 2 * (j : ℝ) := by gcongr; exact_mod_cast Nat.sub_le j 1
  have hm_div_A : (m : ℝ) / A ≤ κ / 2 := by
    rw [div_le_div_iff₀ hA_pos zero_lt_two]
    have h4_le : 4 * (j : ℝ) ≤ κ * (a * (j : ℝ)) := by
      have h4a : 4 ≤ a * κ := by linarith [(div_lt_iff₀ hκ_pos).mp haα]
      nlinarith
    have hκ_le : κ * (a * (j : ℝ)) ≤ κ * A := by
      dsimp [A]; nlinarith [show (0 : ℝ) ≤ (n + 1 : ℝ) / κ by positivity]
    linarith
  have hAx_pow : (A + x) ^ m ≤ A ^ m * Real.exp ((κ / 2) * x) := by
    have h1 : 1 + x / A ≤ Real.exp (x / A) := by
      simpa [add_comm] using Real.add_one_le_exp (x / A)
    have h2 : (1 + x / A) ^ m ≤ Real.exp ((m : ℝ) * x / A) :=
      (pow_le_pow_left₀ (by positivity) h1 m).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
    have h3 : (m : ℝ) * x / A ≤ (κ / 2) * x := by
      rw [show (m : ℝ) * x / A = ((m : ℝ) / A) * x by ring]
      exact mul_le_mul_of_nonneg_right hm_div_A hx
    calc (A + x) ^ m = A ^ m * (1 + x / A) ^ m := by
          rw [← mul_pow]; congr 1; field_simp [hA_pos.ne']
      _ ≤ A ^ m * Real.exp ((m : ℝ) * x / A) := by gcongr
      _ ≤ A ^ m * Real.exp ((κ / 2) * x) := by gcongr
  have hA_pow : A ^ m ≤
      a ^ m * (j : ℝ) ^ m * Real.exp (2 / (a * κ)) * (Real.exp (2 / (a * κ))) ^ n := by
    have h1 : 1 + (n + 1 : ℝ) / (a * κ * (j : ℝ)) ≤
        Real.exp ((n + 1 : ℝ) / (a * κ * (j : ℝ))) := by
      simpa [add_comm] using Real.add_one_le_exp ((n + 1 : ℝ) / (a * κ * (j : ℝ)))
    have h2 : (1 + (n + 1 : ℝ) / (a * κ * (j : ℝ))) ^ m ≤
        Real.exp ((m : ℝ) * (n + 1 : ℝ) / (a * κ * (j : ℝ))) :=
      (pow_le_pow_left₀ (by positivity) h1 m).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
    have h3 : (m : ℝ) * (n + 1 : ℝ) / (a * κ * (j : ℝ)) ≤ 2 * (n + 1 : ℝ) / (a * κ) := by
      rw [show (m : ℝ) * (n + 1 : ℝ) / (a * κ * (j : ℝ)) =
          ((m : ℝ) / (j : ℝ)) * ((n + 1 : ℝ) / (a * κ)) by
        field_simp [ha_pos.ne', hκ_pos.ne', hj_pos.ne']]
      rw [show 2 * (n + 1 : ℝ) / (a * κ) = 2 * ((n + 1 : ℝ) / (a * κ)) by ring]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hj_pos).mpr hm_le) (by positivity)
    have hexp_split : Real.exp (2 * (n + 1 : ℝ) / (a * κ)) =
        Real.exp (2 / (a * κ)) * (Real.exp (2 / (a * κ))) ^ n := by
      rw [show 2 * (n + 1 : ℝ) / (a * κ) = 2 / (a * κ) + (n : ℝ) * (2 / (a * κ)) by ring,
        Real.exp_add, Real.exp_nat_mul]
    calc A ^ m = a ^ m * (j : ℝ) ^ m * (1 + (n + 1 : ℝ) / (a * κ * (j : ℝ))) ^ m := by
          rw [← mul_pow, ← mul_pow]; congr 1; dsimp [A]
          field_simp [ha_pos.ne', hκ_pos.ne', hj_pos.ne']
      _ ≤ a ^ m * (j : ℝ) ^ m * Real.exp ((m : ℝ) * (n + 1 : ℝ) / (a * κ * (j : ℝ))) := by gcongr
      _ ≤ a ^ m * (j : ℝ) ^ m * Real.exp (2 * (n + 1 : ℝ) / (a * κ)) := by gcongr
      _ = a ^ m * (j : ℝ) ^ m * Real.exp (2 / (a * κ)) * (Real.exp (2 / (a * κ))) ^ n := by
          rw [hexp_split]; ring
  have hstirling := stirling_boundary_bound hj
  have hexp_n1 : Real.exp ((n : ℝ) + 1) = Real.exp 1 * (Real.exp 1) ^ n := by
    rw [add_comm, Real.exp_add, ← Real.exp_nat_mul, mul_one]
  have hexp_j : Real.exp 1 * Real.exp ((j : ℝ) - 1) = (Real.exp 1) ^ j := by
    rw [← Real.exp_add, show 1 + ((j : ℝ) - 1) = (j : ℝ) * 1 by ring, Real.exp_nat_mul]
  have ha_pow_j : a ^ m = (a ^ 2) ^ j / a ^ 2 := by
    have hm_add : m + 2 = 2 * j := by dsimp [m]; omega
    rw [← pow_mul, ← hm_add, pow_add]; field_simp [ha_pos.ne']
  have hexp_K : Real.exp 1 * Real.exp (2 / (a * κ)) = Real.exp (1 + 2 / (a * κ)) :=
    (Real.exp_add _ _).symm
  have hexp_Kn : (Real.exp 1) ^ n * (Real.exp (2 / (a * κ))) ^ n =
      (Real.exp (1 + 2 / (a * κ))) ^ n := by rw [← mul_pow, hexp_K]
  have hexp_x : Real.exp (-κ * x) * Real.exp ((κ / 2) * x) = Real.exp (-(κ / 2) * x) := by
    rw [← Real.exp_add]; ring_nf
  have hK_pow : K_bl ^ n = κ ^ n * (Real.exp (1 + 2 / (a * κ))) ^ n := by dsimp [K_bl]; rw [mul_pow]
  have hmain_step : C * (κ ^ n * (n.factorial : ℝ) * Real.exp ((n : ℝ) + 1) /
      ((n + 1 : ℕ) : ℝ) ^ n) * (γ ^ j / ((j - 1).factorial : ℝ)) *
      Real.exp (-κ * x) * (A + x) ^ m ≤
      C * (κ ^ n * Real.exp 1 * (Real.exp 1) ^ n) * (γ ^ j / ((j - 1).factorial : ℝ)) *
      Real.exp (-κ * x) * (A ^ m * Real.exp ((κ / 2) * x)) := by
    have hcoeff : κ ^ n * (n.factorial : ℝ) * Real.exp ((n : ℝ) + 1) /
        ((n + 1 : ℕ) : ℝ) ^ n ≤ κ ^ n * Real.exp 1 * (Real.exp 1) ^ n := by
      rw [hexp_n1, show κ ^ n * (n.factorial : ℝ) * (Real.exp 1 * (Real.exp 1) ^ n) /
          ((n + 1 : ℕ) : ℝ) ^ n = (κ ^ n * Real.exp 1 * (Real.exp 1) ^ n) *
            ((n.factorial : ℝ) / ((n + 1 : ℕ) : ℝ) ^ n) by ring]
      exact mul_le_of_le_one_right (by positivity) hfac_n
    gcongr
  refine hcauchy.trans (hmain_step.trans ?_)
  calc C * (κ ^ n * Real.exp 1 * (Real.exp 1) ^ n) * (γ ^ j / ((j - 1).factorial : ℝ)) *
        Real.exp (-κ * x) * (A ^ m * Real.exp ((κ / 2) * x))
      ≤ C * (κ ^ n * Real.exp 1 * (Real.exp 1) ^ n) * (γ ^ j / ((j - 1).factorial : ℝ)) *
          Real.exp (-κ * x) * ((a ^ m * (j : ℝ) ^ m * Real.exp (2 / (a * κ)) *
            (Real.exp (2 / (a * κ))) ^ n) * Real.exp ((κ / 2) * x)) := by gcongr
    _ = C * Real.exp (1 + 2 / (a * κ)) * (κ ^ n * (Real.exp (1 + 2 / (a * κ))) ^ n) *
          a ^ m * γ ^ j * ((j : ℝ) ^ m / ((j - 1).factorial : ℝ)) *
          Real.exp (-(κ / 2) * x) := by rw [← hexp_x, ← hexp_Kn, ← hexp_K]; ring
    _ ≤ C * Real.exp (1 + 2 / (a * κ)) * K_bl ^ n * ((a ^ 2) ^ j / a ^ 2) * γ ^ j *
          (Real.exp ((j : ℝ) - 1) * (j : ℝ) ^ (j - 1)) * Real.exp (-(κ / 2) * x) := by
        rw [hK_pow, ha_pow_j]; gcongr
    _ = C_bl * K_bl ^ n * ((a ^ 2) ^ j * (Real.exp 1 * Real.exp ((j : ℝ) - 1)) * γ ^ j) *
          (j : ℝ) ^ (j - 1) * Real.exp (-(κ / 2) * x) := by
        dsimp [C_bl]; field_simp [ha_pos.ne', (Real.exp_pos 1).ne']
    _ = C_bl * K_bl ^ n * (a ^ 2 * Real.exp 1 * γ) ^ j * (j : ℝ) ^ (j - 1) *
          Real.exp (-(κ / 2) * x) := by rw [hexp_j, ← mul_pow, ← mul_pow]

/-! ### Section 2: Inductive Construction of `(U, Utilde, Uhat)` (`thm_main0`, `cor_BLn`) -/

private structure StepCtx where
  α : ℝ → ℝ
  β : ℝ → ℝ
  f : ℝ → ℝ
  Cα : ℝ
  γα : ℝ
  Cβ : ℝ
  γβ : ℝ
  Cf : ℝ
  γf : ℝ
  αmin : ℝ
  R₀ : ℝ
  C_base : ℝ
  C_step : ℝ
  a : ℝ
  γstar : ℝ
  C : ℝ
  K : ℝ
  V : ℕ → ℝ → ℝ
  hCα : 0 < Cα
  hγα : 0 < γα
  hCβ : 0 < Cβ
  hγβ : 0 < γβ
  hCf : 0 < Cf
  hγf : 0 < γf
  hα : IsAnalyticBoundOnI α Cα γα
  hβ : IsAnalyticBoundOnI β Cβ γβ
  hf : IsAnalyticBoundOnI f Cf γf
  hαmin : 0 < αmin
  hα_lb : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x
  hβ_lb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x
  hR₀ : 0 < R₀
  hC_base : 0 < C_base
  hC_step : 0 < C_step
  ha_gt1 : 1 < a
  hγstar_gt1 : 1 < γstar
  hC_gt1 : 1 < C
  hK_gt1 : 1 < K
  hK_R₀ : Real.exp 1 / R₀ ≤ K
  ha_κL : 4 / Real.sqrt (α 0) < a
  ha_κR : 4 / Real.sqrt (α 1) < a
  hγα_s : 4 * γα ≤ γstar
  hγβ_s : 2 * γβ ≤ γstar
  hC_base_a : 8 * Real.exp 1 * C_base ≤ a ^ 2
  hC_step_a : 32 * C_step * (Real.exp 1) ^ 2 / R₀ ^ 2 ≤ a ^ 4
  hγ_greenL : max (9 / (2 * (Real.sqrt (α 0)) ^ 3)) 1 *
      ((4 * Real.exp 3 / 9 * (Real.sqrt (α 0)) ^ 2 * Cα * γα +
        2 * Real.exp 2 * Real.sqrt (α 0) * Cα * γα + 2 * Cβ) / 2 + K / Real.sqrt (α 0)) ≤ γstar
  hγ_greenR : max (9 / (2 * (Real.sqrt (α 1)) ^ 3)) 1 *
      ((4 * Real.exp 3 / 9 * (Real.sqrt (α 1)) ^ 2 * Cα * γα +
        2 * Real.exp 2 * Real.sqrt (α 1) * Cα * γα + 2 * Cβ) / 2 + K / Real.sqrt (α 1)) ≤ γstar
  hbase : ∀ (g : ℝ → ℝ) (g_ext : ℂ → ℂ) (w : ℝ → ℝ) (Mg : ℝ),
    0 ≤ Mg → ContDiffOn ℝ ⊤ g (Icc 0 1) → ContDiffOn ℝ ⊤ w (Icc 0 1) →
    (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = g x) →
    DifferentiableOn ℂ g_ext (stripDomain R₀) →
    (∀ x ∈ Icc (0 : ℝ) 1, g_ext (x : ℂ) = (g x : ℂ)) →
    (∀ z ∈ stripDomain R₀, ‖g_ext z‖ ≤ Mg) →
    ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (stripDomain R₀) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, W (x : ℂ) = (w x : ℂ)) ∧
      ∀ z ∈ stripDomain R₀, ‖W z‖ ≤ C_base * (Mg + |w 0| + |w 1|)
  hstep : ∀ (V w : ℝ → ℝ) (V_ext : ℂ → ℂ) (m : ℕ) (M_V : ℝ),
    0 ≤ M_V → ContDiffOn ℝ ⊤ V (Icc 0 1) → ContDiffOn ℝ ⊤ w (Icc 0 1) →
    (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = -iteratedDeriv 4 V x) →
    DifferentiableOn ℂ V_ext (stripDomain R₀) →
    (∀ x ∈ Icc (0 : ℝ) 1, V_ext (x : ℂ) = (V x : ℂ)) →
    (∀ z ∈ stripDomain R₀, ‖V_ext z‖ ≤ M_V * (R₀ / stripDist R₀ z) ^ m) →
    ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (stripDomain R₀) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, W (x : ℂ) = (w x : ℂ)) ∧
      ∀ z ∈ stripDomain R₀,
        ‖W z‖ ≤ C_step * (|w 0| + |w 1| + ((m : ℝ) + 3) ^ 2 / R₀ ^ 2 * M_V) *
          (R₀ / stripDist R₀ z) ^ (max (m + 2) 3)
  hV_cd : ∀ s : ℕ, ContDiffOn ℝ ⊤ (V s) (Icc 0 1)
  hV0_ode : ∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β (V 0) x = f x
  hV0_bc : V 0 0 = 0 ∧ V 0 1 = 0
  hVs_ode : ∀ s : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1,
    SturmLiouvilleOp α β (V (s + 1)) x = -iteratedDeriv 4 (V s) x
  hVs_bc : ∀ s : ℕ, V (s + 1) 0 = 0 ∧ V (s + 1) 1 = 0
  hV_bound : ∀ s n : ℕ, supNormI (iteratedDerivWithin n (V s) (Icc 0 1)) ≤
    (C / 2) * γstar ^ (2 * s) *
      (a ^ (2 * (2 * s)) * ((2 * s : ℕ) : ℝ) ^ (2 * (2 * s)) / ((2 * s).factorial : ℝ)) *
      K ^ n * (n.factorial : ℝ)

private structure StepEntry where
  Ut : ℂ → ℂ
  Uh : ℂ → ℂ
  H : ℕ → ℝ → ℝ
  U : ℝ → ℝ

private def emptyStepEntry : StepEntry :=
  ⟨0, 0, fun _ _ ↦ 0, fun _ ↦ 0⟩

private structure StepValid (ctx : StepCtx) (seq : ℕ → StepEntry) (j : ℕ) : Prop where
  U_cd : ContDiffOn ℝ ⊤ (seq j).U (Icc 0 1)
  Ut_diff : Differentiable ℂ (seq j).Ut
  Uh_diff : Differentiable ℂ (seq j).Uh
  real_on_R : ∀ x : ℝ, ((seq j).Ut (x : ℂ)).im = 0 ∧ ((seq j).Uh (x : ℂ)).im = 0
  Ut_tend : Tendsto (fun x : ℝ ↦ (seq j).Ut x) atTop (nhds 0)
  Uh_tend : Tendsto (fun x : ℝ ↦ (seq j).Uh x) atTop (nhds 0)
  H_cd : ∀ s : ℕ, ContDiffOn ℝ ⊤ ((seq j).H s) (Icc 0 1)
  Ut_zero : j = 0 → ∀ z : ℂ, (seq j).Ut z = 0
  Uh_zero : j = 0 → ∀ z : ℂ, (seq j).Uh z = 0
  H_zero : j = 0 → ∀ s x, (seq j).H s x = 0
  Ut_ode1 : j = 1 → ∀ z : ℂ,
    iteratedDeriv 4 (seq j).Ut z - (ctx.α 0 : ℂ) * iteratedDeriv 2 (seq j).Ut z = 0
  Uh_ode1 : j = 1 → ∀ z : ℂ,
    iteratedDeriv 4 (seq j).Uh z - (ctx.α 1 : ℂ) * iteratedDeriv 2 (seq j).Uh z = 0
  Ut_ode2 : 2 ≤ j → ∀ z : ℂ,
    iteratedDeriv 4 (seq j).Ut z - (ctx.α 0 : ℂ) * iteratedDeriv 2 (seq j).Ut z =
      leftLayerRHS ctx.α ctx.β (fun i ↦ (seq i).Ut) j z
  Uh_ode2 : 2 ≤ j → ∀ z : ℂ,
    iteratedDeriv 4 (seq j).Uh z - (ctx.α 1 : ℂ) * iteratedDeriv 2 (seq j).Uh z =
      rightLayerRHS ctx.α ctx.β (fun i ↦ (seq i).Uh) j z
  Ut_deriv0 : 1 ≤ j →
    deriv (seq j).Ut 0 = -((derivWithin (seq (j - 1)).U (Icc 0 1) 0 : ℝ) : ℂ)
  Uh_deriv0 : 1 ≤ j →
    deriv (seq j).Uh 0 = ((derivWithin (seq (j - 1)).U (Icc 0 1) 1 : ℝ) : ℂ)
  Ut_bd : 1 ≤ j → ∀ z : ℂ,
    ‖(seq j).Ut z‖ ≤ ctx.C * ctx.γstar ^ j * (1 / ((j - 1).factorial : ℝ)) *
      (ctx.a * (j : ℝ) + ‖z‖) ^ (2 * (j - 1)) * Real.exp (-Real.sqrt (ctx.α 0) * z.re)
  Uh_bd : 1 ≤ j → ∀ z : ℂ,
    ‖(seq j).Uh z‖ ≤ ctx.C * ctx.γstar ^ j * (1 / ((j - 1).factorial : ℝ)) *
      (ctx.a * (j : ℝ) + ‖z‖) ^ (2 * (j - 1)) * Real.exp (-Real.sqrt (ctx.α 1) * z.re)
  H0_ode : 1 ≤ j → ∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp ctx.α ctx.β ((seq j).H 0) x = 0
  H0_bc0 : 1 ≤ j → (seq j).H 0 0 = -((seq j).Ut 0).re
  H0_bc1 : 1 ≤ j → (seq j).H 0 1 = -((seq j).Uh 0).re
  Hs_ode : 1 ≤ j → ∀ s : ℕ,
    (∀ x ∈ Ioo (0 : ℝ) 1,
      SturmLiouvilleOp ctx.α ctx.β ((seq j).H (s + 1)) x = -iteratedDeriv 4 ((seq j).H s) x) ∧
    (seq j).H (s + 1) 0 = 0 ∧ (seq j).H (s + 1) 1 = 0
  H_bd : 1 ≤ j → ∀ s n : ℕ, supNormI (iteratedDerivWithin n ((seq j).H s) (Icc 0 1)) ≤
    (ctx.C / 4) * (1 / 2 : ℝ) ^ s *
      (ctx.γstar ^ (j + 2 * s) * ctx.a ^ (2 * (j + 2 * s)) *
        ((j + 2 * s : ℕ) : ℝ) ^ (2 * (j + 2 * s)) / ((j + 2 * s).factorial : ℝ)) *
      ctx.K ^ n * (n.factorial : ℝ)
  U_eq : ∀ x : ℝ, (seq j).U x = (if Even j then ctx.V (j / 2) x else 0) +
    ∑ r ∈ Finset.range (j / 2 + 1), (seq (j - 2 * r)).H r x
  U_bd : ∀ n : ℕ, supNormI (iteratedDerivWithin n ((seq j).U) (Icc 0 1)) ≤
    ctx.C * ctx.γstar ^ j *
      (ctx.a ^ (2 * j) * (j : ℝ) ^ (2 * j) / (j.factorial : ℝ)) *
      ctx.K ^ n * (n.factorial : ℝ)

private lemma stepValid_mono (ctx : StepCtx) {seq₁ seq₂ : ℕ → StepEntry} {j : ℕ}
    (h : ∀ i ≤ j, seq₁ i = seq₂ i) (hv : StepValid ctx seq₁ j) :
    StepValid ctx seq₂ j := by
  have hj := h j le_rfl
  refine ⟨hj ▸ hv.U_cd, hj ▸ hv.Ut_diff, hj ▸ hv.Uh_diff, hj ▸ hv.real_on_R,
    hj ▸ hv.Ut_tend, hj ▸ hv.Uh_tend, hj ▸ hv.H_cd, hj ▸ hv.Ut_zero, hj ▸ hv.Uh_zero,
    hj ▸ hv.H_zero, hj ▸ hv.Ut_ode1, hj ▸ hv.Uh_ode1, ?_, ?_, ?_, ?_,
    hj ▸ hv.Ut_bd, hj ▸ hv.Uh_bd, hj ▸ hv.H0_ode, hj ▸ hv.H0_bc0, hj ▸ hv.H0_bc1,
    hj ▸ hv.Hs_ode, hj ▸ hv.H_bd, ?_, hj ▸ hv.U_bd⟩
  · intro hj2 z
    rw [← hj, ← leftLayerRHS_congr hj2 (fun r hr ↦ congrArg StepEntry.Ut (h r hr.le))]
    exact hv.Ut_ode2 hj2 z
  · intro hj2 z
    rw [← hj, ← rightLayerRHS_congr hj2 (fun r hr ↦ congrArg StepEntry.Uh (h r hr.le))]
    exact hv.Uh_ode2 hj2 z
  · intro hj1; rw [← hj, ← h (j - 1) (Nat.sub_le j 1)]; exact hv.Ut_deriv0 hj1
  · intro hj1; rw [← hj, ← h (j - 1) (Nat.sub_le j 1)]; exact hv.Uh_deriv0 hj1
  · intro x; rw [← hj, hv.U_eq x]; congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by rw [h (j - 2 * r) (Nat.sub_le j (2 * r))]

private lemma boundaryLayerHomSol_step_bound {C γstar a K κ Cα γα Cβ : ℝ}
    (hC_gt1 : 1 < C) (hK_gt1 : 1 < K) (hκ_pos : 0 < κ)
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ)
    {g₁ : ℝ} (hg1_bd : |g₁| ≤ C * K)
    (hgreen : max (9 / (2 * κ ^ 3)) 1 *
      ((4 * Real.exp 3 / 9 * κ ^ 2 * Cα * γα +
        2 * Real.exp 2 * κ * Cα * γα + 2 * Cβ) / 2 + K / κ) ≤ γstar)
    (z : ℂ) :
    ‖boundaryLayerHomSol (κ : ℂ) (g₁ : ℂ) z‖ ≤
      C * γstar ^ (0 + 1) * (1 / ((0 : ℕ).factorial : ℝ)) *
        (a * ((0 + 1 : ℕ) : ℝ) + ‖z‖) ^ (2 * 0) * Real.exp (-κ * z.re) := by
  have hκc : 0 < (κ : ℂ).re := by simpa using hκ_pos
  have hC_pos : 0 < C := lt_trans zero_lt_one hC_gt1
  have hK_pos : 0 < K := lt_trans zero_lt_one hK_gt1
  rw [boundaryLayerHomSol_norm hκc, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg hκ_pos.le,
    show -((κ : ℂ) * z).re = -κ * z.re by simp [neg_mul]]
  simp only [Nat.zero_add, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, mul_zero,
    pow_zero, mul_one]
  have hK_le : K / κ ≤ γstar := by
    have h1 : 1 ≤ max (9 / (2 * κ ^ 3)) 1 := le_max_right _ _
    have h2 : 0 ≤ (4 * Real.exp 3 / 9 * κ ^ 2 * Cα * γα +
        2 * Real.exp 2 * κ * Cα * γα + 2 * Cβ) / 2 := by positivity
    calc K / κ ≤ 1 * (0 + K / κ) := by ring_nf; exact le_rfl
      _ ≤ max (9 / (2 * κ ^ 3)) 1 *
          ((4 * Real.exp 3 / 9 * κ ^ 2 * Cα * γα +
            2 * Real.exp 2 * κ * Cα * γα + 2 * Cβ) / 2 + K / κ) :=
        mul_le_mul h1 (by linarith) (by positivity) (by positivity)
      _ ≤ γstar := hgreen
  have hg1 : |g₁| / κ ≤ C * γstar :=
    calc |g₁| / κ ≤ (C * K) / κ := div_le_div_of_nonneg_right hg1_bd hκ_pos.le
      _ = C * (K / κ) := by ring
      _ ≤ C * γstar := mul_le_mul_of_nonneg_left hK_le hC_pos.le
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right hg1 (Real.exp_nonneg _)

private lemma exists_green_layer_step {m' : ℕ} (hm' : 1 ≤ m') {C γstar a K κ M_rhs : ℝ}
    (hC_pos : 0 < C) (hγstar_pos : 0 < γstar) (ha_gt1 : 1 < a) (hK_pos : 0 < K) (hκ_pos : 0 < κ)
    (hM_pos : 0 < M_rhs) (ha_κ : 4 / κ < a) {g₁ : ℝ}
    (hg1_bd : |g₁| ≤ C * γstar ^ m' *
      (a ^ (2 * m') * (m' : ℝ) ^ (2 * m') / (m'.factorial : ℝ)) * K)
    (hgreen : max (9 / (2 * κ ^ 3)) 1 * (M_rhs / 2 + K / κ) ≤ γstar)
    {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_real : ∀ x : ℝ, (F (x : ℂ)).im = 0)
    (hF_bd : ∀ z : ℂ, ‖F z‖ ≤ (C * M_rhs * γstar ^ m' / ((m' - 1).factorial : ℝ)) *
      Real.exp (-((κ : ℂ) * z).re) * ((a * (m' : ℝ) + 3 / κ) + ‖z‖) ^ (2 * m' - 1)) :
    let W := boundaryLayerGreenSol (κ : ℂ) F (g₁ : ℂ)
    Differentiable ℂ W ∧ (∀ x : ℝ, (W (x : ℂ)).im = 0) ∧
      Tendsto (fun x : ℝ ↦ W x) atTop (nhds 0) ∧
      (∀ z : ℂ, iteratedDeriv 4 W z - (κ : ℂ) ^ 2 * iteratedDeriv 2 W z = F z) ∧
      deriv W 0 = (g₁ : ℂ) ∧
      ∀ z : ℂ, ‖W z‖ ≤ C * γstar ^ (m' + 1) * (1 / (m'.factorial : ℝ)) *
        (a * ((m' + 1 : ℕ) : ℝ) + ‖z‖) ^ (2 * m') * Real.exp (-κ * z.re) := by
  intro W
  set CF : ℝ := C * M_rhs * γstar ^ m' / ((m' - 1).factorial : ℝ)
  set q : ℝ := a * (m' : ℝ) + 3 / κ
  have hCF_pos : 0 < CF := by positivity
  have hκc : 0 < (κ : ℂ).re := by simpa using hκ_pos
  have hq_real : 4 * (m' : ℝ) / κ < q := by
    have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'
    have h1 : 4 * (m' : ℝ) / κ < a * (m' : ℝ) := by
      rw [show 4 * (m' : ℝ) / κ = (4 / κ) * (m' : ℝ) by ring]
      exact mul_lt_mul_of_pos_right ha_κ hm'_pos
    dsimp [q]; linarith [show (0 : ℝ) < 3 / κ by positivity]
  have hq : 4 * (m' : ℝ) / ‖(κ : ℂ)‖ < q := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hκ_pos.le] using hq_real
  obtain ⟨hW_diff, hW_ode, hW_deriv0, hW_tend, hW_bd⟩ :=
    prop_lem_aux2_explicit hm' hκc hCF_pos hq hF_diff hF_bd (g₁ : ℂ)
  have hW_real : ∀ x : ℝ, (W (x : ℂ)).im = 0 := fun x ↦
    boundaryLayerGreenSol_im_ofReal_eq_zero hm' hκ_pos hCF_pos hq_real hF_diff hF_bd hF_real g₁ x
  refine ⟨hW_diff, hW_real, hW_tend, hW_ode, hW_deriv0, fun z ↦ ?_⟩
  have hq_le : q + ‖z‖ ≤ a * ((m' + 1 : ℕ) : ℝ) + ‖z‖ := by
    have h3a : 3 / κ ≤ a := (div_le_div_of_nonneg_right (by norm_num) hκ_pos.le).trans ha_κ.le
    dsimp [q]; push_cast; linarith
  have hm'_fac : (m' : ℝ) * ((m' - 1).factorial : ℝ) = (m'.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega : m' ≠ 0)
  have hCF_div : CF / (2 * (m' : ℝ)) = C * (M_rhs / 2) * γstar ^ m' / (m'.factorial : ℝ) := by
    dsimp [CF]; rw [← hm'_fac]
    field_simp [(Nat.cast_pos.mpr hm').ne', (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne']
  have hnorm_k : ‖(κ : ℂ)‖ = κ := by rw [Complex.norm_real, Real.norm_of_nonneg hκ_pos.le]
  have hg1_bd' : ‖(g₁ : ℂ)‖ / ‖(κ : ℂ)‖ ≤
      C * (K / κ) * γstar ^ m' / (m'.factorial : ℝ) *
        (a * ((m' + 1 : ℕ) : ℝ) + ‖z‖) ^ (2 * m') := by
    rw [Complex.norm_real, Real.norm_eq_abs, hnorm_k]
    have hpow_a : (a * (m' : ℝ)) ^ (2 * m') ≤ (a * ((m' + 1 : ℕ) : ℝ) + ‖z‖) ^ (2 * m') := by
      refine pow_le_pow_left₀ (by positivity) ?_ (2 * m')
      have : (m' : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m'
      have := ha_gt1.le
      nlinarith [norm_nonneg z]
    calc |g₁| / κ
        ≤ (C * γstar ^ m' * (a ^ (2 * m') * (m' : ℝ) ^ (2 * m') / (m'.factorial : ℝ)) * K) / κ :=
          div_le_div_of_nonneg_right hg1_bd hκ_pos.le
      _ = C * (K / κ) * γstar ^ m' / (m'.factorial : ℝ) * (a * (m' : ℝ)) ^ (2 * m') := by
          rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow_a (by positivity)
  have hsum_le : CF / (2 * (m' : ℝ)) * (q + ‖z‖) ^ (2 * m') + ‖(g₁ : ℂ)‖ / ‖(κ : ℂ)‖ ≤
      C * (M_rhs / 2) * γstar ^ m' / (m'.factorial : ℝ) *
        (a * ((m' + 1 : ℕ) : ℝ) + ‖z‖) ^ (2 * m') +
      C * (K / κ) * γstar ^ m' / (m'.factorial : ℝ) *
        (a * ((m' + 1 : ℕ) : ℝ) + ‖z‖) ^ (2 * m') := by
    rw [hCF_div]
    exact add_le_add (by gcongr) hg1_bd'
  calc ‖W z‖
      ≤ max (9 / (2 * ‖(κ : ℂ)‖ ^ 3)) 1 *
          (CF / (2 * (m' : ℝ)) * (q + ‖z‖) ^ (2 * m') + ‖(g₁ : ℂ)‖ / ‖(κ : ℂ)‖) *
          Real.exp (-((κ : ℂ) * z).re) := hW_bd z
    _ ≤ max (9 / (2 * κ ^ 3)) 1 *
          (C * (M_rhs / 2) * γstar ^ m' / (m'.factorial : ℝ) *
            (a * ((m' + 1 : ℕ) : ℝ) + ‖z‖) ^ (2 * m') +
           C * (K / κ) * γstar ^ m' / (m'.factorial : ℝ) *
            (a * ((m' + 1 : ℕ) : ℝ) + ‖z‖) ^ (2 * m')) * Real.exp (-κ * z.re) := by
        rw [show -((κ : ℂ) * z).re = -κ * z.re by simp [neg_mul], hnorm_k]
        rw [hnorm_k] at hsum_le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (Real.exp_nonneg _)
    _ = C * (γstar ^ m' * (max (9 / (2 * κ ^ 3)) 1 * (M_rhs / 2 + K / κ))) *
          (1 / (m'.factorial : ℝ)) * (a * ((m' + 1 : ℕ) : ℝ) + ‖z‖) ^ (2 * m') *
          Real.exp (-κ * z.re) := by ring
    _ ≤ C * γstar ^ (m' + 1) * (1 / (m'.factorial : ℝ)) *
          (a * ((m' + 1 : ℕ) : ℝ) + ‖z‖) ^ (2 * m') * Real.exp (-κ * z.re) := by
        rw [pow_succ γstar m']; gcongr

private lemma exists_next_step (ctx : StepCtx) (seq : ℕ → StepEntry) (j : ℕ)
    (hprev : ∀ i < j, StepValid ctx seq i) :
    ∃ t : StepEntry, StepValid ctx (Function.update seq j t) j := by
  have hS : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hC_pos : 0 < ctx.C := lt_trans zero_lt_one ctx.hC_gt1
  have hγstar_pos : 0 < ctx.γstar := lt_trans zero_lt_one ctx.hγstar_gt1
  have hK_pos : 0 < ctx.K := lt_trans zero_lt_one ctx.hK_gt1
  have ha_pos : 0 < ctx.a := lt_trans zero_lt_one ctx.ha_gt1
  rcases j with _ | m
  · let t : StepEntry := ⟨0, 0, fun _ _ ↦ 0, ctx.V 0⟩
    refine ⟨t, ?_⟩
    have hself : Function.update seq 0 t 0 = t := Function.update_self 0 t seq
    refine ⟨hself.symm ▸ ctx.hV_cd 0, hself.symm ▸ differentiable_const 0,
      hself.symm ▸ differentiable_const 0, hself.symm ▸ (fun _ ↦ by simp [t]),
      hself.symm ▸ tendsto_const_nhds, hself.symm ▸ tendsto_const_nhds,
      hself.symm ▸ (fun _ ↦ contDiffOn_const), hself.symm ▸ (fun _ _ ↦ rfl),
      hself.symm ▸ (fun _ _ ↦ rfl), hself.symm ▸ (fun _ _ _ ↦ rfl),
      fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
      fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
      fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
      fun h ↦ by omega, fun x ↦ ?_, fun n ↦ ?_⟩
    · simp [t]
    · have hV0 := ctx.hV_bound 0 n
      simp only [mul_zero, pow_zero, Nat.cast_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        mul_one] at hV0 ⊢
      rw [hself]
      exact hV0.trans (by gcongr; exact half_le_self hC_pos.le)
  · have hm_valid := hprev m (Nat.lt_succ_self m)
    let Uprev := (seq m).U
    have hUprev_cd : ContDiffOn ℝ ⊤ Uprev (Icc 0 1) := hm_valid.U_cd
    let g₁L : ℝ := -derivWithin Uprev (Icc 0 1) 0
    let g₁R : ℝ := derivWithin Uprev (Icc 0 1) 1
    have hg₁L_bd : |g₁L| ≤ ctx.C * ctx.γstar ^ m *
        (ctx.a ^ (2 * m) * (m : ℝ) ^ (2 * m) / (m.factorial : ℝ)) * ctx.K := by
      have hcont := hUprev_cd.continuousOn_iteratedDerivWithin (m := 1) (by simp) hS
      have h1 := (abs_le_supNormI hcont (left_mem_Icc.mpr zero_le_one)).trans (hm_valid.U_bd 1)
      rw [iteratedDerivWithin_one] at h1
      simpa [g₁L, abs_neg] using h1
    have hg₁R_bd : |g₁R| ≤ ctx.C * ctx.γstar ^ m *
        (ctx.a ^ (2 * m) * (m : ℝ) ^ (2 * m) / (m.factorial : ℝ)) * ctx.K := by
      have hcont := hUprev_cd.continuousOn_iteratedDerivWithin (m := 1) (by simp) hS
      have h1 := (abs_le_supNormI hcont (right_mem_Icc.mpr zero_le_one)).trans (hm_valid.U_bd 1)
      rw [iteratedDerivWithin_one] at h1
      simpa [g₁R] using h1
    have hα0_pos : 0 < ctx.α 0 :=
      lt_of_lt_of_le ctx.hαmin (ctx.hα_lb 0 (left_mem_Icc.mpr zero_le_one))
    have hα1_pos : 0 < ctx.α 1 :=
      lt_of_lt_of_le ctx.hαmin (ctx.hα_lb 1 (right_mem_Icc.mpr zero_le_one))
    set κα : ℝ := Real.sqrt (ctx.α 0)
    set κβ : ℝ := Real.sqrt (ctx.α 1)
    have hκα_pos : 0 < κα := Real.sqrt_pos.mpr hα0_pos
    have hκβ_pos : 0 < κβ := Real.sqrt_pos.mpr hα1_pos
    have hκα_sq : (κα : ℂ) ^ 2 = (ctx.α 0 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hα0_pos.le]
    have hκβ_sq : (κβ : ℂ) ^ 2 = (ctx.α 1 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hα1_pos.le]
    have hex_UtUh : ∃ (Ut_j Uh_j : ℂ → ℂ),
        Differentiable ℂ Ut_j ∧ Differentiable ℂ Uh_j ∧
        (∀ x : ℝ, (Ut_j (x : ℂ)).im = 0 ∧ (Uh_j (x : ℂ)).im = 0) ∧
        Tendsto (fun x : ℝ ↦ Ut_j x) atTop (nhds 0) ∧
        Tendsto (fun x : ℝ ↦ Uh_j x) atTop (nhds 0) ∧
        (m = 0 →
          (∀ z : ℂ, iteratedDeriv 4 Ut_j z - (ctx.α 0 : ℂ) * iteratedDeriv 2 Ut_j z = 0) ∧
          (∀ z : ℂ, iteratedDeriv 4 Uh_j z - (ctx.α 1 : ℂ) * iteratedDeriv 2 Uh_j z = 0)) ∧
        (1 ≤ m →
          (∀ z : ℂ, iteratedDeriv 4 Ut_j z - (ctx.α 0 : ℂ) * iteratedDeriv 2 Ut_j z =
            leftLayerRHS ctx.α ctx.β (fun i ↦ (seq i).Ut) (m + 1) z) ∧
          (∀ z : ℂ, iteratedDeriv 4 Uh_j z - (ctx.α 1 : ℂ) * iteratedDeriv 2 Uh_j z =
            rightLayerRHS ctx.α ctx.β (fun i ↦ (seq i).Uh) (m + 1) z)) ∧
        deriv Ut_j 0 = (g₁L : ℂ) ∧ deriv Uh_j 0 = (g₁R : ℂ) ∧
        (∀ z : ℂ, ‖Ut_j z‖ ≤ ctx.C * ctx.γstar ^ (m + 1) * (1 / (m.factorial : ℝ)) *
          (ctx.a * ((m + 1 : ℕ) : ℝ) + ‖z‖) ^ (2 * m) * Real.exp (-κα * z.re)) ∧
        (∀ z : ℂ, ‖Uh_j z‖ ≤ ctx.C * ctx.γstar ^ (m + 1) * (1 / (m.factorial : ℝ)) *
          (ctx.a * ((m + 1 : ℕ) : ℝ) + ‖z‖) ^ (2 * m) * Real.exp (-κβ * z.re)) := by
      rcases m with _ | k
      · let Ut₁ := boundaryLayerHomSol (κα : ℂ) (g₁L : ℂ)
        let Uh₁ := boundaryLayerHomSol (κβ : ℂ) (g₁R : ℂ)
        have hκαc : 0 < (κα : ℂ).re := by simpa using hκα_pos
        have hκβc : 0 < (κβ : ℂ).re := by simpa using hκβ_pos
        have him_hom : ∀ κr gr x : ℝ,
            (boundaryLayerHomSol (κr : ℂ) (gr : ℂ) (x : ℂ)).im = 0 := fun κr gr x ↦ by
          rw [boundaryLayerHomSol_apply, ← Complex.ofReal_div, ← Complex.ofReal_neg,
            show -(κr : ℂ) * (x : ℂ) = ((-(κr * x) : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_im]
        simp only [pow_zero, Nat.cast_zero, mul_zero, Nat.factorial_zero, Nat.cast_one,
          div_one, mul_one] at hg₁L_bd hg₁R_bd
        refine ⟨Ut₁, Uh₁, boundaryLayerHomSol_differentiable hκαc _,
          boundaryLayerHomSol_differentiable hκβc _, fun x ↦ ⟨him_hom _ _ x, him_hom _ _ x⟩,
          boundaryLayerHomSol_tendsto hκαc _, boundaryLayerHomSol_tendsto hκβc _,
          fun _ ↦ ⟨fun z ↦ by simpa [hκα_sq] using boundaryLayerHomSol_ode hκαc (g₁L : ℂ) z,
            fun z ↦ by simpa [hκβ_sq] using boundaryLayerHomSol_ode hκβc (g₁R : ℂ) z⟩,
          fun h ↦ by omega,
          boundaryLayerHomSol_deriv_zero hκαc _, boundaryLayerHomSol_deriv_zero hκβc _,
          boundaryLayerHomSol_step_bound ctx.hC_gt1 ctx.hK_gt1 hκα_pos ctx.hCα ctx.hγα ctx.hCβ
            hg₁L_bd ctx.hγ_greenL,
          boundaryLayerHomSol_step_bound ctx.hC_gt1 ctx.hK_gt1 hκβ_pos ctx.hCα ctx.hγα ctx.hCβ
            hg₁R_bd ctx.hγ_greenR⟩
      · set m' := k + 1
        have hm' : 1 ≤ m' := by omega
        obtain ⟨hFL_diff, hFL_real, hFL_bd⟩ := leftLayerRHS_differentiable_real_bound hm'
          hC_pos ctx.hγstar_gt1 ctx.ha_gt1 hκα_pos ctx.hCα ctx.hγα ctx.hCβ ctx.hγβ
          ctx.hα ctx.hβ ctx.hγα_s ctx.hγβ_s
          (fun z ↦ (hprev 0 (by omega)).Ut_zero rfl z)
          (fun r hr ↦ (hprev r (by omega)).Ut_diff)
          (fun r hr x ↦ ((hprev r (by omega)).real_on_R x).1)
          (fun r hr1 hr _ ↦ (hprev r (by omega)).Ut_bd hr1 _)
        obtain ⟨hFR_diff, hFR_real, hFR_bd⟩ := rightLayerRHS_differentiable_real_bound hm'
          hC_pos ctx.hγstar_gt1 ctx.ha_gt1 hκβ_pos ctx.hCα ctx.hγα ctx.hCβ ctx.hγβ
          ctx.hα ctx.hβ ctx.hγα_s ctx.hγβ_s
          (fun z ↦ (hprev 0 (by omega)).Uh_zero rfl z)
          (fun r hr ↦ (hprev r (by omega)).Uh_diff)
          (fun r hr x ↦ ((hprev r (by omega)).real_on_R x).2)
          (fun r hr1 hr _ ↦ (hprev r (by omega)).Uh_bd hr1 _)
        set ML : ℝ := 4 * Real.exp 3 / 9 * κα ^ 2 * ctx.Cα * ctx.γα +
          2 * Real.exp 2 * κα * ctx.Cα * ctx.γα + 2 * ctx.Cβ
        set MR : ℝ := 4 * Real.exp 3 / 9 * κβ ^ 2 * ctx.Cα * ctx.γα +
          2 * Real.exp 2 * κβ * ctx.Cα * ctx.γα + 2 * ctx.Cβ
        have hCα := ctx.hCα; have hγα := ctx.hγα; have hCβ := ctx.hCβ
        have hML_pos : 0 < ML := by positivity
        have hMR_pos : 0 < MR := by positivity
        obtain ⟨hUt_diff, hUt_real, hUt_tend, hUt_ode, hUt_d0, hUt_bd⟩ :=
          exists_green_layer_step hm' hC_pos hγstar_pos ctx.ha_gt1 hK_pos hκα_pos hML_pos
            ctx.ha_κL hg₁L_bd ctx.hγ_greenL hFL_diff hFL_real hFL_bd
        obtain ⟨hUh_diff, hUh_real, hUh_tend, hUh_ode, hUh_d0, hUh_bd⟩ :=
          exists_green_layer_step hm' hC_pos hγstar_pos ctx.ha_gt1 hK_pos hκβ_pos hMR_pos
            ctx.ha_κR hg₁R_bd ctx.hγ_greenR hFR_diff hFR_real hFR_bd
        refine ⟨_, _, hUt_diff, hUh_diff, fun x ↦ ⟨hUt_real x, hUh_real x⟩, hUt_tend, hUh_tend,
          fun h ↦ by omega, fun _ ↦ ⟨fun z ↦ by simpa [hκα_sq] using hUt_ode z,
            fun z ↦ by simpa [hκβ_sq] using hUh_ode z⟩,
          hUt_d0, hUh_d0, hUt_bd, hUh_bd⟩
    obtain ⟨Ut_j, Uh_j, hUt_diff, hUh_diff, h_real, hUt_tend, hUh_tend,
      h1_ode, h2_ode, hUt_d0, hUh_d0, hUt_bd, hUh_bd⟩ := hex_UtUh
    have hbc_bound : |-(Ut_j 0).re| + |-(Uh_j 0).re| ≤
        2 * ctx.C * ctx.γstar ^ (m + 1) * (1 / (m.factorial : ℝ)) *
          (ctx.a * ((m + 1 : ℕ) : ℝ)) ^ (2 * m) := by
      have h1 := (Complex.abs_re_le_norm (Ut_j 0)).trans (hUt_bd 0)
      have h2 := (Complex.abs_re_le_norm (Uh_j 0)).trans (hUh_bd 0)
      simp only [norm_zero, add_zero, Complex.zero_re, mul_zero, Real.exp_zero, mul_one] at h1 h2
      rw [abs_neg, abs_neg]; linarith
    obtain ⟨H_j, hH_cd, hH0_ode, hH0_0, hH0_1, hHs_ode, hH_bd⟩ :=
      exists_hom_sl_chain ctx.hCα ctx.hγα ctx.hCβ ctx.hγβ ctx.hα ctx.hβ ctx.hαmin ctx.hα_lb
        ctx.hβ_lb ctx.hR₀ ctx.hC_base ctx.hC_step ctx.ha_gt1 ctx.hγstar_gt1 ctx.hC_gt1 ctx.hK_R₀
        ctx.hC_base_a ctx.hC_step_a ctx.hbase ctx.hstep (by omega : 1 ≤ m + 1) hbc_bound
    let U_j : ℝ → ℝ := fun x ↦ (if Even (m + 1) then ctx.V ((m + 1) / 2) x else 0) +
      ∑ r ∈ Finset.range ((m + 1) / 2 + 1),
        (if r = 0 then H_j r else (seq (m + 1 - 2 * r)).H r) x
    let t : StepEntry := ⟨Ut_j, Uh_j, H_j, U_j⟩
    refine ⟨t, ?_⟩
    have hself : Function.update seq (m + 1) t (m + 1) = t := Function.update_self (m + 1) t seq
    have hU_cd : ContDiffOn ℝ ⊤ U_j (Icc 0 1) := by
      refine ContDiffOn.add (by split_ifs <;> [exact ctx.hV_cd _; exact contDiffOn_const]) ?_
      refine ContDiffOn.sum fun r _ ↦ ?_
      split_ifs with hr0
      · exact hH_cd r
      · exact (hprev (m + 1 - 2 * r) (by omega)).H_cd r
    have hU_eq : ∀ x : ℝ, U_j x = (if Even (m + 1) then ctx.V ((m + 1) / 2) x else 0) +
        ∑ r ∈ Finset.range ((m + 1) / 2 + 1),
          (Function.update seq (m + 1) t (m + 1 - 2 * r)).H r x := by
      intro x; dsimp [U_j]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rcases eq_or_ne r 0 with rfl | hr0
      · simp [t]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr0), Function.update_of_ne (by omega)]
    have hU_bd : ∀ n : ℕ, supNormI (iteratedDerivWithin n U_j (Icc 0 1)) ≤
        ctx.C * ctx.γstar ^ (m + 1) *
          (ctx.a ^ (2 * (m + 1)) * ((m + 1 : ℕ) : ℝ) ^ (2 * (m + 1)) /
            ((m + 1).factorial : ℝ)) *
          ctx.K ^ n * (n.factorial : ℝ) := by
      intro n
      let B : ℝ := ctx.C * ctx.γstar ^ (m + 1) *
        (ctx.a ^ (2 * (m + 1)) * ((m + 1 : ℕ) : ℝ) ^ (2 * (m + 1)) /
          ((m + 1).factorial : ℝ)) * ctx.K ^ n * (n.factorial : ℝ)
      have hB_nn : 0 ≤ B := by dsimp [B]; positivity
      refine supNormI_le hB_nn fun x hx ↦ ?_
      let f₁ : ℝ → ℝ := fun y ↦ if Even (m + 1) then ctx.V ((m + 1) / 2) y else 0
      let g_r : ℕ → ℝ → ℝ := fun r y ↦ (if r = 0 then H_j r else (seq (m + 1 - 2 * r)).H r) y
      let f₂ : ℝ → ℝ := fun y ↦ ∑ r ∈ Finset.range ((m + 1) / 2 + 1), g_r r y
      have hterm1 : |iteratedDerivWithin n f₁ (Icc 0 1) x| ≤ B / 2 := by
        dsimp [f₁]; split_ifs with hev
        · have hcont := (ctx.hV_cd ((m + 1) / 2)).continuousOn_iteratedDerivWithin
            (m := n) (by simp) hS
          have h1 := (abs_le_supNormI hcont hx).trans (ctx.hV_bound ((m + 1) / 2) n)
          rw [Nat.two_mul_div_two_of_even hev] at h1
          exact h1.trans_eq (by dsimp [B]; ring)
        · rw [iteratedDerivWithin_zero_on_I n hx, abs_zero]; positivity
      have hterm2 : ∀ r ∈ Finset.range ((m + 1) / 2 + 1),
          |iteratedDerivWithin n (g_r r) (Icc 0 1) x| ≤ (1 / 2 : ℝ) ^ r * (B / 4) := by
        intro r _; dsimp [g_r]; split_ifs with hr0
        · subst hr0
          have hcont := (hH_cd 0).continuousOn_iteratedDerivWithin (m := n) (by simp) hS
          have h1 := (abs_le_supNormI hcont hx).trans (hH_bd 0 n)
          simp only [mul_zero, add_zero, pow_zero, mul_one] at h1
          exact h1.trans_eq (by dsimp [B]; ring)
        · have hlt : m + 1 - 2 * r < m + 1 := by omega
          by_cases hrem0 : m + 1 - 2 * r = 0
          · have hfun0 : (seq (m + 1 - 2 * r)).H r = fun _ ↦ 0 :=
              funext ((hprev (m + 1 - 2 * r) hlt).H_zero hrem0 r)
            rw [hfun0, iteratedDerivWithin_zero_on_I n hx, abs_zero]; positivity
          · have hrem1 : 1 ≤ m + 1 - 2 * r := Nat.pos_of_ne_zero hrem0
            have hcont := ((hprev (m + 1 - 2 * r) hlt).H_cd r).continuousOn_iteratedDerivWithin
              (m := n) (by simp) hS
            have h1 := (abs_le_supNormI hcont hx).trans
              ((hprev (m + 1 - 2 * r) hlt).H_bd hrem1 r n)
            rw [show (m + 1 - 2 * r) + 2 * r = m + 1 by omega] at h1
            exact h1.trans_eq (by dsimp [B]; ring)
      have hid_eq : iteratedDerivWithin n U_j (Icc 0 1) x =
          iteratedDerivWithin n f₁ (Icc 0 1) x +
          ∑ r ∈ Finset.range ((m + 1) / 2 + 1), iteratedDerivWithin n (g_r r) (Icc 0 1) x := by
        have hcd1 : ContDiffOn ℝ ⊤ f₁ (Icc 0 1) := by
          dsimp [f₁]; split_ifs <;> [exact ctx.hV_cd _; exact contDiffOn_const]
        have hcd2 : ∀ r ∈ Finset.range ((m + 1) / 2 + 1), ContDiffOn ℝ ⊤ (g_r r) (Icc 0 1) := by
          intro r _; dsimp [g_r]; split_ifs with hr0
          · exact hH_cd r
          · exact (hprev (m + 1 - 2 * r) (by omega)).H_cd r
        have hcd_sum : ContDiffOn ℝ ⊤ f₂ (Icc 0 1) := ContDiffOn.sum hcd2
        change iteratedDerivWithin n (f₁ + f₂) (Icc 0 1) x = _
        rw [iteratedDerivWithin_add hx hS (hcd1.contDiffWithinAt hx |>.of_le le_top)
            (hcd_sum.contDiffWithinAt hx |>.of_le le_top)]
        congr 1
        have hf₂_eq : f₂ = ∑ r ∈ Finset.range ((m + 1) / 2 + 1), g_r r := by ext y; simp [f₂]
        rw [hf₂_eq]
        exact iteratedDerivWithin_sum hx hS
          (fun r hr ↦ (hcd2 r hr).contDiffWithinAt hx |>.of_le le_top)
      have hgeom : ∑ r ∈ Finset.range ((m + 1) / 2 + 1), (1 / 2 : ℝ) ^ r * (B / 4) ≤ B / 2 := by
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right (geom_sum_half_pow_le (by norm_num) le_rfl _)
          (by positivity)).trans_eq (by ring)
      rw [hid_eq]
      exact (abs_add_le _ _).trans ((add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)).trans
        ((add_le_add hterm1 ((Finset.sum_le_sum hterm2).trans hgeom)).trans_eq (by ring)))
    have hUprev_eq : (Function.update seq (m + 1) t m).U = Uprev := by
      rw [Function.update_of_ne (by omega)]
    refine ⟨hself.symm ▸ hU_cd, hself.symm ▸ hUt_diff, hself.symm ▸ hUh_diff,
      hself.symm ▸ h_real, hself.symm ▸ hUt_tend, hself.symm ▸ hUh_tend,
      hself.symm ▸ hH_cd, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
      fun hm1 z ↦ by rw [hself]; exact (h1_ode (by omega)).1 z,
      fun hm1 z ↦ by rw [hself]; exact (h1_ode (by omega)).2 z,
      fun hm2 z ↦ ?_, fun hm2 z ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
      fun _ z ↦ ?_, fun _ z ↦ ?_, hself.symm ▸ (fun _ ↦ hH0_ode),
      hself.symm ▸ (fun _ ↦ hH0_0), hself.symm ▸ (fun _ ↦ hH0_1),
      hself.symm ▸ (fun _ ↦ hHs_ode), hself.symm ▸ (fun _ ↦ hH_bd),
      hself.symm ▸ hU_eq, hself.symm ▸ hU_bd⟩
    · rw [hself, leftLayerRHS_congr hm2 (fun r hr ↦ by rw [Function.update_of_ne (by omega)]) z]
      exact (h2_ode (by omega)).1 z
    · rw [hself, rightLayerRHS_congr hm2 (fun r hr ↦ by rw [Function.update_of_ne (by omega)]) z]
      exact (h2_ode (by omega)).2 z
    · rw [hself, Nat.add_sub_cancel, hUprev_eq, hUt_d0]; simp [g₁L]
    · rw [hself, Nat.add_sub_cancel, hUprev_eq, hUh_d0]
    · simpa [hself, Nat.add_sub_cancel, κα] using hUt_bd z
    · simpa [hself, Nat.add_sub_cancel, κβ] using hUh_bd z

private noncomputable def prefixSeqAux (ctx : StepCtx) (N : ℕ) :
    { seq : ℕ → StepEntry // ∀ i < N, StepValid ctx seq i } :=
  Nat.rec (motive := fun k ↦ { seq : ℕ → StepEntry // ∀ i < k, StepValid ctx seq i })
    ⟨fun _ ↦ emptyStepEntry, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    (fun k prev ↦
      let hex := exists_next_step ctx prev.1 k prev.2
      ⟨Function.update prev.1 k (Classical.choose hex), fun i hi ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
        · exact stepValid_mono ctx
            (fun r hr ↦ (Function.update_of_ne (by omega : r ≠ k) _ _).symm) (prev.2 i hik)
        · exact Classical.choose_spec hex⟩)
    N

private lemma prefixSeqAux_succ_of_lt (ctx : StepCtx) (N i : ℕ) (hi : i < N) :
    (prefixSeqAux ctx (N + 1)).1 i = (prefixSeqAux ctx N).1 i := by
  dsimp [prefixSeqAux]
  exact Function.update_of_ne (Nat.ne_of_lt hi) _ _

private noncomputable def fullSeq (ctx : StepCtx) (i : ℕ) : StepEntry :=
  (prefixSeqAux ctx (i + 1)).1 i

private lemma prefixSeqAux_eq_fullSeq (ctx : StepCtx) {N i : ℕ} (hi : i < N) :
    (prefixSeqAux ctx N).1 i = fullSeq ctx i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_iff.mpr hi)
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show i + 1 + (k + 1) = (i + 1 + k) + 1 by omega,
      prefixSeqAux_succ_of_lt ctx (i + 1 + k) i (by omega), ih (by omega)]

private lemma fullSeq_valid (ctx : StepCtx) (j : ℕ) : StepValid ctx (fullSeq ctx) j :=
  stepValid_mono ctx (fun i hi ↦ prefixSeqAux_eq_fullSeq ctx (by omega : i < j + 1))
    ((prefixSeqAux ctx (j + 1)).2 j (Nat.lt_succ_self j))

private lemma endpoint_bc_match (ctx : StepCtx) {j : ℕ} (hj : 1 ≤ j) (x₀ : ℝ)
    (hV_bc : ∀ s : ℕ, ctx.V (s + 1) x₀ = 0)
    (hHs_bc : ∀ r : ℕ, ∀ s : ℕ, (fullSeq ctx (r + 1)).H (s + 1) x₀ = 0)
    {W0 : ℂ} (hH0 : (fullSeq ctx j).H 0 x₀ = -W0.re) (him0 : W0.im = 0) :
    ((fullSeq ctx j).U x₀ : ℂ) = -W0 := by
  have hv := fullSeq_valid ctx
  have hU_x := (hv j).U_eq x₀
  have hV_x : (if Even j then ctx.V (j / 2) x₀ else 0) = 0 := by
    split_ifs with hev
    · obtain ⟨k, hk⟩ := hev; rw [show j / 2 = (k - 1) + 1 by omega]; exact hV_bc (k - 1)
    · rfl
  rw [Finset.sum_range_succ'] at hU_x
  simp only [Nat.mul_zero, Nat.sub_zero] at hU_x
  have hsum : ∑ r ∈ Finset.range (j / 2), (fullSeq ctx (j - 2 * (r + 1))).H (r + 1) x₀ = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases h0 : j - 2 * (r + 1) = 0
    · exact (hv _).H_zero h0 (r + 1) x₀
    · obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero h0; rw [hq]; exact hHs_bc q r
  rw [hV_x, zero_add, hsum, zero_add, hH0] at hU_x
  rw [hU_x]; exact Complex.ext (by simp) (by simp [him0])

private lemma build_asymptoticTriple_from_ctx (ctx : StepCtx) :
    let U : ℕ → ℝ → ℝ := fun j ↦ (fullSeq ctx j).U
    let Utilde : ℕ → ℂ → ℂ := fun j ↦ (fullSeq ctx j).Ut
    let Uhat : ℕ → ℂ → ℂ := fun j ↦ (fullSeq ctx j).Uh
    IsAsymptoticTriple ctx.α ctx.β ctx.f U Utilde Uhat ∧
      (∀ j n : ℕ, supNormI (iteratedDerivWithin n (U j) (Icc 0 1)) ≤
        ctx.C * ctx.γstar ^ j *
          (ctx.a ^ (2 * j) * (j : ℝ) ^ (2 * j) / (j.factorial : ℝ)) *
          ctx.K ^ n * (n.factorial : ℝ)) ∧
      (∀ j n : ℕ, supNormI (iteratedDeriv n (U j)) ≤
        ctx.C * ctx.γstar ^ j *
          (ctx.a ^ (2 * j) * (j : ℝ) ^ (2 * j) / (j.factorial : ℝ)) *
          ctx.K ^ n * (n.factorial : ℝ)) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ z : ℂ, ‖Utilde j z‖ ≤
        ctx.C * ctx.γstar ^ j * (1 / ((j - 1).factorial : ℝ)) *
          (ctx.a * (j : ℝ) + ‖z‖) ^ (2 * (j - 1)) * Real.exp (-Real.sqrt (ctx.α 0) * z.re)) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ z : ℂ, ‖Uhat j z‖ ≤
        ctx.C * ctx.γstar ^ j * (1 / ((j - 1).factorial : ℝ)) *
          (ctx.a * (j : ℝ) + ‖z‖) ^ (2 * (j - 1)) * Real.exp (-Real.sqrt (ctx.α 1) * z.re)) ∧
      (∀ j : ℕ, ∀ x : ℝ, (Utilde j (x : ℂ)).im = 0 ∧ (Uhat j (x : ℂ)).im = 0) := by
  intro U Utilde Uhat
  have hv : ∀ j : ℕ, StepValid ctx (fullSeq ctx) j := fullSeq_valid ctx
  have hU0_eq : U 0 = ctx.V 0 := by ext x; simpa [U, (hv 0).H_zero rfl 0 x] using (hv 0).U_eq x
  have hU1_eq : U 1 = (fullSeq ctx 1).H 0 := by ext x; simpa [U] using (hv 1).U_eq x
  have htriple : IsAsymptoticTriple ctx.α ctx.β ctx.f U Utilde Uhat := by
    rw [isAsymptoticTriple_iff]
    refine ⟨fun j ↦ (hv j).U_cd, fun j ↦ (hv j).Ut_diff, fun j ↦ (hv j).Uh_diff, ?_, ?_, ?_,
      fun z ↦ (hv 0).Ut_zero rfl z, fun z ↦ (hv 0).Uh_zero rfl z,
      fun z ↦ (hv 1).Ut_ode1 rfl z, fun j hj z ↦ (hv j).Ut_ode2 hj z,
      fun z ↦ (hv 1).Uh_ode1 rfl z, fun j hj z ↦ (hv j).Uh_ode2 hj z,
      ?_, ?_, ?_, ?_, fun j hj ↦ (hv j).Ut_deriv0 hj, fun j hj ↦ (hv j).Uh_deriv0 hj,
      fun j ↦ (hv j).Ut_tend, fun j ↦ (hv j).Uh_tend⟩
    · intro x hx; rw [hU0_eq]; exact ctx.hV0_ode x hx
    · intro x hx; rw [hU1_eq]; exact (hv 1).H0_ode le_rfl x hx
    · intro j hj x hx
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
      let Vterm : ℕ → ℝ → ℝ := fun k y ↦ if Even k then ctx.V (k / 2) y else 0
      have hVterm_cd : ∀ k, ContDiffOn ℝ ⊤ (Vterm k) (Icc 0 1) := fun k ↦ by
        dsimp [Vterm]; split_ifs <;> [exact ctx.hV_cd _; exact contDiffOn_const]
      have hUm_eq : U m = fun y ↦ Vterm m y +
          ∑ r ∈ Finset.range (m / 2 + 1), (fullSeq ctx (m - 2 * r)).H r y :=
        funext fun y ↦ (hv m).U_eq y
      have hUm2_eq : U (m + 2) = fun y ↦ Vterm (m + 2) y +
          ((fullSeq ctx (m + 2)).H 0 y +
            ∑ r ∈ Finset.range (m / 2 + 1), (fullSeq ctx (m - 2 * r)).H (r + 1) y) := by
        ext y
        have h1 := (hv (m + 2)).U_eq y
        rw [show (m + 2) / 2 + 1 = (m / 2 + 1) + 1 by omega, Finset.sum_range_succ'] at h1
        simp only [Nat.mul_zero, Nat.sub_zero] at h1
        have hsub : ∀ r, m + 2 - 2 * (r + 1) = m - 2 * r := fun r ↦ by omega
        rw [add_comm _ ((fullSeq ctx (m + 2)).H 0 y)] at h1
        simpa [U, Vterm, hsub] using h1
      have hsum_cd1 : ContDiffOn ℝ ⊤
          (fun y ↦ ∑ r ∈ Finset.range (m / 2 + 1), (fullSeq ctx (m - 2 * r)).H (r + 1) y)
          (Icc 0 1) := ContDiffOn.sum fun r _ ↦ (hv _).H_cd (r + 1)
      have hsum_cd0 : ContDiffOn ℝ ⊤
          (fun y ↦ ∑ r ∈ Finset.range (m / 2 + 1), (fullSeq ctx (m - 2 * r)).H r y)
          (Icc 0 1) := ContDiffOn.sum fun r _ ↦ (hv _).H_cd r
      have hSL_V : SturmLiouvilleOp ctx.α ctx.β (Vterm (m + 2)) x =
          -iteratedDeriv 4 (Vterm m) x := by
        have hev_iff : Even (m + 2) ↔ Even m := by simp [parity_simps]
        dsimp [Vterm]; by_cases hev : Even m
        · simp only [hev, hev_iff.mpr hev, ↓reduceIte, show (m + 2) / 2 = m / 2 + 1 by omega]
          exact ctx.hVs_ode (m / 2) x hx
        · simp only [hev, mt hev_iff.mp hev, ↓reduceIte]; simp [sturmLiouvilleOp_zero]
      have hSL_H0 : SturmLiouvilleOp ctx.α ctx.β ((fullSeq ctx (m + 2)).H 0) x = 0 :=
        (hv (m + 2)).H0_ode (by omega) x hx
      have hSL_Hr : ∀ r ∈ Finset.range (m / 2 + 1),
          SturmLiouvilleOp ctx.α ctx.β ((fullSeq ctx (m - 2 * r)).H (r + 1)) x =
            -iteratedDeriv 4 ((fullSeq ctx (m - 2 * r)).H r) x := fun r _ ↦ by
        by_cases h0 : m - 2 * r = 0
        · rw [funext ((hv _).H_zero h0 (r + 1)), funext ((hv _).H_zero h0 r)]
          simp [sturmLiouvilleOp_zero]
        · exact ((hv _).Hs_ode (Nat.pos_of_ne_zero h0) r).1 x hx
      rw [Nat.add_sub_cancel, hUm2_eq, hUm_eq,
        sturmLiouvilleOp_add ctx.hα.contDiffOn (hVterm_cd (m + 2))
          (((hv (m + 2)).H_cd 0).add hsum_cd1) hx,
        sturmLiouvilleOp_add ctx.hα.contDiffOn ((hv (m + 2)).H_cd 0) hsum_cd1 hx,
        sturmLiouvilleOp_sum _ _ ctx.hα.contDiffOn (fun r _ ↦ (hv _).H_cd (r + 1)) hx,
        iteratedDeriv_four_add (hVterm_cd m) hsum_cd0 hx,
        iteratedDeriv_four_sum _ _ (fun r _ ↦ (hv _).H_cd r) hx,
        hSL_V, hSL_H0, Finset.sum_congr rfl hSL_Hr, Finset.sum_neg_distrib]
      ring
    · rw [hU0_eq]; exact ctx.hV0_bc.1
    · rw [hU0_eq]; exact ctx.hV0_bc.2
    · exact fun j hj ↦ endpoint_bc_match ctx hj 0 (fun s ↦ (ctx.hVs_bc s).1)
        (fun r s ↦ ((hv (r + 1)).Hs_ode (Nat.succ_pos r) s).2.1)
        ((hv j).H0_bc0 hj) ((hv j).real_on_R 0).1
    · exact fun j hj ↦ endpoint_bc_match ctx hj 1 (fun s ↦ (ctx.hVs_bc s).2)
        (fun r s ↦ ((hv (r + 1)).Hs_ode (Nat.succ_pos r) s).2.2)
        ((hv j).H0_bc1 hj) ((hv j).real_on_R 0).2
  refine ⟨htriple, fun j n ↦ (hv j).U_bd n,
    fun j n ↦ (supNormI_iteratedDeriv_le_within (hv j).U_cd n).trans ((hv j).U_bd n),
    fun j hj z ↦ (hv j).Ut_bd hj z, fun j hj z ↦ (hv j).Uh_bd hj z, fun j x ↦ (hv j).real_on_R x⟩

/-- Existence and analytic regularity of the coupled asymptotic triple
`(U, Utilde, Uhat)` of Table 1 (`\label{eq:Uj}`-`\label{bc_ij}`), including both within-interval
and global `iteratedDeriv` estimates, realness on `ℝ`, and the gap inequalities
`4 / √(α 0) < a`, `4 / √(α 1) < a`. -/
theorem exists_asymptoticTriple_regularity {α β f : ℝ → ℝ} {Cα γα Cβ γβ Cf γf : ℝ}
    (hdata : IsModelBVPData α β f Cα γα Cβ γβ Cf γf) :
    ∃ (U : ℕ → ℝ → ℝ) (Utilde Uhat : ℕ → ℂ → ℂ) (a γstar C K : ℝ),
      1 < a ∧ 1 < γstar ∧ 1 < C ∧ 1 < K ∧
      4 / Real.sqrt (α 0) < a ∧ 4 / Real.sqrt (α 1) < a ∧
      IsAsymptoticTriple α β f U Utilde Uhat ∧
      (∀ j n : ℕ, supNormI (iteratedDerivWithin n (U j) (Icc 0 1)) ≤
        C * γstar ^ j * (a ^ (2 * j) * (j : ℝ) ^ (2 * j) / (j.factorial : ℝ)) *
          K ^ n * (n.factorial : ℝ)) ∧
      (∀ j n : ℕ, supNormI (iteratedDeriv n (U j)) ≤
        C * γstar ^ j * (a ^ (2 * j) * (j : ℝ) ^ (2 * j) / (j.factorial : ℝ)) *
          K ^ n * (n.factorial : ℝ)) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ z : ℂ, ‖Utilde j z‖ ≤
        C * γstar ^ j * (1 / ((j - 1).factorial : ℝ)) *
          (a * (j : ℝ) + ‖z‖) ^ (2 * (j - 1)) * Real.exp (-Real.sqrt (α 0) * z.re)) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ z : ℂ, ‖Uhat j z‖ ≤
        C * γstar ^ j * (1 / ((j - 1).factorial : ℝ)) *
          (a * (j : ℝ) + ‖z‖) ^ (2 * (j - 1)) * Real.exp (-Real.sqrt (α 1) * z.re)) ∧
      (∀ j : ℕ, ∀ x : ℝ, (Utilde j (x : ℂ)).im = 0 ∧ (Uhat j (x : ℂ)).im = 0) := by
  obtain ⟨hCα, hγα, hCβ, hγβ, hCf, hγf, hα, hβ, hf, ⟨αmin, hαmin, hα_lb⟩, hβ_lb⟩ :=
    (isModelBVPData_iff α β f Cα γα Cβ γβ Cf γf).mp hdata
  obtain ⟨R₀, hR₀, hR₀_small, hα_diff, hβ_diff, hf_diff, hα_eq, hβ_eq, hf_eq,
    hα_lb_c, _, hα'_ub_c, hβ_ub_c, hf_ub_c⟩ :=
    complex_analytic_data_strip_setup hCα hγα hCβ hγβ hCf hγf hα hβ hf hαmin hα_lb
  have hR₀2_sub : stripDomain R₀ ⊆ stripDomain (2 * R₀) := stripDomain_mono (by linarith)
  obtain ⟨C_base, hC_base, hbase⟩ := exists_complex_sl_strip_bound_of_bounded hR₀ hCα hγα hCβ hγβ
    hα hβ hαmin hα_lb hβ_lb (hα_diff.mono hR₀2_sub) (hβ_diff.mono hR₀2_sub) hα_eq hβ_eq
    (fun z hz ↦ hα_lb_c z (hR₀2_sub hz)) (fun z hz ↦ hβ_ub_c z (hR₀2_sub hz)) hR₀_small
  obtain ⟨C_step, hC_step, hstep⟩ := exists_complex_sl_strip_bound_of_fourthDeriv hR₀ hCα hγα hCβ
    hγβ hα hβ hαmin hα_lb hβ_lb (hα_diff.mono hR₀2_sub) (hβ_diff.mono hR₀2_sub) hα_eq hβ_eq
    (fun z hz ↦ hα_lb_c z (hR₀2_sub hz)) hα'_ub_c (fun z hz ↦ hβ_ub_c z (hR₀2_sub hz)) hR₀_small
  let E₁ : ℝ := Real.exp 1
  let K : ℝ := max (E₁ / R₀) 2
  have hK_gt1 : 1 < K := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hK_R₀ : E₁ / R₀ ≤ K := le_max_left _ _
  let κα : ℝ := Real.sqrt (α 0)
  let κβ : ℝ := Real.sqrt (α 1)
  let a : ℝ := max 2 (max (4 / κα + 1) (max (4 / κβ + 1)
    (max (8 * E₁ * C_base) (32 * C_step * E₁ ^ 2 / R₀ ^ 2))))
  have ha_gt1 : 1 < a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ha_κL : 4 / κα < a :=
    lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
  have ha_κR : 4 / κβ < a := lt_of_lt_of_le (by linarith)
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hC_base_a : 8 * E₁ * C_base ≤ a ^ 2 :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans (by nlinarith)
  have hC_step_a : 32 * C_step * E₁ ^ 2 / R₀ ^ 2 ≤ a ^ 4 :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans (calc a = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ 4 := pow_le_pow_right₀ ha_gt1.le (by omega))
  let C : ℝ := max 2 (4 * E₁ * C_base * Cf)
  have hC_gt1 : 1 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hC_base_C : 2 * E₁ * C_base * Cf ≤ C / 2 := by
    linarith [show 4 * E₁ * C_base * Cf ≤ C from le_max_right _ _]
  let gConst (κ : ℝ) : ℝ := max (9 / (2 * κ ^ 3)) 1 *
    ((4 * Real.exp 3 / 9 * κ ^ 2 * Cα * γα +
      2 * Real.exp 2 * κ * Cα * γα + 2 * Cβ) / 2 + K / κ)
  let γstar : ℝ := max 2 (max (4 * γα) (max (2 * γβ) (max (gConst κα) (gConst κβ))))
  have hγstar_gt1 : 1 < γstar := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hγα_s : 4 * γα ≤ γstar := (le_max_left _ _).trans (le_max_right _ _)
  have hγβ_s : 2 * γβ ≤ γstar :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hγ_greenL : gConst κα ≤ γstar := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hγ_greenR : gConst κβ ≤ γstar := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨v₀, hv₀_cd, hv₀_ode, hv₀_0, hv₀_1⟩ :=
    exists_sturmLiouville_sol hCα hγα hCβ hγβ hCf hγf hα hβ hf hαmin hα_lb hβ_lb 0 0
  obtain ⟨V₀, hV₀_diff, hV₀_eq, hV₀_bd⟩ :=
    hbase f (taylorStripExt f) v₀ (2 * Cf) (by positivity) hf.contDiffOn hv₀_cd hv₀_ode
      (hf_diff.mono hR₀2_sub) hf_eq (fun z hz ↦ hf_ub_c z (hR₀2_sub hz))
  set M₀ : ℝ := 2 * C_base * Cf
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hV₀_bd' : ∀ z ∈ stripDomain R₀, ‖V₀ z‖ ≤ M₀ := fun z hz ↦ by
    have h1 := hV₀_bd z hz; rw [hv₀_0, hv₀_1, abs_zero, add_zero, add_zero] at h1
    exact h1.trans_eq (by dsimp [M₀]; ring)
  obtain ⟨V, hV0_eq, hV_cd, hVs_ode_bc, hV_strip⟩ :=
    exists_fourthDeriv_sl_chain hCα hγα hCβ hγβ hα hβ hαmin hα_lb hβ_lb hR₀ hC_step hstep
      hM₀ hv₀_cd hV₀_diff hV₀_eq hV₀_bd'
  have hV_bd : ∀ s n : ℕ, supNormI (iteratedDerivWithin n (V s) (Icc 0 1)) ≤
      (C / 2) * γstar ^ (2 * s) *
        (a ^ (2 * (2 * s)) * ((2 * s : ℕ) : ℝ) ^ (2 * (2 * s)) / ((2 * s).factorial : ℝ)) *
        K ^ n * (n.factorial : ℝ) := by
    intro s n
    have hs_strip := hV_strip s n
    have hM : M₀ * E₁ ≤ C / 2 := by dsimp [M₀]; linarith
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · simp only [pow_zero, mul_one, one_mul, mul_zero, Nat.cast_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, Nat.zero_add, Nat.factorial_one, one_pow] at hs_strip ⊢
      exact hs_strip.trans (by gcongr)
    · have ha_pos : 0 < a := lt_trans zero_lt_one ha_gt1
      have hfac_comb : ((s + 1).factorial : ℝ) ^ 2 ≤
          ((2 * s : ℕ) : ℝ) ^ (2 * (2 * s)) / ((2 * s).factorial : ℝ) := by
        have hs2 : ((s + 1).factorial : ℝ) ^ 2 ≤ ((2 * s : ℕ) : ℝ) ^ (2 * s) :=
          (pow_le_pow_left₀ (by positivity) (succ_factorial_le_two_mul_pow s hs_pos) 2).trans_eq
            (by rw [← pow_mul, Nat.cast_mul, Nat.cast_ofNat]; ring_nf)
        have h2s := factorial_le_pow_self' (2 * s)
        have h2s_pos : (0 : ℝ) < ((2 * s).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        rw [le_div_iff₀ h2s_pos, show 2 * (2 * s) = 2 * s + 2 * s by omega, pow_add]
        exact mul_le_mul hs2 h2s (by positivity) (by positivity)
      have hratio : 4 * C_step * E₁ ^ 2 / R₀ ^ 2 ≤ a ^ 4 * γstar ^ 2 := by
        have h1 : 4 * C_step * E₁ ^ 2 / R₀ ^ 2 ≤ a ^ 4 := by
          rw [show 4 * C_step * E₁ ^ 2 / R₀ ^ 2 = (32 * C_step * E₁ ^ 2 / R₀ ^ 2) / 8 by ring]
          exact (div_le_self (by positivity) (by norm_num)).trans hC_step_a
        exact h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hγstar_gt1.le))
      calc supNormI (iteratedDerivWithin n (V s) (Icc 0 1))
          ≤ (4 * C_step / R₀ ^ 2) ^ s * ((s + 1).factorial : ℝ) ^ 2 * M₀ *
              E₁ * (E₁ ^ 2) ^ s * (E₁ / R₀) ^ n * (n.factorial : ℝ) := hs_strip
        _ = (M₀ * E₁) * (4 * C_step * E₁ ^ 2 / R₀ ^ 2) ^ s *
              ((s + 1).factorial : ℝ) ^ 2 * (E₁ / R₀) ^ n * (n.factorial : ℝ) := by
            rw [div_pow (4 * C_step * E₁ ^ 2) (R₀ ^ 2) s, mul_pow (4 * C_step) (E₁ ^ 2) s,
              div_pow (4 * C_step) (R₀ ^ 2) s]; ring
        _ ≤ (C / 2) * (a ^ 4 * γstar ^ 2) ^ s *
              (((2 * s : ℕ) : ℝ) ^ (2 * (2 * s)) / ((2 * s).factorial : ℝ)) *
              K ^ n * (n.factorial : ℝ) := by gcongr
        _ = (C / 2) * γstar ^ (2 * s) *
              (a ^ (2 * (2 * s)) * ((2 * s : ℕ) : ℝ) ^ (2 * (2 * s)) / ((2 * s).factorial : ℝ)) *
              K ^ n * (n.factorial : ℝ) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, show 4 * s = 2 * (2 * s) by omega]; ring
  let ctx : StepCtx :=
    { α, β, f, Cα, γα, Cβ, γβ, Cf, γf, αmin, R₀, C_base, C_step, a, γstar, C, K, V,
      hCα, hγα, hCβ, hγβ, hCf, hγf, hα, hβ, hf, hαmin, hα_lb, hβ_lb,
      hR₀, hC_base, hC_step, ha_gt1, hγstar_gt1, hC_gt1, hK_gt1, hK_R₀,
      ha_κL, ha_κR, hγα_s, hγβ_s, hC_base_a, hC_step_a, hγ_greenL, hγ_greenR,
      hbase, hstep, hV_cd,
      hV0_ode := fun x hx ↦ by simpa [hV0_eq] using hv₀_ode x hx,
      hV0_bc := ⟨by simpa [hV0_eq] using hv₀_0, by simpa [hV0_eq] using hv₀_1⟩,
      hVs_ode := fun s x hx ↦ (hVs_ode_bc s).1 x hx,
      hVs_bc := fun s ↦ ⟨(hVs_ode_bc s).2.1, (hVs_ode_bc s).2.2⟩,
      hV_bound := hV_bd }
  obtain ⟨htriple, hU_w, hU_g, hUt_bd, hUh_bd, hreal⟩ := build_asymptoticTriple_from_ctx ctx
  exact ⟨fun j ↦ (fullSeq ctx j).U, fun j ↦ (fullSeq ctx j).Ut, fun j ↦ (fullSeq ctx j).Uh,
    a, γstar, C, K, ha_gt1, hγstar_gt1, hC_gt1, hK_gt1, ha_κL, ha_κR,
    htriple, hU_w, hU_g, hUt_bd, hUh_bd, hreal⟩

/-- Theorem 5 (`\label{thm:main0}`): existence of the coupled asymptotic triple
$(U_j, \tilde{U}_j, \hat{U}_j)$ with constants $a, \gamma_*, C, K > 1$ satisfying the analytic
outer derivative bounds and complex boundary-layer strip-decay estimates. -/
theorem thm_main0 {α β f : ℝ → ℝ} {Cα γα Cβ γβ Cf γf : ℝ}
    (hdata : IsModelBVPData α β f Cα γα Cβ γβ Cf γf) :
    ∃ (U : ℕ → ℝ → ℝ) (Utilde Uhat : ℕ → ℂ → ℂ) (a γstar C K : ℝ),
      1 < a ∧ 1 < γstar ∧ 1 < C ∧ 1 < K ∧
      IsAsymptoticTriple α β f U Utilde Uhat ∧
      (∀ j n : ℕ, supNormI (iteratedDerivWithin n (U j) (Icc 0 1)) ≤
        C * γstar ^ j * (a ^ (2 * j) * (j : ℝ) ^ (2 * j) / (j.factorial : ℝ)) *
          K ^ n * (n.factorial : ℝ)) ∧
      (∀ j n : ℕ, supNormI (iteratedDeriv n (U j)) ≤
        C * γstar ^ j * (a ^ (2 * j) * (j : ℝ) ^ (2 * j) / (j.factorial : ℝ)) *
          K ^ n * (n.factorial : ℝ)) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ z : ℂ, ‖Utilde j z‖ ≤
        C * γstar ^ j * (1 / ((j - 1).factorial : ℝ)) *
          (a * (j : ℝ) + ‖z‖) ^ (2 * (j - 1)) * Real.exp (-Real.sqrt (α 0) * z.re)) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ z : ℂ, ‖Uhat j z‖ ≤
        C * γstar ^ j * (1 / ((j - 1).factorial : ℝ)) *
          (a * (j : ℝ) + ‖z‖) ^ (2 * (j - 1)) * Real.exp (-Real.sqrt (α 1) * z.re)) := by
  obtain ⟨U, Utilde, Uhat, a, γstar, C, K, ha, hγstar, hC, hK, _, _,
    htriple, hUw, hUg, hUt, hUh, _⟩ := exists_asymptoticTriple_regularity hdata
  exact ⟨U, Utilde, Uhat, a, γstar, C, K, ha, hγstar, hC, hK, htriple, hUw, hUg, hUt, hUh⟩

/-- Corollary 6 (`\label{cor_BLn}`): differentiated boundary-layer derivative and exponential
decay estimates along $\tilde{x} > 0$ and $\hat{x} > 0$ together with Theorem 5. -/
theorem cor_BLn {α β f : ℝ → ℝ} {Cα γα Cβ γβ Cf γf : ℝ}
    (hdata : IsModelBVPData α β f Cα γα Cβ γβ Cf γf) :
    ∃ (U : ℕ → ℝ → ℝ) (Utilde Uhat : ℕ → ℂ → ℂ) (a γstar C K Ktilde Khat : ℝ),
      1 < a ∧ 1 < γstar ∧ 1 < C ∧ 1 < K ∧ 0 < Ktilde ∧ 0 < Khat ∧
      IsAsymptoticTriple α β f U Utilde Uhat ∧
      (∀ j n : ℕ, supNormI (iteratedDerivWithin n (U j) (Icc 0 1)) ≤
        C * γstar ^ j * (a ^ (2 * j) * (j : ℝ) ^ (2 * j) / (j.factorial : ℝ)) *
          K ^ n * (n.factorial : ℝ)) ∧
      (∀ j n : ℕ, supNormI (iteratedDeriv n (U j)) ≤
        C * γstar ^ j * (a ^ (2 * j) * (j : ℝ) ^ (2 * j) / (j.factorial : ℝ)) *
          K ^ n * (n.factorial : ℝ)) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ z : ℂ, ‖Utilde j z‖ ≤
        C * γstar ^ j * (1 / ((j - 1).factorial : ℝ)) *
          (a * (j : ℝ) + ‖z‖) ^ (2 * (j - 1)) * Real.exp (-Real.sqrt (α 0) * z.re)) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ z : ℂ, ‖Uhat j z‖ ≤
        C * γstar ^ j * (1 / ((j - 1).factorial : ℝ)) *
          (a * (j : ℝ) + ‖z‖) ^ (2 * (j - 1)) * Real.exp (-Real.sqrt (α 1) * z.re)) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ n : ℕ, ∀ xtilde : ℝ, 0 < xtilde →
        ‖iteratedDeriv n (Utilde j) (xtilde : ℂ)‖ ≤
          C * Ktilde ^ n * (a ^ 2 * Real.exp 1 * γstar) ^ j * (j : ℝ) ^ (j - 1) *
            Real.exp (-(Real.sqrt (α 0) / 2) * xtilde)) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ n : ℕ, ∀ xhat : ℝ, 0 < xhat →
        ‖iteratedDeriv n (Uhat j) (xhat : ℂ)‖ ≤
          C * Khat ^ n * (a ^ 2 * Real.exp 1 * γstar) ^ j * (j : ℝ) ^ (j - 1) *
            Real.exp (-(Real.sqrt (α 1) / 2) * xhat)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨αmin, hαmin, hα_lb⟩, _⟩ :=
    (isModelBVPData_iff α β f Cα γα Cβ γβ Cf γf).mp hdata
  have hα0_pos : 0 < α 0 := lt_of_lt_of_le hαmin (hα_lb 0 (left_mem_Icc.mpr zero_le_one))
  have hα1_pos : 0 < α 1 := lt_of_lt_of_le hαmin (hα_lb 1 (right_mem_Icc.mpr zero_le_one))
  obtain ⟨U, Utilde, Uhat, a, γstar, C₀, K, ha, hγstar, hC₀, hK, ha_κL, ha_κR,
    htriple, hUw, hUg, hUt, hUh, _⟩ := exists_asymptoticTriple_regularity hdata
  have htriple' := (isAsymptoticTriple_iff α β f U Utilde Uhat).mp htriple
  let κα : ℝ := Real.sqrt (α 0)
  let κβ : ℝ := Real.sqrt (α 1)
  let Ktilde : ℝ := κα * Real.exp (1 + 2 / (a * κα))
  let Khat : ℝ := κβ * Real.exp (1 + 2 / (a * κβ))
  let C_bl_L : ℝ := C₀ * Real.exp (1 + 2 / (a * κα)) / (a ^ 2 * Real.exp 1)
  let C_bl_R : ℝ := C₀ * Real.exp (1 + 2 / (a * κβ)) / (a ^ 2 * Real.exp 1)
  let C : ℝ := max C₀ (max C_bl_L C_bl_R)
  have hC₀_pos : 0 < C₀ := lt_trans zero_lt_one hC₀
  have hγstar_pos : 0 < γstar := lt_trans zero_lt_one hγstar
  have hC_ge : C₀ ≤ C := le_max_left _ _
  have hCL_ge : C_bl_L ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCR_ge : C_bl_R ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨U, Utilde, Uhat, a, γstar, C, K, Ktilde, Khat, ha, hγstar, lt_of_lt_of_le hC₀ hC_ge,
    hK, mul_pos (Real.sqrt_pos.mpr hα0_pos) (Real.exp_pos _),
    mul_pos (Real.sqrt_pos.mpr hα1_pos) (Real.exp_pos _), htriple,
    fun j n ↦ (hUw j n).trans (by gcongr), fun j n ↦ (hUg j n).trans (by gcongr),
    fun j hj z ↦ (hUt j hj z).trans (by gcongr), fun j hj z ↦ (hUh j hj z).trans (by gcongr),
    fun j hj n xtilde hx ↦ (cor_BLn_single hj hC₀_pos hγstar_pos ha hα0_pos ha_κL
      (htriple'.2.1 j) (hUt j hj) n hx.le).trans (by gcongr),
    fun j hj n xhat hx ↦ (cor_BLn_single hj hC₀_pos hγstar_pos ha hα1_pos ha_κR
      (htriple'.2.2.1 j) (hUh j hj) n hx.le).trans (by gcongr)⟩

end

end Papers.arxiv_2311_06849
