module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dianming Hou, Zhonghua Qiao, Lili Ju, "A
   linear doubly stabilized Crank-Nicolson scheme for the Allen-Cahn equation with a general
   mobility", arXiv:2310.19663 (v1), https://arxiv.org/abs/2310.19663. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian2D.Basic
public import Papers.arxiv_2310_19663.ContinuousModel
public import Papers.arxiv_2310_19663.ContinuousMBP
public import Papers.arxiv_2310_19663.EnergyAndTruncation
public import Papers.arxiv_2310_19663.SchemeAndMBP

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Source-Errata Sharpness Counterexamples (`arXiv:2310.19663v1`)

Machine-checked counterexamples verifying the two source-paper minor errata documented in
`README.md#formalization-notes` for `arXiv:2310.19663v1`:

1. **Item 1 (`errata_item1_mixed_regularity_counterexample`)**: the pure-derivative regularity
   hypotheses used in Section 3 ($\partial_t^k \phi \in L^\infty$ for $k = 1, 2, 3$ and
   $\partial_x^4 \phi, \partial_y^4 \phi \in L^\infty$ with homogeneous Neumann boundary conditions)
   do not control the mixed space–time derivative $\partial_t^2 \Delta \phi$ required for the
   Crank–Nicolson midpoint Laplacian truncation error $T_4^n$ (Eqs. (3.4), (3.11), and (3.25)).
   Specifically, `mixedRegCounterexample m` satisfies homogeneous Neumann boundary conditions and
   uniform bounds on $\partial_t^k \phi_m$ ($k = 0, 1, 2, 3$), $\partial_x^4 \phi_m$, and
   $\partial_y^4 \phi_m$ on $[0, 1]^2 \times [0, 1]$ for all $m \ge 1$, while
   $|\partial_t^2 (\Delta \phi_m)(0, 0, 0)| = \pi^2 m^2 \to \infty$.

2. **Item 2 (`errata_item2_S2_uniform_constants_counterexample`)**: the error constants $C_1, C_2$
   in Theorem 3.1 and Theorem 3.3 cannot be chosen simultaneously
   independent of $(h, \tau, S_2)$ when $S_2$ scales with $h$ via the discrete MBP threshold
   $S_2 \ge (S_1/4 + \varepsilon^2 / h^2)^2 \sim h^{-4}$. Along the refinement path $h = N^{-2}$,
   $\tau = N^{-1}$ ($N \ge 2$) on the smooth constant-mobility exact solution `exactSolConst`
   ($\phi(x, y, 0) = 1/2$, $\phi(x, y, 1) > 3/5$), the $S_2 \tau (\Phi^{n+1} - \Phi^n)$ term freezes
   the spatial cell average within $5 / N^6$ of $1/2$, forcing $\Omega(1)$ discrete $L^2_h$,
   $H^1_h$, and $\ell^\infty$ errors even as $\tau^4 + h^4 \to 0$ and $\tau^2 + h^2 \to 0$.
-/

@[expose] public section

namespace Papers.arxiv_2310_19663

open scoped BigOperators

/-! ### 1. Item 1: Unbounded Mixed Derivative $\partial_t^2 \Delta \phi$ -/

/-- Smooth test family $\phi_m(x, y, t) = m^{-12} \cos(m^3 \pi x) \cos(m^4 t)$ on
$[0, 1]^2 \times [0, 1]$ separating pure time derivatives up to order 3 and pure 4th-order spatial
derivatives from the mixed derivative $\partial_t^2 \Delta \phi_m$. -/
noncomputable def mixedRegCounterexample (m : ℕ) (p : ℝ × ℝ × ℝ) : ℝ :=
  ((m : ℝ) ^ 12)⁻¹ * Real.cos ((m : ℝ) ^ 3 * Real.pi * p.1) * Real.cos ((m : ℝ) ^ 4 * p.2.2)

private lemma hasDerivAt_cos_linear (a c x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Real.cos (a * s)) (-c * a * Real.sin (a * x)) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul a
  convert (h1.cos.const_mul c) using 1; ring

private lemma hasDerivAt_sin_linear (a c x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Real.sin (a * s)) (c * a * Real.cos (a * x)) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul a
  convert (h1.sin.const_mul c) using 1; ring

private lemma iteratedDerivWithin_cos_linear_Icc {b : ℝ} (hb : 0 < b) (a c : ℝ) :
    (∀ x ∈ Set.Icc 0 b,
        derivWithin (fun s ↦ c * Real.cos (a * s)) (Set.Icc 0 b) x =
          -c * a * Real.sin (a * x)) ∧
      (∀ x ∈ Set.Icc 0 b,
        iteratedDerivWithin 2 (fun s ↦ c * Real.cos (a * s)) (Set.Icc 0 b) x =
          -c * a ^ 2 * Real.cos (a * x)) ∧
      (∀ x ∈ Set.Icc 0 b,
        iteratedDerivWithin 3 (fun s ↦ c * Real.cos (a * s)) (Set.Icc 0 b) x =
          c * a ^ 3 * Real.sin (a * x)) ∧
      (∀ x ∈ Set.Icc 0 b,
        iteratedDerivWithin 4 (fun s ↦ c * Real.cos (a * s)) (Set.Icc 0 b) x =
          c * a ^ 4 * Real.cos (a * x)) := by
  have hu := uniqueDiffOn_Icc hb
  have hd1 : ∀ x ∈ Set.Icc 0 b,
      derivWithin (fun s ↦ c * Real.cos (a * s)) (Set.Icc 0 b) x = -c * a * Real.sin (a * x) :=
    fun x hx ↦ (hasDerivAt_cos_linear a c x).hasDerivWithinAt.derivWithin (hu x hx)
  have hd2 : ∀ x ∈ Set.Icc 0 b,
      iteratedDerivWithin 2 (fun s ↦ c * Real.cos (a * s)) (Set.Icc 0 b) x =
        -c * a ^ 2 * Real.cos (a * x) := fun x hx ↦ by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hd1 (hd1 x hx)]
    convert (hasDerivAt_sin_linear a (-c * a) x).hasDerivWithinAt.derivWithin (hu x hx) using 1
    ring
  have hd3 : ∀ x ∈ Set.Icc 0 b,
      iteratedDerivWithin 3 (fun s ↦ c * Real.cos (a * s)) (Set.Icc 0 b) x =
        c * a ^ 3 * Real.sin (a * x) := fun x hx ↦ by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDerivWithin_succ, derivWithin_congr hd2 (hd2 x hx)]
    convert (hasDerivAt_cos_linear a (-c * a ^ 2) x).hasDerivWithinAt.derivWithin (hu x hx) using 1
    ring
  have hd4 : ∀ x ∈ Set.Icc 0 b,
      iteratedDerivWithin 4 (fun s ↦ c * Real.cos (a * s)) (Set.Icc 0 b) x =
        c * a ^ 4 * Real.cos (a * x) := fun x hx ↦ by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDerivWithin_succ, derivWithin_congr hd3 (hd3 x hx)]
    convert (hasDerivAt_sin_linear a (c * a ^ 3) x).hasDerivWithinAt.derivWithin (hu x hx) using 1
    ring
  exact ⟨hd1, hd2, hd3, hd4⟩

/-- **Errata Item 1 Counterexample**: for every `m ≥ 1`, `mixedRegCounterexample m` is $C^\infty$,
satisfies homogeneous Neumann boundary conditions on `[0, 1]^2 × [0, 1]`, and obeys uniform bounds
`≤ 1` on all pure time derivatives up to order 3 (`k = 0, 1, 2, 3`) and `≤ π^4` on pure 4th-order
spatial derivatives, yet `|∂_t^2 (Δ φ_m)(0, 0, 0)| = π^2 * m^2`, which is unbounded as `m → ∞`. -/
theorem errata_item1_mixed_regularity_counterexample (m : ℕ) (hm : 1 ≤ m) :
    let φ := mixedRegCounterexample m
    ContDiff ℝ ⊤ φ ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        derivWithin (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 1) 0 = 0 ∧
          derivWithin (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 1) 1 = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        derivWithin (fun η ↦ φ (x, η, t)) (Set.Icc 0 1) 0 = 0 ∧
          derivWithin (fun η ↦ φ (x, η, t)) (Set.Icc 0 1) 1 = 0) ∧
      (∀ k ≤ 3, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin k (fun s ↦ φ (x, y, s)) (Set.Icc 0 1) t| ≤ 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin 4 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 1) x| ≤ Real.pi ^ 4 ∧
          iteratedDerivWithin 4 (fun η ↦ φ (x, η, t)) (Set.Icc 0 1) y = 0) ∧
      |iteratedDerivWithin 2 (fun s ↦ laplacianWithinφ φ 1 0 0 s) (Set.Icc 0 1) 0| =
        Real.pi ^ 2 * (m : ℝ) ^ 2 := by
  intro φ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hcd : ContDiff ℝ ⊤ φ := by unfold φ mixedRegCounterexample; fun_prop
  have h_x_form : ∀ y t : ℝ, (fun ξ : ℝ ↦ φ (ξ, y, t)) =
      fun ξ : ℝ ↦ (((m : ℝ) ^ 12)⁻¹ * Real.cos ((m : ℝ) ^ 4 * t)) *
        Real.cos (((m : ℝ) ^ 3 * Real.pi) * ξ) := by
    intro y t; ext ξ; dsimp only [φ, mixedRegCounterexample]; ring
  have h_t_form : ∀ x y : ℝ, (fun s : ℝ ↦ φ (x, y, s)) =
      fun s : ℝ ↦ (((m : ℝ) ^ 12)⁻¹ * Real.cos ((m : ℝ) ^ 3 * Real.pi * x)) *
        Real.cos ((m : ℝ) ^ 4 * s) := by
    intro x y; ext s; dsimp only [φ, mixedRegCounterexample]
  refine ⟨hcd, ?_, ?_, ?_, ?_, ?_⟩
  · intro y _ t _
    have hx := (iteratedDerivWithin_cos_linear_Icc one_pos ((m : ℝ) ^ 3 * Real.pi)
      (((m : ℝ) ^ 12)⁻¹ * Real.cos ((m : ℝ) ^ 4 * t))).1
    rw [h_x_form]
    refine ⟨?_, ?_⟩
    · rw [hx 0 (Set.left_mem_Icc.2 zero_le_one), mul_zero, Real.sin_zero, mul_zero]
    · rw [hx 1 (Set.right_mem_Icc.2 zero_le_one), mul_one]
      have hsin : Real.sin ((m : ℝ) ^ 3 * Real.pi) = 0 := by
        rw [show ((m : ℝ) ^ 3 : ℝ) = ((m ^ 3 : ℕ) : ℝ) by push_cast; rfl]
        exact Real.sin_nat_mul_pi (m ^ 3)
      rw [hsin, mul_zero]
  · intro x _ t _
    have hconst : (fun η : ℝ ↦ φ (x, η, t)) = fun _ ↦ φ (x, 0, t) := rfl
    rw [hconst]
    exact ⟨by simp, by simp⟩
  · intro k hk x _ y _ t ht
    rw [h_t_form]
    set c : ℝ := ((m : ℝ) ^ 12)⁻¹ * Real.cos ((m : ℝ) ^ 3 * Real.pi * x)
    have hc_le : |c| ≤ ((m : ℝ) ^ 12)⁻¹ := by
      dsimp only [c]; rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    obtain ⟨hd1, hd2, hd3, _⟩ := iteratedDerivWithin_cos_linear_Icc one_pos ((m : ℝ) ^ 4) c
    have hpow_le : ∀ j : ℕ, j ≤ 12 → ((m : ℝ) ^ 12)⁻¹ * (m : ℝ) ^ j ≤ 1 := fun j hj ↦ by
      have hp : (m : ℝ) ^ j ≤ (m : ℝ) ^ 12 := pow_le_pow_right₀ hm_ge1 hj
      exact (inv_mul_le_iff₀ (by positivity)).2 (by simpa using hp)
    interval_cases k
    · simp only [iteratedDerivWithin_zero, abs_mul]
      calc |c| * |Real.cos ((m : ℝ) ^ 4 * t)| ≤ ((m : ℝ) ^ 12)⁻¹ * 1 :=
            mul_le_mul hc_le (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ ≤ 1 := by simpa using hpow_le 0 (by omega)
    · rw [iteratedDerivWithin_one, hd1 t ht]
      calc |-c * (m : ℝ) ^ 4 * Real.sin ((m : ℝ) ^ 4 * t)|
          = |c| * (m : ℝ) ^ 4 * |Real.sin ((m : ℝ) ^ 4 * t)| := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (m : ℝ) ^ 4)]
        _ ≤ ((m : ℝ) ^ 12)⁻¹ * (m : ℝ) ^ 4 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hc_le (by positivity))
              (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
        _ ≤ 1 := by simpa using hpow_le 4 (by omega)
    · rw [hd2 t ht]
      calc |-c * ((m : ℝ) ^ 4) ^ 2 * Real.cos ((m : ℝ) ^ 4 * t)|
          = |c| * (m : ℝ) ^ 8 * |Real.cos ((m : ℝ) ^ 4 * t)| := by
            rw [show ((m : ℝ) ^ 4) ^ 2 = (m : ℝ) ^ 8 by ring,
              abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (m : ℝ) ^ 8)]
        _ ≤ ((m : ℝ) ^ 12)⁻¹ * (m : ℝ) ^ 8 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hc_le (by positivity))
              (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ ≤ 1 := by simpa using hpow_le 8 (by omega)
    · rw [hd3 t ht]
      calc |c * ((m : ℝ) ^ 4) ^ 3 * Real.sin ((m : ℝ) ^ 4 * t)|
          = |c| * (m : ℝ) ^ 12 * |Real.sin ((m : ℝ) ^ 4 * t)| := by
            rw [show ((m : ℝ) ^ 4) ^ 3 = (m : ℝ) ^ 12 by ring,
              abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (m : ℝ) ^ 12)]
        _ ≤ ((m : ℝ) ^ 12)⁻¹ * (m : ℝ) ^ 12 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hc_le (by positivity))
              (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
        _ ≤ 1 := by simpa using hpow_le 12 le_rfl
  · intro x hx y hy t _
    refine ⟨?_, ?_⟩
    · rw [h_x_form]
      set ct : ℝ := ((m : ℝ) ^ 12)⁻¹ * Real.cos ((m : ℝ) ^ 4 * t)
      have hct_le : |ct| ≤ ((m : ℝ) ^ 12)⁻¹ := by
        dsimp only [ct]; rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      have hx4 := (iteratedDerivWithin_cos_linear_Icc one_pos ((m : ℝ) ^ 3 * Real.pi) ct).2.2.2 x hx
      rw [hx4]
      calc |ct * ((m : ℝ) ^ 3 * Real.pi) ^ 4 * Real.cos (((m : ℝ) ^ 3 * Real.pi) * x)|
          = |ct| * ((m : ℝ) ^ 12 * Real.pi ^ 4) * |Real.cos (((m : ℝ) ^ 3 * Real.pi) * x)| := by
            rw [show ((m : ℝ) ^ 3 * Real.pi) ^ 4 = (m : ℝ) ^ 12 * Real.pi ^ 4 by ring,
              abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (m : ℝ) ^ 12 * Real.pi ^ 4)]
        _ ≤ ((m : ℝ) ^ 12)⁻¹ * ((m : ℝ) ^ 12 * Real.pi ^ 4) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hct_le (by positivity))
              (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = Real.pi ^ 4 := by field_simp [hm_ne]
    · have hconst : (fun η : ℝ ↦ φ (x, η, t)) = fun _ ↦ φ (x, 0, t) := rfl
      rw [hconst, iteratedDerivWithin_const]; norm_num
  · have hlap_eq : Set.EqOn (fun s ↦ laplacianWithinφ φ 1 0 0 s)
        (fun s ↦ (-((m : ℝ) ^ 12)⁻¹ * ((m : ℝ) ^ 3 * Real.pi) ^ 2) *
          Real.cos ((m : ℝ) ^ 4 * s)) (Set.Icc 0 1) := by
      intro s _
      have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
      have hx2 := (iteratedDerivWithin_cos_linear_Icc one_pos ((m : ℝ) ^ 3 * Real.pi)
        (((m : ℝ) ^ 12)⁻¹ * Real.cos ((m : ℝ) ^ 4 * s))).2.1 0 h0
      have hy2 : iteratedDerivWithin 2 (fun η ↦ φ (0, η, s)) (Set.Icc 0 1) 0 = 0 := by
        have hconst : (fun η : ℝ ↦ φ (0, η, s)) = fun _ ↦ φ (0, 0, s) := rfl
        rw [hconst, iteratedDerivWithin_const]; norm_num
      dsimp only
      rw [laplacianWithinφ_def, h_x_form, hx2, hy2, mul_zero, Real.cos_zero, mul_one, add_zero]
      ring
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
    rw [iteratedDerivWithin_congr hlap_eq h0]
    have ht2 := (iteratedDerivWithin_cos_linear_Icc one_pos ((m : ℝ) ^ 4)
      (-((m : ℝ) ^ 12)⁻¹ * ((m : ℝ) ^ 3 * Real.pi) ^ 2)).2.1 0 h0
    rw [ht2, mul_zero, Real.cos_zero, mul_one]
    have hval : -(-((m : ℝ) ^ 12)⁻¹ * ((m : ℝ) ^ 3 * Real.pi) ^ 2) * ((m : ℝ) ^ 4) ^ 2 =
        Real.pi ^ 2 * (m : ℝ) ^ 2 := by field_simp [hm_ne]
    rw [hval, abs_of_pos (by positivity)]

/-! ### 2. Item 2: Non-Uniformity of Error Constants with Respect to $S_2$ -/

private lemma cellAvg_sub_le_of_cnStep_constMob {M : ℕ} (hM : 0 < M) {h ε S₁ S₂ τ : ℝ}
    (hh : 0 < h) (hS₁ : 0 ≤ S₁) (hS₂ : 0 < S₂) (hτ : 0 < τ)
    {Φ0 Φhalf Φ1 : Fin M × Fin M → ℝ}
    (hΦ0_bd : NumericalAnalysis.gridLinftyNorm Φ0 ≤ 1)
    (hΦhalf_bd : NumericalAnalysis.gridLinftyNorm Φhalf ≤ 1)
    (hΦ1_bd : NumericalAnalysis.gridLinftyNorm Φ1 ≤ 1)
    (hcn : IsCNStep M h ε (fun _ ↦ 1) S₁ S₂ τ Φ0 Φhalf Φ1) :
    |(∑ p : Fin M × Fin M, Φ1 p) / (M : ℝ) ^ 2 - (∑ p : Fin M × Fin M, Φ0 p) / (M : ℝ) ^ 2| ≤
      (1 + 2 * S₁) / (S₂ * τ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := sq_pos_of_pos hM_pos
  have hh2_pos : (0 : ℝ) < h ^ 2 := sq_pos_of_pos hh
  have hlap_sum : ∑ p : Fin M × Fin M,
      NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φ1 + Φ0)) p = 0 := by
    have hinner := NumericalAnalysis.cellInner_neumannLaplacian2DApply_comm M h
      ((1 / 2 : ℝ) • (Φ1 + Φ0)) (fun _ ↦ 1)
    rw [NumericalAnalysis.neumannLaplacian2DApply_const,
      NumericalAnalysis.cellInner_zero_right] at hinner
    rw [NumericalAnalysis.cellInner_apply] at hinner
    simp only [mul_one, mul_eq_zero] at hinner
    exact hinner.resolve_left hh2_pos.ne'
  have hsum_step : ∑ p : Fin M × Fin M,
      ((1 / τ + S₂ * τ) * (Φ1 p - Φ0 p) + doubleWellDeriv (Φhalf p) +
        S₁ * ((Φ1 p + Φ0 p) / 2 - Φhalf p)) = 0 := by
    have h0 : ∑ p : Fin M × Fin M,
        ((Φ1 p - Φ0 p) / τ -
          ε ^ 2 * (1 : ℝ) *
            NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φ1 + Φ0)) p +
          allenCahnReaction (fun _ ↦ 1) (Φhalf p) +
          S₁ * ((Φ1 p + Φ0 p) / 2 - Φhalf p) + S₂ * τ * (Φ1 p - Φ0 p)) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ hcn.2 p
    have hrew : (∑ p : Fin M × Fin M,
        ((Φ1 p - Φ0 p) / τ -
          ε ^ 2 * (1 : ℝ) *
            NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φ1 + Φ0)) p +
          allenCahnReaction (fun _ ↦ 1) (Φhalf p) +
          S₁ * ((Φ1 p + Φ0 p) / 2 - Φhalf p) + S₂ * τ * (Φ1 p - Φ0 p))) =
        (∑ p : Fin M × Fin M,
          ((1 / τ + S₂ * τ) * (Φ1 p - Φ0 p) + doubleWellDeriv (Φhalf p) +
            S₁ * ((Φ1 p + Φ0 p) / 2 - Φhalf p))) -
        ε ^ 2 * ∑ p : Fin M × Fin M,
          NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φ1 + Φ0)) p := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [allenCahnReaction_def, one_mul]; ring
    rw [hrew, hlap_sum, mul_zero, sub_zero] at h0
    exact h0
  have hsum_eq : (1 / τ + S₂ * τ) *
      ((∑ p : Fin M × Fin M, Φ1 p) - ∑ p : Fin M × Fin M, Φ0 p) =
      -(∑ p : Fin M × Fin M,
        (doubleWellDeriv (Φhalf p) + S₁ * ((Φ1 p + Φ0 p) / 2 - Φhalf p))) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum_step ⊢
    linarith
  have hpt_bd : ∀ p : Fin M × Fin M,
      |doubleWellDeriv (Φhalf p) + S₁ * ((Φ1 p + Φ0 p) / 2 - Φhalf p)| ≤ 1 + 2 * S₁ := by
    intro p
    have h0_le : |Φ0 p| ≤ 1 := (NumericalAnalysis.abs_apply_le_gridLinftyNorm Φ0 p).trans hΦ0_bd
    have hhalf_le : |Φhalf p| ≤ 1 :=
      (NumericalAnalysis.abs_apply_le_gridLinftyNorm Φhalf p).trans hΦhalf_bd
    have h1_le : |Φ1 p| ≤ 1 := (NumericalAnalysis.abs_apply_le_gridLinftyNorm Φ1 p).trans hΦ1_bd
    have hdw : |doubleWellDeriv (Φhalf p)| ≤ 1 := abs_doubleWellDeriv_le_one (abs_le.1 hhalf_le)
    have havg : |(Φ1 p + Φ0 p) / 2 - Φhalf p| ≤ 2 := by
      have htri := abs_sub ((Φ1 p + Φ0 p) / 2) (Φhalf p)
      have htri2 := abs_add_le (Φ1 p) (Φ0 p)
      have hdiv : |(Φ1 p + Φ0 p) / 2| = |Φ1 p + Φ0 p| / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    calc |doubleWellDeriv (Φhalf p) + S₁ * ((Φ1 p + Φ0 p) / 2 - Φhalf p)|
        ≤ |doubleWellDeriv (Φhalf p)| + |S₁ * ((Φ1 p + Φ0 p) / 2 - Φhalf p)| := abs_add_le _ _
      _ = |doubleWellDeriv (Φhalf p)| + S₁ * |(Φ1 p + Φ0 p) / 2 - Φhalf p| := by
          rw [abs_mul, abs_of_nonneg hS₁]
      _ ≤ 1 + S₁ * 2 := add_le_add hdw (mul_le_mul_of_nonneg_left havg hS₁)
      _ = 1 + 2 * S₁ := by ring
  have hrhs_bd : |-(∑ p : Fin M × Fin M,
      (doubleWellDeriv (Φhalf p) + S₁ * ((Φ1 p + Φ0 p) / 2 - Φhalf p)))| ≤
      (M : ℝ) ^ 2 * (1 + 2 * S₁) := by
    rw [abs_neg]
    calc |∑ p : Fin M × Fin M,
            (doubleWellDeriv (Φhalf p) + S₁ * ((Φ1 p + Φ0 p) / 2 - Φhalf p))|
        ≤ ∑ p : Fin M × Fin M,
            |doubleWellDeriv (Φhalf p) + S₁ * ((Φ1 p + Φ0 p) / 2 - Φhalf p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Fin M × Fin M, (1 + 2 * S₁) := Finset.sum_le_sum fun p _ ↦ hpt_bd p
      _ = (M : ℝ) ^ 2 * (1 + 2 * S₁) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul]; push_cast; ring
  have hcoef_gt : S₂ * τ < 1 / τ + S₂ * τ := by linarith [one_div_pos.2 hτ]
  have hprod_le : (S₂ * τ) * |((∑ p : Fin M × Fin M, Φ1 p) - ∑ p : Fin M × Fin M, Φ0 p)| ≤
      (M : ℝ) ^ 2 * (1 + 2 * S₁) := by
    have habs := congr_arg abs hsum_eq
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / τ + S₂ * τ)] at habs
    have hle1 : (S₂ * τ) * |((∑ p : Fin M × Fin M, Φ1 p) - ∑ p : Fin M × Fin M, Φ0 p)| ≤
        (1 / τ + S₂ * τ) * |((∑ p : Fin M × Fin M, Φ1 p) - ∑ p : Fin M × Fin M, Φ0 p)| :=
      mul_le_mul_of_nonneg_right hcoef_gt.le (abs_nonneg _)
    linarith [hle1, habs, hrhs_bd]
  have hS₂τ_pos : 0 < S₂ * τ := mul_pos hS₂ hτ
  have hdiv1 : |((∑ p : Fin M × Fin M, Φ1 p) - ∑ p : Fin M × Fin M, Φ0 p)| ≤
      (M : ℝ) ^ 2 * ((1 + 2 * S₁) / (S₂ * τ)) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀' hS₂τ_pos).2 hprod_le
  rw [← sub_div, abs_div, abs_of_pos hM2_pos]
  exact (div_le_iff₀' hM2_pos).2 hdiv1

private lemma three_fifths_lt_exactSolConst_one :
    (3 / 5 : ℝ) < exactSolConst (0, 0, 1) := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    have hsq : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    rwa [← Real.exp_add, show (1 + 1 : ℝ) = 2 by norm_num] at hsq
  have hexp_neg2 : Real.exp (-2 : ℝ) < 1 / 4 := by
    rw [Real.exp_neg]
    exact (inv_lt_inv₀ (Real.exp_pos 2) (by norm_num)).2 hexp2 |>.trans_eq (by norm_num)
  have hu_lt : 1 + 3 * Real.exp (-2 * (1 : ℝ)) < (25 / 9 : ℝ) := by
    rw [mul_one]; linarith
  have hsqrt_lt : Real.sqrt (1 + 3 * Real.exp (-2 * (1 : ℝ))) < 5 / 3 := by
    calc Real.sqrt (1 + 3 * Real.exp (-2 * (1 : ℝ)))
        < Real.sqrt (25 / 9 : ℝ) := Real.sqrt_lt_sqrt (by positivity) hu_lt
      _ = 5 / 3 := by
          rw [show (25 / 9 : ℝ) = (5 / 3 : ℝ) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)]
  have hsqrt_pos : 0 < Real.sqrt (1 + 3 * Real.exp (-2 * (1 : ℝ))) :=
    Real.sqrt_pos.2 (by positivity)
  rw [exactSolConst_def]
  calc (3 / 5 : ℝ) = (5 / 3 : ℝ)⁻¹ := by norm_num
    _ < (Real.sqrt (1 + 3 * Real.exp (-2 * (1 : ℝ))))⁻¹ :=
        (inv_lt_inv₀ (by norm_num) hsqrt_pos).2 hsqrt_lt

/-- **Errata Item 2 Counterexample**: on `exactSolConst` (`LΩ = T = ε = 1`, `S₁ = 2`), for every
`N ≥ 2` with uniform partition `pt = TimePartition.uniform one_pos _`, spatial mesh `M = N^2`
(`h = 1 / N^2`), and minimal MBP stabilizer `S₂ = (S₁ / 4 + ε^2 / h^2)^2`, any CN trajectory
starting from exact initial data satisfies both
`cellNormSq M h (Φ N - exactGrid M h exactSolConst 1) ≥ (1 / 50)^2` and
`gridLinftyNorm (Φ N - exactGrid M h exactSolConst 1) ≥ 1 / 50`. Consequently, no constants
`C₁, C₂` independent of `(h, τ, S₂)` can satisfy either Theorem 3.1 ($H^1_h$) or Theorem 3.3
($\ell^\infty$) when `S₂` scales with `h` along `(S₁ / 4 + ε^2 / h^2)^2 ≤ S₂`. -/
theorem errata_item2_S2_uniform_constants_counterexample :
    (∀ (N : ℕ) (hN2 : 2 ≤ N),
      let hN : 0 < N := by omega
      let M : ℕ := N ^ 2
      let h : ℝ := 1 / (M : ℝ)
      let pt : TimePartition 1 N := TimePartition.uniform one_pos hN
      let S₂ : ℝ := (2 / 4 + (1 : ℝ) ^ 2 / h ^ 2) ^ 2
      ∀ (Φ Φhalf : ℕ → Fin M × Fin M → ℝ),
        Φ 0 = exactGrid M h exactSolConst 0 →
        IsCNTrajectory 1 1 1 M (fun _ ↦ 1) 2 S₂ pt Φ Φhalf →
        (1 / 50 : ℝ) ^ 2 ≤ NumericalAnalysis.cellNormSq M h (Φ N - exactGrid M h exactSolConst 1) ∧
          (1 / 50 : ℝ) ≤
            NumericalAnalysis.gridLinftyNorm (Φ N - exactGrid M h exactSolConst 1)) ∧
    ¬ (∃ C₁ C₂ : ℝ, ∀ {M N : ℕ}, 0 < M → ∀ (pt : TimePartition 1 N) {S₂ : ℝ},
        ((2 : ℝ) / 4 + (1 : ℝ) ^ 2 / (1 / (M : ℝ)) ^ 2) ^ 2 ≤ S₂ →
        ∀ (Φ Φhalf : ℕ → Fin M × Fin M → ℝ),
          Φ 0 = exactGrid M (1 / (M : ℝ)) exactSolConst 0 →
          IsCNTrajectory 1 1 1 M (fun _ ↦ 1) 2 S₂ pt Φ Φhalf →
          ∀ n : Fin N,
            let h : ℝ := 1 / (M : ℝ)
            (1 : ℝ) ^ 2 * NumericalAnalysis.gradNormSq M h
                (Φ (n.1 + 1) - exactGrid M h exactSolConst (pt.nodes n.succ)) +
              2 * NumericalAnalysis.cellNormSq M h
                (Φ (n.1 + 1) - exactGrid M h exactSolConst (pt.nodes n.succ)) ≤
              C₁ * Real.exp (C₂ * 1) * (pt.maxStep ^ 4 + h ^ 4)) ∧
    ¬ (∃ C₁ C₂ : ℝ, ∀ {M N : ℕ}, 0 < M → ∀ (pt : TimePartition 1 N) {S₂ : ℝ},
        ((2 : ℝ) / 4 + (1 : ℝ) * (1 : ℝ) ^ 2 / (1 / (M : ℝ)) ^ 2) ^ 2 ≤ S₂ →
        ∀ (Φ Φhalf : ℕ → Fin M × Fin M → ℝ),
          Φ 0 = exactGrid M (1 / (M : ℝ)) exactSolConst 0 →
          IsCNTrajectory 1 1 1 M (fun _ ↦ 1) 2 S₂ pt Φ Φhalf →
          ∀ n : Fin N,
            NumericalAnalysis.gridLinftyNorm
                (Φ (n.1 + 1) - exactGrid M (1 / (M : ℝ)) exactSolConst (pt.nodes n.succ)) ≤
              C₁ * Real.exp (C₂ * 1) * (pt.maxStep ^ 2 + (1 / (M : ℝ)) ^ 2)) := by
  have hS₁_const : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        (1 : ℝ) * doubleWellSecondDeriv ρ ≤ 2 := fun ρ hρ ↦ by
    rw [(hasDerivWithinAt_const ρ (Set.Icc (-1 : ℝ) 1) (1 : ℝ)).derivWithin
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) ρ hρ),
      zero_mul, zero_add, one_mul, doubleWellSecondDeriv_def]
    nlinarith [hρ.1, hρ.2]
  have hcore : ∀ (N : ℕ) (hN2 : 2 ≤ N),
      let hN : 0 < N := by omega
      let M : ℕ := N ^ 2
      let h : ℝ := 1 / (M : ℝ)
      let pt : TimePartition 1 N := TimePartition.uniform one_pos hN
      let S₂ : ℝ := (2 / 4 + (1 : ℝ) ^ 2 / h ^ 2) ^ 2
      ∀ (Φ Φhalf : ℕ → Fin M × Fin M → ℝ),
        Φ 0 = exactGrid M h exactSolConst 0 →
        IsCNTrajectory 1 1 1 M (fun _ ↦ 1) 2 S₂ pt Φ Φhalf →
        (1 / 50 : ℝ) ^ 2 ≤ NumericalAnalysis.cellNormSq M h (Φ N - exactGrid M h exactSolConst 1) ∧
          (1 / 50 : ℝ) ≤
            NumericalAnalysis.gridLinftyNorm (Φ N - exactGrid M h exactSolConst 1) := by
    intro N hN2 hN M h pt S₂ Φ Φhalf hinit htraj
    have hM_pos : 0 < M := sq_pos_of_pos hN
    have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hN_pos : (0 : ℝ) < N := by linarith
    have hM_cast : (M : ℝ) = (N : ℝ) ^ 2 := by dsimp only [M]; push_cast; rfl
    have hh_pos : 0 < h := by dsimp only [h]; positivity
    have hh_inv : 1 / h ^ 2 = (N : ℝ) ^ 4 := by
      dsimp only [h]; rw [hM_cast]; field_simp [hN_pos.ne']
    have hS₂_ge : (N : ℝ) ^ 8 ≤ S₂ := by
      dsimp only [S₂]
      have h1 : (N : ℝ) ^ 4 ≤ 2 / 4 + (1 : ℝ) ^ 2 / h ^ 2 := by
        rw [one_pow, hh_inv]; linarith
      calc (N : ℝ) ^ 8 = ((N : ℝ) ^ 4) ^ 2 := by ring
        _ ≤ (2 / 4 + (1 : ℝ) ^ 2 / h ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have hS₂_pos : 0 < S₂ := lt_of_lt_of_le (by positivity) hS₂_ge
    have hinit_mbp : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |exactSolConst (x, y, 0)| ≤ 1 := fun x _ y _ ↦ (exactSolConst_init_abs_le_one x y).2
    have hΦ0_bd : NumericalAnalysis.gridLinftyNorm (Φ 0) ≤ 1 := by
      rw [hinit]; exact gridLinftyNorm_exactGrid_le_one one_pos hinit_mbp M
    have hS₂_mbp : (2 / 4 + 1 * (1 : ℝ) ^ 2 / (1 / (M : ℝ)) ^ 2) ^ 2 ≤ S₂ := by
      dsimp only [S₂, h]; norm_num
    obtain ⟨hΦ_mbp, hΦhalf_mbp⟩ := cn_mbp_unconditional (L := 1) pt one_pos hM_pos
      contDiffOn_const (fun _ _ ↦ zero_le_one) hS₁_const (fun _ _ ↦ le_rfl) hS₂_mbp hΦ0_bd htraj
    let avg : ℕ → ℝ := fun k ↦ (∑ p : Fin M × Fin M, Φ k p) / (M : ℝ) ^ 2
    have hstep_avg : ∀ k : Fin N, |avg (k.1 + 1) - avg k.1| ≤ 5 / (N : ℝ) ^ 7 := by
      intro k
      have hτ_eq : pt.step k = 1 / (N : ℝ) := TimePartition.uniform_step one_pos hN k
      have hτ_pos : 0 < pt.step k := pt.step_pos k
      have hbd := cellAvg_sub_le_of_cnStep_constMob hM_pos hh_pos (by norm_num : (0 : ℝ) ≤ 2)
        hS₂_pos hτ_pos (hΦ_mbp k.1 (Nat.le_of_lt k.isLt)) (hΦhalf_mbp k)
        (hΦ_mbp (k.1 + 1) (Nat.succ_le_of_lt k.isLt)) (htraj k)
      have hS₂τ : (N : ℝ) ^ 7 ≤ S₂ * pt.step k := by
        rw [hτ_eq]
        calc (N : ℝ) ^ 7 = (N : ℝ) ^ 8 * (1 / (N : ℝ)) := by field_simp [hN_pos.ne']
          _ ≤ S₂ * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_right hS₂_ge (by positivity)
      calc |avg (k.1 + 1) - avg k.1|
          ≤ (1 + 2 * 2) / (S₂ * pt.step k) := hbd
        _ = 5 / (S₂ * pt.step k) := by norm_num
        _ ≤ 5 / (N : ℝ) ^ 7 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hS₂τ
    have htel : |avg N - avg 0| ≤ 5 / (N : ℝ) ^ 6 := by
      have hsum_eq : avg N - avg 0 = ∑ k ∈ Finset.range N, (avg (k + 1) - avg k) :=
        (Finset.sum_range_sub avg N).symm
      rw [hsum_eq]
      calc |∑ k ∈ Finset.range N, (avg (k + 1) - avg k)|
          ≤ ∑ k ∈ Finset.range N, |avg (k + 1) - avg k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range N, (5 / (N : ℝ) ^ 7) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            exact hstep_avg ⟨k, Finset.mem_range.1 hk⟩
        _ = (N : ℝ) * (5 / (N : ℝ) ^ 7) := by simp
        _ = 5 / (N : ℝ) ^ 6 := by field_simp [hN_pos.ne']
    have havg0 : avg 0 = 1 / 2 := by
      dsimp only [avg]
      have hconst : ∀ p : Fin M × Fin M, Φ 0 p = 1 / 2 := fun p ↦ by
        rw [hinit, exactGrid_apply]; exact (exactSolConst_init_abs_le_one _ _).1
      simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM_pos.ne'
      field_simp [hM_ne]
    have hN6_ge : (64 : ℝ) ≤ (N : ℝ) ^ 6 := by
      calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
        _ ≤ (N : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hN_ge2 6
    have h5N6_le : 5 / (N : ℝ) ^ 6 ≤ 5 / 64 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN6_ge
    have havgN_le : avg N ≤ 1 / 2 + 5 / 64 := by
      have := (abs_sub_le_iff.1 htel).1
      linarith
    set err : Fin M × Fin M → ℝ := Φ N - exactGrid M h exactSolConst 1
    have hex1 : ∀ p : Fin M × Fin M, exactGrid M h exactSolConst 1 p = exactSolConst (0, 0, 1) :=
      fun p ↦ by rw [exactGrid_apply]; rfl
    have herr_avg : (1 / 50 : ℝ) ≤ |(∑ p : Fin M × Fin M, err p) / (M : ℝ) ^ 2| := by
      have hsum_err : (∑ p : Fin M × Fin M, err p) / (M : ℝ) ^ 2 =
          avg N - exactSolConst (0, 0, 1) := by
        dsimp only [err, avg]
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, hex1, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
        have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM_pos.ne'
        field_simp [hM_ne]
      rw [hsum_err]
      have hex_gt := three_fifths_lt_exactSolConst_one
      have hneg : avg N - exactSolConst (0, 0, 1) ≤ -(7 / 320 : ℝ) := by linarith
      rw [abs_of_neg (by linarith)]; linarith
    have hlinf_ge : (1 / 50 : ℝ) ≤ NumericalAnalysis.gridLinftyNorm err := by
      have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
      have hsum_abs : |(∑ p : Fin M × Fin M, err p) / (M : ℝ) ^ 2| ≤
          NumericalAnalysis.gridLinftyNorm err := by
        rw [abs_div, abs_of_pos hM2_pos, div_le_iff₀' hM2_pos]
        calc |∑ p : Fin M × Fin M, err p|
            ≤ ∑ p : Fin M × Fin M, |err p| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p : Fin M × Fin M, NumericalAnalysis.gridLinftyNorm err :=
              Finset.sum_le_sum fun p _ ↦ NumericalAnalysis.abs_apply_le_gridLinftyNorm err p
          _ = (M : ℝ) ^ 2 * NumericalAnalysis.gridLinftyNorm err := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                nsmul_eq_mul]; push_cast; ring
      exact herr_avg.trans hsum_abs
    have hcell_ge : (1 / 50 : ℝ) ^ 2 ≤ NumericalAnalysis.cellNormSq M h err := by
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM_pos.ne'
      have hcs : (∑ p : Fin M × Fin M, err p * 1) ^ 2 ≤
          (∑ p : Fin M × Fin M, err p ^ 2) * ∑ _p : Fin M × Fin M, (1 : ℝ) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ err (fun _ ↦ 1)
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at hcs
      have hsq_avg : ((∑ p : Fin M × Fin M, err p) / (M : ℝ) ^ 2) ^ 2 ≤
          NumericalAnalysis.cellNormSq M h err := by
        rw [NumericalAnalysis.cellNormSq_apply]
        have hh2 : h ^ 2 = 1 / ((M : ℝ) ^ 2) := by dsimp only [h]; ring
        rw [hh2]
        have hM4_pos : (0 : ℝ) < ((M : ℝ) ^ 2) ^ 2 := by positivity
        rw [div_pow, div_le_iff₀ hM4_pos]
        calc (∑ p : Fin M × Fin M, err p) ^ 2
            ≤ (∑ p : Fin M × Fin M, err p ^ 2) * ((M : ℝ) * (M : ℝ)) := hcs
          _ = 1 / (M : ℝ) ^ 2 * (∑ p : Fin M × Fin M, err p ^ 2) * ((M : ℝ) ^ 2) ^ 2 := by
              field_simp [hM_ne]
      have h150 : (1 / 50 : ℝ) ^ 2 ≤ ((∑ p : Fin M × Fin M, err p) / (M : ℝ) ^ 2) ^ 2 := by
        calc (1 / 50 : ℝ) ^ 2
            ≤ |(∑ p : Fin M × Fin M, err p) / (M : ℝ) ^ 2| ^ 2 :=
              pow_le_pow_left₀ (by norm_num) herr_avg 2
          _ = ((∑ p : Fin M × Fin M, err p) / (M : ℝ) ^ 2) ^ 2 := sq_abs _
      exact h150.trans hsq_avg
    exact ⟨hcell_ge, hlinf_ge⟩
  refine ⟨hcore, ?_, ?_⟩
  · rintro ⟨C₁, C₂, hH1⟩
    let K : ℝ := max (|C₁| * Real.exp (C₂ * 1)) 1
    have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 2 (2500 * K))
    have hN2 : 2 ≤ N := by
      have : (2 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN_gt
      exact_mod_cast this.le
    have hN_pos : 0 < N := by omega
    set M : ℕ := N ^ 2
    have hM_pos : 0 < M := sq_pos_of_pos hN_pos
    set h : ℝ := 1 / (M : ℝ)
    let pt : TimePartition 1 N := TimePartition.uniform one_pos hN_pos
    let S₂ : ℝ := ((2 : ℝ) / 4 + (1 : ℝ) ^ 2 / h ^ 2) ^ 2
    have hinit_mbp : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |exactSolConst (x, y, 0)| ≤ 1 := fun x _ y _ ↦ (exactSolConst_init_abs_le_one x y).2
    have hS₂_cond : ((2 : ℝ) / 4 + 1 * (1 : ℝ) ^ 2 / h ^ 2) ^ 2 ≤ S₂ := by
      dsimp only [S₂]; norm_num
    obtain ⟨Φ, Φhalf, hinit, htraj, _⟩ := exists_cnTrajectory_unconditional
      (LΩ := 1) (T := 1) (ε := 1) (M := M) (S₁ := 2) (S₂ := S₂) (L := 1)
      pt one_pos hM_pos contDiffOn_const (fun _ _ ↦ zero_le_one) hS₁_const (fun _ _ ↦ le_rfl)
      hS₂_cond (exactGrid M h exactSolConst 0)
      (gridLinftyNorm_exactGrid_le_one one_pos hinit_mbp M)
    have hlow : (1 / 50 : ℝ) ^ 2 ≤ NumericalAnalysis.cellNormSq M h
        (Φ N - exactGrid M h exactSolConst 1) := (hcore N hN2 Φ Φhalf hinit htraj).1
    let nLast : Fin N := ⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩
    have hn_succ : nLast.1 + 1 = N := Nat.sub_add_cancel hN_pos
    have hnode_last : pt.nodes nLast.succ = 1 := by
      have hsucc : nLast.succ = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hn_succ
      rw [hsucc, pt.last_eq]
    have hup : (1 : ℝ) ^ 2 * NumericalAnalysis.gradNormSq M h
          (Φ N - exactGrid M h exactSolConst 1) +
        2 * NumericalAnalysis.cellNormSq M h (Φ N - exactGrid M h exactSolConst 1) ≤
        C₁ * Real.exp (C₂ * 1) * (pt.maxStep ^ 4 + h ^ 4) := by
      have hup0 := hH1 hM_pos pt (le_rfl : ((2 : ℝ) / 4 + (1 : ℝ) ^ 2 / h ^ 2) ^ 2 ≤ S₂)
        Φ Φhalf hinit htraj nLast
      dsimp only at hup0
      rwa [hn_succ, hnode_last] at hup0
    have hgrad_nn : 0 ≤ (1 : ℝ) ^ 2 * NumericalAnalysis.gradNormSq M h
        (Φ N - exactGrid M h exactSolConst 1) :=
      mul_nonneg (sq_nonneg _) (NumericalAnalysis.gradNormSq_nonneg M h _)
    have hmax_eq : pt.maxStep = 1 / (N : ℝ) := TimePartition.uniform_maxStep one_pos hN_pos
    have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
    have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN_pos
    have hh_le_N : h ≤ 1 / (N : ℝ) := by
      dsimp only [h, M]; push_cast
      exact one_div_le_one_div_of_le hN_real_pos (by nlinarith)
    have hpow4_le : pt.maxStep ^ 4 + h ^ 4 ≤ 2 / (N : ℝ) := by
      have h1N_le1 : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ hN_ge1 hN_real_pos.le
      have hp1 : (1 / (N : ℝ)) ^ 4 ≤ 1 / (N : ℝ) := by
        calc (1 / (N : ℝ)) ^ 4 ≤ (1 / (N : ℝ)) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) h1N_le1 (by omega)
          _ = 1 / (N : ℝ) := pow_one _
      have hp2 : h ^ 4 ≤ 1 / (N : ℝ) :=
        (pow_le_pow_left₀ (by dsimp only [h]; positivity) hh_le_N 4).trans hp1
      calc pt.maxStep ^ 4 + h ^ 4 = (1 / (N : ℝ)) ^ 4 + h ^ 4 := by rw [hmax_eq]
        _ ≤ 1 / (N : ℝ) + 1 / (N : ℝ) := add_le_add hp1 hp2
        _ = 2 / (N : ℝ) := by ring
    have hC_le : C₁ * Real.exp (C₂ * 1) ≤ K :=
      (mul_le_mul_of_nonneg_right (le_abs_self C₁) (Real.exp_pos _).le).trans (le_max_left _ _)
    have hrhs_lt : C₁ * Real.exp (C₂ * 1) * (pt.maxStep ^ 4 + h ^ 4) < 2 * (1 / 50 : ℝ) ^ 2 := by
      have h2500 : 2500 * K < N := lt_of_le_of_lt (le_max_right _ _) hN_gt
      have hKN : K * (2 / (N : ℝ)) < 1 / 1250 := by
        rw [mul_div_assoc', div_lt_iff₀ hN_real_pos]
        linarith
      calc C₁ * Real.exp (C₂ * 1) * (pt.maxStep ^ 4 + h ^ 4)
          ≤ K * (pt.maxStep ^ 4 + h ^ 4) :=
            mul_le_mul_of_nonneg_right hC_le (by positivity)
        _ ≤ K * (2 / (N : ℝ)) := mul_le_mul_of_nonneg_left hpow4_le hK_pos.le
        _ < 1 / 1250 := hKN
        _ = 2 * (1 / 50 : ℝ) ^ 2 := by norm_num
    linarith
  · rintro ⟨C₁, C₂, hLinf⟩
    let K : ℝ := max (|C₁| * Real.exp (C₂ * 1)) 1
    have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 2 (100 * K))
    have hN2 : 2 ≤ N := by
      have : (2 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN_gt
      exact_mod_cast this.le
    have hN_pos : 0 < N := by omega
    set M : ℕ := N ^ 2
    have hM_pos : 0 < M := sq_pos_of_pos hN_pos
    set h : ℝ := 1 / (M : ℝ)
    let pt : TimePartition 1 N := TimePartition.uniform one_pos hN_pos
    let S₂ : ℝ := (2 / 4 + (1 : ℝ) ^ 2 / h ^ 2) ^ 2
    have hinit_mbp : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |exactSolConst (x, y, 0)| ≤ 1 := fun x _ y _ ↦ (exactSolConst_init_abs_le_one x y).2
    have hS₂_cond : ((2 : ℝ) / 4 + (1 : ℝ) * (1 : ℝ) ^ 2 / h ^ 2) ^ 2 ≤ S₂ := by
      dsimp only [S₂]; norm_num
    obtain ⟨Φ, Φhalf, hinit, htraj, _⟩ := exists_cnTrajectory_unconditional
      (LΩ := 1) (T := 1) (ε := 1) (M := M) (S₁ := 2) (S₂ := S₂) (L := 1)
      pt one_pos hM_pos contDiffOn_const (fun _ _ ↦ zero_le_one) hS₁_const (fun _ _ ↦ le_rfl)
      hS₂_cond (exactGrid M h exactSolConst 0)
      (gridLinftyNorm_exactGrid_le_one one_pos hinit_mbp M)
    have hlow : (1 / 50 : ℝ) ≤ NumericalAnalysis.gridLinftyNorm
        (Φ N - exactGrid M h exactSolConst 1) := (hcore N hN2 Φ Φhalf hinit htraj).2
    let nLast : Fin N := ⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩
    have hn_succ : nLast.1 + 1 = N := Nat.sub_add_cancel hN_pos
    have hnode_last : pt.nodes nLast.succ = 1 := by
      have hsucc : nLast.succ = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hn_succ
      rw [hsucc, pt.last_eq]
    have hup : NumericalAnalysis.gridLinftyNorm (Φ N - exactGrid M h exactSolConst 1) ≤
        C₁ * Real.exp (C₂ * 1) * (pt.maxStep ^ 2 + h ^ 2) := by
      have hup0 := hLinf hM_pos pt hS₂_cond Φ Φhalf hinit htraj nLast
      rwa [hn_succ, hnode_last] at hup0
    have hmax_eq : pt.maxStep = 1 / (N : ℝ) := TimePartition.uniform_maxStep one_pos hN_pos
    have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
    have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN_pos
    have hh_le_N : h ≤ 1 / (N : ℝ) := by
      dsimp only [h, M]; push_cast
      exact one_div_le_one_div_of_le hN_real_pos (by nlinarith)
    have hpow2_le : pt.maxStep ^ 2 + h ^ 2 ≤ 2 / (N : ℝ) := by
      have h1N_le1 : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ hN_ge1 hN_real_pos.le
      have hp1 : (1 / (N : ℝ)) ^ 2 ≤ 1 / (N : ℝ) := by
        calc (1 / (N : ℝ)) ^ 2 ≤ (1 / (N : ℝ)) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) h1N_le1 (by omega)
          _ = 1 / (N : ℝ) := pow_one _
      have hp2 : h ^ 2 ≤ 1 / (N : ℝ) :=
        (pow_le_pow_left₀ (by dsimp only [h]; positivity) hh_le_N 2).trans hp1
      calc pt.maxStep ^ 2 + h ^ 2 = (1 / (N : ℝ)) ^ 2 + h ^ 2 := by rw [hmax_eq]
        _ ≤ 1 / (N : ℝ) + 1 / (N : ℝ) := add_le_add hp1 hp2
        _ = 2 / (N : ℝ) := by ring
    have hC_le : C₁ * Real.exp (C₂ * 1) ≤ K :=
      (mul_le_mul_of_nonneg_right (le_abs_self C₁) (Real.exp_pos _).le).trans (le_max_left _ _)
    have hrhs_lt : C₁ * Real.exp (C₂ * 1) * (pt.maxStep ^ 2 + h ^ 2) < 1 / 50 := by
      have h100 : 100 * K < N := lt_of_le_of_lt (le_max_right _ _) hN_gt
      have hKN : K * (2 / (N : ℝ)) < 1 / 50 := by
        rw [mul_div_assoc', div_lt_iff₀ hN_real_pos]
        linarith
      calc C₁ * Real.exp (C₂ * 1) * (pt.maxStep ^ 2 + h ^ 2)
          ≤ K * (pt.maxStep ^ 2 + h ^ 2) :=
            mul_le_mul_of_nonneg_right hC_le (by positivity)
        _ ≤ K * (2 / (N : ℝ)) := mul_le_mul_of_nonneg_left hpow2_le hK_pos.le
        _ < 1 / 50 := hKN
    linarith

end Papers.arxiv_2310_19663
