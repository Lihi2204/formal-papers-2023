module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Gaby, Xiaojing Ye, Haomin Zhou,
   "Neural Control of Parametric Solutions for High-Dimensional Evolution PDEs",
   arXiv:2302.00045, https://arxiv.org/abs/2302.00045, DOI: https://doi.org/10.1137/23m1549870.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ForwardEuler
public import Papers.arxiv_2302_00045.Architectures
public import Papers.arxiv_2302_00045.Benchmarks
public import Papers.arxiv_2302_00045.Synthesis

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Formal Counterexamples Accompanying `README.md#formalization-notes`

Formal, machine-checked counterexamples on canonical carriers witnessing each mathematical
discrepancy documented in `README.md#formalization-notes` for `arXiv:2302.00045`:

1. **IVP boundary domain (`main.tex` lines 373, 576, `\eqref{eq:pde}`)**: requiring `u = 0` on
   `closure Ω × [0, T]` rather than `frontier Ω × [0, T]` is incompatible with nonzero Dirichlet
   initial data such as `normalizedBoxSineMode`
   (`erratum_ivp_zero_on_closure_incompatible_nonzero_init`).
2. **Example 3.1 DNN bounds (`main.tex` lines 749–763)**: coordinatewise
   `|c_j|^2 < C_0` does not imply `‖u_θ‖_{L^2(Ω)}^2 ≤ C_0` for `m ≥ 2`, and
   `‖φ̂_j - φ_j‖_2 ≤ ε_bar / (2 √(m C_0 |Ω|))` does not imply `‖∑_j α_j (φ̂_j - φ_j)‖_2 ≤ ε_bar / 2`
   across `𝓖^{C, γ}` when `C` is large relative to `C_0`
   (`erratum_example31_box_norm_and_coeff_bound_counterexample`).
3. **Proposition 3.3 step-size factor of two (`main.tex` lines 894–898 vs. 1622–1628,
   `\label{prop:F_exists}` vs. `\label{lem:appendix}`)**: because `∇ ψ_θ(w) = 2 (G(θ) w - p(θ))`
   has Lipschitz constant `2 ‖G(θ)‖ ≤ 2 λ_G`, choosing `h = 9 / 10 ∈ (0, 1 / λ_G)` (`λ_G = 1`)
   violates `\eqref{eq:psiK_bound}` at `K = 1`
   (`erratum_prop33_step_size_factor_two_counterexample`).
4. **Theorem 3.5 unguarded negative-rate Grönwall step (`main.tex` lines 1019, 1085–1090) &
   Corollary 3.7 parabolic term (`main.tex` line 1115)**:
   on the 1D Dirichlet heat equation (`Ω = (0, 1)`, `λ = 1`, `B = 0`, `L_f = 0`, `C_p = 1`) with
   smooth sine-mode ROM (`ε_bar = 0`), `u^* = 0`, and zero control (`ε = 2 π^2`, `ε_0 = 1`), both
   `e^{(-1/C_p) t} (ε_0 + ε_bar t)` and `e^{(-1/C_p) t} (ε_0 + ε t)` fall strictly below the actual
   `L^2(Ω)` error `1` at `t = 10` (`erratum_thm35_unguarded_decay_counterexample`).
5. **Corollary 3.7 missing ROM Lipschitz factor & discrete subset invariance (`main.tex` lines
   1115, 1125, 1148)**: scaling a 1D sine-mode ROM by
   `κ = 100` makes the Forward Euler `L^2(Ω)` ROM discretization error exceed the
   `L_u`-independent expression `L_V M_V |Ω| h / 2 * (e^{L_V t} - 1)`
   (`erratum_cor37_missing_rom_lipschitz_counterexample`), while
   `NumericalAnalysis.forwardEulerStep_sq_subset_invariance_counterexample` witnesses exit from
   `closure Θ` without discrete subset invariance.
6. **Section 4.3 periodic vs. homogeneous Dirichlet transport (`main.tex` line 1325)** and
   **Section 4.4 `g_2` product index (`main.tex` line 1479)**: any `IsUnitCoordPeriodic` profile
   whose `onesVec 10` traveling wave vanishes on `frontier (openBox 0 1)` for `t ∈ [0, 1]` vanishes
   identically (`erratum_sec43_periodic_travelingWave_zero_on_frontier_trivial`), and the literal
   unrestricted product `sin(2π x_0) ∏_{i=1}^{10} sin(π x_i)` is not a Laplacian eigenfunction on
   `heatBenchmarkDomain` (`erratum_sec44_literal_g2_not_laplacian_eigenfunction`).

## Main declarations

- `erratum_ivp_zero_on_closure_incompatible_nonzero_init`
- `erratum_example31_box_norm_and_coeff_bound_counterexample`
- `erratum_prop33_step_size_factor_two_counterexample`
- `erratum_thm35_unguarded_decay_counterexample`
- `erratum_cor37_missing_rom_lipschitz_counterexample`
- `erratum_sec43_periodic_travelingWave_zero_on_frontier_trivial`
- `literalHeatMode2`, `erratum_sec44_literal_g2_not_laplacian_eigenfunction`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_00045

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric NumericalAnalysis PDE Set
  TauCeti TauCeti.PDE TopologicalSpace
open PaperLib.Analysis.PDE
open scoped ContDiff ENNReal Gradient Matrix Real RealInnerProductSpace Topology

/-! ### 1. IVP Boundary Domain (`closure Ω` vs. `frontier Ω`) -/

/-- Requiring `u = 0` on `closure Ω × [0, 1]` (rather than `frontier Ω × [0, 1]`) in
`\eqref{eq:pde}` (`main.tex` lines 373, 576) is incompatible with the nonzero
homogeneous-Dirichlet initial mode `normalizedBoxSineMode 0 1 1` on `Ω = (0, 1)`. -/
theorem erratum_ivp_zero_on_closure_incompatible_nonzero_init :
    let Ω := openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)
    let g := normalizedBoxSineMode (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1)
    (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 1))), g x = 0) ∧
    (∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))), g x ≠ 0) ∧
    ¬ ∃ u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))), u 0 x = g x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin 1))), u t x = 0) := by
  intro Ω g
  have hab : ∀ i : Fin 1, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  let x_mid : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (1 / 2 : ℝ)
  have hx_mem : x_mid ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [coe_openBox]; intro _; change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1; norm_num
  have hg_ne : g x_mid ≠ 0 := by
    dsimp only [g]
    rw [normalizedBoxSineMode_apply, boxSineMode_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, sub_zero, div_one]
    have harg : (1 : ℕ) * π * x_mid 0 = π / 2 := by
      change ((1 : ℕ) : ℝ) * π * (1 / 2 : ℝ) = π / 2; ring
    rw [harg, Real.sin_pi_div_two, mul_one]
    exact Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨fun x hx ↦ normalizedBoxSineMode_eq_zero_on_frontier hab _ hx, ⟨x_mid, hx_mem, hg_ne⟩,
    ?_⟩
  rintro ⟨u, hu_init, hu_cl⟩
  have h0 := hu_cl 0 ⟨le_rfl, zero_le_one⟩ x_mid (subset_closure hx_mem)
  rw [hu_init x_mid hx_mem] at h0
  exact hg_ne h0

/-! ### 2. Example 3.1 Coordinatewise Box & Basis Perturbation Counterexample -/

/-- Counterexample to the two unadjusted inequalities in Example 3.1 (`main.tex` lines 749–763):
(1) for `m = 2`, `C_0 = 1`, `c = (3/4, 3/4)` satisfies `|c_j|^2 < C_0` for every `j`, yet
`‖c‖^2 = 9/8 > C_0`; and (2) on `H = lp (fun _ : ℕ ↦ ℝ) 2` with `C_0 = 1`, `C = 100`, `γ = 2`,
`m = 2`, `ε_bar = 1`, `vol = 1`, there exist `f ∈ MemSpectralDecayClass φ C γ` and perturbed vectors
`φ_hat` satisfying `‖φ_hat j - φ j‖ ≤ ε_bar / (2 * √(m * C_0 * vol))` such that
`‖∑ j : Fin 2, ⟪f, φ j⟫_ℝ • (φ_hat j - φ j)‖ > ε_bar / 2`. -/
theorem erratum_example31_box_norm_and_coeff_bound_counterexample :
    (∃ c : EuclideanSpace ℝ (Fin 2),
      (∀ j : Fin 2, |c j| ^ 2 < (1 : ℝ)) ∧ (1 : ℝ) < ‖c‖ ^ 2) ∧
    (let H := lp (fun _ : ℕ ↦ ℝ) 2
     let φ : HilbertBasis ℕ ℝ H := default
     ∃ (f : H) (φ_hat : Fin 2 → H),
       MemSpectralDecayClass φ 100 2 f ∧
       (∀ j : Fin 2, ‖φ_hat j - φ j‖ ≤ 1 / (2 * Real.sqrt ((2 : ℝ) * 1 * 1))) ∧
       (1 : ℝ) / 2 < ‖∑ j : Fin 2, ⟪f, φ j⟫_ℝ • (φ_hat j - φ j)‖) := by
  constructor
  · let c : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ (3 / 4 : ℝ)
    refine ⟨c, fun _ ↦ ?_, ?_⟩
    · change |(3 / 4 : ℝ)| ^ 2 < 1; norm_num
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change (1 : ℝ) < (3 / 4 : ℝ) ^ 2 + (3 / 4 : ℝ) ^ 2; norm_num
  · intro H φ
    let δ : ℝ := 1 / (2 * Real.sqrt 2)
    let f : H := (10 : ℝ) • φ 0
    let φ_hat : Fin 2 → H := fun j ↦ if j.1 = 0 then φ 0 + δ • φ 0 else φ 1
    refine ⟨f, φ_hat, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · by_cases hj : j = 0
      · subst hj
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, φ.orthonormal.1 0]
        norm_num
      · rw [real_inner_smul_left, φ.orthonormal.2 (Ne.symm hj), mul_zero, abs_zero,
          zero_pow two_ne_zero]
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
    · fin_cases j
      · change ‖(φ 0 + δ • φ 0) - φ 0‖ ≤ _
        rw [add_sub_cancel_left, norm_smul, φ.orthonormal.1 0, mul_one,
          Real.norm_of_nonneg (by positivity)]
        norm_num [δ]
      · change ‖φ 1 - φ 1‖ ≤ _
        rw [sub_self, norm_zero]; positivity
    · rw [Fin.sum_univ_two]
      have h1 : φ_hat 1 - φ ((1 : Fin 2) : ℕ) = 0 := by
        change φ 1 - φ 1 = 0; exact sub_self _
      have h0 : φ_hat 0 - φ ((0 : Fin 2) : ℕ) = δ • φ 0 := by
        change (φ 0 + δ • φ 0) - φ 0 = δ • φ 0; exact add_sub_cancel_left _ _
      have hin0 : ⟪f, φ ((0 : Fin 2) : ℕ)⟫_ℝ = 10 := by
        change ⟪(10 : ℝ) • φ 0, φ 0⟫_ℝ = 10
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, φ.orthonormal.1 0]; ring
      rw [h0, h1, smul_zero, add_zero, hin0, smul_smul, norm_smul, φ.orthonormal.1 0, mul_one,
        Real.norm_of_nonneg (by positivity)]
      have hsq : ((1 : ℝ) / 2) ^ 2 < (10 * δ) ^ 2 := by
        have h10δ : 10 * δ = 5 / Real.sqrt 2 := by dsimp [δ]; ring
        rw [h10δ, div_pow, div_pow, Real.sq_sqrt zero_le_two]
        norm_num
      nlinarith [(by positivity : 0 < 10 * δ)]

/-! ### 3. Proposition 3.3 Step-Size Factor-of-Two Counterexample -/

/-- Counterexample to the unadjusted step-size range `h ∈ (0, 1 / λ_G)` in Proposition 3.3
(`main.tex` lines 894–898, `\eqref{eq:psiK_bound}`) on `Ω = (0, 1)` with unit-Gram ROM
`u θ x = θ 0 * g_mode x` (`‖G(0)‖ ≤ λ_G = 1`), constant target `F _ = g_mode`, optimal control
`v_opt = e_0` (`ψ_0(v_opt) = 0`), and `h = 9 / 10 ∈ (0, 1 / λ_G)`: at `K = 1`,
`ψ_0(unrolledGDControl u F μ h 1 0) - ψ_0(v_opt) = 16 / 25 > 5 / 9 = ‖0 - v_opt‖^2 / (2 * 1 * h)`
because `∇ ψ_θ(w) = 2 (G(θ) w - p(θ))` has Lipschitz constant `2 λ_G = 2`, requiring
`0 < h ≤ 1 / (2 λ_G)`. -/
theorem erratum_prop33_step_size_factor_two_counterexample :
    let Ω := openBox (0 : Fin 1 → ℝ) (fun _ ↦ 1)
    let g_mode := normalizedBoxSineMode (0 : Fin 1 → ℝ) (fun _ ↦ 1) (fun _ ↦ 1)
    let u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun θ x ↦ θ 0 * g_mode x
    let F : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ g_mode
    let v_opt : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let h : ℝ := 9 / 10
    0 < h ∧ h < 1 / (1 : ℝ) ∧
    ‖(gramMatrix u (volume.restrict Ω) 0).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 ∧
    tangentLoss u F (volume.restrict Ω) 0 v_opt = 0 ∧
    ‖(0 : EuclideanSpace ℝ (Fin 1)) - v_opt‖ ^ 2 / (2 * (1 : ℝ) * h) <
      tangentLoss u F (volume.restrict Ω) 0
        (unrolledGDControl u F (volume.restrict Ω) h 1 0) -
        tangentLoss u F (volume.restrict Ω) 0 v_opt := by
  intro Ω g_mode u F v_opt h
  have hg_sq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))), (g_mode x) ^ 2 = 1 :=
    setIntegral_norm_spatialGrad_sq_normalizedBoxSineMode_one.1
  have hpd_u : ∀ (θ' : EuclideanSpace ℝ (Fin 1)) (i : Fin 1),
      (fun x ↦ partialDeriv i (fun ζ ↦ u ζ x) θ') = g_mode := fun θ' i ↦ by
    fin_cases i; ext x
    have hclm : (fun ζ : EuclideanSpace ℝ (Fin 1) ↦ u ζ x) =
        fun ζ ↦ (g_mode x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ζ := by
      ext ζ; simp [u, mul_comm]
    rw [hclm, partialDeriv_clm]; simp [EuclideanSpace.single]
  have hG0 : gramMatrix u (volume.restrict Ω) 0 = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, gramMatrix_apply, Matrix.one_apply_eq]
    simp_rw [congrFun (hpd_u 0 0), ← sq]
    exact hg_sq
  have hclm_id : (gramMatrix u (volume.restrict Ω) 0).toEuclideanLin.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext w i
    change ((gramMatrix u (volume.restrict Ω) 0).mulVec w.ofLp) i = w i
    rw [hG0, Matrix.one_mulVec]
  have hp0 : loadVector u F (volume.restrict Ω) 0 0 = 1 := by
    rw [loadVector_apply]
    dsimp only [F]
    simp_rw [congrFun (hpd_u 0 0), ← sq]
    exact hg_sq
  have hv_loss : tangentLoss u F (volume.restrict Ω) 0 v_opt = 0 := by
    rw [tangentLoss_def]
    have hz : (fun x ↦ (paramDirectionalDeriv u 0 v_opt x - F (u 0) x) ^ 2) = fun _ ↦ 0 := by
      ext x
      rw [paramDirectionalDeriv_eq_sum, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, congrFun (hpd_u 0 0) x]
      simp [v_opt, F, EuclideanSpace.single]
    rw [hz]; exact integral_zero _ _
  have hw1 : unrolledGDControl u F (volume.restrict Ω) h 1 0 0 = 9 / 5 := by
    rw [unrolledGDControl_succ, unrolledGDControl_zero, map_zero, zero_sub]
    simp only [PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply, PiLp.neg_apply, hp0,
      smul_eq_mul, h]
    norm_num
  have hw1_loss : tangentLoss u F (volume.restrict Ω) 0
      (unrolledGDControl u F (volume.restrict Ω) h 1 0) = 16 / 25 := by
    rw [tangentLoss_def]
    have hfn : (fun x ↦
        (paramDirectionalDeriv u 0 (unrolledGDControl u F (volume.restrict Ω) h 1 0) x -
          F (u 0) x) ^ 2) = fun x ↦ (16 / 25 : ℝ) * (g_mode x) ^ 2 := by
      ext x
      rw [paramDirectionalDeriv_eq_sum, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, congrFun (hpd_u 0 0) x, hw1]
      dsimp only [F]; ring
    rw [hfn, integral_const_mul, hg_sq, mul_one]
  refine ⟨by norm_num [h], by norm_num [h], hclm_id ▸ ContinuousLinearMap.norm_id_le, hv_loss, ?_⟩
  have hv_norm : ‖(0 : EuclideanSpace ℝ (Fin 1)) - v_opt‖ = 1 := by
    rw [zero_sub, norm_neg]; simp [v_opt]
  rw [hv_norm, hv_loss, hw1_loss]
  norm_num [h]

/-! ### 4. Theorem 3.5 Unguarded Negative-Rate Grönwall Counterexample -/

/-- Counterexample to the unguarded negative-exponent factor in Theorem 3.5 (`main.tex` lines 1019,
1085–1090) and Corollary 3.7 (`main.tex` line 1115) on the 1D Dirichlet heat equation (`Ω = (0, 1)`,
`A = id`, `b = 0`, `f = 0`, `lam = 1`, `B = 0`, `L_f = 0`, `C_p = 1`) with smooth sine-mode ROM
(`ε_bar = 0`), zero PDE solution `u_star = 0`, zero control `V = 0` (`ε = 2 π^2`), and constant
trajectory `θ t = e_0` (`ε_0 = 1`): at `t = 10`, the true `L^2(Ω)` error equals `1`, strictly
exceeding both `e^{-10} * (1 + 0 * 10)` and `e^{-10} * (1 + 2 π^2 * 10)`. -/
theorem erratum_thm35_unguarded_decay_counterexample :
    let Ω := openBox (0 : Fin 1 → ℝ) (fun _ ↦ 1)
    let A : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let g_mode := normalizedBoxSineMode (0 : Fin 1 → ℝ) (fun _ ↦ 1) (fun _ ↦ 1)
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 2
    let u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun θ x ↦ θ 0 * g_mode x
    let θ₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    ∃ (hu_lp : ∀ θ' ∈ closure Θ, MemLp (u θ') 2 (volume.restrict Ω))
      (hz_lp : MemLp (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) 2 (volume.restrict Ω)),
      IsEvolutionIVPSolution (semilinearParabolicOp A 0 (fun _ _ ↦ 0)) Ω 10
        (fun _ ↦ 0) (fun _ _ ↦ 0) ∧
      HasTangentProjectionBound u (semilinearParabolicOp A 0 (fun _ _ ↦ 0))
        (volume.restrict Ω) Θ 0 ∧
      (∀ θ' ∈ closure Θ,
        Real.sqrt (tangentLoss u (semilinearParabolicOp A 0 (fun _ _ ↦ 0))
          (volume.restrict Ω) θ' 0) ≤ 2 * π ^ 2) ∧
      ‖(hu_lp θ₀ (subset_closure (by simp [Θ, θ₀]))).toLp (u θ₀) -
        hz_lp.toLp (fun _ ↦ 0)‖ = 1 ∧
      Real.exp ((-1 / (1 : ℝ)) * 10) * (1 + 0 * 10) < 1 ∧
      Real.exp ((-1 / (1 : ℝ)) * 10) * (1 + 2 * π ^ 2 * 10) < 1 := by
  intro Ω A g_mode Θ u θ₀
  have hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) := isBounded_openBox _ _
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hg_smooth : ContDiff ℝ ⊤ g_mode := contDiff_normalizedBoxSineMode _ _ _
  have hg_grad_smooth : ContDiff ℝ ⊤ (spatialGrad g_mode) := by
    rw [funext (spatialGrad_eq_gradient g_mode)]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm.contDiff.comp
      (hg_smooth.fderiv_right le_top)
  have hg_sq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))), (g_mode x) ^ 2 = 1 :=
    setIntegral_norm_spatialGrad_sq_normalizedBoxSineMode_one.1
  have hg_lp : MemLp g_mode 2 (volume.restrict Ω) := by
    refine (memLp_two_iff_integrable_sq hg_smooth.continuous.aestronglyMeasurable).mpr ?_
    exact Integrable.of_integral_ne_zero (by rw [hg_sq]; exact one_ne_zero)
  have hu_lp : ∀ θ' ∈ closure Θ, MemLp (u θ') 2 (volume.restrict Ω) :=
    fun θ' _ ↦ hg_lp.const_mul (θ' 0)
  have hz_lp : MemLp (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) 2 (volume.restrict Ω) :=
    memLp_const 0
  have hlap : ∀ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1),
      semilinearParabolicOp A 0 (fun _ _ ↦ 0) (fun y ↦ c * g_mode y) x =
        -π ^ 2 * c * g_mode x := fun c x ↦ by
    rw [semilinearParabolicOp_apply]
    simp only [A, ContinuousLinearMap.id_apply, Pi.zero_apply, inner_zero_left, add_zero]
    have hgrad_smul : spatialGrad (fun y ↦ c * g_mode y) = fun y ↦ c • spatialGrad g_mode y := by
      ext y i
      have hdy : DifferentiableAt ℝ g_mode y :=
        ((hg_smooth.of_le le_top : ContDiff ℝ 1 g_mode).differentiable one_ne_zero).differentiableAt
      simpa only [spatialGrad_apply, PiLp.smul_apply, smul_eq_mul] using
        partialDeriv_const_smul i c hdy
    have hdiv_smul : spatialDiv (fun y ↦ c • spatialGrad g_mode y) x =
        c * spatialDiv (spatialGrad g_mode) x := by
      rw [spatialDiv_apply, spatialDiv_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hgi : DifferentiableAt ℝ (fun y ↦ spatialGrad g_mode y i) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
          (((hg_grad_smooth.of_le le_top : ContDiff ℝ 1 (spatialGrad g_mode)).differentiable
            one_ne_zero).differentiableAt)
      simpa only [PiLp.smul_apply, smul_eq_mul] using partialDeriv_const_smul i c hgi
    rw [hgrad_smul, hdiv_smul,
      spatialDiv_spatialGrad ((hg_smooth.of_le le_top : ContDiff ℝ 2 g_mode).contDiffAt),
      laplacian_normalizedBoxSineMode]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Nat.cast_one, one_mul, Pi.zero_apply,
      sub_zero, div_one, Finset.sum_singleton]
    ring
  have hpd_u : ∀ (θ' : EuclideanSpace ℝ (Fin 1)) (i : Fin 1),
      (fun x ↦ partialDeriv i (fun ζ ↦ u ζ x) θ') = g_mode := fun θ' i ↦ by
    fin_cases i; ext x
    have hclm : (fun ζ : EuclideanSpace ℝ (Fin 1) ↦ u ζ x) =
        fun ζ ↦ (g_mode x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ζ := by
      ext ζ; simp [u, mul_comm]
    rw [hclm, partialDeriv_clm]; simp [EuclideanSpace.single]
  refine ⟨hu_lp, hz_lp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine isEvolutionIVPSolution_iff.mpr ⟨fun t _ x _ ↦ ?_, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
    have hz0 : semilinearParabolicOp A 0 (fun _ _ ↦ 0) (fun _ ↦ (0 : ℝ)) x = 0 := by
      simpa using hlap 0 x
    rw [hz0]; exact hasDerivAt_const t (0 : ℝ)
  · intro θ' _
    refine ⟨fun i ↦ by rw [hpd_u θ' i]; exact hg_lp, ?_, (-π ^ 2) • θ', ?_⟩
    · rw [show u θ' = fun y ↦ θ' 0 * g_mode y from rfl, funext (hlap (θ' 0))]
      exact hg_lp.const_mul (-π ^ 2 * θ' 0)
    · have hloss0 : tangentLoss u (semilinearParabolicOp A 0 (fun _ _ ↦ 0))
          (volume.restrict Ω) θ' ((-π ^ 2) • θ') = 0 := by
        rw [tangentLoss_def]
        have hz_fn : (fun x ↦ (paramDirectionalDeriv u θ' ((-π ^ 2) • θ') x -
            semilinearParabolicOp A 0 (fun _ _ ↦ 0) (u θ') x) ^ 2) = fun _ ↦ 0 := by
          ext x
          rw [paramDirectionalDeriv_eq_sum, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton, congrFun (hpd_u θ' 0) x,
            show u θ' = fun y ↦ θ' 0 * g_mode y from rfl, hlap (θ' 0) x, PiLp.smul_apply,
            smul_eq_mul]
          ring
        rw [hz_fn]; exact integral_zero _ _
      rw [hloss0, Real.sqrt_zero]
  · intro θ' hθ'
    have hcl : closure Θ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 :=
      closure_ball 0 (by norm_num)
    have hθ_norm : ‖θ'‖ ≤ 2 := by simpa [hcl, Metric.mem_closedBall, dist_zero_right] using hθ'
    have hθ0_abs : |θ' 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le θ' 0).trans hθ_norm
    have hloss_eq : tangentLoss u (semilinearParabolicOp A 0 (fun _ _ ↦ 0))
        (volume.restrict Ω) θ' 0 = (π ^ 2 * |θ' 0|) ^ 2 := by
      rw [tangentLoss_def]
      have hfn : (fun x ↦ (paramDirectionalDeriv u θ' 0 x -
          semilinearParabolicOp A 0 (fun _ _ ↦ 0) (u θ') x) ^ 2) =
          fun x ↦ (π ^ 2 * θ' 0) ^ 2 * (g_mode x) ^ 2 := by
        ext x
        rw [paramDirectionalDeriv_zero_right, zero_sub,
          show u θ' = fun y ↦ θ' 0 * g_mode y from rfl, hlap (θ' 0) x]
        ring
      rw [hfn, integral_const_mul, hg_sq, mul_one, mul_pow, mul_pow, sq_abs (θ' 0)]
    rw [hloss_eq, Real.sqrt_sq (by positivity)]
    nlinarith [sq_nonneg π]
  · have hmem0 : θ₀ ∈ closure Θ := subset_closure (by simp [Θ, θ₀])
    have hu0_eq : u θ₀ = g_mode := by ext x; simp [u, θ₀, EuclideanSpace.single]
    have hto1 : (hu_lp θ₀ hmem0).toLp (u θ₀) = hg_lp.toLp g_mode := by
      rw [MemLp.toLp_eq_toLp_iff, hu0_eq]
    have hto2 : hz_lp.toLp (fun _ ↦ 0) = 0 := by
      rw [Lp.ext_iff]; exact hz_lp.coeFn_toLp.trans (Lp.coeFn_zero ℝ 2 _).symm
    rw [hto1, hto2, sub_zero]
    have hsq1 : ‖hg_lp.toLp g_mode‖ ^ 2 = 1 := by
      rw [norm_lp_two_sq_eq_integral hg_lp.coeFn_toLp, hg_sq]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans ((congrArg Real.sqrt hsq1).trans Real.sqrt_one)
  · norm_num
  · have hexp10 : (1024 : ℝ) ≤ Real.exp 10 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ zero_le_two h2 10
      have hexp_pow : (Real.exp 1) ^ 10 = Real.exp 10 := by
        rw [← Real.exp_nat_mul]; norm_num
      norm_num at hpow; linarith
    have hexp_neg : Real.exp ((-1 / (1 : ℝ)) * 10) = (Real.exp 10)⁻¹ := by
      have hneg : (-1 / (1 : ℝ)) * 10 = -(10 : ℝ) := by ring
      rw [hneg, Real.exp_neg]
    rw [hexp_neg]
    have hpi_lt : 1 + 2 * π ^ 2 * 10 < 1024 := by
      nlinarith [Real.pi_gt_three, Real.pi_lt_four]
    rw [inv_mul_lt_iff₀ (Real.exp_pos 10)]
    linarith

/-! ### 4. Corollary 3.7 Missing ROM Lipschitz Factor Counterexample -/

/-- Counterexample to the `L_u`-independent Forward Euler ROM discretization bound in Corollary 3.7
(`main.tex` lines 1115, 1125): on `Ω = (0, 1)` with scaled ROM `u_κ θ x = 100 * θ 0 * g_mode x`,
`Θ = Metric.ball 0 2`, `V θ = -θ` (`L_V = 1`, `M_V = 2`), `θ t = e^{-t} e_0`, `h = 1`, and `n = 1`
(`t = 1`), all ODE and discrete-invariance hypotheses on `closure Θ` hold, yet
`‖toLp (u_κ (θ̂_1)) - toLp (u_κ (θ 1))‖ > L_V * M_V * |Ω| * h / 2 * (e^{L_V t} - 1)`. -/
theorem erratum_cor37_missing_rom_lipschitz_counterexample :
    let Ω := openBox (0 : Fin 1 → ℝ) (fun _ ↦ 1)
    let g_mode := normalizedBoxSineMode (0 : Fin 1 → ℝ) (fun _ ↦ 1) (fun _ ↦ 1)
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 2
    let u_κ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun θ x ↦ 100 * θ 0 * g_mode x
    let V : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun θ ↦ -θ
    let θ₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let θ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Real.exp (-t) • θ₀
    ∃ (hu_lp : ∀ θ' ∈ closure Θ, MemLp (u_κ θ') 2 (volume.restrict Ω))
      (hθ_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, θ τ ∈ closure Θ)
      (hiter_mem : ∀ k ≤ 1, eulerControlTrajectory V 1 (θ 0) k ∈ closure Θ),
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt θ (V (θ τ)) τ) ∧
      (∀ ζ ∈ closure Θ, ‖V ζ‖ ≤ 2) ∧
      (∀ ζ₁ ∈ closure Θ, ∀ ζ₂ ∈ closure Θ, ‖V ζ₁ - V ζ₂‖ ≤ 1 * ‖ζ₁ - ζ₂‖) ∧
      1 * 2 * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 1))) * 1 / 2 * (Real.exp (1 * 1) - 1) <
        ‖(hu_lp (eulerControlTrajectory V 1 (θ 0) 1) (hiter_mem 1 le_rfl)).toLp
            (u_κ (eulerControlTrajectory V 1 (θ 0) 1)) -
          (hu_lp (θ 1) (hθ_mem 1 ⟨zero_le_one, le_rfl⟩)).toLp (u_κ (θ 1))‖ := by
  intro Ω g_mode Θ u_κ V θ₀ θ
  have hg_smooth : ContDiff ℝ ⊤ g_mode := contDiff_normalizedBoxSineMode _ _ _
  have hg_sq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))), (g_mode x) ^ 2 = 1 :=
    setIntegral_norm_spatialGrad_sq_normalizedBoxSineMode_one.1
  have hg_lp : MemLp g_mode 2 (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq hg_smooth.continuous.aestronglyMeasurable).mpr
      (Integrable.of_integral_ne_zero (by rw [hg_sq]; exact one_ne_zero))
  have hu_lp : ∀ θ' ∈ closure Θ, MemLp (u_κ θ') 2 (volume.restrict Ω) :=
    fun θ' _ ↦ hg_lp.const_mul (100 * θ' 0)
  have hcl : closure Θ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 :=
    closure_ball 0 (by norm_num)
  have hθ0_norm : ‖θ₀‖ = 1 := by simp [θ₀]
  have hθ_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, θ τ ∈ closure Θ := fun τ hτ ↦ by
    rw [hcl, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), hθ0_norm, mul_one]
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hτ.1)]
  have hiter_mem : ∀ k ≤ 1, eulerControlTrajectory V 1 (θ 0) k ∈ closure Θ := fun k hk ↦ by
    interval_cases k
    · simpa [θ] using hθ_mem 0 ⟨le_rfl, zero_le_one⟩
    · have h1 : eulerControlTrajectory V 1 (θ 0) 1 = 0 := by
        simp [eulerControlTrajectory_succ, θ, V]
      rw [h1, hcl, Metric.mem_closedBall, dist_self]; norm_num
  refine ⟨hu_lp, hθ_mem, hiter_mem, fun τ _ ↦ ?_, fun ζ hζ ↦ ?_, fun ζ₁ _ ζ₂ _ ↦ ?_, ?_⟩
  · exact (((hasDerivAt_neg τ).exp).smul_const θ₀).congr_deriv (by simp [V, θ, neg_smul])
  · rw [hcl, Metric.mem_closedBall, dist_zero_right] at hζ
    simpa [V] using hζ
  · dsimp only [V]; rw [one_mul, neg_sub_neg, norm_sub_rev]
  · have hvol_le : volume.real (Ω : Set (EuclideanSpace ℝ (Fin 1))) ≤ 1 := by
      let S : Set (Fin 1 → ℝ) := Set.univ.pi fun _ : Fin 1 ↦ Set.Ioo (0 : ℝ) 1
      have hpre : (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm ⁻¹' S =
          (Ω : Set (EuclideanSpace ℝ (Fin 1))) := by ext x; simp [S, Ω, coe_openBox]
      have hms : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
      have hvol_eq : volume (Ω : Set (EuclideanSpace ℝ (Fin 1))) = 1 := by
        rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
          (Fin 1)).measure_preimage hms.nullMeasurableSet, volume_pi]
        simp [S, Real.volume_Ioo]
      simp [Measure.real, hvol_eq]
    have hdiff_ae :
        ⇑((hu_lp (eulerControlTrajectory V 1 (θ 0) 1) (hiter_mem 1 le_rfl)).toLp
            (u_κ (eulerControlTrajectory V 1 (θ 0) 1)) -
          (hu_lp (θ 1) (hθ_mem 1 ⟨zero_le_one, le_rfl⟩)).toLp (u_κ (θ 1))) =ᵐ[
          volume.restrict Ω]
        fun x ↦ -(100 * Real.exp (-1)) * g_mode x := by
      have he1 : eulerControlTrajectory V 1 (θ 0) 1 0 = 0 := by
        simp [eulerControlTrajectory_succ, θ, V]
      have hθ1 : θ 1 0 = Real.exp (-1) := by simp [θ, θ₀, EuclideanSpace.single]
      filter_upwards [Lp.coeFn_sub
          ((hu_lp _ (hiter_mem 1 le_rfl)).toLp _)
          ((hu_lp _ (hθ_mem 1 ⟨zero_le_one, le_rfl⟩)).toLp _),
        (hu_lp _ (hiter_mem 1 le_rfl)).coeFn_toLp,
        (hu_lp _ (hθ_mem 1 ⟨zero_le_one, le_rfl⟩)).coeFn_toLp] with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2, hx3]
      dsimp only [u_κ]; rw [he1, hθ1]; ring
    have hnorm_eq :
        ‖(hu_lp (eulerControlTrajectory V 1 (θ 0) 1) (hiter_mem 1 le_rfl)).toLp
            (u_κ (eulerControlTrajectory V 1 (θ 0) 1)) -
          (hu_lp (θ 1) (hθ_mem 1 ⟨zero_le_one, le_rfl⟩)).toLp (u_κ (θ 1))‖ =
        100 * Real.exp (-1) := by
      have hsq : ‖(hu_lp (eulerControlTrajectory V 1 (θ 0) 1) (hiter_mem 1 le_rfl)).toLp _ -
          (hu_lp (θ 1) (hθ_mem 1 ⟨zero_le_one, le_rfl⟩)).toLp _‖ ^ 2 =
          (100 * Real.exp (-1)) ^ 2 := by
        rw [norm_lp_two_sq_eq_integral hdiff_ae]
        have hfn : (fun x ↦ (-(100 * Real.exp (-1)) * g_mode x) ^ 2) =
            fun x ↦ (100 * Real.exp (-1)) ^ 2 * (g_mode x) ^ 2 := by ext x; ring
        rw [hfn, integral_const_mul, hg_sq, mul_one]
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans
        ((congrArg Real.sqrt hsq).trans (Real.sqrt_sq (by positivity)))
    rw [hnorm_eq]
    have hexp_neg1_ge : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have hsq := pow_le_pow_left₀ (by norm_num) hhalf 2
      have hexp_sq : (Real.exp (-1 / 2)) ^ 2 = Real.exp (-1) := by
        rw [sq, ← Real.exp_add]; ring_nf
      norm_num at hsq; linarith
    have hexp1_le : Real.exp 1 ≤ 4 := by
      rw [Real.exp_neg] at hexp_neg1_ge
      have hmul := mul_le_mul_of_nonneg_right hexp_neg1_ge (Real.exp_pos 1).le
      rw [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at hmul
      linarith
    have hexp_sub_nn : 0 ≤ Real.exp (1 * 1) - 1 := by
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1 * 1)]
    rw [mul_one] at hexp_sub_nn ⊢
    nlinarith [Real.exp_neg 1 ▸ hexp_neg1_ge]

/-! ### 5. Section 4.3 Periodic vs. Homogeneous Dirichlet Transport & Section 4.4 `g_2` Typo -/

/-- Any `IsUnitCoordPeriodic` profile `g : EuclideanSpace ℝ (Fin 10) → ℝ` whose `onesVec 10`
traveling wave vanishes on `frontier (openBox 0 1)` for all `t ∈ [0, 1]` (`main.tex` line 1325)
must vanish identically on all of `EuclideanSpace ℝ (Fin 10)`. -/
theorem erratum_sec43_periodic_travelingWave_zero_on_frontier_trivial
    {g : EuclideanSpace ℝ (Fin 10) → ℝ} (hper : IsUnitCoordPeriodic g)
    (hbdy : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ frontier (openBox (fun _ : Fin 10 ↦ (0 : ℝ)) (fun _ ↦ 1) :
        Set (EuclideanSpace ℝ (Fin 10))),
      travelingWave g (onesVec 10) t x = 0) :
    ∀ z : EuclideanSpace ℝ (Fin 10), g z = 0 := by
  intro z
  let Ω := openBox (fun _ : Fin 10 ↦ (0 : ℝ)) (fun _ ↦ 1)
  let t₀ : ℝ := Int.fract (-z 0)
  have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  let y : EuclideanSpace ℝ (Fin 10) := (WithLp.equiv 2 (Fin 10 → ℝ)).symm fun i ↦
    if i = 0 then 0 else Int.fract (z i + t₀)
  have hy_fr : y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 10))) := by
    let y_mid : EuclideanSpace ℝ (Fin 10) :=
      (WithLp.equiv 2 (Fin 10 → ℝ)).symm fun _ ↦ (1 / 2 : ℝ)
    let γ : ℝ → EuclideanSpace ℝ (Fin 10) := fun s ↦ (1 - s) • y + s • y_mid
    refine ⟨?_, ?_⟩
    · have hcont : Continuous γ := by fun_prop
      have hγ0 : γ 0 = y := by simp [γ]
      have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 y) :=
        hγ0 ▸ (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      rw [coe_openBox]; intro i
      have hy_i : 0 ≤ y i ∧ y i ≤ 1 := by
        dsimp only [y]
        change 0 ≤ (if i = 0 then (0 : ℝ) else Int.fract (z i + t₀)) ∧
          (if i = 0 then (0 : ℝ) else Int.fract (z i + t₀)) ≤ 1
        split_ifs
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      change (0 : ℝ) < (1 - s) * y i + s * (1 / 2) ∧ (1 - s) * y i + s * (1 / 2) < 1
      constructor <;> nlinarith [hy_i.1, hy_i.2, hs.1, hs.2]
    · rw [Ω.isOpen.interior_eq, coe_openBox]
      intro hin
      have h0 := (hin 0).1
      change (0 : ℝ) < 0 at h0
      exact lt_irrefl 0 h0
  let n_vec : Fin 10 → ℤ := fun i ↦ if i = 0 then ⌊-z 0⌋ else -⌊z i + t₀⌋
  have hshift_eq : y - t₀ • onesVec 10 =
      z + ∑ i : Fin 10, (n_vec i : ℝ) • EuclideanSpace.single i 1 := by
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, onesVec_apply, smul_eq_mul,
      mul_one]
    have hsum_i : (∑ j : Fin 10, (n_vec j : ℝ) • EuclideanSpace.single j (1 : ℝ)) i =
        (n_vec i : ℝ) := by
      have hfn : (∑ j : Fin 10, (n_vec j : ℝ) • EuclideanSpace.single j (1 : ℝ)) i =
          ∑ j : Fin 10, ((n_vec j : ℝ) • EuclideanSpace.single j (1 : ℝ)) i := by
        change (EuclideanSpace.proj (𝕜 := ℝ) i)
            (∑ j : Fin 10, (n_vec j : ℝ) • EuclideanSpace.single j (1 : ℝ)) =
          ∑ j : Fin 10, (EuclideanSpace.proj (𝕜 := ℝ) i)
            ((n_vec j : ℝ) • EuclideanSpace.single j (1 : ℝ))
        exact map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) _ _
      rw [hfn, Finset.sum_eq_single i]
      · simp [EuclideanSpace.single]
      · intro j _ hji; simp [EuclideanSpace.single, hji.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsum_i]
    by_cases hi0 : i = 0
    · subst hi0
      change (0 : ℝ) - t₀ = z 0 + (⌊-z 0⌋ : ℝ)
      dsimp only [t₀]
      linarith [Int.self_sub_floor (-z 0)]
    · have hy_i : y i = Int.fract (z i + t₀) := by simp [y, hi0]
      have hn_i : n_vec i = -⌊z i + t₀⌋ := by simp [n_vec, hi0]
      rw [hy_i, hn_i]
      push_cast
      linarith [Int.self_sub_floor (z i + t₀)]
  have hper_finset : ∀ (s : Finset (Fin 10)) (w : EuclideanSpace ℝ (Fin 10)),
      g (w + ∑ i ∈ s, (n_vec i : ℝ) • EuclideanSpace.single i 1) = g w := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro w; simp
    | @insert a s ha ih =>
      intro w
      rw [Finset.sum_insert ha, add_comm ((n_vec a : ℝ) • _), ← add_assoc,
        hper.add_zsmul_single, ih]
  have hval0 := hbdy t₀ ht₀ y hy_fr
  rw [travelingWave_apply, hshift_eq, hper_finset Finset.univ z] at hval0
  exact hval0

private lemma hasDerivAt_line_partialDeriv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i (1 : ℝ)))
      (partialDeriv i f x) 0 := by
  rw [partialDeriv_apply]
  have ht : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hf0 : HasFDerivAt f (fderiv ℝ f x)
      (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    rw [zero_smul, add_zero]; exact hf.hasFDerivAt
  exact hf0.comp_hasDerivAt (0 : ℝ) ht

/-- Literal unrestricted sine-product formula `sin(2π x_0) * ∏ i : Fin 10, sin(π x_i)` from
`main.tex` line 1479 (omitting `i ≠ 1` on the product). -/
def literalHeatMode2 (x : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  Real.sin (2 * π * x 0) * ∏ i : Fin 10, Real.sin (π * x i)

/-- Unlike `heatModeFun heatMode2` (eigenvalue `-13 π^2`), the literal unrestricted product
`literalHeatMode2` (`main.tex` line 1479) is not an eigenfunction of the Laplacian `Δ` on
`heatBenchmarkDomain = (0, 1)^{10}`. -/
theorem erratum_sec44_literal_g2_not_laplacian_eigenfunction :
    ¬ ∃ μ_eig : ℝ, ∀ x ∈ (heatBenchmarkDomain : Set (EuclideanSpace ℝ (Fin 10))),
      Δ literalHeatMode2 x = μ_eig * literalHeatMode2 x := by
  let tailProd : EuclideanSpace ℝ (Fin 10) → ℝ :=
    fun x ↦ ∏ i ∈ Finset.univ.erase (0 : Fin 10), Real.sin (π * x i)
  let h0 : ℝ → ℝ := fun r ↦ Real.sin (2 * π * r) * Real.sin (π * r)
  have hfact : ∀ x : EuclideanSpace ℝ (Fin 10), literalHeatMode2 x = h0 (x 0) * tailProd x := by
    intro x; dsimp only [literalHeatMode2, h0, tailProd]
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ Real.sin (π * x i)) (Finset.mem_univ 0)]
    ring
  have hprod_cd : ∀ s : Finset (Fin 10),
      ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 10) ↦ ∏ j ∈ s, Real.sin (π * x j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      have hxj := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff (n := ∞)
      exact (Real.contDiff_sin.comp (contDiff_const.mul hxj)).mul ih
  have hp0_cd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 10)).contDiff (n := ∞)
  have hh0_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 10) ↦ h0 (x 0)) :=
    (Real.contDiff_sin.comp (contDiff_const.mul hp0_cd)).mul
      (Real.contDiff_sin.comp (contDiff_const.mul hp0_cd))
  have hf_smooth : ContDiff ℝ ∞ literalHeatMode2 := by
    rw [funext hfact]
    exact hh0_cd.mul (hprod_cd (Finset.univ.erase (0 : Fin 10)))
  have hh0_deriv1 : ∀ r : ℝ, HasDerivAt h0
      (2 * π * Real.cos (2 * π * r) * Real.sin (π * r) +
        Real.sin (2 * π * r) * (π * Real.cos (π * r))) r := fun r ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * π * s)) (2 * π * Real.cos (2 * π * r)) r := by
      simpa [mul_comm] using ((hasDerivAt_id r).const_mul (2 * π)).sin
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.sin (π * s)) (π * Real.cos (π * r)) r := by
      simpa [mul_comm] using ((hasDerivAt_id r).const_mul π).sin
    exact hd1.mul hd2
  have hh0_deriv2 : ∀ r : ℝ, HasDerivAt (deriv h0)
      (-5 * π ^ 2 * h0 r + 4 * π ^ 2 * Real.cos (2 * π * r) * Real.cos (π * r)) r := fun r ↦ by
    have hderiv_eq : deriv h0 = fun s ↦
        2 * π * Real.cos (2 * π * s) * Real.sin (π * s) +
          Real.sin (2 * π * s) * (π * Real.cos (π * s)) :=
      funext fun s ↦ (hh0_deriv1 s).deriv
    rw [hderiv_eq]
    have hc2 : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * π * s))
        (-(2 * π * Real.sin (2 * π * r))) r := by
      simpa [mul_comm] using ((hasDerivAt_id r).const_mul (2 * π)).cos
    have hs1 : HasDerivAt (fun s : ℝ ↦ Real.sin (π * s)) (π * Real.cos (π * r)) r := by
      simpa [mul_comm] using ((hasDerivAt_id r).const_mul π).sin
    have hs2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * π * s))
        (2 * π * Real.cos (2 * π * r)) r := by
      simpa [mul_comm] using ((hasDerivAt_id r).const_mul (2 * π)).sin
    have hc1 : HasDerivAt (fun s : ℝ ↦ Real.cos (π * s)) (-(π * Real.sin (π * r))) r := by
      simpa [mul_comm] using ((hasDerivAt_id r).const_mul π).cos
    have htot := ((hc2.const_mul (2 * π)).mul hs1).add (hs2.mul (hc1.const_mul π))
    refine htot.congr_deriv ?_
    dsimp only [h0]; ring
  let mkPt : ℝ → EuclideanSpace ℝ (Fin 10) := fun r ↦
    (WithLp.equiv 2 (Fin 10 → ℝ)).symm fun i ↦ if i = 0 then r else 1 / 2
  have hmk_mem : ∀ {r : ℝ}, 0 < r → r < 1 →
      mkPt r ∈ (heatBenchmarkDomain : Set (EuclideanSpace ℝ (Fin 10))) := fun {r} hr0 hr1 ↦ by
    rw [coe_heatBenchmarkDomain]; intro i
    dsimp only [mkPt]
    change 0 < (if i = 0 then r else (1 / 2 : ℝ)) ∧ (if i = 0 then r else (1 / 2 : ℝ)) < 1
    split_ifs
    · exact ⟨hr0, hr1⟩
    · norm_num
  have htail_one : ∀ r : ℝ, tailProd (mkPt r) = 1 := fun r ↦ by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
    have hval : mkPt r i = 1 / 2 := by simp [mkPt, hi0]
    rw [hval, show π * (1 / 2 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]
  have hlap_mkPt : ∀ r : ℝ,
      Δ literalHeatMode2 (mkPt r) =
        -14 * π ^ 2 * h0 r + 4 * π ^ 2 * Real.cos (2 * π * r) * Real.cos (π * r) := by
    intro r
    let e0 : EuclideanSpace ℝ (Fin 10) := EuclideanSpace.single (0 : Fin 10) (1 : ℝ)
    have hlap_div : Δ literalHeatMode2 (mkPt r) =
        ∑ i : Fin 10, partialDeriv i (partialDeriv i literalHeatMode2) (mkPt r) := by
      rw [← spatialDiv_spatialGrad ((hf_smooth.of_le (by decide) : ContDiff ℝ 2 _).contDiffAt),
        spatialDiv_apply]
      rfl
    rw [hlap_div, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 10))]
    have hp0 : partialDeriv (0 : Fin 10) (partialDeriv 0 literalHeatMode2) (mkPt r) =
        -5 * π ^ 2 * h0 r + 4 * π ^ 2 * Real.cos (2 * π * r) * Real.cos (π * r) := by
      have hp1_eq : partialDeriv (0 : Fin 10) literalHeatMode2 =
          fun x ↦ deriv h0 (x 0) * tailProd x := by
        ext x
        have hline : (fun t : ℝ ↦ literalHeatMode2 (x + t • e0)) =
            fun t ↦ h0 (x 0 + t) * tailProd x := by
          ext t; rw [hfact]
          congr 1
          · simp [e0, EuclideanSpace.single]
          · refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
            simp [e0, EuclideanSpace.single, hj0]
        have hd_comp : HasDerivAt (fun t : ℝ ↦ h0 (x 0 + t) * tailProd x)
            (deriv h0 (x 0) * tailProd x) 0 := by
          have ht : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
          have hh0 := hh0_deriv1 (x 0)
          rw [← add_zero (x 0)] at hh0
          have hh := hh0.comp (0 : ℝ) ht
          rw [add_zero] at hh
          simpa [(hh0_deriv1 (x 0)).deriv] using hh.mul_const (tailProd x)
        have hp_at := hasDerivAt_line_partialDeriv
          ((hf_smooth.differentiable (by decide)).differentiableAt (x := x)) 0
        change HasDerivAt (fun t : ℝ ↦ literalHeatMode2 (x + t • e0)) _ 0 at hp_at
        rw [hline] at hp_at; exact hp_at.unique hd_comp
      rw [hp1_eq]
      have hline2 : (fun t : ℝ ↦
          deriv h0 ((mkPt r + t • e0) 0) * tailProd (mkPt r + t • e0)) =
          fun t ↦ deriv h0 (r + t) := by
        ext t
        have htp_t : tailProd (mkPt r + t • e0) = 1 := by
          rw [← htail_one r]
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
          simp [e0, EuclideanSpace.single, hj0]
        have hx0_t : (mkPt r + t • e0) 0 = r + t := by
          simp [mkPt, e0, EuclideanSpace.single]
        rw [htp_t, mul_one, hx0_t]
      have hd_comp2 : HasDerivAt (fun t : ℝ ↦ deriv h0 (r + t))
          (-5 * π ^ 2 * h0 r + 4 * π ^ 2 * Real.cos (2 * π * r) * Real.cos (π * r)) 0 := by
        have ht : HasDerivAt (fun t : ℝ ↦ r + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add r
        have hh2 : HasDerivAt (deriv h0)
            (-5 * π ^ 2 * h0 r + 4 * π ^ 2 * Real.cos (2 * π * r) * Real.cos (π * r))
            (r + 0) := by rw [add_zero]; exact hh0_deriv2 r
        exact (hh2.comp (0 : ℝ) ht).congr_deriv (mul_one _)
      have hp1_diff : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 10) ↦
          deriv h0 (x 0) * tailProd x) := by
        have hderiv_eq : deriv h0 = fun s ↦
            2 * π * Real.cos (2 * π * s) * Real.sin (π * s) +
              Real.sin (2 * π * s) * (π * Real.cos (π * s)) :=
          funext fun s ↦ (hh0_deriv1 s).deriv
        rw [hderiv_eq]
        have hd_d : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin 10) ↦
            2 * π * Real.cos (2 * π * y 0) * Real.sin (π * y 0) +
              Real.sin (2 * π * y 0) * (π * Real.cos (π * y 0))) := by
          have hp0_d := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 10)).differentiable
          exact (((Real.differentiable_cos.comp (hp0_d.const_mul (2 * π))).const_mul (2 * π)).mul
            (Real.differentiable_sin.comp (hp0_d.const_mul π))).add
            ((Real.differentiable_sin.comp (hp0_d.const_mul (2 * π))).mul
              ((Real.differentiable_cos.comp (hp0_d.const_mul π)).const_mul π))
        exact hd_d.mul ((hprod_cd (Finset.univ.erase (0 : Fin 10))).differentiable (by decide))
      have hp2_at := hasDerivAt_line_partialDeriv (hp1_diff.differentiableAt (x := mkPt r)) 0
      change HasDerivAt (fun t : ℝ ↦
        deriv h0 ((mkPt r + t • e0) 0) * tailProd (mkPt r + t • e0)) _ 0 at hp2_at
      rw [hline2] at hp2_at; exact hp2_at.unique hd_comp2
    have hp_rest : ∀ i ∈ Finset.univ.erase (0 : Fin 10),
        partialDeriv i (partialDeriv i literalHeatMode2) (mkPt r) = -π ^ 2 * h0 r := by
      intro i hi
      let ei : EuclideanSpace ℝ (Fin 10) := EuclideanSpace.single i (1 : ℝ)
      have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
      let rest_i : EuclideanSpace ℝ (Fin 10) → ℝ := fun x ↦
        h0 (x 0) * ∏ j ∈ (Finset.univ.erase 0).erase i, Real.sin (π * x j)
      have hfact_i : ∀ x : EuclideanSpace ℝ (Fin 10),
          literalHeatMode2 x = rest_i x * Real.sin (π * x i) := fun x ↦ by
        rw [hfact x]; dsimp only [tailProd, rest_i]
        rw [← Finset.mul_prod_erase (Finset.univ.erase 0) (fun j ↦ Real.sin (π * x j)) hi]
        ring
      have hrest_diff : Differentiable ℝ rest_i :=
        (hh0_cd.mul (hprod_cd ((Finset.univ.erase 0).erase i))).differentiable (by decide)
      have hp1_i : partialDeriv i literalHeatMode2 =
          fun x ↦ rest_i x * (π * Real.cos (π * x i)) := by
        ext x
        have hline : (fun t : ℝ ↦ literalHeatMode2 (x + t • ei)) =
            fun t ↦ rest_i x * Real.sin (π * (x i + t)) := by
          ext t; rw [hfact_i]
          congr 1
          · dsimp only [rest_i]
            congr 1
            · simp [ei, EuclideanSpace.single, hi0.symm]
            · refine Finset.prod_congr rfl fun j hj ↦ ?_
              have hji : j ≠ i := Finset.ne_of_mem_erase hj
              simp [ei, EuclideanSpace.single, hji]
          · congr 1; simp [ei, EuclideanSpace.single]
        have hd_c : HasDerivAt (fun t : ℝ ↦ rest_i x * Real.sin (π * (x i + t)))
            (rest_i x * (π * Real.cos (π * x i))) 0 := by
          have ht : HasDerivAt (fun t : ℝ ↦ π * (x i + t)) π 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x i)).const_mul π
          have hs := ht.sin
          rw [add_zero, mul_comm (Real.cos _) π] at hs
          exact hs.const_mul (rest_i x)
        have hp_at := hasDerivAt_line_partialDeriv
          ((hf_smooth.differentiable (by decide)).differentiableAt (x := x)) i
        change HasDerivAt (fun t : ℝ ↦ literalHeatMode2 (x + t • ei)) _ 0 at hp_at
        rw [hline] at hp_at; exact hp_at.unique hd_c
      rw [hp1_i]
      have hrest_mk : rest_i (mkPt r) = h0 r := by
        dsimp only [rest_i]
        have h0_mk : mkPt r 0 = r := by simp [mkPt]
        have hprod1 : (∏ j ∈ (Finset.univ.erase 0).erase i, Real.sin (π * mkPt r j)) = 1 := by
          refine Finset.prod_eq_one fun j hj ↦ ?_
          have hj0 : j ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          have hval : mkPt r j = 1 / 2 := by simp [mkPt, hj0]
          rw [hval, show π * (1 / 2 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]
        rw [h0_mk, hprod1, mul_one]
      have hline2 : (fun t : ℝ ↦ rest_i (mkPt r + t • ei) *
          (π * Real.cos (π * (mkPt r + t • ei) i))) =
          fun t ↦ h0 r * (π * Real.cos (π * (1 / 2 + t))) := by
        ext t
        have hr_eq : rest_i (mkPt r + t • ei) = h0 r := by
          rw [← hrest_mk]; dsimp only [rest_i]
          congr 1
          · simp [ei, EuclideanSpace.single, hi0.symm]
          · refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hji : j ≠ i := Finset.ne_of_mem_erase hj
            simp [ei, EuclideanSpace.single, hji]
        have hi_eq : (mkPt r + t • ei) i = 1 / 2 + t := by
          simp [mkPt, ei, hi0, EuclideanSpace.single]
        rw [hr_eq, hi_eq]
      have hd_c2 : HasDerivAt (fun t : ℝ ↦ h0 r * (π * Real.cos (π * (1 / 2 + t))))
          (-π ^ 2 * h0 r) 0 := by
        have ht : HasDerivAt (fun t : ℝ ↦ π * (1 / 2 + t)) π 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)).const_mul π
        have hc := (ht.cos.const_mul π).const_mul (h0 r)
        refine hc.congr_deriv ?_
        rw [add_zero, show π * (1 / 2 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]
        ring
      have hp1_d : Differentiable ℝ
          (fun x : EuclideanSpace ℝ (Fin 10) ↦ rest_i x * (π * Real.cos (π * x i))) :=
        hrest_diff.mul ((Real.differentiable_cos.comp
          (((EuclideanSpace.proj (𝕜 := ℝ) i).differentiable).const_mul π)).const_mul π)
      have hp2_at := hasDerivAt_line_partialDeriv (hp1_d.differentiableAt (x := mkPt r)) i
      change HasDerivAt (fun t : ℝ ↦
        rest_i (mkPt r + t • ei) * (π * Real.cos (π * (mkPt r + t • ei) i))) _ 0 at hp2_at
      rw [hline2] at hp2_at; exact hp2_at.unique hd_c2
    rw [hp0, Finset.sum_congr rfl hp_rest, Finset.sum_const]
    have hcard : (Finset.univ.erase (0 : Fin 10)).card = 9 := by simp
    rw [hcard, nsmul_eq_mul]; ring
  rintro ⟨μ_eig, hμ⟩
  have h1 := hμ (mkPt (1 / 4)) (hmk_mem (by norm_num) (by norm_num))
  have h2 := hμ (mkPt (1 / 6)) (hmk_mem (by norm_num) (by norm_num))
  rw [hlap_mkPt (1 / 4), hfact (mkPt (1 / 4)), htail_one (1 / 4), mul_one] at h1
  rw [hlap_mkPt (1 / 6), hfact (mkPt (1 / 6)), htail_one (1 / 6), mul_one] at h2
  have hmk0_4 : (mkPt (1 / 4)) 0 = 1 / 4 := by simp [mkPt]
  have hmk0_6 : (mkPt (1 / 6)) 0 = 1 / 6 := by simp [mkPt]
  rw [hmk0_4] at h1; rw [hmk0_6] at h2
  have hcos_quarter : Real.cos (2 * π * (1 / 4 : ℝ)) = 0 := by
    rw [show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, Real.cos_pi_div_two]
  have hh0_quarter : h0 (1 / 4) = Real.sqrt 2 / 2 := by
    dsimp only [h0]
    rw [show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, show π * (1 / 4 : ℝ) = π / 4 by ring,
      Real.sin_pi_div_two, Real.sin_pi_div_four, one_mul]
  rw [hcos_quarter, mul_zero, zero_mul, add_zero, hh0_quarter] at h1
  have hsqrt2_ne : Real.sqrt 2 / 2 ≠ 0 := by positivity
  have hμ_eq : μ_eig = -14 * π ^ 2 := mul_right_cancel₀ hsqrt2_ne (by linarith)
  rw [hμ_eq] at h2
  have hprod_zero : 4 * π ^ 2 * Real.cos (2 * π * (1 / 6 : ℝ)) * Real.cos (π * (1 / 6 : ℝ)) =
      0 := by linarith
  have hcos3 : Real.cos (2 * π * (1 / 6 : ℝ)) = 1 / 2 := by
    rw [show 2 * π * (1 / 6 : ℝ) = π / 3 by ring, Real.cos_pi_div_three]
  have hcos6 : Real.cos (π * (1 / 6 : ℝ)) = Real.sqrt 3 / 2 := by
    rw [show π * (1 / 6 : ℝ) = π / 6 by ring, Real.cos_pi_div_six]
  rw [hcos3, hcos6] at hprod_zero
  have hpos : 0 < 4 * π ^ 2 * (1 / 2 : ℝ) * (Real.sqrt 3 / 2) := by positivity
  linarith

end Papers.arxiv_2302_00045

end
