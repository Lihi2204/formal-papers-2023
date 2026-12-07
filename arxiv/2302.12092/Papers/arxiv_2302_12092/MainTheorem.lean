module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Kosovalic, Brian Pigott, "Hopf-Like
   Bifurcation in a Wave Equation at a Removable Singularity", arXiv:2302.12092,
   https://arxiv.org/abs/2302.12092v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12092.Bifurcation

/-!
# Main Small-Damping Bifurcation Theorems

Assembly of the Lyapunov--Schmidt range solution (`rangeSol`) and bifurcation solution branches
`(ω(ρ), α(ρ))` (`bes_sol`) into classical $C^{k_0}$ Dirichlet time-periodic solutions of the
rescaled nonlinear wave equation `\eqref{omegadnlw}` (`aux_maintheorem`) and the unrescaled
nonlinear wave equation `\eqref{dnlw}` (`maintheorem`), together with a concrete irrational-mass
witness (`m = √2`, `p = 1`, `k₀ = 2`) and a negative witness showing that undamped kernel modes
(`α = 0`) never solve `\eqref{dnlw}` (`revision_2023.tex`).

## Main declarations

* **Auxiliary rescaled bifurcation theorem**:
  `Papers.arxiv_2302_12092.aux_maintheorem`.
* **Main small-damping bifurcation theorem**:
  `Papers.arxiv_2302_12092.maintheorem`.
* **Witnesses & counterexamples**:
  `Papers.arxiv_2302_12092.maintheorem_sqrt_two_witness`,
  `Papers.arxiv_2302_12092.cosSinMode_not_undamped_solution`,
  `Papers.arxiv_2302_12092.pure_cosSin_not_undamped_solution`,
  `Papers.arxiv_2302_12092.approx_rel_vacuous`,
  `Papers.arxiv_2302_12092.thetaUnnorm_zero_ne_thetaNorm_zero`,
  `Papers.arxiv_2302_12092.est_der_nonlinear_map_R_sq_counterexample`,
  `Papers.arxiv_2302_12092.est_der_nonlinear_map_sqrt_two_counterexample`,
  `Papers.arxiv_2302_12092.invlemma_global_rational_witness`.

## Source correspondence

* Section 1.1 & Section 2 (`\eqref{dnlw}`, , `\eqref{omegadnlw}`,
  ): `Papers.arxiv_2302_12092.aux_maintheorem`,
  `Papers.arxiv_2302_12092.maintheorem`.

## Formalization notes

*  and  inherit the standing hypotheses `1 ≤ p` and
  `Irrational m` (`m > 0`) from `\eqref{dnlw}` (line 105), made explicit in the signatures below;
  the degenerate `≈` relation (`∃ ε > 0, |x - y| < ε`, defined on line 141 and proved vacuous in
  `Papers.arxiv_2302_12092.approx_rel_vacuous`) for `ω ≈ \sqrt{1 + m}` is strengthened to both
  the uniform error estimate `|ω(ρ)^2 - (1 + m)| ≤ C ρ^{2p+1}` and the true limit
  `ω(ρ) → √(1 + m)` as `ρ → 0⁺` (see `Papers/arxiv_2302_12092/README.md`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Real

namespace Papers.arxiv_2302_12092

/-! ### 1. Shared Sobolev Branch Assembly -/

section BranchAssembly

private lemma exists_evalReal_ne_zero_of_cosSinCoeff_ne_zero {s : ℝ} (hs : 1 < s) {u : WaveX s}
    (hu : cosSinCoeff u ≠ 0) : ∃ t x : ℝ, evalReal u ![t, x] ≠ 0 := by
  by_contra h
  push Not at h
  have hcoeff := cosSinCoeff_eq_integral hs u
  have hint : (∫ z in twoPiBox, evalReal u z * (Real.cos (z 0) * Real.sin (z 1))) = 0 := by
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦ ?_
    have hz : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
    rw [hz, h (z 0) (z 1), zero_mul]
  rw [hint, mul_zero] at hcoeff
  exact hu hcoeff.symm

private lemma cosSinCoeff_ansatz {s : ℝ} (ρ : ℝ) (v : WaveV s) :
    cosSinCoeff (ρ • cosSinMode s 1 1 + waveVToX s v) = ρ := by
  rw [cosSinCoeff_add, cosSinCoeff_real_smul, cosSinCoeff_cosSinMode, cosSinCoeff_waveVToX,
    mul_one, add_zero]

private theorem branch_sobolev_spec {m : ℝ} (hm : 0 < m) (hm_irr : Irrational m) {p k₀ : ℕ}
    (hp : 1 ≤ p) (hk₀ : 2 ≤ k₀) :
    ∃ M > 0, M ≤ 1 ∧ ∃ c > 0, ∃ C > 0, ∃ ω_fn α_fn : ℝ → ℝ,
      ∃ v_sob : ℝ → WaveV ((k₀ : ℝ) + 10),
        (∀ {ρ : ℝ}, 0 < ρ → ρ < M →
          1 < ω_fn ρ ∧
          0 < α_fn ρ ∧
          c * ρ ^ (2 * p) ≤ α_fn ρ ∧ α_fn ρ ≤ C * ρ ^ (2 * p) ∧
          |ω_fn ρ ^ 2 - (1 + m)| ≤ C * ρ ^ (2 * p + 1) ∧
          ‖v_sob ρ‖ ≤ ρ ^ (2 * p) * Real.sqrt ρ ∧
          linWaveOp m (ω_fn ρ) (α_fn ρ) ((k₀ : ℝ) + 10)
              (ρ • cosSinMode ((k₀ : ℝ) + 10) 1 1 + waveVToX ((k₀ : ℝ) + 10) (v_sob ρ)) =
            (ω_fn ρ ^ (2 * p + 1)) • waveXInclusion
              (by linarith [(show (2 : ℝ) ≤ k₀ by exact_mod_cast hk₀)] :
                ((k₀ : ℝ) + 10) - 3 ≤ ((k₀ : ℝ) + 10) - 1)
              (waveOddPow
                (by linarith [(show (2 : ℝ) ≤ k₀ by exact_mod_cast hk₀)] :
                  1 < ((k₀ : ℝ) + 10) - 1)
                (2 * p + 1) (odd_two_mul_add_one p)
                (waveDt ((k₀ : ℝ) + 10)
                  (ρ • cosSinMode ((k₀ : ℝ) + 10) 1 1 +
                    waveVToX ((k₀ : ℝ) + 10) (v_sob ρ))))) ∧
        Tendsto α_fn (𝓝[>] 0) (𝓝 0) ∧
        Tendsto ω_fn (𝓝[>] 0) (𝓝 (Real.sqrt (1 + m))) := by
  let s : ℝ := (k₀ : ℝ) + 10
  have hk₀_2 : (2 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  have hs0 : (k₀ : ℝ) + 10 ≤ s := le_rfl
  have hs1 : s ≤ (k₀ : ℝ) + 20 := by dsimp [s]; linarith
  obtain ⟨W₀, W₁, hW₀, _, hW₀_gt, _, _, _, M, hM, hM1, c, hc, C, hC, ω_fn, α_fn, hs,
    hbranch, hα_tend, hω_tend⟩ := bes_sol hm hm_irr hp hk₀ hs0 hs1
  have hW₀_gt1 : 1 < W₀ := (one_lt_sq_iff₀ hW₀.le).1 hW₀_gt
  let v_sob : ℝ → WaveV s := fun ρ ↦ rangeSol m (ω_fn ρ) (α_fn ρ) s hs p ρ
  refine ⟨M, hM, hM1, c, hc, C, hC, ω_fn, α_fn, v_sob, ?_, hα_tend, hω_tend⟩
  intro ρ hρ0 hρM
  obtain ⟨_, _, hω_mem, _, hα_lb, hα_ub, hω_bd, hv_mem, hv_fix, hbe1, hbe2⟩ := hbranch hρ0 hρM
  have hω_gt1 : 1 < ω_fn ρ := lt_of_lt_of_le hW₀_gt1 hω_mem.1
  have hω_pos : 0 < ω_fn ρ := zero_lt_one.trans hω_gt1
  have hα_pos : 0 < α_fn ρ :=
    lt_of_lt_of_le (mul_pos hc (pow_pos hρ0 (2 * p))) hα_lb
  have hv_norm : ‖v_sob ρ‖ ≤ ρ ^ (2 * p) * Real.sqrt ρ := mem_rangeBall_iff.1 hv_mem
  have hv_pde : linWaveOpV m (ω_fn ρ) (α_fn ρ) s (v_sob ρ) =
      waveVInclusion (by linarith : s - 3 ≤ s - 1)
        (rangeNonlin hs p (ω_fn ρ) ρ (v_sob ρ)) :=
    linWaveOpV_rangeSol hm hω_pos hα_pos hs hv_fix
  have hbe1_op : -(ω_fn ρ * α_fn ρ * ρ) =
      -(ω_fn ρ ^ (2 * p + 1) * ρ ^ (2 * p + 1) * thetaNorm p) +
        ω_fn ρ ^ (2 * p + 1) * sinSinCoeff (bifF hs p ρ (v_sob ρ)) := by
    rw [hbe1, pow_succ (ω_fn ρ) (2 * p), pow_succ ρ (2 * p)]
    field_simp [hρ0.ne']
    ring
  have hbe2_op : (m + 1 - ω_fn ρ ^ 2) * ρ =
      ω_fn ρ ^ (2 * p + 1) * cosSinCoeff (bifF hs p ρ (v_sob ρ)) := by
    dsimp only [v_sob]
    rw [hbe2]
    field_simp [hρ0.ne']
  have hpde := (linWaveOp_decomp_iff m (ω_fn ρ) (α_fn ρ) hs p ρ (v_sob ρ)).2
    ⟨hbe1_op, hbe2_op, hv_pde⟩
  exact ⟨hω_gt1, hα_pos, hα_lb, hα_ub, hω_bd, hv_norm, hpde⟩

end BranchAssembly

/-! ### 2. Main Bifurcation Theorems -/

section MainResults

/-- Auxiliary rescaled bifurcation theorem: for any irrational `m > 0`, integer `p ≥ 1`, and
regularity `k₀ ≥ 2`, there exist `M ∈ (0, 1]`, constants `c, C > 0`, and branches
`(ω_fn, α_fn, u_fn, v_sob)` on `(0, M)` satisfying `1 < ω_fn ρ`,
`c ρ^{2p} ≤ α_fn ρ ≤ C ρ^{2p}`, `|ω_fn ρ ^ 2 - (1 + m)| ≤ C ρ^{2p + 1}`,
`α_fn ρ → 0` and `ω_fn ρ → √(1 + m)` as `ρ → 0⁺`, `u_fn ρ ∈ C^{k₀}`, `2π`-periodicity in time and
space, Dirichlet boundary conditions `u_fn ρ (t, 0) = u_fn ρ (t, π) = 0`, the rescaled nonlinear
wave PDE, and the Lyapunov--Schmidt expansion `u_fn ρ (t, x) = ρ cos(t) sin(x) + v(t, x)` with
`‖v_sob ρ‖ ≤ ρ^{2p} √ρ` in `WaveV (k₀ + 10)` and `u_fn ρ` not identically zero. -/
theorem aux_maintheorem {m : ℝ} (hm : 0 < m) (hm_irr : Irrational m) {p k₀ : ℕ} (hp : 1 ≤ p)
    (hk₀ : 2 ≤ k₀) :
    ∃ M > 0, M ≤ 1 ∧ ∃ c > 0, ∃ C > 0, ∃ ω_fn α_fn : ℝ → ℝ, ∃ u_fn : ℝ → ℝ × ℝ → ℝ,
      ∃ v_sob : ℝ → WaveV ((k₀ : ℝ) + 10),
        (∀ {ρ : ℝ}, 0 < ρ → ρ < M →
          1 < ω_fn ρ ∧
          0 < α_fn ρ ∧ c * ρ ^ (2 * p) ≤ α_fn ρ ∧ α_fn ρ ≤ C * ρ ^ (2 * p) ∧
          |ω_fn ρ ^ 2 - (1 + m)| ≤ C * ρ ^ (2 * p + 1) ∧
          ContDiff ℝ k₀ (u_fn ρ) ∧
          (∀ t x : ℝ, u_fn ρ (t + 2 * Real.pi, x) = u_fn ρ (t, x)) ∧
          (∀ t x : ℝ, u_fn ρ (t, x + 2 * Real.pi) = u_fn ρ (t, x)) ∧
          (∀ t : ℝ, u_fn ρ (t, 0) = 0 ∧ u_fn ρ (t, Real.pi) = 0) ∧
          (∀ t x : ℝ,
            ω_fn ρ ^ 2 * iteratedDeriv 2 (fun τ : ℝ ↦ u_fn ρ (τ, x)) t -
              iteratedDeriv 2 (fun ξ : ℝ ↦ u_fn ρ (t, ξ)) x -
              ω_fn ρ * α_fn ρ *
                deriv (fun τ : ℝ ↦ iteratedDeriv 2 (fun ξ : ℝ ↦ u_fn ρ (τ, ξ)) x) t +
              m * u_fn ρ (t, x) =
            ω_fn ρ ^ (2 * p + 1) * (deriv (fun τ : ℝ ↦ u_fn ρ (τ, x)) t) ^ (2 * p + 1)) ∧
          (∀ t x : ℝ, u_fn ρ (t, x) =
            ρ * Real.cos t * Real.sin x +
              evalReal (waveVToX ((k₀ : ℝ) + 10) (v_sob ρ)) ![t, x]) ∧
          ‖v_sob ρ‖ ≤ ρ ^ (2 * p) * Real.sqrt ρ ∧
          (∃ t x : ℝ, u_fn ρ (t, x) ≠ 0)) ∧
        Tendsto α_fn (𝓝[>] 0) (𝓝 0) ∧
        Tendsto ω_fn (𝓝[>] 0) (𝓝 (Real.sqrt (1 + m))) := by
  let s : ℝ := (k₀ : ℝ) + 10
  have hk₀_2 : (2 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  have hs4 : 4 < s := by dsimp [s]; linarith
  have hs1 : (k₀ : ℝ) + 1 < s := by dsimp [s]; linarith
  obtain ⟨M, hM, hM1, c, hc, C, hC, ω_fn, α_fn, v_sob, hbr, hα_tend, hω_tend⟩ :=
    branch_sobolev_spec hm hm_irr hp hk₀
  let u_sob : ℝ → WaveX s := fun ρ ↦ ρ • cosSinMode s 1 1 + waveVToX s (v_sob ρ)
  let u_fn : ℝ → ℝ × ℝ → ℝ := fun ρ q ↦ evalReal (u_sob ρ) ![q.1, q.2]
  refine ⟨M, hM, hM1, c, hc, C, hC, ω_fn, α_fn, u_fn, v_sob, ?_, hα_tend, hω_tend⟩
  intro ρ hρ0 hρM
  obtain ⟨hω_gt1, hα_pos, hα_lb, hα_ub, hω_bd, hv_norm, hpde⟩ := hbr hρ0 hρM
  have hcd : ContDiff ℝ k₀ (u_fn ρ) := by
    refine (contDiff_evalReal hs1 (u_sob ρ)).comp ?_
    rw [contDiff_pi]; intro i; fin_cases i <;> [exact contDiff_fst; exact contDiff_snd]
  have hper : ∀ t x : ℝ, u_fn ρ (t + 2 * Real.pi, x) = u_fn ρ (t, x) := by
    intro t x
    simpa [u_fn] using evalReal_periodic (u_sob ρ) t x 1 0
  have hper_x : ∀ t x : ℝ, u_fn ρ (t, x + 2 * Real.pi) = u_fn ρ (t, x) := by
    intro t x
    simpa [u_fn] using evalReal_periodic (u_sob ρ) t x 0 1
  have hbc : ∀ t : ℝ, u_fn ρ (t, 0) = 0 ∧ u_fn ρ (t, Real.pi) = 0 :=
    fun t ↦ ⟨evalReal_dirichlet_zero (u_sob ρ) t, evalReal_dirichlet_pi (u_sob ρ) t⟩
  have hpde_pt : ∀ t x : ℝ,
      ω_fn ρ ^ 2 * iteratedDeriv 2 (fun τ : ℝ ↦ u_fn ρ (τ, x)) t -
        iteratedDeriv 2 (fun ξ : ℝ ↦ u_fn ρ (t, ξ)) x -
        ω_fn ρ * α_fn ρ *
          deriv (fun τ : ℝ ↦ iteratedDeriv 2 (fun ξ : ℝ ↦ u_fn ρ (τ, ξ)) x) t +
        m * u_fn ρ (t, x) =
      ω_fn ρ ^ (2 * p + 1) * (deriv (fun τ : ℝ ↦ u_fn ρ (τ, x)) t) ^ (2 * p + 1) := by
    intro t x
    have hev := congrArg (fun w : WaveX (s - 3) ↦ evalReal w ![t, x]) hpde
    rw [evalReal_linWaveOp_eq_classical m (ω_fn ρ) (α_fn ρ) hs4 (u_sob ρ) t x,
      evalReal_real_smul, evalReal_inclusion, evalReal_waveOddPow,
      ← deriv_t_evalReal (by linarith : 2 < s) (u_sob ρ) t x] at hev
    simpa only [u_fn] using hev
  have hansatz : ∀ t x : ℝ, u_fn ρ (t, x) =
      ρ * Real.cos t * Real.sin x + evalReal (waveVToX s (v_sob ρ)) ![t, x] := by
    intro t x
    simp only [u_fn, u_sob, evalReal_add (by linarith : 1 < s), evalReal_real_smul,
      evalReal_cosSinMode, Int.cast_one, one_mul, mul_assoc]
  have hne : ∃ t x : ℝ, u_fn ρ (t, x) ≠ 0 := by
    have hc_ne : cosSinCoeff (u_sob ρ) ≠ 0 := by
      rw [cosSinCoeff_ansatz]; exact hρ0.ne'
    exact exists_evalReal_ne_zero_of_cosSinCoeff_ne_zero (by linarith : 1 < s) hc_ne
  exact ⟨hω_gt1, hα_pos, hα_lb, hα_ub, hω_bd, hcd, hper, hper_x, hbc, hpde_pt, hansatz, hv_norm,
    hne⟩

/-- Main small-damping bifurcation theorem: for any irrational `m > 0`, integer `p ≥ 1`, and
regularity `k₀ ≥ 2`, there exists `M ∈ (0, 1]` such that for every `ρ ∈ (0, M)` there exist
damping `α(ρ) ≥ c ρ^{2p} > 0` with `α(ρ) → 0`, frequency `ω(ρ) > 1` with
`|ω(ρ)^2 - (1 + m)| ≤ C ρ^{2p + 1}` and `ω(ρ) → √(1 + m)` as `ρ → 0⁺`, and a nontrivial
`C^{k₀}`, `(2π / ω)`-time and `2π`-space periodic classical solution
`u(t, x) = ρ cos(ω t) sin(x) + v(ω t, x)` of the damped nonlinear wave PDE with Dirichlet boundary
conditions `u(t, 0) = u(t, π) = 0`, where `v ∈ C^{k₀}` is `2π`-periodic in time and space with
Dirichlet boundary conditions and Sobolev remainder `‖v‖_{V^s} ≤ ρ^{2p} √ρ` (`s = k₀ + 10`)
implying uniform decay `|v(t, x)| ≤ C_s ρ^{2p} √ρ`. -/
theorem maintheorem {m : ℝ} (hm : 0 < m) (hm_irr : Irrational m) {p k₀ : ℕ} (hp : 1 ≤ p)
    (hk₀ : 2 ≤ k₀) :
    ∃ M > 0, M ≤ 1 ∧ ∃ c > 0, ∃ C > 0, ∃ ω_fn α_fn : ℝ → ℝ, ∃ u_fn v_fun : ℝ → ℝ × ℝ → ℝ,
      ∃ v_sob : ℝ → WaveV ((k₀ : ℝ) + 10),
        (∀ {ρ : ℝ}, 0 < ρ → ρ < M →
          1 < ω_fn ρ ∧
          0 < α_fn ρ ∧ c * ρ ^ (2 * p) ≤ α_fn ρ ∧ α_fn ρ ≤ C * ρ ^ (2 * p) ∧
          |ω_fn ρ ^ 2 - (1 + m)| ≤ C * ρ ^ (2 * p + 1) ∧
          ContDiff ℝ k₀ (u_fn ρ) ∧
          (∀ t x : ℝ, u_fn ρ (t + 2 * Real.pi / ω_fn ρ, x) = u_fn ρ (t, x)) ∧
          (∀ t x : ℝ, u_fn ρ (t, x + 2 * Real.pi) = u_fn ρ (t, x)) ∧
          (∀ t : ℝ, u_fn ρ (t, 0) = 0 ∧ u_fn ρ (t, Real.pi) = 0) ∧
          (∀ t x : ℝ,
            iteratedDeriv 2 (fun τ : ℝ ↦ u_fn ρ (τ, x)) t -
              iteratedDeriv 2 (fun ξ : ℝ ↦ u_fn ρ (t, ξ)) x -
              α_fn ρ * deriv (fun τ : ℝ ↦ iteratedDeriv 2 (fun ξ : ℝ ↦ u_fn ρ (τ, ξ)) x) t +
              m * u_fn ρ (t, x) =
            (deriv (fun τ : ℝ ↦ u_fn ρ (τ, x)) t) ^ (2 * p + 1)) ∧
          (∀ t x : ℝ, u_fn ρ (t, x) =
            ρ * Real.cos (ω_fn ρ * t) * Real.sin x + v_fun ρ (ω_fn ρ * t, x)) ∧
          ContDiff ℝ k₀ (v_fun ρ) ∧
          (∀ t x : ℝ, v_fun ρ (t + 2 * Real.pi, x) = v_fun ρ (t, x)) ∧
          (∀ t x : ℝ, v_fun ρ (t, x + 2 * Real.pi) = v_fun ρ (t, x)) ∧
          (∀ t : ℝ, v_fun ρ (t, 0) = 0 ∧ v_fun ρ (t, Real.pi) = 0) ∧
          ‖v_sob ρ‖ ≤ ρ ^ (2 * p) * Real.sqrt ρ ∧
          (∀ t x : ℝ, v_fun ρ (t, x) = evalReal (waveVToX ((k₀ : ℝ) + 10) (v_sob ρ)) ![t, x]) ∧
          (∀ t x : ℝ, |v_fun ρ (t, x)| ≤
            PeriodicBox.embeddingConst box2PiLen ((k₀ : ℝ) + 10) *
              (ρ ^ (2 * p) * Real.sqrt ρ)) ∧
          (∃ t x : ℝ, u_fn ρ (t, x) ≠ 0)) ∧
        Tendsto α_fn (𝓝[>] 0) (𝓝 0) ∧
        Tendsto ω_fn (𝓝[>] 0) (𝓝 (Real.sqrt (1 + m))) := by
  let s : ℝ := (k₀ : ℝ) + 10
  have hk₀_2 : (2 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  have hs4 : 4 < s := by dsimp [s]; linarith
  have hs1 : (k₀ : ℝ) + 1 < s := by dsimp [s]; linarith
  obtain ⟨M, hM, hM1, c, hc, C, hC, ω_fn, α_fn, v_sob, hbr, hα_tend, hω_tend⟩ :=
    branch_sobolev_spec hm hm_irr hp hk₀
  let u_sob : ℝ → WaveX s := fun ρ ↦ ρ • cosSinMode s 1 1 + waveVToX s (v_sob ρ)
  let u_fn : ℝ → ℝ × ℝ → ℝ := fun ρ q ↦ evalReal (u_sob ρ) ![ω_fn ρ * q.1, q.2]
  let v_fun : ℝ → ℝ × ℝ → ℝ := fun ρ q ↦ evalReal (waveVToX s (v_sob ρ)) ![q.1, q.2]
  refine ⟨M, hM, hM1, c, hc, C, hC, ω_fn, α_fn, u_fn, v_fun, v_sob, ?_, hα_tend, hω_tend⟩
  intro ρ hρ0 hρM
  obtain ⟨hω_gt1, hα_pos, hα_lb, hα_ub, hω_bd, hv_norm, hpde⟩ := hbr hρ0 hρM
  have hω_pos : 0 < ω_fn ρ := zero_lt_one.trans hω_gt1
  obtain ⟨hpde_pt, hbc_u, hper_u, hcd_u⟩ := rescaled_classical_pde_of_linWaveOp hs4 hpde
  have hper_ux : ∀ t x : ℝ, u_fn ρ (t, x + 2 * Real.pi) = u_fn ρ (t, x) := by
    intro t x
    simpa [u_fn] using evalReal_periodic (u_sob ρ) (ω_fn ρ * t) x 0 1
  have hpde_pt' : ∀ t x : ℝ,
      iteratedDeriv 2 (fun τ : ℝ ↦ u_fn ρ (τ, x)) t -
        iteratedDeriv 2 (fun ξ : ℝ ↦ u_fn ρ (t, ξ)) x -
        α_fn ρ * deriv (fun τ : ℝ ↦ iteratedDeriv 2 (fun ξ : ℝ ↦ u_fn ρ (τ, ξ)) x) t +
        m * u_fn ρ (t, x) =
      (deriv (fun τ : ℝ ↦ u_fn ρ (τ, x)) t) ^ (2 * p + 1) := by
    intro t x
    simpa only [u_fn, u_sob] using hpde_pt t x
  have hcd_v : ContDiff ℝ k₀ (v_fun ρ) := by
    refine (contDiff_evalReal hs1 (waveVToX s (v_sob ρ))).comp ?_
    rw [contDiff_pi]; intro i; fin_cases i <;> [exact contDiff_fst; exact contDiff_snd]
  have hper_v : ∀ t x : ℝ, v_fun ρ (t + 2 * Real.pi, x) = v_fun ρ (t, x) := by
    intro t x
    simpa [v_fun] using evalReal_periodic (waveVToX s (v_sob ρ)) t x 1 0
  have hper_vx : ∀ t x : ℝ, v_fun ρ (t, x + 2 * Real.pi) = v_fun ρ (t, x) := by
    intro t x
    simpa [v_fun] using evalReal_periodic (waveVToX s (v_sob ρ)) t x 0 1
  have hbc_v : ∀ t : ℝ, v_fun ρ (t, 0) = 0 ∧ v_fun ρ (t, Real.pi) = 0 :=
    fun t ↦ ⟨evalReal_dirichlet_zero _ t, evalReal_dirichlet_pi _ t⟩
  have hansatz : ∀ t x : ℝ, u_fn ρ (t, x) =
      ρ * Real.cos (ω_fn ρ * t) * Real.sin x + v_fun ρ (ω_fn ρ * t, x) := by
    intro t x
    simp only [u_fn, v_fun, u_sob, evalReal_add (by linarith : 1 < s), evalReal_real_smul,
      evalReal_cosSinMode, Int.cast_one, one_mul, mul_assoc]
  have hv_linf : ∀ t x : ℝ,
      |v_fun ρ (t, x)| ≤ PeriodicBox.embeddingConst box2PiLen s * (ρ ^ (2 * p) * Real.sqrt ρ) := by
    intro t x
    have h1 := abs_evalReal_le (by linarith : 1 < s) (waveVToX s (v_sob ρ)) ![t, x]
    rw [norm_waveVToX] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hv_norm (PeriodicBox.embeddingConst_nonneg _ _))
  have hne : ∃ t x : ℝ, u_fn ρ (t, x) ≠ 0 := by
    have hc_ne : cosSinCoeff (u_sob ρ) ≠ 0 := by
      rw [cosSinCoeff_ansatz]; exact hρ0.ne'
    obtain ⟨τ, x, hτx⟩ := exists_evalReal_ne_zero_of_cosSinCoeff_ne_zero (by linarith : 1 < s) hc_ne
    refine ⟨τ / ω_fn ρ, x, ?_⟩
    simpa [u_fn, mul_div_cancel₀ _ hω_pos.ne'] using hτx
  exact ⟨hω_gt1, hα_pos, hα_lb, hα_ub, hω_bd, hcd_u k₀ hs1, hper_u hω_pos.ne', hper_ux, hbc_u,
    hpde_pt', hansatz, hcd_v, hper_v, hper_vx, hbc_v, hv_norm, fun _ _ ↦ rfl, hv_linf, hne⟩

end MainResults

/-! ### 3. Concrete Domain Instantiation and Negative Non-Tautology Witnesses -/

section Witnesses

/-- Positive intended-domain witness: for irrational mass `m = √2`, cubic nonlinearity `p = 1`
(`(∂_t u)^3`), and regularity `k₀ = 2`, there exists `M > 0` yielding a nontrivial `C^2`,
`(2π / ω)`-time and `2π`-space periodic bifurcation branch of solutions to
`∂_t² u - ∂_x² u - α ∂_t ∂_x² u + √2 u = (∂_t u)^3` for all `ρ ∈ (0, M)`. -/
theorem maintheorem_sqrt_two_witness :
    ∃ M > 0, ∃ c > 0, ∃ ω_fn α_fn : ℝ → ℝ, ∃ u_fn : ℝ → ℝ × ℝ → ℝ,
      (∀ {ρ : ℝ}, 0 < ρ → ρ < M →
        1 < ω_fn ρ ∧ c * ρ ^ 2 ≤ α_fn ρ ∧ ContDiff ℝ 2 (u_fn ρ) ∧
        (∀ t x : ℝ, u_fn ρ (t + 2 * Real.pi / ω_fn ρ, x) = u_fn ρ (t, x)) ∧
        (∀ t x : ℝ, u_fn ρ (t, x + 2 * Real.pi) = u_fn ρ (t, x)) ∧
        (∀ t : ℝ, u_fn ρ (t, 0) = 0 ∧ u_fn ρ (t, Real.pi) = 0) ∧
        (∀ t x : ℝ,
          iteratedDeriv 2 (fun τ : ℝ ↦ u_fn ρ (τ, x)) t -
            iteratedDeriv 2 (fun ξ : ℝ ↦ u_fn ρ (t, ξ)) x -
            α_fn ρ * deriv (fun τ : ℝ ↦ iteratedDeriv 2 (fun ξ : ℝ ↦ u_fn ρ (τ, ξ)) x) t +
            Real.sqrt 2 * u_fn ρ (t, x) =
          (deriv (fun τ : ℝ ↦ u_fn ρ (τ, x)) t) ^ 3) ∧
        (∃ t x : ℝ, u_fn ρ (t, x) ≠ 0)) ∧
      Tendsto α_fn (𝓝[>] 0) (𝓝 0) ∧
      Tendsto ω_fn (𝓝[>] 0) (𝓝 (Real.sqrt (1 + Real.sqrt 2))) := by
  obtain ⟨M, hM, _, c, hc, _, _, ω_fn, α_fn, u_fn, _, _, hbr, hα, hω⟩ :=
    maintheorem (Real.sqrt_pos.2 zero_lt_two) irrational_sqrt_two (p := 1) (k₀ := 2)
      le_rfl le_rfl
  refine ⟨M, hM, c, hc, ω_fn, α_fn, u_fn, fun hρ0 hρM ↦ ?_, hα, hω⟩
  obtain ⟨hω_gt1, _, hα_lb, _, _, hcd, hper, hper_x, hbc, hpde, _, _, _, _, _, _, _, _, hne⟩ :=
    hbr hρ0 hρM
  exact ⟨hω_gt1, by simpa using hα_lb, hcd, hper, hper_x, hbc, by simpa using hpde, hne⟩

/-- Negative witness in `WaveX`: with zero damping `α = 0` at critical frequency
`ω = √(1 + m)`, no nonzero kernel mode `ρ cos(t) sin(x)` (`ρ ≠ 0`) solves the rescaled
nonlinear wave operator equation for any `m > 0`, `p : ℕ`, and `2 < s`. -/
theorem cosSinMode_not_undamped_solution {m ρ s : ℝ} (hm : 0 < m) (hρ : ρ ≠ 0) (hs : 2 < s)
    (p : ℕ) :
    linWaveOp m (Real.sqrt (1 + m)) 0 s (ρ • cosSinMode s 1 1) ≠
      ((Real.sqrt (1 + m)) ^ (2 * p + 1)) • waveXInclusion (by linarith : s - 3 ≤ s - 1)
        (waveOddPow (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
          (waveDt s (ρ • cosSinMode s 1 1))) := by
  intro heq
  have hlhs : linWaveOp m (Real.sqrt (1 + m)) 0 s (ρ • cosSinMode s 1 1) = 0 := by
    rw [map_smul, linWaveOp_crit_cosSinMode_one_one (by linarith : -1 ≤ m), smul_zero]
  rw [hlhs] at heq
  have hcoeff := congrArg (fun w : WaveX (s - 3) ↦ sinSinCoeff w) heq
  have hz : sinSinCoeff (0 : WaveX (s - 3)) = 0 := by
    have h0 := sinSinCoeff_add (0 : WaveX (s - 3)) 0
    rw [add_zero] at h0
    linarith
  rw [hz, sinSinCoeff_real_smul, sinSinCoeff_inclusion,
    sinSinCoeff_waveOddPow_dt_cosSinMode hs p ρ] at hcoeff
  have hpos : 0 < Real.sqrt (1 + m) := Real.sqrt_pos.2 (by linarith)
  have hprod : (Real.sqrt (1 + m)) ^ (2 * p + 1) * ρ ^ (2 * p + 1) * thetaNorm p = 0 := by
    linarith
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hpos.ne') (pow_ne_zero _ hρ))
    (thetaNorm_pos p).ne' hprod

/-- Classical negative witness: at zero damping `α = 0` and critical frequency `ω = √(1 + m)`,
for any `m > 0`, `ρ ≠ 0`, and `p : ℕ`, the pure cosine-sine mode `ρ cos(ω t) sin(x)` never solves
the nonlinear wave PDE pointwise. -/
theorem pure_cosSin_not_undamped_solution {m ρ : ℝ} (hm : 0 < m) (hρ : ρ ≠ 0) (p : ℕ) :
    ¬ ∀ t x : ℝ,
      iteratedDeriv 2 (fun τ : ℝ ↦ ρ * Real.cos (Real.sqrt (1 + m) * τ) * Real.sin x) t -
        iteratedDeriv 2 (fun ξ : ℝ ↦ ρ * Real.cos (Real.sqrt (1 + m) * t) * Real.sin ξ) x +
        m * (ρ * Real.cos (Real.sqrt (1 + m) * t) * Real.sin x) =
      (deriv (fun τ : ℝ ↦ ρ * Real.cos (Real.sqrt (1 + m) * τ) * Real.sin x) t) ^ (2 * p + 1) := by
  intro hpde
  let ω : ℝ := Real.sqrt (1 + m)
  have hω : 0 < ω := Real.sqrt_pos.2 (by linarith)
  let t₀ : ℝ := Real.pi / (2 * ω)
  let x₀ : ℝ := Real.pi / 2
  have hpt := hpde t₀ x₀
  have hwt : ω * t₀ = Real.pi / 2 := by dsimp [t₀]; field_simp [hω.ne']
  have hdt_fn : ∀ τ : ℝ, deriv (fun s : ℝ ↦ ρ * Real.cos (ω * s) * Real.sin x₀) τ =
      -(ω * ρ * Real.sin (ω * τ) * Real.sin x₀) := fun τ ↦ by
    have hc : HasDerivAt (fun s : ℝ ↦ ω * s) ω τ := by simpa using (hasDerivAt_id τ).const_mul ω
    have hd : HasDerivAt (fun s : ℝ ↦ ρ * Real.cos (ω * s) * Real.sin x₀)
        (ρ * (-Real.sin (ω * τ) * ω) * Real.sin x₀) τ := by
      simpa [Function.comp_def] using
        (((Real.hasDerivAt_cos (ω * τ)).comp τ hc).const_mul ρ).mul_const (Real.sin x₀)
    rw [hd.deriv]; ring
  have hdt : deriv (fun τ : ℝ ↦ ρ * Real.cos (ω * τ) * Real.sin x₀) t₀ = -(ω * ρ) := by
    rw [hdt_fn t₀, hwt, show x₀ = Real.pi / 2 from rfl, Real.sin_pi_div_two]; ring
  have hdtt :
      iteratedDeriv 2 (fun τ : ℝ ↦ ρ * Real.cos (ω * τ) * Real.sin x₀) t₀ = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hdt_fn]
    have hc : HasDerivAt (fun s : ℝ ↦ ω * s) ω t₀ := by simpa using (hasDerivAt_id t₀).const_mul ω
    have hd : HasDerivAt (fun τ : ℝ ↦ -(ω * ρ * Real.sin (ω * τ) * Real.sin x₀))
        (-(ω * ρ) * (Real.cos (ω * t₀) * ω) * Real.sin x₀) t₀ := by
      have h1 := (((Real.hasDerivAt_sin (ω * t₀)).comp t₀ hc).const_mul (-(ω * ρ))).mul_const
        (Real.sin x₀)
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by dsimp; ring)
    rw [hd.deriv, hwt, Real.cos_pi_div_two]; ring
  have hdxx :
      iteratedDeriv 2 (fun ξ : ℝ ↦ ρ * Real.cos (ω * t₀) * Real.sin ξ) x₀ = 0 := by
    have h1 : deriv (fun ξ : ℝ ↦ ρ * Real.cos (ω * t₀) * Real.sin ξ) =
        fun ξ : ℝ ↦ ρ * Real.cos (ω * t₀) * Real.cos ξ := funext fun ξ ↦ by
      have hd := (Real.hasDerivAt_sin ξ).const_mul (ρ * Real.cos (ω * t₀))
      rw [hd.deriv]
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
    have hd := (Real.hasDerivAt_cos x₀).const_mul (ρ * Real.cos (ω * t₀))
    rw [hd.deriv, hwt, Real.cos_pi_div_two]; ring
  have hval : ρ * Real.cos (ω * t₀) * Real.sin x₀ = 0 := by
    rw [hwt, Real.cos_pi_div_two]; ring
  change iteratedDeriv 2 (fun τ : ℝ ↦ ρ * Real.cos (ω * τ) * Real.sin x₀) t₀ -
      iteratedDeriv 2 (fun ξ : ℝ ↦ ρ * Real.cos (ω * t₀) * Real.sin ξ) x₀ +
      m * (ρ * Real.cos (ω * t₀) * Real.sin x₀) =
    (deriv (fun τ : ℝ ↦ ρ * Real.cos (ω * τ) * Real.sin x₀) t₀) ^ (2 * p + 1) at hpt
  rw [hdtt, hdxx, hval, hdt] at hpt
  simp only [sub_zero, mul_zero, add_zero] at hpt
  exact pow_ne_zero (2 * p + 1) (neg_ne_zero.2 (mul_ne_zero hω.ne' hρ)) hpt.symm

end Witnesses

/-! ### 4. Committed Errata Counterexamples -/

section ErrataCounterexamples

/-- Degenerate `≈` relation (`∃ ε > 0, |x - y| < ε`) from line 141 of the source holds
vacuously for every pair of real numbers `(x, y)`. -/
theorem approx_rel_vacuous (x y : ℝ) : ∃ ε : ℝ, 0 < ε ∧ |x - y| < ε :=
  ⟨|x - y| + 1, by positivity, by linarith⟩

/-- Missing $L^2((0, 2\pi)^2)$ normalization in the unnormalized bifurcation formulas:
`thetaUnnorm 0 = π^2 ≠ 1 = thetaNorm 0`. -/
theorem thetaUnnorm_zero_ne_thetaNorm_zero :
    thetaUnnorm 0 = Real.pi ^ 2 ∧ thetaNorm 0 = 1 ∧ thetaUnnorm 0 ≠ thetaNorm 0 := by
  refine ⟨thetaUnnorm_zero, thetaNorm_zero, ?_⟩
  rw [thetaUnnorm_zero, thetaNorm_zero]
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  nlinarith

/-- Erratum counterexample for the `D R(n, k)^2` bound: for any nonzero frequency `ω`, any
spatial mode `k ≥ 1`, and any mass/damping `(m, α)`, the spatial weighted symbol ratio
`k^2 ω^2 n^2 k^4 / ‖linWaveSymbol m ω α ![n, k]‖^4` cannot be bounded uniformly by
`D * invR m ω ![n, k]^2` over `n ≥ 1`, since the ratio grows like `ω^2 k^2 n^2 / 4 → ∞`. -/
theorem est_der_nonlinear_map_R_sq_counterexample (m ω α : ℝ) (hω : ω ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) :
    ¬ ∃ D : ℝ, ∀ n : ℕ, 1 ≤ n →
      (k : ℝ) ^ 2 * (ω ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 4 /
        (‖linWaveSymbol m ω α ![n, k]‖ ^ 2) ^ 2) ≤
        D * invR m ω ![n, k] ^ 2 := by
  rintro ⟨D, hD⟩
  have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let B : ℝ := |m| + (k : ℝ) ^ 2 + |ω * α| * (k : ℝ) ^ 2 + 4 * |D| + 10
  have hB_pos : 0 < B := by dsimp [B]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * B / ω ^ 2)
  let n : ℕ := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hnr1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnN : 2 * B / ω ^ 2 < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
  have hωn : 2 * B < ω ^ 2 * (n : ℝ) := by
    have h1 := (mul_lt_mul_iff_of_pos_left hω2).2 hnN
    rwa [mul_div_cancel₀ _ hω2.ne'] at h1
  have hnr_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hωn2 : 2 * B * (n : ℝ) ≤ ω ^ 2 * (n : ℝ) ^ 2 := by nlinarith
  have hωn2' : 2 * B ≤ ω ^ 2 * (n : ℝ) ^ 2 := by
    calc 2 * B = 2 * B * 1 := (mul_one _).symm
      _ ≤ 2 * B * (n : ℝ) := mul_le_mul_of_nonneg_left hnr1 (by positivity)
      _ ≤ ω ^ 2 * (n : ℝ) ^ 2 := hωn2
  let d : ℝ := denomReal m ω ![((n : ℕ) : ℤ), ((k : ℕ) : ℤ)]
  have hd_val : d = (k : ℝ) ^ 2 + m - ω ^ 2 * (n : ℝ) ^ 2 := by simp [d, denomReal_def]
  have hd_le : d ≤ -(1 / 2 : ℝ) * (ω ^ 2 * (n : ℝ) ^ 2) := by
    have hkm : (k : ℝ) ^ 2 + m ≤ B := by
      dsimp [B]
      linarith [le_abs_self m, abs_nonneg D, show (0 : ℝ) ≤ |ω * α| * (k : ℝ) ^ 2 by positivity]
    rw [hd_val]
    linarith
  have hd_neg : d < 0 := by
    have hpos : 0 < ω ^ 2 * (n : ℝ) ^ 2 := mul_pos hω2 (by positivity)
    linarith
  have hd_abs : (1 / 2 : ℝ) * (ω ^ 2 * (n : ℝ) ^ 2) ≤ |d| := by
    rw [abs_of_neg hd_neg]; linarith
  have hd_sq_pos : 0 < d ^ 2 := sq_pos_of_ne_zero hd_neg.ne
  have him_le : ω ^ 2 * α ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 4 ≤ d ^ 2 := by
    have hka : |ω * α| * (k : ℝ) ^ 2 ≤ B := by
      dsimp [B]; linarith [abs_nonneg m, abs_nonneg D, sq_nonneg (k : ℝ)]
    have h1 : |ω * α| * (n : ℝ) * (k : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (ω ^ 2 * (n : ℝ) ^ 2) := by
      nlinarith
    have h2 : |ω * α| * (n : ℝ) * (k : ℝ) ^ 2 ≤ |d| := h1.trans hd_abs
    have hsq := pow_le_pow_left₀ (by positivity) h2 2
    rw [sq_abs] at hsq
    calc ω ^ 2 * α ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 4
        = (|ω * α| * (n : ℝ) * (k : ℝ) ^ 2) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
      _ ≤ d ^ 2 := hsq
  let s_sq : ℝ := ‖linWaveSymbol m ω α ![((n : ℕ) : ℤ), ((k : ℕ) : ℤ)]‖ ^ 2
  have hs_eq : s_sq = d ^ 2 + ω ^ 2 * α ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 4 := by
    dsimp [s_sq, d]
    rw [normSq_linWaveSymbol]
    simp only [denomReal_def, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast]
    ring
  have hs_le : s_sq ≤ 2 * d ^ 2 := by linarith
  have him_nn : 0 ≤ ω ^ 2 * α ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 4 := by positivity
  have hs_pos : 0 < s_sq := by linarith
  have hs_sq_le : s_sq ^ 2 ≤ 4 * d ^ 4 := by
    calc s_sq ^ 2 ≤ (2 * d ^ 2) ^ 2 := pow_le_pow_left₀ hs_pos.le hs_le 2
      _ = 4 * d ^ 4 := by ring
  have hspec := hD n hn1
  have hspec' : ω ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 6 / s_sq ^ 2 ≤ D * ((k : ℝ) ^ 4 / d ^ 4) := by
    have hR : invR m ω ![((n : ℕ) : ℤ), ((k : ℕ) : ℤ)] = (k : ℝ) ^ 2 / d ^ 2 := by
      simp [d, invR_def]
    calc ω ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 6 / s_sq ^ 2
        = (k : ℝ) ^ 2 * (ω ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 4 / s_sq ^ 2) := by ring
      _ ≤ D * invR m ω ![((n : ℕ) : ℤ), ((k : ℕ) : ℤ)] ^ 2 := hspec
      _ = D * ((k : ℝ) ^ 4 / d ^ 4) := by rw [hR]; ring
  have hfrac : ω ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 6 / (4 * d ^ 4) ≤
      ω ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 6 / s_sq ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hs_pos) hs_sq_le
  have hlow : ω ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 6 / (4 * d ^ 4) ≤ D * ((k : ℝ) ^ 4 / d ^ 4) :=
    hfrac.trans hspec'
  have hd4 : 0 < 4 * d ^ 4 := by have : d ≠ 0 := hd_neg.ne; positivity
  have hclear : ω ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 6 ≤ 4 * D * (k : ℝ) ^ 4 := by
    have hmul := (mul_le_mul_iff_of_pos_right hd4).2 hlow
    have hlhs : ω ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 6 / (4 * d ^ 4) * (4 * d ^ 4) =
        ω ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 6 := by field_simp [hd_neg.ne]
    have hrhs : D * ((k : ℝ) ^ 4 / d ^ 4) * (4 * d ^ 4) = 4 * D * (k : ℝ) ^ 4 := by
      field_simp [hd_neg.ne]
    rwa [hlhs, hrhs] at hmul
  have hk4 : 0 < (k : ℝ) ^ 4 := by positivity
  have hquad : ω ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 ≤ 4 * D := by
    have hfac : ω ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 6 =
        (ω ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2) * (k : ℝ) ^ 4 := by ring
    have h4D : 4 * D * (k : ℝ) ^ 4 = (4 * D) * (k : ℝ) ^ 4 := by ring
    rw [hfac, h4D] at hclear
    exact (mul_le_mul_iff_of_pos_right hk4).1 hclear
  have h4D_lt : 4 * D < ω ^ 2 * (n : ℝ) ^ 2 := by
    have h1 : 4 * D ≤ 4 * |D| := by linarith [le_abs_self D]
    have h2 : 4 * |D| ≤ B := by
      dsimp [B]; linarith [abs_nonneg m, sq_nonneg (k : ℝ),
        show (0 : ℝ) ≤ |ω * α| * (k : ℝ) ^ 2 by positivity]
    linarith [hB_pos]
  have hk2 : 1 ≤ (k : ℝ) ^ 2 := by nlinarith
  have hlt_prod : ω ^ 2 * (n : ℝ) ^ 2 ≤ ω ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 :=
    le_mul_of_one_le_right (mul_nonneg hω2.le (sq_nonneg _)) hk2
  linarith

/-- Explicit instantiation of `est_der_nonlinear_map_R_sq_counterexample` satisfying the
frequency-band and damping lower-bound hypotheses (`m = √2` irrational, `p = 1`, `W₀ = 5 / 4`,
`ω = 3 / 2`, `W₁ = 5 / 3`, `ρ = 1 / 2`, `α = 1`). -/
theorem est_der_nonlinear_map_sqrt_two_counterexample :
    Irrational (Real.sqrt 2) ∧
      (1 : ℝ) < (5 / 4 : ℝ) ^ 2 ∧ (5 / 4 : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 ∧
      (3 / 2 : ℝ) ^ 2 ≤ (5 / 3 : ℝ) ^ 2 ∧ (5 / 3 : ℝ) ^ 2 < Real.sqrt 2 + 2 ∧
      (5 / 4 : ℝ) ^ (2 * 1) * thetaNorm 1 * (1 / 2 : ℝ) ^ (2 * 1) / 4 ≤ 1 ∧
      ¬ ∃ D : ℝ, ∀ n : ℕ, 1 ≤ n →
        (1 : ℝ) ^ 2 * ((3 / 2 : ℝ) ^ 2 * (n : ℝ) ^ 2 * 1 ^ 4 /
          (‖linWaveSymbol (Real.sqrt 2) (3 / 2) 1 ![n, 1]‖ ^ 2) ^ 2) ≤
          D * invR (Real.sqrt 2) (3 / 2) ![n, 1] ^ 2 := by
  have hsq2 : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hth1 : thetaNorm 1 = (3 / 4 : ℝ) ^ 2 := by
    rw [thetaNorm_eq_choose]; norm_num
  refine ⟨irrational_sqrt_two, by norm_num, by norm_num, by norm_num, by linarith, ?_, ?_⟩
  · rw [hth1]; norm_num
  · simpa using est_der_nonlinear_map_R_sq_counterexample (Real.sqrt 2) (3 / 2) 1
      (by norm_num) le_rfl

/-- Witness that `invlemma_global` does not require `Irrational m`, instantiated at rational mass
`m = 1` on `sin(2t) sin(x)`. -/
theorem invlemma_global_rational_witness (s : ℝ) :
    ‖linWaveInv 1 (3 / 2) 1 s ⟨(sinSinMode s 2 1).1, sinSinMode_two_one_mem_waveVSubmodule s⟩‖ ≤
      (4 * Real.sqrt 5 / thetaNorm 1 / (1 / 2 : ℝ) ^ 2) *
        ‖(⟨(sinSinMode s 2 1).1, sinSinMode_two_one_mem_waveVSubmodule s⟩ : WaveV s)‖ := by
  have hth1 : thetaNorm 1 = (3 / 4 : ℝ) ^ 2 := by rw [thetaNorm_eq_choose]; norm_num
  simpa using invlemma_global (m := 1) (ω := 3 / 2) (α := 1) (W₀ := 5 / 4) (ρ := 1 / 2) (p := 1)
    zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hth1]; norm_num) ⟨(sinSinMode s 2 1).1, sinSinMode_two_one_mem_waveVSubmodule s⟩

end ErrataCounterexamples

end Papers.arxiv_2302_12092

end
