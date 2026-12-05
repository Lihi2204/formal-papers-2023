module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Biswas, David I. Ketcheson,
   "Multiple-Relaxation Runge Kutta Methods for Conservative Dynamical Systems",
   arXiv:2302.05235, https://arxiv.org/abs/2302.05235, DOI:
   https://doi.org/10.1007/s10915-023-02312-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05235.Existence
public import PaperLib.NumericalAnalysis.TimeIntegration.Relaxation.OrderFour

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spurious Relaxation Roots, Rank-1 Collapse Obstructions, and Joint Witnesses

Formalizes the obstructions and joint non-vacuity witnesses for Section 4 (`body.tex:152-226`)
of Biswas and Ketcheson (`arXiv:2302.05235`):
- Spurious zero-step root `γ = -Pi.single 0 1` (`‖γ‖ = 1`) refuting global uniqueness
  (`body.tex:174`).
- Universal rank-1 collapse `D_n(0) γ = (∑ α_i γ_i) f₀` and `B_{•,i} = (α_i - β_i) D²G(f₀, f₀)`,
  forcing `B.det = 0` for `ℓ ≥ 2` (`body.tex:152, 172`).
- Joint witnesses: `ℓ = 1` planar oscillator (`B₁ = !![1/2]`) and `ℓ = 2` two-frequency
  oscillator (`B₂ = !![1/2, 1/4; 2, 4]`, `det B₂ = 3/2`).

## Main declarations

- `spurious_neg_single_zero_conservation`, `spurious_neg_single_zero_mrrkUpdate`,
  `spurious_neg_single_zero_divDiffEuc`, `norm_toLp_neg_single_zero`,
  `not_global_unique_mrrkConservation`.
- `mrrkDirOp_zero_apply`, `tendsto_mrrkDirOp_zero`, `fderiv_invariant_comp_add_hessian`,
  `tendsto_inv_smul_fderiv_mrrkDirection`, `mrrkGradDir_coeff_matrix_eq`,
  `mrrkGradDir_det_eq_zero_of_two_le`, `mrrkGradDir_finOne_det_ne_zero`.
- `planarOscillatorField`, `planarOscillatorInv`, `planarOscillatorTableau`,
  `twoFreqOscillatorField`, `twoFreqOscillatorInv`, `twoFreqOscillatorDir`,
  `planarOscillator_joint_witness`, `twoFreqOscillator_joint_witness`.

## Source correspondence

- `body.tex` (`arXiv:2302.05235`):
  - Section 3–4 (`body.tex:152, 172, 174`, , ):
    spurious-root refutation and embedded-RK rank-1 collapse obstruction plus joint `ℓ = 1, 2`
    oscillator witnesses.

## Formalization Notes

1. `body.tex:174`: claims global uniqueness; `γ = -Pi.single 0 1` (`‖γ‖ = 1`) always solves
   `HasMRRKConservation` (`Γ = -1`, step time `t_n`). Uniqueness holds on `closedBall 0 r`.
2. `body.tex:152, 172`: embedded-RK directions force `B_{•,i} = (α_i - β_i) D²G(u^n)(f₀, f₀)`,
   hence `B.det = 0` for all `ℓ ≥ 2`.
-/

public section

namespace Papers.arxiv_2302_05235

section ObstructionsAndWitnesses

open scoped Asymptotics Topology
open Filter Metric Finset Matrix
open NumericalAnalysis (EmbeddedButcherSet)
open ButcherTableau (explicitStepNonauto_apply stageOutNonauto_apply explicitStagesNonauto_apply
  isStageSolutionNonauto_iff_forall isOrderOne_iff rk4Tableau rk4Tableau_matrix_one_zero
  rk4Tableau_matrix_two_zero rk4Tableau_matrix_two_one rk4Tableau_matrix_three_zero
  rk4Tableau_matrix_three_one rk4Tableau_matrix_three_two rk4Tableau_weights_zero
  rk4Tableau_weights_one rk4Tableau_weights_two rk4Tableau_weights_three rk4Tableau_isExplicit
  rk4Tableau_hasOrder_four)
open NumericalAnalysis.EmbeddedButcherSet (mrrkDirection mrrkDirection_apply mrrkDirOp
  mrrkDirOp_apply norm_mrrkDirOp_le mrrkGradDirMatrix mrrkGradDirMatrix_apply mrrkStepUpdate
  mrrkStepUpdate_apply mrrkStepUpdate_add_neg_single_zero mrrkTotalGamma
  mrrkTotalGamma_neg_single mrrkTotalTime mrrkUpdate_apply toButcherTableau_matrix
  toButcherTableau_weights toButcherTableau_nodes isNodeConsistent_iff)

local notation "Euc" n:arg => EuclideanSpace ℝ (Fin n)

private lemma norm_euc_le_sum_abs {ℓ : ℕ} (v : Euc ℓ) : ‖v‖ ≤ ∑ r : Fin ℓ, |v r| := by
  have hv : v = ∑ r : Fin ℓ, v r • EuclideanSpace.single r (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc ‖v‖ = ‖∑ r : Fin ℓ, v r • EuclideanSpace.single r (1 : ℝ)‖ := by conv_lhs => rw [hv]
    _ ≤ ∑ r : Fin ℓ, ‖v r • EuclideanSpace.single r (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ r : Fin ℓ, |v r| := sum_congr rfl fun r _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]

private lemma abs_three_le_of {x : ℝ} (a b c C : ℝ) (n₁ n₂ n₃ k : ℕ) (hx : |x| < 1)
    (h1 : k ≤ n₁) (h2 : k ≤ n₂) (h3 : k ≤ n₃) (hc : |a| + |b| + |c| ≤ C) :
    |a * x ^ n₁ + b * x ^ n₂ + c * x ^ n₃| ≤ C * |x| ^ k := by
  have hp : ∀ {n}, k ≤ n → |x| ^ n ≤ |x| ^ k :=
    fun hn ↦ pow_le_pow_of_le_one (abs_nonneg _) hx.le hn
  calc _ ≤ |a * x ^ n₁ + b * x ^ n₂| + |c * x ^ n₃| := abs_add_le _ _
    _ ≤ (|a * x ^ n₁| + |b * x ^ n₂|) + |c * x ^ n₃| := add_le_add (abs_add_le _ _) le_rfl
    _ = |a| * |x| ^ n₁ + |b| * |x| ^ n₂ + |c| * |x| ^ n₃ := by simp [abs_mul, abs_pow]
    _ ≤ |a| * |x| ^ k + |b| * |x| ^ k + |c| * |x| ^ k := by
        have := hp h1; have := hp h2; have := hp h3; gcongr
    _ ≤ C * |x| ^ k := by
        rw [show |a| * |x| ^ k + |b| * |x| ^ k + |c| * |x| ^ k = (|a| + |b| + |c|) * |x| ^ k by
          ring]; exact mul_le_mul_of_nonneg_right hc (by positivity)

private lemma tendsto_of_smul_sub_sq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : ℝ → W} {C : ℝ} {lim : W} (hg : ∀ᶠ Δt in 𝓝[>] 0, ‖Δt • (g Δt - lim)‖ ≤ C * |Δt| ^ 2) :
    Tendsto g (𝓝[>] 0) (𝓝 lim) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (a := fun Δt : ℝ ↦ max C 0 * |Δt|)
    (by filter_upwards [self_mem_nhdsWithin, hg] with Δt (hΔt : (0 : ℝ) < Δt) hle
        have hΔt0 : Δt ≠ 0 := hΔt.ne'
        rw [show g Δt - lim = Δt⁻¹ • (Δt • (g Δt - lim)) by
          rw [smul_smul, inv_mul_cancel₀ hΔt0, one_smul], norm_smul, Real.norm_eq_abs, abs_inv]
        have hne : |Δt| ≠ 0 := abs_ne_zero.mpr hΔt0
        exact (mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (sq_nonneg _))) (by positivity)).trans_eq (by field_simp))
    (by simpa using ((by fun_prop : Continuous fun Δt : ℝ ↦ max C 0 * |Δt|).tendsto
      0).mono_left nhdsWithin_le_nhds)

/-- Spurious zero-step root erratum (`body.tex:174`): for `ℓ ≥ 1`, `γ = -Pi.single 0 1` always
solves `HasMRRKConservation` at `u₀ + Δt • d 0` with `Γ = -1` and step time `t₀`. -/
theorem spurious_neg_single_zero_conservation {E W : Type*} {ℓ : ℕ} [NeZero ℓ] [AddCommGroup E]
    [Module ℝ E] (G : E → W) (u₀ : E) (t₀ Δt : ℝ) (d : Fin ℓ → E) :
    HasMRRKConservation G (u₀ + Δt • d 0) Δt d u₀ (-Pi.single 0 1) ∧
    mrrkTotalGamma (-Pi.single (0 : Fin ℓ) 1) = -1 ∧
    mrrkTotalTime t₀ Δt (mrrkTotalGamma (-Pi.single (0 : Fin ℓ) 1)) = t₀ :=
  ⟨by rw [hasMRRKConservation_iff, mrrkStepUpdate_add_neg_single_zero],
    mrrkTotalGamma_neg_single 0, by simp⟩

/-- `EmbeddedButcherSet.mrrkUpdate` form of the spurious root (`-Pi.single 0 1`). -/
theorem spurious_neg_single_zero_mrrkUpdate {E W : Type*} {s ℓ : ℕ} [NeZero ℓ] [AddCommGroup E]
    [Module ℝ E] (T : EmbeddedButcherSet s ℓ) (G : E → W) (f : ℝ → E → E) (t₀ Δt : ℝ)
    (u₀ : E) (Y : Fin s → E) :
    T.mrrkUpdate f t₀ Δt u₀ Y (-Pi.single 0 1) = u₀ ∧
    HasMRRKConservation G ((T.toButcherTableau 0).stageOutNonauto f t₀ Δt u₀ Y) Δt
      (T.mrrkDirection f t₀ Δt Y) u₀ (-Pi.single 0 1) := by
  have hu : (T.toButcherTableau 0).stageOutNonauto f t₀ Δt u₀ Y =
      u₀ + Δt • T.mrrkDirection f t₀ Δt Y 0 := by simp [stageOutNonauto_apply, mrrkDirection_apply]
  exact ⟨by rw [mrrkUpdate_apply, hu, mrrkStepUpdate_add_neg_single_zero],
    by rw [hasMRRKConservation_iff, hu, mrrkStepUpdate_add_neg_single_zero]⟩

/-- Divided-difference vanishing of `WithLp.toLp 2 (-Pi.single 0 1)` at `u₀ + Δt • d 0`. -/
theorem spurious_neg_single_zero_divDiffEuc {E W : Type*} {ℓ : ℕ} [NeZero ℓ] [AddCommGroup E]
    [Module ℝ E] [AddCommGroup W] [Module ℝ W] (G : E → W) (u₀ : E) (Δt : ℝ) (d : Fin ℓ → E) :
    mrrkDivDiffEuc G (fun h ↦ u₀ + h • d 0) (fun _ ↦ d) u₀ Δt
      (WithLp.toLp 2 (-Pi.single (0 : Fin ℓ) (1 : ℝ))) = 0 := by
  rw [mrrkDivDiffEuc_apply, mrrkDivDiff_apply]
  change (Δt ^ 2)⁻¹ • (G (mrrkStepUpdate (u₀ + Δt • d 0) Δt d (-Pi.single 0 1)) - G u₀) = 0
  rw [mrrkStepUpdate_add_neg_single_zero, sub_self, smul_zero]

/-- For `ℓ ≥ 1`, the spurious zero-step root has Euclidean norm `1`. -/
theorem norm_toLp_neg_single_zero {ℓ : ℕ} [NeZero ℓ] :
    ‖(WithLp.toLp 2 (-Pi.single (0 : Fin ℓ) (1 : ℝ)) : Euc ℓ)‖ = 1 := by
  rw [show (WithLp.toLp 2 (-Pi.single (0 : Fin ℓ) (1 : ℝ)) : Euc ℓ) =
      -EuclideanSpace.single (0 : Fin ℓ) (1 : ℝ) by ext i; simp [Pi.single_apply],
    norm_neg, PiLp.norm_single, norm_one]

/-- Refutation of global uniqueness (`body.tex:174`): any local root in `Metric.closedBall 0 r`
(`r < 1`) differs from the spurious zero-step root `WithLp.toLp 2 (-Pi.single 0 1)`. -/
theorem not_global_unique_mrrkConservation {E W : Type*} {ℓ : ℕ} [NeZero ℓ] [AddCommGroup E]
    [Module ℝ E] (G : E → W) (u₀ : E) (Δt : ℝ) (d : Fin ℓ → E) {r : ℝ} (hr : r < 1)
    {γ_loc : Euc ℓ} (hloc : γ_loc ∈ closedBall (0 : Euc ℓ) r) :
    γ_loc ≠ WithLp.toLp 2 (-Pi.single (0 : Fin ℓ) (1 : ℝ)) ∧
    HasMRRKConservation G (u₀ + Δt • d 0) Δt d u₀
      (WithLp.ofLp (WithLp.toLp 2 (-Pi.single (0 : Fin ℓ) (1 : ℝ)))) := by
  refine ⟨fun heq ↦ ?_, (spurious_neg_single_zero_conservation G u₀ 0 Δt d).1⟩
  have h1 : ‖γ_loc‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hloc
  rw [heq, norm_toLp_neg_single_zero] at h1; linarith

/-- Exact rank-1 collapse at `Δt = 0`: `D_n(0) γ = (∑ i, α_i γ_i) • f(t_n, u^n)`
(`body.tex:152`). -/
theorem mrrkDirOp_zero_apply {E : Type*} {s ℓ : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : EmbeddedButcherSet s ℓ) (f : ℝ → E → E) (t₀ : ℝ) (u₀ : E) (γ : Euc ℓ) :
    mrrkDirOp (T.mrrkDirection f t₀ 0 (fun _ ↦ u₀)) γ =
      (∑ i : Fin ℓ, (∑ j : Fin s, T.weights i j) * γ i) • f t₀ u₀ := by
  rw [mrrkDirOp_apply, sum_smul]
  exact sum_congr rfl fun i _ ↦ by
    simp only [mrrkDirection_apply, zero_mul, add_zero, ← sum_smul, smul_smul, mul_comm]

/-- Limit version of `D_n(Δt) γ → (∑ i, α_i γ_i) • f(t_n, u^n)` as `Δt → 0⁺`. -/
theorem tendsto_mrrkDirOp_zero {E : Type*} {s ℓ : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : EmbeddedButcherSet s ℓ) {f : ℝ → E → E} {t₀ : ℝ} {u₀ : E} {Y : ℝ → Fin s → E}
    (hf : ContinuousAt (Function.uncurry f) (t₀, u₀))
    (hYt : Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ ↦ u₀))) (γ : Euc ℓ) :
    Tendsto (fun Δt ↦ mrrkDirOp (T.mrrkDirection f t₀ Δt (Y Δt)) γ) (𝓝[≥] 0)
      (𝓝 ((∑ i : Fin ℓ, (∑ j : Fin s, T.weights i j) * γ i) • f t₀ u₀)) := by
  rw [show (∑ i : Fin ℓ, (∑ j : Fin s, T.weights i j) * γ i) • f t₀ u₀ =
      ∑ i : Fin ℓ, γ i • ∑ j : Fin s, T.weights i j • f t₀ u₀ by
    rw [sum_smul]; exact sum_congr rfl fun i _ ↦ by rw [← sum_smul, smul_smul, mul_comm]]
  simp_rw [mrrkDirOp_apply, mrrkDirection_apply]
  refine tendsto_finsetSum univ fun i _ ↦ tendsto_const_nhds.smul
    (tendsto_finsetSum univ fun j _ ↦ tendsto_const_nhds.smul ?_)
  have ht : Tendsto (fun Δt : ℝ ↦ t₀ + Δt * T.nodes j) (𝓝[≥] 0) (𝓝 t₀) := by
    simpa using ((by fun_prop : Continuous fun Δt : ℝ ↦ t₀ + Δt * T.nodes j).tendsto
      0).mono_left nhdsWithin_le_nhds
  exact hf.tendsto.comp
    (ht.prodMk_nhds ((continuousAt_pi.mp continuous_id.continuousAt j).tendsto.comp hYt))

private lemma tendsto_inv_smul_sub_of_hasFDerivAt {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {F : E₁ → E₂} {x₀ : E₁}
    {df : E₁ →L[ℝ] E₂} {φ : ℝ → E₁} {v : E₁} (hF : HasFDerivAt F df x₀)
    (hφ : Tendsto (fun Δt : ℝ ↦ Δt⁻¹ • (φ Δt - x₀)) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun Δt : ℝ ↦ Δt⁻¹ • (F (φ Δt) - F x₀)) (𝓝[>] 0) (𝓝 (df v)) := by
  have h0 : Tendsto (fun Δt : ℝ ↦ Δt • (Δt⁻¹ • (φ Δt - x₀))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).smul hφ
  have hd : Tendsto (fun Δt : ℝ ↦ φ Δt - x₀) (𝓝[>] 0) (𝓝 0) := h0.congr' (by
    filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : (0 : ℝ) < Δt)
    exact (smul_smul _ _ _).trans <| by rw [mul_inv_cancel₀ hΔt.ne', one_smul])
  have hbigO : (fun Δt : ℝ ↦ φ Δt - x₀) =O[𝓝[>] 0] _root_.id := by
    refine Asymptotics.isBigO_iff.mpr ⟨‖v‖ + 1, ?_⟩
    filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp hφ 1 zero_lt_one] with
      Δt (hΔt : (0 : ℝ) < Δt) hle
    rw [dist_eq_norm] at hle
    rw [show φ Δt - x₀ = Δt • (Δt⁻¹ • (φ Δt - x₀)) by rw [smul_smul, mul_inv_cancel₀ hΔt.ne',
      one_smul], norm_smul, Real.norm_eq_abs, mul_comm (‖v‖ + 1)]
    exact mul_le_mul_of_nonneg_left
      (by linarith [norm_sub_norm_le (Δt⁻¹ • (φ Δt - x₀)) v]) (abs_nonneg _)
  have hlo : (fun Δt : ℝ ↦ F (φ Δt) - F x₀ - df (φ Δt - x₀)) =o[𝓝[>] 0] _root_.id :=
    ((hasFDerivAt_iff_isLittleO.mp hF).comp_tendsto (by simpa using hd.add_const x₀)).trans_isBigO
      hbigO
  have herr : Tendsto (fun Δt : ℝ ↦ Δt⁻¹ • (F (φ Δt) - F x₀ - df (φ Δt - x₀))) (𝓝[>] 0) (𝓝 0) :=
    by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [self_mem_nhdsWithin, hlo.bound (half_pos hε)] with
        Δt (hΔt : (0 : ℝ) < Δt) hle
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv]
      have hne : |Δt| ≠ 0 := abs_ne_zero.mpr hΔt.ne'
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_lt (by
        simpa [Real.norm_eq_abs] using (show |Δt|⁻¹ * (ε / 2 * |Δt|) < ε by
          rw [show |Δt|⁻¹ * (ε / 2 * |Δt|) = ε / 2 by field_simp]; exact half_lt_self hε))
  have hdf : Tendsto (fun Δt : ℝ ↦ Δt⁻¹ • df (φ Δt - x₀)) (𝓝[>] 0) (𝓝 (df v)) :=
    ((df.continuous.tendsto v).comp hφ).congr fun Δt ↦ by simp [map_smul]
  simpa using (herr.add hdf).congr fun Δt ↦ by rw [← smul_add, sub_add_cancel]

/-- Differentiating `∇G(u) f(t, u) = 0` along `(1, f(t₀, u₀))` gives
`DG(u₀)(Df(t₀, u₀)(1, f(t₀, u₀))) = -D^2 G(u₀)(f(t₀, u₀), f(t₀, u₀))`. -/
theorem fderiv_invariant_comp_add_hessian {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {G : E → W} {f : ℝ → E → E} {D : Set (ℝ × E)}
    {t₀ : ℝ} {u₀ : E} (hf : ContDiffAt ℝ 1 (Function.uncurry f) (t₀, u₀))
    (hG : ContDiffAt ℝ 2 G u₀) (hinv : IsConservedInvariantOn G f D) (hD : D ∈ 𝓝 (t₀, u₀)) :
    fderiv ℝ G u₀ (fderiv ℝ (Function.uncurry f) (t₀, u₀) (1, f t₀ u₀)) =
      -fderiv ℝ (fderiv ℝ G) u₀ (f t₀ u₀) (f t₀ u₀) := by
  have hΦ : HasFDerivAt (fun p : ℝ × E ↦ fderiv ℝ G p.2 (Function.uncurry f p))
      (0 : ℝ × E →L[ℝ] W) (t₀, u₀) := (hasFDerivAt_const (0 : W) (t₀, u₀)).congr_of_eventuallyEq
    (eventually_of_mem hD fun p hp ↦ (hinv p hp).2)
  have h1 := ((hG.fderiv_right_succ).differentiableAt one_ne_zero).hasFDerivAt.comp (t₀, u₀)
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt
  have he := congr_arg (fun L : ℝ × E →L[ℝ] W ↦ L (1, f t₀ u₀))
    (HasFDerivAt.unique (h1.clm_apply (hf.differentiableAt one_ne_zero).hasFDerivAt) hΦ)
  simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_snd',
    Function.uncurry_apply_pair, zero_apply] at he
  exact eq_neg_of_add_eq_zero_left he

/-- Universal `O(Δt)` column limit for embedded-RK search directions (`body.tex:152, 172`):
`Δt⁻¹ • DG(u^{n+1}(Δt)) d_i(Δt) → (α_i - β_i) • D^2 G(u^n)(f_0, f_0)`. -/
theorem tendsto_inv_smul_fderiv_mrrkDirection {E W : Type*} {s ℓ : ℕ} [NeZero ℓ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : EmbeddedButcherSet s ℓ) (hnode : T.IsNodeConsistent)
    (hord0 : (T.toButcherTableau 0).IsOrderOne) {G : E → W} {f : ℝ → E → E} {D : Set (ℝ × E)}
    {t₀ : ℝ} {u₀ : E} {Y : ℝ → Fin s → E} (hf : ContDiffAt ℝ 1 (Function.uncurry f) (t₀, u₀))
    (hG : ContDiffAt ℝ 2 G u₀) (hinv : IsConservedInvariantOn G f D) (hD : D ∈ 𝓝 (t₀, u₀))
    (hY : ∀ᶠ Δt in 𝓝[≥] 0, (T.toButcherTableau 0).IsStageSolutionNonauto f t₀ Δt u₀ (Y Δt))
    (hYt : Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ ↦ u₀))) (i : Fin ℓ) :
    Tendsto (fun Δt : ℝ ↦ Δt⁻¹ • fderiv ℝ G ((T.toButcherTableau 0).stageOutNonauto f t₀ Δt u₀
        (Y Δt)) (T.mrrkDirection f t₀ Δt (Y Δt) i)) (𝓝[>] 0)
      (𝓝 (((∑ j : Fin s, T.weights i j) - ∑ j : Fin s, T.weights i j * T.nodes j) •
        fderiv ℝ (fderiv ℝ G) u₀ (f t₀ u₀) (f t₀ u₀))) := by
  let α : Fin ℓ → ℝ := fun k ↦ ∑ j : Fin s, T.weights k j
  let β : Fin ℓ → ℝ := fun k ↦ ∑ j : Fin s, T.weights k j * T.nodes j
  let f₀ : E := f t₀ u₀; let f₁ : E := fderiv ℝ (Function.uncurry f) (t₀, u₀) (1, f₀)
  have hmono : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≥] 0 := nhdsWithin_mono 0 Set.Ioi_subset_Ici_self
  have hfj : ∀ k : Fin s, Tendsto (fun Δt : ℝ ↦ f (t₀ + Δt * T.nodes k) (Y Δt k))
      (𝓝[≥] 0) (𝓝 f₀) :=
    fun k ↦ hf.continuousAt.tendsto.comp ((by simpa using ((by fun_prop :
      Continuous fun Δt : ℝ ↦ t₀ + Δt * T.nodes k).tendsto 0).mono_left nhdsWithin_le_nhds :
      Tendsto (fun Δt : ℝ ↦ t₀ + Δt * T.nodes k) (𝓝[≥] 0) (𝓝 t₀)).prodMk_nhds
      ((continuousAt_pi.mp continuous_id.continuousAt k).tendsto.comp hYt))
  have hYd : ∀ j : Fin s, Tendsto (fun Δt : ℝ ↦ Δt⁻¹ • (Y Δt j - u₀)) (𝓝[>] 0)
      (𝓝 (T.nodes j • f₀)) := fun j ↦ by
    refine (show Tendsto (fun Δt : ℝ ↦ ∑ k : Fin s, T.matrix j k •
        f (t₀ + Δt * T.nodes k) (Y Δt k)) (𝓝[>] 0) (𝓝 (T.nodes j • f₀)) by
      rw [show T.nodes j • f₀ = ∑ k : Fin s, T.matrix j k • f₀ by
        rw [← sum_smul, ← isNodeConsistent_iff.mp hnode j]]
      exact (tendsto_finsetSum univ fun k _ ↦ tendsto_const_nhds.smul (hfj k)).mono_left
        hmono).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hY.filter_mono hmono] with
      Δt (hΔt : (0 : ℝ) < Δt) hst
    have hst' := (isStageSolutionNonauto_iff_forall.mp hst j).symm
    simp only [toButcherTableau_matrix, toButcherTableau_nodes] at hst'
    rw [hst', add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hΔt.ne', one_smul]
  have hfe : ∀ j : Fin s, Tendsto (fun Δt : ℝ ↦ Δt⁻¹ • (f (t₀ + Δt * T.nodes j) (Y Δt j) - f₀))
      (𝓝[>] 0) (𝓝 (T.nodes j • f₁)) := fun j ↦ by
    have hf1 : Tendsto (fun Δt : ℝ ↦ Δt⁻¹ * (t₀ + Δt * T.nodes j - t₀)) (𝓝[>] 0)
        (𝓝 (T.nodes j)) := tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : (0 : ℝ) < Δt)
      rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hΔt.ne', one_mul])
    have hr := tendsto_inv_smul_sub_of_hasFDerivAt (hf.differentiableAt one_ne_zero).hasFDerivAt
      (by simpa [Prod.smul_mk] using hf1.prodMk_nhds (hYd j) :
        Tendsto (fun Δt : ℝ ↦ Δt⁻¹ • ((t₀ + Δt * T.nodes j, Y Δt j) - (t₀, u₀)))
          (𝓝[>] 0) (𝓝 (T.nodes j • (1, f₀))))
    rwa [map_smul] at hr
  have hdt : ∀ k : Fin ℓ, Tendsto (fun Δt : ℝ ↦ T.mrrkDirection f t₀ Δt (Y Δt) k)
      (𝓝[>] 0) (𝓝 (α k • f₀)) := fun k ↦ by
    rw [show α k • f₀ = ∑ j : Fin s, T.weights k j • f₀ by rw [← sum_smul]]
    simp_rw [mrrkDirection_apply]
    exact (tendsto_finsetSum univ fun j _ ↦ tendsto_const_nhds.smul (hfj j)).mono_left hmono
  have hdd : Tendsto (fun Δt : ℝ ↦ Δt⁻¹ • (T.mrrkDirection f t₀ Δt (Y Δt) i - α i • f₀))
      (𝓝[>] 0) (𝓝 (β i • f₁)) := by
    rw [show β i • f₁ = ∑ j : Fin s, (T.weights i j * T.nodes j) • f₁ by rw [← sum_smul],
      show (fun Δt : ℝ ↦ Δt⁻¹ • (T.mrrkDirection f t₀ Δt (Y Δt) i - α i • f₀)) =
        fun Δt ↦ ∑ j : Fin s, T.weights i j • (Δt⁻¹ • (f (t₀ + Δt * T.nodes j) (Y Δt j) - f₀)) by
      ext Δt; rw [mrrkDirection_apply, show α i • f₀ = ∑ j : Fin s, T.weights i j • f₀ by
        rw [← sum_smul], ← sum_sub_distrib, smul_sum]
      exact sum_congr rfl fun j _ ↦ by rw [← smul_sub, smul_comm]]
    exact tendsto_finsetSum univ fun j _ ↦ by
      simpa [smul_smul] using (tendsto_const_nhds (x := T.weights i j)).smul (hfe j)
  have hut : Tendsto (fun Δt : ℝ ↦ Δt⁻¹ • ((T.toButcherTableau 0).stageOutNonauto f t₀ Δt u₀
      (Y Δt) - u₀)) (𝓝[>] 0) (𝓝 f₀) := by
    have hα0 : α 0 = 1 := by simpa [α, toButcherTableau_weights] using isOrderOne_iff.mp hord0
    refine (by simpa [hα0] using hdt 0 :
      Tendsto (fun Δt ↦ T.mrrkDirection f t₀ Δt (Y Δt) 0) (𝓝[>] 0) (𝓝 f₀)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : (0 : ℝ) < Δt)
    simp [stageOutNonauto_apply, mrrkDirection_apply, smul_smul, inv_mul_cancel₀ hΔt.ne']
  have hDG := tendsto_inv_smul_sub_of_hasFDerivAt
    (hG.fderiv_right_succ.differentiableAt one_ne_zero).hasFDerivAt hut
  have htA := ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := W)).continuous.tendsto
    (fderiv ℝ (fderiv ℝ G) u₀ f₀, α i • f₀)).comp (hDG.prodMk_nhds (hdt i))
  have htB := ((fderiv ℝ G u₀).continuous.tendsto (β i • f₁)).comp hdd
  rw [map_smul] at htA
  rw [map_smul, fderiv_invariant_comp_add_hessian hf hG hinv hD, smul_neg] at htB
  have hG0 : fderiv ℝ G u₀ f₀ = 0 := (hinv (t₀, u₀) (mem_of_mem_nhds hD)).2
  have hs := htA.add htB
  rw [show α i • fderiv ℝ (fderiv ℝ G) u₀ f₀ f₀ + -(β i • fderiv ℝ (fderiv ℝ G) u₀ f₀ f₀) =
      (α i - β i) • fderiv ℝ (fderiv ℝ G) u₀ f₀ f₀ by rw [sub_smul, sub_eq_add_neg]] at hs
  exact hs.congr fun Δt ↦ by
    simp only [Function.comp_apply, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
      Pi.sub_apply, map_smul, map_sub, hG0, smul_zero, sub_zero, smul_sub, sub_add_cancel]

/-- Column formula `B_{•, i} = (α_i - β_i) • D^2 G(u^n)(f_0, f_0)` (`body.tex:152, 172`). -/
theorem mrrkGradDir_coeff_matrix_eq {s m ℓ : ℕ} [NeZero ℓ] (T : EmbeddedButcherSet s ℓ)
    (hnode : T.IsNodeConsistent) (hord0 : (T.toButcherTableau 0).IsOrderOne)
    {G : Euc m → Euc ℓ} {f : ℝ → Euc m → Euc m} {D : Set (ℝ × Euc m)} {t₀ : ℝ} {u₀ : Euc m}
    {Y : ℝ → Fin s → Euc m} (hf : ContDiffAt ℝ 1 (Function.uncurry f) (t₀, u₀))
    (hG : ContDiffAt ℝ 2 G u₀) (hinv : IsConservedInvariantOn G f D) (hD : D ∈ 𝓝 (t₀, u₀))
    (hY : ∀ᶠ Δt in 𝓝[≥] 0, (T.toButcherTableau 0).IsStageSolutionNonauto f t₀ Δt u₀ (Y Δt))
    (hYt : Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ ↦ u₀))) {B : Matrix (Fin ℓ) (Fin ℓ) ℝ} {δ₀ C_B : ℝ}
    (hδ₀ : 0 < δ₀) (hB : ∀ Δt ∈ Set.Ico 0 δ₀, ‖(fderiv ℝ G
      ((T.toButcherTableau 0).stageOutNonauto f t₀ Δt u₀ (Y Δt))).comp
      (mrrkDirOp (T.mrrkDirection f t₀ Δt (Y Δt))) -
      Δt • B.toEuclideanLin.toContinuousLinearMap‖ ≤ C_B * |Δt| ^ 2) :
    ∀ r i : Fin ℓ, B r i =
      ((∑ j : Fin s, T.weights i j) - ∑ j : Fin s, T.weights i j * T.nodes j) *
        (fderiv ℝ (fderiv ℝ G) u₀ (f t₀ u₀) (f t₀ u₀)) r := fun r i ↦ by
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have h1 := ((PiLp.continuous_apply 2 (fun _ : Fin ℓ ↦ ℝ) r).tendsto _).comp
    (tendsto_inv_smul_fderiv_mrrkDirection T hnode hord0 hf hG hinv hD hY hYt i)
  have h2 : Tendsto (fun Δt : ℝ ↦ (Δt⁻¹ • fderiv ℝ G ((T.toButcherTableau 0).stageOutNonauto
      f t₀ Δt u₀ (Y Δt)) (T.mrrkDirection f t₀ Δt (Y Δt) i)) r) (𝓝[>] 0) (𝓝 (B r i)) :=
    tendsto_of_smul_sub_sq (C := C_B) <| by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ₀)] with
        Δt (hpos : (0 : ℝ) < Δt) (hlt : Δt < δ₀)
      have hΔt : Δt ≠ 0 := hpos.ne'
      let e_i : Euc ℓ := EuclideanSpace.single i (1 : ℝ)
      let st Δt := (T.toButcherTableau 0).stageOutNonauto f t₀ Δt u₀ (Y Δt)
      have hde : mrrkDirOp (T.mrrkDirection f t₀ Δt (Y Δt)) e_i =
          T.mrrkDirection f t₀ Δt (Y Δt) i := by simp [mrrkDirOp_apply, e_i]
      have hBe : (B.toEuclideanLin.toContinuousLinearMap e_i) r = B r i := by
        change mulVec B (WithLp.ofLp e_i) r = B r i; simp [mulVec, dotProduct, e_i]
      rw [Real.norm_eq_abs, smul_eq_mul, show Δt * ((Δt⁻¹ • fderiv ℝ G (st Δt)
          (T.mrrkDirection f t₀ Δt (Y Δt) i)) r - B r i) = (((fderiv ℝ G (st Δt)).comp
          (mrrkDirOp (T.mrrkDirection f t₀ Δt (Y Δt))) -
          Δt • B.toEuclideanLin.toContinuousLinearMap) e_i) r by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_sub,
          ContinuousLinearMap.comp_apply, FunLike.coe_smul, WithLp.ofLp_sub, Pi.sub_apply, hBe,
          mul_sub, ← mul_assoc, mul_inv_cancel₀ hΔt, one_mul, hde], ← Real.norm_eq_abs]
      refine (PiLp.norm_apply_le _ r).trans <| (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [show ‖e_i‖ = 1 by simp [e_i, PiLp.norm_single], mul_one]
      exact hB Δt ⟨hpos.le, hlt⟩
  exact tendsto_nhds_unique h2 h1

/-- Universal rank-1 obstruction for `ℓ ≥ 2` (`body.tex:152, 172`): `B.det = 0`. -/
theorem mrrkGradDir_det_eq_zero_of_two_le {s m ℓ : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ)
    (T : EmbeddedButcherSet s ℓ) (hnode : T.IsNodeConsistent)
    (hord0 : (T.toButcherTableau 0).IsOrderOne) {G : Euc m → Euc ℓ} {f : ℝ → Euc m → Euc m}
    {D : Set (ℝ × Euc m)} {t₀ : ℝ} {u₀ : Euc m} {Y : ℝ → Fin s → Euc m}
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (t₀, u₀)) (hG : ContDiffAt ℝ 2 G u₀)
    (hinv : IsConservedInvariantOn G f D) (hD : D ∈ 𝓝 (t₀, u₀))
    (hY : ∀ᶠ Δt in 𝓝[≥] 0, (T.toButcherTableau 0).IsStageSolutionNonauto f t₀ Δt u₀ (Y Δt))
    (hYt : Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ ↦ u₀))) {B : Matrix (Fin ℓ) (Fin ℓ) ℝ} {δ₀ C_B : ℝ}
    (hδ₀ : 0 < δ₀) (hB : ∀ Δt ∈ Set.Ico 0 δ₀, ‖(fderiv ℝ G
      ((T.toButcherTableau 0).stageOutNonauto f t₀ Δt u₀ (Y Δt))).comp
      (mrrkDirOp (T.mrrkDirection f t₀ Δt (Y Δt))) -
      Δt • B.toEuclideanLin.toContinuousLinearMap‖ ≤ C_B * |Δt| ^ 2) : B.det = 0 := by
  have hcol := mrrkGradDir_coeff_matrix_eq T hnode hord0 hf hG hinv hD hY hYt hδ₀ hB
  have _ : Nontrivial (Fin ℓ) := Fin.nontrivial_iff_two_le.mpr hℓ
  rw [show B = vecMulVec (fun r ↦ (fderiv ℝ (fderiv ℝ G) u₀ (f t₀ u₀) (f t₀ u₀)) r)
      (fun i ↦ (∑ j : Fin s, T.weights i j) - ∑ j : Fin s, T.weights i j * T.nodes j) by
    ext r i; simp [vecMulVec_apply, hcol r i, mul_comm]]
  exact det_vecMulVec _ _

/-- For `ℓ = 1`, `B.det = (α_0 - β_0) * D^2 G_0(u^n)(f_0, f_0)` is a unit when nonzero. -/
theorem mrrkGradDir_finOne_det_ne_zero {s m : ℕ} (T : EmbeddedButcherSet s 1)
    (hnode : T.IsNodeConsistent) (hord0 : (T.toButcherTableau 0).IsOrderOne)
    {G : Euc m → Euc 1} {f : ℝ → Euc m → Euc m} {D : Set (ℝ × Euc m)} {t₀ : ℝ} {u₀ : Euc m}
    {Y : ℝ → Fin s → Euc m} (hf : ContDiffAt ℝ 1 (Function.uncurry f) (t₀, u₀))
    (hG : ContDiffAt ℝ 2 G u₀) (hinv : IsConservedInvariantOn G f D) (hD : D ∈ 𝓝 (t₀, u₀))
    (hY : ∀ᶠ Δt in 𝓝[≥] 0, (T.toButcherTableau 0).IsStageSolutionNonauto f t₀ Δt u₀ (Y Δt))
    (hYt : Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ ↦ u₀))) {B : Matrix (Fin 1) (Fin 1) ℝ} {δ₀ C_B : ℝ}
    (hδ₀ : 0 < δ₀) (hB : ∀ Δt ∈ Set.Ico 0 δ₀, ‖(fderiv ℝ G
      ((T.toButcherTableau 0).stageOutNonauto f t₀ Δt u₀ (Y Δt))).comp
      (mrrkDirOp (T.mrrkDirection f t₀ Δt (Y Δt))) -
      Δt • B.toEuclideanLin.toContinuousLinearMap‖ ≤ C_B * |Δt| ^ 2)
    (hαβ : (∑ j : Fin s, T.weights 0 j) ≠ ∑ j : Fin s, T.weights 0 j * T.nodes j)
    (hhess : (fderiv ℝ (fderiv ℝ G) u₀ (f t₀ u₀) (f t₀ u₀)) 0 ≠ 0) : IsUnit B.det := by
  rw [det_fin_one, mrrkGradDir_coeff_matrix_eq T hnode hord0 hf hG hinv hD hY hYt hδ₀ hB]
  exact (mul_ne_zero (sub_ne_zero.mpr hαβ) hhess).isUnit

private noncomputable def eucProj (m : ℕ) (a : Fin m) : Euc m →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin m ↦ ℝ) a

private lemma hasFDerivAt_quadPair {m : ℕ} (a b : Fin m) (u : Euc m) :
    HasFDerivAt (fun x : Euc m ↦ (1 / 2 : ℝ) * (x a ^ 2 + x b ^ 2))
      (u a • eucProj m a + u b • eucProj m b) u := by
  have hsq : ∀ c : Fin m, HasFDerivAt (fun x : Euc m ↦ x c ^ 2) ((2 * u c) • eucProj m c) u :=
    fun c ↦ by simpa [eucProj, PiLp.proj_apply] using (eucProj m c).hasFDerivAt (x := u) |>.pow 2
  have hc := ((hsq a).add (hsq b)).const_mul (1 / 2 : ℝ)
  rwa [show (1 / 2 : ℝ) • ((2 * u a) • eucProj m a + (2 * u b) • eucProj m b) =
      u a • eucProj m a + u b • eucProj m b by ext v; simp [eucProj, PiLp.proj_apply]; ring] at hc

private lemma contDiff_quadPair {m : ℕ} (a b : Fin m) :
    ContDiff ℝ ⊤ (fun x : Euc m ↦ (1 / 2 : ℝ) * (x a ^ 2 + x b ^ 2)) :=
  contDiff_const.mul (((eucProj m a).contDiff.pow 2).add ((eucProj m b).contDiff.pow 2))

private lemma hasDerivAt_osc_pair {t ω : ℝ} :
    HasDerivAt (fun s ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t ∧
    HasDerivAt (fun s ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
  have hω : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  exact ⟨by simpa [Function.comp_def, mul_comm (-Real.sin (ω * t)) ω, mul_neg] using
      (Real.hasDerivAt_cos (ω * t)).comp t hω,
    by simpa [Function.comp_def, mul_comm (Real.cos (ω * t)) ω] using
      (Real.hasDerivAt_sin (ω * t)).comp t hω⟩

private lemma hasDerivAt_euc_of_coords {m : ℕ} {g g' : ℝ → Fin m → ℝ} {t : ℝ}
    (h : ∀ i : Fin m, HasDerivAt (fun s ↦ g s i) (g' t i) t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 (g s)) (WithLp.toLp 2 (g' t)) t := by
  have hpi : HasFDerivAt g (ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g' t i)) t :=
    hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt
  rw [show (ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g' t i)) =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g' t) by ext i; simp] at hpi
  exact ((EuclideanSpace.equiv (Fin m) ℝ).symm : (Fin m → ℝ) →L[ℝ]
    Euc m).hasFDerivAt.comp_hasDerivAt t (by simpa using hpi.hasDerivAt)

/-- Exact RK4 stage values and harmonic-oscillator remainder estimates on coordinate pair
`(a, b)`. -/
lemma rk4_osc_estimates {m : ℕ} {f : ℝ → Euc m → Euc m} {u₀ : Euc m} {a b : Fin m}
    (ω C : ℝ) (h0a : u₀ a = 1) (h0b : u₀ b = 0) (hfa : ∀ t x, f t x a = -ω * x b)
    (hfb : ∀ t x, f t x b = ω * x a) (hω0 : 0 ≤ ω) (hω2 : ω ≤ 2)
    (hC : ω ^ 4 / 24 + ω ^ 6 / 72 + ω ^ 8 / 576 ≤ C) (Δt : ℝ) :
    let Y := rk4Tableau.explicitStagesNonauto f 0 Δt u₀
    let d₀a := (∑ j : Fin 4, rk4Tableau.weights j • f (0 + Δt * rk4Tableau.nodes j) (Y j)) a
    let d₀b := (∑ j : Fin 4, rk4Tableau.weights j • f (0 + Δt * rk4Tableau.nodes j) (Y j)) b
    let x := rk4Tableau.explicitStepNonauto f 0 Δt u₀ a
    let y := rk4Tableau.explicitStepNonauto f 0 Δt u₀ b
    (Y 2 a = 1 - (ω * Δt) ^ 2 / 4 ∧ Y 2 b = ω * Δt / 2) ∧
    (Y 3 a = 1 - (ω * Δt) ^ 2 / 2 ∧ Y 3 b = ω * Δt - (ω * Δt) ^ 3 / 4) ∧
    x = 1 - (ω * Δt) ^ 2 / 2 + (ω * Δt) ^ 4 / 24 ∧ y = ω * Δt - (ω * Δt) ^ 3 / 6 ∧
    (|Δt| < 1 → |(1 / 2 : ℝ) * (x ^ 2 + y ^ 2) - 1 / 2| ≤ 1 * |Δt| ^ 5 ∧
      |d₀a| + |d₀b| ≤ ω ^ 2 / 2 + ω ^ 4 / 24 + ω + ω ^ 3 / 6 ∧
      |x * d₀a + y * d₀b - Δt * (ω ^ 2 / 2)| ≤ C * |Δt| ^ 2) := by
  intro Y d₀a d₀b x y
  have h0a' : Y 0 a = 1 := by simp [Y, h0a]
  have h0b' : Y 0 b = 0 := by simp [Y, h0b]
  have stg : ∀ k : Fin 4, Y k = u₀ + Δt • ∑ j : Fin 4,
      (if j.1 < k.1 then rk4Tableau.matrix k j • f (0 + Δt * rk4Tableau.nodes j) (Y j) else 0) :=
    rk4Tableau.explicitStagesNonauto_apply f 0 Δt u₀
  have h1a : Y 1 a = 1 := by
    have h := congrArg (· a) (stg 1); rw [Fin.sum_univ_four] at h
    simp [h, h0a, h0b', hfa, rk4Tableau_matrix_one_zero]
  have h1b : Y 1 b = ω * Δt / 2 := by
    have h := congrArg (· b) (stg 1); rw [Fin.sum_univ_four] at h
    simp [h, h0b, h0a', hfb, rk4Tableau_matrix_one_zero]; ring
  have h2a : Y 2 a = 1 - (ω * Δt) ^ 2 / 4 := by
    have h := congrArg (· a) (stg 2); rw [Fin.sum_univ_four] at h
    simp [h, h0a, h1b, hfa, rk4Tableau_matrix_two_zero, rk4Tableau_matrix_two_one]; ring
  have h2b : Y 2 b = ω * Δt / 2 := by
    have h := congrArg (· b) (stg 2); rw [Fin.sum_univ_four] at h
    simp [h, h0b, h1a, hfb, rk4Tableau_matrix_two_zero, rk4Tableau_matrix_two_one]; ring
  have h3a : Y 3 a = 1 - (ω * Δt) ^ 2 / 2 := by
    have h := congrArg (· a) (stg 3); rw [Fin.sum_univ_four] at h
    simp [h, h0a, h2b, hfa, rk4Tableau_matrix_three_zero, rk4Tableau_matrix_three_one,
      rk4Tableau_matrix_three_two]; ring
  have h3b : Y 3 b = ω * Δt - (ω * Δt) ^ 3 / 4 := by
    have h := congrArg (· b) (stg 3); rw [Fin.sum_univ_four] at h
    simp [h, h0b, h2a, hfb, rk4Tableau_matrix_three_zero, rk4Tableau_matrix_three_one,
      rk4Tableau_matrix_three_two]; ring
  have hda : d₀a = -(ω ^ 2 * Δt) / 2 + ω ^ 4 * Δt ^ 3 / 24 := by
    dsimp only [d₀a]; rw [Fin.sum_univ_four]; simp [h0b', h1b, h2b, h3b, hfa,
      rk4Tableau_weights_zero, rk4Tableau_weights_one, rk4Tableau_weights_two,
      rk4Tableau_weights_three]; ring
  have hdb : d₀b = ω - ω ^ 3 * Δt ^ 2 / 6 := by
    dsimp only [d₀b]; rw [Fin.sum_univ_four]; simp [h0a', h1a, h2a, h3a, hfb,
      rk4Tableau_weights_zero, rk4Tableau_weights_one, rk4Tableau_weights_two,
      rk4Tableau_weights_three]; ring
  have hx : x = 1 - (ω * Δt) ^ 2 / 2 + (ω * Δt) ^ 4 / 24 := by
    simp only [x, explicitStepNonauto_apply, stageOutNonauto_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change u₀ a + Δt * d₀a = _; rw [h0a, hda]; ring
  have hy : y = ω * Δt - (ω * Δt) ^ 3 / 6 := by
    simp only [y, explicitStepNonauto_apply, stageOutNonauto_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change u₀ b + Δt * d₀b = _; rw [h0b, hdb]; ring
  refine ⟨⟨h2a, h2b⟩, ⟨h3a, h3b⟩, hx, hy, fun hΔt ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [show (1 / 2 : ℝ) * (x ^ 2 + y ^ 2) - 1 / 2 =
        (-(ω ^ 6 / 144)) * Δt ^ 6 + (ω ^ 8 / 1152) * Δt ^ 8 + 0 * Δt ^ 5 by rw [hx, hy]; ring]
    have h6 : |ω| ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (abs_nonneg ω) (by rwa [abs_of_nonneg hω0]) 6
    have h8 : |ω| ^ 8 ≤ 2 ^ 8 := pow_le_pow_left₀ (abs_nonneg ω) (by rwa [abs_of_nonneg hω0]) 8
    exact abs_three_le_of _ _ 0 1 6 8 5 5 hΔt (by omega) (by omega) (by omega)
      (by simp only [abs_neg, abs_div, abs_pow, abs_zero, add_zero, Nat.abs_ofNat]; linarith)
  · have ha1 : |d₀a| ≤ ω ^ 2 / 2 + ω ^ 4 / 24 := by
      rw [show d₀a = (-(ω ^ 2 / 2)) * Δt ^ 1 + (ω ^ 4 / 24) * Δt ^ 3 + 0 * Δt ^ 0 by rw [hda]; ring]
      exact (abs_three_le_of _ _ 0 (ω ^ 2 / 2 + ω ^ 4 / 24) 1 3 0 0 hΔt (by omega) (by omega)
        (by omega) (by simp only [abs_neg, abs_div, abs_pow, abs_zero, add_zero, Nat.abs_ofNat,
          abs_of_nonneg hω0]; linarith)).trans_eq (by ring)
    have hb1 : |d₀b| ≤ ω + ω ^ 3 / 6 := by
      rw [show d₀b = ω * Δt ^ 0 + (-(ω ^ 3 / 6)) * Δt ^ 2 + 0 * Δt ^ 0 by rw [hdb]; ring]
      exact (abs_three_le_of _ _ 0 (ω + ω ^ 3 / 6) 0 2 0 0 hΔt (by omega) (by omega) (by omega)
        (by simp only [abs_neg, abs_div, abs_pow, abs_zero, add_zero, Nat.abs_ofNat,
          abs_of_nonneg hω0]; linarith)).trans_eq (by ring)
    linarith
  · rw [show x * d₀a + y * d₀b - Δt * (ω ^ 2 / 2) =
        (-(ω ^ 4 / 24)) * Δt ^ 3 + (-(ω ^ 6 / 72)) * Δt ^ 5 + (ω ^ 8 / 576) * Δt ^ 7 by
      rw [hx, hy, hda, hdb]; ring]
    exact abs_three_le_of _ _ _ C 3 5 7 2 hΔt (by omega) (by omega) (by omega)
      (by simp only [abs_neg, abs_div, abs_pow, Nat.abs_ofNat, abs_of_nonneg hω0]; exact hC)

/-- Planar harmonic oscillator RHS `f(t, (x, y)) = (-y, x)`. -/
def planarOscillatorField (_t : ℝ) (u : Euc 2) : Euc 2 := WithLp.toLp 2 ![-u 1, u 0]

/-- Planar harmonic oscillator invariant `G(x, y) = (1/2)(x^2 + y^2)` in `ℝ¹`. -/
noncomputable def planarOscillatorInv (u : Euc 2) : Euc 1 :=
  WithLp.toLp 2 ![(1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2)]

/-- Embedded single-method tableau wrapping `rk4Tableau` (`ℓ = 1`). -/
noncomputable def planarOscillatorTableau : EmbeddedButcherSet 4 1 :=
  ⟨rk4Tableau.matrix, fun _ ↦ rk4Tableau.weights, rk4Tableau.nodes⟩

/-- Two-frequency harmonic oscillator RHS `f(t, (x₁, y₁, x₂, y₂)) = (-y₁, x₁, -2 y₂, 2 x₂)`. -/
def twoFreqOscillatorField (_t : ℝ) (u : Euc 4) : Euc 4 :=
  WithLp.toLp 2 ![-u 1, u 0, -2 * u 3, 2 * u 2]

/-- Two-frequency oscillator invariants `((1/2)(x₁^2 + y₁^2), (1/2)(x₂^2 + y₂^2))`. -/
noncomputable def twoFreqOscillatorInv (u : Euc 4) : Euc 2 :=
  WithLp.toLp 2 ![(1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2), (1 / 2 : ℝ) * (u 2 ^ 2 + u 3 ^ 2)]

/-- Two-frequency MRRK directions: `rk4Tableau` increment `d₀` and stage-difference
`d₁(Δt) = (f(Y₀) - 2 f(Y₂) + f(Y₃)) / Δt^2`. -/
noncomputable def twoFreqOscillatorDir (u₀ : Euc 4) (Δt : ℝ) : Fin 2 → Euc 4 :=
  let Y := rk4Tableau.explicitStagesNonauto twoFreqOscillatorField 0 Δt u₀
  ![∑ j : Fin 4, rk4Tableau.weights j •
      twoFreqOscillatorField (0 + Δt * rk4Tableau.nodes j) (Y j),
    (Δt ^ 2)⁻¹ • (twoFreqOscillatorField 0 (Y 0) - 2 • twoFreqOscillatorField 0 (Y 2) +
      twoFreqOscillatorField 0 (Y 3))]

/-- Joint `ℓ = 1` witness: planar harmonic oscillator with `rk4Tableau` (`B₁ = !![1/2]`). -/
theorem planarOscillator_joint_witness :
    let u₀ : Euc 2 := WithLp.toLp 2 ![1, 0]
    let u : ℝ → Euc 2 := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t]
    let uNext : ℝ → Euc 2 := fun Δt ↦ rk4Tableau.explicitStepNonauto planarOscillatorField 0 Δt u₀
    let d : ℝ → Fin 1 → Euc 2 := fun Δt ↦
      planarOscillatorTableau.mrrkDirection planarOscillatorField 0 Δt
        (rk4Tableau.explicitStagesNonauto planarOscillatorField 0 Δt u₀)
    let B₁ : Matrix (Fin 1) (Fin 1) ℝ := !![(1 / 2 : ℝ)]
    IsODEIVP planarOscillatorField 0 u₀ u Set.univ ∧
    IsConservedInvariantOn planarOscillatorInv planarOscillatorField Set.univ ∧
    ((fun Δt : ℝ ↦ planarOscillatorInv (uNext Δt) - planarOscillatorInv u₀) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ 5) ∧ IsUnit B₁.det ∧
    ∃ r > 0, ∃ δ > 0, ∃ γ : ℝ → Euc 1, r < 1 ∧ γ 0 = 0 ∧
      ∀ Δt ∈ Set.Ioo (-δ) δ \ {0}, γ Δt ∈ closedBall (0 : Euc 1) r ∧
        HasMRRKConservation planarOscillatorInv (uNext Δt) Δt (d Δt) u₀ (WithLp.ofLp (γ Δt)) ∧
        ‖γ Δt‖ ≤ 2 * ‖B₁⁻¹.toEuclideanLin.toContinuousLinearMap‖ * (1 : ℝ) * |Δt| ^ 3 := by
  intro u₀ u uNext d B₁
  have hfd : ∀ x : Euc 2, HasFDerivAt planarOscillatorInv (((EuclideanSpace.equiv (Fin 1)
      ℝ).symm : (Fin 1 → ℝ) →L[ℝ] Euc 1).comp (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        x 0 • eucProj 2 0 + x 1 • eucProj 2 1)) x := fun x ↦
    ((EuclideanSpace.equiv (Fin 1) ℝ).symm : (Fin 1 → ℝ) →L[ℝ] Euc 1).hasFDerivAt.comp x <|
      hasFDerivAt_pi.mpr fun i ↦ by fin_cases i; exact hasFDerivAt_quadPair 0 1 x
  have hblk := fun Δt ↦ rk4_osc_estimates (f := planarOscillatorField) (u₀ := u₀) (a := 0)
    (b := 1) 1 1 (by simp [u₀]) (by simp [u₀]) (fun _ x ↦ by simp [planarOscillatorField])
    (fun _ x ↦ by simp [planarOscillatorField]) zero_le_one (by norm_num) (by norm_num) Δt
  have hu0 : u 0 = u₀ := by ext i; fin_cases i <;> simp [u, u₀]
  have hode : ∀ t : ℝ, HasDerivAt u (planarOscillatorField t (u t)) t := fun t ↦ by
    convert hasDerivAt_euc_of_coords (g := fun s ↦ ![Real.cos s, Real.sin s])
      (g' := fun s ↦ ![-Real.sin s, Real.cos s]) (t := t) fun i ↦ by
        fin_cases i; · simpa using hasDerivAt_osc_pair (t := t) (ω := 1) |>.1
        · simpa using hasDerivAt_osc_pair (t := t) (ω := 1) |>.2 using 1
    ext i; fin_cases i <;> simp [u, planarOscillatorField]
  have hinv_c : IsConservedInvariantOn planarOscillatorInv planarOscillatorField Set.univ :=
    fun p _ ↦ ⟨(hfd p.2).differentiableAt, by
      rw [(hfd p.2).fderiv]; ext i; fin_cases i
      simp [eucProj, PiLp.proj_apply, planarOscillatorField]; ring⟩
  have hf_cd : ContDiffAt ℝ 4 (Function.uncurry planarOscillatorField) (0, u 0) := by
    rw [show Function.uncurry planarOscillatorField = ((EuclideanSpace.equiv (Fin 2)
        ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i : Fin 2 ↦
          if i = 0 then -eucProj 2 1 else eucProj 2 0)).comp
          (ContinuousLinearMap.snd ℝ ℝ (Euc 2)) by
      ext ⟨t, x⟩ i; fin_cases i <;> simp [eucProj, PiLp.proj_apply, planarOscillatorField]]
    exact (ContinuousLinearMap.contDiff _).contDiffAt
  have hG_cd : ContDiff ℝ ⊤ planarOscillatorInv := ((EuclideanSpace.equiv (Fin 1) ℝ).symm :
    (Fin 1 → ℝ) →L[ℝ] Euc 1).contDiff.comp (contDiff_pi.mpr fun i ↦ by
      fin_cases i; exact contDiff_quadPair 0 1)
  have hB1_u : IsUnit B₁.det := by simp [B₁]
  rcases existsUnique_mrrk_conservation_of_isUnit_det (G := planarOscillatorInv) (uNext := uNext)
      (d := d) (u₀ := u₀) (p := 4) (δ₀ := 1) (C_inv := 1) (M_D := 3) (C_B := 1) (by norm_num)
      zero_lt_one (hG_cd.contDiffAt.of_le (by simp))
      (fun Δt hΔt ↦ by
        refine (norm_euc_le_sum_abs _).trans ?_; rw [Fin.sum_univ_one]
        have ⟨_, _, _, _, h5⟩ := hblk Δt
        simpa [planarOscillatorInv, u₀] using (h5 hΔt).1)
      (fun Δt hΔt ↦ by
        refine (norm_mrrkDirOp_le (d Δt)).trans ?_; rw [Fin.sum_univ_one]
        refine (norm_euc_le_sum_abs _).trans ?_; rw [Fin.sum_univ_two]
        have ⟨_, _, _, _, h5⟩ := hblk Δt; have h := (h5 hΔt).2.1
        change |d Δt 0 0| + |d Δt 0 1| ≤ 3
        norm_num [d, mrrkDirection_apply, planarOscillatorTableau] at h ⊢; linarith)
      (by
        rw [show uNext = fun Δt ↦ WithLp.toLp 2 ![1 - Δt ^ 2 / 2 + Δt ^ 4 / 24, Δt - Δt ^ 3 / 6]
          from funext fun Δt ↦ by
            have ⟨_, _, hx, hy, _⟩ := hblk Δt
            ext i; fin_cases i <;> [simpa using hx; simpa using hy]]
        refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.tendsto ![1, 0]).comp
          (tendsto_pi_nhds.mpr fun i ↦ ?_); fin_cases i <;>
          [simpa using (by fun_prop : Continuous fun Δt : ℝ ↦
            1 - Δt ^ 2 / 2 + Δt ^ 4 / 24).tendsto 0;
           simpa using (by fun_prop : Continuous fun Δt : ℝ ↦ Δt - Δt ^ 3 / 6).tendsto 0])
      B₁ hB1_u
      (fun Δt hΔt r j ↦ by
        obtain rfl : r = 0 := Subsingleton.elim _ _; obtain rfl : j = 0 := Subsingleton.elim _ _
        have ⟨_, _, _, _, h5⟩ := hblk Δt
        rw [mrrkGradDirMatrix_apply, (hfd _).fderiv]
        change |uNext Δt 0 * d Δt 0 0 + uNext Δt 1 * d Δt 0 1 - Δt * (1 / 2)| ≤ _
        simpa [d, mrrkDirection_apply, planarOscillatorTableau] using (h5 hΔt).2.2)
      with ⟨r, hr, δ, hδ, γ, hr1, hγ0, hbr⟩
  have hbigO : (fun Δt : ℝ ↦ planarOscillatorInv (uNext Δt) - planarOscillatorInv u₀) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ 5 := by
    simpa [hu0] using explicitStepNonauto_invariant_defect_bigO rk4Tableau_hasOrder_four
      rk4Tableau_isExplicit hf_cd (hG_cd.contDiffAt.of_le (by simp)) hinv_c
      (Eventually.of_forall fun _ ↦ Set.mem_univ _) (Eventually.of_forall hode)
  exact ⟨⟨hu0, fun t _ ↦ hode t⟩, hinv_c, hbigO, hB1_u, r, hr, δ, hδ, γ, hr1, hγ0,
    fun Δt hΔt ↦ let ⟨hm, _, hc, _, hn⟩ := hbr Δt hΔt; ⟨hm, hc, by simpa using hn⟩⟩

/-- Joint `ℓ = 2` witness: two-frequency oscillator with `rk4Tableau` and stage-difference
direction `twoFreqOscillatorDir` (`B₂ = !![1/2, 1/4; 2, 4]`, `det B₂ = 3/2 ≠ 0`). -/
theorem twoFreqOscillator_joint_witness :
    let u₀ : Euc 4 := WithLp.toLp 2 ![1, 0, 1, 0]
    let u : ℝ → Euc 4 := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t, Real.cos (2 * t),
      Real.sin (2 * t)]
    let uNext : ℝ → Euc 4 :=
      fun Δt ↦ rk4Tableau.explicitStepNonauto twoFreqOscillatorField 0 Δt u₀
    let d : ℝ → Fin 2 → Euc 4 := twoFreqOscillatorDir u₀
    let B₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 4; 2, 4]
    IsODEIVP twoFreqOscillatorField 0 u₀ u Set.univ ∧
    IsConservedInvariantOn twoFreqOscillatorInv twoFreqOscillatorField Set.univ ∧
    ((fun Δt : ℝ ↦ twoFreqOscillatorInv (uNext Δt) - twoFreqOscillatorInv u₀) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ 5) ∧ B₂.det = 3 / 2 ∧ IsUnit B₂.det ∧
    ∃ r > 0, ∃ δ > 0, ∃ γ : ℝ → Euc 2, r < 1 ∧ γ 0 = 0 ∧
      ∀ Δt ∈ Set.Ioo (-δ) δ \ {0}, γ Δt ∈ closedBall (0 : Euc 2) r ∧
        HasMRRKConservation twoFreqOscillatorInv (uNext Δt) Δt (d Δt) u₀ (WithLp.ofLp (γ Δt)) ∧
        ‖γ Δt‖ ≤ 2 * ‖B₂⁻¹.toEuclideanLin.toContinuousLinearMap‖ * (16 : ℝ) * |Δt| ^ 3 := by
  intro u₀ u uNext d B₂
  have hfd : ∀ x : Euc 4, HasFDerivAt twoFreqOscillatorInv (((EuclideanSpace.equiv (Fin 2)
      ℝ).symm : (Fin 2 → ℝ) →L[ℝ] Euc 2).comp (ContinuousLinearMap.pi fun r : Fin 2 ↦
        if r = 0 then x 0 • eucProj 4 0 + x 1 • eucProj 4 1
        else x 2 • eucProj 4 2 + x 3 • eucProj 4 3)) x := fun x ↦
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] Euc 2).hasFDerivAt.comp x <|
      hasFDerivAt_pi.mpr fun r ↦ by
        fin_cases r; · simpa using hasFDerivAt_quadPair 0 1 x
        · simpa using hasFDerivAt_quadPair 2 3 x
  have hb1 := fun Δt ↦ rk4_osc_estimates (f := twoFreqOscillatorField) (u₀ := u₀) (a := 0)
    (b := 1) 1 16 (by simp [u₀]) (by simp [u₀]) (fun _ x ↦ by simp [twoFreqOscillatorField])
    (fun _ x ↦ by simp [twoFreqOscillatorField]) zero_le_one (by norm_num) (by norm_num) Δt
  have hb2 := fun Δt ↦ rk4_osc_estimates (f := twoFreqOscillatorField) (u₀ := u₀) (a := 2)
    (b := 3) 2 16 (by simp [u₀]) (by simp [u₀]) (fun _ x ↦ by simp [twoFreqOscillatorField])
    (fun _ x ↦ by simp [twoFreqOscillatorField]) (by norm_num) le_rfl (by norm_num) Δt
  have hd1 : ∀ Δt : ℝ, d Δt 1 0 = Δt / 4 ∧ d Δt 1 1 = 0 ∧ d Δt 1 2 = 4 * Δt ∧ d Δt 1 3 = 0 :=
    fun Δt ↦ by
      have ⟨h12, h13, _, _, _⟩ := hb1 Δt; have ⟨h22, h23, _, _, _⟩ := hb2 Δt
      by_cases h0 : Δt = 0
      · subst h0; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [d, twoFreqOscillatorDir]
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp [d, twoFreqOscillatorDir, twoFreqOscillatorField,
          u₀, h12.1, h12.2, h13.1, h13.2, h22.1, h22.2, h23.1, h23.2]; field_simp; ring)
  have hu0 : u 0 = u₀ := by ext i; fin_cases i <;> simp [u, u₀]
  have hode : ∀ t : ℝ, HasDerivAt u (twoFreqOscillatorField t (u t)) t := fun t ↦ by
    convert hasDerivAt_euc_of_coords
      (g := fun s ↦ ![Real.cos s, Real.sin s, Real.cos (2 * s), Real.sin (2 * s)])
      (g' := fun s ↦ ![-Real.sin s, Real.cos s, -2 * Real.sin (2 * s), 2 * Real.cos (2 * s)])
      (t := t) fun i ↦ by
        fin_cases i
        · simpa using (hasDerivAt_osc_pair (t := t) (ω := 1)).1
        · simpa using (hasDerivAt_osc_pair (t := t) (ω := 1)).2
        · simpa using (hasDerivAt_osc_pair (t := t) (ω := 2)).1
        · simpa using (hasDerivAt_osc_pair (t := t) (ω := 2)).2 using 1
    ext i; fin_cases i <;> simp [u, twoFreqOscillatorField]
  have hinv_c : IsConservedInvariantOn twoFreqOscillatorInv twoFreqOscillatorField Set.univ :=
    fun p _ ↦ ⟨(hfd p.2).differentiableAt, by
      rw [(hfd p.2).fderiv]; ext i; fin_cases i <;>
        simp [eucProj, PiLp.proj_apply, twoFreqOscillatorField] <;> ring⟩
  have hf_cd : ContDiffAt ℝ 4 (Function.uncurry twoFreqOscillatorField) (0, u 0) := by
    rw [show Function.uncurry twoFreqOscillatorField = ((EuclideanSpace.equiv (Fin 4)
        ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i : Fin 4 ↦ match i.1 with
          | 0 => -eucProj 4 1 | 1 => eucProj 4 0
          | 2 => (-2 : ℝ) • eucProj 4 3 | _ => (2 : ℝ) • eucProj 4 2)).comp
          (ContinuousLinearMap.snd ℝ ℝ (Euc 4)) by
      ext ⟨t, x⟩ i; fin_cases i <;> simp [eucProj, PiLp.proj_apply, twoFreqOscillatorField]]
    exact (ContinuousLinearMap.contDiff _).contDiffAt
  have hG_cd : ContDiff ℝ ⊤ twoFreqOscillatorInv := ((EuclideanSpace.equiv (Fin 2) ℝ).symm :
    (Fin 2 → ℝ) →L[ℝ] Euc 2).contDiff.comp (contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact contDiff_quadPair 0 1
      · exact contDiff_quadPair 2 3)
  have hB2_det : B₂.det = 3 / 2 := by rw [det_fin_two_of]; norm_num
  have hB2_u : IsUnit B₂.det := by rw [hB2_det]; exact (by norm_num : (3 / 2 : ℝ) ≠ 0).isUnit
  rcases existsUnique_mrrk_conservation_of_isUnit_det (G := twoFreqOscillatorInv) (uNext := uNext)
      (d := d) (u₀ := u₀) (p := 4) (δ₀ := 1) (C_inv := 16) (M_D := 20) (C_B := 16)
      (by norm_num) zero_lt_one (hG_cd.contDiffAt.of_le (by simp))
      (fun Δt hΔt ↦ by
        refine (norm_euc_le_sum_abs _).trans ?_; rw [Fin.sum_univ_two]
        have ⟨_, _, _, _, h51⟩ := hb1 Δt; have ⟨_, _, _, _, h52⟩ := hb2 Δt
        have h0' := (h51 hΔt).1; have h1' := (h52 hΔt).1
        change |(twoFreqOscillatorInv (uNext Δt) - twoFreqOscillatorInv u₀) 0| +
          |(twoFreqOscillatorInv (uNext Δt) - twoFreqOscillatorInv u₀) 1| ≤ 16 * |Δt| ^ 5
        simp only [twoFreqOscillatorInv, u₀, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.isValue] at h0' h1' ⊢
        norm_num at h0' h1' ⊢; linarith [pow_nonneg (abs_nonneg Δt) 5])
      (fun Δt hΔt ↦ by
        refine (norm_mrrkDirOp_le (d Δt)).trans ?_; rw [Fin.sum_univ_two]
        have ⟨_, _, _, _, h51⟩ := hb1 Δt; have ⟨_, _, _, _, h52⟩ := hb2 Δt
        have ⟨h10, h11, h12, h13⟩ := hd1 Δt
        have h0 : ‖d Δt 0‖ ≤ 10 := by
          refine (norm_euc_le_sum_abs _).trans ?_; rw [Fin.sum_univ_four]
          have hb1' := (h51 hΔt).2.1; have hb2' := (h52 hΔt).2.1
          change |d Δt 0 0| + |d Δt 0 1| + |d Δt 0 2| + |d Δt 0 3| ≤ 10
          norm_num [d, twoFreqOscillatorDir] at hb1' hb2' ⊢; linarith
        have h1 : ‖d Δt 1‖ ≤ 5 := by
          refine (norm_euc_le_sum_abs _).trans ?_; rw [Fin.sum_univ_four, h10, h11, h12, h13]
          simp only [abs_zero, add_zero, abs_div, abs_mul, Nat.abs_ofNat]; linarith
        linarith)
      (by
        rw [show uNext = fun Δt ↦ WithLp.toLp 2 ![1 - Δt ^ 2 / 2 + Δt ^ 4 / 24, Δt - Δt ^ 3 / 6,
            1 - 2 * Δt ^ 2 + 2 * Δt ^ 4 / 3, 2 * Δt - 4 * Δt ^ 3 / 3] from funext fun Δt ↦ by
              have ⟨_, _, hx1, hy1, _⟩ := hb1 Δt; have ⟨_, _, hx2, hy2, _⟩ := hb2 Δt
              ext i; fin_cases i <;>
                [simpa using hx1.trans (by ring); simpa using hy1.trans (by ring);
                 simpa using hx2.trans (by ring); simpa using hy2.trans (by ring)]]
        refine ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.tendsto ![1, 0, 1, 0]).comp
          (tendsto_pi_nhds.mpr fun i ↦ ?_); fin_cases i <;>
          [simpa using (by fun_prop : Continuous fun Δt : ℝ ↦
            1 - Δt ^ 2 / 2 + Δt ^ 4 / 24).tendsto 0;
           simpa using (by fun_prop : Continuous fun Δt : ℝ ↦ Δt - Δt ^ 3 / 6).tendsto 0;
           simpa using (by fun_prop : Continuous fun Δt : ℝ ↦
            1 - 2 * Δt ^ 2 + 2 * Δt ^ 4 / 3).tendsto 0;
           simpa using (by fun_prop : Continuous fun Δt : ℝ ↦ 2 * Δt - 4 * Δt ^ 3 / 3).tendsto 0])
      B₂ hB2_u
      (fun Δt hΔt r j ↦ by
        have ⟨_, _, hx1, hy1, h51⟩ := hb1 Δt; have ⟨_, _, hx2, hy2, h52⟩ := hb2 Δt
        have ⟨h10, h11, h12, h13⟩ := hd1 Δt
        rw [mrrkGradDirMatrix_apply, (hfd _).fderiv]
        fin_cases r <;> fin_cases j
        · change |uNext Δt 0 * d Δt 0 0 + uNext Δt 1 * d Δt 0 1 - Δt * (1 / 2)| ≤ _
          simpa [d, twoFreqOscillatorDir] using (h51 hΔt).2.2
        · change |uNext Δt 0 * d Δt 1 0 + uNext Δt 1 * d Δt 1 1 - Δt * (1 / 4)| ≤ _
          rw [show uNext Δt 0 * d Δt 1 0 + uNext Δt 1 * d Δt 1 1 - Δt * (1 / 4) =
            (-1 / 8 : ℝ) * Δt ^ 3 + (1 / 96 : ℝ) * Δt ^ 5 + 0 * Δt ^ 2 by
              rw [hx1, hy1, h10, h11]; ring]
          exact abs_three_le_of (-1 / 8) (1 / 96) 0 16 3 5 2 2 hΔt (by omega) (by omega)
            (by omega) (by norm_num)
        · change |uNext Δt 2 * d Δt 0 2 + uNext Δt 3 * d Δt 0 3 - Δt * 2| ≤ _
          simpa [d, twoFreqOscillatorDir, show (2 : ℝ) ^ 2 / 2 = 2 by norm_num] using
            (h52 hΔt).2.2
        · change |uNext Δt 2 * d Δt 1 2 + uNext Δt 3 * d Δt 1 3 - Δt * 4| ≤ _
          rw [show uNext Δt 2 * d Δt 1 2 + uNext Δt 3 * d Δt 1 3 - Δt * 4 =
            (-8 : ℝ) * Δt ^ 3 + (8 / 3 : ℝ) * Δt ^ 5 + 0 * Δt ^ 2 by
              rw [hx2, hy2, h12, h13]; ring]
          exact abs_three_le_of (-8) (8 / 3) 0 16 3 5 2 2 hΔt (by omega) (by omega) (by omega)
            (by norm_num)) with ⟨r, hr, δ, hδ, γ, hr1, hγ0, hbr⟩
  have hbigO : (fun Δt : ℝ ↦ twoFreqOscillatorInv (uNext Δt) - twoFreqOscillatorInv u₀) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ 5 := by
    simpa [hu0] using explicitStepNonauto_invariant_defect_bigO rk4Tableau_hasOrder_four
      rk4Tableau_isExplicit hf_cd (hG_cd.contDiffAt.of_le (by simp)) hinv_c
      (Eventually.of_forall fun _ ↦ Set.mem_univ _) (Eventually.of_forall hode)
  exact ⟨⟨hu0, fun t _ ↦ hode t⟩, hinv_c, hbigO, hB2_det, hB2_u, r, hr, δ, hδ, γ, hr1, hγ0,
    fun Δt hΔt ↦ let ⟨hm, _, hc, _, hn⟩ := hbr Δt hΔt; ⟨hm, hc, hn⟩⟩

/-- Definitional unfolding of `planarOscillatorField`. -/
lemma planarOscillatorField_def (t : ℝ) (u : Euc 2) :
    planarOscillatorField t u = WithLp.toLp 2 ![-u 1, u 0] := by rfl

/-- Evaluation formula for `planarOscillatorField`. -/
@[simp, grind =] lemma planarOscillatorField_apply (t : ℝ) (u : Euc 2) :
    planarOscillatorField t u = WithLp.toLp 2 ![-u 1, u 0] := by rfl

/-- Definitional unfolding of `planarOscillatorInv`. -/
lemma planarOscillatorInv_def (u : Euc 2) :
    planarOscillatorInv u = WithLp.toLp 2 ![(1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2)] := by rfl

/-- Evaluation formula for `planarOscillatorInv`. -/
@[simp, grind =] lemma planarOscillatorInv_apply (u : Euc 2) :
    planarOscillatorInv u = WithLp.toLp 2 ![(1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2)] := by rfl

/-- Baseline `0`-th Butcher tableau of `planarOscillatorTableau` equals `rk4Tableau`. -/
@[simp, grind =] lemma planarOscillatorTableau_toButcherTableau_zero :
    planarOscillatorTableau.toButcherTableau 0 = rk4Tableau := by ext <;> rfl

/-- Definitional unfolding of `twoFreqOscillatorField`. -/
lemma twoFreqOscillatorField_def (t : ℝ) (u : Euc 4) :
    twoFreqOscillatorField t u = WithLp.toLp 2 ![-u 1, u 0, -2 * u 3, 2 * u 2] := by rfl

/-- Evaluation formula for `twoFreqOscillatorField`. -/
@[simp, grind =] lemma twoFreqOscillatorField_apply (t : ℝ) (u : Euc 4) :
    twoFreqOscillatorField t u = WithLp.toLp 2 ![-u 1, u 0, -2 * u 3, 2 * u 2] := by rfl

/-- Definitional unfolding of `twoFreqOscillatorInv`. -/
lemma twoFreqOscillatorInv_def (u : Euc 4) :
    twoFreqOscillatorInv u =
      WithLp.toLp 2 ![(1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2), (1 / 2 : ℝ) * (u 2 ^ 2 + u 3 ^ 2)] := by
  rfl

/-- Evaluation formula for `twoFreqOscillatorInv`. -/
@[simp, grind =] lemma twoFreqOscillatorInv_apply (u : Euc 4) :
    twoFreqOscillatorInv u =
      WithLp.toLp 2 ![(1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2), (1 / 2 : ℝ) * (u 2 ^ 2 + u 3 ^ 2)] := by
  rfl

end ObstructionsAndWitnesses

end Papers.arxiv_2302_05235
