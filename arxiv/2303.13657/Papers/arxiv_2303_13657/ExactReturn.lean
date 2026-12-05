module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifan Wang, Yulong Gao, Siyi Wang, Michael
   M. Zavlanos, Alessandro Abate, Karl H. Johansson, "Policy Evaluation in Distributional LQR",
   arXiv:2303.13657, https://arxiv.org/abs/2303.13657. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13657.BellmanDecomposition
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Exact Form of the Return Distribution (Theorem 1)

This module proves Theorem 1 of Section 3.1 (*Exact Form of the Return Distribution*) in Z. Wang,
Y. Gao, S. Wang, M. M. Zavlanos, A. Abate, and K. H. Johansson, *Policy Evaluation in
Distributional LQR* (`arXiv:2303.13657v1`):

1. **Invariance of the i.i.d. sequence law under prepending**
   (`identDistrib_seq_prependDisturbance`):
   if $\{w_k\}_{k \in \mathbb{N}}$ and $v_0$ are i.i.d. with law $\mathcal{D}$ and the prepended
   sequence $\xi_0 = v_0, \xi_{k+1} = w_k$ is mutually independent, then $w$ and $\xi$ share the
   common distribution `Measure.infinitePi (fun _ ↦ D)` on $\mathbb{N} \to \mathbb{R}^n$.
2. **Componentwise integrability and almost-sure summability under Schur stability**:
   - `quadNoiseTerm_integrable_and_summable_norm`,
   - `linearStateTerm_integrable_and_summable_norm`,
   - `crossNoiseTerm_integrable_and_summable_norm`,
   - `ae_summable_returnExact_of_isSchurStable`.
3. **Theorem 1: Distributional Bellman equation** (`3_Main.tex` lines 15–22 and 71–76):
   - `returnExact_distributional_bellman_fixed_point_of_ae_summable`,
   - `returnExact_distributional_bellman_fixed_point` (`\eqref{eq:dist_func}` is a fixed point of
     `\eqref{eq:rv:bellman}`: $G^K(x) \stackrel{D}{=} x^\top Q_K x + \gamma G^K(A_K x + v_0)$),
   - `returnApprox_distributional_bellman_step` (finite-horizon distributional Bellman recursion
     $G^K_{N+1}(x) \stackrel{D}{=} x^\top Q_K x + \gamma G^K_N(A_K x + v_0)$).

## Source correspondence

- `3_Main.tex`, lines 15–22 and 71–76:
  - Theorem 1 (Eqs. (6)–(7)):
    `returnExact_distributional_bellman_fixed_point`.
-/

public section

namespace Papers.arxiv_2303_13657

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Matrix Topology Matrix.Norms.L2Operator

section DistributionalBellmanTheorem

variable {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]

/-- If $\{w_k\}_{k \in \mathbb{N}}$ is an i.i.d. sequence of random variables with law $D$ and $v_0$
has law $D$ such that the prepended sequence $\xi_0 = v_0, \xi_{k+1} = w_k$ is mutually independent,
then the sequence-valued random variables $\omega \mapsto (k \mapsto w_k(\omega))$ and
$\omega \mapsto \mathrm{prependDisturbance}\ (v_0(\omega))\ (k \mapsto w_k(\omega))$ are identically
distributed with common law `Measure.infinitePi (fun _ : ℕ ↦ D)` (`3_Main.tex` lines 72–74). -/
theorem identDistrib_seq_prependDisturbance {α : Type*} [MeasurableSpace α]
    {μ : Measure Ω} {D : Measure α} {v₀ : Ω → α} {w : ℕ → Ω → α}
    (hv₀_law : HasLaw v₀ D μ) (hw_law : ∀ k, HasLaw (w k) D μ)
    (hξ_indep : iIndepFun (fun k ω ↦ prependDisturbance (v₀ ω) (fun t ↦ w t ω) k) μ) :
    IdentDistrib (fun ω k ↦ w k ω)
      (fun ω k ↦ prependDisturbance (v₀ ω) (fun t ↦ w t ω) k) μ μ := by
  have hw_indep : iIndepFun w μ := by
    have h := hξ_indep.precomp (g := Nat.succ) Nat.succ_injective
    simpa only [Function.comp_def, prependDisturbance_succ] using h
  have hξ_law_each :
      ∀ k, HasLaw (fun ω ↦ prependDisturbance (v₀ ω) (fun t ↦ w t ω) k) D μ
    | 0 => by simpa only [prependDisturbance_zero] using hv₀_law
    | k + 1 => by simpa only [prependDisturbance_succ] using hw_law k
  have hm_w : AEMeasurable (fun ω k ↦ w k ω) μ :=
    aemeasurable_pi_iff.mpr fun k ↦ (hw_law k).aemeasurable
  have hm_ξ : AEMeasurable (fun ω k ↦ prependDisturbance (v₀ ω) (fun t ↦ w t ω) k) μ :=
    aemeasurable_pi_iff.mpr fun k ↦ (hξ_law_each k).aemeasurable
  have hlaw_w : HasLaw (fun ω k ↦ w k ω) (Measure.infinitePi (fun _ : ℕ ↦ D)) μ :=
    hw_indep.hasLaw_infinitePi hw_law hm_w
  have hlaw_ξ :
      HasLaw (fun ω k ↦ prependDisturbance (v₀ ω) (fun t ↦ w t ω) k)
        (Measure.infinitePi (fun _ : ℕ ↦ D)) μ :=
    hξ_indep.hasLaw_infinitePi hξ_law_each hm_ξ
  exact hlaw_w.identDistrib hlaw_ξ

private lemma aemeasurable_dotProduct_mulVec {ι : Type*} [MeasurableSpace ι]
    {μ : Measure ι} (P : Matrix n n ℝ) {f g : ι → n → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    AEMeasurable (fun ω ↦ f ω ⬝ᵥ (P *ᵥ g ω)) μ := by
  have hm : Measurable (fun p : (n → ℝ) × (n → ℝ) ↦ p.1 ⬝ᵥ (P *ᵥ p.2)) := by
    simp only [dotProduct, mulVec]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    refine ((measurable_pi_apply i).comp measurable_fst).mul ?_
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)
  exact hm.comp_aemeasurable (hf.prodMk hg)

private lemma hasLaw_dotProduct_integrable_and_eq {μ : Measure Ω} {D : Measure (n → ℝ)}
    {X : Ω → n → ℝ} (hX : HasLaw X D μ)
    (hD_sq : Integrable (fun v : n → ℝ ↦ v ⬝ᵥ v) D) :
    Integrable (fun ω ↦ X ω ⬝ᵥ X ω) μ ∧
      (∫ ω, X ω ⬝ᵥ X ω ∂μ) = ∫ v : n → ℝ, v ⬝ᵥ v ∂D := by
  have hcont : Continuous (fun v : n → ℝ ↦ v ⬝ᵥ v) := by fun_prop
  have hint : Integrable (fun ω ↦ X ω ⬝ᵥ X ω) μ :=
    (integrable_map_measure hcont.aestronglyMeasurable hX.aemeasurable).mp
      (hX.map_eq.symm ▸ hD_sq)
  have heq : (∫ ω, X ω ⬝ᵥ X ω ∂μ) = ∫ v : n → ℝ, v ⬝ᵥ v ∂D := by
    rw [← integral_map hX.aemeasurable hcont.aestronglyMeasurable, hX.map_eq]
  exact ⟨hint, heq⟩

private lemma hasLaw_norm_toLp_integrable_and_eq {μ : Measure Ω} {D : Measure (n → ℝ)}
    [IsProbabilityMeasure D] {X : Ω → n → ℝ} (hX : HasLaw X D μ)
    (hD_sq : Integrable (fun v : n → ℝ ↦ v ⬝ᵥ v) D) :
    Integrable (fun ω ↦ ‖WithLp.toLp 2 (X ω)‖) μ ∧
      (∫ ω, ‖WithLp.toLp 2 (X ω)‖ ∂μ) = ∫ v : n → ℝ, ‖WithLp.toLp 2 v‖ ∂D := by
  have hD_norm : Integrable (fun v : n → ℝ ↦ ‖WithLp.toLp 2 v‖) D := by
    refine ((integrable_const (1 : ℝ)).add hD_sq).mono' measurable_norm_toLp.aestronglyMeasurable
      (Eventually.of_forall fun v ↦ ?_)
    have h0 : 0 ≤ ‖WithLp.toLp 2 v‖ := norm_nonneg _
    have hle : ‖WithLp.toLp 2 v‖ ≤ 1 + v ⬝ᵥ v := by
      rw [← norm_toLp_sq_eq_dotProduct]
      by_cases h1 : ‖WithLp.toLp 2 v‖ ≤ 1 <;> nlinarith
    simpa only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg h0] using hle
  have hint : Integrable (fun ω ↦ ‖WithLp.toLp 2 (X ω)‖) μ :=
    (integrable_map_measure measurable_norm_toLp.aestronglyMeasurable hX.aemeasurable).mp
      (hX.map_eq.symm ▸ hD_norm)
  have heq : (∫ ω, ‖WithLp.toLp 2 (X ω)‖ ∂μ) = ∫ v : n → ℝ, ‖WithLp.toLp 2 v‖ ∂D := by
    rw [← integral_map hX.aemeasurable measurable_norm_toLp.aestronglyMeasurable, hX.map_eq]
  exact ⟨hint, heq⟩

private lemma integrable_and_summable_norm_of_le {F : ℕ → Ω → ℝ} {b : ℕ → ℝ}
    {μ : Measure Ω} (hF_int : ∀ k, Integrable (F k) μ)
    (hF_le : ∀ k, (∫ ω, |F k ω| ∂μ) ≤ b k) (hb : Summable b) :
    (∀ k, Integrable (F k) μ) ∧
      Summable (fun k ↦ ∫ ω, ‖F k ω‖ ∂μ) ∧
      (∀ᵐ ω ∂μ, Summable (fun k ↦ F k ω)) ∧
      Integrable (fun ω ↦ ∑' k : ℕ, F k ω) μ := by
  have hnorm_sum : Summable (fun k ↦ ∫ ω, ‖F k ω‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa only [Real.norm_eq_abs] using hF_le k) hb
  obtain ⟨_, hae, hint, _⟩ := ae_summable_and_integral_abs_tsum_le hF_int hF_le hb
  exact ⟨hF_int, hnorm_sum, hae, hint⟩

/-- Term-by-term integrability, summable $L^1$ norms, series integrability, and almost-sure
summability for `quadNoiseTerm` when $\gamma \in [0, 1)$ and $w_k \sim D$ has finite second
moment. -/
theorem quadNoiseTerm_integrable_and_summable_norm
    {μ : Measure Ω} {D : Measure (n → ℝ)} (P : Matrix n n ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {w : ℕ → Ω → n → ℝ} (hw_law : ∀ k, HasLaw (w k) D μ)
    (hD_sq : Integrable (fun v : n → ℝ ↦ v ⬝ᵥ v) D) :
    (∀ k, Integrable (fun ω ↦ quadNoiseTerm P γ (fun j ↦ w j ω) k) μ) ∧
      Summable (fun k ↦ ∫ ω, ‖quadNoiseTerm P γ (fun j ↦ w j ω) k‖ ∂μ) ∧
      (∀ᵐ ω ∂μ, Summable (quadNoiseTerm P γ (fun j ↦ w j ω))) ∧
      Integrable (fun ω ↦ ∑' k : ℕ, quadNoiseTerm P γ (fun j ↦ w j ω) k) μ := by
  classical
  set σ₂ : ℝ := ∫ v : n → ℝ, v ⬝ᵥ v ∂D
  have hw_sq : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ ∧ (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) = σ₂ :=
    fun k ↦ hasLaw_dotProduct_integrable_and_eq (hw_law k) hD_sq
  set F : ℕ → Ω → ℝ := fun k ω ↦ quadNoiseTerm P γ (fun j ↦ w j ω) k
  have hF_meas : ∀ k, AEMeasurable (F k) μ := fun k ↦
    (measurable_quadNoiseTerm_seq P γ k).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun j ↦ (hw_law j).aemeasurable)
  have hF_pt : ∀ k ω, |F k ω| ≤ γ ^ (k + 1) * ‖P‖ * (w k ω ⬝ᵥ w k ω) := fun k ω ↦ by
    dsimp [F]
    rw [quadNoiseTerm_def, abs_mul, abs_of_nonneg (pow_nonneg hγ0 _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_dotProduct_self_mulVec_le_opNorm P (w k ω))
      (pow_nonneg hγ0 _)
  have hF_int : ∀ k, Integrable (F k) μ := fun k ↦
    (((hw_sq k).1.const_mul (γ ^ (k + 1) * ‖P‖))).mono' (hF_meas k).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ Real.norm_eq_abs _ ▸ hF_pt k ω)
  have hF_le : ∀ k, (∫ ω, |F k ω| ∂μ) ≤ γ ^ k * (γ * ‖P‖ * σ₂) := fun k ↦ by
    calc (∫ ω, |F k ω| ∂μ)
        ≤ ∫ ω, γ ^ (k + 1) * ‖P‖ * (w k ω ⬝ᵥ w k ω) ∂μ :=
          integral_mono_ae (hF_int k).abs ((hw_sq k).1.const_mul _)
            (Eventually.of_forall (hF_pt k))
      _ = γ ^ (k + 1) * ‖P‖ * σ₂ := by rw [integral_const_mul, (hw_sq k).2]
      _ = γ ^ k * (γ * ‖P‖ * σ₂) := by rw [pow_succ']; ring
  have hb : Summable (fun k : ℕ ↦ γ ^ k * (γ * ‖P‖ * σ₂)) :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_right _
  exact integrable_and_summable_norm_of_le hF_int hF_le hb

variable [DecidableEq n]

/-- Term-by-term integrability, summable $L^1$ norms, series integrability, and almost-sure
summability for `linearStateTerm` evaluated at a deterministic vector `u` under Schur stability
of $A_K$. -/
theorem linearStateTerm_integrable_and_summable_norm
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Measure (n → ℝ)}
    (P A_K : Matrix n n ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hAK : A_K.IsSchurStable)
    {w : ℕ → Ω → n → ℝ} (hw_law : ∀ k, HasLaw (w k) D μ)
    (hD_sq : Integrable (fun v : n → ℝ ↦ v ⬝ᵥ v) D) (u : n → ℝ) :
    (∀ k, Integrable (fun ω ↦ linearStateTerm P A_K γ (fun j ↦ w j ω) u k) μ) ∧
      Summable (fun k ↦ ∫ ω, ‖linearStateTerm P A_K γ (fun j ↦ w j ω) u k‖ ∂μ) ∧
      (∀ᵐ ω ∂μ, Summable (linearStateTerm P A_K γ (fun j ↦ w j ω) u)) ∧
      Integrable (fun ω ↦ ∑' k : ℕ, linearStateTerm P A_K γ (fun j ↦ w j ω) u k) μ := by
  have : IsProbabilityMeasure D :=
    (hw_law 0).map_eq ▸ (Measure.isProbabilityMeasure_map_iff (hw_law 0).aemeasurable).mpr
      inferInstance
  obtain ⟨M, hM, ρ, hρ_mem, hpow⟩ := isSchurStable_iff_exists_mulVec_norm_bound.mp hAK
  have hρ0 : 0 ≤ ρ := hρ_mem.1.le
  have hρ1 : ρ < 1 := hρ_mem.2
  set μ₁ : ℝ := ∫ v : n → ℝ, ‖WithLp.toLp 2 v‖ ∂D
  set F : ℕ → Ω → ℝ := fun k ω ↦ linearStateTerm P A_K γ (fun j ↦ w j ω) u k
  have hF_meas : ∀ k, AEMeasurable (F k) μ := fun k ↦
    (measurable_linearStateTerm_seq P A_K γ u k).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun j ↦ (hw_law j).aemeasurable)
  have hF_pt : ∀ k ω,
      |F k ω| ≤ γ ^ (k + 1) * (M * ‖P‖ * ρ ^ (k + 1) * ‖WithLp.toLp 2 u‖) *
        ‖WithLp.toLp 2 (w k ω)‖ := by
    intro k ω
    dsimp [F]
    rw [linearStateTerm_def, abs_mul, abs_of_nonneg (pow_nonneg hγ0 _)]
    have hdot := (abs_dotProduct_mulVec_le P (w k ω) ((A_K ^ (k + 1)) *ᵥ u)).trans
      (mul_le_mul_of_nonneg_left (hpow (k + 1) u) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    calc γ ^ (k + 1) * |w k ω ⬝ᵥ (P *ᵥ ((A_K ^ (k + 1)) *ᵥ u))|
        ≤ γ ^ (k + 1) * (‖P‖ * ‖WithLp.toLp 2 (w k ω)‖ *
            (M * ρ ^ (k + 1) * ‖WithLp.toLp 2 u‖)) :=
          mul_le_mul_of_nonneg_left hdot (pow_nonneg hγ0 _)
      _ = γ ^ (k + 1) * (M * ‖P‖ * ρ ^ (k + 1) * ‖WithLp.toLp 2 u‖) *
            ‖WithLp.toLp 2 (w k ω)‖ := by ring
  have hF_int : ∀ k, Integrable (F k) μ := fun k ↦ by
    obtain ⟨hw_norm_int, _⟩ := hasLaw_norm_toLp_integrable_and_eq (hw_law k) hD_sq
    refine (hw_norm_int.const_mul
      (γ ^ (k + 1) * (M * ‖P‖ * ρ ^ (k + 1) * ‖WithLp.toLp 2 u‖))).mono'
      (hF_meas k).aestronglyMeasurable ?_
    filter_upwards with ω
    exact Real.norm_eq_abs (F k ω) ▸ hF_pt k ω
  set c : ℝ := γ * M * ρ * ‖P‖ * ‖WithLp.toLp 2 u‖ * μ₁
  have hF_le : ∀ k, (∫ ω, |F k ω| ∂μ) ≤ (γ * ρ) ^ k * c := fun k ↦ by
    obtain ⟨hw_norm_int, hw_norm_eq⟩ := hasLaw_norm_toLp_integrable_and_eq (hw_law k) hD_sq
    calc (∫ ω, |F k ω| ∂μ)
        ≤ ∫ ω, γ ^ (k + 1) * (M * ‖P‖ * ρ ^ (k + 1) * ‖WithLp.toLp 2 u‖) *
            ‖WithLp.toLp 2 (w k ω)‖ ∂μ :=
          integral_mono_ae (hF_int k).abs (hw_norm_int.const_mul _)
            (Eventually.of_forall (hF_pt k))
      _ = γ ^ (k + 1) * (M * ‖P‖ * ρ ^ (k + 1) * ‖WithLp.toLp 2 u‖) * μ₁ := by
          rw [integral_const_mul, hw_norm_eq]
      _ = (γ * ρ) ^ k * c := by
          dsimp [c]; rw [mul_pow, pow_succ, pow_succ]; ring
  have hγρ0 : 0 ≤ γ * ρ := mul_nonneg hγ0 hρ0
  have hγρ1 : γ * ρ < 1 := by
    calc γ * ρ ≤ γ * 1 := mul_le_mul_of_nonneg_left hρ1.le hγ0
      _ < 1 := by linarith
  have hb : Summable (fun k : ℕ ↦ (γ * ρ) ^ k * c) :=
    (summable_geometric_of_lt_one hγρ0 hγρ1).mul_right c
  exact integrable_and_summable_norm_of_le hF_int hF_le hb

/-- Term-by-term integrability, summable $L^1$ norms, series integrability, and almost-sure
summability for `crossNoiseTerm` under Schur stability of $A_K$. -/
theorem crossNoiseTerm_integrable_and_summable_norm
    {μ : Measure Ω} {D : Measure (n → ℝ)} (P A_K : Matrix n n ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hAK : A_K.IsSchurStable) {w : ℕ → Ω → n → ℝ}
    (hw_law : ∀ k, HasLaw (w k) D μ) (hD_sq : Integrable (fun v : n → ℝ ↦ v ⬝ᵥ v) D) :
    (∀ k, Integrable (fun ω ↦ crossNoiseTerm P A_K γ (fun j ↦ w j ω) k) μ) ∧
      Summable (fun k ↦ ∫ ω, ‖crossNoiseTerm P A_K γ (fun j ↦ w j ω) k‖ ∂μ) ∧
      (∀ᵐ ω ∂μ, Summable (crossNoiseTerm P A_K γ (fun j ↦ w j ω))) ∧
      Integrable (fun ω ↦ ∑' k : ℕ, crossNoiseTerm P A_K γ (fun j ↦ w j ω) k) μ := by
  obtain ⟨M, hM, ρ, hρ_mem, hpow⟩ := isSchurStable_iff_exists_mulVec_norm_bound.mp hAK
  have hρ0 : 0 ≤ ρ := hρ_mem.1.le
  have hρ1 : ρ < 1 := hρ_mem.2
  set σ₂ : ℝ := ∫ v : n → ℝ, v ⬝ᵥ v ∂D
  have hσ₂ : 0 ≤ σ₂ := integral_nonneg fun v ↦ by rw [← norm_toLp_sq_eq_dotProduct]; positivity
  have hw_sq : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ ∧ (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) = σ₂ :=
    fun k ↦ hasLaw_dotProduct_integrable_and_eq (hw_law k) hD_sq
  set F : ℕ → Ω → ℝ := fun k ω ↦ crossNoiseTerm P A_K γ (fun j ↦ w j ω) k
  have hF_meas : ∀ k, AEMeasurable (F k) μ := fun k ↦
    (measurable_crossNoiseTerm_seq P A_K γ k).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun j ↦ (hw_law j).aemeasurable)
  have hF_pt : ∀ k ω,
      |F k ω| ≤ γ ^ (k + 1) * (‖P‖ * M / 2) *
        ∑ τ ∈ Finset.range k, ρ ^ (k - τ) * (w k ω ⬝ᵥ w k ω + w τ ω ⬝ᵥ w τ ω) := by
    intro k ω
    dsimp [F]
    rw [crossNoiseTerm_def, abs_mul, abs_of_nonneg (pow_nonneg hγ0 _)]
    have hinner : ‖WithLp.toLp 2 (crossNoiseInnerSum A_K (fun j ↦ w j ω) k)‖ ≤
        M * ∑ τ ∈ Finset.range k, ρ ^ (k - τ) * ‖WithLp.toLp 2 (w τ ω)‖ := by
      rw [crossNoiseInnerSum_def]
      have hmap : WithLp.toLp 2 (∑ τ ∈ Finset.range k, (A_K ^ (k - τ)) *ᵥ w τ ω) =
          ∑ τ ∈ Finset.range k, WithLp.toLp 2 ((A_K ^ (k - τ)) *ᵥ w τ ω) := by
        ext i; simp
      rw [hmap, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
      calc ‖WithLp.toLp 2 ((A_K ^ (k - τ)) *ᵥ w τ ω)‖
          ≤ M * ρ ^ (k - τ) * ‖WithLp.toLp 2 (w τ ω)‖ := hpow (k - τ) (w τ ω)
        _ = M * (ρ ^ (k - τ) * ‖WithLp.toLp 2 (w τ ω)‖) := mul_assoc _ _ _
    have hdot : |w k ω ⬝ᵥ (P *ᵥ crossNoiseInnerSum A_K (fun j ↦ w j ω) k)| ≤
        (‖P‖ * M / 2) *
          ∑ τ ∈ Finset.range k, ρ ^ (k - τ) * (w k ω ⬝ᵥ w k ω + w τ ω ⬝ᵥ w τ ω) := by
      calc |w k ω ⬝ᵥ (P *ᵥ crossNoiseInnerSum A_K (fun j ↦ w j ω) k)|
          ≤ ‖P‖ * ‖WithLp.toLp 2 (w k ω)‖ *
              ‖WithLp.toLp 2 (crossNoiseInnerSum A_K (fun j ↦ w j ω) k)‖ :=
            abs_dotProduct_mulVec_le P (w k ω) _
        _ ≤ ‖P‖ * ‖WithLp.toLp 2 (w k ω)‖ *
              (M * ∑ τ ∈ Finset.range k, ρ ^ (k - τ) * ‖WithLp.toLp 2 (w τ ω)‖) :=
            mul_le_mul_of_nonneg_left hinner (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖P‖ * M * ∑ τ ∈ Finset.range k,
              ρ ^ (k - τ) * (‖WithLp.toLp 2 (w k ω)‖ * ‖WithLp.toLp 2 (w τ ω)‖) := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ ↦ by ring
        _ ≤ ‖P‖ * M * ∑ τ ∈ Finset.range k,
              ρ ^ (k - τ) * ((w k ω ⬝ᵥ w k ω + w τ ω ⬝ᵥ w τ ω) / 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ ↦
              mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0 _))
              (mul_nonneg (norm_nonneg _) hM.le)
            rw [← norm_toLp_sq_eq_dotProduct, ← norm_toLp_sq_eq_dotProduct]
            nlinarith [sq_nonneg (‖WithLp.toLp 2 (w k ω)‖ - ‖WithLp.toLp 2 (w τ ω)‖)]
        _ = (‖P‖ * M / 2) * ∑ τ ∈ Finset.range k,
              ρ ^ (k - τ) * (w k ω ⬝ᵥ w k ω + w τ ω ⬝ᵥ w τ ω) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ ↦ by ring
    calc γ ^ (k + 1) * |w k ω ⬝ᵥ (P *ᵥ crossNoiseInnerSum A_K (fun j ↦ w j ω) k)|
        ≤ γ ^ (k + 1) * ((‖P‖ * M / 2) * ∑ τ ∈ Finset.range k,
            ρ ^ (k - τ) * (w k ω ⬝ᵥ w k ω + w τ ω ⬝ᵥ w τ ω)) :=
          mul_le_mul_of_nonneg_left hdot (pow_nonneg hγ0 _)
      _ = γ ^ (k + 1) * (‖P‖ * M / 2) * ∑ τ ∈ Finset.range k,
            ρ ^ (k - τ) * (w k ω ⬝ᵥ w k ω + w τ ω ⬝ᵥ w τ ω) := by ring
  have hmaj_int : ∀ k, Integrable (fun ω ↦ γ ^ (k + 1) * (‖P‖ * M / 2) *
      ∑ τ ∈ Finset.range k, ρ ^ (k - τ) * (w k ω ⬝ᵥ w k ω + w τ ω ⬝ᵥ w τ ω)) μ := fun k ↦
    (integrable_finsetSum (Finset.range k) fun τ _ ↦
      ((hw_sq k).1.add (hw_sq τ).1).const_mul _).const_mul _
  have hF_int : ∀ k, Integrable (F k) μ := fun k ↦
    (hmaj_int k).mono' (hF_meas k).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ Real.norm_eq_abs _ ▸ hF_pt k ω)
  set c : ℝ := γ * ‖P‖ * M * σ₂ * (ρ / (1 - ρ))
  have hF_le : ∀ k, (∫ ω, |F k ω| ∂μ) ≤ γ ^ k * c := fun k ↦ by
    have hint_term : ∀ τ ∈ Finset.range k,
        Integrable (fun ω ↦ ρ ^ (k - τ) * (w k ω ⬝ᵥ w k ω + w τ ω ⬝ᵥ w τ ω)) μ :=
      fun τ _ ↦ ((hw_sq k).1.add (hw_sq τ).1).const_mul _
    calc (∫ ω, |F k ω| ∂μ)
        ≤ ∫ ω, γ ^ (k + 1) * (‖P‖ * M / 2) *
            ∑ τ ∈ Finset.range k, ρ ^ (k - τ) * (w k ω ⬝ᵥ w k ω + w τ ω ⬝ᵥ w τ ω) ∂μ :=
          integral_mono_ae (hF_int k).abs (hmaj_int k) (Eventually.of_forall (hF_pt k))
      _ = γ ^ (k + 1) * (‖P‖ * M / 2) *
            ∑ τ ∈ Finset.range k,
              ρ ^ (k - τ) * ∫ ω, (w k ω ⬝ᵥ w k ω + w τ ω ⬝ᵥ w τ ω) ∂μ := by
          rw [integral_const_mul, integral_finsetSum (Finset.range k) hint_term]
          congr 1
          refine Finset.sum_congr rfl fun τ _ ↦ integral_const_mul _ _
      _ = γ ^ (k + 1) * (‖P‖ * M * σ₂) * ∑ τ ∈ Finset.range k, ρ ^ (k - τ) := by
          have hsum_eq : (∑ τ ∈ Finset.range k,
              ρ ^ (k - τ) * ∫ ω, (w k ω ⬝ᵥ w k ω + w τ ω ⬝ᵥ w τ ω) ∂μ) =
              (2 * σ₂) * ∑ τ ∈ Finset.range k, ρ ^ (k - τ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            rw [integral_add (hw_sq k).1 (hw_sq τ).1, (hw_sq k).2, (hw_sq τ).2]
            ring
          rw [hsum_eq]; ring
      _ ≤ γ ^ (k + 1) * (‖P‖ * M * σ₂) * (ρ / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left (sum_pow_sub_le_div hρ0 hρ1 k)
            (mul_nonneg (pow_nonneg hγ0 _) (mul_nonneg (mul_nonneg (norm_nonneg _) hM.le) hσ₂))
      _ = γ ^ k * c := by dsimp [c]; rw [pow_succ']; ring
  have hb : Summable (fun k : ℕ ↦ γ ^ k * c) := (summable_geometric_of_lt_one hγ0 hγ1).mul_right c
  exact integrable_and_summable_norm_of_le hF_int hF_le hb

/-- **Almost-sure convergence of all component series of $G^K(x)$ and $G^K(A_K x + v_0)$ under
Schur stability** (`3_Main.tex`, Theorem 1):
If $A_K$ is Schur stable (`A_K.IsSchurStable`), $\gamma \in [0, 1)$, and $v_0, w_0, w_1, \dots$
have law $\mathcal{D}$ with finite second moment $\int v^\top v\,d\mathcal{D}(v) < \infty$, then all
three infinite series defining `returnExact P A_K γ w x` and `returnExact P A_K γ w (A_K x + v_0)`
converge almost surely. -/
theorem ae_summable_returnExact_of_isSchurStable
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Measure (n → ℝ)}
    {P A_K : Matrix n n ℝ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hAK : A_K.IsSchurStable)
    {v₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ}
    (hv₀_law : HasLaw v₀ D μ) (hw_law : ∀ k, HasLaw (w k) D μ)
    (hD_sq : Integrable (fun v : n → ℝ ↦ v ⬝ᵥ v) D) (x : n → ℝ) :
    (∀ᵐ ω ∂μ, Summable (quadNoiseTerm P γ (fun k ↦ w k ω))) ∧
      (∀ᵐ ω ∂μ, Summable (linearStateTerm P A_K γ (fun k ↦ w k ω) x)) ∧
      (∀ᵐ ω ∂μ, Summable (linearStateTerm P A_K γ (fun k ↦ w k ω) (A_K *ᵥ x))) ∧
      (∀ᵐ ω ∂μ, Summable (linearStateTerm P A_K γ (fun k ↦ w k ω) (v₀ ω))) ∧
      (∀ᵐ ω ∂μ, Summable (crossNoiseTerm P A_K γ (fun k ↦ w k ω))) := by
  obtain ⟨_, _, h1, _⟩ := quadNoiseTerm_integrable_and_summable_norm P hγ0 hγ1 hw_law hD_sq
  obtain ⟨_, _, h2_x, _⟩ :=
    linearStateTerm_integrable_and_summable_norm P A_K hγ0 hγ1 hAK hw_law hD_sq x
  obtain ⟨_, _, h2_Ax, _⟩ :=
    linearStateTerm_integrable_and_summable_norm P A_K hγ0 hγ1 hAK hw_law hD_sq (A_K *ᵥ x)
  obtain ⟨_, _, h3, _⟩ := crossNoiseTerm_integrable_and_summable_norm P A_K hγ0 hγ1 hAK hw_law hD_sq
  obtain ⟨M, _, ρ, hρ_mem, hpow⟩ := isSchurStable_iff_exists_mulVec_norm_bound.mp hAK
  have hρ0 : 0 ≤ ρ := hρ_mem.1.le
  have hρ1 : ρ < 1 := hρ_mem.2
  set σ₂ : ℝ := ∫ v : n → ℝ, v ⬝ᵥ v ∂D
  obtain ⟨hv₀_sq_int, hv₀_sq_eq⟩ := hasLaw_dotProduct_integrable_and_eq hv₀_law hD_sq
  have hw_sq : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ ∧ (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) = σ₂ :=
    fun k ↦ hasLaw_dotProduct_integrable_and_eq (hw_law k) hD_sq
  have h2_v₀ : ∀ᵐ ω ∂μ, Summable (linearStateTerm P A_K γ (fun k ↦ w k ω) (v₀ ω)) := by
    set F : ℕ → Ω → ℝ := fun k ω ↦ linearStateTerm P A_K γ (fun j ↦ w j ω) (v₀ ω) k
    have hF_meas : ∀ k, AEMeasurable (F k) μ := fun k ↦ by
      have heq : F k = fun ω ↦ γ ^ (k + 1) * (w k ω ⬝ᵥ (P *ᵥ ((A_K ^ (k + 1)) *ᵥ v₀ ω))) := by
        ext ω; exact linearStateTerm_def P A_K γ (fun j ↦ w j ω) (v₀ ω) k
      rw [heq]
      have hAv_meas : Measurable (fun u : n → ℝ ↦ (A_K ^ (k + 1)) *ᵥ u) := by
        rw [measurable_pi_iff]
        intro i
        simp only [mulVec, dotProduct]
        exact Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul (measurable_pi_apply j)
      have hAv : AEMeasurable (fun ω ↦ (A_K ^ (k + 1)) *ᵥ v₀ ω) μ :=
        hAv_meas.comp_aemeasurable hv₀_law.aemeasurable
      exact (aemeasurable_dotProduct_mulVec P (hw_law k).aemeasurable hAv).const_mul _
    have hF_pt : ∀ k ω,
        |F k ω| ≤ (γ ^ (k + 1) * (M * ‖P‖ * ρ ^ (k + 1) / 2)) *
          (w k ω ⬝ᵥ w k ω + v₀ ω ⬝ᵥ v₀ ω) := fun k ω ↦ by
      dsimp [F]
      rw [linearStateTerm_def, abs_mul, abs_of_nonneg (pow_nonneg hγ0 _)]
      have hdot := (abs_dotProduct_mulVec_le P (w k ω) ((A_K ^ (k + 1)) *ᵥ v₀ ω)).trans
        (mul_le_mul_of_nonneg_left (hpow (k + 1) (v₀ ω))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      have ham : ‖WithLp.toLp 2 (w k ω)‖ * ‖WithLp.toLp 2 (v₀ ω)‖ ≤
          (w k ω ⬝ᵥ w k ω + v₀ ω ⬝ᵥ v₀ ω) / 2 := by
        rw [← norm_toLp_sq_eq_dotProduct, ← norm_toLp_sq_eq_dotProduct]
        nlinarith [sq_nonneg (‖WithLp.toLp 2 (w k ω)‖ - ‖WithLp.toLp 2 (v₀ ω)‖)]
      calc γ ^ (k + 1) * |w k ω ⬝ᵥ (P *ᵥ ((A_K ^ (k + 1)) *ᵥ v₀ ω))|
          ≤ γ ^ (k + 1) * (M * ‖P‖ * ρ ^ (k + 1)) *
              (‖WithLp.toLp 2 (w k ω)‖ * ‖WithLp.toLp 2 (v₀ ω)‖) := by
            nlinarith [pow_nonneg hγ0 (k + 1)]
        _ ≤ γ ^ (k + 1) * (M * ‖P‖ * ρ ^ (k + 1)) *
              ((w k ω ⬝ᵥ w k ω + v₀ ω ⬝ᵥ v₀ ω) / 2) :=
            mul_le_mul_of_nonneg_left ham (by positivity)
        _ = (γ ^ (k + 1) * (M * ‖P‖ * ρ ^ (k + 1) / 2)) *
              (w k ω ⬝ᵥ w k ω + v₀ ω ⬝ᵥ v₀ ω) := by ring
    have hF_int : ∀ k, Integrable (F k) μ := fun k ↦
      (((hw_sq k).1.add hv₀_sq_int).const_mul _).mono' (hF_meas k).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ Real.norm_eq_abs _ ▸ hF_pt k ω)
    set c : ℝ := γ * M * ρ * ‖P‖ * σ₂
    have hF_le : ∀ k, (∫ ω, |F k ω| ∂μ) ≤ (γ * ρ) ^ k * c := fun k ↦ by
      calc (∫ ω, |F k ω| ∂μ)
          ≤ ∫ ω, (γ ^ (k + 1) * (M * ‖P‖ * ρ ^ (k + 1) / 2)) *
              (w k ω ⬝ᵥ w k ω + v₀ ω ⬝ᵥ v₀ ω) ∂μ :=
            integral_mono_ae (hF_int k).abs (((hw_sq k).1.add hv₀_sq_int).const_mul _)
              (Eventually.of_forall (hF_pt k))
        _ = (γ ^ (k + 1) * (M * ‖P‖ * ρ ^ (k + 1) / 2)) * (σ₂ + σ₂) := by
            rw [integral_const_mul, integral_add (hw_sq k).1 hv₀_sq_int, (hw_sq k).2, hv₀_sq_eq]
        _ = (γ * ρ) ^ k * c := by dsimp [c]; rw [mul_pow, pow_succ, pow_succ]; ring
    have hγρ0 : 0 ≤ γ * ρ := mul_nonneg hγ0 hρ0
    have hγρ1 : γ * ρ < 1 := by
      calc γ * ρ ≤ γ * 1 := mul_le_mul_of_nonneg_left hρ1.le hγ0
        _ < 1 := by linarith
    have hb : Summable (fun k : ℕ ↦ (γ * ρ) ^ k * c) :=
      (summable_geometric_of_lt_one hγρ0 hγρ1).mul_right c
    exact (ae_summable_and_integral_abs_tsum_le hF_int hF_le hb).2.1
  exact ⟨h1, h2_x, h2_Ax, h2_v₀, h3⟩

/-- **Theorem 1 (`3_Main.tex` lines 15–22, `\eqref{eq:dist_func}` & `\eqref{eq:rv:bellman}`),
from explicit series summability**:
Given almost-sure summability of the component series of $G^K(A_K x + v_0)$, $G^K(x)$ satisfies
the distributional Bellman equation `\eqref{eq:rv:bellman}`. -/
theorem returnExact_distributional_bellman_fixed_point_of_ae_summable
    {μ : Measure Ω} {D : Measure (n → ℝ)}
    {Q_K P A_K : Matrix n n ℝ} {γ : ℝ}
    (hPsymm : P.IsSymm) (hLyap : IsDiscountedLyapunovSol Q_K A_K γ P)
    {v₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ}
    (hv₀_law : HasLaw v₀ D μ) (hw_law : ∀ k, HasLaw (w k) D μ)
    (hξ_indep : iIndepFun (fun k ω ↦ prependDisturbance (v₀ ω) (fun t ↦ w t ω) k) μ)
    (x : n → ℝ)
    (h1 : ∀ᵐ ω ∂μ, Summable (quadNoiseTerm P γ (fun k ↦ w k ω)))
    (h2x : ∀ᵐ ω ∂μ, Summable (linearStateTerm P A_K γ (fun k ↦ w k ω) (A_K *ᵥ x)))
    (h2v : ∀ᵐ ω ∂μ, Summable (linearStateTerm P A_K γ (fun k ↦ w k ω) (v₀ ω)))
    (h3 : ∀ᵐ ω ∂μ, Summable (crossNoiseTerm P A_K γ (fun k ↦ w k ω))) :
    IdentDistrib (returnExact P A_K γ w x) (bellmanRHS Q_K P A_K γ v₀ w x) μ μ := by
  have hseq := identDistrib_seq_prependDisturbance hv₀_law hw_law hξ_indep
  have hcomp :
      IdentDistrib (returnExact P A_K γ w x)
        (fun ω ↦ returnExactPath P A_K γ
          (prependDisturbance (v₀ ω) (fun t ↦ w t ω)) x) μ μ := by
    rw [returnExact_def]
    exact hseq.comp (measurable_returnExactPath_seq P A_K γ x)
  have hae :
      (fun ω ↦ returnExactPath P A_K γ
          (prependDisturbance (v₀ ω) (fun t ↦ w t ω)) x) =ᵐ[μ]
        bellmanRHS Q_K P A_K γ v₀ w x := by
    filter_upwards [h1, h2x, h2v, h3] with ω h1ω h2xω h2vω h3ω
    rw [bellmanRHS_apply]
    exact (bellmanRHS_returnExactPath_eq_prependDisturbance hPsymm hLyap
      (v₀ ω) (fun k ↦ w k ω) x h1ω h2xω h2vω h3ω).2.symm
  exact hcomp.trans (IdentDistrib.of_ae_eq hcomp.aemeasurable_snd hae)

/-- **Theorem 1 (`3_Main.tex` lines 15–22, `\eqref{eq:dist_func}` & `\eqref{eq:rv:bellman}`)**:
Suppose $K$ is stabilizing (`A_K.IsSchurStable`), $\gamma \in [0, 1)$, $P$ is symmetric and solves
the discounted Lyapunov / algebraic Riccati equation $P = Q_K + \gamma A_K^\top P A_K$
(`IsDiscountedLyapunovSol Q_K A_K γ P`), and the disturbances $v_0, \{w_k\}_{k \in \mathbb{N}}$
are i.i.d. sampled from $\mathcal{D}$ with finite second moment
$\int v^\top v\,d\mathcal{D}(v) < \infty$. Then $G^K(x)$ (`returnExact`) is a fixed-point
solution to the distributional Bellman equation `\eqref{eq:rv:bellman}`:
$$G^K(x) \stackrel{D}{=} x^\top Q_K x + \gamma G^K(A_K x + v_0).$$ -/
theorem returnExact_distributional_bellman_fixed_point
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Measure (n → ℝ)}
    {Q_K P A_K : Matrix n n ℝ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hPsymm : P.IsSymm) (hLyap : IsDiscountedLyapunovSol Q_K A_K γ P)
    (hAK : A_K.IsSchurStable)
    {v₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ}
    (hv₀_law : HasLaw v₀ D μ) (hw_law : ∀ k, HasLaw (w k) D μ)
    (hξ_indep : iIndepFun (fun k ω ↦ prependDisturbance (v₀ ω) (fun t ↦ w t ω) k) μ)
    (hD_sq : Integrable (fun v : n → ℝ ↦ v ⬝ᵥ v) D) (x : n → ℝ) :
    IdentDistrib (returnExact P A_K γ w x) (bellmanRHS Q_K P A_K γ v₀ w x) μ μ := by
  obtain ⟨h1, _, h2x, h2v, h3⟩ := ae_summable_returnExact_of_isSchurStable
    hγ0 hγ1 hAK hv₀_law hw_law hD_sq x
  exact returnExact_distributional_bellman_fixed_point_of_ae_summable
    hPsymm hLyap hv₀_law hw_law hξ_indep x h1 h2x h2v h3

/-- **Finite-horizon distributional Bellman identity**: without any infinite-series summability
assumptions, if $P$ is symmetric and solves $P = Q_K + \gamma A_K^\top P A_K$ and
$v_0, w_0, w_1, \dots$ are i.i.d. with law $D$, then for every $N \in \mathbb{N}$,
$$G^K_{N+1}(x) \stackrel{D}{=} x^\top Q_K x + \gamma G^K_N(A_K x + v_0).$$ -/
theorem returnApprox_distributional_bellman_step
    {μ : Measure Ω} {D : Measure (n → ℝ)}
    {Q_K P A_K : Matrix n n ℝ} {γ : ℝ}
    (hPsymm : P.IsSymm) (hLyap : IsDiscountedLyapunovSol Q_K A_K γ P)
    {v₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ}
    (hv₀_law : HasLaw v₀ D μ) (hw_law : ∀ k, HasLaw (w k) D μ)
    (hξ_indep : iIndepFun (fun k ω ↦ prependDisturbance (v₀ ω) (fun t ↦ w t ω) k) μ)
    (x : n → ℝ) (N : ℕ) :
    IdentDistrib (returnApprox P A_K γ (N + 1) w x)
      (fun ω ↦ x ⬝ᵥ (Q_K *ᵥ x) + γ * returnApprox P A_K γ N w (A_K *ᵥ x + v₀ ω) ω) μ μ := by
  have hseq := identDistrib_seq_prependDisturbance hv₀_law hw_law hξ_indep
  have hcomp :
      IdentDistrib (returnApprox P A_K γ (N + 1) w x)
        (fun ω ↦ returnApproxPath P A_K γ (N + 1)
          (prependDisturbance (v₀ ω) (fun t ↦ w t ω)) x) μ μ := by
    rw [returnApprox_def]
    exact hseq.comp (measurable_returnApproxPath_seq P A_K γ (N + 1) x)
  have hpt :
      (fun ω ↦ returnApproxPath P A_K γ (N + 1)
          (prependDisturbance (v₀ ω) (fun t ↦ w t ω)) x) =
        fun ω ↦ x ⬝ᵥ (Q_K *ᵥ x) + γ * returnApprox P A_K γ N w (A_K *ᵥ x + v₀ ω) ω := by
    ext ω
    rw [returnApprox_apply]
    exact (bellmanRHS_returnApproxPath_eq_prependDisturbance hPsymm hLyap
      (v₀ ω) (fun k ↦ w k ω) x N).symm
  rwa [hpt] at hcomp

end DistributionalBellmanTheorem

end Papers.arxiv_2303_13657
