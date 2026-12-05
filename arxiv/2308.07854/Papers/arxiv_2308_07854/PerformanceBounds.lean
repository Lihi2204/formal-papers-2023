module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentina Breschi, Simone Formentin,
   Alberto Leva, "Model predictive control with dynamic move blocking", arXiv:2308.07854 (v1),
   https://arxiv.org/abs/2308.07854. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2308_07854.DMBProperties
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Optimization.Control.ModelPredictiveControl.SetLyapunov
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Performance Bounds and Asymptotic Stability for MPC-DMB (`arXiv:2308.07854v1`)

Formalizes the infinite-horizon performance bounds, blocking-horizon constraints, and asymptotic
stability results of Section 3.1 of Breschi, Formentin, and Leva,
*Model predictive control with dynamic move blocking* (`arXiv:2308.07854v1`):

- **Proposition 1** (Grüne & Rantzer 2008): Lyapunov decrease implies suboptimality
  `α V_∞(x) ≤ α V_∞^{μ̃}(x) ≤ Ṽ(x)`.
- **Lemma 4**: finite-horizon increment bound implies reduced-horizon
  Lyapunov decrease and `α V_∞^{μ_{N_B}}(x_{N_B}) ≤ V_{N - N_B}(x_{N_B})`.
- **Proposition 2** (`\label{proposition2}`, repaired): sharp Grüne–Rantzer shrinking inequality
  `η_sharp(γ, N - N_B) V_{N - N_B}(x) ≤ V_{N - N_B - 1}(x)` for all `γ > 0`, together with the
  paper's `η(γ, N - N_B)` bound for `γ ≥ 1` (both in general horizon `M` and instantiated at
  `M = N - N_B` and `x_{N_B}`; see `Counterexamples.lean` and `README.md` for `0 < γ < 1`).
- **Remark 5** (Grüne & Rantzer 2008, Proposition 4.7): verification of Assumption 1
  (`GruneValueBound`) from stage-cost lower bounds and finite-horizon controllability
  (`gruneValueBound_of_controllability`), as well as exponential controllability
  (`gruneValueBound_of_exp_controllability`, `exists_gruneValueBound_of_exp_controllability`).
- **Theorem 1**: infinite-horizon performance bounds (eqs. (35)–(36)),
  unconditional global attractivity (`thm_global_attractivity`), continuity of `V_M` at `A`
  derived from stage-cost continuity (`optValue_le_mul_optValue_one`,
  `optValue_tendsto_zero_of_stageCost_continuousAt`, `optValue_tendsto_zero_of_continuous`), and
  global asymptotic stability (`thm_asymptotic_stability`, `thm_isDiscreteSetAsympStableOn`,
  `thm_asymptotic_stability_of_continuous`, `thm_isDiscreteSetAsympStableOn_of_continuous`) of a
  compact target set `A` for the reduced-horizon law `μ_{N - N_B}`.
- **Lemma 5** (Further constraining `N_B`): exact logarithmic characterization (eq. (38)) of the
  stability threshold `(γ + 1)^{N - N_B - 2} > γ^{N - N_B}`.
- **Theorem 2** (`\label{thm2}`, repaired): unconditional MPC-DMB suboptimality bound in terms of
  `V_∞(x_{N_B})` and `δ(x)`, plus recovery of eq. (39) under `V_∞(x_{N_B}) ≤ V_∞(x)` (see
  `Counterexamples.lean` and `README.md`).

## Main declarations

- `Papers.arxiv_2308_07854.prop_grune_lyapunov_bound`
- `Papers.arxiv_2308_07854.prop_grune_lyapunov_bound_real`
- `Papers.arxiv_2308_07854.lemma_infinite_vs_reduced_horizon`
- `Papers.arxiv_2308_07854.prop_value_function_shrinking_sharp`
- `Papers.arxiv_2308_07854.prop_value_function_shrinking_etaSharp`
- `Papers.arxiv_2308_07854.prop_value_function_shrinking_of_one_le`
- `Papers.arxiv_2308_07854.prop_value_function_shrinking_dmb`
- `Papers.arxiv_2308_07854.prop_value_function_shrinking_dmb_of_one_le`
- `Papers.arxiv_2308_07854.gruneValueBound_of_controllability`
- `Papers.arxiv_2308_07854.gruneValueBound_of_exp_controllability`
- `Papers.arxiv_2308_07854.exists_gruneValueBound_of_exp_controllability`
- `Papers.arxiv_2308_07854.delta_optValue_succ_le`
- `Papers.arxiv_2308_07854.thm_reduced_horizon_suboptimality`
- `Papers.arxiv_2308_07854.thm_reduced_horizon_relative_bound`
- `Papers.arxiv_2308_07854.thm_global_attractivity`
- `Papers.arxiv_2308_07854.thm_asymptotic_stability`
- `Papers.arxiv_2308_07854.thm_isDiscreteSetAsympStableOn`
- `Papers.arxiv_2308_07854.optValue_le_mul_optValue_one`
- `Papers.arxiv_2308_07854.optValue_tendsto_zero_of_stageCost_continuousAt`
- `Papers.arxiv_2308_07854.optValue_tendsto_zero_of_continuous`
- `Papers.arxiv_2308_07854.thm_asymptotic_stability_of_continuous`
- `Papers.arxiv_2308_07854.thm_isDiscreteSetAsympStableOn_of_continuous`
- `Papers.arxiv_2308_07854.lemma_blocking_horizon_upper_bound`
- `Papers.arxiv_2308_07854.thm_dmb_suboptimality_unconditional`
- `Papers.arxiv_2308_07854.thm_dmb_suboptimality_of_value_nonincreasing`
-/

@[expose] public section

namespace Papers.arxiv_2308_07854

open scoped ENNReal
open Filter Topology
open PaperLib

section GruneLyapunov

variable {X U : Type*}

/-- Telescoping partial-sum bound from a Lyapunov decrease inequality. -/
private lemma lyapunov_partial_sum_le {f : X → U → X} {ℓ : X → U → ℝ} {μ : X → U} {V : X → ℝ}
    {α : ℝ} (hV_nonneg : ∀ y, 0 ≤ V y)
    (hdec : ∀ y, V (f y (μ y)) + α * ℓ y (μ y) ≤ V y) (x : X) (K : ℕ) :
    α * ∑ k ∈ Finset.range K, ℓ (closedLoopState f μ x k) (μ (closedLoopState f μ x k)) ≤
      V x := by
  suffices h :
      α * ∑ k ∈ Finset.range K, ℓ (closedLoopState f μ x k) (μ (closedLoopState f μ x k)) +
        V (closedLoopState f μ x K) ≤ V x by
    linarith [hV_nonneg (closedLoopState f μ x K)]
  induction K with
  | zero => simp [closedLoopState_zero]
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, closedLoopState_succ]
    have hk := hdec (closedLoopState f μ x K)
    linarith

/-- **Proposition 1** (Grüne & Rantzer 2008, eqs. (25)–(26)): if `Ṽ : X → ℝ` is nonnegative and
satisfies `Ṽ(x) ≥ Ṽ(f(x, μ̃(x))) + α ℓ(x, μ̃(x))` for some `α ≥ 0` and all `x ∈ X`, then
`α V_∞(x) ≤ α V_∞^{μ̃}(x) ≤ Ṽ(x)` in `ℝ≥0∞`. -/
theorem prop_grune_lyapunov_bound {f : X → U → X} {ℓ : X → U → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u)
    {μ : X → U} {V : X → ℝ} {α : ℝ} (hα : 0 ≤ α) (hV_nonneg : ∀ y, 0 ≤ V y)
    (hdec : ∀ y, V (f y (μ y)) + α * ℓ y (μ y) ≤ V y) (x : X) :
    ENNReal.ofReal α * infOptValue f ℓ x ≤ ENNReal.ofReal α * closedLoopInfCost f ℓ μ x ∧
      ENNReal.ofReal α * closedLoopInfCost f ℓ μ x ≤ ENNReal.ofReal (V x) := by
  refine ⟨mul_le_mul_right (infOptValue_le_closedLoopInfCost f ℓ μ x) _, ?_⟩
  rw [closedLoopInfCost_def, ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
  refine iSup_le fun K ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hℓ _ _), ← ENNReal.ofReal_mul hα]
  exact ENNReal.ofReal_le_ofReal (lyapunov_partial_sum_le hV_nonneg hdec x K)

/-- Real-valued corollary of **Proposition 1** when `0 < α`: proves finiteness and summability
of the infinite-horizon costs and yields `α V_∞(x) ≤ α V_∞^{μ̃}(x) ≤ Ṽ(x)` in `ℝ`. -/
theorem prop_grune_lyapunov_bound_real {f : X → U → X} {ℓ : X → U → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u)
    {μ : X → U} {V : X → ℝ} {α : ℝ} (hα : 0 < α) (hV_nonneg : ∀ y, 0 ≤ V y)
    (hdec : ∀ y, V (f y (μ y)) + α * ℓ y (μ y) ≤ V y) (x : X) :
    closedLoopInfCost f ℓ μ x ≠ ⊤ ∧
      infOptValue f ℓ x ≠ ⊤ ∧
      α * (infOptValue f ℓ x).toReal ≤ α * (closedLoopInfCost f ℓ μ x).toReal ∧
      α * (closedLoopInfCost f ℓ μ x).toReal ≤ V x := by
  have ⟨h1, h2⟩ := prop_grune_lyapunov_bound hℓ hα.le hV_nonneg hdec x
  have hα_ne : ENNReal.ofReal α ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hmul_ne_top : ENNReal.ofReal α * closedLoopInfCost f ℓ μ x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
  have hcl_fin : closedLoopInfCost f ℓ μ x ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top hα_ne] at hmul_ne_top
    exact hmul_ne_top rfl
  have hinf_fin : infOptValue f ℓ x ≠ ⊤ :=
    ne_top_of_le_ne_top hcl_fin (infOptValue_le_closedLoopInfCost f ℓ μ x)
  refine ⟨hcl_fin, hinf_fin, ?_, ?_⟩
  · have hle : (infOptValue f ℓ x).toReal ≤ (closedLoopInfCost f ℓ μ x).toReal :=
      ENNReal.toReal_mono hcl_fin (infOptValue_le_closedLoopInfCost f ℓ μ x)
    exact mul_le_mul_of_nonneg_left hle hα.le
  · have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.le, ENNReal.toReal_ofReal (hV_nonneg x)] at htr
    exact htr

/-- **Lemma 4** (`\label{eq:key_lemma}`, Infinite vs reduced horizon value functions): if
`μ_red` is a receding-horizon feedback law for horizon `N - N_B ≥ 1` and
`V_{N - N_B}(y⁺) - V_{N - N_B - 1}(y⁺) ≤ (1 - α) ℓ(y, μ_red(y))` holds for all `y ∈ X` with
`α ∈ [0, 1]`, then `V_{N - N_B}` satisfies the Lyapunov decrease inequality (eq. (25)) and
`α V_∞^{μ_red}(x_{N_B}) ≤ V_{N - N_B}(x_{N_B})` (eq. (28)). -/
theorem lemma_infinite_vs_reduced_horizon {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {N N_B : ℕ} {u_tilde : ℕ → U} {μ_red : X → U} {α : ℝ}
    (hα : 0 ≤ α) (hμ : IsRHFeedback f ℓ (N - N_B) μ_red)
    (hcond : ∀ y : X,
      optValue f ℓ (N - N_B) (f y (μ_red y)) - optValue f ℓ (N - N_B - 1) (f y (μ_red y)) ≤
        (1 - α) * ℓ y (μ_red y)) (x : X) :
    (∀ y : X,
      optValue f ℓ (N - N_B) (f y (μ_red y)) + α * ℓ y (μ_red y) ≤
        optValue f ℓ (N - N_B) y) ∧
      ENNReal.ofReal α * closedLoopInfCost f ℓ μ_red (predictedState f N N_B u_tilde x) ≤
        ENNReal.ofReal (optValue f ℓ (N - N_B) (predictedState f N N_B u_tilde x)) := by
  have hdec : ∀ y : X,
      optValue f ℓ (N - N_B) (f y (μ_red y)) + α * ℓ y (μ_red y) ≤
        optValue f ℓ (N - N_B) y := by
    intro y
    have hbell := hμ y
    have hc := hcond y
    linarith
  refine ⟨hdec, (prop_grune_lyapunov_bound hℓ hα (optValue_nonneg hℓ (N - N_B)) hdec
    (predictedState f N N_B u_tilde x)).2⟩

end GruneLyapunov

section ShrinkingAndTheorem1

variable {X U : Type*}

/-- Core inductive increment bound for **Proposition 2** (Grüne & Rantzer 2008, Proposition 4.4):
for any `M ≥ 2`, `γ > 0`, receding-horizon feedback family `μ` on horizons `2, ..., M - 1`, and
Assumption 1 (`GruneValueBound`),
`V_M(x) - V_{M - 1}(x) ≤ (γ^{M - 1} / (γ + 1)^{M - 2}) V_{M - 1}(x)`. -/
theorem prop_value_function_shrinking_sharp [Nonempty U] {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {M : ℕ} (hM : 2 ≤ M) {μ : ℕ → X → U} {γ : ℝ} (hγ : 0 < γ)
    (hRH : ∀ k, 2 ≤ k → k ≤ M - 1 → IsRHFeedback f ℓ k (μ k))
    (hG : GruneValueBound f ℓ (M - 1) μ γ) (x : X) :
    optValue f ℓ M x - optValue f ℓ (M - 1) x ≤
      γ ^ (M - 1) / (γ + 1) ^ (M - 2) * optValue f ℓ (M - 1) x := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
  have hγ1 : 0 < γ + 1 := by linarith
  induction m generalizing x with
  | zero =>
    simp only [Nat.zero_add, Nat.reduceSub, pow_one, pow_zero, div_one]
    linarith [hG.1 x]
  | succ m ih =>
    have hRH_sub : ∀ k, 2 ≤ k → k ≤ m + 1 → IsRHFeedback f ℓ k (μ k) := fun k hk1 hk2 ↦
      hRH k hk1 (by omega)
    have hG_sub : GruneValueBound f ℓ (m + 1) μ γ :=
      ⟨hG.1, fun k hk1 hk2 y ↦ hG.2 k hk1 (by omega) y⟩
    have hbell_eq : optValue f ℓ (m + 2) x =
        ℓ x (μ (m + 2) x) + optValue f ℓ (m + 1) (f x (μ (m + 2) x)) := by
      have h := hRH (m + 2) (by omega) (by omega) x
      simpa using h
    have hbell_le : optValue f ℓ (m + 3) x ≤
        ℓ x (μ (m + 2) x) + optValue f ℓ (m + 2) (f x (μ (m + 2) x)) :=
      optValue_succ_le hℓ (m + 2) x (μ (m + 2) x)
    have hih := ih (f x (μ (m + 2) x)) (by omega) hRH_sub hG_sub
    have hGtop : optValue f ℓ (m + 2) x ≤ (γ + 1) * ℓ x (μ (m + 2) x) :=
      hG.2 (m + 2) (by omega) (by omega) x
    have hnext_le : optValue f ℓ (m + 1) (f x (μ (m + 2) x)) ≤
        γ / (γ + 1) * optValue f ℓ (m + 2) x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ1]
      nlinarith
    have hcoeff_nonneg : 0 ≤ γ ^ (m + 1) / (γ + 1) ^ m :=
      div_nonneg (pow_nonneg hγ.le _) (pow_nonneg hγ1.le _)
    have hstep1 : optValue f ℓ (m + 3) x - optValue f ℓ (m + 2) x ≤
        optValue f ℓ (m + 2) (f x (μ (m + 2) x)) - optValue f ℓ (m + 1) (f x (μ (m + 2) x)) := by
      linarith
    have hstep2 :
        γ ^ (m + 1) / (γ + 1) ^ m * optValue f ℓ (m + 1) (f x (μ (m + 2) x)) ≤
          γ ^ (m + 1) / (γ + 1) ^ m * (γ / (γ + 1) * optValue f ℓ (m + 2) x) :=
      mul_le_mul_of_nonneg_left hnext_le hcoeff_nonneg
    have hpow : γ ^ (m + 1) / (γ + 1) ^ m * (γ / (γ + 1)) =
        γ ^ (m + 2) / (γ + 1) ^ (m + 1) := by
      rw [div_mul_div_comm, ← pow_succ, ← pow_succ]
    have hsub1 : m + 1 + 2 - 1 = m + 2 := by omega
    have hsub2 : m + 1 + 2 - 2 = m + 1 := by omega
    have hsub3 : m + 2 - 1 = m + 1 := by omega
    have hsub4 : m + 2 - 2 = m := by omega
    rw [hsub1, hsub2]
    rw [hsub3, hsub4] at hih
    calc
      optValue f ℓ (m + 1 + 2) x - optValue f ℓ (m + 2) x
          ≤ optValue f ℓ (m + 2) (f x (μ (m + 2) x)) -
              optValue f ℓ (m + 1) (f x (μ (m + 2) x)) := hstep1
      _ ≤ γ ^ (m + 1) / (γ + 1) ^ m * optValue f ℓ (m + 1) (f x (μ (m + 2) x)) := hih
      _ ≤ γ ^ (m + 1) / (γ + 1) ^ m * (γ / (γ + 1) * optValue f ℓ (m + 2) x) := hstep2
      _ = γ ^ (m + 2) / (γ + 1) ^ (m + 1) * optValue f ℓ (m + 2) x := by
        rw [← mul_assoc, hpow]

/-- **Proposition 2 (repaired sharp form)**: for `M ≥ 2` and any `γ > 0`,
`η_sharp(γ, M) * V_M(x) ≤ V_{M - 1}(x)` where
`η_sharp(γ, M) = (γ + 1)^{M - 2} / ((γ + 1)^{M - 2} + γ^{M - 1})`. -/
theorem prop_value_function_shrinking_etaSharp [Nonempty U] {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {M : ℕ} (hM : 2 ≤ M) {μ : ℕ → X → U} {γ : ℝ} (hγ : 0 < γ)
    (hRH : ∀ k, 2 ≤ k → k ≤ M - 1 → IsRHFeedback f ℓ k (μ k))
    (hG : GruneValueBound f ℓ (M - 1) μ γ) (x : X) :
    etaSharp γ M * optValue f ℓ M x ≤ optValue f ℓ (M - 1) x := by
  have hγ1 : 0 < γ + 1 := by linarith
  have hpow1 : 0 < (γ + 1) ^ (M - 2) := pow_pos hγ1 _
  have hpow2 : 0 < γ ^ (M - 1) := pow_pos hγ _
  have hden : 0 < (γ + 1) ^ (M - 2) + γ ^ (M - 1) := by linarith
  have hinc := prop_value_function_shrinking_sharp hℓ hM hγ hRH hG x
  rw [etaSharp_def, div_mul_eq_mul_div, div_le_iff₀ hden]
  have hmul := mul_le_mul_of_nonneg_left hinc hpow1.le
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hpow1.ne'] at hmul
  linarith

/-- **Proposition 2 (paper's `η(γ, M)` form when `γ ≥ 1`)**: when `1 ≤ γ`, `γ^{M - 1} ≤ γ^M`,
so the paper's stated bound `η(γ, M) * V_M(x) ≤ V_{M - 1}(x)` holds. (For `0 < γ < 1`, this
bound fails; see `Counterexamples.lean` and `README.md`.) -/
theorem prop_value_function_shrinking_of_one_le [Nonempty U] {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {M : ℕ} (hM : 2 ≤ M) {μ : ℕ → X → U} {γ : ℝ} (hγ1 : 1 ≤ γ)
    (hRH : ∀ k, 2 ≤ k → k ≤ M - 1 → IsRHFeedback f ℓ k (μ k))
    (hG : GruneValueBound f ℓ (M - 1) μ γ) (x : X) :
    etaPaper γ M * optValue f ℓ M x ≤ optValue f ℓ (M - 1) x := by
  have hγ : 0 < γ := by linarith
  have hpow_le : γ ^ (M - 1) ≤ γ ^ M := pow_le_pow_right₀ hγ1 (Nat.sub_le M 1)
  have hpow1 : 0 < (γ + 1) ^ (M - 2) := pow_pos (by linarith) _
  have hden1 : 0 < (γ + 1) ^ (M - 2) + γ ^ (M - 1) := by positivity
  have hden2 : (γ + 1) ^ (M - 2) + γ ^ (M - 1) ≤ (γ + 1) ^ (M - 2) + γ ^ M := by linarith
  have heta : etaPaper γ M ≤ etaSharp γ M :=
    div_le_div_of_nonneg_left hpow1.le hden1 hden2
  calc
    etaPaper γ M * optValue f ℓ M x ≤ etaSharp γ M * optValue f ℓ M x :=
      mul_le_mul_of_nonneg_right heta (optValue_nonneg hℓ M x)
    _ ≤ optValue f ℓ (M - 1) x :=
      prop_value_function_shrinking_etaSharp hℓ hM hγ hRH hG x

/-- **Proposition 2 (`\label{proposition2}`, eq. (31), sharp form at `M = N - N_B` and `x_{N_B}`)**:
for `N_B + 2 ≤ N` and any `γ > 0`,
`η_sharp(γ, N - N_B) * V_{N - N_B}(x_{N_B}) ≤ V_{N - N_B - 1}(x_{N_B})`. -/
theorem prop_value_function_shrinking_dmb [Nonempty U] {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {N N_B : ℕ} (hNB : N_B + 2 ≤ N) {u_tilde : ℕ → U}
    {μ : ℕ → X → U} {γ : ℝ} (hγ : 0 < γ)
    (hRH : ∀ k, 2 ≤ k → k ≤ N - N_B - 1 → IsRHFeedback f ℓ k (μ k))
    (hG : GruneValueBound f ℓ (N - N_B - 1) μ γ) (x : X) :
    etaSharp γ (N - N_B) * optValue f ℓ (N - N_B) (predictedState f N N_B u_tilde x) ≤
      optValue f ℓ (N - N_B - 1) (predictedState f N N_B u_tilde x) :=
  prop_value_function_shrinking_etaSharp hℓ (by omega) hγ hRH hG (predictedState f N N_B u_tilde x)

/-- **Proposition 2 (`\label{proposition2}`, eq. (31), paper's `η(γ, N - N_B)` form when `γ ≥ 1`)**:
for `N_B + 2 ≤ N` and `1 ≤ γ`,
`η(γ, N - N_B) * V_{N - N_B}(x_{N_B}) ≤ V_{N - N_B - 1}(x_{N_B})`. -/
theorem prop_value_function_shrinking_dmb_of_one_le [Nonempty U] {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {N N_B : ℕ} (hNB : N_B + 2 ≤ N) {u_tilde : ℕ → U}
    {μ : ℕ → X → U} {γ : ℝ} (hγ1 : 1 ≤ γ)
    (hRH : ∀ k, 2 ≤ k → k ≤ N - N_B - 1 → IsRHFeedback f ℓ k (μ k))
    (hG : GruneValueBound f ℓ (N - N_B - 1) μ γ) (x : X) :
    etaPaper γ (N - N_B) * optValue f ℓ (N - N_B) (predictedState f N N_B u_tilde x) ≤
      optValue f ℓ (N - N_B - 1) (predictedState f N N_B u_tilde x) :=
  prop_value_function_shrinking_of_one_le hℓ (by omega) hγ1 hRH hG
    (predictedState f N N_B u_tilde x)

/-- **Remark 5** (`sections/03-DMB-MPC.tex:272-278`, Grüne & Rantzer 2008, Proposition 4.7):
if the running cost satisfies `α W(x) ≤ ℓ(x, u)` and every state admits a `k`-step control
sequence with cost at most `C (α W(x))` for `1 ≤ k ≤ M`, then Assumption 1 (`GruneValueBound`)
holds with growth parameter `γ = C - 1`. -/
theorem gruneValueBound_of_controllability {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {M : ℕ} (hM : 2 ≤ M) {α C : ℝ} (hC : 1 < C) {W : X → ℝ}
    (h_low : ∀ x u, α * W x ≤ ℓ x u)
    (h_ctrl : ∀ k, 1 ≤ k → k ≤ M → ∀ x : X, ∃ u : ℕ → U, finiteCost f ℓ k x u ≤ C * (α * W x))
    {μ : ℕ → X → U} (hμ : ∀ k, 2 ≤ k → k ≤ M → IsRHFeedback f ℓ k (μ k)) :
    GruneValueBound f ℓ M μ (C - 1) := by
  have hC_nonneg : 0 ≤ C := by linarith
  have hopt_le : ∀ k, 1 ≤ k → k ≤ M → ∀ x : X, optValue f ℓ k x ≤ C * (α * W x) := by
    intro k hk1 hkM x
    obtain ⟨u, hu⟩ := h_ctrl k hk1 hkM x
    exact le_trans (optValue_le_finiteCost hℓ k x u) hu
  refine ⟨fun x ↦ ?_, fun k hk1 hkM x ↦ ?_⟩
  · have h1 : α * W x ≤ optValue f ℓ 1 x := by
      rw [optValue_one]
      refine le_csInf ⟨ℓ x (μ 2 x), μ 2 x, rfl⟩ ?_
      rintro _ ⟨u, rfl⟩
      exact h_low x u
    have h2 : optValue f ℓ 2 x ≤ C * (α * W x) := hopt_le 2 (by omega) hM x
    have hmul : C * (α * W x) ≤ C * optValue f ℓ 1 x :=
      mul_le_mul_of_nonneg_left h1 hC_nonneg
    linarith
  · have hbell := hμ k hk1 hkM x
    have hk : optValue f ℓ k x ≤ C * (α * W x) := hopt_le k (by omega) hkM x
    have hlow_k : α * W x ≤ ℓ x (μ k x) := h_low x (μ k x)
    have hrem : optValue f ℓ (k - 1) (f x (μ k x)) ≤ (C - 1) * ℓ x (μ k x) := by
      nlinarith
    linarith

/-- **Remark 5 (exponential controllability form)** (`sections/03-DMB-MPC.tex:272-278`,
Grüne & Rantzer 2008, Proposition 4.7): if `α W(x) ≤ ℓ(x, u)` (`α > 0`, `W ≥ 0`) and every
state admits a control sequence with exponentially decaying stage cost
`ℓ(x_u(k), u(k)) ≤ c σ^k W(x)` (`c > 0`, `0 ≤ σ < 1`) with `α (1 - σ) < c`, then
Assumption 1 (`GruneValueBound`) holds with `γ = c / (α (1 - σ)) - 1`. -/
theorem gruneValueBound_of_exp_controllability {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {M : ℕ} (hM : 2 ≤ M) {α : ℝ} (hα : 0 < α) {W : X → ℝ}
    (hW : ∀ x, 0 ≤ W x) (h_low : ∀ x u, α * W x ≤ ℓ x u) {c σ : ℝ} (hc : 0 < c)
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hC_gt : α * (1 - σ) < c)
    (h_exp : ∀ x : X, ∃ u : ℕ → U,
      ∀ k : ℕ, ℓ (openLoopState f x u k) (u k) ≤ c * σ ^ k * W x)
    {μ : ℕ → X → U} (hμ : ∀ k, 2 ≤ k → k ≤ M → IsRHFeedback f ℓ k (μ k)) :
    GruneValueBound f ℓ M μ (c / (α * (1 - σ)) - 1) := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ₁
  have hden : 0 < α * (1 - σ) := mul_pos hα h1σ
  have hC : 1 < c / (α * (1 - σ)) := (lt_div_iff₀ hden).mpr (by linarith)
  have h_ctrl : ∀ k, 1 ≤ k → k ≤ M →
      ∀ x : X, ∃ u : ℕ → U, finiteCost f ℓ k x u ≤ c / (α * (1 - σ)) * (α * W x) := by
    intro k _ _ x
    obtain ⟨u, hu⟩ := h_exp x
    refine ⟨u, ?_⟩
    have hgeom : ∑ j ∈ Finset.range k, σ ^ j ≤ (1 - σ)⁻¹ := by
      rw [← one_div, le_div_iff₀ h1σ, geom_sum_mul_neg]
      linarith [pow_nonneg hσ₀ k]
    have hsum_le : finiteCost f ℓ k x u ≤ c * W x * ∑ j ∈ Finset.range k, σ ^ j := by
      rw [finiteCost_def]
      calc
        ∑ j ∈ Finset.range k, ℓ (openLoopState f x u j) (u j)
            ≤ ∑ j ∈ Finset.range k, c * σ ^ j * W x := Finset.sum_le_sum fun j _ ↦ hu j
        _ = c * W x * ∑ j ∈ Finset.range k, σ ^ j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hcW : 0 ≤ c * W x := mul_nonneg hc.le (hW x)
    calc
      finiteCost f ℓ k x u ≤ c * W x * ∑ j ∈ Finset.range k, σ ^ j := hsum_le
      _ ≤ c * W x * (1 - σ)⁻¹ := mul_le_mul_of_nonneg_left hgeom hcW
      _ = c / (α * (1 - σ)) * (α * W x) := by field_simp [hα.ne', h1σ.ne']
  exact gruneValueBound_of_controllability hℓ hM hC h_low h_ctrl hμ

/-- **Remark 5 (existential exponential controllability form)**: under the exponential
controllability hypotheses of `gruneValueBound_of_exp_controllability` without `α (1 - σ) < c`,
there exists `γ > 0` satisfying `GruneValueBound f ℓ M μ γ`. -/
theorem exists_gruneValueBound_of_exp_controllability {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {M : ℕ} (hM : 2 ≤ M) {α : ℝ} (hα : 0 < α) {W : X → ℝ}
    (hW : ∀ x, 0 ≤ W x) (h_low : ∀ x u, α * W x ≤ ℓ x u) {c σ : ℝ} (hc : 0 < c)
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    (h_exp : ∀ x : X, ∃ u : ℕ → U,
      ∀ k : ℕ, ℓ (openLoopState f x u k) (u k) ≤ c * σ ^ k * W x)
    {μ : ℕ → X → U} (hμ : ∀ k, 2 ≤ k → k ≤ M → IsRHFeedback f ℓ k (μ k)) :
    ∃ γ > 0, GruneValueBound f ℓ M μ γ := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ₁
  have hden : 0 < α * (1 - σ) := mul_pos hα h1σ
  let c' : ℝ := max c (2 * α * (1 - σ))
  have hc' : 0 < c' := lt_of_lt_of_le hc (le_max_left _ _)
  have hC_gt : α * (1 - σ) < c' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have h_exp' : ∀ x : X, ∃ u : ℕ → U,
      ∀ k : ℕ, ℓ (openLoopState f x u k) (u k) ≤ c' * σ ^ k * W x := fun x ↦ by
    obtain ⟨u, hu⟩ := h_exp x
    refine ⟨u, fun k ↦ (hu k).trans ?_⟩
    have hnn : 0 ≤ σ ^ k * W x := mul_nonneg (pow_nonneg hσ₀ k) (hW x)
    have hmul : c * (σ ^ k * W x) ≤ c' * (σ ^ k * W x) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
    linarith
  refine ⟨c' / (α * (1 - σ)) - 1, sub_pos.mpr ((one_lt_div hden).mpr hC_gt),
    gruneValueBound_of_exp_controllability hℓ hM hα hW h_low hc' hσ₀ hσ₁ hC_gt h_exp' hμ⟩

/-- Key step of **Theorem 1** (eq. in proof of Theorem 1, `sections/03-DMB-MPC.tex:302-304`):
combining the sharp shrinking bound with `V_{M - 1}(f(x, μ_M(x))) ≤ γ ℓ(x, μ_M(x))` yields the
exact factor `γ^M / (γ + 1)^{M - 2}` for ALL `γ > 0`. -/
theorem delta_optValue_succ_le [Nonempty U] {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {M : ℕ} (hM : 2 ≤ M) {μ : ℕ → X → U} {γ : ℝ} (hγ : 0 < γ)
    (hRH : ∀ k, 2 ≤ k → k ≤ M → IsRHFeedback f ℓ k (μ k))
    (hG : GruneValueBound f ℓ M μ γ) (x : X) :
    optValue f ℓ M (f x (μ M x)) - optValue f ℓ (M - 1) (f x (μ M x)) ≤
      γ ^ M / (γ + 1) ^ (M - 2) * ℓ x (μ M x) := by
  have hRH_sub : ∀ k, 2 ≤ k → k ≤ M - 1 → IsRHFeedback f ℓ k (μ k) := fun k hk1 hk2 ↦
    hRH k hk1 (by omega)
  have hG_sub : GruneValueBound f ℓ (M - 1) μ γ :=
    ⟨hG.1, fun k hk1 hk2 y ↦ hG.2 k hk1 (by omega) y⟩
  have hshrink := prop_value_function_shrinking_sharp hℓ hM hγ hRH_sub hG_sub (f x (μ M x))
  have hbell := hRH M hM le_rfl x
  have hGtop := hG.2 M hM le_rfl x
  have hVm1 : optValue f ℓ (M - 1) (f x (μ M x)) ≤ γ * ℓ x (μ M x) := by linarith
  have hγ1 : 0 < γ + 1 := by linarith
  have hcoeff_nonneg : 0 ≤ γ ^ (M - 1) / (γ + 1) ^ (M - 2) :=
    div_nonneg (pow_nonneg hγ.le _) (pow_nonneg hγ1.le _)
  have hpow : γ ^ (M - 1) * γ = γ ^ M := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ M)]
  calc
    optValue f ℓ M (f x (μ M x)) - optValue f ℓ (M - 1) (f x (μ M x))
        ≤ γ ^ (M - 1) / (γ + 1) ^ (M - 2) * optValue f ℓ (M - 1) (f x (μ M x)) := hshrink
    _ ≤ γ ^ (M - 1) / (γ + 1) ^ (M - 2) * (γ * ℓ x (μ M x)) :=
      mul_le_mul_of_nonneg_left hVm1 hcoeff_nonneg
    _ = γ ^ M / (γ + 1) ^ (M - 2) * ℓ x (μ M x) := by
      rw [← mul_assoc, div_mul_eq_mul_div, hpow]

/-- **Theorem 1 (eq. (35))**: for reduced horizon `M = N - N_B ≥ 2` satisfying
`γ^M < (γ + 1)^{M - 2}` and Assumption 1, the closed-loop infinite-horizon cost of `μ_{N - N_B}`
is finite and satisfies `V_∞^{μ_{N - N_B}}(x_{N_B}) ≤ υ(γ, N - N_B) V_∞(x_{N_B})`. -/
theorem thm_reduced_horizon_suboptimality [Nonempty U] {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {N N_B : ℕ} (hNB : N_B + 2 ≤ N) {u_tilde : ℕ → U}
    {μ : ℕ → X → U} {γ : ℝ} (hγ : 0 < γ)
    (hthresh : γ ^ (N - N_B) < (γ + 1) ^ (N - N_B - 2))
    (hRH : ∀ k, 2 ≤ k → k ≤ N - N_B → IsRHFeedback f ℓ k (μ k))
    (hG : GruneValueBound f ℓ (N - N_B) μ γ) (x : X) :
    closedLoopInfCost f ℓ (μ (N - N_B)) (predictedState f N N_B u_tilde x) ≠ ⊤ ∧
      infOptValue f ℓ (predictedState f N N_B u_tilde x) ≠ ⊤ ∧
      (closedLoopInfCost f ℓ (μ (N - N_B)) (predictedState f N N_B u_tilde x)).toReal ≤
        upsilonBound γ (N - N_B) *
          (infOptValue f ℓ (predictedState f N N_B u_tilde x)).toReal := by
  set M := N - N_B
  have hM : 2 ≤ M := by omega
  have hγ1 : 0 < γ + 1 := by linarith
  have hpow1 : 0 < (γ + 1) ^ (M - 2) := pow_pos hγ1 _
  have hdiff : 0 < (γ + 1) ^ (M - 2) - γ ^ M := by linarith
  have hα_pos : 0 < alphaBound γ M := by
    rw [alphaBound_def, sub_pos, div_lt_one hpow1]
    exact hthresh
  have hcond : ∀ y : X,
      optValue f ℓ M (f y (μ M y)) - optValue f ℓ (M - 1) (f y (μ M y)) ≤
        (1 - alphaBound γ M) * ℓ y (μ M y) := by
    intro y
    rw [alphaBound_def, sub_sub_cancel]
    exact delta_optValue_succ_le hℓ hM hγ hRH hG y
  have hdec : ∀ y : X,
      optValue f ℓ M (f y (μ M y)) + alphaBound γ M * ℓ y (μ M y) ≤ optValue f ℓ M y :=
    (lemma_infinite_vs_reduced_horizon (u_tilde := u_tilde) hℓ hα_pos.le
      (hRH M hM le_rfl) hcond x).1
  set xNB := predictedState f N N_B u_tilde x
  obtain ⟨hcl_fin, hinf_fin, _, hbound⟩ :=
    prop_grune_lyapunov_bound_real hℓ hα_pos (optValue_nonneg hℓ M) hdec xNB
  have hVM_le : optValue f ℓ M xNB ≤ (infOptValue f ℓ xNB).toReal := by
    have h := ENNReal.toReal_mono hinf_fin (ofReal_optValue_le_infOptValue hℓ M xNB)
    rwa [ENNReal.toReal_ofReal (optValue_nonneg hℓ M xNB)] at h
  have hprod : alphaBound γ M * (closedLoopInfCost f ℓ (μ M) xNB).toReal ≤
      (infOptValue f ℓ xNB).toReal := le_trans hbound hVM_le
  have hα_mul_ups : alphaBound γ M * upsilonBound γ M = 1 := by
    rw [alphaBound_def, upsilonBound_def]
    field_simp [hpow1.ne', hdiff.ne']
  refine ⟨hcl_fin, hinf_fin, ?_⟩
  have hupsilon_nonneg : 0 ≤ upsilonBound γ M := by
    rw [upsilonBound_def]
    exact div_nonneg hpow1.le hdiff.le
  have hmul := mul_le_mul_of_nonneg_left hprod hupsilon_nonneg
  calc
    (closedLoopInfCost f ℓ (μ M) xNB).toReal
        = upsilonBound γ M * (alphaBound γ M * (closedLoopInfCost f ℓ (μ M) xNB).toReal) := by
      rw [← mul_assoc, mul_comm (upsilonBound γ M), hα_mul_ups, one_mul]
    _ ≤ upsilonBound γ M * (infOptValue f ℓ xNB).toReal := hmul

/-- **Theorem 1 (eq. (36), relative suboptimality bound)**: under the hypotheses of Theorem 1
and `0 < (V_∞(x_{N_B})).toReal`,
`(V_∞^{μ_{N - N_B}}(x_{N_B}) - V_∞(x_{N_B})) / V_∞(x_{N_B}) ≤
  γ^{N - N_B} / ((γ + 1)^{N - N_B - 2} - γ^{N - N_B})`. -/
theorem thm_reduced_horizon_relative_bound [Nonempty U] {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {N N_B : ℕ} (hNB : N_B + 2 ≤ N) {u_tilde : ℕ → U}
    {μ : ℕ → X → U} {γ : ℝ} (hγ : 0 < γ)
    (hthresh : γ ^ (N - N_B) < (γ + 1) ^ (N - N_B - 2))
    (hRH : ∀ k, 2 ≤ k → k ≤ N - N_B → IsRHFeedback f ℓ k (μ k))
    (hG : GruneValueBound f ℓ (N - N_B) μ γ) (x : X)
    (hVpos : 0 < (infOptValue f ℓ (predictedState f N N_B u_tilde x)).toReal) :
    ((closedLoopInfCost f ℓ (μ (N - N_B)) (predictedState f N N_B u_tilde x)).toReal -
        (infOptValue f ℓ (predictedState f N N_B u_tilde x)).toReal) /
        (infOptValue f ℓ (predictedState f N N_B u_tilde x)).toReal ≤
      γ ^ (N - N_B) / ((γ + 1) ^ (N - N_B - 2) - γ ^ (N - N_B)) := by
  have ⟨_, _, hle⟩ :=
    thm_reduced_horizon_suboptimality (u_tilde := u_tilde) hℓ hNB hγ hthresh hRH hG x
  have hdiff : 0 < (γ + 1) ^ (N - N_B - 2) - γ ^ (N - N_B) := by linarith
  have hsub : upsilonBound γ (N - N_B) - 1 =
      γ ^ (N - N_B) / ((γ + 1) ^ (N - N_B - 2) - γ ^ (N - N_B)) := by
    rw [upsilonBound_def]
    field_simp [hdiff.ne']
    ring
  rw [← hsub, div_le_iff₀ hVpos]
  linarith

/-- Reduced-horizon Lyapunov decrease inequality under Theorem 1's stability threshold. -/
private lemma reduced_lyapunov_decrease [Nonempty U] {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {M : ℕ} (hM : 2 ≤ M) {μ : ℕ → X → U} {γ : ℝ} (hγ : 0 < γ)
    (hthresh : γ ^ M < (γ + 1) ^ (M - 2))
    (hRH : ∀ k, 2 ≤ k → k ≤ M → IsRHFeedback f ℓ k (μ k))
    (hG : GruneValueBound f ℓ M μ γ) :
    0 < alphaBound γ M ∧
      ∀ y : X, optValue f ℓ M (f y (μ M y)) + alphaBound γ M * ℓ y (μ M y) ≤
        optValue f ℓ M y := by
  have hγ1 : 0 < γ + 1 := by linarith
  have hpow1 : 0 < (γ + 1) ^ (M - 2) := pow_pos hγ1 _
  have hα_pos : 0 < alphaBound γ M := by
    rw [alphaBound_def, sub_pos, div_lt_one hpow1]
    exact hthresh
  refine ⟨hα_pos, fun y ↦ ?_⟩
  have hbell := hRH M hM le_rfl y
  have hdel := delta_optValue_succ_le hℓ hM hγ hRH hG y
  rw [alphaBound_def]
  linarith

/-- **Unconditional global attractivity of `A`** (Section 3.1, Theorem 1):
on a metric space `X`, under the hypotheses of Theorem 1 and positive definiteness of `ℓ` with
respect to `A` (without requiring continuity of `V_{N - N_B}`), the closed-loop trajectory under
`μ_{N - N_B}` is globally attractive to `A` (`Metric.infDist (x_k) A → 0`). -/
theorem thm_global_attractivity [MetricSpace X] [Nonempty U] {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {N N_B : ℕ} (hNB : N_B + 2 ≤ N)
    {μ : ℕ → X → U} {γ : ℝ} (hγ : 0 < γ)
    (hthresh : γ ^ (N - N_B) < (γ + 1) ^ (N - N_B - 2))
    (hRH : ∀ k, 2 ≤ k → k ≤ N - N_B → IsRHFeedback f ℓ k (μ k))
    (hG : GruneValueBound f ℓ (N - N_B) μ γ) {A : Set X}
    (hpd : ∀ ε > 0, ∃ δ > 0, ∀ y u, ε ≤ Metric.infDist y A → δ ≤ ℓ y u) (x : X) :
    Tendsto (fun k ↦ Metric.infDist (closedLoopState f (μ (N - N_B)) x k) A)
      atTop (nhds 0) := by
  set M := N - N_B
  have hM : 2 ≤ M := by omega
  obtain ⟨hα_pos, hdec⟩ := reduced_lyapunov_decrease hℓ hM hγ hthresh hRH hG
  obtain ⟨hcl_fin, _, _, _⟩ :=
    prop_grune_lyapunov_bound_real hℓ hα_pos (optValue_nonneg hℓ M) hdec x
  have hsum := (summable_and_toReal_closedLoopInfCost hℓ hcl_fin).1
  have hℓ_zero :
      Tendsto (fun k ↦ ℓ (closedLoopState f (μ M) x k) (μ M (closedLoopState f (μ M) x k)))
        atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hℓ_zero ⊢
  intro ε hε
  obtain ⟨δ, hδ, hpd_δ⟩ := hpd ε hε
  obtain ⟨K, hK⟩ := hℓ_zero δ hδ
  refine ⟨K, fun k hk ↦ ?_⟩
  have hlt : ℓ (closedLoopState f (μ M) x k) (μ M (closedLoopState f (μ M) x k)) < δ := by
    have hd := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hℓ _ _)] at hd
    exact hd
  have hdist_lt : Metric.infDist (closedLoopState f (μ M) x k) A < ε := by
    by_contra hge
    push Not at hge
    linarith [hpd_δ (closedLoopState f (μ M) x k) (μ M (closedLoopState f (μ M) x k)) hge]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact hdist_lt

/-- **Asymptotic stability of the target set `A`** (Section 3.1, prose following Theorem 1):
on a metric space `X`, under the hypotheses of Theorem 1:
1. If `ℓ` is positive definite with respect to `A` (`∀ ε > 0, ∃ δ > 0, dist(y, A) ≥ ε →
   ℓ(y, u) ≥ δ`), then the closed-loop trajectory under `μ_{N - N_B}` is globally attractive to `A`
   (`Metric.infDist (x_k) A → 0`, via `thm_global_attractivity`).
2. If in addition `V_{N - N_B}` is continuous at `A` with `V_{N - N_B}|_A = 0`
   (`∀ η > 0, ∃ r > 0, dist(y, A) < r → V_{N - N_B}(y) < η`), then `A` is Lyapunov stable. -/
theorem thm_asymptotic_stability [MetricSpace X] [Nonempty U] {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {N N_B : ℕ} (hNB : N_B + 2 ≤ N)
    {μ : ℕ → X → U} {γ : ℝ} (hγ : 0 < γ)
    (hthresh : γ ^ (N - N_B) < (γ + 1) ^ (N - N_B - 2))
    (hRH : ∀ k, 2 ≤ k → k ≤ N - N_B → IsRHFeedback f ℓ k (μ k))
    (hG : GruneValueBound f ℓ (N - N_B) μ γ) {A : Set X}
    (hpd : ∀ ε > 0, ∃ δ > 0, ∀ y u, ε ≤ Metric.infDist y A → δ ≤ ℓ y u)
    (hcont : ∀ η > 0, ∃ r > 0, ∀ y, Metric.infDist y A < r → optValue f ℓ (N - N_B) y < η) :
    (∀ x : X,
      Tendsto (fun k ↦ Metric.infDist (closedLoopState f (μ (N - N_B)) x k) A)
        atTop (nhds 0)) ∧
      (∀ ε > 0, ∃ r > 0, ∀ x : X, Metric.infDist x A < r →
        ∀ k : ℕ, Metric.infDist (closedLoopState f (μ (N - N_B)) x k) A < ε) := by
  set M := N - N_B
  have hM : 2 ≤ M := by omega
  obtain ⟨hα_pos, hdec⟩ := reduced_lyapunov_decrease hℓ hM hγ hthresh hRH hG
  constructor
  · exact thm_global_attractivity hℓ hNB hγ hthresh hRH hG hpd
  · intro ε hε
    obtain ⟨δ, hδ, hpd_δ⟩ := hpd ε hε
    obtain ⟨r, hr, hcont_r⟩ := hcont δ hδ
    refine ⟨r, hr, fun x hx k ↦ ?_⟩
    have hVmono : ∀ n : ℕ, optValue f ℓ M (closedLoopState f (μ M) x n) ≤ optValue f ℓ M x := by
      intro n
      induction n with
      | zero => simp [closedLoopState_zero]
      | succ n ih =>
        rw [closedLoopState_succ]
        have hd := hdec (closedLoopState f (μ M) x n)
        have hnn : 0 ≤ alphaBound γ M *
            ℓ (closedLoopState f (μ M) x n) (μ M (closedLoopState f (μ M) x n)) :=
          mul_nonneg hα_pos.le (hℓ _ _)
        linarith
    have hℓ_le_V : ℓ (closedLoopState f (μ M) x k) (μ M (closedLoopState f (μ M) x k)) ≤
        optValue f ℓ M (closedLoopState f (μ M) x k) := by
      have hbell := hRH M hM le_rfl (closedLoopState f (μ M) x k)
      have hnn := optValue_nonneg (f := f) hℓ (M - 1)
        (f (closedLoopState f (μ M) x k) (μ M (closedLoopState f (μ M) x k)))
      linarith
    have hlt : ℓ (closedLoopState f (μ M) x k) (μ M (closedLoopState f (μ M) x k)) < δ :=
      lt_of_le_of_lt (le_trans hℓ_le_V (hVmono k)) (hcont_r x hx)
    by_contra hge
    push Not at hge
    linarith [hpd_δ (closedLoopState f (μ M) x k) (μ M (closedLoopState f (μ M) x k)) hge]

/-- **Global asymptotic stability of `A` in `Dynamics.IsDiscreteSetAsympStableOn` form**:
under the hypotheses of `thm_asymptotic_stability`, the closed-loop transition map
`y ↦ f y (μ (N - N_B) y)` is globally asymptotically stable with respect to `A` on `Set.univ`. -/
theorem thm_isDiscreteSetAsympStableOn [MetricSpace X] [Nonempty U] {f : X → U → X}
    {ℓ : X → U → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u) {N N_B : ℕ} (hNB : N_B + 2 ≤ N)
    {μ : ℕ → X → U} {γ : ℝ} (hγ : 0 < γ)
    (hthresh : γ ^ (N - N_B) < (γ + 1) ^ (N - N_B - 2))
    (hRH : ∀ k, 2 ≤ k → k ≤ N - N_B → IsRHFeedback f ℓ k (μ k))
    (hG : GruneValueBound f ℓ (N - N_B) μ γ) {A : Set X}
    (hpd : ∀ ε > 0, ∃ δ > 0, ∀ y u, ε ≤ Metric.infDist y A → δ ≤ ℓ y u)
    (hcont : ∀ η > 0, ∃ r > 0, ∀ y, Metric.infDist y A < r → optValue f ℓ (N - N_B) y < η) :
    Dynamics.IsDiscreteSetAsympStableOn (fun y ↦ f y (μ (N - N_B) y)) Set.univ A := by
  obtain ⟨hattr, hstab⟩ := thm_asymptotic_stability hℓ hNB hγ hthresh hRH hG hpd hcont
  rw [Dynamics.isDiscreteSetAsympStableOn_iff, Dynamics.isDiscreteSetStableOn_iff,
    Dynamics.isDiscreteSetAttractiveOn_iff]
  exact ⟨⟨Set.mapsTo_univ _ _, fun ε hε ↦ by
      obtain ⟨r, hr, h⟩ := hstab ε hε
      exact ⟨r, hr, fun x _ hx k ↦ h x hx k⟩⟩,
    ⟨Set.mapsTo_univ _ _, fun x _ ↦ hattr x⟩⟩

/-- **Value-function linear bound in `V_1`**: under Assumption 1 (`GruneValueBound`) on horizons
up to `M - 1`, there exists `C > 0` such that `V_M(y) ≤ C * V_1(y)` for all `y : X`. -/
theorem optValue_le_mul_optValue_one [Nonempty U] {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) (M : ℕ) {μ : ℕ → X → U} {γ : ℝ} (hγ : 0 < γ)
    (hRH : ∀ k, 2 ≤ k → k ≤ M - 1 → IsRHFeedback f ℓ k (μ k))
    (hG : GruneValueBound f ℓ (M - 1) μ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : X, optValue f ℓ M y ≤ C * optValue f ℓ 1 y := by
  induction M with
  | zero =>
    refine ⟨1, one_pos, fun y ↦ ?_⟩
    simp only [optValue_zero, one_mul]
    exact optValue_nonneg hℓ 1 y
  | succ M ih =>
    cases M with
    | zero =>
      exact ⟨1, one_pos, fun y ↦ by simp⟩
    | succ m =>
      have hRH_sub : ∀ k, 2 ≤ k → k ≤ m + 1 - 1 → IsRHFeedback f ℓ k (μ k) :=
        fun k hk1 hk2 ↦ hRH k hk1 (by omega)
      have hG_sub : GruneValueBound f ℓ (m + 1 - 1) μ γ :=
        ⟨hG.1, fun k hk1 hk2 y ↦ hG.2 k hk1 (by omega) y⟩
      obtain ⟨C, hC_pos, hC⟩ := ih hRH_sub hG_sub
      have hγ1 : 0 < γ + 1 := by linarith
      let κ : ℝ := 1 + γ ^ (m + 1) / (γ + 1) ^ m
      have hκ_pos : 0 < κ := by
        have hnn : 0 ≤ γ ^ (m + 1) / (γ + 1) ^ m :=
          div_nonneg (pow_nonneg hγ.le _) (pow_nonneg hγ1.le _)
        linarith
      refine ⟨κ * C, mul_pos hκ_pos hC_pos, fun y ↦ ?_⟩
      have hshrink := prop_value_function_shrinking_sharp hℓ (M := m + 2) (by omega) hγ hRH hG y
      have hsub1 : m + 2 - 1 = m + 1 := by omega
      have hsub2 : m + 2 - 2 = m := by omega
      rw [hsub1, hsub2] at hshrink
      have hle_succ : optValue f ℓ (m + 2) y ≤ κ * optValue f ℓ (m + 1) y := by
        dsimp only [κ]
        linarith
      calc
        optValue f ℓ (m + 2) y ≤ κ * optValue f ℓ (m + 1) y := hle_succ
        _ ≤ κ * (C * optValue f ℓ 1 y) := mul_le_mul_of_nonneg_left (hC y) hκ_pos.le
        _ = κ * C * optValue f ℓ 1 y := by ring

/-- **Continuity of `V_M` at compact target `A` from pointwise stage-cost continuity**: if `A` is
nonempty and compact, every `a ∈ A` admits a control `u` at which `y ↦ ℓ(y, u)` is continuous at
`a` with `ℓ(a, u) = 0`, and Assumption 1 holds up to `M - 1`, then `V_M(y) → 0` uniformly as
`dist(y, A) → 0`. -/
theorem optValue_tendsto_zero_of_stageCost_continuousAt [MetricSpace X] [Nonempty U]
    {f : X → U → X} {ℓ : X → U → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u)
    {A : Set X} (hA : IsCompact A) (hA_ne : A.Nonempty)
    (hvan_cont : ∀ a ∈ A, ∃ u : U, ContinuousAt (fun y ↦ ℓ y u) a ∧ ℓ a u = 0)
    (M : ℕ) {μ : ℕ → X → U} {γ : ℝ} (hγ : 0 < γ)
    (hRH : ∀ k, 2 ≤ k → k ≤ M - 1 → IsRHFeedback f ℓ k (μ k))
    (hG : GruneValueBound f ℓ (M - 1) μ γ) :
    ∀ η > 0, ∃ r > 0, ∀ y, Metric.infDist y A < r → optValue f ℓ M y < η := by
  obtain ⟨C, hC_pos, hC⟩ := optValue_le_mul_optValue_one hℓ M hγ hRH hG
  intro η hη
  have hball : ∀ a : A, ∃ (u : U) (δ : ℝ),
      0 < δ ∧ ∀ y, dist y (a : X) < δ → ℓ y u < η / C := by
    rintro ⟨a, ha⟩
    obtain ⟨u, hcont_a, hzero⟩ := hvan_cont a ha
    obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp hcont_a (η / C) (div_pos hη hC_pos)
    refine ⟨u, δ, hδ, fun y hy ↦ ?_⟩
    have hd := hdist hy
    rw [hzero, Real.dist_eq, sub_zero, abs_of_nonneg (hℓ y u)] at hd
    exact hd
  choose u δ hδ_pos hδ_lt using hball
  have hcov : A ⊆ ⋃ a : A, Metric.ball (a : X) (δ a / 2) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hδ_pos ⟨x, hx⟩))⟩
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover (fun a : A ↦ Metric.ball (a : X) (δ a / 2))
    (fun _ ↦ Metric.isOpen_ball) hcov
  have ht_ne : t.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hA_ne
    have hmem := ht ha₀
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨a_cov, ha_cov, _⟩ := hmem
    exact ⟨a_cov, ha_cov⟩
  let r : ℝ := t.inf' ht_ne (fun a ↦ δ a / 2)
  have hr_pos : 0 < r := (Finset.lt_inf'_iff ht_ne).mpr fun a _ ↦ half_pos (hδ_pos a)
  refine ⟨r, hr_pos, fun y hy ↦ ?_⟩
  obtain ⟨z, hzA, hyz⟩ := (Metric.infDist_lt_iff hA_ne).mp hy
  have hz_cov := ht hzA
  simp only [Set.mem_iUnion, exists_prop] at hz_cov
  obtain ⟨a, ha_mem, hza⟩ := hz_cov
  have hza' : dist z (a : X) < δ a / 2 := Metric.mem_ball.mp hza
  have hr_le : r ≤ δ a / 2 := Finset.inf'_le (fun a ↦ δ a / 2) ha_mem
  have hya : dist y (a : X) < δ a := calc
    dist y (a : X) ≤ dist y z + dist z (a : X) := dist_triangle y z (a : X)
    _ < r + δ a / 2 := add_lt_add hyz hza'
    _ ≤ δ a / 2 + δ a / 2 := add_le_add_left hr_le _
    _ = δ a := add_halves (δ a)
  have hV1_le : optValue f ℓ 1 y ≤ ℓ y (u a) := by
    have hle := optValue_le_finiteCost (f := f) hℓ 1 y (fun _ ↦ u a)
    rw [finiteCost_def, Finset.sum_range_one, openLoopState_zero] at hle
    exact hle
  calc
    optValue f ℓ M y ≤ C * optValue f ℓ 1 y := hC y
    _ ≤ C * ℓ y (u a) := mul_le_mul_of_nonneg_left hV1_le hC_pos.le
    _ < C * (η / C) := mul_lt_mul_of_pos_left (hδ_lt a y hya) hC_pos
    _ = η := mul_div_cancel₀ η hC_pos.ne'

/-- **Continuity of `V_M` at compact target `A` from continuous stage cost**: specialization of
`optValue_tendsto_zero_of_stageCost_continuousAt` when `y ↦ ℓ(y, u)` is continuous for every
`u : U` and `ℓ` vanishes at some control on each point of `A`. -/
theorem optValue_tendsto_zero_of_continuous [MetricSpace X] [Nonempty U]
    {f : X → U → X} {ℓ : X → U → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u)
    {A : Set X} (hA : IsCompact A) (hA_ne : A.Nonempty)
    (hvan : ∀ a ∈ A, ∃ u : U, ℓ a u = 0)
    (hcont_ℓ : ∀ u : U, Continuous (fun y ↦ ℓ y u))
    (M : ℕ) {μ : ℕ → X → U} {γ : ℝ} (hγ : 0 < γ)
    (hRH : ∀ k, 2 ≤ k → k ≤ M - 1 → IsRHFeedback f ℓ k (μ k))
    (hG : GruneValueBound f ℓ (M - 1) μ γ) :
    ∀ η > 0, ∃ r > 0, ∀ y, Metric.infDist y A < r → optValue f ℓ M y < η :=
  optValue_tendsto_zero_of_stageCost_continuousAt hℓ hA hA_ne
    (fun a ha ↦ let ⟨u, hu⟩ := hvan a ha; ⟨u, (hcont_ℓ u).continuousAt, hu⟩)
    M hγ hRH hG

/-- **Asymptotic stability of compact target `A` from stage-cost continuity**: derives the
continuity hypothesis on `V_{N - N_B}` from compactness of `A`, vanishing of `ℓ` on `A`, and
continuity of `y ↦ ℓ(y, u)`, establishing global asymptotic stability under `μ_{N - N_B}`. -/
theorem thm_asymptotic_stability_of_continuous [MetricSpace X] [Nonempty U]
    {f : X → U → X} {ℓ : X → U → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u) {N N_B : ℕ} (hNB : N_B + 2 ≤ N)
    {μ : ℕ → X → U} {γ : ℝ} (hγ : 0 < γ)
    (hthresh : γ ^ (N - N_B) < (γ + 1) ^ (N - N_B - 2))
    (hRH : ∀ k, 2 ≤ k → k ≤ N - N_B → IsRHFeedback f ℓ k (μ k))
    (hG : GruneValueBound f ℓ (N - N_B) μ γ) {A : Set X}
    (hA : IsCompact A) (hA_ne : A.Nonempty)
    (hvan : ∀ a ∈ A, ∃ u : U, ℓ a u = 0)
    (hcont_ℓ : ∀ u : U, Continuous (fun y ↦ ℓ y u))
    (hpd : ∀ ε > 0, ∃ δ > 0, ∀ y u, ε ≤ Metric.infDist y A → δ ≤ ℓ y u) :
    (∀ x : X,
      Tendsto (fun k ↦ Metric.infDist (closedLoopState f (μ (N - N_B)) x k) A)
        atTop (nhds 0)) ∧
      (∀ ε > 0, ∃ r > 0, ∀ x : X, Metric.infDist x A < r →
        ∀ k : ℕ, Metric.infDist (closedLoopState f (μ (N - N_B)) x k) A < ε) := by
  have hcont := optValue_tendsto_zero_of_continuous hℓ hA hA_ne hvan hcont_ℓ (N - N_B) hγ
    (fun k hk1 hk2 ↦ hRH k hk1 (by omega)) ⟨hG.1, fun k hk1 hk2 y ↦ hG.2 k hk1 (by omega) y⟩
  exact thm_asymptotic_stability hℓ hNB hγ hthresh hRH hG hpd hcont

/-- **Global asymptotic stability in `Dynamics.IsDiscreteSetAsympStableOn` form from stage-cost
continuity**: under the hypotheses of `thm_asymptotic_stability_of_continuous`, the closed-loop
transition map `y ↦ f y (μ (N - N_B) y)` is globally asymptotically stable with respect to `A`
on `Set.univ`. -/
theorem thm_isDiscreteSetAsympStableOn_of_continuous [MetricSpace X] [Nonempty U]
    {f : X → U → X} {ℓ : X → U → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u) {N N_B : ℕ} (hNB : N_B + 2 ≤ N)
    {μ : ℕ → X → U} {γ : ℝ} (hγ : 0 < γ)
    (hthresh : γ ^ (N - N_B) < (γ + 1) ^ (N - N_B - 2))
    (hRH : ∀ k, 2 ≤ k → k ≤ N - N_B → IsRHFeedback f ℓ k (μ k))
    (hG : GruneValueBound f ℓ (N - N_B) μ γ) {A : Set X}
    (hA : IsCompact A) (hA_ne : A.Nonempty)
    (hvan : ∀ a ∈ A, ∃ u : U, ℓ a u = 0)
    (hcont_ℓ : ∀ u : U, Continuous (fun y ↦ ℓ y u))
    (hpd : ∀ ε > 0, ∃ δ > 0, ∀ y u, ε ≤ Metric.infDist y A → δ ≤ ℓ y u) :
    Dynamics.IsDiscreteSetAsympStableOn (fun y ↦ f y (μ (N - N_B) y)) Set.univ A := by
  have hcont := optValue_tendsto_zero_of_continuous hℓ hA hA_ne hvan hcont_ℓ (N - N_B) hγ
    (fun k hk1 hk2 ↦ hRH k hk1 (by omega)) ⟨hG.1, fun k hk1 hk2 y ↦ hG.2 k hk1 (by omega) y⟩
  exact thm_isDiscreteSetAsympStableOn hℓ hNB hγ hthresh hRH hG hpd hcont

end ShrinkingAndTheorem1

section BlockingBoundAndTheorem2

variable {X U : Type*}

/-- **Lemma 5** (Further constraining `N_B`, eq. (38)): for `γ > 0` and `N_B + 2 ≤ N`, the
stability condition `γ^{N - N_B} < (γ + 1)^{N - N_B - 2}` of Theorem 1 is equivalent to the
logarithmic upper bound `N_B < N - 2 log(γ + 1) / (log(γ + 1) - log γ)`. -/
theorem lemma_blocking_horizon_upper_bound {N N_B : ℕ} (hNB : N_B + 2 ≤ N) {γ : ℝ} (hγ : 0 < γ) :
    γ ^ (N - N_B) < (γ + 1) ^ (N - N_B - 2) ↔
      (N_B : ℝ) < (N : ℝ) - 2 * Real.log (γ + 1) / (Real.log (γ + 1) - Real.log γ) := by
  have hγ1 : 0 < γ + 1 := by linarith
  have hlog_lt : Real.log γ < Real.log (γ + 1) := Real.log_lt_log hγ (by linarith)
  have hlog_diff : 0 < Real.log (γ + 1) - Real.log γ := by linarith
  have hcast1 : ((N - N_B : ℕ) : ℝ) = (N : ℝ) - (N_B : ℝ) :=
    Nat.cast_sub (by omega : N_B ≤ N)
  have hcast2 : ((N - N_B - 2 : ℕ) : ℝ) = (N : ℝ) - (N_B : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ N - N_B), hcast1]; norm_num
  rw [← Real.log_lt_log_iff (pow_pos hγ _) (pow_pos hγ1 _), Real.log_pow, Real.log_pow,
    hcast1, hcast2]
  constructor
  · intro h
    have hmul : 2 * Real.log (γ + 1) < ((N : ℝ) - (N_B : ℝ)) * (Real.log (γ + 1) - Real.log γ) := by
      linarith
    have hdiv : 2 * Real.log (γ + 1) / (Real.log (γ + 1) - Real.log γ) < (N : ℝ) - (N_B : ℝ) :=
      (div_lt_iff₀ hlog_diff).mpr hmul
    linarith
  · intro h
    have hdiv : 2 * Real.log (γ + 1) / (Real.log (γ + 1) - Real.log γ) < (N : ℝ) - (N_B : ℝ) := by
      linarith
    have hmul : 2 * Real.log (γ + 1) < ((N : ℝ) - (N_B : ℝ)) * (Real.log (γ + 1) - Real.log γ) :=
      (div_lt_iff₀ hlog_diff).mp hdiv
    linarith

/-- **Theorem 2 (repaired unconditional bound)**: under the hypotheses of Theorem 1 (equivalently
Lemma 5), the infinite-horizon MPC-DMB cost and the infinite-horizon optimal values at `x` and
`x_{N_B}` are finite and satisfy `V_∞^{μ_N^{DMB}}(x) ≤ δ(x) + υ(γ, N - N_B) V_∞(x_{N_B})`. -/
theorem thm_dmb_suboptimality_unconditional [Nonempty U] {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {N N_B : ℕ} (hNB : N_B + 2 ≤ N) {u_tilde : ℕ → U}
    {μ : ℕ → X → U} {γ : ℝ} (hγ : 0 < γ)
    (hbound_NB :
      (N_B : ℝ) < (N : ℝ) - 2 * Real.log (γ + 1) / (Real.log (γ + 1) - Real.log γ))
    (hRH : ∀ k, 2 ≤ k → k ≤ N - N_B → IsRHFeedback f ℓ k (μ k))
    (hG : GruneValueBound f ℓ (N - N_B) μ γ) (x : X) :
    dmbInfCost f ℓ N N_B u_tilde (μ (N - N_B)) x ≠ ⊤ ∧
      infOptValue f ℓ x ≠ ⊤ ∧
      infOptValue f ℓ (predictedState f N N_B u_tilde x) ≠ ⊤ ∧
      (dmbInfCost f ℓ N N_B u_tilde (μ (N - N_B)) x).toReal ≤
        blockedCost f ℓ N N_B u_tilde x +
          upsilonBound γ (N - N_B) *
            (infOptValue f ℓ (predictedState f N N_B u_tilde x)).toReal := by
  have hthresh : γ ^ (N - N_B) < (γ + 1) ^ (N - N_B - 2) :=
    (lemma_blocking_horizon_upper_bound hNB hγ).mpr hbound_NB
  obtain ⟨hcl_fin, hinf_pred_fin, hle⟩ :=
    thm_reduced_horizon_suboptimality hℓ hNB hγ hthresh hRH hG x
  have hdmb_fin : dmbInfCost f ℓ N N_B u_tilde (μ (N - N_B)) x ≠ ⊤ := by
    rw [dmbInfCost_def]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hcl_fin⟩
  have hinf_fin : infOptValue f ℓ x ≠ ⊤ :=
    ne_top_of_le_ne_top hdmb_fin (infOptValue_le_dmb_infCost hℓ N N_B u_tilde (μ (N - N_B)) x)
  refine ⟨hdmb_fin, hinf_fin, hinf_pred_fin, ?_⟩
  rw [dmbInfCost_def, ENNReal.toReal_add ENNReal.ofReal_ne_top hcl_fin,
    ENNReal.toReal_ofReal (blockedCost_nonneg hℓ N N_B u_tilde x)]
  linarith

/-- **Theorem 2 (repaired relative bound, eq. (39) recovered under `V_∞(x_{N_B}) ≤ V_∞(x)`)**:
when the blocked prefix satisfies `V_∞(x_{N_B}) ≤ V_∞(x)` and `0 < (V_∞(x)).toReal`, the paper's
exact suboptimality bound (eq. (39)) holds. Without `V_∞(x_{N_B}) ≤ V_∞(x)`, eq. (39) fails in
general; see `Counterexamples.lean` and `README.md`. -/
theorem thm_dmb_suboptimality_of_value_nonincreasing [Nonempty U] {f : X → U → X}
    {ℓ : X → U → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u) {N N_B : ℕ} (hNB : N_B + 2 ≤ N)
    {u_tilde : ℕ → U} {μ : ℕ → X → U} {γ : ℝ} (hγ : 0 < γ)
    (hbound_NB :
      (N_B : ℝ) < (N : ℝ) - 2 * Real.log (γ + 1) / (Real.log (γ + 1) - Real.log γ))
    (hRH : ∀ k, 2 ≤ k → k ≤ N - N_B → IsRHFeedback f ℓ k (μ k))
    (hG : GruneValueBound f ℓ (N - N_B) μ γ) (x : X)
    (hVmono : infOptValue f ℓ (predictedState f N N_B u_tilde x) ≤ infOptValue f ℓ x)
    (hVpos : 0 < (infOptValue f ℓ x).toReal) :
    ((dmbInfCost f ℓ N N_B u_tilde (μ (N - N_B)) x).toReal - (infOptValue f ℓ x).toReal) /
        (infOptValue f ℓ x).toReal ≤
      γ ^ (N - N_B) / ((γ + 1) ^ (N - N_B - 2) - γ ^ (N - N_B)) +
        blockedCost f ℓ N N_B u_tilde x / (infOptValue f ℓ x).toReal := by
  have hthresh : γ ^ (N - N_B) < (γ + 1) ^ (N - N_B - 2) :=
    (lemma_blocking_horizon_upper_bound hNB hγ).mpr hbound_NB
  obtain ⟨_, hinf_fin, _, hle⟩ :=
    thm_dmb_suboptimality_unconditional hℓ hNB hγ hbound_NB hRH hG x
  have hγ1 : 0 < γ + 1 := by linarith
  have hdiff : 0 < (γ + 1) ^ (N - N_B - 2) - γ ^ (N - N_B) := by linarith
  have hups_nonneg : 0 ≤ upsilonBound γ (N - N_B) := by
    rw [upsilonBound_def]
    exact div_nonneg (pow_nonneg hγ1.le _) hdiff.le
  have hV_le : (infOptValue f ℓ (predictedState f N N_B u_tilde x)).toReal ≤
      (infOptValue f ℓ x).toReal := ENNReal.toReal_mono hinf_fin hVmono
  have hle' : (dmbInfCost f ℓ N N_B u_tilde (μ (N - N_B)) x).toReal ≤
      blockedCost f ℓ N N_B u_tilde x +
        upsilonBound γ (N - N_B) * (infOptValue f ℓ x).toReal :=
    le_trans hle (add_le_add_right (mul_le_mul_of_nonneg_left hV_le hups_nonneg) _)
  have hsub : upsilonBound γ (N - N_B) - 1 =
      γ ^ (N - N_B) / ((γ + 1) ^ (N - N_B - 2) - γ ^ (N - N_B)) := by
    rw [upsilonBound_def]
    field_simp [hdiff.ne']
    ring
  rw [← hsub, div_le_iff₀ hVpos, add_mul, div_mul_cancel₀ _ hVpos.ne']
  linarith

end BlockingBoundAndTheorem2

end Papers.arxiv_2308_07854
