module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, James Jackaman, Davide
   Murari, Brynjulf Owren, "Predictions Based on Pixel Data: Insights from PDEs and Finite
   Differences", arXiv:2305.00723, https://arxiv.org/abs/2305.00723. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00723.Defs
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Residual Network Time-Stepping and ODE Flow Error Bounds

This module formalizes Sections 2 and 3 of Celledoni, Jackaman, Murari, and Owren,
*Predictions Based on Pixel Data: Insights from PDEs and Finite Differences* (`arXiv:2305.00723`):

1. **Residual networks and substepped integrators** (Section 2): equivalence of ResNet layers
   to unit-step forward Euler updates (`resNetStep_eq_forwardEulerStep`), vanishing-field
   invariance (`resNetCompose_zero_field`, `substepIntegrate_forwardEuler_zero_field`), and
   nonnegativity / exact-fit vanishing of `rolloutLoss` and `noisyRolloutLoss`.
2. **Local error splitting and erratum witness** (Section 3.1): the four-term triangle-inequality
   local error decomposition (`local_error_splitting`), an explicit counterexample refuting the
   unnumbered intermediate display inequality on line 172 where the numerical method defect
   `‖Ψ^{δt}_{F_θ}(U⁰) - Φ^{δt}_{F_θ}(U⁰)‖` was omitted (`erratum_line172_counterexample`), and
   the repaired inequality (`local_error_splitting_repaired`).
3. **Compact-domain Grönwall flow bound** (Section 3.1, `\eqref{eq:timeBound}` and
   `\eqref{eq:gronwall}`): exponential error propagation `‖Φ_F(δt) - Φ_{F_θ}(δt)‖ ≤
   δt * exp(K * δt) * M_err` on a compact invariant set `Ω` (`gronwall_flow_error_bound`, and
   literal supremum form `gronwall_flow_error_bound_sSup`), its `O(δt^{q+1})` corollary when
   `sup_{V ∈ Ω} ‖F_θ(V) - F(V)‖ ≤ δt^q` (`gronwall_order_q_bound`), and a concrete non-vacuity
   witness (`exists_gronwall_flow_error_witness`).

## Main declarations

- Section 2: `resNetStep_eq_forwardEulerStep`, `resNetStep_eq_explicitEulerStep`,
  `resNetCompose_zero_field`, `substepIntegrate_forwardEuler_zero_field`, `rolloutLoss_nonneg`,
  `rolloutLoss_eq_zero_of_exact`, `noisyRolloutLoss_nonneg`, `noisyRolloutLoss_zero_eq_rolloutLoss`.
- Section 3.1: `local_error_splitting`, `erratum_line172_counterexample`,
  `local_error_splitting_repaired`, `gronwall_flow_error_bound`,
  `gronwall_flow_error_bound_sSup`, `gronwall_order_q_bound`, `exists_gronwall_flow_error_witness`.

## Source correspondence

From `main.tex` (`arXiv:2305.00723`):

- Section 2 (, `\eqref{eq:Presnet}`, `\eqref{eq:lossPixel}`):
  `resNetStep_eq_forwardEulerStep`, `resNetCompose_zero_field`,
  `substepIntegrate_forwardEuler_zero_field`, `rolloutLoss_nonneg`,
  `rolloutLoss_eq_zero_of_exact`.
- Section 3.1 (`\eqref{eq:errorSplit}`): `local_error_splitting`.
- Section 3.1 (unnumbered display at line 172): `erratum_line172_counterexample`,
  `local_error_splitting_repaired`.
- Section 3.1 (`\eqref{eq:timeBound}`, `\eqref{eq:gronwall}`): `gronwall_flow_error_bound`,
  `gronwall_flow_error_bound_sSup`, `gronwall_order_q_bound`, `exists_gronwall_flow_error_witness`.
- Section 5.1 (`\eqref{eq:lossNoise}`): `noisyRolloutLoss_nonneg`,
  `noisyRolloutLoss_zero_eq_rolloutLoss`.

## Formalization Notes

- **Section 3.1, unnumbered display at line 172 of `main.tex`**: The display writes
  `‖U¹ - Ψ^{δt}_{F_θ}(U⁰)‖ ≤ O(δx^k) + O(δt^{r+1}) + ‖ε¹‖ + ‖Φ^{δt}_F(U⁰) - Φ^{δt}_{F_θ}(U⁰)‖`,
  replacing `‖Ψ^{δt}_F(U⁰) - Ψ^{δt}_{F_θ}(U⁰)‖` from `\eqref{eq:errorSplit}` without retaining
  the numerical method defect `‖Ψ^{δt}_{F_θ}(U⁰) - Φ^{δt}_{F_θ}(U⁰)‖` of `F_θ`. Formalized and
  refuted by `erratum_line172_counterexample`; corrected in `local_error_splitting_repaired`.
-/

public section

namespace Papers.arxiv_2305_00723

open scoped NNReal

/-! ### Section 2: Residual Networks, Substepped Euler, and Rollout Losses -/

/-- A single ResNet step `x ↦ x + F x` coincides with a forward Euler step of step size `1`. -/
theorem resNetStep_eq_forwardEulerStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) (x : E) :
    resNetStep F x = forwardEulerStep F 1 x := by
  simp

/-- Alias for `resNetStep_eq_forwardEulerStep`. -/
theorem resNetStep_eq_explicitEulerStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) (x : E) :
    resNetStep F x = forwardEulerStep F 1 x :=
  resNetStep_eq_forwardEulerStep F x

/-- Composing `L` zero residual vector fields leaves every state fixed. -/
theorem resNetCompose_zero_field {E : Type*} [AddCommMonoid E] {L : ℕ}
    (F : Fin L → E → E) (hF : ∀ i x, F i x = 0) (x : E) :
    resNetCompose F x = x := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [resNetCompose_succ, resNetStep_apply]
    rw [ih (fun i ↦ F i.castSucc) (fun i y ↦ hF i.castSucc y), hF (Fin.last L) x, add_zero]

/-- Applying `k` substeps of forward Euler to the zero vector field leaves every state fixed. -/
theorem substepIntegrate_forwardEuler_zero_field {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (δt : ℝ) (x : E) :
    substepIntegrate k (forwardEulerStep (fun _ : E ↦ (0 : E)) (δt / (k : ℝ))) x = x := by
  simp only [substepIntegrate_apply]
  have hiter : ∀ (c : ℝ) (m : ℕ), (forwardEulerStep (fun _ : E ↦ (0 : E)) c)^[m] x = x := by
    intro c m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hstep : ∀ y : E, forwardEulerStep (fun _ : E ↦ (0 : E)) c y = y := fun y ↦ by simp
      rw [hstep, ih]
  exact hiter (δt / (k : ℝ)) k

/-- The multi-step mean squared rollout loss `\eqref{eq:lossPixel}` is always nonnegative. -/
theorem rolloutLoss_nonneg {E : Type*} [SeminormedAddCommGroup E] {N : ℕ} (Q : ℕ)
    (Φ N_θ : E → E) (U₀ : Fin N → E) :
    0 ≤ rolloutLoss (Q := Q) Φ N_θ U₀ := by
  rw [rolloutLoss_def]
  have hcoeff : 0 ≤ 1 / ((N : ℝ) * (Q : ℝ)) := by positivity
  have hsum :
      0 ≤ ∑ n : Fin N, ∑ q : Fin Q, ‖N_θ^[q.1 + 1] (U₀ n) - Φ^[q.1 + 1] (U₀ n)‖ ^ 2 := by
    refine Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun q _ ↦ ?_
    exact sq_nonneg _
  exact mul_nonneg hcoeff hsum

/-- If `N_θ` reproduces the target trajectory on every initial condition and rollout step
`1, …, Q`, then `rolloutLoss Φ N_θ U₀ = 0`. -/
theorem rolloutLoss_eq_zero_of_exact {E : Type*} [SeminormedAddCommGroup E] {N : ℕ} (Q : ℕ)
    (Φ N_θ : E → E) (U₀ : Fin N → E)
    (hexact : ∀ (n : Fin N) (q : Fin Q), N_θ^[q.1 + 1] (U₀ n) = Φ^[q.1 + 1] (U₀ n)) :
    rolloutLoss (Q := Q) Φ N_θ U₀ = 0 := by
  rw [rolloutLoss_def]
  have hsum :
      (∑ n : Fin N, ∑ q : Fin Q, ‖N_θ^[q.1 + 1] (U₀ n) - Φ^[q.1 + 1] (U₀ n)‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    simp [hexact n q]
  rw [hsum, mul_zero]

/-- The noise-injected rollout loss `\eqref{eq:lossNoise}` is always nonnegative. -/
theorem noisyRolloutLoss_nonneg {E : Type*} [SeminormedAddCommGroup E] {N : ℕ} (Q : ℕ)
    (Φ N_θ : E → E) (U₀ δ : Fin N → E) :
    0 ≤ noisyRolloutLoss (Q := Q) Φ N_θ U₀ δ := by
  rw [noisyRolloutLoss_def]
  have hcoeff : 0 ≤ 1 / ((N : ℝ) * (Q : ℝ)) := by positivity
  have hsum :
      0 ≤ ∑ n : Fin N, ∑ q : Fin Q, ‖N_θ^[q.1 + 1] (U₀ n + δ n) - Φ^[q.1 + 1] (U₀ n)‖ ^ 2 := by
    refine Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun q _ ↦ ?_
    exact sq_nonneg _
  exact mul_nonneg hcoeff hsum

/-- Setting the noise perturbation `δ = 0` recovers the standard rollout loss. -/
theorem noisyRolloutLoss_zero_eq_rolloutLoss {E : Type*} [SeminormedAddCommGroup E] {N : ℕ} (Q : ℕ)
    (Φ N_θ : E → E) (U₀ : Fin N → E) :
    noisyRolloutLoss (Q := Q) Φ N_θ U₀ 0 = rolloutLoss (Q := Q) Φ N_θ U₀ := by
  simp [noisyRolloutLoss_def, rolloutLoss_def]

/-! ### Section 3.1: Local Error Splitting, Erratum Witness, and Grönwall Bound -/

/-- Local error splitting `\eqref{eq:errorSplit}`: when `U¹ = Φ_F U⁰ + s_err + ε¹`, the
one-step prediction error `‖U¹ - Ψ_Fθ U⁰‖` is bounded by the sum of measurement error `‖ε¹‖`,
spatial discretization error `‖s_err‖`, numerical integrator truncation error `‖Φ_F U⁰ - Ψ_F U⁰‖`,
and network approximation discrepancy `‖Ψ_F U⁰ - Ψ_Fθ U⁰‖`. -/
theorem local_error_splitting {E : Type*} [SeminormedAddCommGroup E]
    (U₀ U₁ s_err ε₁ : E) (Φ_F Ψ_F Ψ_Fθ : E → E)
    (hdata : U₁ = Φ_F U₀ + s_err + ε₁) :
    ‖U₁ - Ψ_Fθ U₀‖ ≤
      ‖ε₁‖ + ‖s_err‖ + ‖Φ_F U₀ - Ψ_F U₀‖ + ‖Ψ_F U₀ - Ψ_Fθ U₀‖ := by
  have hdecomp :
      U₁ - Ψ_Fθ U₀ = ε₁ + s_err + ((Φ_F U₀ - Ψ_F U₀) + (Ψ_F U₀ - Ψ_Fθ U₀)) := by
    rw [hdata]
    abel
  calc
    ‖U₁ - Ψ_Fθ U₀‖
      = ‖ε₁ + s_err + ((Φ_F U₀ - Ψ_F U₀) + (Ψ_F U₀ - Ψ_Fθ U₀))‖ := by rw [hdecomp]
    _ ≤ ‖ε₁ + s_err‖ + ‖(Φ_F U₀ - Ψ_F U₀) + (Ψ_F U₀ - Ψ_Fθ U₀)‖ := norm_add_le _ _
    _ ≤ (‖ε₁‖ + ‖s_err‖) + (‖Φ_F U₀ - Ψ_F U₀‖ + ‖Ψ_F U₀ - Ψ_Fθ U₀‖) :=
        add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ = ‖ε₁‖ + ‖s_err‖ + ‖Φ_F U₀ - Ψ_F U₀‖ + ‖Ψ_F U₀ - Ψ_Fθ U₀‖ := by ring

/-- Counterexample refuting the unnumbered display inequality on line 172 of `main.tex`:
with zero measurement error `ε¹ = 0`, exact spatial discretization (`s_err = 0`, `U¹ = Φ_F(1)`),
exact vector field `F = 0` (continuous flow `Φ_F(t) = U⁰`), and learned vector field
`F_θ(U) = -U` (continuous flow `Φ_{F_θ}(t) = exp(-t) U⁰`) integrated over `δt = 1` by forward
Euler `Ψ(G, U) = forwardEulerStep G 1 U`, we have `Ψ(F, U⁰) = Φ_F(1)` and `Ψ(F_θ, U⁰) = 0`, so
`‖U¹ - Ψ(F_θ, U⁰)‖ = 1` whereas `‖Φ_F(1) - Φ_{F_θ}(1)‖ = 1 - exp(-1) < 1`. -/
theorem erratum_line172_counterexample :
    ∃ (U₀ U₁ ε₁ : EuclideanSpace ℝ (Fin 1))
      (F F_θ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (Φ_F Φ_Fθ : ℝ → EuclideanSpace ℝ (Fin 1)),
      let Ψ : (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) →
          EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
        fun G U ↦ forwardEulerStep G 1 U
      Φ_F 0 = U₀ ∧ Φ_Fθ 0 = U₀ ∧
      (∀ t : ℝ, HasDerivAt Φ_F (F (Φ_F t)) t) ∧
      (∀ t : ℝ, HasDerivAt Φ_Fθ (F_θ (Φ_Fθ t)) t) ∧
      U₁ = Φ_F 1 + 0 + ε₁ ∧
      ε₁ = 0 ∧
      Φ_F 1 = Ψ F U₀ ∧
      ‖Φ_F 1 - Φ_Fθ 1‖ < ‖U₁ - Ψ F_θ U₀‖ := by
  let U₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let F_θ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun U ↦ -U
  let Φ_F : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ U₀
  let Φ_Fθ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (Real.exp (-t)) • U₀
  refine ⟨U₀, U₀, 0, F, F_θ, Φ_F, Φ_Fθ, rfl, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · simp [Φ_Fθ]
  · exact fun t ↦ hasDerivAt_const t U₀
  · intro t
    have h := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).smul_const U₀
    rw [mul_neg, mul_one, neg_smul] at h
    exact h
  · simp [Φ_F]
  · simp [Φ_F, F, forwardEulerStep_apply]
  · have hU₀ : ‖U₀‖ = 1 := by simp [U₀]
    have hΨ : forwardEulerStep F_θ 1 U₀ = 0 := by simp [F_θ, forwardEulerStep_apply]
    have hrhs : ‖U₀ - forwardEulerStep F_θ 1 U₀‖ = 1 := by rw [hΨ, sub_zero, hU₀]
    have hdiff : Φ_F 1 - Φ_Fθ 1 = (1 - Real.exp (-1)) • U₀ := by
      simp only [Φ_F, Φ_Fθ, sub_smul, one_smul]
    have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
    have hlhs : ‖Φ_F 1 - Φ_Fθ 1‖ = 1 - Real.exp (-1) := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith), hU₀, mul_one]
    rw [hlhs, hrhs]
    linarith

/-- Repaired form of the line-172 inequality including the numerical method defect
`‖Φ_Fθ U₀ - Ψ_Fθ U₀‖` for `F_θ`. -/
theorem local_error_splitting_repaired {E : Type*} [SeminormedAddCommGroup E]
    (U₀ U₁ s_err ε₁ : E) (Φ_F Ψ_F Φ_Fθ Ψ_Fθ : E → E)
    (hdata : U₁ = Φ_F U₀ + s_err + ε₁) :
    ‖U₁ - Ψ_Fθ U₀‖ ≤
      ‖ε₁‖ + ‖s_err‖ + ‖Φ_F U₀ - Ψ_F U₀‖ + ‖Ψ_F U₀ - Φ_F U₀‖ +
        ‖Φ_F U₀ - Φ_Fθ U₀‖ + ‖Φ_Fθ U₀ - Ψ_Fθ U₀‖ := by
  have h1 := local_error_splitting U₀ U₁ s_err ε₁ Φ_F Ψ_F Ψ_Fθ hdata
  have h2 :
      ‖Ψ_F U₀ - Ψ_Fθ U₀‖ ≤
        ‖Ψ_F U₀ - Φ_F U₀‖ + ‖Φ_F U₀ - Φ_Fθ U₀‖ + ‖Φ_Fθ U₀ - Ψ_Fθ U₀‖ := by
    have heq :
        Ψ_F U₀ - Ψ_Fθ U₀ = (Ψ_F U₀ - Φ_F U₀) + (Φ_F U₀ - Φ_Fθ U₀) + (Φ_Fθ U₀ - Ψ_Fθ U₀) := by
      abel
    calc
      ‖Ψ_F U₀ - Ψ_Fθ U₀‖
        = ‖(Ψ_F U₀ - Φ_F U₀) + (Φ_F U₀ - Φ_Fθ U₀) + (Φ_Fθ U₀ - Ψ_Fθ U₀)‖ := by rw [heq]
      _ ≤ ‖(Ψ_F U₀ - Φ_F U₀) + (Φ_F U₀ - Φ_Fθ U₀)‖ + ‖Φ_Fθ U₀ - Ψ_Fθ U₀‖ := norm_add_le _ _
      _ ≤ ‖Ψ_F U₀ - Φ_F U₀‖ + ‖Φ_F U₀ - Φ_Fθ U₀‖ + ‖Φ_Fθ U₀ - Ψ_Fθ U₀‖ := by
          gcongr
          exact norm_add_le _ _
  linarith

private lemma gronwallBound_zero_le_mul_exp {K M_err δt : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M_err) :
    gronwallBound 0 K M_err δt ≤ δt * Real.exp (K * δt) * M_err := by
  by_cases hK0 : K = 0
  · subst hK0
    simp [gronwallBound, mul_comm]
  · simp only [gronwallBound, hK0, ↓reduceIte]
    have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have hexp_ineq : 1 - K * δt ≤ Real.exp (-(K * δt)) := by
      have h := Real.add_one_le_exp (-(K * δt))
      linarith
    have hexp_pos : 0 < Real.exp (K * δt) := Real.exp_pos _
    have hprod : (1 - K * δt) * Real.exp (K * δt) ≤ 1 := by
      calc
        (1 - K * δt) * Real.exp (K * δt)
          ≤ Real.exp (-(K * δt)) * Real.exp (K * δt) :=
            mul_le_mul_of_nonneg_right hexp_ineq (le_of_lt hexp_pos)
        _ = Real.exp (-(K * δt) + K * δt) := (Real.exp_add _ _).symm
        _ = 1 := by simp
    have hsub : Real.exp (K * δt) - 1 ≤ K * (δt * Real.exp (K * δt)) := by
      linarith
    have hdiv : (Real.exp (K * δt) - 1) / K ≤ δt * Real.exp (K * δt) :=
      (div_le_iff₀' hKpos).mpr hsub
    calc
      0 * Real.exp (K * δt) + M_err / K * (Real.exp (K * δt) - 1)
        = M_err * ((Real.exp (K * δt) - 1) / K) := by ring
      _ ≤ M_err * (δt * Real.exp (K * δt)) := mul_le_mul_of_nonneg_left hdiv hM
      _ = δt * Real.exp (K * δt) * M_err := by ring

/-- Compact-domain Grönwall flow bound `\eqref{eq:timeBound}`: if `Φ_F` and `Φ_{F_θ}` start at
`U₀`, stay in `Ω` on `[0, δt)`, `F` is `K`-Lipschitz on `Ω`, and `‖F_θ(V) - F(V)‖ ≤ M_err` on `Ω`,
then `‖Φ_F(δt) - Φ_{F_θ}(δt)‖ ≤ δt * exp(K * δt) * M_err`. -/
theorem gronwall_flow_error_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {F F_θ : E → E} {Φ_F Φ_Fθ : ℝ → E} {U₀ : E} {δt M_err : ℝ} {K : ℝ≥0}
    (hδt : 0 ≤ δt) (hM : 0 ≤ M_err)
    (hinit_F : Φ_F 0 = U₀) (hinit_Fθ : Φ_Fθ 0 = U₀)
    (hcont_F : ContinuousOn Φ_F (Set.Icc 0 δt))
    (hcont_Fθ : ContinuousOn Φ_Fθ (Set.Icc 0 δt))
    (hode_F : ∀ s ∈ Set.Ico 0 δt, HasDerivWithinAt Φ_F (F (Φ_F s)) (Set.Ici s) s)
    (hode_Fθ : ∀ s ∈ Set.Ico 0 δt, HasDerivWithinAt Φ_Fθ (F_θ (Φ_Fθ s)) (Set.Ici s) s)
    (hmem_F : ∀ s ∈ Set.Ico 0 δt, Φ_F s ∈ Ω)
    (hmem_Fθ : ∀ s ∈ Set.Ico 0 δt, Φ_Fθ s ∈ Ω)
    (hLip : LipschitzOnWith K F Ω)
    (happrox : ∀ V ∈ Ω, ‖F_θ V - F V‖ ≤ M_err) :
    ‖Φ_F δt - Φ_Fθ δt‖ ≤ δt * Real.exp ((K : ℝ) * δt) * M_err := by
  have hgron :=
    dist_le_of_approx_trajectories_ODE_of_mem
      (v := fun _ ↦ F) (s := fun _ ↦ Ω) (K := K)
      (f := Φ_F) (f' := fun s ↦ F (Φ_F s)) (εf := 0)
      (g := Φ_Fθ) (g' := fun s ↦ F_θ (Φ_Fθ s)) (εg := M_err)
      (δ := 0) (a := 0) (b := δt)
      (fun _ _ ↦ hLip)
      hcont_F hode_F
      (fun s _ ↦ by simp)
      hmem_F
      hcont_Fθ hode_Fθ
      (fun s hs ↦ by
        rw [dist_eq_norm]
        exact happrox (Φ_Fθ s) (hmem_Fθ s hs))
      hmem_Fθ
      (by simp [hinit_F, hinit_Fθ])
      δt ⟨hδt, le_rfl⟩
  rw [dist_eq_norm, sub_zero, zero_add] at hgron
  exact hgron.trans (gronwallBound_zero_le_mul_exp K.coe_nonneg hM)

/-- Literal `\eqref{eq:timeBound}` form of `gronwall_flow_error_bound` using the supremum
`sSup ((fun V ↦ ‖F_θ V - F V‖) '' Ω)` directly. -/
theorem gronwall_flow_error_bound_sSup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {F F_θ : E → E} {Φ_F Φ_Fθ : ℝ → E} {U₀ : E} {δt : ℝ} {K : ℝ≥0}
    (hδt : 0 ≤ δt)
    (hΩ_ne : Ω.Nonempty)
    (hΩ_bdd : BddAbove ((fun V ↦ ‖F_θ V - F V‖) '' Ω))
    (hinit_F : Φ_F 0 = U₀) (hinit_Fθ : Φ_Fθ 0 = U₀)
    (hcont_F : ContinuousOn Φ_F (Set.Icc 0 δt))
    (hcont_Fθ : ContinuousOn Φ_Fθ (Set.Icc 0 δt))
    (hode_F : ∀ s ∈ Set.Ico 0 δt, HasDerivWithinAt Φ_F (F (Φ_F s)) (Set.Ici s) s)
    (hode_Fθ : ∀ s ∈ Set.Ico 0 δt, HasDerivWithinAt Φ_Fθ (F_θ (Φ_Fθ s)) (Set.Ici s) s)
    (hmem_F : ∀ s ∈ Set.Ico 0 δt, Φ_F s ∈ Ω)
    (hmem_Fθ : ∀ s ∈ Set.Ico 0 δt, Φ_Fθ s ∈ Ω)
    (hLip : LipschitzOnWith K F Ω) :
    ‖Φ_F δt - Φ_Fθ δt‖ ≤
      δt * Real.exp ((K : ℝ) * δt) * sSup ((fun V ↦ ‖F_θ V - F V‖) '' Ω) := by
  obtain ⟨V₀, hV₀⟩ := hΩ_ne
  have hM : 0 ≤ sSup ((fun V ↦ ‖F_θ V - F V‖) '' Ω) :=
    (norm_nonneg (F_θ V₀ - F V₀)).trans (le_csSup hΩ_bdd ⟨V₀, hV₀, rfl⟩)
  exact gronwall_flow_error_bound hδt hM hinit_F hinit_Fθ hcont_F hcont_Fθ hode_F hode_Fθ
    hmem_F hmem_Fθ hLip fun V hV ↦ le_csSup hΩ_bdd ⟨V, hV, rfl⟩

/-- Order-`q` corollary `\eqref{eq:gronwall}`: when `sup_{V ∈ Ω} ‖F_θ(V) - F(V)‖ ≤ δt^q`,
the flow discrepancy satisfies `‖Φ_F(δt) - Φ_{F_θ}(δt)‖ ≤ δt^(q + 1) * exp(K * δt)`. -/
theorem gronwall_order_q_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {F F_θ : E → E} {Φ_F Φ_Fθ : ℝ → E} {U₀ : E} {δt : ℝ} {q : ℕ} {K : ℝ≥0}
    (hδt : 0 ≤ δt)
    (hinit_F : Φ_F 0 = U₀) (hinit_Fθ : Φ_Fθ 0 = U₀)
    (hcont_F : ContinuousOn Φ_F (Set.Icc 0 δt))
    (hcont_Fθ : ContinuousOn Φ_Fθ (Set.Icc 0 δt))
    (hode_F : ∀ s ∈ Set.Ico 0 δt, HasDerivWithinAt Φ_F (F (Φ_F s)) (Set.Ici s) s)
    (hode_Fθ : ∀ s ∈ Set.Ico 0 δt, HasDerivWithinAt Φ_Fθ (F_θ (Φ_Fθ s)) (Set.Ici s) s)
    (hmem_F : ∀ s ∈ Set.Ico 0 δt, Φ_F s ∈ Ω)
    (hmem_Fθ : ∀ s ∈ Set.Ico 0 δt, Φ_Fθ s ∈ Ω)
    (hLip : LipschitzOnWith K F Ω)
    (happrox : ∀ V ∈ Ω, ‖F_θ V - F V‖ ≤ δt ^ q) :
    ‖Φ_F δt - Φ_Fθ δt‖ ≤ δt ^ (q + 1) * Real.exp ((K : ℝ) * δt) := by
  have hb :=
    gronwall_flow_error_bound hδt (pow_nonneg hδt q) hinit_F hinit_Fθ hcont_F hcont_Fθ
      hode_F hode_Fθ hmem_F hmem_Fθ hLip happrox
  calc
    ‖Φ_F δt - Φ_Fθ δt‖
      ≤ δt * Real.exp ((K : ℝ) * δt) * δt ^ q := hb
    _ = δt ^ (q + 1) * Real.exp ((K : ℝ) * δt) := by
        rw [pow_succ']
        ring

/-- Non-vacuity witness instantiating `gronwall_flow_error_bound` and `gronwall_order_q_bound`
on `ℝ` with `Ω = [-2, 2]`, `F(u) = 0`, `F_θ(u) = (1 / 2)^2`, `Φ_F(s) = 1`,
`Φ_Fθ(s) = 1 + s * (1 / 2)^2`, `U₀ = 1`, `δt = 1 / 2`, `q = 2`, and `K = 0`. -/
theorem exists_gronwall_flow_error_witness :
    ∃ (Ω : Set ℝ) (F F_θ : ℝ → ℝ) (Φ_F Φ_Fθ : ℝ → ℝ) (U₀ δt M_err : ℝ) (q : ℕ) (K : ℝ≥0),
      0 ≤ δt ∧ 0 ≤ M_err ∧
      Φ_F 0 = U₀ ∧ Φ_Fθ 0 = U₀ ∧
      ContinuousOn Φ_F (Set.Icc 0 δt) ∧
      ContinuousOn Φ_Fθ (Set.Icc 0 δt) ∧
      (∀ s ∈ Set.Ico 0 δt, HasDerivWithinAt Φ_F (F (Φ_F s)) (Set.Ici s) s) ∧
      (∀ s ∈ Set.Ico 0 δt, HasDerivWithinAt Φ_Fθ (F_θ (Φ_Fθ s)) (Set.Ici s) s) ∧
      (∀ s ∈ Set.Ico 0 δt, Φ_F s ∈ Ω) ∧
      (∀ s ∈ Set.Ico 0 δt, Φ_Fθ s ∈ Ω) ∧
      LipschitzOnWith K F Ω ∧
      (∀ V ∈ Ω, ‖F_θ V - F V‖ ≤ M_err) ∧
      (∀ V ∈ Ω, ‖F_θ V - F V‖ ≤ δt ^ q) ∧
      ‖Φ_F δt - Φ_Fθ δt‖ ≤ δt * Real.exp ((K : ℝ) * δt) * M_err ∧
      ‖Φ_F δt - Φ_Fθ δt‖ ≤ δt ^ (q + 1) * Real.exp ((K : ℝ) * δt) := by
  let Ω : Set ℝ := Set.Icc (-2) 2
  let F : ℝ → ℝ := fun _ ↦ 0
  let F_θ : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ) ^ 2
  let Φ_F : ℝ → ℝ := fun _ ↦ 1
  let Φ_Fθ : ℝ → ℝ := fun s ↦ 1 + s * (1 / 2 : ℝ) ^ 2
  have hδt : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hM : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 2 := by norm_num
  have hinit_F : Φ_F 0 = 1 := rfl
  have hinit_Fθ : Φ_Fθ 0 = 1 := by simp [Φ_Fθ]
  have hcont_F : ContinuousOn Φ_F (Set.Icc 0 (1 / 2)) := continuousOn_const
  have hcont_Fθ : ContinuousOn Φ_Fθ (Set.Icc 0 (1 / 2)) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
  have hode_F : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 2), HasDerivWithinAt Φ_F (F (Φ_F s)) (Set.Ici s) s :=
    fun s _ ↦ hasDerivWithinAt_const s (Set.Ici s) (1 : ℝ)
  have hode_Fθ :
      ∀ s ∈ Set.Ico (0 : ℝ) (1 / 2), HasDerivWithinAt Φ_Fθ (F_θ (Φ_Fθ s)) (Set.Ici s) s := by
    intro s _
    have hd : HasDerivAt Φ_Fθ (1 * (1 / 2 : ℝ) ^ 2) s :=
      ((hasDerivAt_id s).mul_const ((1 / 2 : ℝ) ^ 2)).const_add 1
    rw [one_mul] at hd
    exact hd.hasDerivWithinAt
  have hmem_F : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 2), Φ_F s ∈ Ω :=
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hmem_Fθ : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 2), Φ_Fθ s ∈ Ω := by
    intro s hs
    rcases hs with ⟨hs0, hs1⟩
    dsimp only [Ω, Φ_Fθ, Set.mem_Icc]
    constructor <;> linarith
  have hLip : LipschitzOnWith 0 F Ω :=
    LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp [F]
  have happrox : ∀ V ∈ Ω, ‖F_θ V - F V‖ ≤ (1 / 2 : ℝ) ^ 2 := by
    intro _ _
    simp only [F_θ, F, sub_zero, Real.norm_eq_abs]
    norm_num
  have happrox_q : ∀ V ∈ Ω, ‖F_θ V - F V‖ ≤ (1 / 2 : ℝ) ^ 2 := happrox
  refine ⟨Ω, F, F_θ, Φ_F, Φ_Fθ, 1, 1 / 2, (1 / 2 : ℝ) ^ 2, 2, 0,
    hδt, hM, hinit_F, hinit_Fθ, hcont_F, hcont_Fθ, hode_F, hode_Fθ,
    hmem_F, hmem_Fθ, hLip, happrox, happrox_q, ?_, ?_⟩
  · exact gronwall_flow_error_bound hδt hM hinit_F hinit_Fθ hcont_F hcont_Fθ
      hode_F hode_Fθ hmem_F hmem_Fθ hLip happrox
  · exact gronwall_order_q_bound hδt hinit_F hinit_Fθ hcont_F hcont_Fθ
      hode_F hode_Fθ hmem_F hmem_Fθ hLip happrox_q

end Papers.arxiv_2305_00723
