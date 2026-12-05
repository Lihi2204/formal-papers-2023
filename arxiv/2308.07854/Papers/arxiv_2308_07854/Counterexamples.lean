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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2308_07854.PerformanceBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Counterexamples for Unguarded Claims in `arXiv:2308.07854v1`

Provides compiling counterexamples on controllable 1D linear time-invariant systems with strictly
positive-definite, proper quadratic running costs (compact target `A = {0}`) refuting four unguarded
claims in `arXiv:2308.07854v1` (documented in `README.md`), each with an exact previous-step
optimal `N`-step sequence `u_tilde` where applicable:
- `counterexample_remark2`: refutes Remark 2 (eq. (18)) for fixed `u_tilde` without prefix
  alignment, even when `u_tilde` minimizes the `N`-step cost from a previous state `x_prev`.
- `counterexample_lemma_ranking`: refutes the second inequality
  `V_∞^{μ_N}(x) ≤ V_∞^{μ_N^{DMB}}(x)` of Lemma `\ref{lemma:ranking}` (eq. (21)) and its
  relative-suboptimality Remark, even when `u_tilde` is `N`-step optimal from `x_prev`.
- `counterexample_proposition2`: refutes Proposition `\ref{proposition2}` (eqs. (31)–(32))
  for `0 < γ < 1`.
- `counterexample_theorem2`: refutes the unqualified Theorem `\ref{thm2}` (eq. (39)) when
  `V_∞(x_{N_B}) ≤ V_∞(x)` fails, even when `u_tilde` is `N`-step optimal from `x_prev`.

## Main declarations

- `Papers.arxiv_2308_07854.lti1DStep`, `lti1DCost`
- `Papers.arxiv_2308_07854.lti1D_closedLoopInfCost_linear`, `halfLTI_setup`,
  `predictedState_two`, `blockedCost_two`, `lti1DCost_pd_proper`
- `Papers.arxiv_2308_07854.counterexample_remark2`
- `Papers.arxiv_2308_07854.counterexample_lemma_ranking`
- `Papers.arxiv_2308_07854.counterexample_proposition2`
- `Papers.arxiv_2308_07854.counterexample_theorem2`
-/

@[expose] public section

namespace Papers.arxiv_2308_07854

open scoped ENNReal

section ScalarLTIToolkit

/-- One-dimensional LTI dynamics `f(x, u) = a * x + u`. -/
def lti1DStep (a : ℝ) (x u : ℝ) : ℝ := a * x + u

/-- Definitional identity for `lti1DStep`. -/
theorem lti1DStep_def (a x u : ℝ) : lti1DStep a x u = a * x + u := rfl

/-- Quadratic running cost `ℓ(x, u) = x² + r * u²` (positive definite and proper w.r.t. `{0}`
for `r > 0`). -/
def lti1DCost (r : ℝ) (x u : ℝ) : ℝ := x ^ 2 + r * u ^ 2

/-- Definitional identity for `lti1DCost`. -/
theorem lti1DCost_def (r x u : ℝ) : lti1DCost r x u = x ^ 2 + r * u ^ 2 := rfl

/-- Nonnegativity of `lti1DCost` for `0 ≤ r`. -/
theorem lti1DCost_nonneg {r : ℝ} (hr : 0 ≤ r) (x u : ℝ) : 0 ≤ lti1DCost r x u := by
  unfold lti1DCost
  positivity

/-- Any control sequence achieving `optValue` is a global minimizer of `finiteCost`. -/
private lemma isMinOn_of_finiteCost_eq_optValue {X U : Type*} {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {N : ℕ} {x : X} {u : ℕ → U}
    (heq : finiteCost f ℓ N x u = optValue f ℓ N x) :
    IsMinOn (finiteCost f ℓ N x) Set.univ u := by
  intro v _
  simpa [Set.mem_ofPred_eq, heq] using optValue_le_finiteCost hℓ N x v

/-- Generic quadratic Bellman step: if `V_k(x) = p * x²` and `ℓ(x, u) + p * f(x, u)²` completes
the square as `a_u * (u - c * x)² + p' * x²` with `a_u ≥ 0`, then `V_{k + 1}(x) = p' * x²` with
receding-horizon optimal feedback `μ_{k + 1}(x) = c * x`. -/
private lemma quad_optValue_step {f ℓ : ℝ → ℝ → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u)
    {k : ℕ} {p a_u c p' : ℝ} (ha : 0 ≤ a_u)
    (hVk : ∀ x : ℝ, optValue f ℓ k x = p * x ^ 2)
    (hid : ∀ x u : ℝ, ℓ x u + p * (f x u) ^ 2 = a_u * (u - c * x) ^ 2 + p' * x ^ 2) :
    (∀ x : ℝ, optValue f ℓ (k + 1) x = p' * x ^ 2) ∧
      IsRHFeedback f ℓ (k + 1) (fun x ↦ c * x) := by
  have hVsucc : ∀ x : ℝ, optValue f ℓ (k + 1) x = p' * x ^ 2 := by
    intro x
    rw [optValue_succ hℓ]
    apply le_antisymm
    · have hmem :
          p' * x ^ 2 ∈ Set.range (fun u₀ : ℝ ↦ ℓ x u₀ + optValue f ℓ k (f x u₀)) := by
        refine ⟨c * x, ?_⟩
        dsimp only
        rw [hVk, hid]
        ring
      have hbdd : BddBelow (Set.range (fun u₀ : ℝ ↦ ℓ x u₀ + optValue f ℓ k (f x u₀))) :=
        ⟨0, by rintro _ ⟨u₀, rfl⟩; exact add_nonneg (hℓ x u₀) (optValue_nonneg hℓ k _)⟩
      exact csInf_le hbdd hmem
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨u₀, rfl⟩
      dsimp only
      rw [hVk, hid]
      nlinarith [sq_nonneg (u₀ - c * x)]
  refine ⟨hVsucc, fun x ↦ ?_⟩
  rw [Nat.add_sub_cancel, hVsucc, hVk, hid]
  ring

/-- One-step optimal value for `lti1DStep` / `lti1DCost`: `V_1(x) = x²`, attained at `μ₁(x) = 0`. -/
private lemma lti1D_optValue_one (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∀ x : ℝ, optValue (lti1DStep a) (lti1DCost r) 1 x = x ^ 2) ∧
      IsRHFeedback (lti1DStep a) (lti1DCost r) 1 (fun _ ↦ 0) := by
  have h := quad_optValue_step (f := lti1DStep a) (ℓ := lti1DCost r) (lti1DCost_nonneg hr)
    (k := 0) (p := 0) (a_u := r) (c := 0) (p' := 1) hr
    (fun x ↦ by simp [optValue_zero])
    (fun x u ↦ by unfold lti1DCost; ring)
  refine ⟨fun x ↦ by simpa using h.1 x, ?_⟩
  simpa using h.2

/-- Riccati induction step for 1D LTI value functions: if `V_k(x) = p * x²` with `p ≥ 0` and
`r > 0`, then `V_{k + 1}(x) = (1 + r * p * a² / (r + p)) * x²` with optimal feedback
`μ_{k + 1}(x) = -(p * a / (r + p)) * x`. -/
private lemma lti1D_optValue_step {a r p : ℝ} (hr : 0 < r) (hp : 0 ≤ p) {k : ℕ}
    (hVk : ∀ x : ℝ, optValue (lti1DStep a) (lti1DCost r) k x = p * x ^ 2) :
    (∀ x : ℝ, optValue (lti1DStep a) (lti1DCost r) (k + 1) x =
        (1 + r * p * a ^ 2 / (r + p)) * x ^ 2) ∧
      IsRHFeedback (lti1DStep a) (lti1DCost r) (k + 1) (fun x ↦ -(p * a / (r + p)) * x) := by
  have hrp : 0 < r + p := by linarith
  exact quad_optValue_step (lti1DCost_nonneg hr.le) hrp.le hVk fun x u ↦ by
    unfold lti1DCost lti1DStep
    field_simp [hrp.ne']
    ring

/-- Closed-loop trajectory of a linear feedback `μ(x) = c * x` on `lti1DStep a`. -/
private lemma lti1D_closedLoopState_linear (a c x : ℝ) (k : ℕ) :
    closedLoopState (lti1DStep a) (fun y ↦ c * y) x k = (a + c) ^ k * x := by
  induction k with
  | zero => simp [closedLoopState_zero]
  | succ k ih =>
    rw [closedLoopState_succ, ih, lti1DStep, pow_succ]
    ring

/-- Infinite-horizon closed-loop cost of a stabilizing linear feedback `μ(x) = c * x`
(`|a + c| < 1`) on `lti1DStep a` for any running cost satisfying `ℓ(y, c * y) = q * y²`
(`q ≥ 0`). -/
private lemma lti1D_closedLoopInfCost_quad {ℓ : ℝ → ℝ → ℝ} {a c q : ℝ} (hq : 0 ≤ q)
    (hℓc : ∀ y : ℝ, ℓ y (c * y) = q * y ^ 2) (hstab : (a + c) ^ 2 < 1) (x : ℝ) :
    closedLoopInfCost (lti1DStep a) ℓ (fun y ↦ c * y) x =
      ENNReal.ofReal (q * x ^ 2 / (1 - (a + c) ^ 2)) := by
  have hterm : ∀ k : ℕ,
      ℓ (closedLoopState (lti1DStep a) (fun y ↦ c * y) x k)
          (c * closedLoopState (lti1DStep a) (fun y ↦ c * y) x k) =
        (q * x ^ 2) * ((a + c) ^ 2) ^ k := by
    intro k
    rw [hℓc, lti1D_closedLoopState_linear, ← pow_mul, mul_comm 2 k, pow_mul]
    ring
  have hgeom : HasSum (fun k : ℕ ↦ ((a + c) ^ 2) ^ k) (1 - (a + c) ^ 2)⁻¹ :=
    hasSum_geometric_of_lt_one (sq_nonneg _) hstab
  have hsum_real :
      HasSum (fun k : ℕ ↦ (q * x ^ 2) * ((a + c) ^ 2) ^ k)
        (q * x ^ 2 / (1 - (a + c) ^ 2)) := by
    rw [div_eq_mul_inv]
    exact hgeom.mul_left _
  have hnonneg : ∀ k : ℕ, 0 ≤ (q * x ^ 2) * ((a + c) ^ 2) ^ k := fun k ↦ by positivity
  rw [closedLoopInfCost_def]
  have hcongr :
      (fun k : ℕ ↦ ENNReal.ofReal
          (ℓ (closedLoopState (lti1DStep a) (fun y ↦ c * y) x k)
            (c * closedLoopState (lti1DStep a) (fun y ↦ c * y) x k))) =
        (fun k : ℕ ↦ ENNReal.ofReal ((q * x ^ 2) * ((a + c) ^ 2) ^ k)) := by
    funext k
    rw [hterm k]
  rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum_real.summable, hsum_real.tsum_eq]

/-- Infinite-horizon closed-loop cost of a stabilizing linear feedback `μ(x) = c * x`
(`|a + c| < 1`) on `lti1DStep a` with `lti1DCost r`. -/
theorem lti1D_closedLoopInfCost_linear {a c r : ℝ} (hr : 0 ≤ r) (hstab : (a + c) ^ 2 < 1)
    (x : ℝ) :
    closedLoopInfCost (lti1DStep a) (lti1DCost r) (fun y ↦ c * y) x =
      ENNReal.ofReal ((1 + r * c ^ 2) * x ^ 2 / (1 - (a + c) ^ 2)) :=
  lti1D_closedLoopInfCost_quad (by positivity)
    (fun y ↦ by unfold lti1DCost; ring) hstab x

/-- Shared setup for the controllable 1D LTI benchmark `x(t + 1) = (1 / 2) x(t) + u(t)` with
`ℓ(x, u) = x² + u²` on horizons `k = 1, 2`. -/
theorem halfLTI_setup :
    let f := lti1DStep (1 / 2)
    let ℓ := lti1DCost 1
    let μ : ℕ → ℝ → ℝ := fun k y ↦ if k = 2 then (-(1 / 4 : ℝ)) * y else 0
    (∀ y : ℝ, optValue f ℓ 1 y = y ^ 2) ∧
      (∀ y : ℝ, optValue f ℓ 2 y = (9 / 8 : ℝ) * y ^ 2) ∧
      (∀ k, 1 ≤ k → k ≤ 2 → IsRHFeedback f ℓ k (μ k)) ∧
      GruneValueBound f ℓ 2 μ (1 / 8) ∧
      GruneValueBound f ℓ 2 μ (1 / 3) := by
  intro f ℓ μ
  have h1 := lti1D_optValue_one (1 / 2) (by norm_num : (0 : ℝ) ≤ 1)
  have h2 := lti1D_optValue_step (a := 1 / 2) (r := 1) (p := 1) (by norm_num) (by norm_num)
    (fun y ↦ by rw [h1.1 y, one_mul])
  have hV2 : ∀ y : ℝ, optValue f ℓ 2 y = (9 / 8 : ℝ) * y ^ 2 := fun y ↦ by
    have h := h2.1 y
    dsimp only [f, ℓ]
    rw [h]; ring
  have hRH : ∀ k, 1 ≤ k → k ≤ 2 → IsRHFeedback f ℓ k (μ k) := by
    intro k hk1 hk2
    have hk : k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl
    · have hμ1 : μ 1 = fun _ ↦ 0 := funext fun y ↦ by simp [μ]
      rw [hμ1]; exact h1.2
    · have hμ2 : μ 2 = fun y ↦ -(1 * (1 / 2) / (1 + 1)) * y := funext fun y ↦ by
        simp only [μ, ↓reduceIte]; ring
      rw [hμ2]; exact h2.2
  have hG8 : GruneValueBound f ℓ 2 μ (1 / 8) := by
    refine ⟨fun y ↦ ?_, fun k hk1 hk2 y ↦ ?_⟩
    · rw [hV2, h1.1]; linarith
    · have hk : k = 2 := by omega
      subst hk
      rw [hV2]
      simp only [μ, ↓reduceIte, ℓ, lti1DCost]
      nlinarith [sq_nonneg y]
  have hG3 : GruneValueBound f ℓ 2 μ (1 / 3) := by
    refine ⟨fun y ↦ ?_, fun k hk1 hk2 y ↦ ?_⟩
    · rw [hV2, h1.1]; nlinarith [sq_nonneg y]
    · have hk : k = 2 := by omega
      subst hk
      rw [hV2]
      simp only [μ, ↓reduceIte, ℓ, lti1DCost]
      nlinarith [sq_nonneg y]
  exact ⟨h1.1, hV2, hRH, hG8, hG3⟩

/-- Three-step optimal value on the half-LTI benchmark: `V_3(y) = (77 / 68) * y²`. -/
private lemma halfLTI_optValue_three :
    ∀ y : ℝ, optValue (lti1DStep (1 / 2)) (lti1DCost 1) 3 y = (77 / 68 : ℝ) * y ^ 2 := by
  obtain ⟨_, hV2, _, _, _⟩ := halfLTI_setup
  have h3 := lti1D_optValue_step (a := 1 / 2) (r := 1) (p := 9 / 8)
    (by norm_num) (by norm_num) hV2
  intro y
  rw [h3.1 y]
  ring

/-- One-step predicted state evaluation for `N_B = 1`. -/
private lemma predictedState_one {X U : Type*} (f : X → U → X) (N : ℕ) (u_tilde : ℕ → U) (x : X) :
    predictedState f N 1 u_tilde x = f x (u_tilde (N - 1)) := by
  rw [predictedState_def, openLoopState_succ, openLoopState_zero, blockedPrefix_apply, Nat.add_zero]

/-- Two-step predicted state evaluation for `N_B = 2`. -/
theorem predictedState_two {X U : Type*} (f : X → U → X) (N : ℕ) (u_tilde : ℕ → U) (x : X) :
    predictedState f N 2 u_tilde x =
      f (f x (u_tilde (N - 2))) (u_tilde (N - 2 + 1)) := by
  rw [predictedState_def, openLoopState_succ, openLoopState_succ, openLoopState_zero,
    blockedPrefix_apply, blockedPrefix_apply, Nat.add_zero]

/-- One-step blocked cost evaluation for `N_B = 1`. -/
private lemma blockedCost_one {X U : Type*} (f : X → U → X) (ℓ : X → U → ℝ) (N : ℕ)
    (u_tilde : ℕ → U) (x : X) :
    blockedCost f ℓ N 1 u_tilde x = ℓ x (u_tilde (N - 1)) := by
  rw [blockedCost_def, finiteCost_def, Finset.sum_range_one, openLoopState_zero,
    blockedPrefix_apply, Nat.add_zero]

/-- Two-step blocked cost evaluation for `N_B = 2`. -/
theorem blockedCost_two {X U : Type*} (f : X → U → X) (ℓ : X → U → ℝ) (N : ℕ)
    (u_tilde : ℕ → U) (x : X) :
    blockedCost f ℓ N 2 u_tilde x =
      ℓ x (u_tilde (N - 2)) + ℓ (f x (u_tilde (N - 2))) (u_tilde (N - 2 + 1)) := by
  rw [blockedCost_def, finiteCost_succ, finiteCost_succ, finiteCost_zero, add_zero,
    blockedPrefix_apply, blockedPrefix_apply, Nat.add_zero]

/-- Standing running-cost properties with respect to `A = {0}` for any stage cost `ℓ` satisfying
`ℓ 0 0 = 0` and `y² ≤ ℓ y u`. -/
private lemma pd_proper_of_sq_le {ℓ : ℝ → ℝ → ℝ} (h0 : ℓ 0 0 = 0)
    (hsq_le : ∀ y u : ℝ, y ^ 2 ≤ ℓ y u) :
    (∀ y ∈ ({0} : Set ℝ), ∃ u : ℝ, ℓ y u = 0) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ y u, ε ≤ Metric.infDist y ({0} : Set ℝ) → δ ≤ ℓ y u) ∧
      (∀ M : ℝ, ∃ R : ℝ, ∀ y u, R ≤ Metric.infDist y ({0} : Set ℝ) → M ≤ ℓ y u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact ⟨0, h0⟩
  · intro ε hε
    refine ⟨ε ^ 2, sq_pos_of_pos hε, fun y u hy ↦ ?_⟩
    rw [Metric.infDist_singleton, Real.dist_eq, sub_zero] at hy
    have hsq : ε ^ 2 ≤ y ^ 2 := by
      have h := mul_le_mul hy hy hε.le (abs_nonneg y)
      simpa [sq, abs_mul_abs_self] using h
    exact le_trans hsq (hsq_le y u)
  · intro M
    refine ⟨Real.sqrt (max M 0), fun y u hy ↦ ?_⟩
    rw [Metric.infDist_singleton, Real.dist_eq, sub_zero] at hy
    have hR : 0 ≤ Real.sqrt (max M 0) := Real.sqrt_nonneg _
    have hsq : max M 0 ≤ y ^ 2 := by
      have h := mul_le_mul hy hy hR (abs_nonneg y)
      rw [abs_mul_abs_self, Real.mul_self_sqrt (le_max_right M 0)] at h
      linarith [sq y]
    exact le_trans (le_max_left M 0) (le_trans hsq (hsq_le y u))

/-- Standing running-cost properties of `lti1DCost r` (for `0 ≤ r`) with respect to the compact
singleton target `A = {0}`: vanishes on `A`, positive definite, and proper (coercive). -/
theorem lti1DCost_pd_proper {r : ℝ} (hr : 0 ≤ r) :
    (∀ y ∈ ({0} : Set ℝ), ∃ u : ℝ, lti1DCost r y u = 0) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ y u, ε ≤ Metric.infDist y ({0} : Set ℝ) → δ ≤ lti1DCost r y u) ∧
      (∀ M : ℝ, ∃ R : ℝ, ∀ y u, R ≤ Metric.infDist y ({0} : Set ℝ) → M ≤ lti1DCost r y u) :=
  pd_proper_of_sq_le (by simp [lti1DCost]) fun y u ↦ by
    unfold lti1DCost
    nlinarith [sq_nonneg u]

end ScalarLTIToolkit

section Counterexamples

/-- **Counterexample to Remark 2 (eq. (18)) without prefix alignment**:
on the controllable 1D LTI system `x(t + 1) = (1 / 2) x(t) + u(t)` with strictly
positive-definite, proper quadratic cost `ℓ(x, u) = x² + u²` (compact target `A = {0}`),
horizon `N = 3`, blocking horizons `N₁ = 1 < N₂ = 2 < 3`, and `x = 2`:
- `u_tilde = (-(9 / 2), -1, 0, 0, ...)` is an exact global minimizer of the `3`-step problem from
  the previous state `x_prev = 17` (`J_3(17, u_tilde) = 1309 / 4 = V_3(17)`);
- Yet blocking the last `N₂ = 2` entries `(-1, 0)` yields `V_3^{DMB, 2}(2) = 5`, strictly smaller
  than blocking only the last `N₁ = 1` entry `(0)` which yields `V_3^{DMB, 1}(2) = 41 / 8`. -/
theorem counterexample_remark2 :
    ∃ (f : ℝ → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ) (A : Set ℝ) (N N₁ N₂ : ℕ)
      (x_prev x : ℝ) (u_tilde : ℕ → ℝ),
      IsCompact A ∧ A.Nonempty ∧
      (∀ y u, 0 ≤ ℓ y u) ∧
      (∀ y ∈ A, ∃ u, ℓ y u = 0) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ y u, ε ≤ Metric.infDist y A → δ ≤ ℓ y u) ∧
      (∀ M : ℝ, ∃ R : ℝ, ∀ y u, R ≤ Metric.infDist y A → M ≤ ℓ y u) ∧
      1 ≤ N₁ ∧ N₁ < N₂ ∧ N₂ < N ∧
      IsMinOn (finiteCost f ℓ N x_prev) Set.univ u_tilde ∧
      dmbOptValue f ℓ N N₂ u_tilde x < dmbOptValue f ℓ N N₁ u_tilde x := by
  let f := lti1DStep (1 / 2)
  let ℓ := lti1DCost 1
  let u_tilde : ℕ → ℝ := fun k ↦ match k with | 0 => -(9 / 2) | 1 => -1 | _ => 0
  obtain ⟨hV1, hV2, _, _, _⟩ := halfLTI_setup
  have hV3 := halfLTI_optValue_three
  have hopt : IsMinOn (finiteCost f ℓ 3 17) Set.univ u_tilde := by
    apply isMinOn_of_finiteCost_eq_optValue (lti1DCost_nonneg (by norm_num : (0 : ℝ) ≤ 1))
    rw [finiteCost_succ, finiteCost_succ, finiteCost_succ, finiteCost_zero, hV3]
    dsimp only [f, ℓ, lti1DStep, lti1DCost, u_tilde]
    norm_num
  have hdmb1 : dmbOptValue f ℓ 3 1 u_tilde 2 = 41 / 8 := by
    rw [dmbOptValue_def, blockedCost_one, predictedState_one]
    have hsub : (3 : ℕ) - 1 = 2 := rfl
    rw [hsub, hV2]
    dsimp only [f, ℓ, lti1DStep, lti1DCost, u_tilde]
    norm_num
  have hdmb2 : dmbOptValue f ℓ 3 2 u_tilde 2 = 5 := by
    rw [dmbOptValue_def, blockedCost_two, predictedState_two]
    have hsub : (3 : ℕ) - 2 = 1 := rfl
    rw [hsub, hV1]
    dsimp only [f, ℓ, lti1DStep, lti1DCost, u_tilde]
    norm_num
  obtain ⟨hvan, hpd, hprop⟩ := lti1DCost_pd_proper (r := 1) (by norm_num)
  refine ⟨f, ℓ, {0}, 3, 1, 2, 17, 2, u_tilde,
    isCompact_singleton, Set.singleton_nonempty 0,
    lti1DCost_nonneg (by norm_num), hvan, hpd, hprop,
    by omega, by omega, by omega, hopt, ?_⟩
  rw [hdmb2, hdmb1]
  norm_num

/-- **Counterexample to Lemma `\ref{lemma:ranking}` (eq. (21)) and its Remark**:
on the controllable 1D LTI system `x(t + 1) = 3 x(t) + u(t)` with strictly positive-definite,
proper coupled quadratic cost `ℓ(x, u) = x² + (x + u)² + 2 u²` (compact target `A = {0}`),
prediction horizon `N = 3`, blocking horizon `N_B = 1` (so `N - N_B = 2 ≥ 2`), initial state
`x = 1`, and previous-step optimal `3`-step sequence `u_tilde` from `x_prev = 129 / 16`:
- `μ₂(x) = -(9 / 7) x` and `μ₃(x) = -(101 / 43) x` are the exact receding-horizon optimal
  feedback laws;
- `u_tilde = (-(303 / 16), -(27 / 4), -3, 0, ...)` attains `J_3(129 / 16, u_tilde) = V_3(129 / 16)`;
- `V_∞^{μ₃}(1) = 5123 / 213` (finite, exponentially stable) and `5 / 3 ≤ V_∞(1) < ∞`;
- `V_∞^{μ₃^{DMB}}(1) = 23 < 5123 / 213` (using either `μ₂` or `μ₃` in the tail), refuting both
  `V_∞^{μ_N}(x) ≤ V_∞^{μ_N^{DMB}}(x)` and the relative-suboptimality inequality in the Remark. -/
theorem counterexample_lemma_ranking :
    ∃ (f : ℝ → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ) (A : Set ℝ) (N N_B : ℕ) (u_tilde : ℕ → ℝ)
      (μ_N μ_red : ℝ → ℝ) (x : ℝ),
      IsCompact A ∧ A.Nonempty ∧
      (∀ y u, 0 ≤ ℓ y u) ∧
      (∀ y ∈ A, ∃ u, ℓ y u = 0) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ y u, ε ≤ Metric.infDist y A → δ ≤ ℓ y u) ∧
      (∀ M : ℝ, ∃ R : ℝ, ∀ y u, R ≤ Metric.infDist y A → M ≤ ℓ y u) ∧
      1 ≤ N_B ∧ N_B + 2 ≤ N ∧
      IsRHFeedback f ℓ N μ_N ∧
      IsRHFeedback f ℓ (N - N_B) μ_red ∧
      closedLoopInfCost f ℓ μ_N x ≠ ⊤ ∧
      dmbInfCost f ℓ N N_B u_tilde μ_red x ≠ ⊤ ∧
      dmbInfCost f ℓ N N_B u_tilde μ_red x < closedLoopInfCost f ℓ μ_N x ∧
      dmbInfCost f ℓ N N_B u_tilde μ_N x < closedLoopInfCost f ℓ μ_N x ∧
      (∃ x_prev : ℝ, IsMinOn (finiteCost f ℓ N x_prev) Set.univ u_tilde) ∧
      0 < (infOptValue f ℓ x).toReal ∧
      ¬ (((closedLoopInfCost f ℓ μ_N x).toReal - (infOptValue f ℓ x).toReal) /
            (infOptValue f ℓ x).toReal ≤
          ((dmbInfCost f ℓ N N_B u_tilde μ_red x).toReal - (infOptValue f ℓ x).toReal) /
            (infOptValue f ℓ x).toReal) ∧
      ¬ (((closedLoopInfCost f ℓ μ_N x).toReal - (infOptValue f ℓ x).toReal) /
            (infOptValue f ℓ x).toReal ≤
          ((dmbInfCost f ℓ N N_B u_tilde μ_N x).toReal - (infOptValue f ℓ x).toReal) /
            (infOptValue f ℓ x).toReal) := by
  let f := lti1DStep 3
  let ℓ : ℝ → ℝ → ℝ := fun y u ↦ y ^ 2 + (y + u) ^ 2 + 2 * u ^ 2
  let μ₂ : ℝ → ℝ := fun y ↦ (-(9 / 7 : ℝ)) * y
  let μ₃ : ℝ → ℝ := fun y ↦ (-(101 / 43 : ℝ)) * y
  let u_tilde : ℕ → ℝ := fun k ↦ match k with
    | 0 => -(303 / 16)
    | 1 => -(27 / 4)
    | 2 => -3
    | _ => 0
  have hℓ_nn : ∀ y u : ℝ, 0 ≤ ℓ y u := fun y u ↦ by dsimp only [ℓ]; positivity
  have h1 := quad_optValue_step (f := f) (ℓ := ℓ) hℓ_nn (k := 0) (p := 0) (a_u := 3)
    (c := -(1 / 3)) (p' := 5 / 3) (by norm_num) (fun y ↦ by simp [optValue_zero])
    (fun y u ↦ by dsimp only [ℓ]; ring)
  have h2 := quad_optValue_step (f := f) (ℓ := ℓ) hℓ_nn (k := 1) (p := 5 / 3) (a_u := 14 / 3)
    (c := -(9 / 7)) (p' := 65 / 7) (by norm_num) h1.1
    (fun y u ↦ by dsimp only [f, ℓ, lti1DStep]; ring)
  have h3 := quad_optValue_step (f := f) (ℓ := ℓ) hℓ_nn (k := 2) (p := 65 / 7) (a_u := 86 / 7)
    (c := -(101 / 43)) (p' := 765 / 43) (by norm_num) h2.1
    (fun y u ↦ by dsimp only [f, ℓ, lti1DStep]; ring)
  have hopt_prev : IsMinOn (finiteCost f ℓ 3 (129 / 16)) Set.univ u_tilde := by
    apply isMinOn_of_finiteCost_eq_optValue hℓ_nn
    rw [finiteCost_succ, finiteCost_succ, finiteCost_succ, finiteCost_zero, h3.1]
    dsimp only [f, ℓ, lti1DStep, u_tilde]
    norm_num
  have hcl3 : closedLoopInfCost f ℓ μ₃ 1 = ENNReal.ofReal (5123 / 213) := by
    have h := lti1D_closedLoopInfCost_quad (ℓ := ℓ) (a := 3) (c := -(101 / 43))
      (q := 25615 / 1849) (by norm_num)
      (fun y ↦ by dsimp only [ℓ]; ring) (by norm_num) 1
    convert h using 2
    norm_num
  have hpred : predictedState f 3 1 u_tilde 1 = 0 := by
    rw [predictedState_one]
    dsimp only [f, lti1DStep, u_tilde]
    norm_num
  have hblk : blockedCost f ℓ 3 1 u_tilde 1 = 23 := by
    rw [blockedCost_one]
    dsimp only [ℓ, u_tilde]
    norm_num
  have hzero_cost : ∀ c : ℝ, closedLoopInfCost f ℓ (fun y ↦ c * y) 0 = 0 := by
    intro c
    rw [closedLoopInfCost_def]
    have h0 : ∀ k : ℕ,
        ENNReal.ofReal (ℓ (closedLoopState f (fun y ↦ c * y) 0 k)
          (c * closedLoopState f (fun y ↦ c * y) 0 k)) = 0 := fun k ↦ by
      rw [lti1D_closedLoopState_linear, mul_zero, mul_zero]
      dsimp only [ℓ]
      norm_num
    simp [h0]
  have hdmb2 : dmbInfCost f ℓ 3 1 u_tilde μ₂ 1 = ENNReal.ofReal 23 := by
    rw [dmbInfCost_def, hblk, hpred, hzero_cost, add_zero]
  have hdmb3 : dmbInfCost f ℓ 3 1 u_tilde μ₃ 1 = ENNReal.ofReal 23 := by
    rw [dmbInfCost_def, hblk, hpred, hzero_cost, add_zero]
  have hVinf_fin : infOptValue f ℓ 1 ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hcl3]; exact ENNReal.ofReal_ne_top)
      (infOptValue_le_closedLoopInfCost f ℓ μ₃ 1)
  have hVpos : 0 < (infOptValue f ℓ 1).toReal := by
    have hge : ENNReal.ofReal (5 / 3) ≤ infOptValue f ℓ 1 := by
      have h := ofReal_optValue_le_infOptValue (f := f) hℓ_nn 1 1
      rw [h1.1] at h
      exact le_trans (ENNReal.ofReal_le_ofReal (by norm_num)) h
    have htr := ENNReal.toReal_mono hVinf_fin hge
    rw [ENNReal.toReal_ofReal (by norm_num)] at htr
    linarith
  obtain ⟨hvan, hpd, hprop⟩ := pd_proper_of_sq_le (ℓ := ℓ) (by dsimp only [ℓ]; norm_num)
    fun y u ↦ by dsimp only [ℓ]; nlinarith [sq_nonneg (y + u), sq_nonneg u]
  refine ⟨f, ℓ, {0}, 3, 1, u_tilde, μ₃, μ₂, 1,
    isCompact_singleton, Set.singleton_nonempty 0,
    hℓ_nn, hvan, hpd, hprop,
    by omega, by omega, h3.2, h2.2, ?_, ?_, ?_, ?_, ⟨129 / 16, hopt_prev⟩, hVpos, ?_, ?_⟩
  · rw [hcl3]; exact ENNReal.ofReal_ne_top
  · rw [hdmb2]; exact ENNReal.ofReal_ne_top
  · rw [hdmb2, hcl3]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  · rw [hdmb3, hcl3]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  · rw [hcl3, hdmb2, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
      div_le_div_iff_of_pos_right hVpos]
    linarith
  · rw [hcl3, hdmb3, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
      div_le_div_iff_of_pos_right hVpos]
    linarith

/-- **Counterexample to Proposition `\ref{proposition2}` (eqs. (31)–(32)) for `0 < γ < 1`**:
on the controllable 1D LTI system `x(t + 1) = (1 / 2) x(t) + u(t)` with strictly
positive-definite, proper cost `ℓ(x, u) = x² + u²` (compact target `A = {0}`), prediction
horizon `N = 4`, blocking horizon `N_B = 2` (so `N_B ≥ 2` and reduced horizon `M = N - N_B = 2`),
`γ = 1 / 8 > 0`, `x = 4`, and `u_tilde ≡ 0` (exact `4`-step optimal from `x_prev = 0`):
- `V_1(y) = y²`, `V_2(y) = (9 / 8) y²`, `μ₂(y) = -(1 / 4) y`;
- Assumption 1 (`GruneValueBound`) holds for all `y ∈ ℝ` with `γ = 1 / 8`;
- `x_{N_B} = predictedState f 4 2 u_tilde 4 = 1`;
- Yet `η(1 / 8, 2) * V_2(x_{N_B}) = (64 / 65) * (9 / 8) = 72 / 65 > 1 = V_1(x_{N_B})`. -/
theorem counterexample_proposition2 :
    ∃ (f : ℝ → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ) (A : Set ℝ) (N N_B : ℕ) (u_tilde : ℕ → ℝ)
      (μ : ℕ → ℝ → ℝ) (γ x : ℝ),
      IsCompact A ∧ A.Nonempty ∧
      (∀ y u, 0 ≤ ℓ y u) ∧
      (∀ y ∈ A, ∃ u, ℓ y u = 0) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ y u, ε ≤ Metric.infDist y A → δ ≤ ℓ y u) ∧
      (∀ M : ℝ, ∃ R : ℝ, ∀ y u, R ≤ Metric.infDist y A → M ≤ ℓ y u) ∧
      2 ≤ N_B ∧ N_B + 2 ≤ N ∧ 0 < γ ∧
      (∀ k, 1 ≤ k → k ≤ N - N_B → IsRHFeedback f ℓ k (μ k)) ∧
      GruneValueBound f ℓ (N - N_B) μ γ ∧
      (∃ x_prev : ℝ, IsMinOn (finiteCost f ℓ N x_prev) Set.univ u_tilde) ∧
      ¬ (etaPaper γ (N - N_B) * optValue f ℓ (N - N_B) (predictedState f N N_B u_tilde x) ≤
          optValue f ℓ (N - N_B - 1) (predictedState f N N_B u_tilde x)) := by
  let f := lti1DStep (1 / 2)
  let ℓ := lti1DCost 1
  let u_tilde : ℕ → ℝ := fun _ ↦ 0
  obtain ⟨hV1, hV2, hRH, hG8, _⟩ := halfLTI_setup
  obtain ⟨hvan, hpd, hprop⟩ := lti1DCost_pd_proper (r := 1) (by norm_num)
  have hopt_prev : IsMinOn (finiteCost f ℓ 4 0) Set.univ u_tilde := by
    intro v _
    have hzero : finiteCost f ℓ 4 0 u_tilde = 0 := by
      rw [finiteCost_succ, finiteCost_succ, finiteCost_succ, finiteCost_succ, finiteCost_zero]
      dsimp only [f, ℓ, lti1DStep, lti1DCost, u_tilde]
      norm_num
    simpa [Set.mem_ofPred_eq, hzero] using
      finiteCost_nonneg (f := f) (lti1DCost_nonneg (by norm_num : (0 : ℝ) ≤ 1)) 4 0 v
  have hpred : predictedState f 4 2 u_tilde 4 = 1 := by
    rw [predictedState_two]
    dsimp only [f, lti1DStep, u_tilde]
    norm_num
  refine ⟨f, ℓ, {0}, 4, 2, u_tilde,
    fun k y ↦ if k = 2 then (-(1 / 4 : ℝ)) * y else 0, 1 / 8, 4,
    isCompact_singleton, Set.singleton_nonempty 0,
    lti1DCost_nonneg (by norm_num), hvan, hpd, hprop,
    by omega, by omega, by norm_num, hRH, hG8, ⟨0, hopt_prev⟩, ?_⟩
  rw [hpred]
  simp only [Nat.reduceSub]
  rw [etaPaper_def, hV2, hV1]
  norm_num

/-- **Counterexample to Theorem `\ref{thm2}` (eq. (39)) without `V_∞(x_{N_B}) ≤ V_∞(x)`**:
on the same controllable 1D LTI system `x(t + 1) = (1 / 2) x(t) + u(t)`, `ℓ(x, u) = x² + u²`
(compact target `A = {0}`), with `N = 4`, `N_B = 2` (so `N_B ≥ 2`, `N - N_B = 2`),
`γ = 1 / 3 > 0`, `x = 1 / 10`, and previous-step optimal `4`-step sequence
`u_tilde = (77 / 4, 9 / 2, 1, 0, ...)` from `x_prev = -(145 / 2)`:
- Every hypothesis of Theorem `\ref{thm2}` holds (including eqs. (34), (38), Assumption 1,
  standing positive-definiteness/properness of `ℓ`, `0 < (V_∞(x)).toReal`, and exact `4`-step
  optimality of `u_tilde` from `x_prev`);
- Yet the claimed inequality (39) fails because `x_2 = 21 / 40` has `V_∞^{μ_2}(x_2) ≥ 1 / 4`
  while `V_∞(x) ≤ 1 / 75`. -/
theorem counterexample_theorem2 :
    ∃ (f : ℝ → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ) (A : Set ℝ) (N N_B : ℕ) (u_tilde : ℕ → ℝ)
      (μ : ℕ → ℝ → ℝ) (γ x : ℝ),
      IsCompact A ∧ A.Nonempty ∧
      (∀ y u, 0 ≤ ℓ y u) ∧
      (∀ y ∈ A, ∃ u, ℓ y u = 0) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ y u, ε ≤ Metric.infDist y A → δ ≤ ℓ y u) ∧
      (∀ M : ℝ, ∃ R : ℝ, ∀ y u, R ≤ Metric.infDist y A → M ≤ ℓ y u) ∧
      2 ≤ N_B ∧ N_B + 2 ≤ N ∧ 0 < γ ∧
      γ ^ (N - N_B) < (γ + 1) ^ (N - N_B - 2) ∧
      (N_B : ℝ) < (N : ℝ) - 2 * Real.log (γ + 1) / (Real.log (γ + 1) - Real.log γ) ∧
      (∀ k, 1 ≤ k → k ≤ N - N_B → IsRHFeedback f ℓ k (μ k)) ∧
      GruneValueBound f ℓ (N - N_B) μ γ ∧
      0 < (infOptValue f ℓ x).toReal ∧
      (∃ x_prev : ℝ, IsMinOn (finiteCost f ℓ N x_prev) Set.univ u_tilde) ∧
      ¬ (((dmbInfCost f ℓ N N_B u_tilde (μ (N - N_B)) x).toReal -
            (infOptValue f ℓ x).toReal) / (infOptValue f ℓ x).toReal ≤
          γ ^ (N - N_B) / ((γ + 1) ^ (N - N_B - 2) - γ ^ (N - N_B)) +
            blockedCost f ℓ N N_B u_tilde x / (infOptValue f ℓ x).toReal) := by
  let f := lti1DStep (1 / 2)
  let ℓ := lti1DCost 1
  let μ : ℕ → ℝ → ℝ := fun k y ↦ if k = 2 then (-(1 / 4 : ℝ)) * y else 0
  let u_tilde : ℕ → ℝ := fun k ↦ match k with | 0 => 77 / 4 | 1 => 9 / 2 | 2 => 1 | _ => 0
  obtain ⟨hV1, _, hRH, _, hG⟩ := halfLTI_setup
  have hV3 := halfLTI_optValue_three
  have h4 := lti1D_optValue_step (a := 1 / 2) (r := 1) (p := 77 / 68)
    (by norm_num) (by norm_num) hV3
  have hV4 : ∀ y : ℝ, optValue f ℓ 4 y = (657 / 580 : ℝ) * y ^ 2 := fun y ↦ by
    dsimp only [f, ℓ]
    rw [h4.1 y]
    ring
  have hopt_prev : IsMinOn (finiteCost f ℓ 4 (-(145 / 2))) Set.univ u_tilde := by
    apply isMinOn_of_finiteCost_eq_optValue (lti1DCost_nonneg (by norm_num : (0 : ℝ) ≤ 1))
    rw [finiteCost_succ, finiteCost_succ, finiteCost_succ, finiteCost_succ, finiteCost_zero, hV4]
    dsimp only [f, ℓ, lti1DStep, lti1DCost, u_tilde]
    norm_num
  obtain ⟨hvan, hpd, hprop⟩ := lti1DCost_pd_proper (r := 1) (by norm_num)
  have hthresh : (1 / 3 : ℝ) ^ (4 - 2) < (1 / 3 + 1) ^ (4 - 2 - 2) := by norm_num
  have hNB_log :
      ((2 : ℕ) : ℝ) < (4 : ℕ) -
        2 * Real.log (1 / 3 + 1) / (Real.log (1 / 3 + 1) - Real.log (1 / 3)) :=
    (lemma_blocking_horizon_upper_bound (N := 4) (N_B := 2) (by omega)
      (by norm_num : (0 : ℝ) < 1 / 3)).mp hthresh
  have hVinf_le : infOptValue f ℓ (1 / 10) ≤ ENNReal.ofReal (1 / 75) := by
    have hcl0 := lti1D_closedLoopInfCost_linear (a := 1 / 2) (c := 0) (r := 1)
      (by norm_num) (by norm_num) (1 / 10)
    have hle := infOptValue_le_closedLoopInfCost f ℓ (fun y ↦ (0 : ℝ) * y) (1 / 10)
    refine le_trans hle ?_
    rw [hcl0]
    apply ENNReal.ofReal_le_ofReal
    norm_num
  have hVinf_fin : infOptValue f ℓ (1 / 10) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hVinf_le
  have hVinf_ge : ENNReal.ofReal (1 / 100) ≤ infOptValue f ℓ (1 / 10) := by
    have hle := ofReal_optValue_le_infOptValue (f := f)
      (lti1DCost_nonneg (by norm_num : (0 : ℝ) ≤ 1)) 1 (1 / 10)
    rw [hV1] at hle
    exact le_trans (ENNReal.ofReal_le_ofReal (by norm_num)) hle
  have hVinf_toReal_ge : (1 / 100 : ℝ) ≤ (infOptValue f ℓ (1 / 10)).toReal := by
    have h := ENNReal.toReal_mono hVinf_fin hVinf_ge
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  have hVinf_toReal_le : (infOptValue f ℓ (1 / 10)).toReal ≤ 1 / 75 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hVinf_le
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  have hVpos : 0 < (infOptValue f ℓ (1 / 10)).toReal := by linarith
  have hpred : predictedState f 4 2 u_tilde (1 / 10) = 21 / 40 := by
    rw [predictedState_two]
    dsimp only [f, lti1DStep, u_tilde]
    norm_num
  have hcl2_fin : closedLoopInfCost f ℓ (μ 2) (21 / 40) ≠ ⊤ := by
    have h := (thm_reduced_horizon_suboptimality (lti1DCost_nonneg (by norm_num : (0 : ℝ) ≤ 1))
      (N := 4) (N_B := 2) (by omega) (u_tilde := u_tilde) (by norm_num) hthresh
      (fun k hk1 hk2 ↦ hRH k (by omega) hk2) hG (1 / 10)).1
    rw [hpred] at h
    exact h
  have hcl2_ge : (1 / 4 : ℝ) ≤ (closedLoopInfCost f ℓ (μ 2) (21 / 40)).toReal := by
    have hterm0 : ENNReal.ofReal (ℓ (21 / 40) (μ 2 (21 / 40))) ≤
        closedLoopInfCost f ℓ (μ 2) (21 / 40) := by
      rw [closedLoopInfCost_def]
      exact le_tsum
        (f := fun k ↦ ENNReal.ofReal (ℓ (closedLoopState f (μ 2) (21 / 40) k)
          (μ 2 (closedLoopState f (μ 2) (21 / 40) k)))) 0
    have htr := ENNReal.toReal_mono hcl2_fin hterm0
    rw [ENNReal.toReal_ofReal (lti1DCost_nonneg (by norm_num) _ _)] at htr
    have hval : (1 / 4 : ℝ) ≤ ℓ (21 / 40) (μ 2 (21 / 40)) := by
      simp only [μ, ↓reduceIte, ℓ, lti1DCost]
      norm_num
    linarith
  have hdmb_eq :
      (dmbInfCost f ℓ 4 2 u_tilde (μ 2) (1 / 10)).toReal =
        blockedCost f ℓ 4 2 u_tilde (1 / 10) +
          (closedLoopInfCost f ℓ (μ 2) (21 / 40)).toReal := by
    rw [dmbInfCost_def, hpred, ENNReal.toReal_add ENNReal.ofReal_ne_top hcl2_fin,
      ENNReal.toReal_ofReal (blockedCost_nonneg (lti1DCost_nonneg (by norm_num)) _ _ _ _)]
  refine ⟨f, ℓ, {0}, 4, 2, u_tilde, μ, 1 / 3, 1 / 10,
    isCompact_singleton, Set.singleton_nonempty 0,
    lti1DCost_nonneg (by norm_num), hvan, hpd, hprop,
    by omega, by omega, by norm_num, hthresh, hNB_log, hRH, hG, hVpos,
    ⟨-(145 / 2), hopt_prev⟩, ?_⟩
  simp only [Nat.reduceSub]
  rw [hdmb_eq]
  intro hbad
  have hsimp :
      (blockedCost f ℓ 4 2 u_tilde (1 / 10) +
          (closedLoopInfCost f ℓ (μ 2) (21 / 40)).toReal -
          (infOptValue f ℓ (1 / 10)).toReal) / (infOptValue f ℓ (1 / 10)).toReal =
        ((closedLoopInfCost f ℓ (μ 2) (21 / 40)).toReal - (infOptValue f ℓ (1 / 10)).toReal) /
          (infOptValue f ℓ (1 / 10)).toReal +
        blockedCost f ℓ 4 2 u_tilde (1 / 10) / (infOptValue f ℓ (1 / 10)).toReal := by
    ring
  rw [hsimp] at hbad
  have hrhs : (1 / 3 : ℝ) ^ 2 / ((1 / 3 + 1) ^ 0 - (1 / 3) ^ 2) = 1 / 8 := by norm_num
  rw [hrhs] at hbad
  have h1' :
      ((closedLoopInfCost f ℓ (μ 2) (21 / 40)).toReal - (infOptValue f ℓ (1 / 10)).toReal) /
        (infOptValue f ℓ (1 / 10)).toReal ≤ 1 / 8 := by linarith
  rw [div_le_iff₀ hVpos] at h1'
  linarith

end Counterexamples

end Papers.arxiv_2308_07854
