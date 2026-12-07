module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarit Khirirat, Eduard Gorbunov, Samuel
   Horváth, Rustem Islamov, Fakhri Karray, Peter Richtárik, "Clip21: Error Feedback for Gradient
   Clipping", arXiv:2305.18929 (v1), https://arxiv.org/abs/2305.18929. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18929.Basic

/-!
# Single-Node `Clip21-GD`: Iterates, Lyapunov Function, and Auxiliary Claims

Formalization, under standard Lean axioms, of the single-node (`n = 1`) state recursion, Lyapunov
potential, theoretical stepsize bounds, and one-step auxiliary inequalities for `Clip21-GD`
(`arXiv:2305.18929v1`).

## Main declarations

* `Papers.arxiv_2305_18929.singleNodeState`, `Papers.arxiv_2305_18929.singleNodeIter`,
  `Papers.arxiv_2305_18929.singleNodeVel`, `Papers.arxiv_2305_18929.singleNodePrevVel`,
  `Papers.arxiv_2305_18929.singleNodeLyapunov`,
  `Papers.arxiv_2305_18929.singleNodeQuadStepsize`,
  `Papers.arxiv_2305_18929.singleNodeRadStepsize`,
  `Papers.arxiv_2305_18929.singleNodeMaxStepsize`: single-node `Clip21-GD` state, primal
  iterates `x_k`, gradient estimator `v_k`, shifted previous estimator `v_{k-1}`, Lyapunov
  function `φ_k`, and theoretical stepsize bounds.
* `Papers.arxiv_2305_18929.singleNodeVel_zero_init_zero`,
  `Papers.arxiv_2305_18929.norm_singleNodeVel_zero_init_zero`,
  `Papers.arxiv_2305_18929.norm_grad_sub_singleNodeVel_zero_init_zero`,
  `Papers.arxiv_2305_18929.norm_singleNodeVel_zero_le`: initial velocity and residual bounds.
* `Papers.arxiv_2305_18929.norm_grad_succ_sub_singleNodeVel_le`,
  `Papers.arxiv_2305_18929.norm_singleNodeVel_succ_le`,
  `Papers.arxiv_2305_18929.norm_singleNodeVel_le_of_one_le`,
  `Papers.arxiv_2305_18929.two_mul_L_sqrt_gamma_mul_lyapunov_zero_le`,
  `Papers.arxiv_2305_18929.norm_grad_succ_sub_singleNodeVel_succ_sq_le`,
  `Papers.arxiv_2305_18929.singleNodeLyapunov_succ_le_quadratic`,
  `Papers.arxiv_2305_18929.singleNodeLyapunov_succ_le_of_norm_le`: one-step error propagation,
  inductive velocity bounds, radical stepsize inequality, and quadratic Lyapunov descent step.
* `Papers.arxiv_2305_18929.singleNode_stationary_trajectory`: stationary trajectory invariance
  when `f x₀ - fInf = 0`.

## Source correspondence

From `Clip21-neurIPS.tex` (`arXiv:2305.18929v1`):

* Section 5.1 (Lemma 5.1 stepsize definitions, lines 423–439) and Appendix F (Equations (21)–(26),
  lines 963–978): `singleNodeState`, `singleNodeIter`,
  `singleNodeVel`, `singleNodePrevVel`, `singleNodeVel_eq_convex`,
  `norm_grad_sub_singleNodeVel_sq`, `singleNodeLyapunov`, `singleNodeQuadStepsize`,
  `singleNodeRadStepsize`, `singleNodeMaxStepsize`.
* Appendix F.1 (Claim F.1, lines 983–995): `singleNodeVel_zero_init_zero`,
  `norm_singleNodeVel_zero_init_zero`, `norm_grad_sub_singleNodeVel_zero_init_zero`,
  `norm_singleNodeVel_zero_le`.
* Appendix F.1 (Claim F.2, lines 1015–1019): `norm_grad_succ_sub_singleNodeVel_le`.
* Appendix F.1 (Claim F.3, lines 1035–1040): `norm_singleNodeVel_succ_le`,
  `norm_singleNodeVel_le_of_one_le`.
* Appendix F.1 (Claim F.4, lines 1054–1060): `two_mul_L_sqrt_gamma_mul_lyapunov_zero_le`.
* Appendix F.1 (Claim F.5, Equation (36), lines 1089–1107):
  `norm_grad_succ_sub_singleNodeVel_succ_sq_le`,
  `singleNodeLyapunov_succ_le_quadratic`, `singleNodeLyapunov_succ_le_of_norm_le`.

## Formalization Notes

All main statements in Section 5.1 and Appendices F–H hold under the paper's standing assumptions
(`L > 0`, `τ > 0`, `γ > 0`, and non-stationary initialization `f x₀ > fInf`, with the stationary
case `f x₀ = fInf` verified separately in `singleNode_stationary_trajectory`). Minor in-proof
typographical slips in Appendices F and H (omitting the `1 - 1 / √2` numerator factor in the
displayed maximal stepsize in the proof of Theorem 5.3, printing `1 - 2 / η` for `1 - η / 2` in the
denominator of `β₁`, writing `max (1, τ / ‖∇f(x₀)‖)` for `1 / η` in the intermediate `β₂` bound,
and writing `v_{-1}` for `v₀` in the final `‖∇f(x₀) - v₀‖^2` bound) do not affect the stated
results.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_18929

private lemma sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  nlinarith

private lemma eta_le_one_sub_prod {η : ℝ} (hη_nonneg : 0 ≤ η) (hη_le : η ≤ 1) :
    η ≤ 1 - (1 - η) * (1 - η / 2) := by
  have hnn : 0 ≤ η * (1 - η) / 2 := by positivity
  linarith [show 1 - (1 - η) * (1 - η / 2) - η = η * (1 - η) / 2 by ring]

private lemma one_sub_prod_pos {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1) :
    0 < 1 - (1 - η) * (1 - η / 2) :=
  hη_pos.trans_le (eta_le_one_sub_prod hη_pos.le hη_le)

/-! ### Single-node state, iterates, velocities, Lyapunov function, and stepsizes -/

section SingleNodeDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Coupled state `(x_k, v_k)` of single-node `Clip21-GD`. -/
def singleNodeState (f : E → ℝ) (γ τ : ℝ) (x₀ vInit : E) : ℕ → E × E
  | 0 => (x₀, vInit + clip τ (gradient f x₀ - vInit))
  | k + 1 =>
      let st := singleNodeState f γ τ x₀ vInit k
      let xNext := st.1 - γ • st.2
      (xNext, st.2 + clip τ (gradient f xNext - st.2))

/-- Initial state `(x_0, v_0)` of single-node `Clip21-GD`. -/
@[simp, grind =]
theorem singleNodeState_zero (f : E → ℝ) (γ τ : ℝ) (x₀ vInit : E) :
    singleNodeState f γ τ x₀ vInit 0 = (x₀, vInit + clip τ (gradient f x₀ - vInit)) := by rfl

/-- One-step state recursion of single-node `Clip21-GD` at `k + 1`. -/
@[simp, grind =]
theorem singleNodeState_succ (f : E → ℝ) (γ τ : ℝ) (x₀ vInit : E) (k : ℕ) :
    singleNodeState f γ τ x₀ vInit (k + 1) =
      let st := singleNodeState f γ τ x₀ vInit k
      let xNext := st.1 - γ • st.2
      (xNext, st.2 + clip τ (gradient f xNext - st.2)) := by rfl

/-- Primal iterate sequence `x_k` of single-node `Clip21-GD`. -/
def singleNodeIter (f : E → ℝ) (γ τ : ℝ) (x₀ vInit : E) (k : ℕ) : E :=
  (singleNodeState f γ τ x₀ vInit k).1

/-- Unfolding formula for `singleNodeIter`. -/
theorem singleNodeIter_def (f : E → ℝ) (γ τ : ℝ) (x₀ vInit : E) (k : ℕ) :
    singleNodeIter f γ τ x₀ vInit k = (singleNodeState f γ τ x₀ vInit k).1 := by rfl

/-- Gradient estimator sequence `v_k` of single-node `Clip21-GD`. -/
def singleNodeVel (f : E → ℝ) (γ τ : ℝ) (x₀ vInit : E) (k : ℕ) : E :=
  (singleNodeState f γ τ x₀ vInit k).2

/-- Unfolding formula for `singleNodeVel`. -/
theorem singleNodeVel_def (f : E → ℝ) (γ τ : ℝ) (x₀ vInit : E) (k : ℕ) :
    singleNodeVel f γ τ x₀ vInit k = (singleNodeState f γ τ x₀ vInit k).2 := by rfl

/-- Initial primal iterate `x_0 = x₀`. -/
@[simp, grind =]
theorem singleNodeIter_zero (f : E → ℝ) (γ τ : ℝ) (x₀ vInit : E) :
    singleNodeIter f γ τ x₀ vInit 0 = x₀ := by rfl

/-- Primal iterate recursion `x_{k+1} = x_k - γ • v_k`. -/
@[simp, grind =]
theorem singleNodeIter_succ (f : E → ℝ) (γ τ : ℝ) (x₀ vInit : E) (k : ℕ) :
    singleNodeIter f γ τ x₀ vInit (k + 1) =
      singleNodeIter f γ τ x₀ vInit k - γ • singleNodeVel f γ τ x₀ vInit k := by rfl

/-- Initial gradient estimator `v_0 = vInit + clip τ (∇f(x₀) - vInit)`. -/
@[simp, grind =]
theorem singleNodeVel_zero (f : E → ℝ) (γ τ : ℝ) (x₀ vInit : E) :
    singleNodeVel f γ τ x₀ vInit 0 = vInit + clip τ (gradient f x₀ - vInit) := by rfl

/-- Gradient estimator recursion `v_{k+1} = v_k + clip τ (∇f(x_{k+1}) - v_k)`. -/
@[simp, grind =]
theorem singleNodeVel_succ (f : E → ℝ) (γ τ : ℝ) (x₀ vInit : E) (k : ℕ) :
    singleNodeVel f γ τ x₀ vInit (k + 1) =
      singleNodeVel f γ τ x₀ vInit k +
        clip τ (gradient f (singleNodeIter f γ τ x₀ vInit (k + 1)) -
          singleNodeVel f γ τ x₀ vInit k) := by rfl

/-- Shifted estimator sequence `v_{k-1}` (`vInit` at `k = 0` and `v_m` at `k = m + 1`). -/
def singleNodePrevVel (f : E → ℝ) (γ τ : ℝ) (x₀ vInit : E) : ℕ → E
  | 0 => vInit
  | k + 1 => singleNodeVel f γ τ x₀ vInit k

/-- Shifted estimator at `0` equals `vInit`. -/
@[simp, grind =]
theorem singleNodePrevVel_zero (f : E → ℝ) (γ τ : ℝ) (x₀ vInit : E) :
    singleNodePrevVel f γ τ x₀ vInit 0 = vInit := by rfl

/-- Shifted estimator at `k + 1` equals `singleNodeVel ... k`. -/
@[simp, grind =]
theorem singleNodePrevVel_succ (f : E → ℝ) (γ τ : ℝ) (x₀ vInit : E) (k : ℕ) :
    singleNodePrevVel f γ τ x₀ vInit (k + 1) = singleNodeVel f γ τ x₀ vInit k := by rfl

/-- Unified update identity `v_k = v_{k-1} + clip τ (∇f(x_k) - v_{k-1})` for all `k ≥ 0`. -/
theorem singleNodeVel_eq_prev_add_clip (f : E → ℝ) (γ τ : ℝ) (x₀ vInit : E) (k : ℕ) :
    singleNodeVel f γ τ x₀ vInit k =
      singleNodePrevVel f γ τ x₀ vInit k +
        clip τ (gradient f (singleNodeIter f γ τ x₀ vInit k) -
          singleNodePrevVel f γ τ x₀ vInit k) := by
  cases k <;> rfl

/-- Convex-combination identity `v_k = (1 - η_k) • v_{k-1} + η_k • ∇f(x_k)`. -/
theorem singleNodeVel_eq_convex (f : E → ℝ) (γ τ : ℝ) (x₀ vInit : E) (k : ℕ) :
    let xk := singleNodeIter f γ τ x₀ vInit k
    let vkPrev := singleNodePrevVel f γ τ x₀ vInit k
    let ηk := clipFactor τ (gradient f xk - vkPrev)
    singleNodeVel f γ τ x₀ vInit k = (1 - ηk) • vkPrev + ηk • gradient f xk := by
  intro xk vkPrev ηk
  rw [singleNodeVel_eq_prev_add_clip, clip_eq_clipFactor_smul]
  dsimp only [xk, vkPrev, ηk]
  module

/-- Squared residual identity `‖∇f(x_k) - v_k‖ ^ 2 = (1 - η_k) ^ 2 * ‖∇f(x_k) - v_{k-1}‖ ^ 2`. -/
theorem norm_grad_sub_singleNodeVel_sq (f : E → ℝ) (γ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (x₀ vInit : E) (k : ℕ) :
    let xk := singleNodeIter f γ τ x₀ vInit k
    let vkPrev := singleNodePrevVel f γ τ x₀ vInit k
    let ηk := clipFactor τ (gradient f xk - vkPrev)
    ‖gradient f xk - singleNodeVel f γ τ x₀ vInit k‖ ^ 2 =
      (1 - ηk) ^ 2 * ‖gradient f xk - vkPrev‖ ^ 2 := by
  intro xk vkPrev ηk
  rw [singleNodeVel_eq_prev_add_clip,
    show gradient f xk - (vkPrev + clip τ (gradient f xk - vkPrev)) =
      (gradient f xk - vkPrev) - clip τ (gradient f xk - vkPrev) by module]
  exact norm_sub_clip_sq_eq hτ (gradient f xk - vkPrev)

/-- Lyapunov function `φ_k = f(x_k) - fInf + A * ‖∇f(x_k) - v_k‖ ^ 2` for single-node
`Clip21-GD`, with `η = clipFactor τ (∇f(x_0))` and
`A = γ / (2 * (1 - (1 - η) * (1 - η / 2)))`. -/
def singleNodeLyapunov (f : E → ℝ) (fInf γ τ : ℝ) (x₀ vInit : E) (k : ℕ) : ℝ :=
  let η := clipFactor τ (gradient f x₀)
  let A := γ / (2 * (1 - (1 - η) * (1 - η / 2)))
  f (singleNodeIter f γ τ x₀ vInit k) - fInf +
    A * ‖gradient f (singleNodeIter f γ τ x₀ vInit k) - singleNodeVel f γ τ x₀ vInit k‖ ^ 2

/-- Unfolding formula for `singleNodeLyapunov`. -/
theorem singleNodeLyapunov_def (f : E → ℝ) (fInf γ τ : ℝ) (x₀ vInit : E) (k : ℕ) :
    singleNodeLyapunov f fInf γ τ x₀ vInit k =
      let η := clipFactor τ (gradient f x₀)
      let A := γ / (2 * (1 - (1 - η) * (1 - η / 2)))
      f (singleNodeIter f γ τ x₀ vInit k) - fInf +
        A * ‖gradient f (singleNodeIter f γ τ x₀ vInit k) -
          singleNodeVel f γ τ x₀ vInit k‖ ^ 2 := by rfl

/-- Initial Lyapunov value `φ_0` of single-node `Clip21-GD`. -/
@[simp, grind =]
theorem singleNodeLyapunov_zero (f : E → ℝ) (fInf γ τ : ℝ) (x₀ vInit : E) :
    singleNodeLyapunov f fInf γ τ x₀ vInit 0 =
      let η := clipFactor τ (gradient f x₀)
      let A := γ / (2 * (1 - (1 - η) * (1 - η / 2)))
      f x₀ - fInf +
        A * ‖gradient f x₀ - (vInit + clip τ (gradient f x₀ - vInit))‖ ^ 2 := by rfl

/-- Lyapunov value `φ_{k+1}` of single-node `Clip21-GD` at `k + 1`. -/
@[simp, grind =]
theorem singleNodeLyapunov_succ (f : E → ℝ) (fInf γ τ : ℝ) (x₀ vInit : E) (k : ℕ) :
    singleNodeLyapunov f fInf γ τ x₀ vInit (k + 1) =
      let η := clipFactor τ (gradient f x₀)
      let A := γ / (2 * (1 - (1 - η) * (1 - η / 2)))
      f (singleNodeIter f γ τ x₀ vInit (k + 1)) - fInf +
        A * ‖gradient f (singleNodeIter f γ τ x₀ vInit (k + 1)) -
          singleNodeVel f γ τ x₀ vInit (k + 1)‖ ^ 2 := by rfl

/-- Nonnegativity of `singleNodeLyapunov` whenever `0 ≤ γ`, `0 < τ`, and `∀ y, fInf ≤ f y`. -/
theorem singleNodeLyapunov_nonneg {fInf γ τ : ℝ} {f : E → ℝ}
    (hlow : ∀ y : E, fInf ≤ f y) (hγ : 0 ≤ γ) (hτ : 0 < τ) (x₀ vInit : E) (k : ℕ) :
    0 ≤ singleNodeLyapunov f fInf γ τ x₀ vInit k := by
  rw [singleNodeLyapunov_def]
  have hden := one_sub_prod_pos (clipFactor_pos hτ (gradient f x₀))
    (clipFactor_le_one hτ.le (gradient f x₀))
  exact add_nonneg (sub_nonneg.2 (hlow _))
    (mul_nonneg (div_nonneg hγ (by positivity)) (sq_nonneg _))

/-- Quadratic-branch stepsize upper bound `(1 - 1 / √2) / (L * (1 + √(1 + 2 * β₁)))`. -/
def singleNodeQuadStepsize (f : E → ℝ) (L τ : ℝ) (x₀ : E) : ℝ :=
  let η := clipFactor τ (gradient f x₀)
  let β₁ := (1 - η) ^ 2 * (1 + 2 / η) / (1 - (1 - η) * (1 - η / 2))
  (1 - 1 / Real.sqrt 2) / (L * (1 + Real.sqrt (1 + 2 * β₁)))

/-- Unfolding formula for `singleNodeQuadStepsize`. -/
theorem singleNodeQuadStepsize_def (f : E → ℝ) (L τ : ℝ) (x₀ : E) :
    singleNodeQuadStepsize f L τ x₀ =
      let η := clipFactor τ (gradient f x₀)
      let β₁ := (1 - η) ^ 2 * (1 + 2 / η) / (1 - (1 - η) * (1 - η / 2))
      (1 - 1 / Real.sqrt 2) / (L * (1 + Real.sqrt (1 + 2 * β₁))) := by rfl

/-- Radical-linear stepsize upper bound
`τ ^ 2 / (4 * L ^ 2 * (√F₀ + √(F₀ + τ * G₀ / (√(2 * η) * L))) ^ 2)`. -/
def singleNodeRadStepsize (f : E → ℝ) (fInf L τ : ℝ) (x₀ : E) : ℝ :=
  let η := clipFactor τ (gradient f x₀)
  let F₀ := f x₀ - fInf
  let G₀ := max 0 (‖gradient f x₀‖ - τ)
  τ ^ 2 / (4 * L ^ 2 * (Real.sqrt F₀ + Real.sqrt (F₀ + τ * G₀ / (Real.sqrt (2 * η) * L))) ^ 2)

/-- Unfolding formula for `singleNodeRadStepsize`. -/
theorem singleNodeRadStepsize_def (f : E → ℝ) (fInf L τ : ℝ) (x₀ : E) :
    singleNodeRadStepsize f fInf L τ x₀ =
      let η := clipFactor τ (gradient f x₀)
      let F₀ := f x₀ - fInf
      let G₀ := max 0 (‖gradient f x₀‖ - τ)
      τ ^ 2 / (4 * L ^ 2 *
        (Real.sqrt F₀ + Real.sqrt (F₀ + τ * G₀ / (Real.sqrt (2 * η) * L))) ^ 2) := by rfl

/-- Maximal theoretical stepsize for single-node `Clip21-GD`:
`(1 / L) * min ((1 - 1 / √2) / (1 + √(1 + 2 * β₁))) (τ ^ 2 / (4 * L * (√F₀ + √β₂) ^ 2))`. -/
def singleNodeMaxStepsize (f : E → ℝ) (fInf L τ : ℝ) (x₀ : E) : ℝ :=
  let η := clipFactor τ (gradient f x₀)
  let F₀ := f x₀ - fInf
  let G₀ := max 0 (‖gradient f x₀‖ - τ)
  let β₁ := (1 - η) ^ 2 * (1 + 2 / η) / (1 - (1 - η) * (1 - η / 2))
  let β₂ := F₀ + τ * G₀ / (Real.sqrt (2 * η) * L)
  (1 / L) * min ((1 - 1 / Real.sqrt 2) / (1 + Real.sqrt (1 + 2 * β₁)))
    (τ ^ 2 / (4 * L * (Real.sqrt F₀ + Real.sqrt β₂) ^ 2))

/-- Unfolding formula for `singleNodeMaxStepsize`. -/
theorem singleNodeMaxStepsize_def (f : E → ℝ) (fInf L τ : ℝ) (x₀ : E) :
    singleNodeMaxStepsize f fInf L τ x₀ =
      let η := clipFactor τ (gradient f x₀)
      let F₀ := f x₀ - fInf
      let G₀ := max 0 (‖gradient f x₀‖ - τ)
      let β₁ := (1 - η) ^ 2 * (1 + 2 / η) / (1 - (1 - η) * (1 - η / 2))
      let β₂ := F₀ + τ * G₀ / (Real.sqrt (2 * η) * L)
      (1 / L) * min ((1 - 1 / Real.sqrt 2) / (1 + Real.sqrt (1 + 2 * β₁)))
        (τ ^ 2 / (4 * L * (Real.sqrt F₀ + Real.sqrt β₂) ^ 2)) := by rfl

/-- Decomposition of `singleNodeMaxStepsize` as `min` of the two branches for `0 ≤ L`. -/
theorem singleNodeMaxStepsize_eq_min (f : E → ℝ) (fInf : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (τ : ℝ) (x₀ : E) :
    singleNodeMaxStepsize f fInf L τ x₀ =
      min (singleNodeQuadStepsize f L τ x₀) (singleNodeRadStepsize f fInf L τ x₀) := by
  by_cases hL0 : L = 0
  · subst hL0
    simp [singleNodeMaxStepsize_def, singleNodeQuadStepsize_def, singleNodeRadStepsize_def]
  · rw [singleNodeMaxStepsize_def, singleNodeQuadStepsize_def, singleNodeRadStepsize_def,
      mul_min_of_nonneg _ _ (one_div_nonneg.2 hL)]
    congr 1 <;> field_simp [hL0]

private lemma one_sub_inv_sqrt_two_pos : 0 < 1 - 1 / Real.sqrt 2 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith [(div_lt_one (by positivity : (0 : ℝ) < Real.sqrt 2)).2 h1]

/-- Strict positivity of `singleNodeMaxStepsize` when `0 < L`, `0 < τ`, and `0 < F₀ + G₀`. -/
theorem singleNodeMaxStepsize_pos {fInf L τ : ℝ} {f : E → ℝ} (hlow : ∀ y : E, fInf ≤ f y)
    (hL : 0 < L) (hτ : 0 < τ) {x₀ : E}
    (hpos : 0 < (f x₀ - fInf) + max 0 (‖gradient f x₀‖ - τ)) :
    0 < singleNodeMaxStepsize f fInf L τ x₀ := by
  rw [singleNodeMaxStepsize_def]
  set η := clipFactor τ (gradient f x₀)
  set F₀ := f x₀ - fInf
  set G₀ := max 0 (‖gradient f x₀‖ - τ)
  set β₁ := (1 - η) ^ 2 * (1 + 2 / η) / (1 - (1 - η) * (1 - η / 2))
  set β₂ := F₀ + τ * G₀ / (Real.sqrt (2 * η) * L)
  have hη_pos : 0 < η := clipFactor_pos hτ _
  have hden1_pos := one_sub_prod_pos hη_pos (clipFactor_le_one hτ.le _)
  have hb₁_pos : 0 < (1 - 1 / Real.sqrt 2) / (1 + Real.sqrt (1 + 2 * β₁)) :=
    div_pos one_sub_inv_sqrt_two_pos (by positivity)
  have hβ₂_pos : 0 < β₂ := by
    rcases lt_or_eq_of_le (sub_nonneg.2 (hlow x₀)) with hF_pos | hF_zero
    · exact add_pos_of_pos_of_nonneg hF_pos (by positivity)
    · have hG_pos : 0 < G₀ := by linarith
      linarith [show 0 < τ * G₀ / (Real.sqrt (2 * η) * L) by positivity]
  have hsum_pos : 0 < Real.sqrt F₀ + Real.sqrt β₂ := by
    linarith [Real.sqrt_nonneg F₀, Real.sqrt_pos.2 hβ₂_pos]
  exact mul_pos (one_div_pos.2 hL) (lt_min hb₁_pos (by positivity))

end SingleNodeDefinitions

/-! ### Auxiliary velocity, residual, and one-step Lyapunov bounds -/

section AuxiliaryClaims

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Initial velocity identity with `v_{-1} = 0`: `v_0 = clip τ (∇f(x_0))`. -/
theorem singleNodeVel_zero_init_zero (f : E → ℝ) (γ τ : ℝ) (x₀ : E) :
    singleNodeVel f γ τ x₀ 0 0 = clip τ (gradient f x₀) := by simp

/-- Initial velocity norm identity with `v_{-1} = 0`: `‖v_0‖ = min τ ‖∇f(x_0)‖`. -/
theorem norm_singleNodeVel_zero_init_zero (f : E → ℝ) (γ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (x₀ : E) :
    ‖singleNodeVel f γ τ x₀ 0 0‖ = min τ ‖gradient f x₀‖ := by
  rw [singleNodeVel_zero_init_zero, clip_def]
  split_ifs with h
  · rw [min_eq_right h]
  · have hlt : τ < ‖gradient f x₀‖ := not_le.1 h
    have hpos : 0 < ‖gradient f x₀‖ := hτ.trans_lt hlt
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hτ hpos.le), div_mul_cancel₀ _ hpos.ne',
      min_eq_left hlt.le]

/-- Initial gradient-estimation error norm with `v_{-1} = 0`:
`‖∇f(x_0) - v_0‖ = max 0 (‖∇f(x_0)‖ - τ)`. -/
theorem norm_grad_sub_singleNodeVel_zero_init_zero (f : E → ℝ) (γ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (x₀ : E) :
    ‖gradient f x₀ - singleNodeVel f γ τ x₀ 0 0‖ = max 0 (‖gradient f x₀‖ - τ) := by
  rw [singleNodeVel_zero_init_zero, norm_sub_rev, norm_clip_sub_eq_max hτ]

/-- Initial velocity bound with `v_{-1} = 0`: if `0 < γ ≤ 2 / L`, then
`‖v_0‖ ≤ √(4 / γ * φ_0)`. -/
theorem norm_singleNodeVel_zero_le {L fInf γ τ : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hlow : ∀ y : E, fInf ≤ f y)
    (hτ : 0 < τ) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 2 / L) (x₀ : E) :
    ‖singleNodeVel f γ τ x₀ 0 0‖ ≤ Real.sqrt (4 / γ * singleNodeLyapunov f fInf γ τ x₀ 0 0) := by
  have hL_pos : 0 < L := by
    rcases hf.nonneg.eq_or_lt with hL0 | hLpos
    · rw [← hL0, div_zero] at hγ_le; linarith
    · exact hLpos
  have h2L_le : 2 * L ≤ 4 / γ := by
    have hmul : γ * L ≤ 2 := (le_div_iff₀ hL_pos).1 hγ_le
    rw [le_div_iff₀ hγ_pos]; linarith
  have hv0_le : ‖singleNodeVel f γ τ x₀ 0 0‖ ≤ ‖gradient f x₀‖ := by
    rw [norm_singleNodeVel_zero_init_zero f γ hτ.le x₀]; exact min_le_right _ _
  have hφ0_ge : f x₀ - fInf ≤ singleNodeLyapunov f fInf γ τ x₀ 0 0 := by
    rw [singleNodeLyapunov_zero]
    have hden := one_sub_prod_pos (clipFactor_pos hτ (gradient f x₀))
      (clipFactor_le_one hτ.le (gradient f x₀))
    linarith [mul_nonneg (div_nonneg hγ_pos.le (by positivity :
      0 ≤ 2 * (1 - (1 - clipFactor τ (gradient f x₀)) *
        (1 - clipFactor τ (gradient f x₀) / 2))))
      (sq_nonneg ‖gradient f x₀ - (0 + clip τ (gradient f x₀ - 0))‖)]
  refine Real.le_sqrt_of_sq_le ?_
  calc ‖singleNodeVel f γ τ x₀ 0 0‖ ^ 2
      ≤ ‖gradient f x₀‖ ^ 2 := sq_le_sq_of_nonneg (norm_nonneg _) hv0_le
    _ ≤ 2 * L * (f x₀ - fInf) := norm_grad_sq_le_two_mul_sub hf hlow x₀
    _ ≤ 2 * L * singleNodeLyapunov f fInf γ τ x₀ 0 0 :=
        mul_le_mul_of_nonneg_left hφ0_ge (by positivity)
    _ ≤ 4 / γ * singleNodeLyapunov f fInf γ τ x₀ 0 0 :=
        mul_le_mul_of_nonneg_right h2L_le (singleNodeLyapunov_nonneg hlow hγ_pos.le hτ x₀ 0 0)

/-- One-step gradient-error propagation:
`‖∇f(x_{k+1}) - v_k‖ ≤ max 0 (‖∇f(x_k) - v_{k-1}‖ - τ) + L * γ * ‖v_k‖`. -/
theorem norm_grad_succ_sub_singleNodeVel_le {L γ τ : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hτ : 0 ≤ τ) (hγ : 0 ≤ γ)
    (x₀ vInit : E) (k : ℕ) :
    ‖gradient f (singleNodeIter f γ τ x₀ vInit (k + 1)) - singleNodeVel f γ τ x₀ vInit k‖ ≤
      max 0 (‖gradient f (singleNodeIter f γ τ x₀ vInit k) -
        singleNodePrevVel f γ τ x₀ vInit k‖ - τ) +
      L * γ * ‖singleNodeVel f γ τ x₀ vInit k‖ := by
  set xk := singleNodeIter f γ τ x₀ vInit k
  set vk := singleNodeVel f γ τ x₀ vInit k
  set vkPrev := singleNodePrevVel f γ τ x₀ vInit k
  set xNext := singleNodeIter f γ τ x₀ vInit (k + 1)
  have htri : ‖gradient f xNext - vk‖ ≤
      ‖gradient f xk - vk‖ + ‖gradient f xNext - gradient f xk‖ := by
    rw [show gradient f xNext - vk = (gradient f xk - vk) + (gradient f xNext - gradient f xk) by
      module]
    exact norm_add_le _ _
  have herr : ‖gradient f xk - vk‖ = max 0 (‖gradient f xk - vkPrev‖ - τ) := by
    dsimp only [vk, vkPrev]
    rw [singleNodeVel_eq_prev_add_clip,
      show gradient f xk - (singleNodePrevVel f γ τ x₀ vInit k +
          clip τ (gradient f xk - singleNodePrevVel f γ τ x₀ vInit k)) =
        (gradient f xk - singleNodePrevVel f γ τ x₀ vInit k) -
          clip τ (gradient f xk - singleNodePrevVel f γ τ x₀ vInit k) by module,
      norm_sub_rev, norm_clip_sub_eq_max hτ]
  have hdx : ‖xNext - xk‖ = γ * ‖vk‖ := by
    have hsub : xNext - xk = -(γ • vk) := by
      dsimp only [xNext, xk, vk]; rw [singleNodeIter_succ]; module
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hγ]
  have hlip : ‖gradient f xNext - gradient f xk‖ ≤ L * γ * ‖vk‖ := by
    calc ‖gradient f xNext - gradient f xk‖
        ≤ L * ‖xNext - xk‖ := hf.lipschitz xNext xk
      _ = L * γ * ‖vk‖ := by rw [hdx, mul_assoc]
  linarith

/-- One-step inductive velocity norm bound: if `γ / 2 * ‖∇f(x_k)‖ ^ 2 ≤ φ_0`,
`γ / 4 * ‖v_k‖ ^ 2 ≤ φ_0`, and `γ ≤ (1 - 1 / √2) / L`, then `‖v_{k+1}‖ ≤ √(4 / γ * φ_0)`. -/
theorem norm_singleNodeVel_succ_le {L fInf γ τ : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hτ : 0 ≤ τ)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ (1 - 1 / Real.sqrt 2) / L) (x₀ vInit : E) (k : ℕ)
    (hg_prev : γ / 2 * ‖gradient f (singleNodeIter f γ τ x₀ vInit k)‖ ^ 2 ≤
      singleNodeLyapunov f fInf γ τ x₀ vInit 0)
    (hv_prev : γ / 4 * ‖singleNodeVel f γ τ x₀ vInit k‖ ^ 2 ≤
      singleNodeLyapunov f fInf γ τ x₀ vInit 0) :
    ‖singleNodeVel f γ τ x₀ vInit (k + 1)‖ ≤
      Real.sqrt (4 / γ * singleNodeLyapunov f fInf γ τ x₀ vInit 0) := by
  have hL_pos : 0 < L := by
    rcases hf.nonneg.eq_or_lt with hL0 | hLpos
    · rw [← hL0, div_zero] at hγ_le; linarith
    · exact hLpos
  have hLγ : L * γ ≤ 1 - 1 / Real.sqrt 2 := by
    have hmul : γ * L ≤ 1 - 1 / Real.sqrt 2 := (le_div_iff₀ hL_pos).1 hγ_le
    linarith
  set xk := singleNodeIter f γ τ x₀ vInit k
  set vk := singleNodeVel f γ τ x₀ vInit k
  set xNext := singleNodeIter f γ τ x₀ vInit (k + 1)
  set vNext := singleNodeVel f γ τ x₀ vInit (k + 1)
  set φ₀ := singleNodeLyapunov f fInf γ τ x₀ vInit 0
  set ηNext := clipFactor τ (gradient f xNext - vk)
  have hη_nn : 0 ≤ ηNext := by
    dsimp only [ηNext]; rw [clipFactor_def]
    split_ifs with h
    · exact zero_le_one
    · exact div_nonneg hτ (hτ.trans (not_le.1 h).le)
  have hη_le : ηNext ≤ 1 := clipFactor_le_one hτ _
  have hv_conv : vNext = (1 - ηNext) • vk + ηNext • gradient f xNext := by
    simpa [vNext, xNext, vk, ηNext] using singleNodeVel_eq_convex f γ τ x₀ vInit (k + 1)
  have hnorm1 : ‖vNext‖ ≤ (1 - ηNext) * ‖vk‖ + ηNext * ‖gradient f xNext‖ := by
    rw [hv_conv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hη_le), Real.norm_of_nonneg hη_nn]
  have hdx : ‖xNext - xk‖ = γ * ‖vk‖ := by
    have hsub : xNext - xk = -(γ • vk) := by
      dsimp only [xNext, xk, vk]; rw [singleNodeIter_succ]; module
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le]
  have hgrad_next : ‖gradient f xNext‖ ≤ L * γ * ‖vk‖ + ‖gradient f xk‖ := by
    calc ‖gradient f xNext‖
        = ‖(gradient f xNext - gradient f xk) + gradient f xk‖ := by congr 1; module
      _ ≤ ‖gradient f xNext - gradient f xk‖ + ‖gradient f xk‖ := norm_add_le _ _
      _ ≤ L * ‖xNext - xk‖ + ‖gradient f xk‖ := add_le_add (hf.lipschitz xNext xk) le_rfl
      _ = L * γ * ‖vk‖ + ‖gradient f xk‖ := by rw [hdx, mul_assoc]
  have hvk_bd : ‖vk‖ ≤ Real.sqrt (4 / γ * φ₀) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hmul := mul_le_mul_of_nonneg_left hv_prev (by positivity : 0 ≤ 4 / γ)
    have hid : 4 / γ * (γ / 4 * ‖vk‖ ^ 2) = ‖vk‖ ^ 2 := by field_simp [hγ_pos.ne']
    linarith
  have hφ₀_nn : 0 ≤ φ₀ := (by positivity : 0 ≤ γ / 4 * ‖vk‖ ^ 2).trans hv_prev
  have hgk_bd : ‖gradient f xk‖ ≤ (1 / Real.sqrt 2) * Real.sqrt (4 / γ * φ₀) := by
    have hsqrt2 : ‖gradient f xk‖ ≤ Real.sqrt (2 / γ * φ₀) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hmul := mul_le_mul_of_nonneg_left hg_prev (by positivity : 0 ≤ 2 / γ)
      have hid1 : 2 / γ * (γ / 2 * ‖gradient f xk‖ ^ 2) = ‖gradient f xk‖ ^ 2 := by
        field_simp [hγ_pos.ne']
      linarith
    have heq : Real.sqrt (2 / γ * φ₀) = (1 / Real.sqrt 2) * Real.sqrt (4 / γ * φ₀) := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, one_div_pow,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
      ring
    linarith
  have hcoef_nn : 0 ≤ 1 - ηNext + ηNext * L * γ := by
    linarith [sub_nonneg.2 hη_le, show 0 ≤ ηNext * L * γ by positivity]
  calc ‖vNext‖
      ≤ (1 - ηNext) * ‖vk‖ + ηNext * (L * γ * ‖vk‖ + ‖gradient f xk‖) :=
        hnorm1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgrad_next hη_nn))
    _ = (1 - ηNext + ηNext * L * γ) * ‖vk‖ + ηNext * ‖gradient f xk‖ := by ring
    _ ≤ (1 - ηNext + ηNext * L * γ) * Real.sqrt (4 / γ * φ₀) +
          ηNext * ((1 / Real.sqrt 2) * Real.sqrt (4 / γ * φ₀)) :=
        add_le_add (mul_le_mul_of_nonneg_left hvk_bd hcoef_nn)
          (mul_le_mul_of_nonneg_left hgk_bd hη_nn)
    _ = (1 - ηNext * (1 - 1 / Real.sqrt 2 - L * γ)) * Real.sqrt (4 / γ * φ₀) := by ring
    _ ≤ 1 * Real.sqrt (4 / γ * φ₀) :=
        mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hη_nn (sub_nonneg.2 hLγ)])
          (Real.sqrt_nonneg _)
    _ = Real.sqrt (4 / γ * φ₀) := one_mul _

/-- Indexed form (`k ≥ 1`) of the inductive velocity norm bound. -/
theorem norm_singleNodeVel_le_of_one_le {L fInf γ τ : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hτ : 0 ≤ τ)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ (1 - 1 / Real.sqrt 2) / L) (x₀ vInit : E)
    {k : ℕ} (hk : 1 ≤ k)
    (hg_prev : γ / 2 * ‖gradient f (singleNodeIter f γ τ x₀ vInit (k - 1))‖ ^ 2 ≤
      singleNodeLyapunov f fInf γ τ x₀ vInit 0)
    (hv_prev : γ / 4 * ‖singleNodeVel f γ τ x₀ vInit (k - 1)‖ ^ 2 ≤
      singleNodeLyapunov f fInf γ τ x₀ vInit 0) :
    ‖singleNodeVel f γ τ x₀ vInit k‖ ≤
      Real.sqrt (4 / γ * singleNodeLyapunov f fInf γ τ x₀ vInit 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [add_tsub_cancel_right] at hg_prev hv_prev
  exact norm_singleNodeVel_succ_le hf hτ hγ_pos hγ_le x₀ vInit m hg_prev hv_prev

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- Radical-linear stepsize bound for `2 * L * √(γ * φ_0) ≤ τ / 2` when `v_{-1} = 0`. -/
theorem two_mul_L_sqrt_gamma_mul_lyapunov_zero_le {L fInf γ τ : ℝ} {f : E → ℝ}
    (hlow : ∀ y : E, fInf ≤ f y) (hτ : 0 < τ) (hL : 0 < L) (x₀ : E) (hγ_nonneg : 0 ≤ γ)
    (hγ_le : γ ≤ singleNodeRadStepsize f fInf L τ x₀) :
    2 * L * Real.sqrt (γ * singleNodeLyapunov f fInf γ τ x₀ 0 0) ≤ τ / 2 := by
  rw [singleNodeRadStepsize_def] at hγ_le
  set η := clipFactor τ (gradient f x₀)
  set F₀ := f x₀ - fInf
  set G₀ := max 0 (‖gradient f x₀‖ - τ)
  have hF₀_nn : 0 ≤ F₀ := sub_nonneg.2 (hlow x₀)
  have hG₀_nn : 0 ≤ G₀ := le_max_left _ _
  have hη_pos : 0 < η := clipFactor_pos hτ _
  have hη_le : η ≤ 1 := clipFactor_le_one hτ.le _
  by_cases hpos : 0 < F₀ + τ * G₀ / (Real.sqrt (2 * η) * L)
  · have hA_le : γ * (γ / (2 * (1 - (1 - η) * (1 - η / 2)))) ≤ γ ^ 2 / (2 * η) := by
      have hden2 : 2 * η ≤ 2 * (1 - (1 - η) * (1 - η / 2)) := by
        linarith [eta_le_one_sub_prod hη_pos.le hη_le]
      rw [show γ * (γ / (2 * (1 - (1 - η) * (1 - η / 2)))) =
        γ ^ 2 / (2 * (1 - (1 - η) * (1 - η / 2))) by ring]
      exact div_le_div_of_nonneg_left (sq_nonneg γ) (by positivity) hden2
    have hφ_le : γ * singleNodeLyapunov f fInf γ τ x₀ 0 0 ≤
        γ * F₀ + γ ^ 2 / (2 * η) * G₀ ^ 2 := by
      rw [singleNodeLyapunov_zero]
      have herr : ‖gradient f x₀ - (0 + clip τ (gradient f x₀ - 0))‖ = G₀ := by
        rw [zero_add, sub_zero, norm_sub_rev, norm_clip_sub_eq_max hτ.le]
      rw [herr]
      have hmul := mul_le_mul_of_nonneg_right hA_le (sq_nonneg G₀)
      linarith [show γ * (F₀ + γ / (2 * (1 - (1 - η) * (1 - η / 2))) * G₀ ^ 2) =
        γ * F₀ + γ * (γ / (2 * (1 - (1 - η) * (1 - η / 2)))) * G₀ ^ 2 by ring]
    have hsq2 : Real.sqrt (2 / η) = 2 / Real.sqrt (2 * η) := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow,
        show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sq_sqrt (by positivity)]
      field_simp [hη_pos.ne']; ring
    have hsqrt_le : 2 * L * Real.sqrt (γ * singleNodeLyapunov f fInf γ τ x₀ 0 0) ≤
        2 * L * Real.sqrt (γ * F₀) + Real.sqrt (2 / η) * L * G₀ * γ := by
      have h1 := Real.sqrt_le_sqrt hφ_le
      have h2 := sqrt_add_le_sqrt_add_sqrt (by positivity : 0 ≤ γ * F₀)
        (by positivity : 0 ≤ γ ^ 2 / (2 * η) * G₀ ^ 2)
      have h3 : 2 * L * Real.sqrt (γ ^ 2 / (2 * η) * G₀ ^ 2) =
          Real.sqrt (2 / η) * L * G₀ * γ := by
        have hrew : γ ^ 2 / (2 * η) * G₀ ^ 2 = (γ * G₀ / Real.sqrt (2 * η)) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [hrew, Real.sqrt_sq (by positivity), hsq2]; ring
      nlinarith
    have hcoef_eq : 4 * Real.sqrt (2 / η) * (1 / 2 : ℝ) * τ / (2 ^ 2 * L) =
        τ / (Real.sqrt (2 * η) * L) := by
      rw [hsq2]; field_simp [(Real.sqrt_pos.2 (mul_pos zero_lt_two hη_pos)).ne']; ring
    have hpos' : 0 < F₀ + 4 * Real.sqrt (2 / η) * (1 / 2 : ℝ) * τ / (2 ^ 2 * L) * G₀ := by
      rw [hcoef_eq]; simpa [mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using hpos
    have hγ_le' : γ ≤ 4 * (1 / 2 : ℝ) ^ 2 * τ ^ 2 /
        (2 ^ 2 * L ^ 2 * (Real.sqrt F₀ + Real.sqrt (F₀ +
          4 * Real.sqrt (2 / η) * (1 / 2 : ℝ) * τ / (2 ^ 2 * L) * G₀)) ^ 2) := by
      rw [hcoef_eq, div_mul_eq_mul_div,
        show (4 : ℝ) * (1 / 2 : ℝ) ^ 2 * τ ^ 2 = τ ^ 2 by norm_num,
        show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact hγ_le
    have hbound := stepsize_sqrt_linear_bound zero_lt_two (by positivity) (by norm_num)
      hF₀_nn hG₀_nn hτ hL hpos' hγ_nonneg hγ_le'
    linarith [show (1 / 2 : ℝ) * τ = τ / 2 by ring]
  · have hsum_zero : F₀ + τ * G₀ / (Real.sqrt (2 * η) * L) = 0 :=
      le_antisymm (not_lt.1 hpos) (by positivity)
    have hterm_nn : 0 ≤ τ * G₀ / (Real.sqrt (2 * η) * L) := by positivity
    have hF₀_zero : F₀ = 0 := by linarith
    have hterm_zero : τ * G₀ / (Real.sqrt (2 * η) * L) = 0 := by linarith
    have hden_zero : 4 * L ^ 2 *
        (Real.sqrt F₀ + Real.sqrt (F₀ + τ * G₀ / (Real.sqrt (2 * η) * L))) ^ 2 = 0 := by
      rw [hF₀_zero, hterm_zero]; simp
    have hγ_zero_le : γ ≤ 0 := by
      have h1 : γ ≤ τ ^ 2 / (4 * L ^ 2 *
          (Real.sqrt F₀ + Real.sqrt (F₀ + τ * G₀ / (Real.sqrt (2 * η) * L))) ^ 2) := hγ_le
      rwa [hden_zero, div_zero] at h1
    have hγ_zero : γ = 0 := le_antisymm hγ_zero_le hγ_nonneg
    rw [hγ_zero, zero_mul, Real.sqrt_zero, mul_zero]; positivity

/-- One-step squared error contraction when `‖∇f(x_{k+1}) - v_k‖ ≤ ‖∇f(x_0)‖`. -/
theorem norm_grad_succ_sub_singleNodeVel_succ_sq_le {L γ τ : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hτ : 0 < τ)
    (x₀ vInit : E) (k : ℕ)
    (hbd : ‖gradient f (singleNodeIter f γ τ x₀ vInit (k + 1)) -
      singleNodeVel f γ τ x₀ vInit k‖ ≤ ‖gradient f x₀‖) :
    let η := clipFactor τ (gradient f x₀)
    ‖gradient f (singleNodeIter f γ τ x₀ vInit (k + 1)) -
      singleNodeVel f γ τ x₀ vInit (k + 1)‖ ^ 2 ≤
      (1 - η) * (1 - η / 2) *
        ‖gradient f (singleNodeIter f γ τ x₀ vInit k) -
          singleNodeVel f γ τ x₀ vInit k‖ ^ 2 +
      (1 + 2 / η) * (1 - η) ^ 2 * L ^ 2 *
        ‖singleNodeIter f γ τ x₀ vInit (k + 1) -
          singleNodeIter f γ τ x₀ vInit k‖ ^ 2 := by
  intro η
  set xk := singleNodeIter f γ τ x₀ vInit k
  set vk := singleNodeVel f γ τ x₀ vInit k
  set xNext := singleNodeIter f γ τ x₀ vInit (k + 1)
  set vNext := singleNodeVel f γ τ x₀ vInit (k + 1)
  set ηNext := clipFactor τ (gradient f xNext - vk)
  have hη_pos : 0 < η := clipFactor_pos hτ _
  have hη_le : η ≤ 1 := clipFactor_le_one hτ.le _
  have hηNext_le : ηNext ≤ 1 := clipFactor_le_one hτ.le _
  have hη_le_next : η ≤ ηNext := by
    simpa [η, ηNext, clipFactor_def] using clipFactor_le_clipFactor hτ.le hbd
  have hsq_err : ‖gradient f xNext - vNext‖ ^ 2 ≤
      (1 - η) ^ 2 * ‖gradient f xNext - vk‖ ^ 2 := by
    have h1 := norm_grad_sub_singleNodeVel_sq f γ hτ.le x₀ vInit (k + 1)
    change ‖gradient f xNext - vNext‖ ^ 2 = (1 - ηNext) ^ 2 * ‖gradient f xNext - vk‖ ^ 2 at h1
    rw [h1]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq_of_nonneg (sub_nonneg.2 hηNext_le) (by linarith)) (sq_nonneg _)
  have hyoung : ‖gradient f xNext - vk‖ ^ 2 ≤
      (1 + η / 2) * ‖gradient f xk - vk‖ ^ 2 +
      (1 + (η / 2)⁻¹) * ‖gradient f xNext - gradient f xk‖ ^ 2 := by
    rw [show gradient f xNext - vk = (gradient f xk - vk) + (gradient f xNext - gradient f xk) by
      module]
    exact norm_add_sq_le_young (half_pos hη_pos) _ _
  have hlip : ‖gradient f xNext - gradient f xk‖ ^ 2 ≤ L ^ 2 * ‖xNext - xk‖ ^ 2 := by
    have h2 := sq_le_sq_of_nonneg (norm_nonneg (gradient f xNext - gradient f xk))
      (hf.lipschitz xNext xk)
    linarith [show (L * ‖xNext - xk‖) ^ 2 = L ^ 2 * ‖xNext - xk‖ ^ 2 by ring]
  have hcomb : ‖gradient f xNext - vNext‖ ^ 2 ≤
      (1 - η) ^ 2 * (1 + η / 2) * ‖gradient f xk - vk‖ ^ 2 +
      (1 + 2 / η) * (1 - η) ^ 2 * L ^ 2 * ‖xNext - xk‖ ^ 2 := by
    have hinv : (η / 2)⁻¹ = 2 / η := by ring
    have h1 : (1 - η) ^ 2 * ((1 + η / 2) * ‖gradient f xk - vk‖ ^ 2 +
          (1 + (η / 2)⁻¹) * ‖gradient f xNext - gradient f xk‖ ^ 2) ≤
        (1 - η) ^ 2 * ((1 + η / 2) * ‖gradient f xk - vk‖ ^ 2 +
          (1 + 2 / η) * (L ^ 2 * ‖xNext - xk‖ ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [hinv]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlip (by positivity))
    have h2 := hsq_err.trans ((mul_le_mul_of_nonneg_left hyoung (sq_nonneg _)).trans h1)
    linarith [show (1 - η) ^ 2 * ((1 + η / 2) * ‖gradient f xk - vk‖ ^ 2 +
        (1 + 2 / η) * (L ^ 2 * ‖xNext - xk‖ ^ 2)) =
      (1 - η) ^ 2 * (1 + η / 2) * ‖gradient f xk - vk‖ ^ 2 +
      (1 + 2 / η) * (1 - η) ^ 2 * L ^ 2 * ‖xNext - xk‖ ^ 2 by ring]
  have hprod : (1 - η) ^ 2 * (1 + η / 2) ≤ (1 - η) * (1 - η / 2) := by
    have hnn : 0 ≤ (1 - η) * (η ^ 2 / 2) := mul_nonneg (sub_nonneg.2 hη_le) (by positivity)
    linarith [show (1 - η) * (1 - η / 2) - (1 - η) ^ 2 * (1 + η / 2) = (1 - η) * (η ^ 2 / 2) by
      ring]
  have hfirst := mul_le_mul_of_nonneg_right hprod (sq_nonneg ‖gradient f xk - vk‖)
  linarith

/-- One-step quadratic Lyapunov inequality when `‖∇f(x_{k+1}) - v_k‖ ≤ ‖∇f(x_0)‖`. -/
theorem singleNodeLyapunov_succ_le_quadratic {L fInf γ τ : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hτ : 0 < τ) (hγ_pos : 0 < γ)
    (x₀ vInit : E) (k : ℕ)
    (hbd : ‖gradient f (singleNodeIter f γ τ x₀ vInit (k + 1)) -
      singleNodeVel f γ τ x₀ vInit k‖ ≤ ‖gradient f x₀‖) :
    let η := clipFactor τ (gradient f x₀)
    let Aη := (1 - (1 - η) * (1 - η / 2))⁻¹
    singleNodeLyapunov f fInf γ τ x₀ vInit (k + 1) ≤
      singleNodeLyapunov f fInf γ τ x₀ vInit k -
        γ / 2 * ‖gradient f (singleNodeIter f γ τ x₀ vInit k)‖ ^ 2 -
        1 / (2 * γ) * (1 - γ * L - γ ^ 2 * Aη * (1 + 2 / η) * (1 - η) ^ 2 * L ^ 2) *
          ‖singleNodeIter f γ τ x₀ vInit (k + 1) - singleNodeIter f γ τ x₀ vInit k‖ ^ 2 := by
  intro η Aη
  set xk := singleNodeIter f γ τ x₀ vInit k
  set vk := singleNodeVel f γ τ x₀ vInit k
  set xNext := singleNodeIter f γ τ x₀ vInit (k + 1)
  set vNext := singleNodeVel f γ τ x₀ vInit (k + 1)
  have hden_pos := one_sub_prod_pos (clipFactor_pos hτ (gradient f x₀))
    (clipFactor_le_one hτ.le (gradient f x₀))
  have hA_eq : γ / (2 * (1 - (1 - η) * (1 - η / 2))) = γ * Aη / 2 := by
    dsimp only [Aη]; rw [← one_div]; field_simp [hden_pos.ne']
  have hdesc := descent_inexact_step hγ_pos hf xk vk
  change f xNext ≤ f xk - γ / 2 * ‖gradient f xk‖ ^ 2 -
    (1 / (2 * γ) - L / 2) * ‖xNext - xk‖ ^ 2 + γ / 2 * ‖gradient f xk - vk‖ ^ 2 at hdesc
  have herr := norm_grad_succ_sub_singleNodeVel_succ_sq_le hf hτ x₀ vInit k hbd
  change ‖gradient f xNext - vNext‖ ^ 2 ≤
    (1 - η) * (1 - η / 2) * ‖gradient f xk - vk‖ ^ 2 +
    (1 + 2 / η) * (1 - η) ^ 2 * L ^ 2 * ‖xNext - xk‖ ^ 2 at herr
  have hA_nn : 0 ≤ γ * Aη / 2 :=
    div_nonneg (mul_nonneg hγ_pos.le (inv_nonneg.2 hden_pos.le)) zero_le_two
  have herr_mul := mul_le_mul_of_nonneg_left herr hA_nn
  rw [show γ * Aη / 2 * ((1 - η) * (1 - η / 2) * ‖gradient f xk - vk‖ ^ 2 +
        (1 + 2 / η) * (1 - η) ^ 2 * L ^ 2 * ‖xNext - xk‖ ^ 2) =
      γ * Aη / 2 * ((1 - η) * (1 - η / 2)) * ‖gradient f xk - vk‖ ^ 2 +
      γ * Aη / 2 * ((1 + 2 / η) * (1 - η) ^ 2 * L ^ 2) * ‖xNext - xk‖ ^ 2 by ring] at herr_mul
  have hA_mul : Aη * (1 - (1 - η) * (1 - η / 2)) = 1 := inv_mul_cancel₀ hden_pos.ne'
  have hcancel : γ / 2 + γ * Aη / 2 * ((1 - η) * (1 - η / 2)) = γ * Aη / 2 := by
    calc γ / 2 + γ * Aη / 2 * ((1 - η) * (1 - η / 2))
        = γ / 2 * (Aη * (1 - (1 - η) * (1 - η / 2))) +
            γ * Aη / 2 * ((1 - η) * (1 - η / 2)) := by rw [hA_mul, mul_one]
      _ = γ * Aη / 2 := by ring
  have hdx_coef : (1 / (2 * γ) - L / 2) - γ * Aη / 2 * ((1 + 2 / η) * (1 - η) ^ 2 * L ^ 2) =
      1 / (2 * γ) * (1 - γ * L - γ ^ 2 * Aη * (1 + 2 / η) * (1 - η) ^ 2 * L ^ 2) := by
    field_simp [hγ_pos.ne']
  rw [singleNodeLyapunov_def, singleNodeLyapunov_def]
  change f xNext - fInf + γ / (2 * (1 - (1 - η) * (1 - η / 2))) *
      ‖gradient f xNext - vNext‖ ^ 2 ≤
    f xk - fInf + γ / (2 * (1 - (1 - η) * (1 - η / 2))) * ‖gradient f xk - vk‖ ^ 2 -
      γ / 2 * ‖gradient f xk‖ ^ 2 -
      1 / (2 * γ) * (1 - γ * L - γ ^ 2 * Aη * (1 + 2 / η) * (1 - η) ^ 2 * L ^ 2) *
        ‖xNext - xk‖ ^ 2
  have hadd1 : (γ / 2 + γ * Aη / 2 * ((1 - η) * (1 - η / 2))) * ‖gradient f xk - vk‖ ^ 2 =
      γ / 2 * ‖gradient f xk - vk‖ ^ 2 +
        γ * Aη / 2 * ((1 - η) * (1 - η / 2)) * ‖gradient f xk - vk‖ ^ 2 := by ring
  have hsub1 : ((1 / (2 * γ) - L / 2) - γ * Aη / 2 * ((1 + 2 / η) * (1 - η) ^ 2 * L ^ 2)) *
        ‖xNext - xk‖ ^ 2 =
      (1 / (2 * γ) - L / 2) * ‖xNext - xk‖ ^ 2 -
        γ * Aη / 2 * ((1 + 2 / η) * (1 - η) ^ 2 * L ^ 2) * ‖xNext - xk‖ ^ 2 := by ring
  rw [hA_eq]
  nth_rw 2 [← hcancel]
  rw [← hdx_coef, hadd1, hsub1]
  linarith

/-- One-step strict Lyapunov descent with velocity term when `‖∇f(x_{k+1}) - v_k‖ ≤ ‖∇f(x_0)‖`
and `0 < γ ≤ 1 / (L * (1 + √(1 + 2 * A_η * (1 - η) ^ 2 * (1 + 2 / η))))`. -/
theorem singleNodeLyapunov_succ_le_of_norm_le {L fInf γ τ : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hτ : 0 < τ) (hγ_pos : 0 < γ)
    (x₀ vInit : E)
    (hγ_le : γ ≤ 1 / (L * (1 + Real.sqrt (1 + 2 *
      (1 - (1 - clipFactor τ (gradient f x₀)) * (1 - clipFactor τ (gradient f x₀) / 2))⁻¹ *
      (1 - clipFactor τ (gradient f x₀)) ^ 2 *
      (1 + 2 / clipFactor τ (gradient f x₀))))))
    (k : ℕ)
    (hbd : ‖gradient f (singleNodeIter f γ τ x₀ vInit (k + 1)) -
      singleNodeVel f γ τ x₀ vInit k‖ ≤ ‖gradient f x₀‖) :
    singleNodeLyapunov f fInf γ τ x₀ vInit (k + 1) ≤
      singleNodeLyapunov f fInf γ τ x₀ vInit k -
        γ / 2 * ‖gradient f (singleNodeIter f γ τ x₀ vInit k)‖ ^ 2 -
        γ / 4 * ‖singleNodeVel f γ τ x₀ vInit k‖ ^ 2 := by
  have hL_pos : 0 < L := by
    rcases hf.nonneg.eq_or_lt with hL0 | hLpos
    · have h0 : γ ≤ 0 := by rwa [← hL0, zero_mul, div_zero] at hγ_le
      exact absurd h0 (not_le.2 hγ_pos)
    · exact hLpos
  set η := clipFactor τ (gradient f x₀)
  set Aη := (1 - (1 - η) * (1 - η / 2))⁻¹
  have hη_pos : 0 < η := clipFactor_pos hτ _
  have hη_le : η ≤ 1 := clipFactor_le_one hτ.le _
  have hden_pos := one_sub_prod_pos hη_pos hη_le
  have hAη_pos : 0 < Aη := inv_pos.2 hden_pos
  set β₂ : ℝ := 2 * Aη * (1 - η) ^ 2 * (1 + 2 / η)
  have hβ₂_nn : 0 ≤ β₂ := by positivity
  have hsqrt_eq : Real.sqrt (2 ^ 2 + 4 * β₂) =
      2 * Real.sqrt (1 + 2 * Aη * (1 - η) ^ 2 * (1 + 2 / η)) := by
    have hid : (2 : ℝ) ^ 2 + 4 * β₂ = 2 ^ 2 * (1 + 2 * Aη * (1 - η) ^ 2 * (1 + 2 / η)) := by
      dsimp only [β₂]; ring
    rw [hid, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hγ_le' : γ ≤ 2 / (L * (2 + Real.sqrt (2 ^ 2 + 4 * β₂))) := by
    rw [hsqrt_eq]
    have h2 : ∀ x : ℝ, 2 / (L * (2 + 2 * x)) = 1 / (L * (1 + x)) := fun x ↦ by field_simp
    rw [h2]
    exact hγ_le
  have hquad := stepsize_quadratic_bound hL_pos (by norm_num) hβ₂_nn (by linarith) hγ_pos hγ_le'
  have hhalf : 1 / 2 ≤ 1 - γ * L - γ ^ 2 * Aη * (1 + 2 / η) * (1 - η) ^ 2 * L ^ 2 := by
    have hmul := mul_nonneg hquad hγ_pos.le
    have hrew : (1 / γ - 2 * L - γ * β₂ * L ^ 2) * γ = 1 - 2 * γ * L - γ ^ 2 * β₂ * L ^ 2 := by
      field_simp [hγ_pos.ne']
    rw [hrew] at hmul
    dsimp only [β₂] at hmul
    linarith
  have hlyap := singleNodeLyapunov_succ_le_quadratic (fInf := fInf) hf hτ hγ_pos x₀ vInit k hbd
  set xk := singleNodeIter f γ τ x₀ vInit k
  set vk := singleNodeVel f γ τ x₀ vInit k
  set xNext := singleNodeIter f γ τ x₀ vInit (k + 1)
  have hdx_sq : ‖xNext - xk‖ ^ 2 = γ ^ 2 * ‖vk‖ ^ 2 := by
    have hsub : xNext - xk = -(γ • vk) := by
      dsimp only [xNext, xk, vk]; rw [singleNodeIter_succ]; module
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow]
  have hterm : γ / 4 * ‖vk‖ ^ 2 ≤
      1 / (2 * γ) * (1 - γ * L - γ ^ 2 * Aη * (1 + 2 / η) * (1 - η) ^ 2 * L ^ 2) *
        ‖xNext - xk‖ ^ 2 := by
    rw [hdx_sq]
    have hmul2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hhalf (sq_nonneg ‖vk‖)) (by positivity : 0 ≤ γ / 2)
    have hid1 : γ / 2 * (1 / 2 * ‖vk‖ ^ 2) = γ / 4 * ‖vk‖ ^ 2 := by ring
    have hid2 : γ / 2 *
          ((1 - γ * L - γ ^ 2 * Aη * (1 + 2 / η) * (1 - η) ^ 2 * L ^ 2) * ‖vk‖ ^ 2) =
        1 / (2 * γ) * (1 - γ * L - γ ^ 2 * Aη * (1 + 2 / η) * (1 - η) ^ 2 * L ^ 2) *
          (γ ^ 2 * ‖vk‖ ^ 2) := by
      field_simp [hγ_pos.ne']
    linarith
  dsimp only [xNext, xk, vk] at hterm ⊢
  linarith

/-- Stationary trajectory invariance: when `x₀` attains the global lower bound `fInf`
(`f x₀ - fInf = 0`) and `vInit = 0`, single-node `Clip21-GD` stays at `x₀` with zero velocity,
zero gradient, and zero Lyapunov value at every iteration `k`. -/
theorem singleNode_stationary_trajectory {L fInf γ τ : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hlow : ∀ y : E, fInf ≤ f y)
    {x₀ : E} (hF₀ : f x₀ - fInf = 0) (k : ℕ) :
    singleNodeIter f γ τ x₀ 0 k = x₀ ∧
      singleNodeVel f γ τ x₀ 0 k = 0 ∧
      singleNodePrevVel f γ τ x₀ 0 k = 0 ∧
      gradient f (singleNodeIter f γ τ x₀ 0 k) = 0 ∧
      singleNodeLyapunov f fInf γ τ x₀ 0 k = 0 := by
  have hgrad0 : gradient f x₀ = 0 := by
    have hsq := norm_grad_sq_le_two_mul_sub hf hlow x₀
    rw [hF₀, mul_zero] at hsq
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))
  have hit : ∀ m : ℕ, singleNodeIter f γ τ x₀ 0 m = x₀ ∧ singleNodeVel f γ τ x₀ 0 m = 0 := by
    intro m
    induction m with
    | zero => simp [hgrad0]
    | succ m ih =>
        have hx : singleNodeIter f γ τ x₀ 0 (m + 1) = x₀ := by
          rw [singleNodeIter_succ, ih.1, ih.2, smul_zero, sub_zero]
        have hv : singleNodeVel f γ τ x₀ 0 (m + 1) = 0 := by
          rw [singleNodeVel_succ, hx, ih.2, hgrad0, sub_zero, clip_zero, add_zero]
        exact ⟨hx, hv⟩
  have hprev : singleNodePrevVel f γ τ x₀ 0 k = 0 := by
    cases k with
    | zero => rfl
    | succ m => exact (hit m).2
  refine ⟨(hit k).1, (hit k).2, hprev, ?_, ?_⟩
  · rw [(hit k).1, hgrad0]
  · rw [singleNodeLyapunov_def, (hit k).1, (hit k).2, hF₀, hgrad0, sub_zero, norm_zero,
      zero_pow two_ne_zero]
    simp

end AuxiliaryClaims

end Papers.arxiv_2305_18929

end
