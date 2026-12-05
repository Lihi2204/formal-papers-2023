module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prin Phunyaphibarn, Junghyun Lee, Bohan
   Wang, Huishuai Zhang, Chulhee Yun, "Gradient Descent with Polyak's Momentum Finds Flatter
   Minima via Large Catapults", arXiv:2311.15051 (v1), https://arxiv.org/abs/2311.15051v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Optimization.FirstOrder.HeavyBall
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Core Optimization Definitions and ReLU Scalar Network Calculus for `arXiv:2311.15051v1`

Variable-stepsize Polyak heavy-ball momentum, maximum stable sharpness thresholds, symmetric
Hessian sharpness via `Matrix.IsHermitian.eigenvalues`, and the two-parameter ReLU scalar network
loss, global Fréchet gradient, and Hessian sharpness from Prin Phunyaphibarn, Junghyun Lee,
Bohan Wang, Huishuai Zhang, and Chulhee Yun,
*Gradient Descent with Polyak's Momentum Finds Flatter Minima via Large Catapults*
(`arXiv:2311.15051v1`).

## Main declarations

- `Papers.arxiv_2311_15051.phbSchedulePair`, `Papers.arxiv_2311_15051.phbScheduleIter`:
  variable-stepsize Polyak heavy-ball iteration and reduction to `Optimization.heavyBallIter`.
- `Papers.arxiv_2311_15051.maxStableSharpnessGD`,
  `Papers.arxiv_2311_15051.maxStableSharpnessPHB`,
  `Papers.arxiv_2311_15051.hessianSharpness`: maximum stable sharpness thresholds and largest
  eigenvalue of a real symmetric Hessian matrix.
- `Papers.arxiv_2311_15051.ofUV`, `Papers.arxiv_2311_15051.relu`,
  `Papers.arxiv_2311_15051.reluScalarNet`, `Papers.arxiv_2311_15051.reluScalarLoss`,
  `Papers.arxiv_2311_15051.hasGradientAt_reluScalarLoss`,
  `Papers.arxiv_2311_15051.gradient_reluScalarLoss_ofUV`: ReLU scalar network, single-datapoint
  mean-squared-error loss on `EuclideanSpace ℝ (Fin 2)`, and exact global Fréchet gradient.
- `Papers.arxiv_2311_15051.reluPosHessian`,
  `Papers.arxiv_2311_15051.hasFDerivAt_gradient_reluScalarLoss_of_pos`,
  `Papers.arxiv_2311_15051.hasFDerivAt_gradient_reluScalarLoss_at_min`,
  `Papers.arxiv_2311_15051.hasFDerivAt_gradient_reluScalarLoss_of_neg`,
  `Papers.arxiv_2311_15051.reluMinSharpness`,
  `Papers.arxiv_2311_15051.hessianSharpness_reluPosHessian_at_min`,
  `Papers.arxiv_2311_15051.hessianSharpness_zero_eq_reluMinSharpness_of_neg`: Fréchet second
  derivative (Hessian) on `{u > 0}`, `{u < 0}`, and `{u ≥ 0, v = 0}`, with sharpness
  `S(u, 0) = u^2` (`u ≥ 0`) and `S(u, v) = 0` (`u < 0`).

## Source correspondence

- `001Introduction.tex:5-11` and `003LargeCatapults.tex:114`:
  `phbSchedulePair`, `phbScheduleIter`, `maxStableSharpnessGD`, `maxStableSharpnessPHB`,
  `maxStableSharpnessPHB_rescaled`, `hessianSharpness`.
- `005ToyExample.tex:11-14`: `relu`, `reluScalarNet`, `reluScalarLoss`, `reluScalarLoss_ofUV`,
  `hasGradientAt_reluScalarLoss`, `gradient_reluScalarLoss_ofUV`, `reluPosHessian`,
  `hasFDerivAt_gradient_reluScalarLoss_of_pos`, `hasFDerivAt_gradient_reluScalarLoss_at_min`,
  `hasFDerivAt_gradient_reluScalarLoss_of_neg`, `reluMinSharpness`,
  `hessianSharpness_reluPosHessian_at_min`, `hessianSharpness_zero_eq_reluMinSharpness_of_neg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_15051

open Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Variable-Stepsize Polyak Heavy-Ball Momentum and Maximum Stable Sharpness -/

section GeneralPHB

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- State-pair trajectory `(w_t, w_{t-1})` of Polyak's heavy-ball momentum method with
time-varying learning-rate schedule `η : ℕ → ℝ` and momentum parameter `β : ℝ`. -/
def phbSchedulePair (g : E → E) (η : ℕ → ℝ) (β : ℝ) (w₀ wNeg1 : E) : ℕ → E × E
  | 0 => (w₀, wNeg1)
  | t + 1 => Optimization.heavyBallStep g (η t) β (phbSchedulePair g η β w₀ wNeg1 t)

/-- Definitional unfolding of `phbSchedulePair`. -/
theorem phbSchedulePair_def (g : E → E) (η : ℕ → ℝ) (β : ℝ) (w₀ wNeg1 : E) (t : ℕ) :
    phbSchedulePair g η β w₀ wNeg1 t = match t with
      | 0 => (w₀, wNeg1)
      | k + 1 => Optimization.heavyBallStep g (η k) β (phbSchedulePair g η β w₀ wNeg1 k) := by
  cases t <;> rfl

@[simp] theorem phbSchedulePair_zero (g : E → E) (η : ℕ → ℝ) (β : ℝ) (w₀ wNeg1 : E) :
    phbSchedulePair g η β w₀ wNeg1 0 = (w₀, wNeg1) := by rfl

@[simp] theorem phbSchedulePair_succ (g : E → E) (η : ℕ → ℝ) (β : ℝ) (w₀ wNeg1 : E) (t : ℕ) :
    phbSchedulePair g η β w₀ wNeg1 (t + 1) =
      Optimization.heavyBallStep g (η t) β (phbSchedulePair g η β w₀ wNeg1 t) := by rfl

/-- Iterate `w_t` of Polyak's heavy-ball momentum method under learning-rate schedule `η`. -/
def phbScheduleIter (g : E → E) (η : ℕ → ℝ) (β : ℝ) (w₀ wNeg1 : E) (t : ℕ) : E :=
  (phbSchedulePair g η β w₀ wNeg1 t).1

/-- Definitional unfolding of `phbScheduleIter`. -/
theorem phbScheduleIter_def (g : E → E) (η : ℕ → ℝ) (β : ℝ) (w₀ wNeg1 : E) (t : ℕ) :
    phbScheduleIter g η β w₀ wNeg1 t = (phbSchedulePair g η β w₀ wNeg1 t).1 := by rfl

@[simp] theorem phbSchedulePair_fst (g : E → E) (η : ℕ → ℝ) (β : ℝ) (w₀ wNeg1 : E) (t : ℕ) :
    (phbSchedulePair g η β w₀ wNeg1 t).1 = phbScheduleIter g η β w₀ wNeg1 t := by rfl

/-- Second coordinate of `phbSchedulePair` at index `t + 1`. -/
theorem phbSchedulePair_snd_succ (g : E → E) (η : ℕ → ℝ) (β : ℝ) (w₀ wNeg1 : E) (t : ℕ) :
    (phbSchedulePair g η β w₀ wNeg1 (t + 1)).2 = phbScheduleIter g η β w₀ wNeg1 t := by rfl

@[simp] theorem phbScheduleIter_zero (g : E → E) (η : ℕ → ℝ) (β : ℝ) (w₀ wNeg1 : E) :
    phbScheduleIter g η β w₀ wNeg1 0 = w₀ := by rfl

@[simp] theorem phbScheduleIter_one (g : E → E) (η : ℕ → ℝ) (β : ℝ) (w₀ wNeg1 : E) :
    phbScheduleIter g η β w₀ wNeg1 1 = w₀ - η 0 • g w₀ + β • (w₀ - wNeg1) := by rfl

/-- Two-step recurrence `w_{t+2} = w_{t+1} - η_{t+1} g(w_{t+1}) + β (w_{t+1} - w_t)` for
time-varying Polyak heavy-ball momentum. -/
@[simp] theorem phbScheduleIter_succ_succ (g : E → E) (η : ℕ → ℝ) (β : ℝ) (w₀ wNeg1 : E) (t : ℕ) :
    phbScheduleIter g η β w₀ wNeg1 (t + 2) =
      phbScheduleIter g η β w₀ wNeg1 (t + 1) -
        η (t + 1) • g (phbScheduleIter g η β w₀ wNeg1 (t + 1)) +
        β • (phbScheduleIter g η β w₀ wNeg1 (t + 1) - phbScheduleIter g η β w₀ wNeg1 t) := by rfl

/-- For `β = 0`, variable-stepsize Polyak heavy-ball reduces to gradient descent. -/
theorem phbScheduleIter_beta_zero (g : E → E) (η : ℕ → ℝ) (w₀ wNeg1 : E) (t : ℕ) :
    phbScheduleIter g η 0 w₀ wNeg1 (t + 1) =
      phbScheduleIter g η 0 w₀ wNeg1 t - η t • g (phbScheduleIter g η 0 w₀ wNeg1 t) := by
  rw [phbScheduleIter_def, phbSchedulePair_succ]
  simp

/-- Under a constant learning-rate schedule `fun _ ↦ α`, `phbSchedulePair` coincides with
`Optimization.heavyBallPair`. -/
@[simp] theorem phbSchedulePair_const (g : E → E) (α β : ℝ) (w₀ wNeg1 : E) (t : ℕ) :
    phbSchedulePair g (fun _ ↦ α) β w₀ wNeg1 t = Optimization.heavyBallPair g α β w₀ wNeg1 t := by
  induction t with
  | zero => simp
  | succ t ih => simp [ih, Optimization.heavyBallPair_succ]

/-- Under a constant learning-rate schedule `fun _ ↦ α`, `phbScheduleIter` coincides with
`Optimization.heavyBallIter`. -/
@[simp] theorem phbScheduleIter_const (g : E → E) (α β : ℝ) (w₀ wNeg1 : E) (t : ℕ) :
    phbScheduleIter g (fun _ ↦ α) β w₀ wNeg1 t = Optimization.heavyBallIter g α β w₀ wNeg1 t := by
  rw [phbScheduleIter_def, phbSchedulePair_const, Optimization.heavyBallPair_fst]

end GeneralPHB

/-- Maximum stable sharpness `2 / η` for gradient descent with learning rate `η`. -/
noncomputable def maxStableSharpnessGD (η : ℝ) : ℝ := 2 / η

/-- Definitional unfolding of `maxStableSharpnessGD`. -/
theorem maxStableSharpnessGD_def (η : ℝ) : maxStableSharpnessGD η = 2 / η := by rfl

@[simp] theorem maxStableSharpnessGD_apply (η : ℝ) : maxStableSharpnessGD η = 2 / η := by rfl

/-- Maximum stable sharpness `2 (1 + β) / η` for Polyak's heavy-ball momentum with learning rate
`η` and momentum parameter `β`. -/
noncomputable def maxStableSharpnessPHB (η β : ℝ) : ℝ := 2 * (1 + β) / η

/-- Definitional unfolding of `maxStableSharpnessPHB`. -/
theorem maxStableSharpnessPHB_def (η β : ℝ) :
    maxStableSharpnessPHB η β = 2 * (1 + β) / η := by rfl

@[simp] theorem maxStableSharpnessPHB_apply (η β : ℝ) :
    maxStableSharpnessPHB η β = 2 * (1 + β) / η := by rfl

/-- At `β = 0`, the PHB maximum stable sharpness equals the GD maximum stable sharpness. -/
theorem maxStableSharpnessPHB_zero (η : ℝ) :
    maxStableSharpnessPHB η 0 = maxStableSharpnessGD η := by simp

/-- Rescaling the PHB learning rate to `η_PHB = (1 + β) η` matches the GD maximum stable sharpness
`2 / η` whenever `1 + β ≠ 0`. -/
theorem maxStableSharpnessPHB_rescaled {η β : ℝ} (hβ : 1 + β ≠ 0) :
    maxStableSharpnessPHB ((1 + β) * η) β = maxStableSharpnessGD η := by
  rw [maxStableSharpnessPHB_def, maxStableSharpnessGD_def, mul_comm 2 (1 + β),
    mul_div_mul_left 2 η hβ]

/-- Sharpness (largest eigenvalue) of a real symmetric `d × d` Hessian matrix `H` (`d ≥ 1`). -/
noncomputable def hessianSharpness {d : ℕ} [NeZero d] (H : Matrix (Fin d) (Fin d) ℝ)
    (hH : H.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues

/-- Definitional unfolding of `hessianSharpness`. -/
theorem hessianSharpness_def {d : ℕ} [NeZero d] (H : Matrix (Fin d) (Fin d) ℝ)
    (hH : H.IsHermitian) :
    hessianSharpness H hH = Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues := by rfl

/-- Every eigenvalue of `H` is bounded above by `hessianSharpness H hH`. -/
theorem eigenvalues_le_hessianSharpness {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (i : Fin d) :
    hH.eigenvalues i ≤ hessianSharpness H hH := by
  rw [hessianSharpness_def]
  exact Finset.le_sup' hH.eigenvalues (Finset.mem_univ i)

/-- `hessianSharpness H hH` is attained by some eigenvalue index `i : Fin d`. -/
theorem exists_eigenvalue_eq_hessianSharpness {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) :
    ∃ i : Fin d, hH.eigenvalues i = hessianSharpness H hH := by
  rw [hessianSharpness_def]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hH.eigenvalues
  exact ⟨i, hi.symm⟩

@[simp] theorem hessianSharpness_le_iff {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) {c : ℝ} :
    hessianSharpness H hH ≤ c ↔ ∀ i : Fin d, hH.eigenvalues i ≤ c := by
  rw [hessianSharpness_def, Finset.sup'_le_iff]
  simp

/-- Characterization of `hessianSharpness H hH` as the greatest eigenvalue. -/
theorem hessianSharpness_eq_of_isGreatest {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) {s : ℝ} (h_mem : ∃ i : Fin d, hH.eigenvalues i = s)
    (h_ub : ∀ i : Fin d, hH.eigenvalues i ≤ s) :
    hessianSharpness H hH = s := by
  apply le_antisymm
  · exact (hessianSharpness_le_iff hH).2 h_ub
  · rcases h_mem with ⟨i, rfl⟩
    exact eigenvalues_le_hessianSharpness hH i

@[simp] theorem hessianSharpness_zero (d : ℕ) [NeZero d] :
    hessianSharpness (0 : Matrix (Fin d) (Fin d) ℝ) Matrix.isHermitian_zero = 0 := by
  let hZ : (0 : Matrix (Fin d) (Fin d) ℝ).IsHermitian := Matrix.isHermitian_zero
  have hzero_lin : (0 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin = 0 :=
    map_zero Matrix.toEuclideanLin
  have hne : ∀ i : Fin d, (hZ.eigenvectorBasis : Fin d → EuclideanSpace ℝ (Fin d)) i ≠ 0 := by
    intro i h0
    have hn := hZ.eigenvectorBasis.orthonormal.1 i
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  apply hessianSharpness_eq_of_isGreatest
  · refine ⟨0, ?_⟩
    have h0 := Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hZ 0
    rw [hzero_lin, LinearMap.zero_apply] at h0
    exact (smul_eq_zero.mp h0.symm).resolve_right (hne 0)
  · intro i
    have hi := Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hZ i
    rw [hzero_lin, LinearMap.zero_apply] at hi
    exact le_of_eq ((smul_eq_zero.mp hi.symm).resolve_right (hne i))

/-! ### Planar `EuclideanSpace ℝ (Fin 2)` Coordinates and ReLU Scalar Network -/

/-- Construct a vector `(u, v)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ofUV (u v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u, v]

/-- Definitional unfolding of `ofUV`. -/
theorem ofUV_def (u v : ℝ) : ofUV u v = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u, v] := by rfl

@[simp] theorem ofUV_zero_coord (u v : ℝ) : ofUV u v 0 = u := by rfl

@[simp] theorem ofUV_one_coord (u v : ℝ) : ofUV u v 1 = v := by rfl

@[simp] theorem ofUV_zero_zero : ofUV 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem ofUV_eta (p : EuclideanSpace ℝ (Fin 2)) : ofUV (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem ofUV_add (u₁ v₁ u₂ v₂ : ℝ) :
    ofUV (u₁ + u₂) (v₁ + v₂) = ofUV u₁ v₁ + ofUV u₂ v₂ := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem ofUV_sub (u₁ v₁ u₂ v₂ : ℝ) :
    ofUV (u₁ - u₂) (v₁ - v₂) = ofUV u₁ v₁ - ofUV u₂ v₂ := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem ofUV_neg (u v : ℝ) : ofUV (-u) (-v) = -ofUV u v := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem ofUV_smul (c u v : ℝ) : ofUV (c * u) (c * v) = c • ofUV u v := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem inner_ofUV (u₁ v₁ u₂ v₂ : ℝ) :
    ⟪ofUV u₁ v₁, ofUV u₂ v₂⟫_ℝ = u₁ * u₂ + v₁ * v₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

@[simp] theorem norm_sq_ofUV (u v : ℝ) : ‖ofUV u v‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_ofUV]
  ring

/-- Rectified linear unit activation `σ(x) = max(x, 0)`. -/
noncomputable def relu (x : ℝ) : ℝ := max x 0

/-- Definitional unfolding of `relu`. -/
theorem relu_def (x : ℝ) : relu x = max x 0 := by rfl

@[simp] theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_left hx

@[simp] theorem relu_of_neg {x : ℝ} (hx : x < 0) : relu x = 0 := max_eq_right hx.le

@[simp] theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_right x 0

/-- Squared ReLU formula `(relu u)^2 = u^2 1[u ≥ 0]`. -/
theorem relu_sq_eq (u : ℝ) : (relu u) ^ 2 = if 0 ≤ u then u ^ 2 else 0 := by
  by_cases hu : 0 ≤ u
  · simp [hu]
  · simp [hu, relu_of_neg (lt_of_not_ge hu)]

/-- Two-parameter scalar ReLU network `f(x; u, v) = v σ(u x)` (`005ToyExample.tex:11`). -/
noncomputable def reluScalarNet (u v x : ℝ) : ℝ := v * relu (u * x)

/-- Definitional unfolding of `reluScalarNet`. -/
theorem reluScalarNet_def (u v x : ℝ) : reluScalarNet u v x = v * relu (u * x) := by rfl

@[simp] theorem reluScalarNet_apply (u v x : ℝ) : reluScalarNet u v x = v * relu (u * x) := by rfl

/-- Single-datapoint MSE training loss `𝓛(u, v) = (1/2) (f(1; u, v) - 0)^2 = (1/2) u^2 v^2 1[u ≥ 0]`
for the ReLU scalar network at `(x, y) = (1, 0)` (`005ToyExample.tex:12`). -/
noncomputable def reluScalarLoss (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (reluScalarNet (p 0) (p 1) 1 - 0) ^ 2

/-- Definitional unfolding of `reluScalarLoss`. -/
theorem reluScalarLoss_def (p : EuclideanSpace ℝ (Fin 2)) :
    reluScalarLoss p = (1 / 2 : ℝ) * (reluScalarNet (p 0) (p 1) 1 - 0) ^ 2 := by rfl

/-- Indicator formula `𝓛(u, v) = (1/2) u^2 v^2 1[u ≥ 0]` (`005ToyExample.tex:12`). -/
theorem reluScalarLoss_ofUV (u v : ℝ) :
    reluScalarLoss (ofUV u v) = if 0 ≤ u then (1 / 2 : ℝ) * u ^ 2 * v ^ 2 else 0 := by
  rw [reluScalarLoss_def]
  simp only [ofUV_zero_coord, ofUV_one_coord, reluScalarNet_apply, mul_one, sub_zero]
  rw [mul_pow, relu_sq_eq]
  split_ifs <;> ring

@[simp] theorem reluScalarLoss_nonneg (p : EuclideanSpace ℝ (Fin 2)) : 0 ≤ reluScalarLoss p := by
  rw [reluScalarLoss_def]
  positivity

private lemma coord_sq_and_abs_le_norm (h : EuclideanSpace ℝ (Fin 2)) :
    (h 0) ^ 2 ≤ ‖h‖ ^ 2 ∧ (h 1) ^ 2 ≤ ‖h‖ ^ 2 ∧ |h 0| ≤ ‖h‖ ∧ |h 1| ≤ ‖h‖ := by
  have hsq : (h 0) ^ 2 + (h 1) ^ 2 = ‖h‖ ^ 2 := by
    simpa [ofUV_eta] using (norm_sq_ofUV (h 0) (h 1)).symm
  have h0sq : (h 0) ^ 2 ≤ ‖h‖ ^ 2 := by nlinarith [sq_nonneg (h 1)]
  have h1sq : (h 1) ^ 2 ≤ ‖h‖ ^ 2 := by nlinarith [sq_nonneg (h 0)]
  have h0abs : |h 0| ≤ ‖h‖ := by
    have : |h 0| ≤ |‖h‖| := sq_le_sq.mp h0sq
    rwa [abs_of_nonneg (norm_nonneg h)] at this
  have h1abs : |h 1| ≤ ‖h‖ := by
    have : |h 1| ≤ |‖h‖| := sq_le_sq.mp h1sq
    rwa [abs_of_nonneg (norm_nonneg h)] at this
  exact ⟨h0sq, h1sq, h0abs, h1abs⟩

private lemma relu_pos_taylor_bound {u v du dv r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hd0 : |du| ≤ r) (hd1 : |dv| ≤ r) :
    |(1 / 2 : ℝ) * (u + du) ^ 2 * (v + dv) ^ 2 - (1 / 2 : ℝ) * u ^ 2 * v ^ 2 -
      (u * v ^ 2 * du + u ^ 2 * v * dv)| ≤
      (v ^ 2 + 2 * |u| * |v| + u ^ 2 + |v| + |u| + 1) * r ^ 2 := by
  have halg : (1 / 2 : ℝ) * (u + du) ^ 2 * (v + dv) ^ 2 - (1 / 2 : ℝ) * u ^ 2 * v ^ 2 -
      (u * v ^ 2 * du + u ^ 2 * v * dv) =
      (1 / 2 : ℝ) * v ^ 2 * du ^ 2 + 2 * u * v * (du * dv) +
        (1 / 2 : ℝ) * u ^ 2 * dv ^ 2 + v * (du ^ 2 * dv) +
        u * (du * dv ^ 2) + (1 / 2 : ℝ) * (du ^ 2 * dv ^ 2) := by ring
  rw [halg]
  have hdu2 : du ^ 2 ≤ r ^ 2 := by nlinarith [abs_le.mp hd0]
  have hdv2 : dv ^ 2 ≤ r ^ 2 := by nlinarith [abs_le.mp hd1]
  have hdudv : |du * dv| ≤ r ^ 2 := by rw [abs_mul]; nlinarith [abs_nonneg du, abs_nonneg dv]
  have hd1_1 : |dv| ≤ 1 := hd1.trans hr1
  have hd0_1 : |du| ≤ 1 := hd0.trans hr1
  have hb1 : |(1 / 2 : ℝ) * v ^ 2 * du ^ 2| ≤ v ^ 2 * r ^ 2 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg v]
  have hb2 : |2 * u * v * (du * dv)| ≤ 2 * |u| * |v| * r ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hdudv (by positivity)
  have hb3 : |(1 / 2 : ℝ) * u ^ 2 * dv ^ 2| ≤ u ^ 2 * r ^ 2 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg u]
  have hb4 : |v * (du ^ 2 * dv)| ≤ |v| * r ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg du)]
    have hstep : du ^ 2 * |dv| ≤ r ^ 2 := by nlinarith [sq_nonneg du, abs_nonneg dv]
    nlinarith [abs_nonneg v]
  have hb5 : |u * (du * dv ^ 2)| ≤ |u| * r ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg dv)]
    have hstep : |du| * dv ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg dv, abs_nonneg du]
    nlinarith [abs_nonneg u]
  have hb6 : |(1 / 2 : ℝ) * (du ^ 2 * dv ^ 2)| ≤ r ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have hdv2_1 : dv ^ 2 ≤ 1 := by nlinarith [abs_le.mp hd1_1]
    nlinarith [sq_nonneg du]
  have htri1 := abs_add_le ((1 / 2 : ℝ) * v ^ 2 * du ^ 2) (2 * u * v * (du * dv))
  have htri2 := abs_add_le
    ((1 / 2 : ℝ) * v ^ 2 * du ^ 2 + 2 * u * v * (du * dv))
    ((1 / 2 : ℝ) * u ^ 2 * dv ^ 2)
  have htri3 := abs_add_le
    ((1 / 2 : ℝ) * v ^ 2 * du ^ 2 + 2 * u * v * (du * dv) + (1 / 2 : ℝ) * u ^ 2 * dv ^ 2)
    (v * (du ^ 2 * dv))
  have htri4 := abs_add_le
    ((1 / 2 : ℝ) * v ^ 2 * du ^ 2 + 2 * u * v * (du * dv) + (1 / 2 : ℝ) * u ^ 2 * dv ^ 2 +
      v * (du ^ 2 * dv))
    (u * (du * dv ^ 2))
  have htri5 := abs_add_le
    ((1 / 2 : ℝ) * v ^ 2 * du ^ 2 + 2 * u * v * (du * dv) + (1 / 2 : ℝ) * u ^ 2 * dv ^ 2 +
      v * (du ^ 2 * dv) + u * (du * dv ^ 2))
    ((1 / 2 : ℝ) * (du ^ 2 * dv ^ 2))
  linarith

/-- Global Fréchet gradient of `reluScalarLoss` at `(u, v)` on all of `EuclideanSpace ℝ (Fin 2)`
(including along the non-smooth kink line `u = 0`). -/
theorem hasGradientAt_reluScalarLoss (u v : ℝ) :
    HasGradientAt reluScalarLoss
      (if 0 ≤ u then ofUV (u * v ^ 2) (u ^ 2 * v) else 0) (ofUV u v) := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have h_not : ¬ 0 ≤ u := not_le.mpr hu
    simp only [h_not, ↓reduceIte, map_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds 0 (neg_pos.mpr hu)] with h hh
    have hh_norm : ‖h‖ < -u := by simpa [dist_zero_right] using hh
    have h0_lt : u + h 0 < 0 := by
      have habs := (coord_sq_and_abs_le_norm h).2.2.1
      linarith [le_abs_self (h 0)]
    have hsum : ofUV u v + h = ofUV (u + h 0) (v + h 1) := by
      conv_lhs => rw [← ofUV_eta h, ← ofUV_add]
    rw [hsum, reluScalarLoss_ofUV, reluScalarLoss_ofUV]
    simp only [not_le.mpr h0_lt, h_not, ↓reduceIte, zero_apply, sub_zero, norm_zero]
    positivity
  · simp only [le_refl, ↓reduceIte, zero_mul, zero_pow (by decide : 2 ≠ 0), ofUV_zero_zero,
      map_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    let M : ℝ := (|v| + 1) ^ 2 + 1
    have hM : 0 < M := by positivity
    let δ : ℝ := min 1 (c / M)
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hc hM)
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with h hh
    have hh_norm : ‖h‖ < δ := by simpa [dist_zero_right] using hh
    have hh1 : ‖h‖ ≤ 1 := hh_norm.le.trans (min_le_left _ _)
    have hhM : ‖h‖ ≤ c / M := hh_norm.le.trans (min_le_right _ _)
    have hsum : ofUV 0 v + h = ofUV (h 0) (v + h 1) := by
      conv_lhs => rw [← ofUV_eta h, ← ofUV_add]
      simp
    rw [hsum, reluScalarLoss_ofUV, reluScalarLoss_ofUV]
    simp only [le_refl, ↓reduceIte, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul,
      zero_apply, sub_zero, Real.norm_eq_abs]
    by_cases hh0 : 0 ≤ h 0
    · simp only [hh0, ↓reduceIte]
      have hcoords := coord_sq_and_abs_le_norm h
      have habs0 : (h 0) ^ 2 ≤ ‖h‖ ^ 2 := hcoords.1
      have habs1 : |v + h 1| ≤ |v| + 1 := by
        have h1le : |h 1| ≤ 1 := hcoords.2.2.2.trans hh1
        linarith [abs_add_le v (h 1)]
      have hv_sq : (v + h 1) ^ 2 ≤ (|v| + 1) ^ 2 := by
        rw [← sq_abs (v + h 1)]
        nlinarith [abs_nonneg (v + h 1), abs_nonneg v]
      have hprod_le : |(1 / 2 : ℝ) * (h 0) ^ 2 * (v + h 1) ^ 2| ≤ ‖h‖ ^ 2 * M := by
        rw [abs_of_nonneg (by positivity)]
        have hstep1 : (1 / 2 : ℝ) * (h 0) ^ 2 * (v + h 1) ^ 2 ≤ (h 0) ^ 2 * (|v| + 1) ^ 2 := by
          nlinarith [sq_nonneg (h 0), sq_nonneg (v + h 1)]
        have hM_ge : (|v| + 1) ^ 2 ≤ M := by dsimp [M]; linarith
        have hstep2 : (h 0) ^ 2 * (|v| + 1) ^ 2 ≤ ‖h‖ ^ 2 * M := by
          calc (h 0) ^ 2 * (|v| + 1) ^ 2
              ≤ ‖h‖ ^ 2 * (|v| + 1) ^ 2 := mul_le_mul_of_nonneg_right habs0 (by positivity)
            _ ≤ ‖h‖ ^ 2 * M := mul_le_mul_of_nonneg_left hM_ge (sq_nonneg ‖h‖)
        linarith
      have hMc : ‖h‖ * M ≤ c := (le_div_iff₀ hM).mp hhM
      nlinarith [norm_nonneg h]
    · simp only [hh0, ↓reduceIte, abs_zero]
      positivity
  · simp only [hu.le, ↓reduceIte]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    let M : ℝ := v ^ 2 + 2 * |u| * |v| + u ^ 2 + |v| + |u| + 1
    have hM : 0 < M := by positivity
    let δ : ℝ := min (min u 1) (c / M)
    have hδ : 0 < δ := lt_min (lt_min hu zero_lt_one) (div_pos hc hM)
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with h hh
    have hh_norm : ‖h‖ < δ := by simpa [dist_zero_right] using hh
    have hhu : ‖h‖ ≤ u := hh_norm.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hh1 : ‖h‖ ≤ 1 := hh_norm.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hhM : ‖h‖ ≤ c / M := hh_norm.le.trans (min_le_right _ _)
    have hcoords := coord_sq_and_abs_le_norm h
    have h0_le : 0 ≤ u + h 0 := by
      linarith [hcoords.2.2.1, neg_abs_le (h 0)]
    have hsum : ofUV u v + h = ofUV (u + h 0) (v + h 1) := by
      conv_lhs => rw [← ofUV_eta h, ← ofUV_add]
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)))
        (ofUV (u * v ^ 2) (u ^ 2 * v)) h =
        u * v ^ 2 * h 0 + u ^ 2 * v * h 1 := by
      rw [InnerProductSpace.toDual_apply_apply]
      conv_lhs => rw [← ofUV_eta h, inner_ofUV]
    rw [hsum, reluScalarLoss_ofUV, reluScalarLoss_ofUV, hdual]
    simp only [h0_le, hu.le, ↓reduceIte, Real.norm_eq_abs]
    have hrem := relu_pos_taylor_bound (u := u) (v := v)
      (norm_nonneg h) hh1 hcoords.2.2.1 hcoords.2.2.2
    have hMc : ‖h‖ * M ≤ c := (le_div_iff₀ hM).mp hhM
    have hM_eq : (v ^ 2 + 2 * |u| * |v| + u ^ 2 + |v| + |u| + 1) = M := rfl
    rw [hM_eq] at hrem
    nlinarith [norm_nonneg h]

/-- Explicit formula for `gradient reluScalarLoss` at `(u, v)`. -/
@[simp] theorem gradient_reluScalarLoss_ofUV (u v : ℝ) :
    gradient reluScalarLoss (ofUV u v) =
      if 0 ≤ u then ofUV (u * v ^ 2) (u ^ 2 * v) else 0 :=
  (hasGradientAt_reluScalarLoss u v).gradient

/-- Hessian matrix `[[v^2, 2 u v], [2 u v, u^2]]` of `reluScalarLoss` on the active half-plane
`u > 0` (`005ToyExample.tex:13`). -/
def reluPosHessian (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![v ^ 2, 2 * u * v], ![2 * u * v, u ^ 2]]

/-- Definitional unfolding of `reluPosHessian`. -/
theorem reluPosHessian_def (u v : ℝ) :
    reluPosHessian u v = Matrix.of ![![v ^ 2, 2 * u * v], ![2 * u * v, u ^ 2]] := by rfl

/-- `reluPosHessian u v` is symmetric (`IsHermitian`). -/
theorem isHermitian_reluPosHessian (u v : ℝ) : (reluPosHessian u v).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reluPosHessian_def]

private lemma relu_matrix_toEuclideanLin_zero (M : Matrix (Fin 2) (Fin 2) ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    M.toEuclideanLin w 0 = M 0 0 * w 0 + M 0 1 * w 1 := by
  simp [Matrix.toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma relu_matrix_toEuclideanLin_one (M : Matrix (Fin 2) (Fin 2) ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    M.toEuclideanLin w 1 = M 1 0 * w 0 + M 1 1 * w 1 := by
  simp [Matrix.toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- On the active open half-plane `u > 0`, `reluPosHessian u v` represents the genuine Fréchet
derivative of `gradient reluScalarLoss` at `ofUV u v` (`005ToyExample.tex:13`). -/
theorem hasFDerivAt_gradient_reluScalarLoss_of_pos {u : ℝ} (hu : 0 < u) (v : ℝ) :
    HasFDerivAt (gradient reluScalarLoss)
      (reluPosHessian u v).toEuclideanLin.toContinuousLinearMap (ofUV u v) := by
  let p := ofUV u v
  let π₀ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let π₁ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have h0 := π₀.hasFDerivAt (x := p)
  have h1 := π₁.hasFDerivAt (x := p)
  have hg0 := (h0.mul (h1.pow 2)).smul_const (ofUV 1 0)
  have hg1 := ((h0.pow 2).mul h1).smul_const (ofUV 0 1)
  have hev : gradient reluScalarLoss =ᶠ[𝓝 p]
      fun q : EuclideanSpace ℝ (Fin 2) ↦
        (q 0 * (q 1) ^ 2) • ofUV 1 0 + ((q 0) ^ 2 * q 1) • ofUV 0 1 := by
    filter_upwards [Metric.ball_mem_nhds p hu] with q hq
    have hq_norm : ‖q - p‖ < u := by simpa [Metric.mem_ball, dist_eq_norm] using hq
    have hdiff0 : |(q - p) 0| ≤ ‖q - p‖ := (coord_sq_and_abs_le_norm (q - p)).2.2.1
    have hsub0 : (q - p) 0 = q 0 - u := by simp [p]
    have hq0 : 0 ≤ q 0 := by linarith [abs_le.mp (hsub0 ▸ hdiff0)]
    conv_lhs => rw [← ofUV_eta q, gradient_reluScalarLoss_ofUV]
    simp only [hq0, ↓reduceIte, ← ofUV_smul, ← ofUV_add]
    congr 1 <;> ring
  have hgrad : HasFDerivAt (𝕜 := ℝ) (gradient reluScalarLoss) _ p :=
    (hg0.add hg1).congr_of_eventuallyEq hev
  refine hgrad.congr_fderiv ?_
  ext w i
  have hw0 := relu_matrix_toEuclideanLin_zero (reluPosHessian u v) w
  have hw1 := relu_matrix_toEuclideanLin_one (reluPosHessian u v) w
  fin_cases i
  · change _ = (reluPosHessian u v).toEuclideanLin w 0
    rw [hw0]
    simp only [p, π₀, π₁, reluPosHessian_def, ofUV_zero_coord, ofUV_one_coord, PiLp.proj_apply,
      add_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
      PiLp.add_apply, PiLp.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  · change _ = (reluPosHessian u v).toEuclideanLin w 1
    rw [hw1]
    simp only [p, π₀, π₁, reluPosHessian_def, ofUV_zero_coord, ofUV_one_coord, PiLp.proj_apply,
      add_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
      PiLp.add_apply, PiLp.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring

/-- At every nonnegative global minimum `(u, 0)` (`u ≥ 0`, including the origin `(0, 0)`),
`reluPosHessian u 0` represents the genuine Fréchet derivative of `gradient reluScalarLoss`
(`005ToyExample.tex:13`). -/
theorem hasFDerivAt_gradient_reluScalarLoss_at_min {u : ℝ} (hu : 0 ≤ u) :
    HasFDerivAt (gradient reluScalarLoss)
      (reluPosHessian u 0).toEuclideanLin.toContinuousLinearMap (ofUV u 0) := by
  rcases lt_or_eq_of_le hu with hpos | rfl
  · exact hasFDerivAt_gradient_reluScalarLoss_of_pos hpos 0
  · have hH0 : (reluPosHessian 0 0).toEuclideanLin.toContinuousLinearMap = 0 := by
      ext w i
      fin_cases i <;>
        simp [reluPosHessian_def, Matrix.toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two]
    rw [hH0, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    let δ : ℝ := min 1 (c / 2)
    have hδ : 0 < δ := lt_min zero_lt_one (half_pos hc)
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with h hh
    have hh_norm : ‖h‖ < δ := by simpa [dist_zero_right] using hh
    have hh1 : ‖h‖ ≤ 1 := hh_norm.le.trans (min_le_left _ _)
    have hhc : ‖h‖ ≤ c / 2 := hh_norm.le.trans (min_le_right _ _)
    have hsum : ofUV 0 0 + h = ofUV (h 0) (h 1) := by
      rw [ofUV_zero_zero, zero_add, ofUV_eta]
    rw [hsum, gradient_reluScalarLoss_ofUV, gradient_reluScalarLoss_ofUV]
    simp only [le_refl, ↓reduceIte, zero_mul, zero_pow (by decide : 2 ≠ 0), ofUV_zero_zero,
      zero_apply, sub_zero]
    by_cases hh0 : 0 ≤ h 0
    · simp only [hh0, ↓reduceIte]
      have hcoords := coord_sq_and_abs_le_norm h
      have hnsq : ‖ofUV (h 0 * (h 1) ^ 2) ((h 0) ^ 2 * h 1)‖ ^ 2 ≤ (2 * ‖h‖ ^ 3) ^ 2 := by
        rw [norm_sq_ofUV]
        have h0 : (h 0) ^ 2 ≤ ‖h‖ ^ 2 := hcoords.1
        have h1 : (h 1) ^ 2 ≤ ‖h‖ ^ 2 := hcoords.2.1
        have hp1 : (h 0) ^ 2 * ((h 1) ^ 2) ^ 2 ≤ ‖h‖ ^ 6 := by
          calc (h 0) ^ 2 * ((h 1) ^ 2) ^ 2
              ≤ ‖h‖ ^ 2 * (‖h‖ ^ 2) ^ 2 :=
                mul_le_mul h0 (pow_le_pow_left₀ (sq_nonneg _) h1 2) (by positivity) (by positivity)
            _ = ‖h‖ ^ 6 := by ring
        have hp2 : ((h 0) ^ 2) ^ 2 * (h 1) ^ 2 ≤ ‖h‖ ^ 6 := by
          calc ((h 0) ^ 2) ^ 2 * (h 1) ^ 2
              ≤ (‖h‖ ^ 2) ^ 2 * ‖h‖ ^ 2 :=
                mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) h0 2) h1 (by positivity) (by positivity)
            _ = ‖h‖ ^ 6 := by ring
        have hsum_sq : (h 0 * (h 1) ^ 2) ^ 2 + ((h 0) ^ 2 * h 1) ^ 2 =
            (h 0) ^ 2 * ((h 1) ^ 2) ^ 2 + ((h 0) ^ 2) ^ 2 * (h 1) ^ 2 := by ring
        rw [hsum_sq]
        nlinarith [pow_nonneg (norm_nonneg h) 6]
      have hnorm_le : ‖ofUV (h 0 * (h 1) ^ 2) ((h 0) ^ 2 * h 1)‖ ≤ 2 * ‖h‖ ^ 3 := by
        have habs := sq_le_sq.mp hnsq
        rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
      have hsq1 : ‖h‖ ^ 2 ≤ ‖h‖ := by nlinarith [norm_nonneg h]
      have hcube : 2 * ‖h‖ ^ 3 ≤ 2 * ‖h‖ ^ 2 := by nlinarith [norm_nonneg h, sq_nonneg ‖h‖]
      nlinarith [norm_nonneg h]
    · simp only [hh0, ↓reduceIte, norm_zero]
      positivity

/-- On the inactive open half-plane `u < 0`, `gradient reluScalarLoss` vanishes on a neighborhood
and has Fréchet derivative `0` (`005ToyExample.tex:13`). -/
theorem hasFDerivAt_gradient_reluScalarLoss_of_neg {u : ℝ} (hu : u < 0) (v : ℝ) :
    HasFDerivAt (gradient reluScalarLoss)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (ofUV u v) := by
  refine (hasFDerivAt_const (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin 2))
    (ofUV u v)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (ofUV u v) (neg_pos.mpr hu)] with q hq
  have hq_norm : ‖q - ofUV u v‖ < -u := by simpa [Metric.mem_ball, dist_eq_norm] using hq
  have hdiff0 : |(q - ofUV u v) 0| ≤ ‖q - ofUV u v‖ :=
    (coord_sq_and_abs_le_norm (q - ofUV u v)).2.2.1
  have hsub0 : (q - ofUV u v) 0 = q 0 - u := by simp
  have hq0 : q 0 < 0 := by linarith [abs_le.mp (hsub0 ▸ hdiff0)]
  conv_lhs => rw [← ofUV_eta q, gradient_reluScalarLoss_ofUV]
  simp [not_le.mpr hq0]

/-- Sharpness value `S(u, 0) = u^2` (`u ≥ 0`) and `0` (`u < 0`) along the global-minimum axis of
the ReLU scalar network (`005ToyExample.tex:13`). -/
noncomputable def reluMinSharpness (u : ℝ) : ℝ := if 0 ≤ u then u ^ 2 else 0

/-- Definitional unfolding of `reluMinSharpness`. -/
theorem reluMinSharpness_def (u : ℝ) : reluMinSharpness u = if 0 ≤ u then u ^ 2 else 0 := by rfl

@[simp] theorem reluMinSharpness_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    reluMinSharpness u = u ^ 2 := by
  simp [reluMinSharpness_def, hu]

@[simp] theorem reluMinSharpness_of_neg {u : ℝ} (hu : u < 0) :
    reluMinSharpness u = 0 := by
  simp [reluMinSharpness_def, not_le.mpr hu]

@[simp] theorem reluMinSharpness_nonneg (u : ℝ) : 0 ≤ reluMinSharpness u := by
  rw [reluMinSharpness_def]
  split_ifs <;> positivity

/-- On the inactive half-plane `u < 0`, the zero Hessian has sharpness `0 = reluMinSharpness u`
(`005ToyExample.tex:13`). -/
theorem hessianSharpness_zero_eq_reluMinSharpness_of_neg {u : ℝ} (hu : u < 0) :
    hessianSharpness (0 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isHermitian_zero =
      reluMinSharpness u := by
  rw [hessianSharpness_zero, reluMinSharpness_of_neg hu]

/-- At any global minimum `(u, 0)` with `u ≥ 0`, the largest eigenvalue of `reluPosHessian u 0` is
`u^2 = reluMinSharpness u` (`005ToyExample.tex:13`). -/
theorem hessianSharpness_reluPosHessian_at_min {u : ℝ} (hu : 0 ≤ u) :
    hessianSharpness (reluPosHessian u 0) (isHermitian_reluPosHessian u 0) =
      reluMinSharpness u := by
  rw [reluMinSharpness_of_nonneg hu]
  have hmul : ∀ w : EuclideanSpace ℝ (Fin 2),
      (reluPosHessian u 0).toEuclideanLin w = ofUV 0 (u ^ 2 * w 1) := by
    intro w
    ext i
    fin_cases i <;>
      simp [reluPosHessian_def, Matrix.toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, ofUV_def]
  have heig_mem : ∀ i : Fin 2,
      (isHermitian_reluPosHessian u 0).eigenvalues i = 0 ∨
        (isHermitian_reluPosHessian u 0).eigenvalues i = u ^ 2 := by
    intro i
    have hb_eq :=
      Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis (isHermitian_reluPosHessian u 0) i
    rw [hmul ((isHermitian_reluPosHessian u 0).eigenvectorBasis i)] at hb_eq
    have hb0 : 0 = (isHermitian_reluPosHessian u 0).eigenvalues i *
        (isHermitian_reluPosHessian u 0).eigenvectorBasis i 0 := by
      simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hb_eq
    have hb1 : u ^ 2 * (isHermitian_reluPosHessian u 0).eigenvectorBasis i 1 =
        (isHermitian_reluPosHessian u 0).eigenvalues i *
          (isHermitian_reluPosHessian u 0).eigenvectorBasis i 1 := by
      simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hb_eq
    by_cases h1 : (isHermitian_reluPosHessian u 0).eigenvectorBasis i 1 = 0
    · left
      have hb_ne : (isHermitian_reluPosHessian u 0).eigenvectorBasis i ≠ 0 := by
        intro h0
        have hn := (isHermitian_reluPosHessian u 0).eigenvectorBasis.orthonormal.1 i
        rw [h0, norm_zero] at hn
        exact zero_ne_one hn
      have h0 : (isHermitian_reluPosHessian u 0).eigenvectorBasis i 0 ≠ 0 := by
        intro h0
        apply hb_ne
        rw [← ofUV_eta ((isHermitian_reluPosHessian u 0).eigenvectorBasis i),
          h0, h1, ofUV_zero_zero]
      exact (mul_eq_zero.mp hb0.symm).resolve_right h0
    · right
      exact mul_right_cancel₀ h1 hb1.symm
  apply hessianSharpness_eq_of_isGreatest
  · by_cases hu0 : u = 0
    · refine ⟨0, ?_⟩
      rcases heig_mem 0 with h | h
      · exact h.trans (by simp [hu0])
      · exact h
    · by_contra! hall
      have hall0 : ∀ i : Fin 2, (isHermitian_reluPosHessian u 0).eigenvalues i = 0 := fun i ↦
        (heig_mem i).resolve_right (hall i)
      have htr : (reluPosHessian u 0).trace =
          ∑ i : Fin 2, (isHermitian_reluPosHessian u 0).eigenvalues i := by
        simpa using Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow
          (isHermitian_reluPosHessian u 0) 1
      have htr_val : (reluPosHessian u 0).trace = u ^ 2 := by
        simp [reluPosHessian_def, Matrix.trace, Fin.sum_univ_two]
      rw [htr_val, Finset.sum_eq_zero (fun i _ ↦ hall0 i)] at htr
      exact pow_ne_zero 2 hu0 htr
  · intro i
    rcases heig_mem i with h | h
    · rw [h]; positivity
    · rw [h]

end Papers.arxiv_2311_15051
