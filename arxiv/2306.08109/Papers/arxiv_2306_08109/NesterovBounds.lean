module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Anastasios Kyrillidis,
   "Provable Accelerated Convergence of Nesterov's Momentum for Deep ReLU Neural Networks",
   arXiv:2306.08109 (v1), https://arxiv.org/abs/2306.08109. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08109.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Nesterov Parameters, Shifted Sequences, Lyapunov Potential, and Ball Invariance

Supporting Lyapunov potential, initial bound (`lyapunovPhi_zero_le`, `nesterovQ₂_def`,
`nesterovQ₃_def`), iterate-difference gradient
bound (`eta_norm_grad₁_le_dx`), ball invariance / iterate-difference decay
(`nesterov_iter_diff_and_ball_bounds`, `\label{lem:xu_iter_bound}` /
`\label{lem:xu_iter_bound_ext}`), and generalized second-block update map variants
(`nesterovGenIter`, `lyapunovGenPhi`, `nesterovGen_iter_diff_and_ball_bounds`) for
`arXiv:2306.08109v1` under standard Lean axioms.

## Formalization Notes

1. In `\label{lem:xu_iter_bound_ext}` (`main.tex` line 989), the `Ru` display bound omits the `1/2`
   exponent present in `\label{eq:G1_G4_req}` (line 444) (`errata_lem9_missing_sqrt_Ru`); as in
   `Defs.lean`, `0 < Ru ∨ d₂ = 0` is included when bounding `grad₂` on `paramBall u₀ Ru`.
-/

@[expose] public section

namespace Papers.arxiv_2306_08109

open Filter Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

local notation "Euc" d:max => EuclideanSpace ℝ (Fin d)

/-! ### Nesterov parameters, shifted sequences, and Lyapunov potential -/

/-- Momentum parameter `β = (4 √κ - √c) / (4 √κ + 7 √c)` for Nesterov's recursion. -/
noncomputable def nesterovBeta (κ c : ℝ) : ℝ :=
  (4 * Real.sqrt κ - Real.sqrt c) / (4 * Real.sqrt κ + 7 * Real.sqrt c)

/-- Definitional expansion of `nesterovBeta`. -/
theorem nesterovBeta_def (κ c : ℝ) :
    nesterovBeta κ c = (4 * Real.sqrt κ - Real.sqrt c) / (4 * Real.sqrt κ + 7 * Real.sqrt c) :=
  rfl

/-- Auxiliary contraction parameter `γ = c / (2 √κ - c)`. -/
noncomputable def nesterovGamma (κ c : ℝ) : ℝ := c / (2 * Real.sqrt κ - c)

/-- Definitional expansion of `nesterovGamma`. -/
theorem nesterovGamma_def (κ c : ℝ) : nesterovGamma κ c = c / (2 * Real.sqrt κ - c) := rfl

/-- Cubic auxiliary parameter `λ = (1 + γ)³ - 1` with `γ = nesterovGamma κ c`. -/
noncomputable def nesterovLambda (κ c : ℝ) : ℝ := (1 + nesterovGamma κ c) ^ 3 - 1

/-- Definitional expansion of `nesterovLambda`. -/
theorem nesterovLambda_def (κ c : ℝ) : nesterovLambda κ c = (1 + nesterovGamma κ c) ^ 3 - 1 := rfl

/-- Lyapunov quadratic weight `Q₁ = λ² / (2 η (1 + γ)⁵)` on `‖z_k - x⋆(v_{k-1})‖²`. -/
noncomputable def nesterovQ₁ (η κ c : ℝ) : ℝ :=
  (nesterovLambda κ c) ^ 2 / (2 * η * (1 + nesterovGamma κ c) ^ 5)

/-- Definitional expansion of `nesterovQ₁`. -/
theorem nesterovQ₁_def (η κ c : ℝ) :
    nesterovQ₁ η κ c = (nesterovLambda κ c) ^ 2 / (2 * η * (1 + nesterovGamma κ c) ^ 5) := rfl

/-- Iterate-difference factor `Q₂ = 6 η (L₂ + 1) / (1 - β)` for `‖x_k - x_{k-1}‖²`. -/
noncomputable def nesterovQ₂ (η L₂ β : ℝ) : ℝ := 6 * η * (L₂ + 1) / (1 - β)

/-- Definitional expansion of `nesterovQ₂`. -/
theorem nesterovQ₂_def (η L₂ β : ℝ) : nesterovQ₂ η L₂ β = 6 * η * (L₂ + 1) / (1 - β) := rfl

/-- Iterate-difference factor `Q₃ = 6 η L₂ (L₂ + 1) (1 + β)³ / (μ β (1 - β)³)`. -/
noncomputable def nesterovQ₃ (η μ L₂ β : ℝ) : ℝ :=
  6 * η * L₂ * (L₂ + 1) * (1 + β) ^ 3 / (μ * β * (1 - β) ^ 3)

/-- Definitional expansion of `nesterovQ₃`. -/
theorem nesterovQ₃_def (η μ L₂ β : ℝ) :
    nesterovQ₃ η μ L₂ β = 6 * η * L₂ * (L₂ + 1) * (1 + β) ^ 3 / (μ * β * (1 - β) ^ 3) := rfl

section Sequences
variable {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ) (η β lam κ c fStar : ℝ) (x₀ : Euc d₁)
  (u₀ : Euc d₂)

/-- Shifted primary sequence `x_{k-1}` with convention `x_{-1} = x₀`. -/
noncomputable def nesterovPrevX : ℕ → Euc d₁
  | 0 => x₀
  | k + 1 => nesterovX f η β x₀ u₀ k

/-- Definitional expansion of `nesterovPrevX`. -/
theorem nesterovPrevX_def (k : ℕ) :
    nesterovPrevX f η β x₀ u₀ k =
      match k with | 0 => x₀ | k + 1 => nesterovX f η β x₀ u₀ k := rfl

/-- Initial value `nesterovPrevX ... 0 = x₀`. -/
@[simp, grind =] theorem nesterovPrevX_zero : nesterovPrevX f η β x₀ u₀ 0 = x₀ := rfl

/-- Step value `nesterovPrevX ... (k + 1) = nesterovX ... k`. -/
@[simp, grind =] theorem nesterovPrevX_succ (k : ℕ) :
    nesterovPrevX f η β x₀ u₀ (k + 1) = nesterovX f η β x₀ u₀ k := rfl

/-- Shifted primary sequence `u_{k-1}` with convention `u_{-1} = u₀`. -/
noncomputable def nesterovPrevU : ℕ → Euc d₂
  | 0 => u₀
  | k + 1 => nesterovU f η β x₀ u₀ k

/-- Definitional expansion of `nesterovPrevU`. -/
theorem nesterovPrevU_def (k : ℕ) :
    nesterovPrevU f η β x₀ u₀ k =
      match k with | 0 => u₀ | k + 1 => nesterovU f η β x₀ u₀ k := rfl

/-- Initial value `nesterovPrevU ... 0 = u₀`. -/
@[simp, grind =] theorem nesterovPrevU_zero : nesterovPrevU f η β x₀ u₀ 0 = u₀ := rfl

/-- Step value `nesterovPrevU ... (k + 1) = nesterovU ... k`. -/
@[simp, grind =] theorem nesterovPrevU_succ (k : ℕ) :
    nesterovPrevU f η β x₀ u₀ (k + 1) = nesterovU f η β x₀ u₀ k := rfl

/-- Shifted extrapolated sequence `y_{k-1}` with convention `y_{-1} = x₀`. -/
noncomputable def nesterovPrevY : ℕ → Euc d₁
  | 0 => x₀
  | k + 1 => nesterovY f η β x₀ u₀ k

/-- Definitional expansion of `nesterovPrevY`. -/
theorem nesterovPrevY_def (k : ℕ) :
    nesterovPrevY f η β x₀ u₀ k =
      match k with | 0 => x₀ | k + 1 => nesterovY f η β x₀ u₀ k := rfl

/-- Initial value `nesterovPrevY ... 0 = x₀`. -/
@[simp, grind =] theorem nesterovPrevY_zero : nesterovPrevY f η β x₀ u₀ 0 = x₀ := rfl

/-- Step value `nesterovPrevY ... (k + 1) = nesterovY ... k`. -/
@[simp, grind =] theorem nesterovPrevY_succ (k : ℕ) :
    nesterovPrevY f η β x₀ u₀ (k + 1) = nesterovY f η β x₀ u₀ k := rfl

/-- Shifted extrapolated sequence `v_{k-1}` with convention `v_{-1} = u₀`. -/
noncomputable def nesterovPrevV : ℕ → Euc d₂
  | 0 => u₀
  | k + 1 => nesterovV f η β x₀ u₀ k

/-- Definitional expansion of `nesterovPrevV`. -/
theorem nesterovPrevV_def (k : ℕ) :
    nesterovPrevV f η β x₀ u₀ k =
      match k with | 0 => u₀ | k + 1 => nesterovV f η β x₀ u₀ k := rfl

/-- Initial value `nesterovPrevV ... 0 = u₀`. -/
@[simp, grind =] theorem nesterovPrevV_zero : nesterovPrevV f η β x₀ u₀ 0 = u₀ := rfl

/-- Step value `nesterovPrevV ... (k + 1) = nesterovV ... k`. -/
@[simp, grind =] theorem nesterovPrevV_succ (k : ℕ) :
    nesterovPrevV f η β x₀ u₀ (k + 1) = nesterovV f η β x₀ u₀ k := rfl

/-- Auxiliary extrapolated iterate `z_k = ((1 - β λ) / (β λ)) • (y_k - x_k) + y_k`. -/
noncomputable def nesterovZ (k : ℕ) : Euc d₁ :=
  ((1 - β * lam) / (β * lam)) • (nesterovY f η β x₀ u₀ k - nesterovX f η β x₀ u₀ k) +
    nesterovY f η β x₀ u₀ k

/-- Definitional expansion of `nesterovZ`. -/
theorem nesterovZ_def (k : ℕ) :
    nesterovZ f η β lam x₀ u₀ k =
      ((1 - β * lam) / (β * lam)) • (nesterovY f η β x₀ u₀ k - nesterovX f η β x₀ u₀ k) +
        nesterovY f η β x₀ u₀ k := rfl

/-- Initial value `nesterovZ ... 0 = x₀`. -/
@[simp, grind =] theorem nesterovZ_zero :
    nesterovZ f η β lam x₀ u₀ 0 = x₀ := by simp [nesterovZ_def]

/-- Moving-minimizer Lyapunov function
`ϕ_k = f(x_k, u_k) - fStar + Q₁ ‖z_k - x⋆(v_{k-1})‖² + (η / 8) ‖∇₁f(y_{k-1}, v_{k-1})‖²`. -/
noncomputable def lyapunovPhi (k : ℕ) : ℝ :=
  f (nesterovX f η β x₀ u₀ k, nesterovU f η β x₀ u₀ k) - fStar +
    nesterovQ₁ η κ c * ‖nesterovZ f η β (nesterovLambda κ c) x₀ u₀ k -
      partialMinimizer f (nesterovPrevV f η β x₀ u₀ k)‖ ^ 2 +
    η / 8 * ‖grad₁ f (nesterovPrevY f η β x₀ u₀ k) (nesterovPrevV f η β x₀ u₀ k)‖ ^ 2

/-- Definitional expansion of `lyapunovPhi`. -/
theorem lyapunovPhi_def (k : ℕ) :
    lyapunovPhi f η β κ c fStar x₀ u₀ k =
      f (nesterovX f η β x₀ u₀ k, nesterovU f η β x₀ u₀ k) - fStar +
        nesterovQ₁ η κ c * ‖nesterovZ f η β (nesterovLambda κ c) x₀ u₀ k -
          partialMinimizer f (nesterovPrevV f η β x₀ u₀ k)‖ ^ 2 +
        η / 8 * ‖grad₁ f (nesterovPrevY f η β x₀ u₀ k) (nesterovPrevV f η β x₀ u₀ k)‖ ^ 2 := rfl

/-- Whenever `0 ≤ η` and `0 ≤ nesterovQ₁ η κ c`, the objective optimality gap is bounded by
`lyapunovPhi`. -/
theorem sub_fStar_le_lyapunovPhi {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ) {η : ℝ} (β : ℝ)
    {κ c fStar : ℝ} (x₀ : Euc d₁) (u₀ : Euc d₂) (hη : 0 ≤ η) (hQ₁ : 0 ≤ nesterovQ₁ η κ c)
    (k : ℕ) :
    f (nesterovX f η β x₀ u₀ k, nesterovU f η β x₀ u₀ k) - fStar ≤
      lyapunovPhi f η β κ c fStar x₀ u₀ k := by
  rw [lyapunovPhi_def]
  linarith [mul_nonneg hQ₁ (sq_nonneg ‖nesterovZ f η β (nesterovLambda κ c) x₀ u₀ k -
      partialMinimizer f (nesterovPrevV f η β x₀ u₀ k)‖),
    mul_nonneg (show 0 ≤ η / 8 by linarith)
      (sq_nonneg ‖grad₁ f (nesterovPrevY f η β x₀ u₀ k) (nesterovPrevV f η β x₀ u₀ k)‖)]
end Sequences

section GenSequences
variable {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ) (g₂ : Euc d₁ → Euc d₂ → Euc d₂)
  (η β lam κ c fStar : ℝ) (x₀ : Euc d₁) (u₀ : Euc d₂)

/-- Generalized Nesterov momentum state sequence `((x_k, u_k), (y_k, v_k))` replacing `grad₂ f`
with a general second-block update map `g₂ : Euc d₁ → Euc d₂ → Euc d₂`. -/
noncomputable def nesterovGenIter : ℕ → (Euc d₁ × Euc d₂) × (Euc d₁ × Euc d₂) :=
  Nat.rec ((x₀, u₀), (x₀, u₀)) fun _ s ↦
    let xNext := s.2.1 - η • grad₁ f s.2.1 s.2.2
    let uNext := s.2.2 - η • g₂ s.2.1 s.2.2
    ((xNext, uNext), (xNext + β • (xNext - s.1.1), uNext + β • (uNext - s.1.2)))

/-- Definitional expansion of `nesterovGenIter`. -/
theorem nesterovGenIter_def (k : ℕ) :
    nesterovGenIter f g₂ η β x₀ u₀ k =
      Nat.rec ((x₀, u₀), (x₀, u₀))
        (fun _ s ↦
          let xNext := s.2.1 - η • grad₁ f s.2.1 s.2.2
          let uNext := s.2.2 - η • g₂ s.2.1 s.2.2
          ((xNext, uNext), (xNext + β • (xNext - s.1.1), uNext + β • (uNext - s.1.2)))) k := rfl

/-- Initial value `nesterovGenIter ... 0 = ((x₀, u₀), (x₀, u₀))`. -/
@[simp, grind =] theorem nesterovGenIter_zero :
    nesterovGenIter f g₂ η β x₀ u₀ 0 = ((x₀, u₀), (x₀, u₀)) := rfl

/-- When `g₂ = grad₂ f`, `nesterovGenIter` coincides with `nesterovIter`. -/
@[simp] theorem nesterovGenIter_grad₂_eq (k : ℕ) :
    nesterovGenIter f (grad₂ f) η β x₀ u₀ k = nesterovIter f η β x₀ u₀ k := rfl

/-- First primary iterate `x_k` of generalized Nesterov momentum. -/
noncomputable def nesterovGenX (k : ℕ) : Euc d₁ := (nesterovGenIter f g₂ η β x₀ u₀ k).1.1

/-- Second primary iterate `u_k` of generalized Nesterov momentum. -/
noncomputable def nesterovGenU (k : ℕ) : Euc d₂ := (nesterovGenIter f g₂ η β x₀ u₀ k).1.2

/-- First extrapolated iterate `y_k` of generalized Nesterov momentum. -/
noncomputable def nesterovGenY (k : ℕ) : Euc d₁ := (nesterovGenIter f g₂ η β x₀ u₀ k).2.1

/-- Second extrapolated iterate `v_k` of generalized Nesterov momentum. -/
noncomputable def nesterovGenV (k : ℕ) : Euc d₂ := (nesterovGenIter f g₂ η β x₀ u₀ k).2.2

/-- Definitional expansion of `nesterovGenX`. -/
theorem nesterovGenX_def (k : ℕ) :
    nesterovGenX f g₂ η β x₀ u₀ k = (nesterovGenIter f g₂ η β x₀ u₀ k).1.1 := rfl
/-- Definitional expansion of `nesterovGenU`. -/
theorem nesterovGenU_def (k : ℕ) :
    nesterovGenU f g₂ η β x₀ u₀ k = (nesterovGenIter f g₂ η β x₀ u₀ k).1.2 := rfl
/-- Definitional expansion of `nesterovGenY`. -/
theorem nesterovGenY_def (k : ℕ) :
    nesterovGenY f g₂ η β x₀ u₀ k = (nesterovGenIter f g₂ η β x₀ u₀ k).2.1 := rfl
/-- Definitional expansion of `nesterovGenV`. -/
theorem nesterovGenV_def (k : ℕ) :
    nesterovGenV f g₂ η β x₀ u₀ k = (nesterovGenIter f g₂ η β x₀ u₀ k).2.2 := rfl

/-- Initial value `nesterovGenX ... 0 = x₀`. -/
@[simp, grind =] theorem nesterovGenX_zero : nesterovGenX f g₂ η β x₀ u₀ 0 = x₀ := rfl
/-- Initial value `nesterovGenU ... 0 = u₀`. -/
@[simp, grind =] theorem nesterovGenU_zero : nesterovGenU f g₂ η β x₀ u₀ 0 = u₀ := rfl
/-- Initial value `nesterovGenY ... 0 = x₀`. -/
@[simp, grind =] theorem nesterovGenY_zero : nesterovGenY f g₂ η β x₀ u₀ 0 = x₀ := rfl
/-- Initial value `nesterovGenV ... 0 = u₀`. -/
@[simp, grind =] theorem nesterovGenV_zero : nesterovGenV f g₂ η β x₀ u₀ 0 = u₀ := rfl

/-- Step recurrence for `nesterovGenX`. -/
@[simp, grind =] theorem nesterovGenX_succ (k : ℕ) :
    nesterovGenX f g₂ η β x₀ u₀ (k + 1) =
      nesterovGenY f g₂ η β x₀ u₀ k -
        η • grad₁ f (nesterovGenY f g₂ η β x₀ u₀ k) (nesterovGenV f g₂ η β x₀ u₀ k) := rfl

/-- Step recurrence for `nesterovGenU`. -/
@[simp, grind =] theorem nesterovGenU_succ (k : ℕ) :
    nesterovGenU f g₂ η β x₀ u₀ (k + 1) =
      nesterovGenV f g₂ η β x₀ u₀ k -
        η • g₂ (nesterovGenY f g₂ η β x₀ u₀ k) (nesterovGenV f g₂ η β x₀ u₀ k) := rfl

/-- Step recurrence for `nesterovGenY`. -/
@[simp, grind =] theorem nesterovGenY_succ (k : ℕ) :
    nesterovGenY f g₂ η β x₀ u₀ (k + 1) =
      nesterovGenX f g₂ η β x₀ u₀ (k + 1) +
        β • (nesterovGenX f g₂ η β x₀ u₀ (k + 1) - nesterovGenX f g₂ η β x₀ u₀ k) := rfl

/-- Step recurrence for `nesterovGenV`. -/
@[simp, grind =] theorem nesterovGenV_succ (k : ℕ) :
    nesterovGenV f g₂ η β x₀ u₀ (k + 1) =
      nesterovGenU f g₂ η β x₀ u₀ (k + 1) +
        β • (nesterovGenU f g₂ η β x₀ u₀ (k + 1) - nesterovGenU f g₂ η β x₀ u₀ k) := rfl

/-- When `g₂ = grad₂ f`, `nesterovGenX` coincides with `nesterovX`. -/
@[simp] theorem nesterovGenX_grad₂_eq (k : ℕ) :
    nesterovGenX f (grad₂ f) η β x₀ u₀ k = nesterovX f η β x₀ u₀ k := rfl
/-- When `g₂ = grad₂ f`, `nesterovGenU` coincides with `nesterovU`. -/
@[simp] theorem nesterovGenU_grad₂_eq (k : ℕ) :
    nesterovGenU f (grad₂ f) η β x₀ u₀ k = nesterovU f η β x₀ u₀ k := rfl
/-- When `g₂ = grad₂ f`, `nesterovGenY` coincides with `nesterovY`. -/
@[simp] theorem nesterovGenY_grad₂_eq (k : ℕ) :
    nesterovGenY f (grad₂ f) η β x₀ u₀ k = nesterovY f η β x₀ u₀ k := rfl
/-- When `g₂ = grad₂ f`, `nesterovGenV` coincides with `nesterovV`. -/
@[simp] theorem nesterovGenV_grad₂_eq (k : ℕ) :
    nesterovGenV f (grad₂ f) η β x₀ u₀ k = nesterovV f η β x₀ u₀ k := rfl

/-- Shifted primary sequence `x_{k-1}` of generalized Nesterov momentum with `x_{-1} = x₀`. -/
noncomputable def nesterovGenPrevX : ℕ → Euc d₁
  | 0 => x₀
  | k + 1 => nesterovGenX f g₂ η β x₀ u₀ k

/-- Definitional expansion of `nesterovGenPrevX`. -/
theorem nesterovGenPrevX_def (k : ℕ) :
    nesterovGenPrevX f g₂ η β x₀ u₀ k =
      match k with | 0 => x₀ | k + 1 => nesterovGenX f g₂ η β x₀ u₀ k := rfl
/-- Initial value `nesterovGenPrevX ... 0 = x₀`. -/
@[simp, grind =] theorem nesterovGenPrevX_zero : nesterovGenPrevX f g₂ η β x₀ u₀ 0 = x₀ := rfl
/-- Step value `nesterovGenPrevX ... (k + 1) = nesterovGenX ... k`. -/
@[simp, grind =] theorem nesterovGenPrevX_succ (k : ℕ) :
    nesterovGenPrevX f g₂ η β x₀ u₀ (k + 1) = nesterovGenX f g₂ η β x₀ u₀ k := rfl
/-- When `g₂ = grad₂ f`, `nesterovGenPrevX` coincides with `nesterovPrevX`. -/
@[simp] theorem nesterovGenPrevX_grad₂_eq (k : ℕ) :
    nesterovGenPrevX f (grad₂ f) η β x₀ u₀ k =
      nesterovPrevX f η β x₀ u₀ k := by cases k <;> rfl

/-- Shifted primary sequence `u_{k-1}` of generalized Nesterov momentum with `u_{-1} = u₀`. -/
noncomputable def nesterovGenPrevU : ℕ → Euc d₂
  | 0 => u₀
  | k + 1 => nesterovGenU f g₂ η β x₀ u₀ k

/-- Definitional expansion of `nesterovGenPrevU`. -/
theorem nesterovGenPrevU_def (k : ℕ) :
    nesterovGenPrevU f g₂ η β x₀ u₀ k =
      match k with | 0 => u₀ | k + 1 => nesterovGenU f g₂ η β x₀ u₀ k := rfl
/-- Initial value `nesterovGenPrevU ... 0 = u₀`. -/
@[simp, grind =] theorem nesterovGenPrevU_zero : nesterovGenPrevU f g₂ η β x₀ u₀ 0 = u₀ := rfl
/-- Step value `nesterovGenPrevU ... (k + 1) = nesterovGenU ... k`. -/
@[simp, grind =] theorem nesterovGenPrevU_succ (k : ℕ) :
    nesterovGenPrevU f g₂ η β x₀ u₀ (k + 1) = nesterovGenU f g₂ η β x₀ u₀ k := rfl
/-- When `g₂ = grad₂ f`, `nesterovGenPrevU` coincides with `nesterovPrevU`. -/
@[simp] theorem nesterovGenPrevU_grad₂_eq (k : ℕ) :
    nesterovGenPrevU f (grad₂ f) η β x₀ u₀ k =
      nesterovPrevU f η β x₀ u₀ k := by cases k <;> rfl

/-- Shifted extrapolated sequence `y_{k-1}` of generalized Nesterov momentum with `y_{-1} = x₀`. -/
noncomputable def nesterovGenPrevY : ℕ → Euc d₁
  | 0 => x₀
  | k + 1 => nesterovGenY f g₂ η β x₀ u₀ k

/-- Definitional expansion of `nesterovGenPrevY`. -/
theorem nesterovGenPrevY_def (k : ℕ) :
    nesterovGenPrevY f g₂ η β x₀ u₀ k =
      match k with | 0 => x₀ | k + 1 => nesterovGenY f g₂ η β x₀ u₀ k := rfl
/-- Initial value `nesterovGenPrevY ... 0 = x₀`. -/
@[simp, grind =] theorem nesterovGenPrevY_zero : nesterovGenPrevY f g₂ η β x₀ u₀ 0 = x₀ := rfl
/-- Step value `nesterovGenPrevY ... (k + 1) = nesterovGenY ... k`. -/
@[simp, grind =] theorem nesterovGenPrevY_succ (k : ℕ) :
    nesterovGenPrevY f g₂ η β x₀ u₀ (k + 1) = nesterovGenY f g₂ η β x₀ u₀ k := rfl
/-- When `g₂ = grad₂ f`, `nesterovGenPrevY` coincides with `nesterovPrevY`. -/
@[simp] theorem nesterovGenPrevY_grad₂_eq (k : ℕ) :
    nesterovGenPrevY f (grad₂ f) η β x₀ u₀ k =
      nesterovPrevY f η β x₀ u₀ k := by cases k <;> rfl

/-- Shifted extrapolated sequence `v_{k-1}` of generalized Nesterov momentum with `v_{-1} = u₀`. -/
noncomputable def nesterovGenPrevV : ℕ → Euc d₂
  | 0 => u₀
  | k + 1 => nesterovGenV f g₂ η β x₀ u₀ k

/-- Definitional expansion of `nesterovGenPrevV`. -/
theorem nesterovGenPrevV_def (k : ℕ) :
    nesterovGenPrevV f g₂ η β x₀ u₀ k =
      match k with | 0 => u₀ | k + 1 => nesterovGenV f g₂ η β x₀ u₀ k := rfl
/-- Initial value `nesterovGenPrevV ... 0 = u₀`. -/
@[simp, grind =] theorem nesterovGenPrevV_zero : nesterovGenPrevV f g₂ η β x₀ u₀ 0 = u₀ := rfl
/-- Step value `nesterovGenPrevV ... (k + 1) = nesterovGenV ... k`. -/
@[simp, grind =] theorem nesterovGenPrevV_succ (k : ℕ) :
    nesterovGenPrevV f g₂ η β x₀ u₀ (k + 1) = nesterovGenV f g₂ η β x₀ u₀ k := rfl
/-- When `g₂ = grad₂ f`, `nesterovGenPrevV` coincides with `nesterovPrevV`. -/
@[simp] theorem nesterovGenPrevV_grad₂_eq (k : ℕ) :
    nesterovGenPrevV f (grad₂ f) η β x₀ u₀ k =
      nesterovPrevV f η β x₀ u₀ k := by cases k <;> rfl

/-- Auxiliary extrapolated iterate `z_k = ((1 - β λ) / (β λ)) • (y_k - x_k) + y_k` for
generalized Nesterov momentum. -/
noncomputable def nesterovGenZ (k : ℕ) : Euc d₁ :=
  ((1 - β * lam) / (β * lam)) •
      (nesterovGenY f g₂ η β x₀ u₀ k - nesterovGenX f g₂ η β x₀ u₀ k) +
    nesterovGenY f g₂ η β x₀ u₀ k

/-- Definitional expansion of `nesterovGenZ`. -/
theorem nesterovGenZ_def (k : ℕ) :
    nesterovGenZ f g₂ η β lam x₀ u₀ k =
      ((1 - β * lam) / (β * lam)) •
          (nesterovGenY f g₂ η β x₀ u₀ k - nesterovGenX f g₂ η β x₀ u₀ k) +
        nesterovGenY f g₂ η β x₀ u₀ k := rfl
/-- Initial value `nesterovGenZ ... 0 = x₀`. -/
@[simp, grind =] theorem nesterovGenZ_zero :
    nesterovGenZ f g₂ η β lam x₀ u₀ 0 = x₀ := by simp [nesterovGenZ_def]
/-- When `g₂ = grad₂ f`, `nesterovGenZ` coincides with `nesterovZ`. -/
@[simp] theorem nesterovGenZ_grad₂_eq (k : ℕ) :
    nesterovGenZ f (grad₂ f) η β lam x₀ u₀ k = nesterovZ f η β lam x₀ u₀ k := rfl

/-- Moving-minimizer Lyapunov function for generalized Nesterov momentum. -/
noncomputable def lyapunovGenPhi (k : ℕ) : ℝ :=
  f (nesterovGenX f g₂ η β x₀ u₀ k, nesterovGenU f g₂ η β x₀ u₀ k) - fStar +
    nesterovQ₁ η κ c * ‖nesterovGenZ f g₂ η β (nesterovLambda κ c) x₀ u₀ k -
      partialMinimizer f (nesterovGenPrevV f g₂ η β x₀ u₀ k)‖ ^ 2 +
    η / 8 * ‖grad₁ f (nesterovGenPrevY f g₂ η β x₀ u₀ k)
      (nesterovGenPrevV f g₂ η β x₀ u₀ k)‖ ^ 2

/-- Definitional expansion of `lyapunovGenPhi`. -/
theorem lyapunovGenPhi_def (k : ℕ) :
    lyapunovGenPhi f g₂ η β κ c fStar x₀ u₀ k =
      f (nesterovGenX f g₂ η β x₀ u₀ k, nesterovGenU f g₂ η β x₀ u₀ k) - fStar +
        nesterovQ₁ η κ c * ‖nesterovGenZ f g₂ η β (nesterovLambda κ c) x₀ u₀ k -
          partialMinimizer f (nesterovGenPrevV f g₂ η β x₀ u₀ k)‖ ^ 2 +
        η / 8 * ‖grad₁ f (nesterovGenPrevY f g₂ η β x₀ u₀ k)
          (nesterovGenPrevV f g₂ η β x₀ u₀ k)‖ ^ 2 := rfl
/-- At `k = 0`, `lyapunovGenPhi` coincides definitionally with `lyapunovPhi`. -/
theorem lyapunovGenPhi_zero_eq :
    lyapunovGenPhi f g₂ η β κ c fStar x₀ u₀ 0 = lyapunovPhi f η β κ c fStar x₀ u₀ 0 := rfl
/-- When `g₂ = grad₂ f`, `lyapunovGenPhi` coincides with `lyapunovPhi`. -/
@[simp] theorem lyapunovGenPhi_grad₂_eq (k : ℕ) :
    lyapunovGenPhi f (grad₂ f) η β κ c fStar x₀ u₀ k =
      lyapunovPhi f η β κ c fStar x₀ u₀ k := by cases k <;> rfl

/-- Whenever `0 ≤ η` and `0 ≤ nesterovQ₁ η κ c`, the objective optimality gap is bounded by
`lyapunovGenPhi`. -/
theorem sub_fStar_le_lyapunovGenPhi {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ)
    (g₂ : Euc d₁ → Euc d₂ → Euc d₂) {η : ℝ} (β : ℝ) {κ c fStar : ℝ} (x₀ : Euc d₁)
    (u₀ : Euc d₂) (hη : 0 ≤ η) (hQ₁ : 0 ≤ nesterovQ₁ η κ c) (k : ℕ) :
    f (nesterovGenX f g₂ η β x₀ u₀ k, nesterovGenU f g₂ η β x₀ u₀ k) - fStar ≤
      lyapunovGenPhi f g₂ η β κ c fStar x₀ u₀ k := by
  rw [lyapunovGenPhi_def]
  linarith [mul_nonneg hQ₁ (sq_nonneg ‖nesterovGenZ f g₂ η β (nesterovLambda κ c) x₀ u₀ k -
      partialMinimizer f (nesterovGenPrevV f g₂ η β x₀ u₀ k)‖),
    mul_nonneg (show 0 ≤ η / 8 by linarith)
      (sq_nonneg ‖grad₁ f (nesterovGenPrevY f g₂ η β x₀ u₀ k)
        (nesterovGenPrevV f g₂ η β x₀ u₀ k)‖)]
end GenSequences

/-! ### Iterate-difference identities and parameter bounds -/

/-- Iterate-difference gradient bound for generalized Nesterov momentum. -/
theorem eta_norm_grad₁_le_nesterovGenDx {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ)
    (g₂ : Euc d₁ → Euc d₂ → Euc d₂) {η β : ℝ} (hη : 0 ≤ η) (hβ : 0 ≤ β)
    (x₀ : Euc d₁) (u₀ : Euc d₂) (k : ℕ) :
    η * ‖grad₁ f (nesterovGenY f g₂ η β x₀ u₀ k) (nesterovGenV f g₂ η β x₀ u₀ k)‖ ≤
      β * ‖nesterovGenX f g₂ η β x₀ u₀ k - nesterovGenPrevX f g₂ η β x₀ u₀ k‖ +
        ‖nesterovGenX f g₂ η β x₀ u₀ (k + 1) - nesterovGenX f g₂ η β x₀ u₀ k‖ := by
  have hrew : η • grad₁ f (nesterovGenY f g₂ η β x₀ u₀ k) (nesterovGenV f g₂ η β x₀ u₀ k) =
      β • (nesterovGenX f g₂ η β x₀ u₀ k - nesterovGenPrevX f g₂ η β x₀ u₀ k) -
        (nesterovGenX f g₂ η β x₀ u₀ (k + 1) - nesterovGenX f g₂ η β x₀ u₀ k) := by
    rw [nesterovGenX_succ]; cases k <;> simp; abel
  calc η * ‖grad₁ f (nesterovGenY f g₂ η β x₀ u₀ k) (nesterovGenV f g₂ η β x₀ u₀ k)‖
      = ‖η • grad₁ f (nesterovGenY f g₂ η β x₀ u₀ k) (nesterovGenV f g₂ η β x₀ u₀ k)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hη]
    _ ≤ _ := by
        rw [hrew]; exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hβ])

/-- Iterate-difference gradient bound
`η ‖∇₁f(y_k, v_k)‖ ≤ β ‖x_k - x_{k-1}‖ + ‖x_{k+1} - x_k‖`. -/
theorem eta_norm_grad₁_le_dx {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ) {η β : ℝ} (hη : 0 ≤ η)
    (hβ : 0 ≤ β) (x₀ : Euc d₁) (u₀ : Euc d₂) (k : ℕ) :
    η * ‖grad₁ f (nesterovY f η β x₀ u₀ k) (nesterovV f η β x₀ u₀ k)‖ ≤
      β * ‖nesterovX f η β x₀ u₀ k - nesterovPrevX f η β x₀ u₀ k‖ +
        ‖nesterovX f η β x₀ u₀ (k + 1) - nesterovX f η β x₀ u₀ k‖ := by
  simpa only [nesterovGenY_grad₂_eq, nesterovGenV_grad₂_eq, nesterovGenX_grad₂_eq,
    nesterovGenPrevX_grad₂_eq] using
    eta_norm_grad₁_le_nesterovGenDx f (grad₂ f) hη hβ x₀ u₀ k

/-- Identity `y_k - x_k = β • (x_k - x_{k-1})` for generalized Nesterov momentum. -/
theorem nesterovGenY_sub_nesterovGenX_prev {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ)
    (g₂ : Euc d₁ → Euc d₂ → Euc d₂) (η β : ℝ) (x₀ : Euc d₁) (u₀ : Euc d₂) (k : ℕ) :
    nesterovGenY f g₂ η β x₀ u₀ k - nesterovGenX f g₂ η β x₀ u₀ k =
      β • (nesterovGenX f g₂ η β x₀ u₀ k - nesterovGenPrevX f g₂ η β x₀ u₀ k) := by
  cases k <;> simp

/-- Identity `y_k - x_k = β • (x_k - x_{k-1})`. -/
theorem nesterovY_sub_nesterovX_prev {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ) (η β : ℝ)
    (x₀ : Euc d₁) (u₀ : Euc d₂) (k : ℕ) :
    nesterovY f η β x₀ u₀ k - nesterovX f η β x₀ u₀ k =
      β • (nesterovX f η β x₀ u₀ k - nesterovPrevX f η β x₀ u₀ k) := by
  simpa only [nesterovGenY_grad₂_eq, nesterovGenX_grad₂_eq, nesterovGenPrevX_grad₂_eq] using
    nesterovGenY_sub_nesterovGenX_prev f (grad₂ f) η β x₀ u₀ k

/-- Identity `v_k - u_k = β • (u_k - u_{k-1})` for generalized Nesterov momentum. -/
theorem nesterovGenV_sub_nesterovGenU_prev {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ)
    (g₂ : Euc d₁ → Euc d₂ → Euc d₂) (η β : ℝ) (x₀ : Euc d₁) (u₀ : Euc d₂) (k : ℕ) :
    nesterovGenV f g₂ η β x₀ u₀ k - nesterovGenU f g₂ η β x₀ u₀ k =
      β • (nesterovGenU f g₂ η β x₀ u₀ k - nesterovGenPrevU f g₂ η β x₀ u₀ k) := by
  cases k <;> simp

/-- Identity `v_k - u_k = β • (u_k - u_{k-1})`. -/
theorem nesterovV_sub_nesterovU_prev {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ) (η β : ℝ)
    (x₀ : Euc d₁) (u₀ : Euc d₂) (k : ℕ) :
    nesterovV f η β x₀ u₀ k - nesterovU f η β x₀ u₀ k =
      β • (nesterovU f η β x₀ u₀ k - nesterovPrevU f η β x₀ u₀ k) := by
  simpa only [nesterovGenV_grad₂_eq, nesterovGenU_grad₂_eq, nesterovGenPrevU_grad₂_eq] using
    nesterovGenV_sub_nesterovGenU_prev f (grad₂ f) η β x₀ u₀ k

/-- Identity `x_{k+1} - x_k = β • (x_k - x_{k-1}) - η • grad₁ f y_k v_k` for generalized
Nesterov momentum. -/
theorem nesterovGenX_succ_sub {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ)
    (g₂ : Euc d₁ → Euc d₂ → Euc d₂) (η β : ℝ) (x₀ : Euc d₁) (u₀ : Euc d₂) (k : ℕ) :
    nesterovGenX f g₂ η β x₀ u₀ (k + 1) - nesterovGenX f g₂ η β x₀ u₀ k =
      β • (nesterovGenX f g₂ η β x₀ u₀ k - nesterovGenPrevX f g₂ η β x₀ u₀ k) -
        η • grad₁ f (nesterovGenY f g₂ η β x₀ u₀ k) (nesterovGenV f g₂ η β x₀ u₀ k) := by
  rw [nesterovGenX_succ, ← nesterovGenY_sub_nesterovGenX_prev]; abel

/-- Identity `x_{k+1} - x_k = β • (x_k - x_{k-1}) - η • grad₁ f y_k v_k`. -/
theorem nesterovX_succ_sub {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ) (η β : ℝ)
    (x₀ : Euc d₁) (u₀ : Euc d₂) (k : ℕ) :
    nesterovX f η β x₀ u₀ (k + 1) - nesterovX f η β x₀ u₀ k =
      β • (nesterovX f η β x₀ u₀ k - nesterovPrevX f η β x₀ u₀ k) -
        η • grad₁ f (nesterovY f η β x₀ u₀ k) (nesterovV f η β x₀ u₀ k) := by
  simpa only [nesterovGenX_grad₂_eq, nesterovGenPrevX_grad₂_eq, nesterovGenY_grad₂_eq,
    nesterovGenV_grad₂_eq] using
    nesterovGenX_succ_sub f (grad₂ f) η β x₀ u₀ k

/-- Identity `u_{k+1} - u_k = β • (u_k - u_{k-1}) - η • g₂ y_k v_k` for generalized
Nesterov momentum. -/
theorem nesterovGenU_succ_sub {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ)
    (g₂ : Euc d₁ → Euc d₂ → Euc d₂) (η β : ℝ) (x₀ : Euc d₁) (u₀ : Euc d₂) (k : ℕ) :
    nesterovGenU f g₂ η β x₀ u₀ (k + 1) - nesterovGenU f g₂ η β x₀ u₀ k =
      β • (nesterovGenU f g₂ η β x₀ u₀ k - nesterovGenPrevU f g₂ η β x₀ u₀ k) -
        η • g₂ (nesterovGenY f g₂ η β x₀ u₀ k) (nesterovGenV f g₂ η β x₀ u₀ k) := by
  rw [nesterovGenU_succ, ← nesterovGenV_sub_nesterovGenU_prev]; abel

/-- Identity `u_{k+1} - u_k = β • (u_k - u_{k-1}) - η • grad₂ f y_k v_k`. -/
theorem nesterovU_succ_sub {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ) (η β : ℝ)
    (x₀ : Euc d₁) (u₀ : Euc d₂) (k : ℕ) :
    nesterovU f η β x₀ u₀ (k + 1) - nesterovU f η β x₀ u₀ k =
      β • (nesterovU f η β x₀ u₀ k - nesterovPrevU f η β x₀ u₀ k) -
        η • grad₂ f (nesterovY f η β x₀ u₀ k) (nesterovV f η β x₀ u₀ k) := by
  simpa only [nesterovGenU_grad₂_eq, nesterovGenPrevU_grad₂_eq, nesterovGenY_grad₂_eq,
    nesterovGenV_grad₂_eq] using
    nesterovGenU_succ_sub f (grad₂ f) η β x₀ u₀ k

/-- Identity `v_k - v_{k-1} = β • (u_k - u_{k-1}) - η • g₂ y_{k-1} v_{k-1}` (with `0` at
`k = 0`) for generalized Nesterov momentum. -/
theorem nesterovGenV_sub_prevV {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ)
    (g₂ : Euc d₁ → Euc d₂ → Euc d₂) (η β : ℝ) (x₀ : Euc d₁) (u₀ : Euc d₂) (k : ℕ) :
    nesterovGenV f g₂ η β x₀ u₀ k - nesterovGenPrevV f g₂ η β x₀ u₀ k =
      β • (nesterovGenU f g₂ η β x₀ u₀ k - nesterovGenPrevU f g₂ η β x₀ u₀ k) -
        η • (if k = 0 then 0 else
          g₂ (nesterovGenPrevY f g₂ η β x₀ u₀ k) (nesterovGenPrevV f g₂ η β x₀ u₀ k)) := by
  cases k with
  | zero => simp
  | succ k => simp; abel

/-- Identity `v_k - v_{k-1} = β • (u_k - u_{k-1}) - η • grad₂ f y_{k-1} v_{k-1}` (with `0` at
`k = 0`). -/
theorem nesterovV_sub_prevV {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ) (η β : ℝ)
    (x₀ : Euc d₁) (u₀ : Euc d₂) (k : ℕ) :
    nesterovV f η β x₀ u₀ k - nesterovPrevV f η β x₀ u₀ k =
      β • (nesterovU f η β x₀ u₀ k - nesterovPrevU f η β x₀ u₀ k) -
        η • (if k = 0 then 0 else
          grad₂ f (nesterovPrevY f η β x₀ u₀ k) (nesterovPrevV f η β x₀ u₀ k)) := by
  simpa only [nesterovGenV_grad₂_eq, nesterovGenPrevV_grad₂_eq, nesterovGenU_grad₂_eq,
    nesterovGenPrevU_grad₂_eq, nesterovGenPrevY_grad₂_eq] using
    nesterovGenV_sub_prevV f (grad₂ f) η β x₀ u₀ k

section SharedLemmas
variable {d₁ d₂ dHat : ℕ} {f : Euc d₁ × Euc d₂ → ℝ} {g : Euc dHat → ℝ}
  {h : Euc d₁ × Euc d₂ → Euc dHat} {x₀ : Euc d₁} {Rx : ℝ≥0∞} {u₀ : Euc d₂} {Ru : ℝ≥0∞}
  {μ L₁ L₂ G₁ G₂ fStar η c κ : ℝ}

/-- Gradient dominance transfer: any second-block vector `w` satisfying
`‖w‖ ^ 2 ≤ 2 * G₁ ^ 2 * L₂ * (f (x, u) - fStar)` satisfies
`‖w‖ ^ 2 ≤ G₁ ^ 2 * L₂ / μ * ‖grad₁ f x u‖ ^ 2` under partial strong convexity and universal
slice optimality. -/
theorem norm_sq_le_grad₁_sq_of_partial (hStrong : IsPartialStronglyConvex f u₀ Ru μ)
    (hUniv : HasUniversalPartialMin f u₀ Ru fStar) (hL₂ : 0 ≤ L₂) {x : Euc d₁}
    {u : Euc d₂} (hu : u ∈ paramBall u₀ Ru) {w : Euc d₂}
    (hw : ‖w‖ ^ 2 ≤ 2 * G₁ ^ 2 * L₂ * (f (x, u) - fStar)) :
    ‖w‖ ^ 2 ≤ G₁ ^ 2 * L₂ / μ * ‖grad₁ f x u‖ ^ 2 := by
  obtain ⟨hμ, hsc⟩ := isPartialStronglyConvex_iff.mp hStrong
  set gr := grad₁ f x u
  set y := partialMinimizer f u
  have hstep := hsc u hu x y
  have hy_eq : f (y, u) = fStar := hUniv.apply_partialMinimizer_eq ⟨hμ, hsc⟩ hu
  have hsq : 0 ≤ μ / 2 * ‖(y - x) + μ⁻¹ • gr‖ ^ 2 := by positivity
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hμ.le), mul_pow, real_inner_comm] at hsq
  have h1 : μ / 2 * (2 * (μ⁻¹ * ⟪gr, y - x⟫_ℝ)) = ⟪gr, y - x⟫_ℝ := by field_simp
  have h2 : μ / 2 * ((μ⁻¹) ^ 2 * ‖gr‖ ^ 2) = ‖gr‖ ^ 2 / (2 * μ) := by field_simp
  have hpl : 2 * μ * (f (x, u) - fStar) ≤ ‖grad₁ f x u‖ ^ 2 :=
    ((le_div_iff₀ (by positivity)).mp (by dsimp only [gr] at *; linarith :
      f (x, u) - fStar ≤ ‖gr‖ ^ 2 / (2 * μ))).trans_eq' (by ring)
  rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
  nlinarith [show 0 ≤ G₁ ^ 2 * L₂ by positivity]

/-- Gradient dominance bound `‖grad₂ f x u‖² ≤ (G₁² L₂ / μ) ‖grad₁ f x u‖²` under partial strong
convexity and smooth loss matching. -/
theorem grad₂_sq_le_grad₁_sq_of_partial (hStrong : IsPartialStronglyConvex f u₀ Ru μ)
    (hLoss : IsLossSmoothMatch f g h L₂ fStar) (hLip : IsSecondLipschitz h x₀ Rx u₀ Ru G₁)
    (hUniv : HasUniversalPartialMin f u₀ Ru fStar) (hRu : 0 < Ru ∨ d₂ = 0) {x : Euc d₁}
    (hx : x ∈ paramBall x₀ Rx) {u : Euc d₂} (hu : u ∈ paramBall u₀ Ru) :
    ‖grad₂ f x u‖ ^ 2 ≤ G₁ ^ 2 * L₂ / μ * ‖grad₁ f x u‖ ^ 2 :=
  norm_sq_le_grad₁_sq_of_partial hStrong hUniv (isLossSmoothMatch_iff.mp hLoss).2.1.nonneg hu
    (norm_grad₂_sq_le hLoss hLip hRu hx hu)

private lemma sub_second_le_of_pos (hLoss : IsLossSmoothMatch f g h L₂ fStar)
    (hLip : IsSecondLipschitz h x₀ Rx u₀ Ru G₁) {Q : ℝ} (hQ : 0 < Q) {x : Euc d₁}
    (hx : x ∈ paramBall x₀ Rx) {u v : Euc d₂} (hu : u ∈ paramBall u₀ Ru)
    (hv : v ∈ paramBall u₀ Ru) :
    f (x, u) - f (x, v) ≤
      Q⁻¹ * L₂ * (f (x, v) - fStar) + G₁ ^ 2 / 2 * (L₂ + Q) * ‖u - v‖ ^ 2 := by
  have hL' := isLossSmoothMatch_iff.mp hLoss
  have hL₂ : 0 ≤ L₂ := hL'.2.1.nonneg
  have hsm := hL'.2.1.apply_le_add_inner_add_div_norm_sq (h (x, v)) (h (x, u))
  have hhlip := (isSecondLipschitz_iff.mp hLip).2 x hx u hu v hv
  set a := ‖gradient g (h (x, v))‖
  set b := G₁ * ‖u - v‖
  have hin : ⟪gradient g (h (x, v)), h (x, u) - h (x, v)⟫_ℝ ≤ a * b :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hhlip (norm_nonneg _))
  have hsq : L₂ / 2 * ‖h (x, u) - h (x, v)‖ ^ 2 ≤ L₂ / 2 * b ^ 2 := mul_le_mul_of_nonneg_left
    (by simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) hhlip) (by positivity)
  have hamgm : a * b ≤ (2 * Q)⁻¹ * a ^ 2 + Q / 2 * b ^ 2 :=
    (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * Q)).mp <| by
      have := sq_nonneg (a - Q * b); field_simp; nlinarith
  have ha2 : (2 * Q)⁻¹ * a ^ 2 ≤ Q⁻¹ * L₂ * (g (h (x, v)) - fStar) :=
    (mul_le_mul_of_nonneg_left (norm_grad_loss_sq_le hLoss (h (x, v))) (by positivity)).trans_eq
      (by field_simp)
  rw [hL'.1 x u, hL'.1 x v]
  linarith [show Q / 2 * b ^ 2 + L₂ / 2 * b ^ 2 = G₁ ^ 2 / 2 * (L₂ + Q) * ‖u - v‖ ^ 2 by
    dsimp [b]; ring]

/-- Second-block variation inequality with weighting parameter `γ > 0`:
`f(x, u) - f(x, v) ≤ γ (f(x, v) - fStar) + (G₁² L₂ / (2 γ)) (1 + γ) ‖u - v‖²`. -/
theorem sub_second_le_gamma (hLoss : IsLossSmoothMatch f g h L₂ fStar)
    (hLip : IsSecondLipschitz h x₀ Rx u₀ Ru G₁) {γ : ℝ} (hγ : 0 < γ) {x : Euc d₁}
    (hx : x ∈ paramBall x₀ Rx) {u v : Euc d₂} (hu : u ∈ paramBall u₀ Ru)
    (hv : v ∈ paramBall u₀ Ru) :
    f (x, u) - f (x, v) ≤
      γ * (f (x, v) - fStar) + G₁ ^ 2 * L₂ / (2 * γ) * (1 + γ) * ‖u - v‖ ^ 2 := by
  have hL' := isLossSmoothMatch_iff.mp hLoss
  rcases hL'.2.1.nonneg.eq_or_lt with hL0 | hLpos
  · have hgrad := norm_grad_loss_sq_le hLoss (h (x, v))
    rw [← hL0, mul_zero, zero_mul, sq_nonpos_iff, norm_eq_zero] at hgrad
    have hsm := hL'.2.1.apply_le_add_inner_add_div_norm_sq (h (x, v)) (h (x, u))
    rw [hgrad, inner_zero_left, ← hL0, zero_div, zero_mul, add_zero, add_zero] at hsm
    have hnn : 0 ≤ γ * (f (x, v) - fStar) + G₁ ^ 2 * L₂ / (2 * γ) * (1 + γ) * ‖u - v‖ ^ 2 := by
      rw [← hL0]; have := sub_nonneg.mpr (hLoss.fStar_le_obj x v); positivity
    rw [hL'.1 x u, hL'.1 x v] at *; linarith
  · exact (sub_second_le_of_pos hLoss hLip (div_pos hLpos hγ) hx hu hv).trans_eq
      (by field_simp; ring)

/-- Moving slice-minimizer Lipschitz bound `‖x⋆(u₁) - x⋆(u₂)‖ ≤ (G₂ / μ) ‖u₁ - u₂‖` when one
of `x⋆(u₁), x⋆(u₂)` lies in `paramBall x₀ Rx`. -/
theorem norm_partialMinimizer_sub_le_of_mem (hStrong : IsPartialStronglyConvex f u₀ Ru μ)
    (hGradLip : IsFirstGradSecondLipschitz f x₀ Rx u₀ Ru G₂) {u₁ u₂ : Euc d₂}
    (hu₁ : u₁ ∈ paramBall u₀ Ru) (hu₂ : u₂ ∈ paramBall u₀ Ru)
    (hmem : partialMinimizer f u₁ ∈ paramBall x₀ Rx ∨ partialMinimizer f u₂ ∈ paramBall x₀ Rx) :
    ‖partialMinimizer f u₁ - partialMinimizer f u₂‖ ≤ G₂ / μ * ‖u₁ - u₂‖ := by
  obtain ⟨hμ, hsc⟩ := isPartialStronglyConvex_iff.mp hStrong
  obtain ⟨_, hglip⟩ := isFirstGradSecondLipschitz_iff.mp hGradLip
  have haux : ∀ {v₁ v₂ : Euc d₂}, v₁ ∈ paramBall u₀ Ru → v₂ ∈ paramBall u₀ Ru →
      partialMinimizer f v₁ ∈ paramBall x₀ Rx →
      ‖partialMinimizer f v₁ - partialMinimizer f v₂‖ ≤ G₂ / μ * ‖v₁ - v₂‖ := by
    intro v₁ v₂ hv₁ hv₂ hm₁
    set x := partialMinimizer f v₁
    set y := partialMinimizer f v₂
    by_cases hxy : ‖x - y‖ = 0
    · rw [hxy]; positivity
    · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
      have h₁ := hsc v₂ hv₂ x y
      have h₂ := hsc v₂ hv₂ y x
      rw [show y - x = -(x - y) by abel, inner_neg_right, norm_neg] at h₁
      have hsum : μ * ‖x - y‖ ^ 2 ≤ ⟪grad₁ f x v₂, x - y⟫_ℝ := by
        rw [← sub_zero (grad₁ f x v₂), ← grad₁_partialMinimizer hStrong hv₂, inner_sub_left]
        linarith
      have hgl : ‖grad₁ f x v₂‖ ≤ G₂ * ‖v₁ - v₂‖ := by
        simpa [x, grad₁_partialMinimizer hStrong hv₁, norm_sub_rev v₂ v₁] using
          hglip _ hm₁ _ hv₂ _ hv₁
      rw [div_mul_eq_mul_div, le_div_iff₀' hμ]
      exact le_of_mul_le_mul_right (by nlinarith [hsum.trans (real_inner_le_norm _ _)]) hpos
  exact hmem.elim (haux hu₁ hu₂) (fun hm₂ ↦ by simpa only [norm_sub_rev] using haux hu₂ hu₁ hm₂)

/-- Elementary bounds on `nesterovGamma`, `nesterovLambda`, and `nesterovQ₁` for `1 ≤ κ`,
`0 < c ≤ 1`, and `η * μ = c / κ`. -/
theorem gamma_lambda_Q₁_bounds_of_κ (hμ : 0 < μ) (hκ : 1 ≤ κ) (hc_pos : 0 < c)
    (hc_le : c ≤ 1) (hη_eq : η * μ = c / κ) :
    0 < nesterovGamma κ c ∧ c / (2 * Real.sqrt κ) ≤ nesterovGamma κ c ∧
      nesterovGamma κ c ≤ c / Real.sqrt κ ∧ nesterovGamma κ c ≤ 1 ∧
      1 + nesterovGamma κ c = (1 - c / (2 * Real.sqrt κ))⁻¹ ∧
      3 * nesterovGamma κ c ≤ nesterovLambda κ c ∧ nesterovLambda κ c ≤ 7 * nesterovGamma κ c ∧
      0 ≤ nesterovQ₁ η κ c ∧
      nesterovQ₁ η κ c * (1 + nesterovGamma κ c) ≤ 25 * nesterovGamma κ c ^ 2 / η ∧
      nesterovQ₁ η κ c ≤ 25 * c * μ := by
  set γ := nesterovGamma κ c
  set lam := nesterovLambda κ c
  set Q₁ := nesterovQ₁ η κ c
  have hs_ge : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.mpr hκ
  have hs_pos : 0 < Real.sqrt κ := zero_lt_one.trans_le hs_ge
  have hκ_pos : 0 < κ := by linarith
  have hη_pos : 0 < η := pos_of_mul_pos_left (by rw [hη_eq]; positivity) hμ.le
  have hden : Real.sqrt κ ≤ 2 * Real.sqrt κ - c := by linarith
  have hden_pos : 0 < 2 * Real.sqrt κ - c := hs_pos.trans_le hden
  have hγ_def : γ = c / (2 * Real.sqrt κ - c) := nesterovGamma_def κ c
  have hγ_pos : 0 < γ := hγ_def ▸ div_pos hc_pos hden_pos
  have hγ_le : γ ≤ c / Real.sqrt κ := hγ_def ▸ div_le_div_of_nonneg_left hc_pos.le hs_pos hden
  have hγ_le1 : γ ≤ 1 := hγ_le.trans ((div_le_one hs_pos).mpr (hc_le.trans hs_ge))
  have h1γ : 1 + γ = (1 - c / (2 * Real.sqrt κ))⁻¹ := by
    have hne : 1 - c / (2 * Real.sqrt κ) ≠ 0 :=
      sub_ne_zero.mpr ((div_lt_one (by positivity)).mpr (by linarith)).ne'
    rw [hγ_def]; field_simp [hden_pos.ne', hne]; ring
  have hlam_eq : lam = γ * (3 + 3 * γ + γ ^ 2) := by
    rw [show lam = _ from nesterovLambda_def κ c]; ring
  have hlam_lo : 3 * γ ≤ lam := by rw [hlam_eq]; nlinarith [sq_nonneg γ]
  have hlam_hi : lam ≤ 7 * γ := by rw [hlam_eq]; nlinarith
  have hQ₁_nn : 0 ≤ Q₁ := by rw [show Q₁ = _ from nesterovQ₁_def η κ c]; positivity
  have hQ₁_1γ : Q₁ * (1 + γ) ≤ 25 * γ ^ 2 / η := by
    rw [show Q₁ = _ from nesterovQ₁_def η κ c, show lam ^ 2 / (2 * η * (1 + γ) ^ 5) * (1 + γ) =
      lam ^ 2 / (2 * η * (1 + γ) ^ 4) by field_simp]
    have h1γ4 : 1 ≤ (1 + γ) ^ 4 := one_le_pow₀ (by linarith)
    have hlam2 : lam ^ 2 ≤ 49 * γ ^ 2 :=
      ((sq_le_sq₀ (by linarith [hlam_lo, hγ_pos]) (by positivity)).mpr hlam_hi).trans_eq (by ring)
    exact (div_le_div₀ (by positivity) hlam2 (by positivity) (by nlinarith) :
      _ ≤ (49 * γ ^ 2) / (2 * η * 1)).trans <| by
      rw [mul_one, div_le_div_iff₀ (by positivity) hη_pos]; nlinarith
  have hQ₁_le : Q₁ ≤ 25 * c * μ := by
    have hγ2 : γ ^ 2 ≤ c ^ 2 / κ := by
      simpa [sq, div_mul_div_comm, Real.mul_self_sqrt hκ_pos.le] using
        mul_self_le_mul_self hγ_pos.le hγ_le
    have hdiv := div_le_div_of_nonneg_right (by nlinarith : 25 * γ ^ 2 ≤ 25 * (c ^ 2 / κ)) hη_pos.le
    have hid : 25 * (c ^ 2 / κ) / η = 25 * c * μ := by
      rw [show c ^ 2 / κ = c * (η * μ) by rw [hη_eq]; ring]; field_simp
    linarith [le_mul_of_one_le_right hQ₁_nn (by linarith : 1 ≤ 1 + γ)]
  exact ⟨hγ_pos, hγ_def ▸ div_le_div_of_nonneg_left hc_pos.le hden_pos (by linarith), hγ_le, hγ_le1,
    h1γ, hlam_lo, hlam_hi, hQ₁_nn, hQ₁_1γ, hQ₁_le⟩

/-- Step-size relation `(c / L₁) * μ = c / conditionNumber L₁ μ`. -/
theorem eta_mul_mu_eq (hμ : 0 < μ) (hL₁ : 0 < L₁) :
    (c / L₁) * μ = c / conditionNumber L₁ μ := by
  rw [conditionNumber_def]; field_simp

/-- Nonnegativity of `lyapunovPhi` at `k = 0`. -/
theorem lyapunovPhi_zero_nonneg (hd₁ : 0 < d₁) (hStrong : IsPartialStronglyConvex f u₀ Ru μ)
    (hSmooth : IsPartialSmooth f u₀ Ru L₁) (hUniv : HasUniversalPartialMin f u₀ Ru fStar)
    (hc_pos : 0 < c) (hc_le : c ≤ 1) (x₀ : Euc d₁) :
    0 ≤ lyapunovPhi f (c / L₁) (nesterovBeta (conditionNumber L₁ μ) c)
      (conditionNumber L₁ μ) c fStar x₀ u₀ 0 := by
  obtain ⟨_, hL₁, hκ⟩ := hStrong.mu_le_and_one_le_conditionNumber hd₁ hSmooth
  have hμ := (isPartialStronglyConvex_iff.mp hStrong).1
  have hQ₁ :=
    (gamma_lambda_Q₁_bounds_of_κ hμ hκ hc_pos hc_le (eta_mul_mu_eq hμ hL₁)).2.2.2.2.2.2.2.1
  have h0 := sub_fStar_le_lyapunovPhi f (nesterovBeta (conditionNumber L₁ μ) c)
    (fStar := fStar) x₀ u₀ (div_pos hc_pos hL₁).le hQ₁ 0
  simp only [nesterovX_zero, nesterovU_zero] at h0
  exact (sub_nonneg.mpr (hUniv.fStar_le x₀ u₀)).trans h0

/-- Nonnegativity of `lyapunovGenPhi` at `k = 0`. -/
theorem lyapunovGenPhi_zero_nonneg (hd₁ : 0 < d₁) (g₂ : Euc d₁ → Euc d₂ → Euc d₂)
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ) (hSmooth : IsPartialSmooth f u₀ Ru L₁)
    (hUniv : HasUniversalPartialMin f u₀ Ru fStar) (hc_pos : 0 < c) (hc_le : c ≤ 1)
    (x₀ : Euc d₁) :
    0 ≤ lyapunovGenPhi f g₂ (c / L₁) (nesterovBeta (conditionNumber L₁ μ) c)
      (conditionNumber L₁ μ) c fStar x₀ u₀ 0 :=
  lyapunovPhi_zero_nonneg hd₁ hStrong hSmooth hUniv hc_pos hc_le x₀

/-- Core algebraic bounds on `nesterovBeta κ c` for `1 ≤ κ` and `0 < Real.sqrt c ≤ 4 / 11`. -/
theorem nesterovBeta_bounds (hκ : 1 ≤ κ) (hc_pos : 0 < c) (hc_le : Real.sqrt c ≤ 4 / 11) :
    1 / 2 ≤ nesterovBeta κ c ∧ nesterovBeta κ c < 1 ∧ 0 < c / (4 * Real.sqrt κ) ∧
      c / (4 * Real.sqrt κ) ≤ 1 / 4 ∧ 0 < 1 - nesterovBeta κ c ∧
      1 - nesterovBeta κ c ≤ 2 * Real.sqrt c / Real.sqrt κ ∧
      c / (4 * Real.sqrt κ) ≤ nesterovBeta κ c * (1 - nesterovBeta κ c) ∧
      nesterovBeta κ c ≤ Real.sqrt (1 - c / (4 * Real.sqrt κ)) := by
  set β := nesterovBeta κ c
  set r := c / (4 * Real.sqrt κ)
  have hs_ge : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.mpr hκ
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have hsc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc_pos.le
  have hden_pos : 0 < 4 * Real.sqrt κ + 7 * Real.sqrt c := by positivity
  have hβ_ge : 1 / 2 ≤ β := by
    rw [show β = _ from nesterovBeta_def κ c, le_div_iff₀ hden_pos]; nlinarith
  have hβ_lt : β < 1 := by rw [show β = _ from nesterovBeta_def κ c, div_lt_one hden_pos]; linarith
  have hr_le : r ≤ 1 / 4 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have h1mβ_eq : 1 - β = 8 * Real.sqrt c / (4 * Real.sqrt κ + 7 * Real.sqrt c) := by
    rw [show β = _ from nesterovBeta_def κ c]; field_simp; ring
  have h1mβ_le : 1 - β ≤ 2 * Real.sqrt c / Real.sqrt κ := h1mβ_eq ▸
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith : 4 * Real.sqrt κ ≤ 4 * Real.sqrt κ + 7 * Real.sqrt c)).trans_eq (by ring)
  have hr_le_b1mb : r ≤ β * (1 - β) := by
    have hsc_c : c ≤ Real.sqrt c := by nlinarith
    exact ((div_le_div_iff₀ (by positivity) hden_pos).mpr (by nlinarith) :
      r ≤ 4 * Real.sqrt c / (4 * Real.sqrt κ + 7 * Real.sqrt c)).trans <|
      h1mβ_eq ▸ (mul_le_mul_of_nonneg_right hβ_ge (by positivity)).trans_eq' (by ring)
  exact ⟨hβ_ge, hβ_lt, div_pos hc_pos (by positivity), hr_le, sub_pos.mpr hβ_lt, h1mβ_le,
    hr_le_b1mb, (Real.le_sqrt (by linarith) (by linarith)).mpr (by nlinarith)⟩

/-- Lower bound `(8 / 5) (√c / √κ) ≤ 1 - nesterovBeta κ c` when `√c ≤ 1 / 400`. -/
theorem one_sub_nesterovBeta_ge_8_5 (hκ : 1 ≤ κ) (hc_pos : 0 < c)
    (hc_le : Real.sqrt c ≤ 1 / 400) :
    8 / 5 * (Real.sqrt c / Real.sqrt κ) ≤ 1 - nesterovBeta κ c := by
  have hsk_ge := Real.one_le_sqrt.mpr hκ
  have hsc_pos := Real.sqrt_pos.mpr hc_pos
  rw [show 1 - nesterovBeta κ c = 8 * Real.sqrt c / (4 * Real.sqrt κ + 7 * Real.sqrt c) by
      rw [nesterovBeta_def]; field_simp; ring,
    show 8 / 5 * (Real.sqrt c / Real.sqrt κ) = 8 * Real.sqrt c / (5 * Real.sqrt κ) by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- Geometric series sum upper bound `(1 - √(1 - c / (4 √κ)))⁻¹ ≤ (8 / c) √κ`. -/
theorem geom_inv_sqrt_one_sub_le (hκ : 1 ≤ κ) (hc_pos : 0 < c) (hc_le : c ≤ 1) :
    Real.sqrt (1 - c / (4 * Real.sqrt κ)) < 1 ∧
      1 / (1 - Real.sqrt (1 - c / (4 * Real.sqrt κ))) ≤ 8 / c * Real.sqrt κ := by
  set r := c / (4 * Real.sqrt κ)
  have hsk_ge : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.mpr hκ
  have hsk_pos : 0 < Real.sqrt κ := zero_lt_one.trans_le hsk_ge
  have hr_pos : 0 < r := div_pos hc_pos (by positivity)
  have hr_le : r ≤ 1 / 4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hs_le : Real.sqrt (1 - r) ≤ 1 - r / 2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg r]⟩
  have hs_lt : Real.sqrt (1 - r) < 1 := by linarith
  exact ⟨hs_lt, (div_le_iff₀ (sub_pos.mpr hs_lt)).mpr <|
    (le_of_eq (by dsimp only [r]; field_simp [hc_pos.ne', hsk_pos.ne']; ring)).trans
      (mul_le_mul_of_nonneg_left (by linarith : r / 2 ≤ 1 - Real.sqrt (1 - r)) (by positivity))⟩

end SharedLemmas

private lemma nesterovGenU_sub_prevU_unroll {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ)
    (g₂ : Euc d₁ → Euc d₂ → Euc d₂) (η β : ℝ) (x₀ : Euc d₁) (u₀ : Euc d₂) (k : ℕ) :
    nesterovGenU f g₂ η β x₀ u₀ (k + 1) - nesterovGenU f g₂ η β x₀ u₀ k =
      -(η • ∑ t ∈ Finset.range (k + 1), β ^ (k - t) •
        g₂ (nesterovGenY f g₂ η β x₀ u₀ t) (nesterovGenV f g₂ η β x₀ u₀ t)) := by
  induction k with
  | zero => simp [nesterovGenU_succ, nesterovGenV_zero, nesterovGenY_zero]
  | succ k ih =>
    rw [nesterovGenU_succ_sub, nesterovGenPrevU_succ, ih, smul_neg, smul_comm β η,
      Finset.smul_sum,
      show ∑ t ∈ Finset.range (k + 1), β • (β ^ (k - t) •
          g₂ (nesterovGenY f g₂ η β x₀ u₀ t) (nesterovGenV f g₂ η β x₀ u₀ t)) =
        ∑ t ∈ Finset.range (k + 1), β ^ (k + 1 - t) •
          g₂ (nesterovGenY f g₂ η β x₀ u₀ t) (nesterovGenV f g₂ η β x₀ u₀ t) from
      Finset.sum_congr rfl fun t ht ↦ by
        rw [smul_smul, ← pow_succ', Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]]
    conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul, smul_add]
    abel

private lemma sum_beta_pow_geom_bound {β s : ℝ} (hβ_pos : 0 < β) (hs_gt : β < s) (k : ℕ) :
    ∑ t ∈ Finset.range (k + 1), β ^ (k - t) * s ^ t ≤ s ^ (k + 1) / (s - β) := by
  have hid : (s - β) * ∑ t ∈ Finset.range (k + 1), β ^ (k - t) * s ^ t =
      s ^ (k + 1) - β ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, show ∑ t ∈ Finset.range (k + 1),
          β ^ (k + 1 - t) * s ^ t = β * ∑ t ∈ Finset.range (k + 1), β ^ (k - t) * s ^ t by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t ht ↦ by
          rw [← mul_assoc, ← pow_succ', Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))],
        ← mul_assoc, mul_comm (s - β) β, mul_assoc, ih, Nat.sub_self, pow_zero, one_mul]; ring
  exact (le_div_iff₀' (sub_pos.mpr hs_gt)).mpr (by linarith [pow_nonneg hβ_pos.le (k + 1)])

/-! ### Auxiliary initial Lyapunov upper bound -/

/-- Initial Lyapunov upper bound `ϕ₀ ≤ 2 (f(x₀, u₀) - fStar)` for `0 < c ≤ 1 / 51`. -/
theorem lyapunovPhi_zero_le {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) {f : Euc d₁ × Euc d₂ → ℝ} {u₀ : Euc d₂}
    {Ru : ℝ≥0∞} {μ L₁ fStar c : ℝ} (hStrong : IsPartialStronglyConvex f u₀ Ru μ)
    (hSmooth : IsPartialSmooth f u₀ Ru L₁) (hUniv : HasUniversalPartialMin f u₀ Ru fStar)
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / 51) (x₀ : Euc d₁) :
    let κ := conditionNumber L₁ μ
    let η := c / L₁
    let β := nesterovBeta κ c
    lyapunovPhi f η β κ c fStar x₀ u₀ 0 ≤ 2 * (f (x₀, u₀) - fStar) := by
  intro κ η β
  obtain ⟨_, hL₁, hκ⟩ := hStrong.mu_le_and_one_le_conditionNumber hd₁ hSmooth
  have hμ : 0 < μ := (isPartialStronglyConvex_iff.mp hStrong).1
  obtain ⟨_, _, _, _, _, _, _, _, _, hQ₁_le⟩ := gamma_lambda_Q₁_bounds_of_κ hμ hκ hc_pos
    (hc_le.trans (by norm_num)) (eta_mul_mu_eq hμ hL₁)
  have hu₀ := center_mem_paramBall u₀ Ru
  have hquad := norm_sub_partialMinimizer_sq_le hStrong hu₀ x₀
  rw [hUniv.apply_partialMinimizer_eq hStrong hu₀] at hquad
  have hdist : ‖x₀ - partialMinimizer f u₀‖ ^ 2 ≤ 2 / μ * (f (x₀, u₀) - fStar) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith
  have hterm₁ : nesterovQ₁ η κ c * ‖x₀ - partialMinimizer f u₀‖ ^ 2 ≤
      50 * c * (f (x₀, u₀) - fStar) :=
    (mul_le_mul hQ₁_le hdist (sq_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
  have hterm₂ : η / 8 * ‖grad₁ f x₀ u₀‖ ^ 2 ≤ c / 4 * (f (x₀, u₀) - fStar) :=
    (mul_le_mul_of_nonneg_left (norm_grad₁_sq_le hSmooth hUniv.fStar_le x₀ hu₀)
      (by dsimp [η]; positivity)).trans_eq (by dsimp [η]; field_simp; ring)
  have hgap : 0 ≤ f (x₀, u₀) - fStar := sub_nonneg.mpr (hUniv.fStar_le x₀ u₀)
  rw [lyapunovPhi_def]
  simp only [nesterovX_zero, nesterovU_zero, nesterovZ_zero, nesterovPrevV_zero, nesterovPrevY_zero]
  nlinarith

/-- Initial Lyapunov upper bound `ϕ₀ ≤ 2 (f(x₀, u₀) - fStar)` for generalized Nesterov momentum
when `0 < c ≤ 1 / 51`. -/
theorem lyapunovGenPhi_zero_le {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) {f : Euc d₁ × Euc d₂ → ℝ}
    (g₂ : Euc d₁ → Euc d₂ → Euc d₂) {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ L₁ fStar c : ℝ}
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ) (hSmooth : IsPartialSmooth f u₀ Ru L₁)
    (hUniv : HasUniversalPartialMin f u₀ Ru fStar) (hc_pos : 0 < c) (hc_le : c ≤ 1 / 51)
    (x₀ : Euc d₁) :
    let κ := conditionNumber L₁ μ
    let η := c / L₁
    let β := nesterovBeta κ c
    lyapunovGenPhi f g₂ η β κ c fStar x₀ u₀ 0 ≤ 2 * (f (x₀, u₀) - fStar) :=
  lyapunovPhi_zero_le hd₁ hStrong hSmooth hUniv hc_pos hc_le x₀

/-! ### Iterate-difference decay and ball invariance (Lemmas 5 and 9) -/

section BallHelpers
variable {d₁ d₂ dHat : ℕ} {f : Euc d₁ × Euc d₂ → ℝ} {g : Euc dHat → ℝ}
  {h : Euc d₁ × Euc d₂ → Euc dHat} {x₀ : Euc d₁} {Rx : ℝ≥0∞} {u₀ : Euc d₂} {Ru : ℝ≥0∞}
  {μ L₁ L₂ G₁ fStar c C₁ : ℝ}

private lemma nesterovGen_dx_step_bound (hd₁ : 0 < d₁)
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ) (hSmooth : IsPartialSmooth f u₀ Ru L₁)
    (hLoss : IsLossSmoothMatch f g h L₂ fStar) (hLip : IsSecondLipschitz h x₀ Rx u₀ Ru G₁)
    (hUniv : HasUniversalPartialMin f u₀ Ru fStar) (g₂ : Euc d₁ → Euc d₂ → Euc d₂)
    (hc_pos : 0 < c) (hc_le : Real.sqrt c ≤ 4 / 11) (hC₁ : 0 ≤ C₁) (hC₁_bound : 6 * C₁ * c ≤ 2)
    {k : ℕ} :
    let κ := conditionNumber L₁ μ; let η := c / L₁; let β := nesterovBeta κ c
    let r := c / (4 * Real.sqrt κ); let ϕ₀ := lyapunovGenPhi f g₂ η β κ c fStar x₀ u₀ 0
    G₁ ^ 4 ≤ C₁ * μ ^ 2 / (L₂ * (L₂ + 1) ^ 2) * ((1 - β) / (1 + β)) ^ 3 →
    f (nesterovGenX f g₂ η β x₀ u₀ k, nesterovGenU f g₂ η β x₀ u₀ k) - fStar ≤
      (1 - r) ^ k * ϕ₀ →
    nesterovGenX f g₂ η β x₀ u₀ k ∈ paramBall x₀ Rx →
    nesterovGenU f g₂ η β x₀ u₀ k ∈ paramBall u₀ Ru →
    nesterovGenV f g₂ η β x₀ u₀ k ∈ paramBall u₀ Ru →
    ‖nesterovGenX f g₂ η β x₀ u₀ k - nesterovGenPrevX f g₂ η β x₀ u₀ k‖ ^ 2 ≤
      nesterovQ₂ η L₂ β * (1 - r) ^ k * ϕ₀ →
    ‖nesterovGenU f g₂ η β x₀ u₀ k - nesterovGenPrevU f g₂ η β x₀ u₀ k‖ ^ 2 ≤
      G₁ ^ 2 * nesterovQ₃ η μ L₂ β * (1 - r) ^ k * ϕ₀ →
    ‖nesterovGenX f g₂ η β x₀ u₀ (k + 1) - nesterovGenX f g₂ η β x₀ u₀ k‖ ^ 2 ≤
      nesterovQ₂ η L₂ β * (1 - r) ^ (k + 1) * ϕ₀ := by
  intro κ η β r ϕ₀ hG₁ hk_gap hx_k hu_k hv_k hdx_k hdu_ih
  obtain ⟨hμL, hL₁, hκ⟩ := hStrong.mu_le_and_one_le_conditionNumber hd₁ hSmooth
  have hμ := (isPartialStronglyConvex_iff.mp hStrong).1
  have hL₂_pos := hLoss.L₂_pos_of_partialStronglyConvex hd₁ hStrong
  have hc_lt : c < 1 := by nlinarith only [Real.sq_sqrt hc_pos.le, Real.sqrt_nonneg c, hc_le]
  have hϕ₀_nn := lyapunovGenPhi_zero_nonneg hd₁ g₂ hStrong hSmooth hUniv hc_pos hc_lt.le x₀
  obtain ⟨hβ_ge, hβ_lt, _, hr_le, h1mβ_pos, _, hr_le_b1mb, _⟩ := nesterovBeta_bounds hκ hc_pos hc_le
  have hβ_pos : 0 < β := by linarith
  have hη_pos : 0 < η := div_pos hc_pos hL₁
  have hηL₁ : η * L₁ ≤ 1 := by dsimp [η]; rw [div_mul_cancel₀ _ hL₁.ne']; exact hc_lt.le
  have hημ : η * μ ≤ c := ((mul_le_mul_of_nonneg_left ((div_le_one hL₁).mpr hμL) hc_pos.le).trans_eq
    (mul_one c)).trans_eq' (by dsimp [η]; ring)
  set xk := nesterovGenX f g₂ η β x₀ u₀ k
  set yk := nesterovGenY f g₂ η β x₀ u₀ k
  set uk := nesterovGenU f g₂ η β x₀ u₀ k
  set vk := nesterovGenV f g₂ η β x₀ u₀ k
  set dx_k := xk - nesterovGenPrevX f g₂ η β x₀ u₀ k
  set du_k := uk - nesterovGenPrevU f g₂ η β x₀ u₀ k
  set g₁ := grad₁ f yk vk
  have hquad_step : ‖nesterovGenX f g₂ η β x₀ u₀ (k + 1) - xk‖ ^ 2 ≤
      β ^ 2 * ‖dx_k‖ ^ 2 + 2 * η * (f (xk, vk) - fStar) := by
    have hexp : ‖nesterovGenX f g₂ η β x₀ u₀ (k + 1) - xk‖ ^ 2 =
        β ^ 2 * ‖dx_k‖ ^ 2 - 2 * η * β * ⟪g₁, dx_k⟫_ℝ + η ^ 2 * ‖g₁‖ ^ 2 := by
      dsimp only [xk, dx_k, g₁, yk, vk]
      rw [nesterovGenX_succ_sub, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
        norm_smul, norm_smul, Real.norm_of_nonneg hβ_pos.le, Real.norm_of_nonneg hη_pos.le,
        real_inner_comm]; ring
    have hsc := (isPartialStronglyConvex_iff.mp hStrong).2 _ hv_k yk xk
    rw [show xk - yk = -(β • dx_k) by
      dsimp only [xk, yk, dx_k]; rw [← neg_sub, nesterovGenY_sub_nesterovGenX_prev],
      inner_neg_right, real_inner_smul_right] at hsc
    have hinner : -(β * ⟪g₁, dx_k⟫_ℝ) ≤ f (xk, vk) - f (yk, vk) := by
      have : 0 ≤ μ / 2 * ‖-(β • dx_k)‖ ^ 2 := by positivity
      dsimp only [g₁]; linarith
    have hη_sq_le : η ^ 2 * (2 * L₁) ≤ 2 * η := by
      rw [show η ^ 2 * (2 * L₁) = 2 * η * (η * L₁) by ring]
      exact (mul_le_mul_of_nonneg_left hηL₁ (by positivity)).trans_eq (mul_one _)
    have hη2 := (mul_le_mul_of_nonneg_left (norm_grad₁_sq_le hSmooth hUniv.fStar_le yk hv_k)
      (sq_nonneg η)).trans ((mul_le_mul_of_nonneg_right hη_sq_le
      (sub_nonneg.mpr (hUniv.fStar_le _ _))).trans_eq' (by ring))
    linarith [mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 2 * η)]
  have hfv_gap : f (xk, vk) - fStar ≤
      (L₂ + 1) * (f (xk, uk) - fStar + G₁ ^ 2 * β ^ 2 / 2 * ‖du_k‖ ^ 2) := by
    have hpert := sub_second_le_of_pos hLoss hLip zero_lt_one hx_k hv_k hu_k
    rw [inv_one, one_mul, show ‖vk - uk‖ ^ 2 = β ^ 2 * ‖du_k‖ ^ 2 by
      dsimp only [vk, uk, du_k]; rw [nesterovGenV_sub_nesterovGenU_prev, norm_smul,
        Real.norm_of_nonneg hβ_pos.le, mul_pow]] at hpert
    linarith
  have h1mβne : 1 - β ≠ 0 := h1mβ_pos.ne'
  have h1pβne : 1 + β ≠ 0 := by linarith
  have hG₁_term : 6 * η ^ 2 * β * G₁ ^ 4 * L₂ * (L₂ + 1) ^ 2 * (1 + β) ^ 3 / (μ * (1 - β) ^ 3) ≤
      2 * η := by
    have hdiv : G₁ ^ 4 * L₂ * (L₂ + 1) ^ 2 * (1 + β) ^ 3 / (μ * (1 - β) ^ 3) ≤ C₁ * μ :=
      (div_le_iff₀ (by positivity)).mpr <| (le_of_eq (by ring)).trans <|
        (mul_le_mul_of_nonneg_right hG₁
          (by positivity : 0 ≤ L₂ * (L₂ + 1) ^ 2 * (1 + β) ^ 3)).trans_eq (by field_simp)
    have h1 := (mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 6 * η ^ 2 * β)).trans_eq
      (by ring : 6 * η ^ 2 * β * (C₁ * μ) = 6 * C₁ * (η * μ) * β * η)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hημ
      (by positivity : 0 ≤ 6 * C₁)) hβ_lt.le hβ_pos.le (by positivity)) hη_pos.le
    rw [show 6 * η ^ 2 * β * G₁ ^ 4 * L₂ * (L₂ + 1) ^ 2 * (1 + β) ^ 3 / (μ * (1 - β) ^ 3) =
      6 * η ^ 2 * β * (G₁ ^ 4 * L₂ * (L₂ + 1) ^ 2 * (1 + β) ^ 3 / (μ * (1 - β) ^ 3)) by ring]
    exact h1.trans (h2.trans (by
      rw [mul_one]; exact mul_le_mul_of_nonneg_right hC₁_bound hη_pos.le))
  have hzeta_le : 6 * β ^ 2 * η * (L₂ + 1) / (1 - β) + 2 * η * (L₂ + 1) +
      6 * η ^ 2 * β * G₁ ^ 4 * L₂ * (L₂ + 1) ^ 2 * (1 + β) ^ 3 / (μ * (1 - β) ^ 3) ≤
      nesterovQ₂ η L₂ β * (1 - r) := by
    rw [nesterovQ₂_def]; have hL2p : L₂ + 1 ≠ 0 := by linarith
    have hpoly : 6 * β ^ 2 * η * (L₂ + 1) / (1 - β) + 2 * η * (L₂ + 1) + 2 * η =
        6 * η * (L₂ + 1) / (1 - β) * (β ^ 2 + 1 / 3 * (1 - β) + (1 - β) / (3 * (L₂ + 1))) := by
      field_simp; ring
    have hbr : β ^ 2 + 1 / 3 * (1 - β) + (1 - β) / (3 * (L₂ + 1)) ≤ 1 - r := by
      linarith [div_le_div_of_nonneg_left h1mβ_pos.le zero_lt_three
        (by linarith : 3 ≤ 3 * (L₂ + 1)), show β ^ 2 + 1 - β = 1 - β * (1 - β) by ring]
    exact (by linarith : _ ≤ 6 * β ^ 2 * η * (L₂ + 1) / (1 - β) + 2 * η * (L₂ + 1) + 2 * η).trans
      (hpoly.trans_le (mul_le_mul_of_nonneg_left hbr (by positivity)))
  have hη_L2 : 0 ≤ 2 * η * (L₂ + 1) := by positivity
  have hid₁ : β ^ 2 * (nesterovQ₂ η L₂ β * (1 - r) ^ k * ϕ₀) +
      2 * η * (L₂ + 1) * ((1 - r) ^ k * ϕ₀) +
      2 * η * (L₂ + 1) * (G₁ ^ 2 * β ^ 2 / 2 * (G₁ ^ 2 * nesterovQ₃ η μ L₂ β * (1 - r) ^ k * ϕ₀)) =
      (6 * β ^ 2 * η * (L₂ + 1) / (1 - β) + 2 * η * (L₂ + 1) +
        6 * η ^ 2 * β * G₁ ^ 4 * L₂ * (L₂ + 1) ^ 2 * (1 + β) ^ 3 / (μ * (1 - β) ^ 3)) *
        ((1 - r) ^ k * ϕ₀) := by rw [nesterovQ₂_def, nesterovQ₃_def]; field_simp
  have hdx_pre : ‖nesterovGenX f g₂ η β x₀ u₀ (k + 1) - xk‖ ^ 2 ≤
      (6 * β ^ 2 * η * (L₂ + 1) / (1 - β) + 2 * η * (L₂ + 1) +
        6 * η ^ 2 * β * G₁ ^ 4 * L₂ * (L₂ + 1) ^ 2 * (1 + β) ^ 3 / (μ * (1 - β) ^ 3)) *
        ((1 - r) ^ k * ϕ₀) := by
    linarith [hquad_step, hid₁, mul_le_mul_of_nonneg_left hfv_gap (by positivity : 0 ≤ 2 * η),
      mul_le_mul_of_nonneg_left hk_gap hη_L2, mul_le_mul_of_nonneg_left hdx_k (sq_nonneg β),
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hdu_ih (by positivity : 0 ≤ G₁ ^ 2 * β ^ 2 / 2)) hη_L2]
  exact hdx_pre.trans ((mul_le_mul_of_nonneg_right hzeta_le
    (mul_nonneg (pow_nonneg (by linarith) k) hϕ₀_nn)).trans_eq (by rw [pow_succ]; ring))

private lemma nesterovGen_du_step_bound (hd₁ : 0 < d₁)
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ) (hSmooth : IsPartialSmooth f u₀ Ru L₁)
    (hLoss : IsLossSmoothMatch f g h L₂ fStar) (hLip : IsSecondLipschitz h x₀ Rx u₀ Ru G₁)
    (hUniv : HasUniversalPartialMin f u₀ Ru fStar) (g₂ : Euc d₁ → Euc d₂ → Euc d₂)
    (hg₂ : ∀ x ∈ paramBall x₀ Rx, ∀ u ∈ paramBall u₀ Ru,
      ‖g₂ x u‖ ^ 2 ≤ 2 * G₁ ^ 2 * L₂ * (f (x, u) - fStar))
    (hc_pos : 0 < c) (hc_le : Real.sqrt c ≤ 4 / 11) {k : ℕ} :
    let κ := conditionNumber L₁ μ; let η := c / L₁; let β := nesterovBeta κ c
    let r := c / (4 * Real.sqrt κ); let ϕ₀ := lyapunovGenPhi f g₂ η β κ c fStar x₀ u₀ 0
    (∀ t ≤ k, nesterovGenY f g₂ η β x₀ u₀ t ∈ paramBall x₀ Rx) →
    (∀ t ≤ k, nesterovGenV f g₂ η β x₀ u₀ t ∈ paramBall u₀ Ru) →
    (∀ t ≤ k + 1, ‖nesterovGenX f g₂ η β x₀ u₀ t - nesterovGenPrevX f g₂ η β x₀ u₀ t‖ ^ 2 ≤
      nesterovQ₂ η L₂ β * (1 - r) ^ t * ϕ₀) →
    ‖nesterovGenU f g₂ η β x₀ u₀ (k + 1) - nesterovGenU f g₂ η β x₀ u₀ k‖ ^ 2 ≤
      G₁ ^ 2 * nesterovQ₃ η μ L₂ β * (1 - r) ^ (k + 1) * ϕ₀ := by
  intro κ η β r ϕ₀ hy_mem hv_mem hdx_all
  set y := nesterovGenY f g₂ η β x₀ u₀
  set v := nesterovGenV f g₂ η β x₀ u₀
  obtain ⟨_, hL₁, hκ⟩ := hStrong.mu_le_and_one_le_conditionNumber hd₁ hSmooth
  have hμ := (isPartialStronglyConvex_iff.mp hStrong).1
  have hL₂_pos := hLoss.L₂_pos_of_partialStronglyConvex hd₁ hStrong
  have hc_lt : c < 1 := by nlinarith only [Real.sq_sqrt hc_pos.le, Real.sqrt_nonneg c, hc_le]
  have hϕ₀_nn := lyapunovGenPhi_zero_nonneg hd₁ g₂ hStrong hSmooth hUniv hc_pos hc_lt.le x₀
  obtain ⟨hβ_ge, hβ_lt, hr_pos, hr_le, h1mβ_pos, _, _, _⟩ := nesterovBeta_bounds hκ hc_pos hc_le
  have hβ_pos : 0 < β := by linarith only [hβ_ge]
  have hη_pos : 0 < η := div_pos hc_pos hL₁
  have h1mr_nn : 0 ≤ 1 - r := by linarith only [hr_le]
  have hQ₂_nn : 0 ≤ nesterovQ₂ η L₂ β := by rw [nesterovQ₂_def]; positivity
  set s := Real.sqrt (1 - r)
  have hG₁_nn := (isSecondLipschitz_iff.mp hLip).1
  have hdx_norm_all : ∀ t ≤ k + 1,
      ‖nesterovGenX f g₂ η β x₀ u₀ t - nesterovGenPrevX f g₂ η β x₀ u₀ t‖ ≤
        Real.sqrt (nesterovQ₂ η L₂ β * ϕ₀) * s ^ t := fun t ht ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| (hdx_all t ht).trans_eq <| by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hQ₂_nn hϕ₀_nn), ← pow_mul, mul_comm t 2, pow_mul,
        Real.sq_sqrt h1mr_nn]; ring
  have htri : ‖nesterovGenU f g₂ η β x₀ u₀ (k + 1) - nesterovGenU f g₂ η β x₀ u₀ k‖ ≤
      ∑ t ∈ Finset.range (k + 1), β ^ (k - t) * (η * ‖g₂ (y t) (v t)‖) := by
    rw [nesterovGenU_sub_prevU_unroll, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hη_pos.le).trans_eq ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hβ_pos.le _)]; ring
  have hgrad₂_bound : ∀ t ∈ Finset.range (k + 1), η * ‖g₂ (y t) (v t)‖ ≤
      G₁ * Real.sqrt (L₂ / μ) * Real.sqrt (nesterovQ₂ η L₂ β * ϕ₀) * (β * s ^ t + s ^ (t + 1)) :=
    fun t ht ↦ by
      have ht_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hdom_rt : ‖g₂ (y t) (v t)‖ ≤ G₁ * Real.sqrt (L₂ / μ) * ‖grad₁ f (y t) (v t)‖ :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
          rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hL₂_pos.le hμ.le)]
          exact (norm_sq_le_grad₁_sq_of_partial hStrong hUniv hL₂_pos.le (hv_mem t ht_le)
            (hg₂ _ (hy_mem t ht_le) _ (hv_mem t ht_le))).trans_eq (by ring)
      have hdx₁ : ‖nesterovGenX f g₂ η β x₀ u₀ (t + 1) - nesterovGenX f g₂ η β x₀ u₀ t‖ ≤
          Real.sqrt (nesterovQ₂ η L₂ β * ϕ₀) * s ^ (t + 1) := by
        simpa only [nesterovGenPrevX_succ] using hdx_norm_all (t + 1) (Nat.succ_le_succ ht_le)
      have hcomb : η * ‖grad₁ f (y t) (v t)‖ ≤
          Real.sqrt (nesterovQ₂ η L₂ β * ϕ₀) * (β * s ^ t + s ^ (t + 1)) := by
        linarith only [eta_norm_grad₁_le_nesterovGenDx f g₂ hη_pos.le hβ_pos.le x₀ u₀ t, hdx₁,
          mul_le_mul_of_nonneg_left (hdx_norm_all t (ht_le.trans (Nat.le_succ k))) hβ_pos.le]
      exact ((mul_le_mul_of_nonneg_left hdom_rt hη_pos.le).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ G₁ * Real.sqrt (L₂ / μ))).trans_eq
          (by ring))
  have hs_ge_78 : β + 7 / 8 * (1 - β) ≤ s := by
    have hsk1 : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.mpr hκ
    have h1mb_ge : 8 * Real.sqrt c / (11 * Real.sqrt κ) ≤ 1 - β := by
      rw [show 1 - β = 8 * Real.sqrt c / (4 * Real.sqrt κ + 7 * Real.sqrt c) by
        dsimp only [β]; rw [nesterovBeta_def]; field_simp; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith only [hc_le, hsk1])
    have h11 : 11 * c ≤ 4 * Real.sqrt c := by
      calc 11 * c = 11 * (Real.sqrt c * Real.sqrt c) := by rw [Real.mul_self_sqrt hc_pos.le]
        _ ≤ 11 * (4 / 11 * Real.sqrt c) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_le (Real.sqrt_nonneg c))
              (by norm_num)
        _ = 4 * Real.sqrt c := by ring
    have hcomp : r ≤ Real.sqrt c / (11 * Real.sqrt κ) := by
      dsimp only [r]
      rw [div_le_div_iff₀ (by positivity) (by positivity),
        show c * (11 * Real.sqrt κ) = (11 * c) * Real.sqrt κ by ring,
        show Real.sqrt c * (4 * Real.sqrt κ) = (4 * Real.sqrt c) * Real.sqrt κ by ring]
      exact mul_le_mul_of_nonneg_right h11 (Real.sqrt_nonneg κ)
    have hr_le_18 : r ≤ (1 - β) / 8 := by
      have hdiv8 :
          Real.sqrt c / (11 * Real.sqrt κ) = (8 * Real.sqrt c / (11 * Real.sqrt κ)) / 8 := by
        ring
      linarith only [h1mb_ge, hcomp, hdiv8]
    exact (Real.le_sqrt (by linarith only [hβ_pos, hβ_lt]) h1mr_nn).mpr
      (by nlinarith only [hβ_pos, hβ_lt, hr_le_18])
  have hs_gt_b : β < s := by linarith only [hs_ge_78, h1mβ_pos]
  have hsum₁ : ∑ t ∈ Finset.range (k + 1), β ^ (k - t) * (η * ‖g₂ (y t) (v t)‖) ≤
      G₁ * Real.sqrt (L₂ / μ) * Real.sqrt (nesterovQ₂ η L₂ β * ϕ₀) *
        ((β + s) * (s ^ (k + 1) / (s - β))) := by
    have h1 := (Finset.sum_le_sum fun t ht ↦
      mul_le_mul_of_nonneg_left (hgrad₂_bound t ht) (pow_nonneg hβ_pos.le _)).trans_eq <| by
      rw [show ∑ t ∈ Finset.range (k + 1), β ^ (k - t) * (G₁ * Real.sqrt (L₂ / μ) *
          Real.sqrt (nesterovQ₂ η L₂ β * ϕ₀) * (β * s ^ t + s ^ (t + 1))) =
          G₁ * Real.sqrt (L₂ / μ) * Real.sqrt (nesterovQ₂ η L₂ β * ϕ₀) *
            ((β + s) * ∑ t ∈ Finset.range (k + 1), β ^ (k - t) * s ^ t) by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by
          rw [pow_succ']; ring]
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_beta_pow_geom_bound hβ_pos hs_gt_b k) (by positivity)) (by positivity))
  have hs_le_one : s ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [hr_pos])
  have hfrac_sq : ((β + s) / (s - β)) ^ 2 ≤ (1 + β) ^ 3 / (β * (1 - β) ^ 2) := by
    have hfrac_sb : (β + s) / (s - β) ≤ 8 / 7 * ((1 + β) / (1 - β)) := by
      rw [show (8 : ℝ) / 7 * ((1 + β) / (1 - β)) = 8 * (1 + β) / (7 * (1 - β)) by
        field_simp [h1mβ_pos.ne'], div_le_div_iff₀ (sub_pos.mpr hs_gt_b) (by positivity)]
      nlinarith only [hs_ge_78, hs_le_one, hβ_pos, hβ_lt]
    refine ((sq_le_sq₀ (by positivity) (by positivity)).mpr hfrac_sb).trans ?_
    rw [show (8 / 7 * ((1 + β) / (1 - β))) ^ 2 = ((8 / 7 : ℝ) ^ 2 * (1 + β) ^ 2) / (1 - β) ^ 2 by
      field_simp [h1mβ_pos.ne'], div_le_div_iff₀ (by positivity) (by positivity)]
    exact ((mul_le_mul_of_nonneg_right (show (8 / 7 : ℝ) ^ 2 * β ≤ 1 + β by linarith only [hβ_lt])
      (by positivity : 0 ≤ (1 + β) ^ 2 * (1 - β) ^ 2)).trans_eq (by ring)).trans_eq' (by ring)
  have hsq := (sq_le_sq₀ (norm_nonneg _)
    (by have : 0 < s - β := sub_pos.mpr hs_gt_b; positivity)).mpr (htri.trans hsum₁)
  have hsne : s - β ≠ 0 := (sub_pos.mpr hs_gt_b).ne'
  have h1mβne : 1 - β ≠ 0 := h1mβ_pos.ne'
  have hid_sq : (G₁ * Real.sqrt (L₂ / μ) * Real.sqrt (nesterovQ₂ η L₂ β * ϕ₀) *
      ((β + s) * (s ^ (k + 1) / (s - β)))) ^ 2 =
      G₁ ^ 2 * (L₂ / μ) * (nesterovQ₂ η L₂ β * ϕ₀) * (s ^ 2) ^ (k + 1) *
        ((β + s) / (s - β)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hL₂_pos.le hμ.le),
      Real.sq_sqrt (mul_nonneg hQ₂_nn hϕ₀_nn), mul_pow, div_pow, ← pow_mul, mul_comm (k + 1) 2,
      pow_mul]
    dsimp only [ϕ₀, η]
    field_simp
    ring
  exact (hsq.trans_eq hid_sq).trans <| (mul_le_mul_of_nonneg_left hfrac_sq (by positivity)).trans_eq
    (by rw [Real.sq_sqrt h1mr_nn, nesterovQ₂_def, nesterovQ₃_def]; field_simp)
end BallHelpers

private lemma norm_sub_zero_le_of_geom {E : Type*} [NormedAddCommGroup E] {x₀ : E} {seq : ℕ → E}
    {B s : ℝ} (hs_nn : 0 ≤ s) (hs_lt : s < 1) (hB_nn : 0 ≤ B) (hseq₀ : seq 0 = x₀) {k : ℕ}
    (hdiff : ∀ t < k, ‖seq (t + 1) - seq t‖ ≤ B * s ^ t) : ‖seq k - x₀‖ ≤ B / (1 - s) := by
  have htri : ‖seq k - x₀‖ ≤ ∑ t ∈ Finset.range k, ‖seq (t + 1) - seq t‖ := by
    induction k with
    | zero => simp [hseq₀]
    | succ k ih =>
      rw [Finset.sum_range_succ, show seq (k + 1) - x₀ = (seq k - x₀) + (seq (k + 1) - seq k) by
        abel]
      exact (norm_add_le _ _).trans (add_le_add (ih fun t ht ↦ hdiff t (by omega)) le_rfl)
  have hgeom : ∑ t ∈ Finset.range k, B * s ^ t ≤ B / (1 - s) := by
    rw [← Finset.mul_sum, geom_sum_eq hs_lt.ne k, ← neg_sub 1 (s ^ k), ← neg_sub 1 s,
      neg_div_neg_eq, mul_div_assoc']
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith [pow_nonneg hs_nn k] : 1 - s ^ k ≤ 1) hB_nn) (sub_pos.mpr hs_lt).le).trans_eq
      (by rw [mul_one])
  exact htri.trans ((Finset.sum_le_sum fun t ht ↦ hdiff t (Finset.mem_range.mp ht)).trans hgeom)

private lemma extrap_ball_from_sq {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    [NormSMulClass ℝ E] {x₀ : E} {R : ℝ≥0∞} {seq prev ext : ℕ → E}
    {β Q A ϕ₀ gap r c κ Rtot : ℝ} (h1mr_nn : 0 ≤ 1 - r) (hs_lt : Real.sqrt (1 - r) < 1)
    (hQ_nn : 0 ≤ Q) (hϕ₀_nn : 0 ≤ ϕ₀) (hϕ₀_le : ϕ₀ ≤ 2 * gap) (hβ_nn : 0 ≤ β) (hβ_le : β ≤ 1)
    (hA_nn : 0 ≤ A) (hc_pos : 0 < c) (hc_lt : c ≤ 1) (hκ_ge : 1 ≤ Real.sqrt κ)
    (hQ_eq : Q = 6 * A ^ 2) (hgeom : 1 / (1 - Real.sqrt (1 - r)) ≤ 8 / c * Real.sqrt κ)
    (hseq₀ : seq 0 = x₀) (hprev : ∀ t, prev (t + 1) = seq t)
    (hext : ∀ m, ext m - seq m = β • (seq m - prev m)) {m : ℕ}
    (hsq : ∀ t ≤ m, ‖seq t - prev t‖ ^ 2 ≤ Q * (1 - r) ^ t * ϕ₀)
    (h36 : 36 / c * Real.sqrt κ * A * Real.sqrt gap ≤ Rtot) (hR : ENNReal.ofReal Rtot ≤ R) :
    seq m ∈ paramBall x₀ R ∧ ext m ∈ paramBall x₀ R := by
  set s := Real.sqrt (1 - r)
  set C := Real.sqrt (Q * ϕ₀)
  set Ru := Real.sqrt κ * A * Real.sqrt gap / c
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hsq_s : s ^ 2 = 1 - r := Real.sq_sqrt h1mr_nn
  have hC_le : C ≤ 7 / 2 * A * Real.sqrt gap := by
    have h12 : Real.sqrt 12 ≤ 7 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h1 : C ≤ Real.sqrt (12 * A ^ 2 * gap) :=
      (by dsimp [C]; rw [hQ_eq]; congr 1; ring : C = Real.sqrt (12 * A ^ 2 * (ϕ₀ / 2))).trans_le
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hA_nn] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 hA_nn)
      (Real.sqrt_nonneg _))
  have hstep : ∀ t ≤ m, ‖seq t - prev t‖ ≤ C * s ^ t := fun t ht ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| (hsq t ht).trans_eq <| by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hQ_nn hϕ₀_nn), ← pow_mul, mul_comm t 2, pow_mul, hsq_s]
      ring
  have h28 : (C * s) / (1 - s) ≤ 28 * Ru := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hs_lt.le (Real.sqrt_nonneg _)) hgeom
      (by positivity) (by positivity)).trans <|
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le zero_le_one)
        (by positivity)).trans_eq (by dsimp [Ru]; ring)
  have h8 : β * C ≤ 8 * Ru := by
    have h1c : 1 ≤ 1 / c := (one_le_div hc_pos).mpr hc_lt
    have h8c : β * (7 / 2) ≤ 8 / c * Real.sqrt κ := by
      rw [show 8 / c = 8 * (1 / c) by ring]; nlinarith
    calc β * C ≤ β * (7 / 2 * A * Real.sqrt gap) := mul_le_mul_of_nonneg_left hC_le hβ_nn
      _ = (β * (7 / 2)) * (A * Real.sqrt gap) := by ring
      _ ≤ (8 / c * Real.sqrt κ) * (A * Real.sqrt gap) :=
          mul_le_mul_of_nonneg_right h8c (mul_nonneg hA_nn (Real.sqrt_nonneg _))
      _ = 8 * Ru := by dsimp [Ru]; ring
  have h0Rtot : 0 ≤ Rtot := le_trans (by positivity) h36
  have hx_28 : ‖seq m - x₀‖ ≤ 28 * Ru := (norm_sub_zero_le_of_geom hs_nn hs_lt
    (mul_nonneg (Real.sqrt_nonneg _) hs_nn) hseq₀ fun t ht ↦ by
      have h1 := hstep (t + 1) ht; rw [hprev t] at h1
      exact h1.trans_eq (by rw [pow_succ']; ring)).trans h28
  have hyx : ‖ext m - seq m‖ ≤ 8 * Ru := by
    rw [hext m, norm_smul, Real.norm_of_nonneg hβ_nn]
    linarith [mul_le_mul_of_nonneg_left ((hstep m le_rfl).trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) (pow_le_one₀ hs_nn hs_lt.le))) hβ_nn]
  have htri : ‖ext m - x₀‖ ≤ ‖ext m - seq m‖ + ‖seq m - x₀‖ := by
    rw [show ext m - x₀ = (ext m - seq m) + (seq m - x₀) by abel]; exact norm_add_le _ _
  have h36' : 36 * Ru ≤ Rtot := (le_of_eq (by dsimp [Ru]; ring)).trans h36
  exact ⟨((mem_paramBall_ofReal_iff h0Rtot).mpr (by linarith)).trans hR,
    ((mem_paramBall_ofReal_iff h0Rtot).mpr (by linarith)).trans hR⟩

/-- Generalized iterate-difference decay and ball invariance for any second-block update map
`g₂ : Euc d₁ → Euc d₂ → Euc d₂` satisfying the self-bounding inequality
`‖g₂ x u‖ ^ 2 ≤ 2 * G₁ ^ 2 * L₂ * (f (x, u) - fStar)` on `paramBall x₀ Rx × paramBall u₀ Ru`. -/
theorem nesterovGen_iter_diff_and_ball_bounds {d₁ d₂ dHat : ℕ} (hd₁ : 0 < d₁)
    {f : Euc d₁ × Euc d₂ → ℝ} {g : Euc dHat → ℝ} {h : Euc d₁ × Euc d₂ → Euc dHat}
    (g₂ : Euc d₁ → Euc d₂ → Euc d₂)
    {x₀ : Euc d₁} {Rx : ℝ≥0∞} {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ L₁ L₂ G₁ fStar c C₁ : ℝ}
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ) (hSmooth : IsPartialSmooth f u₀ Ru L₁)
    (hLoss : IsLossSmoothMatch f g h L₂ fStar) (hLip : IsSecondLipschitz h x₀ Rx u₀ Ru G₁)
    (hUniv : HasUniversalPartialMin f u₀ Ru fStar)
    (hg₂ : ∀ x ∈ paramBall x₀ Rx, ∀ u ∈ paramBall u₀ Ru,
      ‖g₂ x u‖ ^ 2 ≤ 2 * G₁ ^ 2 * L₂ * (f (x, u) - fStar))
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / 51) (hC₁ : 0 ≤ C₁)
    (hC₁_bound : 6 * C₁ * c ≤ 2) {kHat : ℕ} :
    let κ := conditionNumber L₁ μ; let η := c / L₁; let β := nesterovBeta κ c
    let r := c / (4 * Real.sqrt κ); let ϕ₀ := lyapunovGenPhi f g₂ η β κ c fStar x₀ u₀ 0
    G₁ ^ 4 ≤ C₁ * μ ^ 2 / (L₂ * (L₂ + 1) ^ 2) * ((1 - β) / (1 + β)) ^ 3 →
    (∀ k ≤ kHat,
      f (nesterovGenX f g₂ η β x₀ u₀ k, nesterovGenU f g₂ η β x₀ u₀ k) - fStar ≤
        (1 - r) ^ k * ϕ₀) →
    ENNReal.ofReal (36 / c * Real.sqrt κ * Real.sqrt (η * (L₂ + 1) / (1 - β)) *
      Real.sqrt (f (x₀, u₀) - fStar)) ≤ Rx →
    ENNReal.ofReal (36 / c * Real.sqrt κ *
      Real.sqrt (η * G₁ ^ 2 * L₂ * (L₂ + 1) * (1 + β) ^ 3 / (μ * β * (1 - β) ^ 3)) *
      Real.sqrt (f (x₀, u₀) - fStar)) ≤ Ru →
    ∀ k ≤ kHat + 1,
      nesterovGenX f g₂ η β x₀ u₀ k ∈ paramBall x₀ Rx ∧
      nesterovGenY f g₂ η β x₀ u₀ k ∈ paramBall x₀ Rx ∧
      nesterovGenU f g₂ η β x₀ u₀ k ∈ paramBall u₀ Ru ∧
      nesterovGenV f g₂ η β x₀ u₀ k ∈ paramBall u₀ Ru ∧
      ‖nesterovGenX f g₂ η β x₀ u₀ k - nesterovGenPrevX f g₂ η β x₀ u₀ k‖ ^ 2 ≤
        nesterovQ₂ η L₂ β * (1 - r) ^ k * ϕ₀ ∧
      ‖nesterovGenU f g₂ η β x₀ u₀ k - nesterovGenPrevU f g₂ η β x₀ u₀ k‖ ^ 2 ≤
        G₁ ^ 2 * nesterovQ₃ η μ L₂ β * (1 - r) ^ k * ϕ₀ := by
  intro κ η β r ϕ₀ hG₁ hgap hRx hRu_rad
  set x := nesterovGenX f g₂ η β x₀ u₀
  set px := nesterovGenPrevX f g₂ η β x₀ u₀
  set u := nesterovGenU f g₂ η β x₀ u₀
  set pu := nesterovGenPrevU f g₂ η β x₀ u₀
  obtain ⟨_, hL₁, hκ⟩ := hStrong.mu_le_and_one_le_conditionNumber hd₁ hSmooth
  have hμ := (isPartialStronglyConvex_iff.mp hStrong).1
  have hL₂_pos := hLoss.L₂_pos_of_partialStronglyConvex hd₁ hStrong
  have hsc_le : Real.sqrt c ≤ 4 / 11 := Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
  obtain ⟨hβ_ge, hβ_lt, _, hr_le, h1mβ_pos, _, _, _⟩ := nesterovBeta_bounds hκ hc_pos hsc_le
  have hβ_pos : 0 < β := by linarith
  have hη_pos : 0 < η := div_pos hc_pos hL₁
  have hQ₂_nn : 0 ≤ nesterovQ₂ η L₂ β := by rw [nesterovQ₂_def]; positivity
  have hQ₃_nn : 0 ≤ nesterovQ₃ η μ L₂ β := by rw [nesterovQ₃_def]; positivity
  have hϕ₀_le := lyapunovGenPhi_zero_le hd₁ g₂ hStrong hSmooth hUniv hc_pos hc_le x₀
  have hϕ₀_nn := lyapunovGenPhi_zero_nonneg hd₁ g₂ hStrong hSmooth hUniv hc_pos (by linarith) x₀
  obtain ⟨hs_lt, hgeom_c⟩ := geom_inv_sqrt_one_sub_le hκ hc_pos (by linarith)
  have h1mr_nn : 0 ≤ 1 - r := by linarith
  have hk_ge1 : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.mpr hκ
  have hAx_eq : nesterovQ₂ η L₂ β = 6 * (Real.sqrt (η * (L₂ + 1) / (1 - β))) ^ 2 := by
    rw [nesterovQ₂_def, Real.sq_sqrt (by positivity)]; ring
  have hAu_eq : G₁ ^ 2 * nesterovQ₃ η μ L₂ β =
      6 * (Real.sqrt (η * G₁ ^ 2 * L₂ * (L₂ + 1) * (1 + β) ^ 3 / (μ * β * (1 - β) ^ 3))) ^ 2 := by
    rw [nesterovQ₃_def, Real.sq_sqrt (by positivity)]; ring
  have hball_of : ∀ m, (∀ t ≤ m, ‖x t - px t‖ ^ 2 ≤ nesterovQ₂ η L₂ β * (1 - r) ^ t * ϕ₀) →
      (∀ t ≤ m, ‖u t - pu t‖ ^ 2 ≤ G₁ ^ 2 * nesterovQ₃ η μ L₂ β * (1 - r) ^ t * ϕ₀) →
      x m ∈ paramBall x₀ Rx ∧ nesterovGenY f g₂ η β x₀ u₀ m ∈ paramBall x₀ Rx ∧
      u m ∈ paramBall u₀ Ru ∧ nesterovGenV f g₂ η β x₀ u₀ m ∈ paramBall u₀ Ru := fun m hdx hdu ↦ by
    have hx := extrap_ball_from_sq h1mr_nn hs_lt hQ₂_nn hϕ₀_nn hϕ₀_le hβ_pos.le hβ_lt.le
      (Real.sqrt_nonneg _) hc_pos (by linarith) hk_ge1 hAx_eq hgeom_c
      (nesterovGenX_zero _ _ _ _ _ _) (nesterovGenPrevX_succ _ _ _ _ _ _)
      (nesterovGenY_sub_nesterovGenX_prev _ _ _ _ _ _) hdx le_rfl hRx
    have hu := extrap_ball_from_sq h1mr_nn hs_lt (mul_nonneg (sq_nonneg G₁) hQ₃_nn) hϕ₀_nn hϕ₀_le
      hβ_pos.le hβ_lt.le (Real.sqrt_nonneg _) hc_pos (by linarith) hk_ge1 hAu_eq hgeom_c
      (nesterovGenU_zero _ _ _ _ _ _) (nesterovGenPrevU_succ _ _ _ _ _ _)
      (nesterovGenV_sub_nesterovGenU_prev _ _ _ _ _ _) hdu le_rfl hRu_rad
    exact ⟨hx.1, hx.2, hu.1, hu.2⟩
  suffices hmain : ∀ m ≤ kHat + 1,
      (∀ t ≤ m, ‖x t - px t‖ ^ 2 ≤ nesterovQ₂ η L₂ β * (1 - r) ^ t * ϕ₀) ∧
      (∀ t ≤ m, ‖u t - pu t‖ ^ 2 ≤ G₁ ^ 2 * nesterovQ₃ η μ L₂ β * (1 - r) ^ t * ϕ₀) by
    intro k hk
    obtain ⟨hdx, hdu⟩ := hmain k hk
    obtain ⟨hx, hy, hu, hv⟩ := hball_of k hdx hdu
    exact ⟨hx, hy, hu, hv, hdx k le_rfl, hdu k le_rfl⟩
  intro m hm
  induction m with
  | zero =>
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩ <;> obtain rfl := Nat.le_zero.mp ht
    · dsimp only [x, px]
      simp only [nesterovGenX_zero, nesterovGenPrevX_zero, sub_self, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero, mul_one]
      positivity
    · dsimp only [u, pu]
      simp only [nesterovGenU_zero, nesterovGenPrevU_zero, sub_self, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero, mul_one]
      positivity
  | succ m ih =>
    have hm_le := Nat.succ_le_succ_iff.mp hm
    obtain ⟨hdx_ih, hdu_ih⟩ := ih (hm_le.trans (Nat.le_succ kHat))
    have hb := fun t (ht : t ≤ m) ↦
      hball_of t (fun s hs ↦ hdx_ih s (hs.trans ht)) (fun s hs ↦ hdu_ih s (hs.trans ht))
    have hdx_s := nesterovGen_dx_step_bound hd₁ hStrong hSmooth hLoss hLip hUniv g₂ hc_pos hsc_le
      hC₁ hC₁_bound hG₁ (hgap m hm_le) (hb m le_rfl).1 (hb m le_rfl).2.2.1 (hb m le_rfl).2.2.2
      (hdx_ih m le_rfl) (hdu_ih m le_rfl)
    have hdx_all : ∀ t ≤ m + 1, ‖x t - px t‖ ^ 2 ≤ nesterovQ₂ η L₂ β * (1 - r) ^ t * ϕ₀ :=
      fun t ht ↦ (Nat.lt_or_eq_of_le ht).elim (fun h ↦ hdx_ih t (Nat.lt_succ_iff.mp h))
        (fun h ↦ by subst h; simpa only [px, nesterovGenPrevX_succ] using hdx_s)
    have hdu_s := nesterovGen_du_step_bound hd₁ hStrong hSmooth hLoss hLip hUniv g₂ hg₂ hc_pos
      hsc_le (fun t ht ↦ (hb t ht).2.1) (fun t ht ↦ (hb t ht).2.2.2) hdx_all
    exact ⟨hdx_all, fun t ht ↦ (Nat.lt_or_eq_of_le ht).elim
      (fun h ↦ hdu_ih t (Nat.lt_succ_iff.mp h))
      (fun h ↦ by subst h; simpa only [pu, nesterovGenPrevU_succ] using hdu_s)⟩

/-- Lemma 5 / Lemma 9 (`\label{lem:xu_iter_bound}` / `\label{lem:xu_iter_bound_ext}`): assuming
objective gap decay up to `kHat`, the `G₁⁴` bound, and Theorem 3's ball lower bounds, every iterate
`(x_k, y_k, u_k, v_k)` for `k ≤ kHat + 1` stays in `paramBall x₀ Rx × paramBall u₀ Ru` and
satisfies the iterate-difference decay bounds. -/
theorem nesterov_iter_diff_and_ball_bounds {d₁ d₂ dHat : ℕ} (hd₁ : 0 < d₁)
    {f : Euc d₁ × Euc d₂ → ℝ} {g : Euc dHat → ℝ} {h : Euc d₁ × Euc d₂ → Euc dHat}
    {x₀ : Euc d₁} {Rx : ℝ≥0∞} {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ L₁ L₂ G₁ fStar c C₁ : ℝ}
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ) (hSmooth : IsPartialSmooth f u₀ Ru L₁)
    (hLoss : IsLossSmoothMatch f g h L₂ fStar) (hLip : IsSecondLipschitz h x₀ Rx u₀ Ru G₁)
    (hUniv : HasUniversalPartialMin f u₀ Ru fStar) (hRu : 0 < Ru ∨ d₂ = 0)
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / 51) (hC₁ : 0 ≤ C₁)
    (hC₁_bound : 6 * C₁ * c ≤ 2) {kHat : ℕ} :
    let κ := conditionNumber L₁ μ; let η := c / L₁; let β := nesterovBeta κ c
    let r := c / (4 * Real.sqrt κ); let ϕ₀ := lyapunovPhi f η β κ c fStar x₀ u₀ 0
    G₁ ^ 4 ≤ C₁ * μ ^ 2 / (L₂ * (L₂ + 1) ^ 2) * ((1 - β) / (1 + β)) ^ 3 →
    (∀ k ≤ kHat, f (nesterovX f η β x₀ u₀ k, nesterovU f η β x₀ u₀ k) - fStar ≤ (1 - r) ^ k * ϕ₀) →
    ENNReal.ofReal (36 / c * Real.sqrt κ * Real.sqrt (η * (L₂ + 1) / (1 - β)) *
      Real.sqrt (f (x₀, u₀) - fStar)) ≤ Rx →
    ENNReal.ofReal (36 / c * Real.sqrt κ *
      Real.sqrt (η * G₁ ^ 2 * L₂ * (L₂ + 1) * (1 + β) ^ 3 / (μ * β * (1 - β) ^ 3)) *
      Real.sqrt (f (x₀, u₀) - fStar)) ≤ Ru →
    ∀ k ≤ kHat + 1,
      nesterovX f η β x₀ u₀ k ∈ paramBall x₀ Rx ∧ nesterovY f η β x₀ u₀ k ∈ paramBall x₀ Rx ∧
      nesterovU f η β x₀ u₀ k ∈ paramBall u₀ Ru ∧ nesterovV f η β x₀ u₀ k ∈ paramBall u₀ Ru ∧
      ‖nesterovX f η β x₀ u₀ k - nesterovPrevX f η β x₀ u₀ k‖ ^ 2 ≤
        nesterovQ₂ η L₂ β * (1 - r) ^ k * ϕ₀ ∧
      ‖nesterovU f η β x₀ u₀ k - nesterovPrevU f η β x₀ u₀ k‖ ^ 2 ≤
        G₁ ^ 2 * nesterovQ₃ η μ L₂ β * (1 - r) ^ k * ϕ₀ := by
  simpa only [nesterovGenX_grad₂_eq, nesterovGenY_grad₂_eq, nesterovGenU_grad₂_eq,
    nesterovGenV_grad₂_eq, nesterovGenPrevX_grad₂_eq, nesterovGenPrevU_grad₂_eq,
    lyapunovGenPhi_grad₂_eq] using
    nesterovGen_iter_diff_and_ball_bounds hd₁ (grad₂ f) hStrong hSmooth hLoss hLip hUniv
      (fun x hx u hu ↦ norm_grad₂_sq_le hLoss hLip hRu hx hu) hc_pos hc_le hC₁ hC₁_bound

private lemma shifted_quad_setup (G₁ : ℝ) (Rx Ru : ℝ≥0∞) (x₀ : Euc 1) :
    let g : Euc 1 → ℝ := fun s ↦ ‖s‖ ^ 2 / 2
    let h : Euc 1 × Euc 1 → Euc 1 := fun p ↦ p.1 + G₁ • p.2
    let f : Euc 1 × Euc 1 → ℝ := fun p ↦ g (h p)
    (∀ x u, grad₁ f x u = x + G₁ • u) ∧ (∀ x u, grad₂ f x u = G₁ • (x + G₁ • u)) ∧
      IsPartialStronglyConvex f 0 Ru 1 ∧ IsPartialSmooth f 0 Ru 1 ∧
      IsLossSmoothMatch f g h 1 0 ∧ IsSecondLipschitz h x₀ Rx 0 Ru |G₁| ∧
      IsFirstGradSecondLipschitz f x₀ Rx 0 Ru |G₁| ∧ HasUniversalPartialMin f 0 Ru 0 := by
  intro g h f
  have hsm := TauCeti.hasLipschitzGrad_half_norm_sq (E := Euc 1)
  have hgrad_g : gradient g = id := funext fun s ↦ HasGradientAt.gradient <|
    hasGradientAt_iff_hasFDerivAt.mpr <| (hsm.hasFDerivAt s).congr_fderiv
      (by ext v; rfl : innerSL ℝ s = InnerProductSpace.toDual ℝ (Euc 1) s)
  have hg₁ : ∀ x u, grad₁ f x u = x + G₁ • u := fun x u ↦ by
    have haff : HasFDerivAt (fun x' : Euc 1 ↦ x' + G₁ • u)
        (ContinuousLinearMap.id ℝ (Euc 1)) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).add_const (G₁ • u)
    have hcomp := (hsm.hasFDerivAt (x + G₁ • u)).comp x haff
    exact grad₁_eq_of_hasFDerivAt (hcomp.congr_fderiv (by ext v; simp))
  have hg₂ : ∀ x u, grad₂ f x u = G₁ • (x + G₁ • u) := fun x u ↦ by
    have haff : HasFDerivAt (fun u' : Euc 1 ↦ x + G₁ • u')
        (G₁ • ContinuousLinearMap.id ℝ (Euc 1)) u :=
      ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul G₁).const_add x
    have hcomp := (hsm.hasFDerivAt (x + G₁ • u)).comp u haff
    exact grad₂_eq_of_hasFDerivAt (hcomp.congr_fderiv (by ext v; simp))
  have hquad : ∀ x y u, f (y, u) = f (x, u) + ⟪grad₁ f x u, y - x⟫_ℝ + 1 / 2 * ‖y - x‖ ^ 2 :=
    fun x y u ↦ by
      rw [hg₁ x u]; dsimp only [f, g, h]
      rw [show y + G₁ • u = (x + G₁ • u) + (y - x) by abel, norm_add_sq_real]; ring
  have hsub_lip : ∀ x u v : Euc 1, ‖(x + G₁ • u) - (x + G₁ • v)‖ ≤ |G₁| * ‖u - v‖ := fun x u v ↦ by
    rw [show (x + G₁ • u) - (x + G₁ • v) = G₁ • (u - v) by rw [smul_sub]; abel,
      norm_smul, Real.norm_eq_abs]
  refine ⟨hg₁, hg₂, isPartialStronglyConvex_iff.mpr ⟨zero_lt_one, fun u _ x y ↦ (hquad x y u).ge⟩,
    isPartialSmooth_iff.mpr ⟨zero_le_one, fun u _ x y ↦ (hquad x y u).le⟩,
    isLossSmoothMatch_iff.mpr ⟨fun _ _ ↦ rfl, hgrad_g ▸ hsm,
      ⟨fun _ ⟨s, hs⟩ ↦ hs ▸ by dsimp [g]; positivity, fun b hb ↦ by simpa [g] using hb ⟨0, rfl⟩⟩,
      ⟨fun _ ⟨p, hp⟩ ↦ hp ▸ by dsimp [f, g]; positivity,
        fun b hb ↦ by simpa [f, g, h] using hb ⟨(0, 0), rfl⟩⟩⟩,
    isSecondLipschitz_iff.mpr ⟨abs_nonneg G₁, fun x _ u _ v _ ↦ hsub_lip x u v⟩,
    isFirstGradSecondLipschitz_iff.mpr
      ⟨abs_nonneg G₁, fun x _ u _ v _ ↦ by rw [hg₁ x u, hg₁ x v]; exact hsub_lip x u v⟩,
    hasUniversalPartialMin_of_eq_fStar (fun _ _ ↦ by dsimp [f, g]; positivity)
      (fun u _ ↦ ⟨-(G₁ • u), by simp [f, g, h]⟩)⟩

/-- Errata counterexample for Lemma 9 (`\label{lem:xu_iter_bound_ext}`, `main.tex` line 989):
omitting the `1/2` exponent on the parenthesized `G₁²` factor in the lower bound for `Ru` yields a
radius strictly smaller than `‖u₁ - u₀‖` on the 1D quadratic `f(x, u) = ‖x + G₁ • u‖² / 2`. -/
theorem errata_lem9_missing_sqrt_Ru :
    let G₁ : ℝ := (1 / 10 : ℝ) ^ 16
    let c : ℝ := (1 / 20 : ℝ) ^ 4
    let g : Euc 1 → ℝ := fun s ↦ ‖s‖ ^ 2 / 2
    let h : Euc 1 × Euc 1 → Euc 1 := fun p ↦ p.1 + G₁ • p.2
    let f : Euc 1 × Euc 1 → ℝ := fun p ↦ g (h p)
    let x₀ : Euc 1 := EuclideanSpace.single 0 1
    let u₀ : Euc 1 := 0
    let β := nesterovBeta (conditionNumber 1 1) c
    let Ru_lem9 : ℝ := 18 / c * Real.sqrt (conditionNumber 1 1) *
      (6 * c * G₁ ^ 2 * 1 * (1 + 1) * (1 + β) ^ 3 / (1 * β * (1 - β) ^ 3)) *
      Real.sqrt (f (x₀, u₀) - 0)
    let Ru := ENNReal.ofReal Ru_lem9
    (IsPartialStronglyConvex f u₀ Ru 1 ∧ IsPartialSmooth f u₀ Ru 1 ∧ IsLossSmoothMatch f g h 1 0 ∧
      IsSecondLipschitz h x₀ ⊤ u₀ Ru G₁ ∧ IsFirstGradSecondLipschitz f x₀ ⊤ u₀ Ru G₁ ∧
      HasUniversalPartialMin f u₀ Ru 0 ∧ 0 < Ru ∧
      G₁ ^ 4 ≤ (1 / 10 : ℝ) ^ 8 * 1 ^ 2 / (1 * (1 + 1) ^ 2) * ((1 - β) / (1 + β)) ^ 3 ∧
      G₁ ^ 2 * G₁ ^ 2 ≤ (1 / 10 : ℝ) ^ 10 * 1 ^ 3 /
        (1 * (1 + 1) * Real.sqrt (conditionNumber 1 1)) * ((1 - β) / (1 + β)) ^ 2) ∧
      nesterovU f c β x₀ u₀ 1 ∉ paramBall u₀ Ru := by
  intro G₁ c g h f x₀ u₀ β Ru_lem9 Ru
  obtain ⟨_, hg₂, hS, hSm, hL, hLip, hGLip, hU⟩ := shifted_quad_setup G₁ ⊤ Ru x₀
  rw [abs_of_pos (by positivity : 0 < G₁)] at hLip hGLip
  have hκ1 : conditionNumber (1 : ℝ) 1 = 1 := by rw [conditionNumber_def]; norm_num
  have hsc : Real.sqrt c = 1 / 400 := by
    rw [show c = (1 / 400 : ℝ) ^ 2 by norm_num [c], Real.sqrt_sq (by norm_num)]
  have hβ_val : β = 1599 / 1607 := by
    dsimp only [β]; rw [nesterovBeta_def, hκ1, Real.sqrt_one, hsc]; norm_num
  have hf₀ : f (x₀, u₀) - 0 = 1 / 2 := by
    dsimp only [f, g, h, u₀]
    rw [smul_zero, add_zero, sub_zero, show ‖x₀‖ = 1 by simp [x₀]]; norm_num
  have hRu_val : 0 < Ru_lem9 := by
    dsimp only [Ru_lem9]; rw [hκ1, Real.sqrt_one, hβ_val, hf₀]; positivity
  refine ⟨⟨hS, hSm, hL, hLip, hGLip, hU, ENNReal.ofReal_pos.mpr hRu_val,
    by rw [hβ_val]; norm_num [G₁], by rw [hκ1, Real.sqrt_one, hβ_val]; norm_num [G₁]⟩, ?_⟩
  rw [mem_paramBall_ofReal_iff hRu_val.le, nesterovU_succ, nesterovV_zero, nesterovY_zero, hg₂,
    show u₀ - c • (G₁ • (x₀ + G₁ • u₀)) - u₀ = -(c * G₁) • x₀ by
      simp only [u₀, smul_zero, add_zero, sub_zero, zero_sub, smul_smul, neg_smul],
    norm_smul, Real.norm_eq_abs, show ‖x₀‖ = 1 by simp [x₀], mul_one,
    abs_neg, abs_of_pos (by positivity : 0 < c * G₁)]
  have hf_sqrt : Real.sqrt (f (x₀, u₀) - 0) < 3 / 4 := by
    rw [hf₀]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hRu_lt : Ru_lem9 < c * G₁ := by
    dsimp only [Ru_lem9]; rw [hκ1, Real.sqrt_one, hβ_val]
    have hconst : (18 / c * 1 * (6 * c * G₁ ^ 2 * 1 * (1 + 1) * (1 + 1599 / 1607 : ℝ) ^ 3 /
        (1 * (1599 / 1607) * (1 - 1599 / 1607) ^ 3))) * (3 / 4) < c * G₁ := by norm_num [c, G₁]
    nlinarith [hf_sqrt, show 0 ≤ 18 / c * 1 * (6 * c * G₁ ^ 2 * 1 * (1 + 1) *
      (1 + 1599 / 1607 : ℝ) ^ 3 / (1 * (1599 / 1607) * (1 - 1599 / 1607) ^ 3)) by positivity]
  linarith

end Papers.arxiv_2306_08109
