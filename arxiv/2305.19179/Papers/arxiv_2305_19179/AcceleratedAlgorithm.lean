module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damien Scieur, "Adaptive Quasi-Newton and
   Anderson Acceleration Framework with Explicit Global (Accelerated) Convergence Rates",
   arXiv:2305.19179 (v2), https://arxiv.org/abs/2305.19179. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19179.AcceleratedSubroutine
public import Papers.arxiv_2305_19179.ConvergenceRates

/-!
# Estimate-Sequence Recursion and Accelerated Subroutine Step

Formalization under standard Lean axioms of the accelerated estimate-sequence weights,
estimate-sequence invariant (Proposition 14 in `missingproofs.tex:552-669`), and
single accelerated backtracking subroutine step (Algorithm 6 in
`accelerated_algorithm_full.tex:21-42`, Proposition 13 in
`missingproofs.tex:529-550`) for Damien Scieur, *Adaptive Quasi-Newton and Anderson Acceleration
Framework with Explicit Global (Accelerated) Convergence Rates* (`arXiv:2305.19179v2`).
Outer loop termination, parameter bounds (Proposition 15), and the accelerated rate
(Theorem 8) live in `AcceleratedTrajectory.lean` and `AcceleratedRates.lean`.

## Main declarations

* `accelStepWeight`, `accelCumWeight`, `accelMixBeta`: estimate-sequence weights
  `b_t = (t+1)(t+2)/2`, `B_t = t(t+1)(t+2)/6`, and `β_t = 3/(t+3)`.
* `accelLinConst`, `accelLinVec`, `accelPhi`, `accelTilLam1`, `accelTilLam2`, `accelPhiTrial`:
  affine estimate sequence `φ_t(v)` and initial quadratic/cubic remainder coefficients
  `\tilde λ^{(1)}, \tilde λ^{(2)}`.
* `recursion_phi_step_trial`, `recursion_phi_step`, `recursion_phi_step_b_succ`, `recursion_phi`:
  single-step and inductive estimate-sequence invariants (Proposition 14).
* `AccelSubroutineStep`, `accelSubroutineStep_pos_M`, `accelSubroutineStep_bound`,
  `exists_accelSubroutineStep`: single backtracking subroutine step and smoothness bound
  `M_out < max (2 * M_in) (4 * L)`.

## Source notes

* `accelerated_algorithm_full.tex:52,57` double-counts `f(x_1)` in `ℓ_1`, and
  `accelerated_algorithm_full.tex:74,76` / `missingproofs.tex:555` write `b_{t+1}/B_t` thresholds
  instead of the `(b_t, B_{t+1})` thresholds derived in `missingproofs.tex:646,665`
  (`b_t^3 / B_{t+1}^2` and `b_t^2 / (2 B_{t+1})`). `recursion_phi_step` proves the
  `(b_t, B_{t+1})` version and `recursion_phi_step_b_succ` deduces the `(b_{t+1}, B_t)` variant.
* `missingproofs.tex:564` misprints `\nabla f` for `\nabla^2 f` in `\tilde λ^{(1)}`;
  `accelTilLam1` uses `hessianMatrix f x₀`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_19179

open Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

section EstimateSequenceWeights

/-- Estimate-sequence step weight `b_t = (t + 1)(t + 2) / 2` (`accelerated_algorithm_full.tex:56`,
`missingproofs.tex:362`). -/
def accelStepWeight (t : ℕ) : ℝ := ((t : ℝ) + 1) * ((t : ℝ) + 2) / 2

/-- Cumulative weight `B_t = t(t + 1)(t + 2) / 6` (`accelerated_algorithm_full.tex:56`,
`missingproofs.tex:361`). -/
def accelCumWeight (t : ℕ) : ℝ := (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) / 6

/-- Extrapolation weight `β_t = 3 / (t + 3)` (`accelerated_algorithm_full.tex:56`,
`missingproofs.tex:367`). -/
def accelMixBeta (t : ℕ) : ℝ := 3 / ((t : ℝ) + 3)

theorem accelStepWeight_def (t : ℕ) :
    accelStepWeight t = ((t : ℝ) + 1) * ((t : ℝ) + 2) / 2 := by with_unfolding_all rfl

theorem accelCumWeight_def (t : ℕ) :
    accelCumWeight t = (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) / 6 := by with_unfolding_all rfl

theorem accelMixBeta_def (t : ℕ) :
    accelMixBeta t = 3 / ((t : ℝ) + 3) := by with_unfolding_all rfl

@[simp]
theorem accelCumWeight_zero : accelCumWeight 0 = 0 := by simp [accelCumWeight_def]

@[simp]
theorem accelCumWeight_one : accelCumWeight 1 = 1 := by simp [accelCumWeight_def]; norm_num

@[simp]
theorem accelStepWeight_zero : accelStepWeight 0 = 1 := by simp [accelStepWeight_def]

theorem accelStepWeight_pos (t : ℕ) : 0 < accelStepWeight t := by
  rw [accelStepWeight_def]; positivity

theorem accelCumWeight_nonneg (t : ℕ) : 0 ≤ accelCumWeight t := by
  rw [accelCumWeight_def]; positivity

theorem accelCumWeight_pos {t : ℕ} (ht : 1 ≤ t) : 0 < accelCumWeight t := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  rw [accelCumWeight_def]; positivity

theorem accelCumWeight_succ (t : ℕ) :
    accelCumWeight (t + 1) = accelCumWeight t + accelStepWeight t := by
  rw [accelCumWeight_def, accelCumWeight_def, accelStepWeight_def]; push_cast; ring

theorem accelMixBeta_eq_div (t : ℕ) :
    accelMixBeta t = accelStepWeight t / accelCumWeight (t + 1) := by
  have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have ht2 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  have ht3 : (0 : ℝ) < (t : ℝ) + 3 := by positivity
  rw [accelMixBeta_def, accelStepWeight_def, accelCumWeight_def]
  push_cast; field_simp [ht1.ne', ht2.ne', ht3.ne']; ring

theorem one_sub_accelMixBeta (t : ℕ) :
    1 - accelMixBeta t = accelCumWeight t / accelCumWeight (t + 1) := by
  have hB : accelCumWeight (t + 1) ≠ 0 := (accelCumWeight_pos (Nat.succ_pos t)).ne'
  rw [accelMixBeta_eq_div, one_sub_div hB, accelCumWeight_succ t]; ring

theorem accelMixBeta_mem_Icc (t : ℕ) : accelMixBeta t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [accelMixBeta_def]
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  linarith only [Nat.cast_nonneg (α := ℝ) t]

theorem accelStepWeight_div_cumWeight {t : ℕ} (ht : 1 ≤ t) :
    accelStepWeight t / accelCumWeight t = 3 / (t : ℝ) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have ht2 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  rw [accelStepWeight_def, accelCumWeight_def]; field_simp [ht_pos.ne', ht1.ne', ht2.ne']; ring

theorem accelStepWeight_sq_div_cumWeight_succ_mono {i t : ℕ} (hit : i ≤ t) :
    accelStepWeight i ^ 2 / accelCumWeight (i + 1) ≤
      accelStepWeight t ^ 2 / accelCumWeight (t + 1) := by
  have hi3 : (0 : ℝ) < (i : ℝ) + 3 := by positivity
  have ht3 : (0 : ℝ) < (t : ℝ) + 3 := by positivity
  have hid : ∀ j : ℕ, accelStepWeight j ^ 2 / accelCumWeight (j + 1) =
      (3 / 2) * (((j : ℝ) + 1) * ((j : ℝ) + 2) / ((j : ℝ) + 3)) := fun j ↦ by
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hj3 : (0 : ℝ) < (j : ℝ) + 3 := by positivity
    rw [accelStepWeight_def, accelCumWeight_def]; push_cast
    field_simp [hj1.ne', hj2.ne', hj3.ne']; ring
  rw [hid i, hid t]
  refine mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hi3 ht3).mpr ?_) (by norm_num)
  have hit_r : (i : ℝ) ≤ t := Nat.cast_le.mpr hit
  have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hdiff : ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((i : ℝ) + 3) -
      ((i : ℝ) + 1) * ((i : ℝ) + 2) * ((t : ℝ) + 3) =
      ((t : ℝ) - i) * ((i : ℝ) ^ 2 + 6 * i + 7) + ((t : ℝ) - i) ^ 2 * ((i : ℝ) + 3) := by ring
  nlinarith only [hit_r, hi_nn, hdiff, sq_nonneg ((t : ℝ) - i)]

theorem accelStepWeight_cube_div_cumWeight_succ_sq_le (t : ℕ) :
    accelStepWeight t ^ 3 / accelCumWeight (t + 1) ^ 2 ≤ 9 / 2 := by
  have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have ht2 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  have ht3 : (0 : ℝ) < (t : ℝ) + 3 := by positivity
  have heq : accelStepWeight t ^ 3 / accelCumWeight (t + 1) ^ 2 =
      (9 / 2) * (((t : ℝ) + 1) * ((t : ℝ) + 2) / ((t : ℝ) + 3) ^ 2) := by
    rw [accelStepWeight_def, accelCumWeight_def]; push_cast
    field_simp [ht1.ne', ht2.ne', ht3.ne']; ring
  rw [heq]
  have hle : ((t : ℝ) + 1) * ((t : ℝ) + 2) ≤ ((t : ℝ) + 3) ^ 2 := by
    have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t; nlinarith only [ht_nn]
  simpa using mul_le_mul_of_nonneg_left ((div_le_one (sq_pos_of_pos ht3)).mpr hle)
    (by norm_num : (0 : ℝ) ≤ 9 / 2)

theorem accelStepWeight_le_succ (t : ℕ) : accelStepWeight t ≤ accelStepWeight (t + 1) := by
  rw [accelStepWeight_def, accelStepWeight_def]; push_cast
  have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t; nlinarith only [ht_nn]

theorem accelCumWeight_le_succ (t : ℕ) : accelCumWeight t ≤ accelCumWeight (t + 1) := by
  rw [accelCumWeight_succ]; linarith only [accelStepWeight_pos t]

theorem one_div_mul_three_add_le_four_div_sq {t : ℕ} (ht : 1 ≤ t) :
    1 / ((t : ℝ) * ((t : ℝ) + 3)) ≤ 4 / ((t : ℝ) + 3) ^ 2 := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < t := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [ht1, ht_pos]

theorem one_div_prod_three_le {t : ℕ} (ht : 1 ≤ t) :
    1 / ((t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) ≤ (32 / 3) / ((t : ℝ) + 3) ^ 3 := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < t := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : 0 ≤ (t : ℝ) - 1 := sub_nonneg.mpr ht1
  have hid : (32 / 3 : ℝ) * ((t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) - ((t : ℝ) + 3) ^ 3 =
      ((t : ℝ) - 1) ^ 3 * (29 / 3) + 52 * ((t : ℝ) - 1) ^ 2 + (208 / 3) * ((t : ℝ) - 1) := by
    ring
  nlinarith only [hid, pow_nonneg hs 3, sq_nonneg ((t : ℝ) - 1), hs]

end EstimateSequenceWeights

section EstimateSequenceRecursion

variable {d N : ℕ}

/-- Constant term `ℓ_t^(0)` of the accelerated estimate sequence (`missingproofs.tex:355-356`),
initialized at `ℓ_1^(0) = f (x 1)` and updated at `t + 1 ≥ 2` by
`b_t * (f (x (t + 1)) - ⟪∇f (x (t + 1)), x (t + 1)⟫)`. -/
@[expose]
def accelLinConst (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → ℝ
  | 0 => f (x 1)
  | 1 => f (x 1)
  | t + 2 => accelLinConst f x (t + 1) +
      accelStepWeight (t + 1) * (f (x (t + 2)) - ⟪gradient f (x (t + 2)), x (t + 2)⟫_ℝ)

/-- Linear slope `ℓ_t^(1)` of the accelerated estimate sequence (`missingproofs.tex:355-356`),
initialized at `ℓ_1^(1) = 0` and updated at `t + 1 ≥ 2` by `b_t • ∇f (x (t + 1))`. -/
@[expose]
def accelLinVec (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | 1 => 0
  | t + 2 => accelLinVec f x (t + 1) + accelStepWeight (t + 1) • gradient f (x (t + 2))

theorem accelLinConst_one (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    accelLinConst f x 1 = f (x 1) := by with_unfolding_all rfl

theorem accelLinVec_one (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    accelLinVec f x 1 = 0 := by with_unfolding_all rfl

theorem accelLinConst_succ {t : ℕ} (ht : 1 ≤ t) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    accelLinConst f x (t + 1) = accelLinConst f x t +
      accelStepWeight t * (f (x (t + 1)) - ⟪gradient f (x (t + 1)), x (t + 1)⟫_ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt ht); rfl

theorem accelLinVec_succ {t : ℕ} (ht : 1 ≤ t) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    accelLinVec f x (t + 1) = accelLinVec f x t + accelStepWeight t • gradient f (x (t + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt ht); rfl

/-- Estimate-sequence function `φ_t(v)` (`missingproofs.tex:356`). -/
@[expose]
def accelPhi (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (lam₁ lam₂ : ℝ) (t : ℕ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  accelObj (x 0) (accelLinConst f x t) (accelLinVec f x t) lam₁ lam₂ v

theorem accelPhi_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (lam₁ lam₂ : ℝ) (t : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    accelPhi f x lam₁ lam₂ t v =
      accelObj (x 0) (accelLinConst f x t) (accelLinVec f x t) lam₁ lam₂ v := by
  with_unfolding_all rfl

theorem accelPhi_one (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (lam₁ lam₂ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    accelPhi f x lam₁ lam₂ 1 v =
      f (x 1) + (lam₁ / 2) * ‖v - x 0‖ ^ 2 + (lam₂ / 6) * ‖v - x 0‖ ^ 3 := by
  simp [accelPhi_def, accelObj_apply, accelLinConst_one, accelLinVec_one]

theorem accelPhi_succ {t : ℕ} (ht : 1 ≤ t) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (lam₁ lam₂ lam₁' lam₂' : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    accelPhi f x lam₁' lam₂' (t + 1) v =
      accelPhi f x lam₁ lam₂ t v +
        accelStepWeight t * (f (x (t + 1)) + ⟪gradient f (x (t + 1)), v - x (t + 1)⟫_ℝ) +
        ((lam₁' - lam₁) / 2) * ‖v - x 0‖ ^ 2 + ((lam₂' - lam₂) / 6) * ‖v - x 0‖ ^ 3 := by
  rw [accelPhi_def, accelPhi_def, accelObj_apply, accelObj_apply, accelLinConst_succ ht,
    accelLinVec_succ ht, inner_add_left, real_inner_smul_left, inner_sub_right]
  ring

theorem accelPhi_mono_lam (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    {lam₁ lam₂ lam₁' lam₂' : ℝ} (h1 : lam₁ ≤ lam₁') (h2 : lam₂ ≤ lam₂') (t : ℕ)
    (v : EuclideanSpace ℝ (Fin d)) :
    accelPhi f x lam₁ lam₂ t v ≤ accelPhi f x lam₁' lam₂' t v := by
  rw [accelPhi_def, accelPhi_def, accelObj_apply, accelObj_apply]
  have hq : (lam₁ / 2) * ‖v - x 0‖ ^ 2 ≤ (lam₁' / 2) * ‖v - x 0‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 zero_le_two) (sq_nonneg _)
  have hc : (lam₂ / 6) * ‖v - x 0‖ ^ 3 ≤ (lam₂' / 6) * ‖v - x 0‖ ^ 3 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 6))
      (pow_nonneg (norm_nonneg _) 3)
  linarith only [hq, hc]

/-- Initial quadratic error coefficient `\tilde λ^{(1)}` (`ms.tex:449`, `missingproofs.tex:564`
with `\nabla^2 f` restored). -/
def accelTilLam1 (f : EuclideanSpace ℝ (Fin d) → ℝ) (D₀ : Matrix (Fin d) (Fin N) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (L δ κ M₁ : ℝ) : ℝ :=
  (δ / 2) * (L * κ + M₁ * κ ^ 2) +
    ‖hessianMatrix f x₀ - gramProj D₀ * hessianMatrix f x₀ * gramProj D₀‖

theorem accelTilLam1_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (D₀ : Matrix (Fin d) (Fin N) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (L δ κ M₁ : ℝ) :
    accelTilLam1 f D₀ x₀ L δ κ M₁ =
      (δ / 2) * (L * κ + M₁ * κ ^ 2) +
        ‖hessianMatrix f x₀ - gramProj D₀ * hessianMatrix f x₀ * gramProj D₀‖ := by
  with_unfolding_all rfl

theorem accelTilLam1_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ) (D₀ : Matrix (Fin d) (Fin N) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {L δ κ M₁ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hκ : 0 ≤ κ)
    (hM₁ : 0 ≤ M₁) : 0 ≤ accelTilLam1 f D₀ x₀ L δ κ M₁ := by
  rw [accelTilLam1_def]; positivity

/-- Initial cubic error coefficient `\tilde λ^{(2)} = M_1 + L` (`ms.tex:450`,
`missingproofs.tex:564`). -/
def accelTilLam2 (L M₁ : ℝ) : ℝ := M₁ + L

theorem accelTilLam2_def (L M₁ : ℝ) : accelTilLam2 L M₁ = M₁ + L := by with_unfolding_all rfl

/-- Base-case (`t = 1`) upper bound for Proposition 14 (`missingproofs.tex:572-581`)
derived from `global_lower_bound_xplus`. -/
theorem accelPhi_upper_one {L M₁ δ κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {y₀ z₀ : Fin N → EuclideanSpace ℝ (Fin d)} {α₀ : EuclideanSpace ℝ (Fin N)}
    (hP₀ : ReqProjectorGrad f (dirMatrix y₀ z₀) (x 0))
    (hε₀ : ReqBoundedEpsilon (dirMatrix y₀ z₀) (errorVector y₀ z₀ (x 0)) δ)
    (hκ₀ : ReqBoundedCond (dirMatrix y₀ z₀) κ) (hM₁ : 0 ≤ M₁)
    (hacc₀ : BacktrackAccept f y₀ z₀ (x 0) M₁ α₀ (x 1))
    (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    accelPhi f x lam₁ lam₂ 1 w ≤
      accelCumWeight 1 * f w + ((lam₁ + accelTilLam1 f (dirMatrix y₀ z₀) (x 0) L δ κ M₁) / 2) *
          ‖w - x 0‖ ^ 2 +
        ((lam₂ + accelTilLam2 L M₁) / 6) * ‖w - x 0‖ ^ 3 := by
  have hglb := global_lower_bound_xplus hf hP₀ hε₀ hκ₀ hM₁
    (backtrackAccept_iff.mp hacc₀).2.2 (backtrackAccept_iff.mp hacc₀).2.1 w
  dsimp only at hglb
  rw [accelPhi_one, accelCumWeight_one, one_mul, accelTilLam1_def, accelTilLam2_def]
  linarith only [hglb]

/-- Inductive step for the upper bound in Proposition 14 (`missingproofs.tex:560`). -/
theorem accelPhi_upper_step {t : ℕ} (ht : 1 ≤ t) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ Set.univ f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {lam₁ lam₂ lam₁' lam₂' til₁ til₂ : ℝ}
    (hup : ∀ w, accelPhi f x lam₁ lam₂ t w ≤
      accelCumWeight t * f w + ((lam₁ + til₁) / 2) * ‖w - x 0‖ ^ 2 +
        ((lam₂ + til₂) / 6) * ‖w - x 0‖ ^ 3)
    (w : EuclideanSpace ℝ (Fin d)) :
    accelPhi f x lam₁' lam₂' (t + 1) w ≤
      accelCumWeight (t + 1) * f w + ((lam₁' + til₁) / 2) * ‖w - x 0‖ ^ 2 +
        ((lam₂' + til₂) / 6) * ‖w - x 0‖ ^ 3 := by
  have hconv_step : f (x (t + 1)) + ⟪gradient f (x (t + 1)), w - x (t + 1)⟫_ℝ ≤ f w := by
    have hf_fderiv : HasFDerivAt f (innerSL ℝ (gradient f (x (t + 1)))) (x (t + 1)) :=
      (hasGradientAt_iff_hasFDerivAt.mp (hf_diff (x (t + 1))).hasGradientAt).congr_fderiv
        (by ext v; simp)
    exact hf_conv.add_inner_le_of_hasFDerivAt hf_fderiv w
  have hmul := mul_le_mul_of_nonneg_left hconv_step (accelStepWeight_pos t).le
  rw [accelPhi_succ ht f x lam₁ lam₂ lam₁' lam₂' w, accelCumWeight_succ t]
  linarith only [hup w, hmul]

private lemma breg_young_cube {a c r : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hr : 0 ≤ r) :
    a * r ≤ (c / 12) * r ^ 3 + (4 / (3 * Real.sqrt c)) * a ^ ((3 : ℝ) / 2) := by
  let s : ℝ := Real.sqrt (4 * a / c)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 4 * a / c := Real.sq_sqrt (by positivity)
  have has : (c / 4) * s ^ 2 = a := by rw [hs2]; field_simp [hc.ne']
  have hcubes : (c / 6) * s ^ 3 = (4 / (3 * Real.sqrt c)) * a ^ ((3 : ℝ) / 2) := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp [s]
    · have ha32 : (a ^ ((3 : ℝ) / 2)) ^ 2 = a ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le,
          show ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      have hs3_sq : (s ^ 3) ^ 2 = (4 * a / c) ^ 3 := by
        rw [← pow_mul, mul_comm 3 2, pow_mul, hs2]
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      simp only [mul_pow, div_pow, hs3_sq, ha32, Real.sq_sqrt hc.le]
      field_simp [hc.ne']; ring
  have hpoly : 0 ≤ (c / 12) * (r - s) ^ 2 * (r + 2 * s) := by positivity
  have halg : (c / 12) * r ^ 3 + (c / 6) * s ^ 3 - (c / 4) * s ^ 2 * r =
      (c / 12) * (r - s) ^ 2 * (r + 2 * s) := by ring
  have hasr : (c / 4) * s ^ 2 * r = a * r := by rw [has]
  linarith only [hasr, hcubes, hpoly, halg]

private lemma largeStep_young_coeff {b B M lam₂ : ℝ} (hb : 0 < b) (hB : 0 < B) (hM : 0 < M)
    (hlam₂ : (4 / Real.sqrt 3) * (b ^ 3 / B ^ 2) * M ≤ lam₂) :
    (4 / (3 * Real.sqrt lam₂)) * b ^ ((3 : ℝ) / 2) ≤
      B * (2 / (3 : ℝ) ^ ((3 : ℝ) / 4)) / Real.sqrt M := by
  have h3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlam₂_pos : 0 < lam₂ :=
    lt_of_lt_of_le (by positivity) hlam₂
  have h34_sq : ((3 : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = 3 * Real.sqrt 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℝ) / 4) * (2 : ℕ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hb_sq : (b ^ ((3 : ℝ) / 2)) ^ 2 = b ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le,
      show ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  have hlhs : ((4 / (3 * Real.sqrt lam₂)) * b ^ ((3 : ℝ) / 2)) ^ 2 =
      16 * b ^ 3 / (9 * lam₂) := by
    simp only [mul_pow, div_pow, Real.sq_sqrt hlam₂_pos.le, hb_sq]; ring
  have hrhs : (B * (2 / (3 : ℝ) ^ ((3 : ℝ) / 4)) / Real.sqrt M) ^ 2 =
      4 * B ^ 2 / (3 * Real.sqrt 3 * M) := by
    simp only [mul_pow, div_pow, Real.sq_sqrt hM.le, h34_sq]; ring
  rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
  have hcross : 4 * Real.sqrt 3 * (b ^ 3 * M) ≤ 3 * (B ^ 2 * lam₂) := by
    have hmul := mul_le_mul_of_nonneg_left hlam₂ (by positivity : 0 ≤ 3 * B ^ 2)
    have hid1 : 3 * B ^ 2 * ((4 / Real.sqrt 3) * (b ^ 3 / B ^ 2) * M) =
        4 * Real.sqrt 3 * (b ^ 3 * M) := by
      have h3sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      field_simp [hB.ne', h3_pos.ne']; nlinarith only [h3sq]
    linarith only [hmul, hid1]
  nlinarith only [hcross]

/-- Single-step candidate estimate sequence `φ_{t+1}` evaluated at trial iterate `x_next` and
trial regularization weights `(lam₁', lam₂')`. -/
def accelPhiTrial (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (x_next : EuclideanSpace ℝ (Fin d)) (lam₁' lam₂' : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  accelObj (x 0)
    (accelLinConst f x t + accelStepWeight t * (f x_next - ⟪gradient f x_next, x_next⟫_ℝ))
    (accelLinVec f x t + accelStepWeight t • gradient f x_next) lam₁' lam₂' w

theorem accelPhiTrial_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (x_next : EuclideanSpace ℝ (Fin d))
    (lam₁' lam₂' : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    accelPhiTrial f x t x_next lam₁' lam₂' w =
      accelObj (x 0)
        (accelLinConst f x t + accelStepWeight t * (f x_next - ⟪gradient f x_next, x_next⟫_ℝ))
        (accelLinVec f x t + accelStepWeight t • gradient f x_next) lam₁' lam₂' w := by
  with_unfolding_all rfl

theorem accelPhiTrial_eq_accelPhi {t : ℕ} (ht : 1 ≤ t) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (lam₁' lam₂' : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    accelPhiTrial f x t (x (t + 1)) lam₁' lam₂' w = accelPhi f x lam₁' lam₂' (t + 1) w := by
  rw [accelPhiTrial_def, accelPhi_def, accelLinConst_succ ht, accelLinVec_succ ht]

theorem accelPhiTrial_eq (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (x_next : EuclideanSpace ℝ (Fin d))
    (lam₁ lam₂ lam₁' lam₂' : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    accelPhiTrial f x t x_next lam₁' lam₂' w =
      accelPhi f x lam₁ lam₂ t w +
        accelStepWeight t * (f x_next + ⟪gradient f x_next, w - x_next⟫_ℝ) +
        ((lam₁' - lam₁) / 2) * ‖w - x 0‖ ^ 2 +
        ((lam₂' - lam₂) / 6) * ‖w - x 0‖ ^ 3 := by
  rw [accelPhiTrial_def, accelPhi_def, accelObj_apply, accelObj_apply, inner_add_left,
    real_inner_smul_left, inner_sub_right]
  ring

private lemma accelLinVec_eq_zero_of_zero_lam_lower {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℕ} {c : ℝ}
    (h : ∀ w, c ≤ accelPhi f x 0 0 t w) : accelLinVec f x t = 0 := by
  by_contra hne
  have hn_pos : 0 < ‖accelLinVec f x t‖ := norm_pos_iff.mpr hne
  have hn2 : ‖accelLinVec f x t‖ ^ 2 ≠ 0 := (sq_pos_of_pos hn_pos).ne'
  let w : EuclideanSpace ℝ (Fin d) :=
    -(((accelLinConst f x t - c + 1) / ‖accelLinVec f x t‖ ^ 2) • accelLinVec f x t)
  have hw := h w
  simp only [accelPhi_def, accelObj_apply, zero_div, zero_mul, add_zero] at hw
  have hin : ⟪accelLinVec f x t, w⟫_ℝ = -(accelLinConst f x t - c + 1) := by
    dsimp only [w]
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hn2]
  linarith only [hw, hin]

private lemma accelRadius_le_div (ℓ₁ : EuclideanSpace ℝ (Fin d)) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 ≤ lam₂) :
    accelRadius ℓ₁ lam₁ lam₂ ≤ ‖ℓ₁‖ / lam₁ := by
  rcases hlam₂.eq_or_lt with rfl | h2
  · rw [accelRadius_of_pos_zero ℓ₁ hlam₁]
  · rw [accelRadius_of_pos ℓ₁ lam₁ h2, div_le_div_iff₀ h2 hlam₁]
    set s := Real.sqrt (lam₁ ^ 2 + 2 * lam₂ * ‖ℓ₁‖)
    have hs_sq : s ^ 2 = lam₁ ^ 2 + 2 * lam₂ * ‖ℓ₁‖ := Real.sq_sqrt (by positivity)
    have hsq : (lam₁ * s) ^ 2 ≤ (lam₁ ^ 2 + lam₂ * ‖ℓ₁‖) ^ 2 := by
      have hdiff : (lam₁ ^ 2 + lam₂ * ‖ℓ₁‖) ^ 2 - (lam₁ * s) ^ 2 = (lam₂ * ‖ℓ₁‖) ^ 2 := by
        rw [mul_pow, hs_sq]; ring
      linarith only [hdiff, sq_nonneg (lam₂ * ‖ℓ₁‖)]
    have hlin : lam₁ * s ≤ lam₁ ^ 2 + lam₂ * ‖ℓ₁‖ :=
      (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    linarith only [hlin]

private lemma accelStepWeight_sq_div_cumWeight_succ_le_prev {t : ℕ} (ht : 1 ≤ t) :
    accelStepWeight t ^ 2 / (2 * accelCumWeight (t + 1)) ≤
      accelStepWeight (t + 1) ^ 2 / accelCumWeight t := by
  have hb : accelStepWeight t ≤ accelStepWeight (t + 1) := accelStepWeight_le_succ t
  have hBt : 0 < accelCumWeight t := accelCumWeight_pos ht
  have hB_le : accelCumWeight t ≤ 2 * accelCumWeight (t + 1) := by
    have := accelCumWeight_le_succ t
    linarith only [this, hBt]
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (accelStepWeight_pos t).le hb 2) hBt hB_le

private lemma accelStepWeight_cube_div_cumWeight_succ_sq_mono {i t : ℕ} (hit : i ≤ t) :
    accelStepWeight i ^ 3 / accelCumWeight (i + 1) ^ 2 ≤
      accelStepWeight t ^ 3 / accelCumWeight (t + 1) ^ 2 := by
  have hi3 : (0 : ℝ) < (i : ℝ) + 3 := by positivity
  have ht3 : (0 : ℝ) < (t : ℝ) + 3 := by positivity
  have hid : ∀ j : ℕ, accelStepWeight j ^ 3 / accelCumWeight (j + 1) ^ 2 =
      (9 / 2) * (((j : ℝ) + 1) * ((j : ℝ) + 2) / ((j : ℝ) + 3) ^ 2) := fun j ↦ by
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hj3 : (0 : ℝ) < (j : ℝ) + 3 := by positivity
    rw [accelStepWeight_def, accelCumWeight_def]; push_cast
    field_simp [hj1.ne', hj2.ne', hj3.ne']; ring
  rw [hid i, hid t]
  refine mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (sq_pos_of_pos hi3)
    (sq_pos_of_pos ht3)).mpr ?_) (by norm_num)
  have hit_r : (i : ℝ) ≤ t := Nat.cast_le.mpr hit
  have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hdiff : ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((i : ℝ) + 3) ^ 2 -
      ((i : ℝ) + 1) * ((i : ℝ) + 2) * ((t : ℝ) + 3) ^ 2 =
      ((t : ℝ) - i) * (3 * t * i + 7 * (t + i) + 15) := by ring
  have hnn : 0 ≤ ((t : ℝ) - i) * (3 * t * i + 7 * (t + i) + 15) :=
    mul_nonneg (sub_nonneg.mpr hit_r) (by positivity)
  linarith only [hdiff, hnn]

private lemma accelStepWeight_cube_div_cumWeight_succ_sq_le_prev {t : ℕ} (ht : 1 ≤ t) :
    accelStepWeight t ^ 3 / accelCumWeight (t + 1) ^ 2 ≤
      accelStepWeight (t + 1) ^ 3 / accelCumWeight t ^ 2 := by
  have hBt : 0 < accelCumWeight t := accelCumWeight_pos ht
  exact div_le_div₀ (pow_nonneg (accelStepWeight_pos (t + 1)).le 3)
    (pow_le_pow_left₀ (accelStepWeight_pos t).le (accelStepWeight_le_succ t) 3)
    (sq_pos_of_pos hBt) (pow_le_pow_left₀ hBt.le (accelCumWeight_le_succ t) 2)

/-- Trial form of the estimate-sequence invariant step (Proposition 14):
given `B_t * f(x_t) ≤ min_v φ_t(v)`, `y_t = (1 - β_t) x_t + β_t v_t`, `x_next = y_t + D α`,
nondecreasing `λ_t ≤ λ_{t+1}`, and either `IsAccelLargeStep` with
`λ_t^{(2)} ≥ (4 / √3) * (b_t^3 / B_{t+1}^2) * M_next` or `IsAccelSmallStep` with
`λ_t^{(1)} ≥ (b_t^2 / (2 B_{t+1})) * M_next * (γ_t + ‖D α‖)`, we have
`B_{t+1} * f(x_next) ≤ accelPhiTrial f x t x_next lam₁' lam₂' w` for all `w`. -/
theorem recursion_phi_step_trial {t : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ Set.univ f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {lam₁ lam₂ lam₁' lam₂' M_next : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hlam₁' : lam₁ ≤ lam₁') (hlam₂' : lam₂ ≤ lam₂')
    (hM : 0 < M_next) {D G : Matrix (Fin d) (Fin N) ℝ} {ε : EuclideanSpace ℝ (Fin N)}
    {v_t y_t x_next : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hv_min : IsMinOn (accelPhi f x lam₁ lam₂ t) Set.univ v_t)
    (hlow_t : accelCumWeight t * f (x t) ≤ accelPhi f x lam₁ lam₂ t v_t)
    (hy_eq : y_t = (1 - accelMixBeta t) • x t + accelMixBeta t • v_t)
    (hx_eq : x_next = y_t + D.toEuclideanLin α)
    (hcond :
      (IsAccelLargeStep f D M_next y_t α ∧
        (4 / Real.sqrt 3) * (accelStepWeight t ^ 3 / accelCumWeight (t + 1) ^ 2) *
          M_next ≤ lam₂) ∨
      (IsAccelSmallStep f D G ε M_next y_t α ∧
        (accelStepWeight t ^ 2 / (2 * accelCumWeight (t + 1))) * M_next *
          (accelGamma D G ε M_next + ‖D.toEuclideanLin α‖) ≤ lam₁))
    (w : EuclideanSpace ℝ (Fin d)) :
    accelCumWeight (t + 1) * f x_next ≤ accelPhiTrial f x t x_next lam₁' lam₂' w := by
  have hb_pos : 0 < accelStepWeight t := accelStepWeight_pos t
  have hBt_nn : 0 ≤ accelCumWeight t := accelCumWeight_nonneg t
  have hBt1_pos : 0 < accelCumWeight (t + 1) := accelCumWeight_pos (Nat.succ_pos t)
  have hlb_phi : accelPhi f x lam₁ lam₂ t v_t + (lam₁ / 2) * ‖w - v_t‖ ^ 2 +
      (lam₂ / 12) * ‖w - v_t‖ ^ 3 ≤ accelPhi f x lam₁ lam₂ t w :=
    lower_bound_accelObj (x 0) (accelLinConst f x t) (accelLinVec f x t) hlam₂ hv_min w
  have hconv_step : f x_next + ⟪gradient f x_next, x t - x_next⟫_ℝ ≤ f (x t) := by
    have hf_fderiv : HasFDerivAt f (innerSL ℝ (gradient f x_next)) x_next :=
      (hasGradientAt_iff_hasFDerivAt.mp (hf_diff x_next).hasGradientAt).congr_fderiv
        (by ext u; simp)
    exact hf_conv.add_inner_le_of_hasFDerivAt hf_fderiv (x t)
  have hconv_mul := mul_le_mul_of_nonneg_left hconv_step hBt_nn
  have hcomb_vec : accelCumWeight t • (x t - x_next) + accelStepWeight t • (w - x_next) =
      accelCumWeight (t + 1) • (-(D.toEuclideanLin α)) + accelStepWeight t • (w - v_t) := by
    have hy_scaled : accelCumWeight (t + 1) • y_t =
        accelCumWeight t • x t + accelStepWeight t • v_t := by
      have hc1 : accelCumWeight (t + 1) * (accelCumWeight t / accelCumWeight (t + 1)) =
          accelCumWeight t := by field_simp [hBt1_pos.ne']
      have hc2 : accelCumWeight (t + 1) * (accelStepWeight t / accelCumWeight (t + 1)) =
          accelStepWeight t := by field_simp [hBt1_pos.ne']
      rw [hy_eq, one_sub_accelMixBeta t, accelMixBeta_eq_div t]
      simp only [smul_add, smul_smul, hc1, hc2]
    have hD_neg : -(D.toEuclideanLin α) = y_t - x_next := by rw [hx_eq]; module
    rw [hD_neg]
    simp only [smul_sub]
    rw [hy_scaled, accelCumWeight_succ t, add_smul]
    module
  have hcomb_inn : accelCumWeight t * ⟪gradient f x_next, x t - x_next⟫_ℝ +
        accelStepWeight t * ⟪gradient f x_next, w - x_next⟫_ℝ =
      accelCumWeight (t + 1) * (-⟪gradient f x_next, D.toEuclideanLin α⟫_ℝ) +
        accelStepWeight t * ⟪gradient f x_next, w - v_t⟫_ℝ := by
    calc accelCumWeight t * ⟪gradient f x_next, x t - x_next⟫_ℝ +
          accelStepWeight t * ⟪gradient f x_next, w - x_next⟫_ℝ
        = ⟪gradient f x_next, accelCumWeight t • (x t - x_next) +
            accelStepWeight t • (w - x_next)⟫_ℝ := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = ⟪gradient f x_next, accelCumWeight (t + 1) • (-(D.toEuclideanLin α)) +
            accelStepWeight t • (w - v_t)⟫_ℝ := by rw [hcomb_vec]
      _ = accelCumWeight (t + 1) * (-⟪gradient f x_next, D.toEuclideanLin α⟫_ℝ) +
            accelStepWeight t * ⟪gradient f x_next, w - v_t⟫_ℝ := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right]
  have hphi_lb : accelCumWeight (t + 1) * f x_next +
        accelCumWeight (t + 1) * (-⟪gradient f x_next, D.toEuclideanLin α⟫_ℝ) +
        accelStepWeight t * ⟪gradient f x_next, w - v_t⟫_ℝ +
        (lam₁ / 2) * ‖w - v_t‖ ^ 2 + (lam₂ / 12) * ‖w - v_t‖ ^ 3 ≤
      accelPhiTrial f x t x_next lam₁' lam₂' w := by
    rw [accelPhiTrial_eq f x t x_next lam₁ lam₂ lam₁' lam₂' w, accelCumWeight_succ t]
    have hlam_add : 0 ≤ ((lam₁' - lam₁) / 2) * ‖w - x 0‖ ^ 2 +
        ((lam₂' - lam₂) / 6) * ‖w - x 0‖ ^ 3 :=
      add_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hlam₁') zero_le_two) (sq_nonneg _))
        (mul_nonneg (div_nonneg (sub_nonneg.mpr hlam₂') (by norm_num))
          (pow_nonneg (norm_nonneg _) 3))
    have hconv_exp : accelCumWeight t * f x_next +
        accelCumWeight t * ⟪gradient f x_next, x t - x_next⟫_ℝ ≤ accelCumWeight t * f (x t) := by
      linarith only [hconv_mul, show accelCumWeight t * (f x_next +
          ⟪gradient f x_next, x t - x_next⟫_ℝ) =
          accelCumWeight t * f x_next + accelCumWeight t * ⟪gradient f x_next, x t - x_next⟫_ℝ
        by ring]
    have hsw : accelStepWeight t * (f x_next + ⟪gradient f x_next, w - x_next⟫_ℝ) =
        accelStepWeight t * f x_next + accelStepWeight t * ⟪gradient f x_next, w - x_next⟫_ℝ := by
      ring
    have hsum1 : (accelCumWeight t + accelStepWeight t) * f x_next =
        accelCumWeight t * f x_next + accelStepWeight t * f x_next := by ring
    have hsum2 : (accelCumWeight t + accelStepWeight t) *
          (-⟪gradient f x_next, D.toEuclideanLin α⟫_ℝ) =
        accelCumWeight (t + 1) * (-⟪gradient f x_next, D.toEuclideanLin α⟫_ℝ) := by
      rw [accelCumWeight_succ t]
    linarith only [hlow_t, hlb_phi, hconv_exp, hcomb_inn, hlam_add, hsw, hsum1, hsum2]
  have hcs : -(accelStepWeight t * ⟪gradient f x_next, w - v_t⟫_ℝ) ≤
      (accelStepWeight t * ‖gradient f x_next‖) * ‖w - v_t‖ := by
    have h1 := abs_real_inner_le_norm (gradient f x_next) (w - v_t)
    have h2 : -⟪gradient f x_next, w - v_t⟫_ℝ ≤ ‖gradient f x_next‖ * ‖w - v_t‖ :=
      (neg_le.mp (abs_le.mp h1).1)
    linarith only [mul_le_mul_of_nonneg_left h2 hb_pos.le]
  have hrem_nn : 0 ≤ (lam₁ / 2) * ‖w - v_t‖ ^ 2 := by positivity
  have hrem3_nn : 0 ≤ (lam₂ / 12) * ‖w - v_t‖ ^ 3 := by positivity
  have hgap_nn : 0 ≤ accelCumWeight (t + 1) * (-⟪gradient f x_next, D.toEuclideanLin α⟫_ℝ) +
      accelStepWeight t * ⟪gradient f x_next, w - v_t⟫_ℝ +
      (lam₁ / 2) * ‖w - v_t‖ ^ 2 + (lam₂ / 12) * ‖w - v_t‖ ^ 3 := by
    rcases hcond with ⟨hlarge, hlam₂_lb⟩ | ⟨hsmall, hlam₁_lb⟩
    · have hyoung := breg_young_cube (a := accelStepWeight t * ‖gradient f x_next‖)
        (c := lam₂) (r := ‖w - v_t‖) (by positivity)
        (lt_of_lt_of_le (by positivity) hlam₂_lb) (norm_nonneg _)
      have hcoeff := largeStep_young_coeff hb_pos hBt1_pos hM hlam₂_lb
      have hg32_nn : 0 ≤ ‖gradient f x_next‖ ^ ((3 : ℝ) / 2) := by positivity
      have hmul_c := mul_le_mul_of_nonneg_right hcoeff hg32_nn
      have hpow_split : (accelStepWeight t * ‖gradient f x_next‖) ^ ((3 : ℝ) / 2) =
          accelStepWeight t ^ ((3 : ℝ) / 2) * ‖gradient f x_next‖ ^ ((3 : ℝ) / 2) :=
        Real.mul_rpow hb_pos.le (norm_nonneg _)
      have hdesc := mul_le_mul_of_nonneg_left ((isAccelLargeStep_iff.mp hlarge).2) hBt1_pos.le
      rw [← hx_eq] at hdesc
      have hrhs_eq :
          (accelCumWeight (t + 1) * (2 / (3 : ℝ) ^ ((3 : ℝ) / 4)) / Real.sqrt M_next) *
            ‖gradient f x_next‖ ^ ((3 : ℝ) / 2) =
          accelCumWeight (t + 1) * ((2 / (3 : ℝ) ^ ((3 : ℝ) / 4)) *
            (‖gradient f x_next‖ ^ ((3 : ℝ) / 2) / Real.sqrt M_next)) := by ring
      rw [hpow_split] at hyoung
      have h1 : (4 / (3 * Real.sqrt lam₂)) *
          (accelStepWeight t ^ ((3 : ℝ) / 2) * ‖gradient f x_next‖ ^ ((3 : ℝ) / 2)) ≤
          accelCumWeight (t + 1) * (-⟪gradient f x_next, D.toEuclideanLin α⟫_ℝ) := by
        calc (4 / (3 * Real.sqrt lam₂)) *
              (accelStepWeight t ^ ((3 : ℝ) / 2) * ‖gradient f x_next‖ ^ ((3 : ℝ) / 2))
            = ((4 / (3 * Real.sqrt lam₂)) * accelStepWeight t ^ ((3 : ℝ) / 2)) *
                ‖gradient f x_next‖ ^ ((3 : ℝ) / 2) := by ring
          _ ≤ (accelCumWeight (t + 1) * (2 / (3 : ℝ) ^ ((3 : ℝ) / 4)) / Real.sqrt M_next) *
                ‖gradient f x_next‖ ^ ((3 : ℝ) / 2) := hmul_c
          _ = accelCumWeight (t + 1) * ((2 / (3 : ℝ) ^ ((3 : ℝ) / 4)) *
                (‖gradient f x_next‖ ^ ((3 : ℝ) / 2) / Real.sqrt M_next)) := hrhs_eq
          _ ≤ accelCumWeight (t + 1) * (-⟪gradient f x_next, D.toEuclideanLin α⟫_ℝ) := hdesc
      linarith only [hcs, hyoung, h1, hrem_nn]
    · obtain ⟨-, hg_sq, -⟩ := isAccelSmallStep_iff.mp hsmall
      rw [← hx_eq] at hg_sq
      set s := M_next * (accelGamma D G ε M_next + ‖D.toEuclideanLin α‖)
      have hs_nn : 0 ≤ s := mul_nonneg hM.le
        (add_nonneg (accelGamma_nonneg D G ε hM.le) (norm_nonneg _))
      rcases hs_nn.eq_or_lt with hs0 | hs_pos
      · have hg0_sq : ‖gradient f x_next‖ ^ 2 ≤ 0 := by simpa [s, ← hs0] using hg_sq
        have hg0 : gradient f x_next = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hg0_sq (sq_nonneg _)))
        rw [hg0, inner_zero_left, inner_zero_left, neg_zero, mul_zero, mul_zero]
        linarith only [hrem_nn, hrem3_nn]
      · rw [mul_assoc] at hlam₁_lb
        change (accelStepWeight t ^ 2 / (2 * accelCumWeight (t + 1))) * s ≤ lam₁ at hlam₁_lb
        have hlam₁_pos : 0 < lam₁ := lt_of_lt_of_le (by positivity) hlam₁_lb
        have hsq_compl : 0 ≤ (lam₁ * ‖w - v_t‖ - accelStepWeight t * ‖gradient f x_next‖) ^ 2 :=
          sq_nonneg _
        have hquad : accelStepWeight t * ‖gradient f x_next‖ * ‖w - v_t‖ ≤
            (lam₁ / 2) * ‖w - v_t‖ ^ 2 +
              (accelStepWeight t ^ 2 / (2 * lam₁)) * ‖gradient f x_next‖ ^ 2 := by
          have hmul := div_nonneg hsq_compl (by positivity : 0 ≤ 2 * lam₁)
          have hid : (lam₁ * ‖w - v_t‖ - accelStepWeight t * ‖gradient f x_next‖) ^ 2 / (2 * lam₁) =
              (lam₁ / 2) * ‖w - v_t‖ ^ 2 +
                (accelStepWeight t ^ 2 / (2 * lam₁)) * ‖gradient f x_next‖ ^ 2 -
                accelStepWeight t * ‖gradient f x_next‖ * ‖w - v_t‖ := by
            field_simp [hlam₁_pos.ne']; ring
          linarith only [hmul, hid]
        have hcoeff_le : accelStepWeight t ^ 2 / (2 * lam₁) ≤ accelCumWeight (t + 1) / s := by
          rw [div_le_div_iff₀ (by positivity) hs_pos]
          have hmul := mul_le_mul_of_nonneg_left hlam₁_lb
            (by positivity : 0 ≤ 2 * accelCumWeight (t + 1))
          have hid : 2 * accelCumWeight (t + 1) *
              ((accelStepWeight t ^ 2 / (2 * accelCumWeight (t + 1))) * s) =
              accelStepWeight t ^ 2 * s := by field_simp [hBt1_pos.ne']
          linarith only [hmul, hid]
        have hgrad_le : (accelStepWeight t ^ 2 / (2 * lam₁)) * ‖gradient f x_next‖ ^ 2 ≤
            accelCumWeight (t + 1) * (-⟪gradient f x_next, D.toEuclideanLin α⟫_ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg ‖gradient f x_next‖)
          have h2 : (accelCumWeight (t + 1) / s) * ‖gradient f x_next‖ ^ 2 =
              accelCumWeight (t + 1) * (‖gradient f x_next‖ ^ 2 / s) := by ring
          have h3 := mul_le_mul_of_nonneg_left ((div_le_iff₀' hs_pos).mpr hg_sq) hBt1_pos.le
          linarith only [h1, h2, h3]
        linarith only [hcs, hquad, hgrad_le, hrem3_nn]
  linarith only [hphi_lb, hgap_nn]

/-- Estimate-sequence invariant single-step theorem (Proposition 14):
under the `(b_t, B_{t+1})` thresholds of `missingproofs.tex:646,665`,
`B_{t+1} * f(x_{t+1}) ≤ accelPhi f x lam₁' lam₂' (t + 1) w` for all `w`. -/
theorem recursion_phi_step {t : ℕ} (ht : 1 ≤ t) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ Set.univ f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {lam₁ lam₂ lam₁' lam₂' M_next : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hlam₁' : lam₁ ≤ lam₁') (hlam₂' : lam₂ ≤ lam₂')
    (hM : 0 < M_next) {D G : Matrix (Fin d) (Fin N) ℝ} {ε : EuclideanSpace ℝ (Fin N)}
    {v_t y_t : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hv_min : IsMinOn (accelPhi f x lam₁ lam₂ t) Set.univ v_t)
    (hlow_t : accelCumWeight t * f (x t) ≤ accelPhi f x lam₁ lam₂ t v_t)
    (hy_eq : y_t = (1 - accelMixBeta t) • x t + accelMixBeta t • v_t)
    (hx_eq : x (t + 1) = y_t + D.toEuclideanLin α)
    (hcond :
      (IsAccelLargeStep f D M_next y_t α ∧
        (4 / Real.sqrt 3) * (accelStepWeight t ^ 3 / accelCumWeight (t + 1) ^ 2) *
          M_next ≤ lam₂) ∨
      (IsAccelSmallStep f D G ε M_next y_t α ∧
        (accelStepWeight t ^ 2 / (2 * accelCumWeight (t + 1))) * M_next *
          (accelGamma D G ε M_next + ‖D.toEuclideanLin α‖) ≤ lam₁))
    (w : EuclideanSpace ℝ (Fin d)) :
    accelCumWeight (t + 1) * f (x (t + 1)) ≤ accelPhi f x lam₁' lam₂' (t + 1) w := by
  rw [← accelPhiTrial_eq_accelPhi ht f x lam₁' lam₂' w]
  exact recursion_phi_step_trial hf_diff hf_conv hlam₁ hlam₂ hlam₁' hlam₂' hM hv_min hlow_t
    hy_eq hx_eq hcond w

/-- Variant of `recursion_phi_step` matching the `(b_{t+1}, B_t)` thresholds printed in
`missingproofs.tex:555`. -/
theorem recursion_phi_step_b_succ {t : ℕ} (ht : 1 ≤ t) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ Set.univ f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {lam₁ lam₂ lam₁' lam₂' M_next : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hlam₁' : lam₁ ≤ lam₁') (hlam₂' : lam₂ ≤ lam₂')
    (hM : 0 < M_next) {D G : Matrix (Fin d) (Fin N) ℝ} {ε : EuclideanSpace ℝ (Fin N)}
    {v_t y_t : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hv_min : IsMinOn (accelPhi f x lam₁ lam₂ t) Set.univ v_t)
    (hlow_t : accelCumWeight t * f (x t) ≤ accelPhi f x lam₁ lam₂ t v_t)
    (hy_eq : y_t = (1 - accelMixBeta t) • x t + accelMixBeta t • v_t)
    (hx_eq : x (t + 1) = y_t + D.toEuclideanLin α)
    (hcond :
      (IsAccelLargeStep f D M_next y_t α ∧
        (4 / Real.sqrt 3) * (accelStepWeight (t + 1) ^ 3 / accelCumWeight t ^ 2) *
          M_next ≤ lam₂) ∨
      (IsAccelSmallStep f D G ε M_next y_t α ∧
        (accelStepWeight (t + 1) ^ 2 / accelCumWeight t) * M_next *
          (accelGamma D G ε M_next + ‖D.toEuclideanLin α‖) ≤ lam₁))
    (w : EuclideanSpace ℝ (Fin d)) :
    accelCumWeight (t + 1) * f (x (t + 1)) ≤ accelPhi f x lam₁' lam₂' (t + 1) w := by
  refine recursion_phi_step ht hf_diff hf_conv hlam₁ hlam₂ hlam₁' hlam₂' hM (G := G) (ε := ε)
    hv_min hlow_t hy_eq hx_eq ?_ w
  rcases hcond with ⟨hlarge, h2⟩ | ⟨hsmall, h1⟩
  · refine Or.inl ⟨hlarge, le_trans ?_ h2⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (accelStepWeight_cube_div_cumWeight_succ_sq_le_prev ht)
        (by positivity : 0 ≤ 4 / Real.sqrt 3)) hM.le
  · refine Or.inr ⟨hsmall, le_trans ?_ h1⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (accelStepWeight_sq_div_cumWeight_succ_le_prev ht) hM.le)
      (add_nonneg (accelGamma_nonneg D G ε hM.le) (norm_nonneg _))

/-- Full estimate-sequence invariant (Proposition 14, `missingproofs.tex:552-566`):
for every `i` with `1 ≤ i ≤ T`, `B_i f(x_i) ≤ φ_i(w)` and
`φ_i(w) ≤ B_i f(w) + ((λ_i^(1) + til₁)/2) ‖w - x₀‖^2 + ((λ_i^(2) + til₂)/6) ‖w - x₀‖^3`. -/
theorem recursion_phi {L M₁ δ κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (hf_conv : ConvexOn ℝ Set.univ f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {y₀ z₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {α₀ : EuclideanSpace ℝ (Fin N)}
    (hP₀ : ReqProjectorGrad f (dirMatrix y₀ z₀) (x 0))
    (hε₀ : ReqBoundedEpsilon (dirMatrix y₀ z₀) (errorVector y₀ z₀ (x 0)) δ)
    (hκ₀ : ReqBoundedCond (dirMatrix y₀ z₀) κ) (hM₁ : 0 ≤ M₁)
    (hacc₀ : BacktrackAccept f y₀ z₀ (x 0) M₁ α₀ (x 1))
    {lam₁ lam₂ : ℕ → ℝ} (hlam₁_1 : 0 ≤ lam₁ 1) (hlam₂_1 : 0 ≤ lam₂ 1)
    (hlam₁_mono : ∀ i, 1 ≤ i → lam₁ i ≤ lam₁ (i + 1))
    (hlam₂_mono : ∀ i, 1 ≤ i → lam₂ i ≤ lam₂ (i + 1))
    {ySec zSec : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M : ℕ → ℝ} {v y : ℕ → EuclideanSpace ℝ (Fin d)} {α : ℕ → EuclideanSpace ℝ (Fin N)}
    {T : ℕ}
    (hstep : ∀ i, 1 ≤ i → i < T →
      0 < M (i + 1) ∧
      IsMinOn (accelPhi f x (lam₁ i) (lam₂ i) i) Set.univ (v i) ∧
      y i = (1 - accelMixBeta i) • x i + accelMixBeta i • v i ∧
      x (i + 1) = y i + (dirMatrix (ySec i) (zSec i)).toEuclideanLin (α i) ∧
      ((IsAccelLargeStep f (dirMatrix (ySec i) (zSec i)) (M (i + 1)) (y i) (α i) ∧
        (4 / Real.sqrt 3) * (accelStepWeight i ^ 3 / accelCumWeight (i + 1) ^ 2) *
          M (i + 1) ≤ lam₂ i) ∨
       (IsAccelSmallStep f (dirMatrix (ySec i) (zSec i)) (gradDiffMatrix f (ySec i) (zSec i))
          (errorVector (ySec i) (zSec i) (y i)) (M (i + 1)) (y i) (α i) ∧
        (accelStepWeight i ^ 2 / (2 * accelCumWeight (i + 1))) * M (i + 1) *
          (accelGamma (dirMatrix (ySec i) (zSec i)) (gradDiffMatrix f (ySec i) (zSec i))
            (errorVector (ySec i) (zSec i) (y i)) (M (i + 1)) +
            ‖(dirMatrix (ySec i) (zSec i)).toEuclideanLin (α i)‖) ≤ lam₁ i))) :
    let til₁ := accelTilLam1 f (dirMatrix y₀ z₀) (x 0) L δ κ M₁
    let til₂ := accelTilLam2 L M₁
    ∀ i, 1 ≤ i → i ≤ T → ∀ w,
      accelCumWeight i * f (x i) ≤ accelPhi f x (lam₁ i) (lam₂ i) i w ∧
        accelPhi f x (lam₁ i) (lam₂ i) i w ≤
          accelCumWeight i * f w + ((lam₁ i + til₁) / 2) * ‖w - x 0‖ ^ 2 +
            ((lam₂ i + til₂) / 6) * ‖w - x 0‖ ^ 3 := by
  intro til₁ til₂ i hi hiT w
  induction i, hi using Nat.le_induction generalizing w with
  | base =>
    refine ⟨?_, accelPhi_upper_one hf hP₀ hε₀ hκ₀ hM₁ hacc₀ (lam₁ 1) (lam₂ 1) w⟩
    rw [accelPhi_one, accelCumWeight_one, one_mul]
    have hq : 0 ≤ (lam₁ 1 / 2) * ‖w - x 0‖ ^ 2 := by positivity
    have hc : 0 ≤ (lam₂ 1 / 6) * ‖w - x 0‖ ^ 3 := by positivity
    linarith only [hq, hc]
  | succ k hk ih =>
    have hkT : k < T := hiT
    have hk_le : k ≤ T := hkT.le
    have hlam₁_k : 0 ≤ lam₁ k := by
      clear hkT hk_le hiT ih hstep w
      induction k, hk using Nat.le_induction with
      | base => exact hlam₁_1
      | succ m hm ihm => exact ihm.trans (hlam₁_mono m hm)
    have hlam₂_k : 0 ≤ lam₂ k := by
      clear hkT hk_le hiT ih hstep w hlam₁_k
      induction k, hk using Nat.le_induction with
      | base => exact hlam₂_1
      | succ m hm ihm => exact ihm.trans (hlam₂_mono m hm)
    obtain ⟨hMk, hv_min, hy_eq, hx_eq, hcond⟩ := hstep k hk hkT
    refine ⟨?_, ?_⟩
    · exact recursion_phi_step hk hf.differentiable hf_conv hlam₁_k hlam₂_k
        (hlam₁_mono k hk) (hlam₂_mono k hk) hMk hv_min (ih hk_le (v k)).1
        hy_eq hx_eq hcond w
    · exact accelPhi_upper_step hk hf.differentiable hf_conv (fun u ↦ (ih hk_le u).2) w

end EstimateSequenceRecursion

section AcceleratedAlgorithm

variable {d N : ℕ}

/-- Single backtracking execution of Algorithm 6 (`accelerated_algorithm_full.tex:21-42`)
starting at trial smoothness `M_in`: accepts at least step `k` (`M_out = 2^k * M_in`) while no
smaller index `j < k` admits an accepting minimizer. -/
@[expose]
def AccelSubroutineStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (M_in : ℝ) (k : ℕ) (flag : AccelExitFlag) (M_out : ℝ)
    (α : EuclideanSpace ℝ (Fin N)) (x_plus : EuclideanSpace ℝ (Fin d)) : Prop :=
  let D := dirMatrix y z
  let G := gradDiffMatrix f y z
  let ε := errorVector y z x
  M_out = (2 : ℝ) ^ k * M_in ∧
  x_plus = x + D.toEuclideanLin α ∧
  IsMinOn (accelSubroutineModel f D G ε M_out x) Set.univ α ∧
  flag.Accepts f D G ε M_out x α ∧
  ∀ j : ℕ, j < k →
    ¬ ∃ β : EuclideanSpace ℝ (Fin N),
      IsMinOn (accelSubroutineModel f D G ε ((2 : ℝ) ^ j * M_in) x) Set.univ β ∧
        (IsAccelLargeStep f D ((2 : ℝ) ^ j * M_in) x β ∨
          IsAccelSmallStep f D G ε ((2 : ℝ) ^ j * M_in) x β)

theorem accelSubroutineStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (M_in : ℝ) (k : ℕ) (flag : AccelExitFlag) (M_out : ℝ)
    (α : EuclideanSpace ℝ (Fin N)) (x_plus : EuclideanSpace ℝ (Fin d)) :
    AccelSubroutineStep f y z x M_in k flag M_out α x_plus =
      (M_out = (2 : ℝ) ^ k * M_in ∧
        x_plus = x + (dirMatrix y z).toEuclideanLin α ∧
        IsMinOn (accelSubroutineModel f (dirMatrix y z) (gradDiffMatrix f y z)
          (errorVector y z x) M_out x) Set.univ α ∧
        flag.Accepts f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M_out x α ∧
        ∀ j : ℕ, j < k →
          ¬ ∃ β : EuclideanSpace ℝ (Fin N),
            IsMinOn (accelSubroutineModel f (dirMatrix y z) (gradDiffMatrix f y z)
              (errorVector y z x) ((2 : ℝ) ^ j * M_in) x) Set.univ β ∧
              (IsAccelLargeStep f (dirMatrix y z) ((2 : ℝ) ^ j * M_in) x β ∨
                IsAccelSmallStep f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x)
                  ((2 : ℝ) ^ j * M_in) x β)) := by with_unfolding_all rfl

@[simp, grind =]
theorem accelSubroutineStep_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {y z : Fin N → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    {M_in : ℝ} {k : ℕ} {flag : AccelExitFlag} {M_out : ℝ}
    {α : EuclideanSpace ℝ (Fin N)} {x_plus : EuclideanSpace ℝ (Fin d)} :
    AccelSubroutineStep f y z x M_in k flag M_out α x_plus ↔
      M_out = (2 : ℝ) ^ k * M_in ∧
        x_plus = x + (dirMatrix y z).toEuclideanLin α ∧
        IsMinOn (accelSubroutineModel f (dirMatrix y z) (gradDiffMatrix f y z)
          (errorVector y z x) M_out x) Set.univ α ∧
        flag.Accepts f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M_out x α ∧
        ∀ j : ℕ, j < k →
          ¬ ∃ β : EuclideanSpace ℝ (Fin N),
            IsMinOn (accelSubroutineModel f (dirMatrix y z) (gradDiffMatrix f y z)
              (errorVector y z x) ((2 : ℝ) ^ j * M_in) x) Set.univ β ∧
              (IsAccelLargeStep f (dirMatrix y z) ((2 : ℝ) ^ j * M_in) x β ∨
                IsAccelSmallStep f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x)
                  ((2 : ℝ) ^ j * M_in) x β) := by with_unfolding_all exact Iff.rfl

theorem accelSubroutineStep_pos_M {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {y z : Fin N → EuclideanSpace ℝ (Fin d)} {x x_plus : EuclideanSpace ℝ (Fin d)}
    {M_in M_out : ℝ} {k : ℕ} {flag : AccelExitFlag} {α : EuclideanSpace ℝ (Fin N)}
    (hM : 0 < M_in) (hstep : AccelSubroutineStep f y z x M_in k flag M_out α x_plus) :
    0 < M_out := by
  rw [hstep.1]; positivity

/-- Smoothness parameter bound (Proposition 13) for `AccelSubroutineStep`:
`M_out < max (2 * M_in) (4 * L)`. -/
theorem accelSubroutineStep_bound {L M_in : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hN : 0 < N) (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z))
    {x x_plus : EuclideanSpace ℝ (Fin d)} (hP : ReqProjectorGrad f (dirMatrix y z) x)
    (hM_in : 0 < M_in) {k : ℕ} {flag : AccelExitFlag} {M_out : ℝ} {α : EuclideanSpace ℝ (Fin N)}
    (hstep : AccelSubroutineStep f y z x M_in k flag M_out α x_plus) :
    M_out < max (2 * M_in) (4 * L) := by
  obtain ⟨hM_eq, -, -, -, hfail⟩ := accelSubroutineStep_iff.mp hstep
  cases k with
  | zero =>
    rw [hM_eq, pow_zero, one_mul]
    exact lt_of_lt_of_le (by linarith only [hM_in]) (le_max_left _ _)
  | succ k' =>
    have hk_lt : (2 : ℝ) ^ k' * M_in < 2 * L := by
      by_contra hge
      have hge' : 2 * L ≤ (2 : ℝ) ^ k' * M_in := not_lt.mp hge
      have hMk' : 0 < (2 : ℝ) ^ k' * M_in := by positivity
      obtain ⟨β, hmin⟩ := exists_isMinOn_accelSubroutineModel (f := f) (G := gradDiffMatrix f y z)
        hD (errorVector y z x) hMk' x
      have hcond := isAccelLargeStep_or_isAccelSmallStep_of_two_mul_le hf hN hD hMk' hge' hP hmin
      exact hfail k' (Nat.lt_succ_self k') ⟨β, hmin, hcond⟩
    have h4L : M_out < 4 * L := by rw [hM_eq, pow_succ']; linarith only [hk_lt]
    exact lt_of_lt_of_le h4L (le_max_right _ _)

/-- Existence of a finite-time terminating execution of `AccelSubroutineStep`. -/
theorem exists_accelSubroutineStep {L M_in : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hN : 0 < N) (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z))
    {x : EuclideanSpace ℝ (Fin d)} (hP : ReqProjectorGrad f (dirMatrix y z) x)
    (hM_in : 0 < M_in) :
    ∃ k flag M_out α x_plus, AccelSubroutineStep f y z x M_in k flag M_out α x_plus := by
  classical
  let P : ℕ → Prop := fun j ↦
    ∃ β : EuclideanSpace ℝ (Fin N),
      IsMinOn (accelSubroutineModel f (dirMatrix y z) (gradDiffMatrix f y z)
        (errorVector y z x) ((2 : ℝ) ^ j * M_in) x) Set.univ β ∧
        (IsAccelLargeStep f (dirMatrix y z) ((2 : ℝ) ^ j * M_in) x β ∨
          IsAccelSmallStep f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x)
            ((2 : ℝ) ^ j * M_in) x β)
  have hex : ∃ j : ℕ, P j := by
    let m : ℕ := Nat.ceil (2 * L / M_in)
    have hm_lt : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    have hpow : 2 * L ≤ (2 : ℝ) ^ m * M_in := by
      have := mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans hm_lt.le) hM_in.le
      rwa [div_mul_cancel₀ _ hM_in.ne'] at this
    have hMm : 0 < (2 : ℝ) ^ m * M_in := by positivity
    obtain ⟨β, hmin⟩ := exists_isMinOn_accelSubroutineModel (f := f) (G := gradDiffMatrix f y z)
      hD (errorVector y z x) hMm x
    have hcond := isAccelLargeStep_or_isAccelSmallStep_of_two_mul_le hf hN hD hMm hpow hP hmin
    exact ⟨m, β, hmin, hcond⟩
  let k : ℕ := Nat.find hex
  obtain ⟨α, hmin, hflag⟩ := Nat.find_spec hex
  have hfail : ∀ j < k, ¬ P j := fun j hj ↦ Nat.find_min hex hj
  rcases hflag with hl | hs
  · exact ⟨k, .largeStep, (2 : ℝ) ^ k * M_in, α, x + (dirMatrix y z).toEuclideanLin α,
      rfl, rfl, hmin, hl, hfail⟩
  · exact ⟨k, .smallStep, (2 : ℝ) ^ k * M_in, α, x + (dirMatrix y z).toEuclideanLin α,
      rfl, rfl, hmin, hs, hfail⟩

end AcceleratedAlgorithm

end Papers.arxiv_2305_19179
