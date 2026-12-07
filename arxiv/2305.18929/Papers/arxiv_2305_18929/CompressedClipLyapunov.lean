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

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity

/-!
# Press-Clip21-GD State Dynamics, Lyapunov Function, and Auxiliary Bounds

Formalization, under standard Lean axioms, of the state recurrences, Lyapunov potential, and
auxiliary residual, velocity, and stepsize lemmas for `Press-Clip21-GD` (communication
compression combined with error-feedback gradient clipping) from Khirirat, Gorbunov, Horváth,
Islamov, Karray, and Richtárik, *"Clip21: Error Feedback for Gradient Clipping"*
(`arXiv:2305.18929v1`):

1. **Deterministic contractive compression and `Press-Clip21-GD` iterates**:
   `IsContractiveCompressor`, `pressClip21State`, `pressClip21Vel`, `pressClip21PrevVel`,
   `pressClip21AvgVel`, `pressClip21Iter`, `pressClip21Eta`, and `pressClip21Lyapunov`.
2. **Residual, velocity, and stepsize auxiliary bounds**:
   per-worker residual recursion (`norm_grad_sub_pressClip21Vel_le`), average compressed-clipped
   discrepancy bound (`norm_avg_compress_clip_sub_le`), initial velocity bound
   (`norm_pressClip21AvgVel_zero_le`), inductive velocity bound (`norm_pressClip21AvgVel_le`), and
   radical-linear stepsize bounds (`four_mul_LMax_mul_sqrt_gamma_mul_lyapunov_zero_le`,
   `four_mul_LMax_mul_sqrt_gamma_mul_lyapunov_zero_le_of_le_one`,
   `four_mul_LMax_mul_sqrt_gamma_mul_lyapunov_zero_le_of_sqrt_two_mul`).

## Main declarations

* `Papers.arxiv_2305_18929.IsContractiveCompressor`: deterministic `α`-contractive compressor
  predicate (`0 < α ≤ 1` and `‖C v - v‖ ^ 2 ≤ (1 - α) * ‖v‖ ^ 2`).
* `Papers.arxiv_2305_18929.pressClip21State`, `Papers.arxiv_2305_18929.pressClip21Vel`,
  `Papers.arxiv_2305_18929.pressClip21PrevVel`, `Papers.arxiv_2305_18929.pressClip21AvgVel`,
  `Papers.arxiv_2305_18929.pressClip21Iter`, `Papers.arxiv_2305_18929.pressClip21Eta`,
  `Papers.arxiv_2305_18929.pressClip21Lyapunov`:
  `Press-Clip21-GD` state sequences, guarded clipping factor, and Lyapunov function.
* `Papers.arxiv_2305_18929.norm_grad_sub_pressClip21Vel_le`,
  `Papers.arxiv_2305_18929.norm_avg_compress_clip_sub_le`,
  `Papers.arxiv_2305_18929.norm_pressClip21AvgVel_zero_le`,
  `Papers.arxiv_2305_18929.norm_pressClip21AvgVel_le`,
  `Papers.arxiv_2305_18929.four_mul_LMax_mul_sqrt_gamma_mul_lyapunov_zero_le`,
  `Papers.arxiv_2305_18929.four_mul_LMax_mul_sqrt_gamma_mul_lyapunov_zero_le_of_le_one`:
  auxiliary residual, velocity, and radical-linear stepsize bounds.

## Source correspondence

From `Clip21-neurIPS.tex` (`arXiv:2305.18929v1`), Appendices Q–R:

* Appendix Q (Algorithm 4, lines 2235–2251): `IsContractiveCompressor`, `pressClip21State`,
  `pressClip21Vel`, `pressClip21PrevVel`, `pressClip21AvgVel`, `pressClip21Iter`,
  `pressClip21Eta`, `pressClip21Lyapunov`.
* Appendix R.1 (Claims R.1–R.4, lines 2307–2418):
  `norm_grad_sub_pressClip21Vel_le`, `norm_pressClip21AvgVel_zero_le`,
  `norm_pressClip21AvgVel_le`, `four_mul_LMax_mul_sqrt_gamma_mul_lyapunov_zero_le`,
  `four_mul_LMax_mul_sqrt_gamma_mul_lyapunov_zero_le_of_le_one`,
  `four_mul_LMax_mul_sqrt_gamma_mul_lyapunov_zero_le_of_sqrt_two_mul`.

## Formalization Notes

* In Claim R.4 and Theorem Q.1, Equation (88) (lines 2270 and 2411 of `Clip21-neurIPS.tex`,
  `arXiv:2305.18929v1`), `2 β L_max` (or `√(2 β) L_max` in the theorem display) appears in place
  of the sharp denominator `2 √β L_max`; for `0 < β ≤ 1`, `2 β L_max ≤ 2 √β L_max` and
  `√(2 β) L_max ≤ 2 √β L_max`, so both published denominator forms imply the bound
  (`four_mul_LMax_mul_sqrt_gamma_mul_lyapunov_zero_le_of_le_one` and
  `four_mul_LMax_mul_sqrt_gamma_mul_lyapunov_zero_le_of_sqrt_two_mul`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set PaperLib.Optimization
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_18929

/-! ### Deterministic contractive compression and `Press-Clip21-GD` -/

section ContractiveCompressor

variable {E : Type*} [NormedAddCommGroup E]

/-- Deterministic `α`-contractive compressor: `0 < α ≤ 1` and
`‖C v - v‖ ^ 2 ≤ (1 - α) * ‖v‖ ^ 2` for all `v : E`. -/
def IsContractiveCompressor (C : E → E) (α : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ ∀ v : E, ‖C v - v‖ ^ 2 ≤ (1 - α) * ‖v‖ ^ 2

/-- Defining condition for `IsContractiveCompressor`. -/
theorem isContractiveCompressor_def (C : E → E) (α : ℝ) :
    IsContractiveCompressor C α =
      (0 < α ∧ α ≤ 1 ∧ ∀ v : E, ‖C v - v‖ ^ 2 ≤ (1 - α) * ‖v‖ ^ 2) := by rfl

/-- Characterization of `IsContractiveCompressor`. -/
@[grind =]
theorem isContractiveCompressor_iff {C : E → E} {α : ℝ} :
    IsContractiveCompressor C α ↔
      0 < α ∧ α ≤ 1 ∧ ∀ v : E, ‖C v - v‖ ^ 2 ≤ (1 - α) * ‖v‖ ^ 2 := by rfl

namespace IsContractiveCompressor

/-- Positivity `0 < α` for an `α`-contractive compressor. -/
theorem pos {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α) : 0 < α := by exact hC.1

/-- Upper bound `α ≤ 1` for an `α`-contractive compressor. -/
theorem le_one {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α) : α ≤ 1 := by exact hC.2.1

/-- Nonnegativity `0 ≤ 1 - α` for an `α`-contractive compressor. -/
theorem one_sub_nonneg {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α) : 0 ≤ 1 - α :=
  sub_nonneg.2 hC.le_one

/-- Strict bound `1 - α < 1` for an `α`-contractive compressor. -/
theorem one_sub_lt_one {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α) : 1 - α < 1 :=
  sub_lt_self 1 hC.pos

/-- Squared norm contraction bound `‖C v - v‖ ^ 2 ≤ (1 - α) * ‖v‖ ^ 2`. -/
theorem norm_sub_sq_le {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α) (v : E) :
    ‖C v - v‖ ^ 2 ≤ (1 - α) * ‖v‖ ^ 2 := by exact hC.2.2 v

/-- Reversed squared norm contraction bound `‖v - C v‖ ^ 2 ≤ (1 - α) * ‖v‖ ^ 2`. -/
theorem sub_norm_sq_le {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α) (v : E) :
    ‖v - C v‖ ^ 2 ≤ (1 - α) * ‖v‖ ^ 2 := by
  rw [norm_sub_rev]; exact hC.norm_sub_sq_le v

/-- Norm contraction bound `‖C v - v‖ ≤ √(1 - α) * ‖v‖`. -/
theorem norm_sub_le {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α) (v : E) :
    ‖C v - v‖ ≤ Real.sqrt (1 - α) * ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (C v - v)), ← Real.sqrt_sq (norm_nonneg v),
    ← Real.sqrt_mul hC.one_sub_nonneg]
  exact Real.sqrt_le_sqrt (hC.norm_sub_sq_le v)

/-- Reversed norm contraction bound `‖v - C v‖ ≤ √(1 - α) * ‖v‖`. -/
theorem sub_norm_le {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α) (v : E) :
    ‖v - C v‖ ≤ Real.sqrt (1 - α) * ‖v‖ := by
  rw [norm_sub_rev]; exact hC.norm_sub_le v

end IsContractiveCompressor

end ContractiveCompressor

section PressClip21Eta

/-- Guarded effective clipping factor `η = min {1, τ / B}` (evaluating to `1` when `B ≤ τ`,
including `B = 0`, matching `multiNodeEta` and `dpClip21Eta`). -/
def pressClip21Eta (τ B : ℝ) : ℝ :=
  if B ≤ τ then 1 else τ / B

/-- Unfolding formula for `pressClip21Eta`. -/
theorem pressClip21Eta_def (τ B : ℝ) :
    pressClip21Eta τ B = if B ≤ τ then 1 else τ / B := by rfl

/-- When `B ≤ τ`, `pressClip21Eta τ B = 1`. -/
theorem pressClip21Eta_of_le {τ B : ℝ} (hB : B ≤ τ) : pressClip21Eta τ B = 1 :=
  ite_eq_left_iff.2 fun h ↦ absurd hB h

/-- When `τ < B`, `pressClip21Eta τ B = τ / B`. -/
theorem pressClip21Eta_of_lt {τ B : ℝ} (hB : τ < B) : pressClip21Eta τ B = τ / B :=
  ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hB)

/-- Whenever `0 < B`, `pressClip21Eta τ B = min 1 (τ / B)`. -/
theorem pressClip21Eta_eq_min {τ B : ℝ} (hB : 0 < B) :
    pressClip21Eta τ B = min 1 (τ / B) := by
  rw [pressClip21Eta_def]
  split_ifs with hle
  · exact (min_eq_left ((one_le_div hB).2 hle)).symm
  · exact (min_eq_right ((div_le_one hB).2 (not_le.1 hle).le)).symm

/-- For `τ > 0`, `0 < pressClip21Eta τ B`. -/
theorem pressClip21Eta_pos {τ : ℝ} (hτ : 0 < τ) (B : ℝ) : 0 < pressClip21Eta τ B := by
  rw [pressClip21Eta_def]
  split_ifs with hle
  · exact zero_lt_one
  · exact div_pos hτ (hτ.trans (not_le.1 hle))

/-- For `τ ≥ 0`, `pressClip21Eta τ B ≤ 1`. -/
theorem pressClip21Eta_le_one {τ : ℝ} (hτ : 0 ≤ τ) (B : ℝ) : pressClip21Eta τ B ≤ 1 := by
  rw [pressClip21Eta_def]
  split_ifs with hle
  · exact le_rfl
  · have hB : 0 < B := hτ.trans_lt (not_le.1 hle)
    exact (div_le_one hB).2 (not_le.1 hle).le

end PressClip21Eta

section PressClip21Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}

/-- Combined state `(x_k, v_k)` for `Press-Clip21-GD`. -/
def pressClip21State (f : Fin n → E → ℝ) (C : E → E) (γ τ : ℝ) (x₀ : E) (vInit : Fin n → E) :
    ℕ → E × (Fin n → E)
  | 0 => (x₀, fun i ↦ vInit i + C (clip τ (gradient (f i) x₀ - vInit i)))
  | k + 1 =>
      let st := pressClip21State f C γ τ x₀ vInit k
      let xNext := st.1 - γ • ((n : ℝ)⁻¹ • ∑ i : Fin n, st.2 i)
      (xNext, fun i ↦ st.2 i + C (clip τ (gradient (f i) xNext - st.2 i)))

/-- Per-worker control variate sequence `v_k^i` of `Press-Clip21-GD` (`k ≥ 0`). -/
def pressClip21Vel (f : Fin n → E → ℝ) (C : E → E) (γ τ : ℝ) (x₀ : E) (vInit : Fin n → E)
    (k : ℕ) (i : Fin n) : E :=
  (pressClip21State f C γ τ x₀ vInit k).2 i

/-- Average control variate sequence `v_k = (n : ℝ)⁻¹ • ∑ i, v_k^i` of `Press-Clip21-GD`. -/
def pressClip21AvgVel (f : Fin n → E → ℝ) (C : E → E) (γ τ : ℝ) (x₀ : E) (vInit : Fin n → E)
    (k : ℕ) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, pressClip21Vel f C γ τ x₀ vInit k i

/-- Primal iterate sequence `x_k` of `Press-Clip21-GD` (`k ≥ 0`). -/
def pressClip21Iter (f : Fin n → E → ℝ) (C : E → E) (γ τ : ℝ) (x₀ : E) (vInit : Fin n → E)
    (k : ℕ) : E :=
  (pressClip21State f C γ τ x₀ vInit k).1

/-- Shifted worker control variate `v_{k-1}^i` (`vInit i` at `k = 0`, `v_m^i` at `k = m + 1`). -/
def pressClip21PrevVel (f : Fin n → E → ℝ) (C : E → E) (γ τ : ℝ) (x₀ : E) (vInit : Fin n → E) :
    ℕ → Fin n → E
  | 0 => vInit
  | k + 1 => pressClip21Vel f C γ τ x₀ vInit k

/-- Lyapunov function `φ_k = f x_k - fInf + (γ / (n * β)) * ∑ i, ‖∇ f_i x_k - v_k^i‖ ^ 2`. -/
def pressClip21Lyapunov (f : Fin n → E → ℝ) (fInf : ℝ) (C : E → E) (γ τ β : ℝ)
    (x₀ : E) (vInit : Fin n → E) (k : ℕ) : ℝ :=
  let x := pressClip21Iter f C γ τ x₀ vInit k
  (n : ℝ)⁻¹ * (∑ i : Fin n, f i x) - fInf +
    (γ / ((n : ℝ) * β)) * ∑ i : Fin n,
      ‖gradient (f i) x - pressClip21Vel f C γ τ x₀ vInit k i‖ ^ 2

@[simp, grind =]
theorem pressClip21Iter_zero (f : Fin n → E → ℝ) (C : E → E) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) : pressClip21Iter f C γ τ x₀ vInit 0 = x₀ := by rfl

@[simp, grind =]
theorem pressClip21Iter_succ (f : Fin n → E → ℝ) (C : E → E) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) (k : ℕ) :
    pressClip21Iter f C γ τ x₀ vInit (k + 1) =
      pressClip21Iter f C γ τ x₀ vInit k - γ • pressClip21AvgVel f C γ τ x₀ vInit k := by rfl

@[simp, grind =]
theorem pressClip21Vel_zero (f : Fin n → E → ℝ) (C : E → E) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) (i : Fin n) :
    pressClip21Vel f C γ τ x₀ vInit 0 i =
      vInit i + C (clip τ (gradient (f i) x₀ - vInit i)) := by rfl

@[simp, grind =]
theorem pressClip21Vel_succ (f : Fin n → E → ℝ) (C : E → E) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) (k : ℕ) (i : Fin n) :
    pressClip21Vel f C γ τ x₀ vInit (k + 1) i =
      let vPrev := pressClip21Vel f C γ τ x₀ vInit k i
      let xNext := pressClip21Iter f C γ τ x₀ vInit k - γ • pressClip21AvgVel f C γ τ x₀ vInit k
      vPrev + C (clip τ (gradient (f i) xNext - vPrev)) := by rfl

/-- Step recurrence for `pressClip21Vel` written in terms of `pressClip21Iter (k + 1)`. -/
theorem pressClip21Vel_succ_eq (f : Fin n → E → ℝ) (C : E → E) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) (k : ℕ) (i : Fin n) :
    pressClip21Vel f C γ τ x₀ vInit (k + 1) i =
      pressClip21Vel f C γ τ x₀ vInit k i +
        C (clip τ (gradient (f i) (pressClip21Iter f C γ τ x₀ vInit (k + 1)) -
          pressClip21Vel f C γ τ x₀ vInit k i)) := by rfl

@[simp, grind =]
theorem pressClip21PrevVel_zero (f : Fin n → E → ℝ) (C : E → E) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) (i : Fin n) :
    pressClip21PrevVel f C γ τ x₀ vInit 0 i = vInit i := by rfl

@[simp, grind =]
theorem pressClip21PrevVel_succ (f : Fin n → E → ℝ) (C : E → E) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) (k : ℕ) (i : Fin n) :
    pressClip21PrevVel f C γ τ x₀ vInit (k + 1) i = pressClip21Vel f C γ τ x₀ vInit k i := by rfl

/-- Unified recurrence `v_k^i = v_{k-1}^i + C (clip τ (∇ f_i(x_k) - v_{k-1}^i))` for all
`k ≥ 0`. -/
theorem pressClip21Vel_eq_prev_add (f : Fin n → E → ℝ) (C : E → E) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) (k : ℕ) (i : Fin n) :
    pressClip21Vel f C γ τ x₀ vInit k i =
      pressClip21PrevVel f C γ τ x₀ vInit k i +
        C (clip τ (gradient (f i) (pressClip21Iter f C γ τ x₀ vInit k) -
          pressClip21PrevVel f C γ τ x₀ vInit k i)) := by
  cases k <;> rfl

/-- Defining formula for `pressClip21AvgVel`. -/
theorem pressClip21AvgVel_def (f : Fin n → E → ℝ) (C : E → E) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) (k : ℕ) :
    pressClip21AvgVel f C γ τ x₀ vInit k =
      (n : ℝ)⁻¹ • ∑ i : Fin n, pressClip21Vel f C γ τ x₀ vInit k i := by rfl

/-- Initial value formula for `pressClip21AvgVel` at `k = 0`. -/
theorem pressClip21AvgVel_zero (f : Fin n → E → ℝ) (C : E → E) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) :
    pressClip21AvgVel f C γ τ x₀ vInit 0 =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (vInit i + C (clip τ (gradient (f i) x₀ - vInit i))) := by rfl

/-- Step value formula for `pressClip21AvgVel` at `k + 1`. -/
theorem pressClip21AvgVel_succ (f : Fin n → E → ℝ) (C : E → E) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) (k : ℕ) :
    pressClip21AvgVel f C γ τ x₀ vInit (k + 1) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, pressClip21Vel f C γ τ x₀ vInit (k + 1) i := by rfl

/-- Defining formula for `pressClip21Lyapunov`. -/
theorem pressClip21Lyapunov_def (f : Fin n → E → ℝ) (fInf : ℝ) (C : E → E) (γ τ β : ℝ)
    (x₀ : E) (vInit : Fin n → E) (k : ℕ) :
    pressClip21Lyapunov f fInf C γ τ β x₀ vInit k =
      let x := pressClip21Iter f C γ τ x₀ vInit k
      (n : ℝ)⁻¹ * (∑ i : Fin n, f i x) - fInf +
        (γ / ((n : ℝ) * β)) * ∑ i : Fin n,
          ‖gradient (f i) x - pressClip21Vel f C γ τ x₀ vInit k i‖ ^ 2 := by rfl

/-- Initial value formula for `pressClip21Lyapunov` at `k = 0`. -/
theorem pressClip21Lyapunov_zero (f : Fin n → E → ℝ) (fInf : ℝ) (C : E → E)
    (γ τ β : ℝ) (x₀ : E) (vInit : Fin n → E) :
    pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0 =
      (n : ℝ)⁻¹ * (∑ i : Fin n, f i x₀) - fInf +
        (γ / ((n : ℝ) * β)) * ∑ i : Fin n,
          ‖gradient (f i) x₀ - pressClip21Vel f C γ τ x₀ vInit 0 i‖ ^ 2 := by rfl

/-- Step value formula for `pressClip21Lyapunov` at `k + 1`. -/
theorem pressClip21Lyapunov_succ (f : Fin n → E → ℝ) (fInf : ℝ) (C : E → E)
    (γ τ β : ℝ) (x₀ : E) (vInit : Fin n → E) (k : ℕ) :
    pressClip21Lyapunov f fInf C γ τ β x₀ vInit (k + 1) =
      let x := pressClip21Iter f C γ τ x₀ vInit (k + 1)
      (n : ℝ)⁻¹ * (∑ i : Fin n, f i x) - fInf +
        (γ / ((n : ℝ) * β)) * ∑ i : Fin n,
          ‖gradient (f i) x - pressClip21Vel f C γ τ x₀ vInit (k + 1) i‖ ^ 2 := by rfl

end PressClip21Defs

/-! ### Residual, velocity, and stepsize auxiliary bounds -/

section AuxiliaryBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Per-worker residual recursion for `Press-Clip21-GD`:
`‖∇ f_i(x_{k+1}) - v_k^i‖ ≤ max 0 (‖∇ f_i(x_k) - v_{k-1}^i‖ - τ) + LMax * γ * ‖v_k‖ +
√(1 - α) * τ` for all `k ≥ 0`. -/
theorem norm_grad_sub_pressClip21Vel_le {n : ℕ} {f : Fin n → E → ℝ} {L : Fin n → ℝ}
    {LMax : ℝ} (hf : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L i ≤ LMax) {C : E → E} {α : ℝ}
    (hC : IsContractiveCompressor C α) {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ)
    (x₀ : E) (vInit : Fin n → E) (k : ℕ) (i : Fin n) :
    ‖gradient (f i) (pressClip21Iter f C γ τ x₀ vInit (k + 1)) -
        pressClip21Vel f C γ τ x₀ vInit k i‖ ≤
      max 0 (‖gradient (f i) (pressClip21Iter f C γ τ x₀ vInit k) -
        pressClip21PrevVel f C γ τ x₀ vInit k i‖ - τ) +
      LMax * γ * ‖pressClip21AvgVel f C γ τ x₀ vInit k‖ +
      Real.sqrt (1 - α) * τ := by
  set xk := pressClip21Iter f C γ τ x₀ vInit k
  set xNext := pressClip21Iter f C γ τ x₀ vInit (k + 1)
  set vk := pressClip21Vel f C γ τ x₀ vInit k i
  set vPrev := pressClip21PrevVel f C γ τ x₀ vInit k i
  set vAvg := pressClip21AvgVel f C γ τ x₀ vInit k
  set m := gradient (f i) xk - vPrev
  have htri1 : ‖gradient (f i) xNext - vk‖ ≤
      ‖gradient (f i) xk - vk‖ + ‖gradient (f i) xNext - gradient (f i) xk‖ := by
    simpa [sub_add_sub_cancel] using
      norm_add_le (gradient (f i) xk - vk) (gradient (f i) xNext - gradient (f i) xk)
  have hsmooth : ‖gradient (f i) xNext - gradient (f i) xk‖ ≤ LMax * γ * ‖vAvg‖ := by
    have hlip := (hf i).lipschitz xNext xk
    have hdx : ‖xNext - xk‖ = γ * ‖vAvg‖ := by
      have hsub : xNext - xk = -(γ • vAvg) := by
        dsimp only [xNext, xk, vAvg]; rw [pressClip21Iter_succ]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hγ]
    rw [hdx] at hlip
    calc ‖gradient (f i) xNext - gradient (f i) xk‖ ≤ L i * (γ * ‖vAvg‖) := hlip
      _ ≤ LMax * (γ * ‖vAvg‖) :=
          mul_le_mul_of_nonneg_right (hLMax i) (mul_nonneg hγ (norm_nonneg _))
      _ = LMax * γ * ‖vAvg‖ := by ring
  have hvk : ‖gradient (f i) xk - vk‖ ≤ max 0 (‖m‖ - τ) + Real.sqrt (1 - α) * τ := by
    have hsub : gradient (f i) xk - vk = (m - clip τ m) + (clip τ m - C (clip τ m)) := by
      dsimp only [vk, m, xk, vPrev]; rw [pressClip21Vel_eq_prev_add]; abel
    have htri2 := norm_add_le (m - clip τ m) (clip τ m - C (clip τ m))
    rw [← hsub] at htri2
    have hclip : ‖m - clip τ m‖ = max 0 (‖m‖ - τ) := by
      rw [norm_sub_rev, norm_clip_sub_eq_max hτ]
    have hcomp : ‖clip τ m - C (clip τ m)‖ ≤ Real.sqrt (1 - α) * τ :=
      (hC.sub_norm_le (clip τ m)).trans
        (mul_le_mul_of_nonneg_left (norm_clip_le hτ m) (Real.sqrt_nonneg _))
    linarith
  linarith

omit [CompleteSpace E] in
/-- Norm bound on the worker-averaged compressed-clipped discrepancy: when `‖w i‖ ≤ B` and
`τ ≤ B`, `‖(1 / n) • ∑ i, (C (clip τ (w i)) - w i)‖ ≤ √(1 - α) * τ + (B - τ)`. -/
theorem norm_avg_compress_clip_sub_le {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) {C : E → E} {α τ B : ℝ}
    (hC : IsContractiveCompressor C α) (hτ : 0 ≤ τ) (hB : τ ≤ B) (w : Fin n → E)
    (hw : ∀ i : Fin n, ‖w i‖ ≤ B) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (C (clip τ (w i)) - w i)‖ ≤
      Real.sqrt (1 - α) * τ + (B - τ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by simpa using hne.card_pos)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
  have hsum : ∑ i : Fin n, ‖C (clip τ (w i)) - w i‖ ≤
      ∑ _ : Fin n, (Real.sqrt (1 - α) * τ + (B - τ)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have htri : ‖C (clip τ (w i)) - w i‖ ≤
        ‖C (clip τ (w i)) - clip τ (w i)‖ + ‖clip τ (w i) - w i‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (C (clip τ (w i)) - clip τ (w i)) (clip τ (w i) - w i)
    have hc1 : ‖C (clip τ (w i)) - clip τ (w i)‖ ≤ Real.sqrt (1 - α) * τ :=
      (hC.norm_sub_le (clip τ (w i))).trans
        (mul_le_mul_of_nonneg_left (norm_clip_le hτ (w i)) (Real.sqrt_nonneg _))
    have hc2 : ‖clip τ (w i) - w i‖ ≤ B - τ := by
      rw [norm_clip_sub_eq_max hτ]
      exact max_le (sub_nonneg.2 hB) (sub_le_sub_right (hw i) τ)
    linarith
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (C (clip τ (w i)) - w i)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖C (clip τ (w i)) - w i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (Real.sqrt (1 - α) * τ + (B - τ)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
    _ = Real.sqrt (1 - α) * τ + (B - τ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- Initial average velocity bound `‖v_0‖ ≤ √(4 / γ * φ₀) + 2 * (B - (1 - √(1 - α)) * τ)` when
`vInit = 0`, `B = max_i ‖∇ f_i(x₀)‖ > τ`, and `0 < γ ≤ 2 / L`. -/
theorem norm_pressClip21AvgVel_zero_le {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) {f : Fin n → E → ℝ}
    {LObj fInf : ℝ} {x₀ : E} (hL_pos : 0 < LObj)
    (hf_diff : ∀ i : Fin n, DifferentiableAt ℝ (f i) x₀)
    (hfObj : TauCeti.HasLipschitzGrad LObj (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
      (gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
    {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α)
    {γ τ β : ℝ} (hτ : 0 ≤ τ) (hβ : 0 ≤ β) {vInit : Fin n → E} (hvInit : vInit = 0)
    (hB : τ < Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 2 / LObj) :
    let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
    let φ₀ := pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0
    ‖pressClip21AvgVel f C γ τ x₀ vInit 0‖ ≤
      Real.sqrt (4 / γ * φ₀) + 2 * (B - (1 - Real.sqrt (1 - α)) * τ) := by
  intro B φ₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by simpa using hne.card_pos)
  set fObj : E → ℝ := fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y
  have hv0_eq : pressClip21AvgVel f C γ τ x₀ vInit 0 = gradient fObj x₀ +
      (n : ℝ)⁻¹ • ∑ i : Fin n, (C (clip τ (gradient (f i) x₀)) - gradient (f i) x₀) := by
    rw [pressClip21AvgVel_zero, hvInit, gradient_avg f hf_diff, ← smul_add,
      ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp
  have havg_le := norm_avg_compress_clip_sub_le hne hC hτ hB.le (fun i ↦ gradient (f i) x₀)
    (fun i ↦ Finset.le_sup' (fun j : Fin n ↦ ‖gradient (f j) x₀‖) (Finset.mem_univ i))
  have htri : ‖pressClip21AvgVel f C γ τ x₀ vInit 0‖ ≤
      ‖gradient fObj x₀‖ + Real.sqrt (1 - α) * τ + (B - τ) := by
    have h1 := norm_add_le (gradient fObj x₀)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, (C (clip τ (gradient (f i) x₀)) - gradient (f i) x₀))
    rw [← hv0_eq] at h1; linarith
  have hF₀_nn : 0 ≤ fObj x₀ - fInf := sub_nonneg.2 (hlow x₀)
  have hF₀_le_φ₀ : fObj x₀ - fInf ≤ φ₀ := by
    dsimp only [φ₀]; rw [pressClip21Lyapunov_zero]
    have hpen : 0 ≤ (γ / ((n : ℝ) * β)) *
        ∑ i : Fin n, ‖gradient (f i) x₀ - pressClip21Vel f C γ τ x₀ vInit 0 i‖ ^ 2 :=
      mul_nonneg (div_nonneg hγ_pos.le (mul_nonneg hn_pos.le hβ))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hgrad_le : ‖gradient fObj x₀‖ ≤ Real.sqrt (4 / γ * φ₀) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; refine Real.sqrt_le_sqrt ?_
    have h2L : 2 * LObj ≤ 4 / γ := by
      rw [le_div_iff₀ hγ_pos]; linarith [(le_div_iff₀ hL_pos).1 hγ_le]
    calc ‖gradient fObj x₀‖ ^ 2
        ≤ 2 * LObj * (fObj x₀ - fInf) :=
            HasLipschitzGrad.norm_grad_sq_le_two_mul_sub hfObj hlow x₀
      _ ≤ 2 * LObj * φ₀ := mul_le_mul_of_nonneg_left hF₀_le_φ₀ (by positivity)
      _ ≤ (4 / γ) * φ₀ := mul_le_mul_of_nonneg_right h2L (hF₀_nn.trans hF₀_le_φ₀)
  have hM_nn : 0 ≤ B - (1 - Real.sqrt (1 - α)) * τ := by
    have hsqrt_le : Real.sqrt (1 - α) ≤ 1 :=
      Real.sqrt_le_iff.2 ⟨zero_le_one, by linarith [hC.pos]⟩
    have h1 : (1 - Real.sqrt (1 - α)) * τ ≤ 1 * τ :=
      mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg (1 - α)]) hτ
    linarith
  have halg : Real.sqrt (1 - α) * τ + (B - τ) = B - (1 - Real.sqrt (1 - α)) * τ := by ring
  linarith

/-- Inductive velocity bound for `k ≥ 1`: under bounded residuals `‖∇ f_i(x_k) - v_{k-1}^i‖ ≤ B`,
previous velocity and gradient bounds, and `0 < γ ≤ (1 - 1 / √2) / L`,
`‖v_k‖ ≤ √(4 / γ * φ₀) + 2 * (B - (1 - √(1 - α)) * τ)`. -/
theorem norm_pressClip21AvgVel_le {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) {f : Fin n → E → ℝ} {LObj fInf : ℝ}
    (hL_pos : 0 < LObj)
    (hfObj : TauCeti.HasLipschitzGrad LObj (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
      (gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)))
    {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α)
    {γ τ β : ℝ} (hτ : 0 ≤ τ) (x₀ : E) (vInit : Fin n → E) {k : ℕ} (hk : 1 ≤ k)
    (hf_diff : ∀ i : Fin n, DifferentiableAt ℝ (f i) (pressClip21Iter f C γ τ x₀ vInit k))
    (hB : τ < Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖))
    (hm : ∀ i : Fin n,
      ‖gradient (f i) (pressClip21Iter f C γ τ x₀ vInit k) -
        pressClip21PrevVel f C γ τ x₀ vInit k i‖ ≤
      Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖))
    (hv_prev : ‖pressClip21AvgVel f C γ τ x₀ vInit (k - 1)‖ ≤
      Real.sqrt (4 / γ * pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0) +
        2 * (Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖) -
          (1 - Real.sqrt (1 - α)) * τ))
    (hg_prev : ‖gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
        (pressClip21Iter f C γ τ x₀ vInit (k - 1))‖ ≤
      Real.sqrt (2 / γ * pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ (1 - 1 / Real.sqrt 2) / LObj) :
    let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
    let φ₀ := pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0
    ‖pressClip21AvgVel f C γ τ x₀ vInit k‖ ≤
      Real.sqrt (4 / γ * φ₀) + 2 * (B - (1 - Real.sqrt (1 - α)) * τ) := by
  intro B φ₀
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one] at hv_prev hg_prev
  set fObj : E → ℝ := fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y
  set xPrev := pressClip21Iter f C γ τ x₀ vInit m
  set xCur := pressClip21Iter f C γ τ x₀ vInit (m + 1)
  set vPrevAvg := pressClip21AvgVel f C γ τ x₀ vInit m
  have hvk_eq : pressClip21AvgVel f C γ τ x₀ vInit (m + 1) =
      gradient fObj xCur + (n : ℝ)⁻¹ • ∑ i : Fin n,
        (C (clip τ (gradient (f i) xCur - pressClip21Vel f C γ τ x₀ vInit m i)) -
          (gradient (f i) xCur - pressClip21Vel f C γ τ x₀ vInit m i)) := by
    rw [pressClip21AvgVel_succ, gradient_avg f hf_diff, ← smul_add,
      ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pressClip21Vel_succ_eq]; abel
  have havg_le := norm_avg_compress_clip_sub_le hne hC hτ hB.le
    (fun i ↦ gradient (f i) xCur - pressClip21Vel f C γ τ x₀ vInit m i) hm
  have halg : Real.sqrt (1 - α) * τ + (B - τ) = B - (1 - Real.sqrt (1 - α)) * τ := by ring
  have hstep1 : ‖pressClip21AvgVel f C γ τ x₀ vInit (m + 1)‖ ≤
      ‖gradient fObj xCur‖ + (B - (1 - Real.sqrt (1 - α)) * τ) := by
    have h1 := norm_add_le (gradient fObj xCur) ((n : ℝ)⁻¹ • ∑ i : Fin n,
      (C (clip τ (gradient (f i) xCur - pressClip21Vel f C γ τ x₀ vInit m i)) -
        (gradient (f i) xCur - pressClip21Vel f C γ τ x₀ vInit m i)))
    rw [← hvk_eq] at h1; linarith
  have hsqrt2_gt : 1 < Real.sqrt 2 :=
    lt_of_eq_of_lt Real.sqrt_one.symm (Real.sqrt_lt_sqrt zero_le_one one_lt_two)
  have hLγ_le : LObj * γ ≤ 1 - 1 / Real.sqrt 2 := by
    rw [mul_comm]; exact (le_div_iff₀ hL_pos).1 hγ_le
  have hLγ_half : LObj * γ ≤ 1 / 2 := by
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩
    have hinv : 1 / 2 ≤ 1 / Real.sqrt 2 :=
      one_div_le_one_div_of_le (zero_lt_one.trans hsqrt2_gt) hsqrt2_le
    linarith
  have hgrad_cur : ‖gradient fObj xCur‖ ≤ ‖gradient fObj xPrev‖ + LObj * γ * ‖vPrevAvg‖ := by
    have htri : ‖gradient fObj xCur‖ ≤
        ‖gradient fObj xPrev‖ + ‖gradient fObj xCur - gradient fObj xPrev‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (gradient fObj xPrev) (gradient fObj xCur - gradient fObj xPrev)
    have hlip := hfObj.lipschitz xCur xPrev
    have hdx : ‖xCur - xPrev‖ = γ * ‖vPrevAvg‖ := by
      have hsub : xCur - xPrev = -(γ • vPrevAvg) := by
        dsimp only [xCur, xPrev, vPrevAvg]; rw [pressClip21Iter_succ]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le]
    rw [hdx] at hlip; nlinarith [hfObj.nonneg]
  set R := Real.sqrt (4 / γ * φ₀)
  set M := B - (1 - Real.sqrt (1 - α)) * τ
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hM_nn : 0 ≤ M := by
    have hsqrt_le : Real.sqrt (1 - α) ≤ 1 :=
      Real.sqrt_le_iff.2 ⟨zero_le_one, by linarith [hC.pos]⟩
    have h1 : (1 - Real.sqrt (1 - α)) * τ ≤ 1 * τ :=
      mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg (1 - α)]) hτ
    linarith
  have hsqrt_eq : Real.sqrt (2 / γ * φ₀) = (1 / Real.sqrt 2) * R := by
    rw [show 2 / γ * φ₀ = (1 / 2) * (4 / γ * φ₀) by ring, Real.sqrt_mul (by positivity),
      one_div, Real.sqrt_inv, one_div]
  have h1 : (LObj * γ + 1 / Real.sqrt 2) * R ≤ 1 * R :=
    mul_le_mul_of_nonneg_right (by linarith) hR_nn
  have h2 : (2 * (LObj * γ) + 1) * M ≤ 2 * M :=
    mul_le_mul_of_nonneg_right (by linarith) hM_nn
  have h3 : LObj * γ * ‖vPrevAvg‖ ≤ LObj * γ * (R + 2 * M) :=
    mul_le_mul_of_nonneg_left hv_prev (mul_nonneg hfObj.nonneg hγ_pos.le)
  linarith

private lemma sqrt_add_le_sqrt_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma four_mul_LMax_mul_sqrt_gamma_mul_lyapunov_zero_le_of_den_le {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) {f : Fin n → E → ℝ} {fInf LMax : ℝ}
    {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α) {γ τ β d : ℝ}
    (hτ : 0 < τ) (hLMax : 0 < LMax) (hβ_pos : 0 < β) (hd_pos : 0 < d)
    (hd_le : d ≤ 2 * Real.sqrt β) {x₀ : E} {vInit : Fin n → E} (hvInit : vInit = 0)
    (hF₀ : 0 ≤ (n : ℝ)⁻¹ * (∑ i : Fin n, f i x₀) - fInf) (hγ_pos : 0 < γ)
    (hγ_le :
      let F₀ := (n : ℝ)⁻¹ * (∑ i : Fin n, f i x₀) - fInf
      let G₀ := Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (max 0 (‖gradient (f i) x₀‖ - τ) + Real.sqrt (1 - α) * τ) ^ 2)
      let num := (1 - Real.sqrt (1 - α)) * τ
      F₀ + G₀ = 0 ∨ γ ≤ num ^ 2 / (16 * LMax ^ 2 *
        (Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (d * LMax))) ^ 2)) :
    4 * LMax * Real.sqrt (γ * pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0) ≤
      (1 - Real.sqrt (1 - α)) * τ / 2 := by
  dsimp only at hγ_le
  set F₀ := (n : ℝ)⁻¹ * (∑ i : Fin n, f i x₀) - fInf
  set G₀ := Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n,
    (max 0 (‖gradient (f i) x₀‖ - τ) + Real.sqrt (1 - α) * τ) ^ 2)
  set num := (1 - Real.sqrt (1 - α)) * τ
  change F₀ + G₀ = 0 ∨ γ ≤ num ^ 2 / (16 * LMax ^ 2 *
    (Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (d * LMax))) ^ 2) at hγ_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by simpa using hne.card_pos)
  have hsqrt_lt : Real.sqrt (1 - α) < 1 :=
    lt_of_lt_of_eq (Real.sqrt_lt_sqrt hC.one_sub_nonneg hC.one_sub_lt_one) Real.sqrt_one
  have hc₃_pos : 0 < (1 - Real.sqrt (1 - α)) / 2 := by linarith
  have hnum_pos : 0 < num := mul_pos (by linarith) hτ
  have hG₀_nn : 0 ≤ G₀ := Real.sqrt_nonneg _
  have hsqrt_β_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ_pos
  have hGtilde : (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖gradient (f i) x₀ - pressClip21Vel f C γ τ x₀ vInit 0 i‖ ^ 2 ≤ G₀ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.2 hn_pos.le)
    set g := gradient (f i) x₀
    have hi_le : ‖g - pressClip21Vel f C γ τ x₀ vInit 0 i‖ ≤
        max 0 (‖g‖ - τ) + Real.sqrt (1 - α) * τ := by
      have hsub : g - pressClip21Vel f C γ τ x₀ vInit 0 i =
          (g - clip τ g) + (clip τ g - C (clip τ g)) := by
        rw [pressClip21Vel_zero, hvInit]; simp only [Pi.zero_apply, sub_zero, zero_add]; abel
      have htri := norm_add_le (g - clip τ g) (clip τ g - C (clip τ g))
      rw [← hsub] at htri
      have hc1 : ‖g - clip τ g‖ = max 0 (‖g‖ - τ) := by
        rw [norm_sub_rev, norm_clip_sub_eq_max hτ.le]
      have hc2 : ‖clip τ g - C (clip τ g)‖ ≤ Real.sqrt (1 - α) * τ :=
        (hC.sub_norm_le (clip τ g)).trans
          (mul_le_mul_of_nonneg_left (norm_clip_le hτ.le g) (Real.sqrt_nonneg _))
      linarith
    exact pow_le_pow_left₀ (norm_nonneg _) hi_le 2
  set Gtilde := (n : ℝ)⁻¹ * ∑ i : Fin n,
    ‖gradient (f i) x₀ - pressClip21Vel f C γ τ x₀ vInit 0 i‖ ^ 2
  have hφ₀_le : pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0 ≤ F₀ + (γ / β) * G₀ ^ 2 := by
    rw [pressClip21Lyapunov_zero]
    have hrew : (γ / ((n : ℝ) * β)) * ∑ i : Fin n,
        ‖gradient (f i) x₀ - pressClip21Vel f C γ τ x₀ vInit 0 i‖ ^ 2 =
        (γ / β) * Gtilde := by
      dsimp only [Gtilde]; ring
    have hmul : (γ / β) * Gtilde ≤ (γ / β) * G₀ ^ 2 :=
      mul_le_mul_of_nonneg_left hGtilde (div_nonneg hγ_pos.le hβ_pos.le)
    dsimp only [F₀]; linarith
  rcases eq_or_lt_of_le (add_nonneg hF₀ hG₀_nn) with hFG0 | hFG_pos
  · have hF0_eq : F₀ = 0 := by linarith
    have hG0_eq : G₀ = 0 := by linarith
    have hφ₀_le0 : pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0 ≤ 0 := by
      simpa [hF0_eq, hG0_eq] using hφ₀_le
    have hsqrt0 : Real.sqrt (γ * pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hγ_pos.le hφ₀_le0)
    rw [hsqrt0, mul_zero]
    exact div_nonneg hnum_pos.le zero_le_two
  · have hγ_le_val : γ ≤ num ^ 2 / (16 * LMax ^ 2 *
        (Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (d * LMax))) ^ 2) :=
      hγ_le.resolve_left hFG_pos.ne'
    have hpos : 0 < F₀ + 4 * (4 / Real.sqrt β) * ((1 - Real.sqrt (1 - α)) / 2) * τ /
        ((4 : ℝ) ^ 2 * LMax) * G₀ := by
      have hterm_nn : 0 ≤ F₀ + G₀ * num / (2 * Real.sqrt β * LMax) := by positivity
      have hterm_ne : F₀ + G₀ * num / (2 * Real.sqrt β * LMax) ≠ 0 := by
        intro heq
        have hF0_eq : F₀ = 0 := by
          have h1 : 0 ≤ G₀ * num / (2 * Real.sqrt β * LMax) := by positivity
          linarith
        have hG0_eq : G₀ = 0 := by
          have h1 : G₀ * num / (2 * Real.sqrt β * LMax) = 0 := by linarith
          rcases div_eq_zero_iff.1 h1 with hmul | hden
          · exact (mul_eq_zero.1 hmul).resolve_right hnum_pos.ne'
          · exact absurd hden (by positivity)
        linarith
      have hlt := lt_of_le_of_ne hterm_nn (Ne.symm hterm_ne)
      convert hlt using 1; dsimp only [num]; ring
    have hdiv_le : G₀ * num / (2 * Real.sqrt β * LMax) ≤ G₀ * num / (d * LMax) :=
      div_le_div_of_nonneg_left (mul_nonneg hG₀_nn hnum_pos.le) (by positivity)
        (mul_le_mul_of_nonneg_right hd_le hLMax.le)
    have hden_le :
        16 * LMax ^ 2 *
          (Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (2 * Real.sqrt β * LMax))) ^ 2 ≤
        16 * LMax ^ 2 * (Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (d * LMax))) ^ 2 := by
      have hsqrt_le : Real.sqrt (F₀ + G₀ * num / (2 * Real.sqrt β * LMax)) ≤
          Real.sqrt (F₀ + G₀ * num / (d * LMax)) :=
        Real.sqrt_le_sqrt (add_le_add_right hdiv_le F₀)
      gcongr
    have hden_pos : 0 < 16 * LMax ^ 2 *
        (Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (2 * Real.sqrt β * LMax))) ^ 2 := by
      have hpos' : 0 < F₀ + G₀ * num / (2 * Real.sqrt β * LMax) := by
        convert hpos using 1; dsimp only [num]; ring
      have hs : 0 < Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (2 * Real.sqrt β * LMax)) := by
        linarith [Real.sqrt_nonneg F₀, Real.sqrt_pos.2 hpos']
      positivity
    have hγ_le_2sqrt : γ ≤ num ^ 2 / (16 * LMax ^ 2 *
        (Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (2 * Real.sqrt β * LMax))) ^ 2) :=
      hγ_le_val.trans (div_le_div_of_nonneg_left (sq_nonneg num) hden_pos hden_le)
    have hγ_le' : γ ≤ 4 * ((1 - Real.sqrt (1 - α)) / 2) ^ 2 * τ ^ 2 /
        ((4 : ℝ) ^ 2 * LMax ^ 2 * (Real.sqrt F₀ + Real.sqrt (F₀ +
          4 * (4 / Real.sqrt β) * ((1 - Real.sqrt (1 - α)) / 2) * τ /
            ((4 : ℝ) ^ 2 * LMax) * G₀)) ^ 2) := by
      have hnum_eq : 4 * ((1 - Real.sqrt (1 - α)) / 2) ^ 2 * τ ^ 2 = num ^ 2 := by
        dsimp only [num]; ring
      have hden_eq : (4 : ℝ) ^ 2 * LMax ^ 2 * (Real.sqrt F₀ + Real.sqrt (F₀ +
            4 * (4 / Real.sqrt β) * ((1 - Real.sqrt (1 - α)) / 2) * τ /
              ((4 : ℝ) ^ 2 * LMax) * G₀)) ^ 2 =
          16 * LMax ^ 2 *
            (Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (2 * Real.sqrt β * LMax))) ^ 2 := by
        dsimp only [num]; ring_nf
      rw [hnum_eq, hden_eq]; exact hγ_le_2sqrt
    have hbound := stepsize_sqrt_linear_bound (c₁ := 4) (c₂ := 4 / Real.sqrt β)
      (c₃ := (1 - Real.sqrt (1 - α)) / 2) (F₀ := F₀) (G₀ := G₀) (τ := τ) (L := LMax) (γ := γ)
      (by positivity) (by positivity) hc₃_pos hF₀ hG₀_nn hτ hLMax hpos hγ_pos.le hγ_le'
    have hsqrt_tri : Real.sqrt (γ * pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0) ≤
        Real.sqrt (γ * F₀) + (γ / Real.sqrt β) * G₀ := by
      have h1 : Real.sqrt (γ * pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0) ≤
          Real.sqrt (γ * F₀ + (γ / Real.sqrt β * G₀) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        have hsq : γ * (F₀ + (γ / β) * G₀ ^ 2) = γ * F₀ + (γ / Real.sqrt β * G₀) ^ 2 := by
          have hdiv_sq : (γ / Real.sqrt β * G₀) ^ 2 =
              γ ^ 2 / (Real.sqrt β) ^ 2 * G₀ ^ 2 := by ring
          rw [hdiv_sq, Real.sq_sqrt hβ_pos.le]; ring
        nlinarith [hφ₀_le, hγ_pos.le]
      have h2 :=
        sqrt_add_le_sqrt_add (mul_nonneg hγ_pos.le hF₀) (sq_nonneg (γ / Real.sqrt β * G₀))
      rw [Real.sqrt_sq (by positivity)] at h2
      exact h1.trans h2
    have halg1 : 4 * LMax * (Real.sqrt (γ * F₀) + (γ / Real.sqrt β) * G₀) =
        4 * LMax * Real.sqrt (γ * F₀) + (4 / Real.sqrt β) * LMax * G₀ * γ := by ring
    have halg2 : ((1 - Real.sqrt (1 - α)) / 2) * τ = (1 - Real.sqrt (1 - α)) * τ / 2 := by ring
    nlinarith [hsqrt_tri, hbound, halg1, halg2, hLMax]

/-- Radical-linear stepsize bound with sharp denominator `2 * √β * LMax`, valid for all
`β > 0`. -/
theorem four_mul_LMax_mul_sqrt_gamma_mul_lyapunov_zero_le {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) {f : Fin n → E → ℝ} {fInf LMax : ℝ}
    {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α) {γ τ β : ℝ}
    (hτ : 0 < τ) (hLMax : 0 < LMax) (hβ : 0 < β) {x₀ : E} {vInit : Fin n → E}
    (hvInit : vInit = 0) (hF₀ : 0 ≤ (n : ℝ)⁻¹ * (∑ i : Fin n, f i x₀) - fInf) (hγ_pos : 0 < γ)
    (hγ_le :
      let F₀ := (n : ℝ)⁻¹ * (∑ i : Fin n, f i x₀) - fInf
      let G₀ := Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (max 0 (‖gradient (f i) x₀‖ - τ) + Real.sqrt (1 - α) * τ) ^ 2)
      let num := (1 - Real.sqrt (1 - α)) * τ
      F₀ + G₀ = 0 ∨ γ ≤ num ^ 2 / (16 * LMax ^ 2 *
        (Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (2 * Real.sqrt β * LMax))) ^ 2)) :
    4 * LMax * Real.sqrt (γ * pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0) ≤
      (1 - Real.sqrt (1 - α)) * τ / 2 :=
  four_mul_LMax_mul_sqrt_gamma_mul_lyapunov_zero_le_of_den_le hne hC hτ hLMax hβ
    (by positivity) le_rfl hvInit hF₀ hγ_pos hγ_le

/-- Radical-linear stepsize bound with denominator `2 * β * LMax`, valid when `0 < β ≤ 1`. -/
theorem four_mul_LMax_mul_sqrt_gamma_mul_lyapunov_zero_le_of_le_one {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) {f : Fin n → E → ℝ} {fInf LMax : ℝ}
    {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α) {γ τ β : ℝ}
    (hτ : 0 < τ) (hLMax : 0 < LMax) (hβ_pos : 0 < β) (hβ_le : β ≤ 1)
    {x₀ : E} {vInit : Fin n → E} (hvInit : vInit = 0)
    (hF₀ : 0 ≤ (n : ℝ)⁻¹ * (∑ i : Fin n, f i x₀) - fInf) (hγ_pos : 0 < γ)
    (hγ_le :
      let F₀ := (n : ℝ)⁻¹ * (∑ i : Fin n, f i x₀) - fInf
      let G₀ := Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (max 0 (‖gradient (f i) x₀‖ - τ) + Real.sqrt (1 - α) * τ) ^ 2)
      let num := (1 - Real.sqrt (1 - α)) * τ
      F₀ + G₀ = 0 ∨ γ ≤ num ^ 2 / (16 * LMax ^ 2 *
        (Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (2 * β * LMax))) ^ 2)) :
    4 * LMax * Real.sqrt (γ * pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0) ≤
      (1 - Real.sqrt (1 - α)) * τ / 2 := by
  have hsqrt_β_le : Real.sqrt β ≤ 1 := Real.sqrt_le_iff.2 ⟨zero_le_one, by simpa using hβ_le⟩
  have hβ_le_sqrt : β ≤ Real.sqrt β := by
    nlinarith [Real.mul_self_sqrt hβ_pos.le, Real.sqrt_nonneg β]
  exact four_mul_LMax_mul_sqrt_gamma_mul_lyapunov_zero_le_of_den_le hne hC hτ hLMax hβ_pos
    (by positivity) (by linarith) hvInit hF₀ hγ_pos hγ_le

/-- Radical-linear stepsize bound with denominator `√(2 * β) * LMax`, valid for all `β > 0`. -/
theorem four_mul_LMax_mul_sqrt_gamma_mul_lyapunov_zero_le_of_sqrt_two_mul {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) {f : Fin n → E → ℝ} {fInf LMax : ℝ}
    {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α) {γ τ β : ℝ}
    (hτ : 0 < τ) (hLMax : 0 < LMax) (hβ_pos : 0 < β)
    {x₀ : E} {vInit : Fin n → E} (hvInit : vInit = 0)
    (hF₀ : 0 ≤ (n : ℝ)⁻¹ * (∑ i : Fin n, f i x₀) - fInf) (hγ_pos : 0 < γ)
    (hγ_le :
      let F₀ := (n : ℝ)⁻¹ * (∑ i : Fin n, f i x₀) - fInf
      let G₀ := Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (max 0 (‖gradient (f i) x₀‖ - τ) + Real.sqrt (1 - α) * τ) ^ 2)
      let num := (1 - Real.sqrt (1 - α)) * τ
      F₀ + G₀ = 0 ∨ γ ≤ num ^ 2 / (16 * LMax ^ 2 *
        (Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (Real.sqrt (2 * β) * LMax))) ^ 2)) :
    4 * LMax * Real.sqrt (γ * pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0) ≤
      (1 - Real.sqrt (1 - α)) * τ / 2 := by
  have hsqrt2_le : Real.sqrt (2 * β) ≤ 2 * Real.sqrt β := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [Real.sq_sqrt hβ_pos.le]
  exact four_mul_LMax_mul_sqrt_gamma_mul_lyapunov_zero_le_of_den_le hne hC hτ hLMax hβ_pos
    (Real.sqrt_pos.2 (by positivity)) hsqrt2_le hvInit hF₀ hγ_pos hγ_le

end AuxiliaryBounds

end Papers.arxiv_2305_18929

end
