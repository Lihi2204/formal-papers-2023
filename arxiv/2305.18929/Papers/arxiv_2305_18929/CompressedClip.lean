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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2305_18929.CompressedClipCounterexamples

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity

/-!
# Press-Clip21-GD Lyapunov Descent, Stationarity Convergence, and Non-Vacuity

Formalization, under standard Lean axioms, of the repaired multi-step Lyapunov descent theorems,
`O(1 / K)` expected squared-gradient stationarity rates under uniform random iterate selection,
and concrete two-worker Hilbert-space non-vacuity witnesses for `Press-Clip21-GD` from Khirirat,
Gorbunov, Horváth, Islamov, Karray, and Richtárik, *"Clip21: Error Feedback for Gradient
Clipping"* (`arXiv:2305.18929v1`):

1. **Multi-step Lyapunov descent**:
   - `pressClip21_lyapunov_descent`: joint induction establishing uniform worker residual bounds,
     average velocity bounds, and `φ_{k+1} ≤ φ_k - (γ / 2) * ‖∇ f(x_k)‖ ^ 2` for all `k ≥ 0` in
     both the active-clipping (`B > τ`) and clipping-free (`B ≤ τ`, including `B = 0`) regimes.
   - `pressClip21_lyapunov_descent_of_F₀` and `pressClip21_lyapunov_descent_explicit`: explicit
     `γ`-free stepsize formulations (including `F₀ = 0, B > τ` and `F₀ = G₀ = 0`).
2. **Sublinear `O(1 / K)` convergence under uniform iterate sampling**:
   `pressClip21_convergence_succ` (`{x_0, ..., x_K}`), `pressClip21_convergence`
   (`{x_0, ..., x_{K-1}}`, `K ≥ 1`), and `pressClip21_convergence_explicit`.
3. **Intended-domain non-vacuity witnesses**:
   - `pressClip21_nonvacuity_witness` on `EuclideanSpace ℝ (Fin 2)` with `n = 2` distinct smooth
     workers, active clipping `τ < B`, contractive compression `0 < α < 1`, and sharp `β > 0`.
   - `pressClip21_stationary_and_small_eta_nonvacuity_witness` covering both stationary `B = 0`
     (`F₀ = G₀ = 0`, `α = 1`, `η = 1`, `β = 1`) and active-clipping `η ≤ √(1 - α)`, `F₀ = 0`,
     `τ < B`.

## Main declarations

* `Papers.arxiv_2305_18929.pressClip21_lyapunov_descent`: repaired Lyapunov descent inequality
  for all `k : ℕ`.
* `Papers.arxiv_2305_18929.pressClip21_lyapunov_descent_of_F₀`,
  `Papers.arxiv_2305_18929.pressClip21_lyapunov_descent_explicit`: repaired Lyapunov descent under
  explicit `γ`-free stepsize bounds.
* `Papers.arxiv_2305_18929.pressClip21_convergence_succ`,
  `Papers.arxiv_2305_18929.pressClip21_convergence`,
  `Papers.arxiv_2305_18929.pressClip21_convergence_explicit`: `O(1 / K)` expected squared
  gradient norm bounds under `uniformFinPMF`.
* `Papers.arxiv_2305_18929.pressClip21_nonvacuity_witness`,
  `Papers.arxiv_2305_18929.pressClip21_stationary_and_small_eta_nonvacuity_witness`: concrete
  2-worker witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

From `Clip21-neurIPS.tex` (`arXiv:2305.18929v1`):

* Appendices Q–R (Theorem Q.1, Equation (88), lines 2258–2281 and 2498–2680):
  `pressClip21_lyapunov_descent`, `pressClip21_lyapunov_descent_of_F₀`,
  `pressClip21_lyapunov_descent_explicit`, `pressClip21_convergence_succ`,
  `pressClip21_convergence`, `pressClip21_convergence_explicit`, `pressClip21_nonvacuity_witness`,
  and `pressClip21_stationary_and_small_eta_nonvacuity_witness`.

## Formalization Notes

* Uses the guarded clipping factor `η = pressClip21Eta τ B` (evaluating to `1` when `B ≤ τ`,
  including `B = 0`) and the sharp unconditional contraction parameter
  `pressClip21Beta α η = 1 - (1 - (1 - √(1 - α)) * η) ^ 2 ∈ (0, α]` from
  `Papers.arxiv_2305_18929.CompressedClipCounterexamples`, resolving the `β = 0` boundary gap,
  the `α ≤ 1 / 2` sign obstruction, the active-clipping Young bound discrepancy, and the
  `F₀ = 0, B > τ` implicit stepsize obstruction in Theorem Q.1 (`arXiv:2305.18929v1`, lines
  2258–2281 and 2521–2543); see `CompressedClipCounterexamples.lean` and
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set PaperLib.Optimization
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_18929

/-! ### Repaired Lyapunov descent, `O(1 / K)` convergence, and non-vacuity -/

section RepairedConvergence

private lemma lyapunov_le_zero_of_descent (φ : ℕ → ℝ) (g : ℕ → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (k : ℕ) (hdesc : ∀ t : ℕ, t < k → φ (t + 1) ≤ φ t - (γ / 2) * g t ^ 2) : φ k ≤ φ 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      have hk := hdesc k (Nat.lt_succ_self k)
      have hnn : 0 ≤ (γ / 2) * g k ^ 2 := by positivity
      linarith [ih (fun t ht ↦ hdesc t (Nat.lt_succ_of_lt ht))]

private lemma pressClip21_lyapunov_descent_core {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) {f : Fin n → E → ℝ} {L : Fin n → ℝ}
    {LMax LObj fInf : ℝ}
    (hf : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L i ≤ LMax) (hLMax_pos : 0 < LMax) (hLObj_pos : 0 < LObj)
    (hfObj : TauCeti.HasLipschitzGrad LObj (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
      (gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
    {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α)
    {γ τ : ℝ} (hτ : 0 < τ) {x₀ : E} {vInit : Fin n → E}
    (hvInit : vInit = 0)
    (hγ_pos : 0 < γ)
    (hγ_1 : 2 * Real.sqrt (1 - α) * LMax * γ ≤ 1 - Real.sqrt (1 - α))
    (hγ_3 :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      let η := pressClip21Eta τ B
      let β := pressClip21Beta α η
      let β₁ := 2 * (max ((1 - β) * (1 + 2 / β)) ((1 - α) * (1 + 2 / α)) / β) *
        (LMax / LObj) ^ 2
      γ ≤ (1 - 1 / Real.sqrt 2) / (LObj * (1 + Real.sqrt (1 + 2 * β₁))))
    (hγ_4 :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      let η := pressClip21Eta τ B
      let β := pressClip21Beta α η
      let φ₀ := pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0
      4 * LMax * Real.sqrt (γ * φ₀) ≤ (1 - Real.sqrt (1 - α)) * τ / 2)
    (hstep :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      let η := pressClip21Eta τ B
      let β := pressClip21Beta α η
      let φ₀ := pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0
      B ≤ τ ∨
        2 * LMax * Real.sqrt (γ * φ₀) + 2 * LMax * γ * (B - (1 - Real.sqrt (1 - α)) * τ) ≤
          (1 - Real.sqrt (1 - α)) * τ / 2) :
    (let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
    let η := pressClip21Eta τ B
    let β := pressClip21Beta α η
    let fObj : E → ℝ := fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y
    ∀ k : ℕ,
      pressClip21Lyapunov f fInf C γ τ β x₀ vInit (k + 1) ≤
        pressClip21Lyapunov f fInf C γ τ β x₀ vInit k -
          (γ / 2) * ‖gradient fObj (pressClip21Iter f C γ τ x₀ vInit k)‖ ^ 2) := by
  intro B η β fObj
  dsimp only at hγ_3 hγ_4 hstep
  change 4 * LMax * Real.sqrt (γ * pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0) ≤
    (1 - Real.sqrt (1 - α)) * τ / 2 at hγ_4
  change B ≤ τ ∨
    2 * LMax * Real.sqrt (γ * pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0) +
      2 * LMax * γ * (B - (1 - Real.sqrt (1 - α)) * τ) ≤
      (1 - Real.sqrt (1 - α)) * τ / 2 at hstep
  set φ := pressClip21Lyapunov f fInf C γ τ β x₀ vInit
  set x := pressClip21Iter f C γ τ x₀ vInit
  set v := pressClip21Vel f C γ τ x₀ vInit
  set vPrev := pressClip21PrevVel f C γ τ x₀ vInit
  set vAvg := pressClip21AvgVel f C γ τ x₀ vInit
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by simpa using hne.card_pos)
  have hη_pos : 0 < η := pressClip21Eta_pos hτ B
  have hη_le : η ≤ 1 := pressClip21Eta_le_one hτ.le B
  have hβ_pos : 0 < β := pressClip21Beta_pos hC.pos hC.le_one hη_pos hη_le
  have hsqrt_le : Real.sqrt (1 - α) ≤ 1 :=
    Real.sqrt_le_iff.2 ⟨zero_le_one, by linarith [hC.pos]⟩
  have hsqrt2_gt : 1 < Real.sqrt 2 :=
    lt_of_eq_of_lt Real.sqrt_one.symm (Real.sqrt_lt_sqrt zero_le_one one_lt_two)
  have hnum_pos : 0 < 1 - 1 / Real.sqrt 2 := by
    rw [sub_pos, div_lt_one (zero_lt_one.trans hsqrt2_gt)]; exact hsqrt2_gt
  have hγ_LObj : γ ≤ (1 - 1 / Real.sqrt 2) / LObj := by
    have hden_ge : 1 ≤ 1 + Real.sqrt (1 + 2 * (2 * (max ((1 - β) * (1 + 2 / β))
        ((1 - α) * (1 + 2 / α)) / β) * (LMax / LObj) ^ 2)) := by
      linarith [Real.sqrt_nonneg (1 + 2 * (2 * (max ((1 - β) * (1 + 2 / β))
        ((1 - α) * (1 + 2 / α)) / β) * (LMax / LObj) ^ 2))]
    have h1 := mul_le_mul_of_nonneg_left hden_ge hLObj_pos.le; rw [mul_one] at h1
    exact hγ_3.trans (div_le_div_of_nonneg_left hnum_pos.le hLObj_pos h1)
  have hγ_2LObj : γ ≤ 2 / LObj := hγ_LObj.trans (div_le_div_of_nonneg_right
    (by linarith [one_div_pos.2 (zero_lt_one.trans hsqrt2_gt)]) hLObj_pos.le)
  have hγ_1LObj : γ ≤ 1 / LObj := hγ_LObj.trans (div_le_div_of_nonneg_right
    (by linarith [one_div_pos.2 (zero_lt_one.trans hsqrt2_gt)]) hLObj_pos.le)
  have hgrad_le_of_phi :
      ∀ t : ℕ, φ t ≤ φ 0 → ‖gradient fObj (x t)‖ ≤ Real.sqrt (2 / γ * φ 0) := by
    intro t ht
    have hF_le : fObj (x t) - fInf ≤ φ t := by
      dsimp only [φ]; rw [pressClip21Lyapunov_def]
      have hpen :
          0 ≤ (γ / ((n : ℝ) * β)) * ∑ i : Fin n, ‖gradient (f i) (x t) - v t i‖ ^ 2 :=
        mul_nonneg (div_nonneg hγ_pos.le (mul_nonneg hn_pos.le hβ_pos.le))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
    have h2L : 2 * LObj ≤ 2 / γ := by
      rw [le_div_iff₀ hγ_pos]; linarith [(le_div_iff₀ hLObj_pos).1 hγ_1LObj]
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    calc ‖gradient fObj (x t)‖ ^ 2
        ≤ 2 * LObj * (fObj (x t) - fInf) :=
            HasLipschitzGrad.norm_grad_sq_le_two_mul_sub hfObj hlow (x t)
      _ ≤ 2 * LObj * φ 0 := mul_le_mul_of_nonneg_left (hF_le.trans ht) (by positivity)
      _ ≤ (2 / γ) * φ 0 :=
          mul_le_mul_of_nonneg_right h2L
            ((sub_nonneg.2 (hlow (x t))).trans (hF_le.trans ht))
  by_cases hBτ : τ < B
  · set M : ℝ := B - (1 - Real.sqrt (1 - α)) * τ
    have hstep_b := hstep.resolve_left (not_le.2 hBτ)
    have hind : ∀ k : ℕ,
        (∀ i : Fin n, ‖gradient (f i) (x k) - vPrev k i‖ ≤ B) ∧
        ‖vAvg k‖ ≤ Real.sqrt (4 / γ * φ 0) + 2 * M ∧
        (∀ t < k, φ (t + 1) ≤ φ t - (γ / 2) * ‖gradient fObj (x t)‖ ^ 2) := by
      intro k
      induction k with
      | zero =>
          refine ⟨fun i ↦ ?_, ?_, fun t ht ↦ absurd ht (Nat.not_lt_zero t)⟩
          · dsimp only [x, vPrev]
            rw [pressClip21Iter_zero, pressClip21PrevVel_zero, hvInit, Pi.zero_apply, sub_zero]
            exact Finset.le_sup' (fun j : Fin n ↦ ‖gradient (f j) x₀‖) (Finset.mem_univ i)
          · exact norm_pressClip21AvgVel_zero_le hne hLObj_pos
              (fun i ↦ HasLipschitzGrad.differentiable (hf i) x₀)
              hfObj hlow hC hτ.le hβ_pos.le hvInit hBτ hγ_pos hγ_2LObj
      | succ k ih =>
          rcases ih with ⟨hm_k, hv_k, hdesc_k⟩
          have hφ_le_0 := lyapunov_le_zero_of_descent φ (fun t ↦ ‖gradient fObj (x t)‖)
            hγ_pos.le k hdesc_k
          have hLγv : LMax * γ * ‖vAvg k‖ ≤ (1 - Real.sqrt (1 - α)) * τ / 2 := by
            have h1 := mul_le_mul_of_nonneg_left hv_k (mul_nonneg hLMax_pos.le hγ_pos.le)
            have hsqrt_g : γ * Real.sqrt (4 / γ * φ 0) = 2 * Real.sqrt (γ * φ 0) := by
              conv_lhs => lhs; rw [← Real.sqrt_sq hγ_pos.le]
              rw [← Real.sqrt_mul (sq_nonneg γ),
                show γ ^ 2 * (4 / γ * φ 0) = 4 * (γ * φ 0) by field_simp [hγ_pos.ne'],
                show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
                Real.sqrt_sq zero_le_two]
            have h2 : LMax * γ * (Real.sqrt (4 / γ * φ 0) + 2 * M) =
                2 * LMax * Real.sqrt (γ * φ 0) + 2 * LMax * γ * M := by
              calc LMax * γ * (Real.sqrt (4 / γ * φ 0) + 2 * M)
                  = LMax * (γ * Real.sqrt (4 / γ * φ 0)) + 2 * LMax * γ * M := by ring
                _ = 2 * LMax * Real.sqrt (γ * φ 0) + 2 * LMax * γ * M := by
                    rw [hsqrt_g]; ring
            linarith
          have hm_succ : ∀ i : Fin n, ‖gradient (f i) (x (k + 1)) - v k i‖ ≤ B := by
            intro i
            have hcl1 :=
              norm_grad_sub_pressClip21Vel_le hf hLMax hC hγ_pos.le hτ.le x₀ vInit k i
            rcases le_total ‖gradient (f i) (x k) - vPrev k i‖ τ with hle | hgt
            · rw [max_eq_left (sub_nonpos.2 hle)] at hcl1
              have h1 : (1 + Real.sqrt (1 - α)) / 2 ≤ 1 := by linarith
              have hτ_le :
                  (1 - Real.sqrt (1 - α)) * τ / 2 + Real.sqrt (1 - α) * τ ≤ τ := by
                calc (1 - Real.sqrt (1 - α)) * τ / 2 + Real.sqrt (1 - α) * τ
                    = ((1 + Real.sqrt (1 - α)) / 2) * τ := by ring
                  _ ≤ 1 * τ := mul_le_mul_of_nonneg_right h1 hτ.le
                  _ = τ := one_mul τ
              linarith
            · rw [max_eq_right (sub_nonneg.2 hgt)] at hcl1
              have hm_i := hm_k i
              have hsub_nn : 0 ≤ (1 - Real.sqrt (1 - α)) * τ / 2 :=
                div_nonneg (mul_nonneg (sub_nonneg.2 hsqrt_le) hτ.le) zero_le_two
              linarith
          have hstep_k := pressClip21_lyapunov_step hne fInf hf hLMax hLObj_pos hfObj hC hτ
            hγ_pos hγ_3 x₀ vInit k hm_succ
          dsimp only at hstep_k
          change φ (k + 1) ≤ φ k - (γ / 2) * ‖gradient fObj (x k)‖ ^ 2 -
            (γ / 4) * ‖vAvg k‖ ^ 2 at hstep_k
          have hv_succ : ‖vAvg (k + 1)‖ ≤ Real.sqrt (4 / γ * φ 0) + 2 * M :=
            norm_pressClip21AvgVel_le hne hLObj_pos hfObj hC hτ.le x₀ vInit (Nat.le_add_left 1 k)
              (fun i ↦ HasLipschitzGrad.differentiable (hf i) (x (k + 1))) hBτ
              (fun i ↦ by rw [pressClip21PrevVel_succ]; exact hm_succ i)
              (by simpa [vAvg] using hv_k)
              (by simpa [fObj, x] using hgrad_le_of_phi k hφ_le_0) hγ_pos hγ_LObj
          refine ⟨fun i ↦ by simpa [vPrev, pressClip21PrevVel_succ] using hm_succ i,
            hv_succ, fun t ht ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 ht with hlt | rfl
          · exact hdesc_k t hlt
          · have hnn : 0 ≤ (γ / 4) * ‖vAvg t‖ ^ 2 := by positivity
            linarith
    exact fun k ↦ (hind (k + 1)).2.2 k (Nat.lt_succ_self k)
  · have hB_le_τ : B ≤ τ := not_lt.1 hBτ
    have hη_τ : pressClip21Eta τ τ = η := by
      dsimp only [η]; rw [pressClip21Eta_of_le hB_le_τ, pressClip21Eta_of_le le_rfl]
    have hγ_3' :
        let β' := pressClip21Beta α (pressClip21Eta τ τ)
        let β₁ := 2 * (max ((1 - β') * (1 + 2 / β')) ((1 - α) * (1 + 2 / α)) / β') *
          (LMax / LObj) ^ 2
        γ ≤ (1 - 1 / Real.sqrt 2) / (LObj * (1 + Real.sqrt (1 + 2 * β₁))) := by
      dsimp only; rw [hη_τ]; exact hγ_3
    have hind : ∀ k : ℕ,
        (∀ i : Fin n, ‖gradient (f i) (x k) - vPrev k i‖ ≤ τ) ∧
        (∀ t < k, φ (t + 1) ≤ φ t - (γ / 2) * ‖gradient fObj (x t)‖ ^ 2) := by
      intro k
      induction k with
      | zero =>
          refine ⟨fun i ↦ ?_, fun t ht ↦ absurd ht (Nat.not_lt_zero t)⟩
          dsimp only [x, vPrev]
          rw [pressClip21Iter_zero, pressClip21PrevVel_zero, hvInit, Pi.zero_apply, sub_zero]
          exact (Finset.le_sup' (fun j : Fin n ↦ ‖gradient (f j) x₀‖)
            (Finset.mem_univ i)).trans hB_le_τ
      | succ k ih =>
          rcases ih with ⟨hm_k, hdesc_k⟩
          have hφ_le_0 := lyapunov_le_zero_of_descent φ (fun t ↦ ‖gradient fObj (x t)‖)
            hγ_pos.le k hdesc_k
          have hv_k : ‖vAvg k‖ ≤ Real.sqrt (2 / γ * φ 0) + Real.sqrt (1 - α) * τ := by
            have hvk_eq : vAvg k = gradient fObj (x k) + (n : ℝ)⁻¹ • ∑ i : Fin n,
                (C (gradient (f i) (x k) - vPrev k i) -
                  (gradient (f i) (x k) - vPrev k i)) := by
              dsimp only [vAvg]
              rw [pressClip21AvgVel_def,
                gradient_avg f fun i ↦ HasLipschitzGrad.differentiable (hf i) (x k),
                ← smul_add, ← Finset.sum_add_distrib]
              congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [pressClip21Vel_eq_prev_add, clip_of_norm_le (hm_k i)]; abel
            have htri := norm_add_le (gradient fObj (x k)) ((n : ℝ)⁻¹ • ∑ i : Fin n,
              (C (gradient (f i) (x k) - vPrev k i) - (gradient (f i) (x k) - vPrev k i)))
            rw [← hvk_eq] at htri
            have herr_avg : ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
                (C (gradient (f i) (x k) - vPrev k i) -
                  (gradient (f i) (x k) - vPrev k i))‖ ≤ Real.sqrt (1 - α) * τ := by
              have h1 := norm_avg_compress_clip_sub_le hne hC hτ.le le_rfl
                (fun i ↦ gradient (f i) (x k) - vPrev k i) hm_k
              rw [sub_self, add_zero] at h1
              have hcongr : (∑ i : Fin n,
                    (C (gradient (f i) (x k) - vPrev k i) -
                      (gradient (f i) (x k) - vPrev k i))) =
                  ∑ i : Fin n, (C (clip τ (gradient (f i) (x k) - vPrev k i)) -
                    (gradient (f i) (x k) - vPrev k i)) :=
                Finset.sum_congr rfl fun i _ ↦ by rw [clip_of_norm_le (hm_k i)]
              rw [hcongr]; exact h1
            linarith [hgrad_le_of_phi k hφ_le_0]
          have hm_succ : ∀ i : Fin n, ‖gradient (f i) (x (k + 1)) - v k i‖ ≤ τ := by
            intro i
            have hcl1 :=
              norm_grad_sub_pressClip21Vel_le hf hLMax hC hγ_pos.le hτ.le x₀ vInit k i
            rw [max_eq_left (sub_nonpos.2 (hm_k i)), zero_add] at hcl1
            have h1 := mul_le_mul_of_nonneg_left hv_k (mul_nonneg hLMax_pos.le hγ_pos.le)
            have h1_exp : LMax * γ * (Real.sqrt (2 / γ * φ 0) + Real.sqrt (1 - α) * τ) =
                LMax * γ * Real.sqrt (2 / γ * φ 0) +
                  LMax * γ * Real.sqrt (1 - α) * τ := by ring
            have hterm1 : LMax * γ * Real.sqrt (2 / γ * φ 0) ≤
                (1 - Real.sqrt (1 - α)) * τ / 2 := by
              have hsq : γ * Real.sqrt (2 / γ * φ 0) =
                  Real.sqrt 2 * Real.sqrt (γ * φ 0) := by
                conv_lhs => lhs; rw [← Real.sqrt_sq hγ_pos.le]
                rw [← Real.sqrt_mul (sq_nonneg γ),
                  show γ ^ 2 * (2 / γ * φ 0) = 2 * (γ * φ 0) by field_simp [hγ_pos.ne'],
                  Real.sqrt_mul zero_le_two]
              have hle4 : Real.sqrt 2 * LMax * Real.sqrt (γ * φ 0) ≤
                  4 * LMax * Real.sqrt (γ * φ 0) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (Real.sqrt_le_iff.2
                    ⟨(by norm_num : (0 : ℝ) ≤ 4), (by norm_num : (2 : ℝ) ≤ 4 ^ 2)⟩)
                  hLMax_pos.le) (Real.sqrt_nonneg _)
              calc LMax * γ * Real.sqrt (2 / γ * φ 0)
                  = LMax * (γ * Real.sqrt (2 / γ * φ 0)) := by ring
                _ = Real.sqrt 2 * LMax * Real.sqrt (γ * φ 0) := by rw [hsq]; ring
                _ ≤ 4 * LMax * Real.sqrt (γ * φ 0) := hle4
                _ ≤ (1 - Real.sqrt (1 - α)) * τ / 2 := hγ_4
            have hterm2 :
                LMax * γ * Real.sqrt (1 - α) * τ ≤ (1 - Real.sqrt (1 - α)) * τ / 2 := by
              rw [show LMax * γ * Real.sqrt (1 - α) =
                  (2 * Real.sqrt (1 - α) * LMax * γ) / 2 by ring,
                show (1 - Real.sqrt (1 - α)) * τ / 2 =
                  ((1 - Real.sqrt (1 - α)) / 2) * τ by ring]
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hγ_1 zero_le_two) hτ.le
            linarith
          have hstep_k := pressClip21_lyapunov_step hne fInf hf hLMax hLObj_pos hfObj hC hτ
            hγ_pos hγ_3' x₀ vInit k hm_succ
          dsimp only at hstep_k
          rw [hη_τ] at hstep_k
          change φ (k + 1) ≤ φ k - (γ / 2) * ‖gradient fObj (x k)‖ ^ 2 -
            (γ / 4) * ‖vAvg k‖ ^ 2 at hstep_k
          refine ⟨fun i ↦ by simpa [vPrev, pressClip21PrevVel_succ] using hm_succ i,
            fun t ht ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 ht with hlt | rfl
          · exact hdesc_k t hlt
          · have hnn : 0 ≤ (γ / 4) * ‖vAvg t‖ ^ 2 := by positivity
            linarith
    exact fun k ↦ (hind (k + 1)).2 k (Nat.lt_succ_self k)

/-- Repaired Lyapunov descent theorem for `Press-Clip21-GD`:
with guarded clipping factor `η = pressClip21Eta τ B`, sharp contraction parameter
`β = pressClip21Beta α η > 0`, `0 < LMax`, `0 < LObj`, and guarded stepsize bounds,
`Press-Clip21-GD` satisfies `φ_{k+1} ≤ φ_k - (γ / 2) * ‖∇ f(x_k)‖ ^ 2` for all `k ≥ 0`. -/
theorem pressClip21_lyapunov_descent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) {f : Fin n → E → ℝ} {L : Fin n → ℝ}
    {LMax LObj fInf : ℝ}
    (hf : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L i ≤ LMax) (hLMax_pos : 0 < LMax) (hLObj_pos : 0 < LObj)
    (hfObj : TauCeti.HasLipschitzGrad LObj (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
      (gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
    {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α)
    {γ τ : ℝ} (hτ : 0 < τ) {x₀ : E} {vInit : Fin n → E}
    (hvInit : vInit = 0)
    (hγ_pos : 0 < γ)
    (hγ_1 : 2 * Real.sqrt (1 - α) * LMax * γ ≤ 1 - Real.sqrt (1 - α))
    (hγ_2 :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      let η := pressClip21Eta τ B
      let β := pressClip21Beta α η
      let φ₀ := pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0
      B ≤ τ ∨ γ * (B - (1 - Real.sqrt (1 - α)) * τ) ^ 2 ≤ φ₀)
    (hγ_3 :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      let η := pressClip21Eta τ B
      let β := pressClip21Beta α η
      let β₁ := 2 * (max ((1 - β) * (1 + 2 / β)) ((1 - α) * (1 + 2 / α)) / β) *
        (LMax / LObj) ^ 2
      γ ≤ (1 - 1 / Real.sqrt 2) / (LObj * (1 + Real.sqrt (1 + 2 * β₁))))
    (hγ_4 :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      let η := pressClip21Eta τ B
      let β := pressClip21Beta α η
      let φ₀ := pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0
      4 * LMax * Real.sqrt (γ * φ₀) ≤ (1 - Real.sqrt (1 - α)) * τ / 2) :
    (let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
    let η := pressClip21Eta τ B
    let β := pressClip21Beta α η
    let fObj : E → ℝ := fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y
    ∀ k : ℕ,
      pressClip21Lyapunov f fInf C γ τ β x₀ vInit (k + 1) ≤
        pressClip21Lyapunov f fInf C γ τ β x₀ vInit k -
          (γ / 2) * ‖gradient fObj (pressClip21Iter f C γ τ x₀ vInit k)‖ ^ 2) := by
  refine pressClip21_lyapunov_descent_core hne hf hLMax hLMax_pos hLObj_pos hfObj hlow hC hτ
    hvInit hγ_pos hγ_1 hγ_3 hγ_4 ?_
  dsimp only at hγ_2 hγ_4 ⊢
  rcases hγ_2 with hB_le | hγ_M
  · exact Or.inl hB_le
  · refine Or.inr ?_
    set B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
    set η := pressClip21Eta τ B
    set β := pressClip21Beta α η
    set φ₀ := pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0
    have hγM_le : γ * (B - (1 - Real.sqrt (1 - α)) * τ) ≤ Real.sqrt (γ * φ₀) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [show (γ * (B - (1 - Real.sqrt (1 - α)) * τ)) ^ 2 =
          γ * (γ * (B - (1 - Real.sqrt (1 - α)) * τ) ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left hγ_M hγ_pos.le
    have hmul : 2 * LMax * (γ * (B - (1 - Real.sqrt (1 - α)) * τ)) ≤
        2 * LMax * Real.sqrt (γ * φ₀) :=
      mul_le_mul_of_nonneg_left hγM_le (by positivity)
    linarith

/-- Repaired Lyapunov descent theorem under explicit, unconditionally feasible `γ`-free stepsize
bounds: replaces `γ * (B - (1 - √(1 - α)) * τ) ^ 2 ≤ φ₀` by
`B ≤ τ ∨ 2 * LMax * γ * (B - (1 - √(1 - α)) * τ) ≤ (1 - √(1 - α)) * τ / 4` and guards `hγ_4`
with `F₀ + G₀ = 0 ∨ ...`, so all conditions are jointly feasible for small `γ > 0` even when
`F₀ = 0, B > τ` or `F₀ = G₀ = 0`. -/
theorem pressClip21_lyapunov_descent_of_F₀ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) {f : Fin n → E → ℝ} {L : Fin n → ℝ}
    {LMax LObj fInf : ℝ}
    (hf : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L i ≤ LMax) (hLMax_pos : 0 < LMax) (hLObj_pos : 0 < LObj)
    (hfObj : TauCeti.HasLipschitzGrad LObj (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
      (gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
    {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α)
    {γ τ : ℝ} (hτ : 0 < τ) {x₀ : E} {vInit : Fin n → E}
    (hvInit : vInit = 0)
    (hγ_pos : 0 < γ)
    (hγ_1 : 2 * Real.sqrt (1 - α) * LMax * γ ≤ 1 - Real.sqrt (1 - α))
    (hγ_2 :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      B ≤ τ ∨
        2 * LMax * γ * (B - (1 - Real.sqrt (1 - α)) * τ) ≤ (1 - Real.sqrt (1 - α)) * τ / 4)
    (hγ_3 :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      let η := pressClip21Eta τ B
      let β := pressClip21Beta α η
      let β₁ := 2 * (max ((1 - β) * (1 + 2 / β)) ((1 - α) * (1 + 2 / α)) / β) *
        (LMax / LObj) ^ 2
      γ ≤ (1 - 1 / Real.sqrt 2) / (LObj * (1 + Real.sqrt (1 + 2 * β₁))))
    (hγ_4 :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      let η := pressClip21Eta τ B
      let β := pressClip21Beta α η
      let F₀ := (n : ℝ)⁻¹ * (∑ i : Fin n, f i x₀) - fInf
      let G₀ := Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (max 0 (‖gradient (f i) x₀‖ - τ) + Real.sqrt (1 - α) * τ) ^ 2)
      let num := (1 - Real.sqrt (1 - α)) * τ
      F₀ + G₀ = 0 ∨ γ ≤ num ^ 2 / (16 * LMax ^ 2 *
        (Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (2 * β * LMax))) ^ 2)) :
    (let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
    let η := pressClip21Eta τ B
    let β := pressClip21Beta α η
    let fObj : E → ℝ := fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y
    ∀ k : ℕ,
      pressClip21Lyapunov f fInf C γ τ β x₀ vInit (k + 1) ≤
        pressClip21Lyapunov f fInf C γ τ β x₀ vInit k -
          (γ / 2) * ‖gradient fObj (pressClip21Iter f C γ τ x₀ vInit k)‖ ^ 2) := by
  set B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
  set η := pressClip21Eta τ B
  set β := pressClip21Beta α η
  have hF₀_nn : 0 ≤ (n : ℝ)⁻¹ * (∑ i : Fin n, f i x₀) - fInf := sub_nonneg.2 (hlow x₀)
  have hη_pos : 0 < η := pressClip21Eta_pos hτ B
  have hη_le : η ≤ 1 := pressClip21Eta_le_one hτ.le B
  have hβ_pos : 0 < β := pressClip21Beta_pos hC.pos hC.le_one hη_pos hη_le
  have hβ_le : β ≤ 1 :=
    (pressClip21Beta_le_alpha hC.pos.le hC.le_one hη_le).trans hC.le_one
  have hrad := four_mul_LMax_mul_sqrt_gamma_mul_lyapunov_zero_le_of_le_one hne hC hτ hLMax_pos
    hβ_pos hβ_le hvInit hF₀_nn hγ_pos hγ_4
  refine pressClip21_lyapunov_descent_core hne hf hLMax hLMax_pos hLObj_pos hfObj hlow hC hτ
    hvInit hγ_pos hγ_1 hγ_3 hrad ?_
  dsimp only at hγ_2 ⊢
  rcases hγ_2 with hB_le | hB_lin
  · exact Or.inl hB_le
  · exact Or.inr (by linarith)

/-- Alias for `pressClip21_lyapunov_descent_of_F₀`: explicit `γ`-free Lyapunov descent theorem
for `Press-Clip21-GD`, matching `multiNodeClip21_descent_explicit` and
`dpClip21_pathwise_descent_explicit`. -/
theorem pressClip21_lyapunov_descent_explicit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) {f : Fin n → E → ℝ} {L : Fin n → ℝ}
    {LMax LObj fInf : ℝ}
    (hf : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L i ≤ LMax) (hLMax_pos : 0 < LMax) (hLObj_pos : 0 < LObj)
    (hfObj : TauCeti.HasLipschitzGrad LObj (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
      (gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
    {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α)
    {γ τ : ℝ} (hτ : 0 < τ) {x₀ : E} {vInit : Fin n → E}
    (hvInit : vInit = 0)
    (hγ_pos : 0 < γ)
    (hγ_1 : 2 * Real.sqrt (1 - α) * LMax * γ ≤ 1 - Real.sqrt (1 - α))
    (hγ_2 :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      B ≤ τ ∨
        2 * LMax * γ * (B - (1 - Real.sqrt (1 - α)) * τ) ≤ (1 - Real.sqrt (1 - α)) * τ / 4)
    (hγ_3 :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      let η := pressClip21Eta τ B
      let β := pressClip21Beta α η
      let β₁ := 2 * (max ((1 - β) * (1 + 2 / β)) ((1 - α) * (1 + 2 / α)) / β) *
        (LMax / LObj) ^ 2
      γ ≤ (1 - 1 / Real.sqrt 2) / (LObj * (1 + Real.sqrt (1 + 2 * β₁))))
    (hγ_4 :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      let η := pressClip21Eta τ B
      let β := pressClip21Beta α η
      let F₀ := (n : ℝ)⁻¹ * (∑ i : Fin n, f i x₀) - fInf
      let G₀ := Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (max 0 (‖gradient (f i) x₀‖ - τ) + Real.sqrt (1 - α) * τ) ^ 2)
      let num := (1 - Real.sqrt (1 - α)) * τ
      F₀ + G₀ = 0 ∨ γ ≤ num ^ 2 / (16 * LMax ^ 2 *
        (Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (2 * β * LMax))) ^ 2)) :
    (let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
    let η := pressClip21Eta τ B
    let β := pressClip21Beta α η
    let fObj : E → ℝ := fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y
    ∀ k : ℕ,
      pressClip21Lyapunov f fInf C γ τ β x₀ vInit (k + 1) ≤
        pressClip21Lyapunov f fInf C γ τ β x₀ vInit k -
          (γ / 2) * ‖gradient fObj (pressClip21Iter f C γ τ x₀ vInit k)‖ ^ 2) :=
  pressClip21_lyapunov_descent_of_F₀ hne hf hLMax hLMax_pos hLObj_pos hfObj hlow hC hτ hvInit
    hγ_pos hγ_1 hγ_2 hγ_3 hγ_4

private lemma pressClip21_telescoping_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) {f : Fin n → E → ℝ} {fInf : ℝ}
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
    {C : E → E} {γ τ β : ℝ} (hγ_pos : 0 < γ) (hβ_pos : 0 < β) (x₀ : E) (vInit : Fin n → E)
    (hdesc : ∀ k : ℕ,
      pressClip21Lyapunov f fInf C γ τ β x₀ vInit (k + 1) ≤
        pressClip21Lyapunov f fInf C γ τ β x₀ vInit k -
          (γ / 2) * ‖gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
            (pressClip21Iter f C γ τ x₀ vInit k)‖ ^ 2)
    (N : ℕ) (hN : 0 < N) :
    ∫ k : Fin N,
      ‖gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
        (pressClip21Iter f C γ τ x₀ vInit k.1)‖ ^ 2 ∂(uniformFinPMF N hN).toMeasure ≤
      2 * pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0 / (γ * N) := by
  set fObj : E → ℝ := fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y
  set φ := pressClip21Lyapunov f fInf C γ τ β x₀ vInit
  set x := pressClip21Iter f C γ τ x₀ vInit
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by simpa using hne.card_pos)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [integral_uniformFinPMF hN]
  have hgrad_le : ∀ k : ℕ, ‖gradient fObj (x k)‖ ^ 2 ≤ (2 / γ) * (φ k - φ (k + 1)) := by
    intro k
    have h1 : (γ / 2) * ‖gradient fObj (x k)‖ ^ 2 ≤ φ k - φ (k + 1) := by linarith [hdesc k]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 / γ))
    have hrew :
        (2 / γ) * ((γ / 2) * ‖gradient fObj (x k)‖ ^ 2) = ‖gradient fObj (x k)‖ ^ 2 := by
      field_simp [hγ_pos.ne']
    linarith
  have hsum : ∑ k : Fin N, ‖gradient fObj (x k.1)‖ ^ 2 ≤ (2 / γ) * (φ 0 - φ N) := by
    calc ∑ k : Fin N, ‖gradient fObj (x k.1)‖ ^ 2
        ≤ ∑ k : Fin N, (2 / γ) * (φ k.1 - φ (k.1 + 1)) :=
          Finset.sum_le_sum fun k _ ↦ hgrad_le k.1
      _ = (2 / γ) * ∑ k : Fin N, (φ k.1 - φ (k.1 + 1)) := (Finset.mul_sum _ _ _).symm
      _ = (2 / γ) * ∑ k ∈ Finset.range N, (φ k - φ (k + 1)) := by
          rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ φ k - φ (k + 1)) N]
      _ = (2 / γ) * (φ 0 - φ N) := by rw [Finset.sum_range_sub' φ N]
  have hφN_nn : 0 ≤ φ N := by
    dsimp only [φ]; rw [pressClip21Lyapunov_def]
    have hF : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i (x N) - fInf := sub_nonneg.2 (hlow (x N))
    have hpen : 0 ≤ (γ / ((n : ℝ) * β)) *
        ∑ i : Fin n, ‖gradient (f i) (x N) - pressClip21Vel f C γ τ x₀ vInit N i‖ ^ 2 :=
      mul_nonneg (div_nonneg hγ_pos.le (mul_nonneg hn_pos.le hβ_pos.le))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hbound : (N : ℝ)⁻¹ * ∑ k : Fin N, ‖gradient fObj (x k.1)‖ ^ 2 ≤
      (N : ℝ)⁻¹ * ((2 / γ) * φ 0) :=
    mul_le_mul_of_nonneg_left
      (hsum.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
      (inv_nonneg.2 hN_pos.le)
  have hrew : (N : ℝ)⁻¹ * ((2 / γ) * φ 0) = 2 * φ 0 / (γ * N) := by
    field_simp [hγ_pos.ne', hN_pos.ne']
  linarith

/-- Repaired `O(1 / (K + 1))` stationarity rate under `uniformFinPMF (K + 1) (Nat.succ_pos K)`:
for `x̂_K` drawn uniformly from `{x_0, x_1, ..., x_K}`,
`𝔼[‖∇ f(x̂_K)‖ ^ 2] ≤ 2 * φ₀ / (γ * (K + 1))`. -/
theorem pressClip21_convergence_succ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) {f : Fin n → E → ℝ} {L : Fin n → ℝ}
    {LMax LObj fInf : ℝ}
    (hf : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L i ≤ LMax) (hLMax_pos : 0 < LMax) (hLObj_pos : 0 < LObj)
    (hfObj : TauCeti.HasLipschitzGrad LObj (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
      (gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
    {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α)
    {γ τ : ℝ} (hτ : 0 < τ) {x₀ : E} {vInit : Fin n → E}
    (hvInit : vInit = 0)
    (hγ_pos : 0 < γ)
    (hγ_1 : 2 * Real.sqrt (1 - α) * LMax * γ ≤ 1 - Real.sqrt (1 - α))
    (hγ_2 :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      let η := pressClip21Eta τ B
      let β := pressClip21Beta α η
      let φ₀ := pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0
      B ≤ τ ∨ γ * (B - (1 - Real.sqrt (1 - α)) * τ) ^ 2 ≤ φ₀)
    (hγ_3 :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      let η := pressClip21Eta τ B
      let β := pressClip21Beta α η
      let β₁ := 2 * (max ((1 - β) * (1 + 2 / β)) ((1 - α) * (1 + 2 / α)) / β) *
        (LMax / LObj) ^ 2
      γ ≤ (1 - 1 / Real.sqrt 2) / (LObj * (1 + Real.sqrt (1 + 2 * β₁))))
    (hγ_4 :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      let η := pressClip21Eta τ B
      let β := pressClip21Beta α η
      let φ₀ := pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0
      4 * LMax * Real.sqrt (γ * φ₀) ≤ (1 - Real.sqrt (1 - α)) * τ / 2)
    (K : ℕ) :
    (let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
    let η := pressClip21Eta τ B
    let β := pressClip21Beta α η
    let φ₀ := pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0
    let fObj : E → ℝ := fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y
    ∫ k : Fin (K + 1),
      ‖gradient fObj (pressClip21Iter f C γ τ x₀ vInit k.1)‖ ^ 2
        ∂(uniformFinPMF (K + 1) (Nat.succ_pos K)).toMeasure ≤
      2 * φ₀ / (γ * ((K + 1 : ℕ) : ℝ))) := by
  set B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
  have hβ_pos : 0 < pressClip21Beta α (pressClip21Eta τ B) :=
    pressClip21Beta_pos hC.pos hC.le_one (pressClip21Eta_pos hτ B) (pressClip21Eta_le_one hτ.le B)
  exact pressClip21_telescoping_bound hne hlow hγ_pos hβ_pos x₀ vInit
    (pressClip21_lyapunov_descent hne hf hLMax hLMax_pos hLObj_pos hfObj hlow hC hτ hvInit
      hγ_pos hγ_1 hγ_2 hγ_3 hγ_4) (K + 1) (Nat.succ_pos K)

/-- Repaired `O(1 / K)` stationarity rate under `uniformFinPMF K hK` (`K ≥ 1`):
for `x̂_K` drawn uniformly from `{x_0, ..., x_{K-1}}`,
`𝔼[‖∇ f(x̂_K)‖ ^ 2] ≤ 2 * φ₀ / (γ * K)`. -/
theorem pressClip21_convergence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) {f : Fin n → E → ℝ} {L : Fin n → ℝ}
    {LMax LObj fInf : ℝ}
    (hf : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L i ≤ LMax) (hLMax_pos : 0 < LMax) (hLObj_pos : 0 < LObj)
    (hfObj : TauCeti.HasLipschitzGrad LObj (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
      (gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
    {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α)
    {γ τ : ℝ} (hτ : 0 < τ) {x₀ : E} {vInit : Fin n → E}
    (hvInit : vInit = 0)
    (hγ_pos : 0 < γ)
    (hγ_1 : 2 * Real.sqrt (1 - α) * LMax * γ ≤ 1 - Real.sqrt (1 - α))
    (hγ_2 :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      let η := pressClip21Eta τ B
      let β := pressClip21Beta α η
      let φ₀ := pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0
      B ≤ τ ∨ γ * (B - (1 - Real.sqrt (1 - α)) * τ) ^ 2 ≤ φ₀)
    (hγ_3 :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      let η := pressClip21Eta τ B
      let β := pressClip21Beta α η
      let β₁ := 2 * (max ((1 - β) * (1 + 2 / β)) ((1 - α) * (1 + 2 / α)) / β) *
        (LMax / LObj) ^ 2
      γ ≤ (1 - 1 / Real.sqrt 2) / (LObj * (1 + Real.sqrt (1 + 2 * β₁))))
    (hγ_4 :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      let η := pressClip21Eta τ B
      let β := pressClip21Beta α η
      let φ₀ := pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0
      4 * LMax * Real.sqrt (γ * φ₀) ≤ (1 - Real.sqrt (1 - α)) * τ / 2)
    (K : ℕ) (hK : 0 < K) :
    (let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
    let η := pressClip21Eta τ B
    let β := pressClip21Beta α η
    let φ₀ := pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0
    let fObj : E → ℝ := fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y
    ∫ k : Fin K,
      ‖gradient fObj (pressClip21Iter f C γ τ x₀ vInit k.1)‖ ^ 2
        ∂(uniformFinPMF K hK).toMeasure ≤
      2 * φ₀ / (γ * K)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  exact pressClip21_convergence_succ hne hf hLMax hLMax_pos hLObj_pos hfObj hlow hC hτ hvInit
    hγ_pos hγ_1 hγ_2 hγ_3 hγ_4 m

/-- Explicit `γ`-free `O(1 / K)` stationarity rate under `uniformFinPMF K hK` (`K ≥ 1`),
jointly feasible even when `F₀ = 0, B > τ` or `F₀ = G₀ = 0`. -/
theorem pressClip21_convergence_explicit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) {f : Fin n → E → ℝ} {L : Fin n → ℝ}
    {LMax LObj fInf : ℝ}
    (hf : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L i ≤ LMax) (hLMax_pos : 0 < LMax) (hLObj_pos : 0 < LObj)
    (hfObj : TauCeti.HasLipschitzGrad LObj (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
      (gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
    {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α)
    {γ τ : ℝ} (hτ : 0 < τ) {x₀ : E} {vInit : Fin n → E}
    (hvInit : vInit = 0)
    (hγ_pos : 0 < γ)
    (hγ_1 : 2 * Real.sqrt (1 - α) * LMax * γ ≤ 1 - Real.sqrt (1 - α))
    (hγ_2 :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      B ≤ τ ∨
        2 * LMax * γ * (B - (1 - Real.sqrt (1 - α)) * τ) ≤ (1 - Real.sqrt (1 - α)) * τ / 4)
    (hγ_3 :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      let η := pressClip21Eta τ B
      let β := pressClip21Beta α η
      let β₁ := 2 * (max ((1 - β) * (1 + 2 / β)) ((1 - α) * (1 + 2 / α)) / β) *
        (LMax / LObj) ^ 2
      γ ≤ (1 - 1 / Real.sqrt 2) / (LObj * (1 + Real.sqrt (1 + 2 * β₁))))
    (hγ_4 :
      let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
      let η := pressClip21Eta τ B
      let β := pressClip21Beta α η
      let F₀ := (n : ℝ)⁻¹ * (∑ i : Fin n, f i x₀) - fInf
      let G₀ := Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (max 0 (‖gradient (f i) x₀‖ - τ) + Real.sqrt (1 - α) * τ) ^ 2)
      let num := (1 - Real.sqrt (1 - α)) * τ
      F₀ + G₀ = 0 ∨ γ ≤ num ^ 2 / (16 * LMax ^ 2 *
        (Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (2 * β * LMax))) ^ 2))
    (K : ℕ) (hK : 0 < K) :
    (let B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
    let η := pressClip21Eta τ B
    let β := pressClip21Beta α η
    let φ₀ := pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0
    let fObj : E → ℝ := fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y
    ∫ k : Fin K,
      ‖gradient fObj (pressClip21Iter f C γ τ x₀ vInit k.1)‖ ^ 2
        ∂(uniformFinPMF K hK).toMeasure ≤
      2 * φ₀ / (γ * K)) := by
  set B := Finset.sup' Finset.univ hne (fun i : Fin n ↦ ‖gradient (f i) x₀‖)
  have hβ_pos : 0 < pressClip21Beta α (pressClip21Eta τ B) :=
    pressClip21Beta_pos hC.pos hC.le_one (pressClip21Eta_pos hτ B) (pressClip21Eta_le_one hτ.le B)
  exact pressClip21_telescoping_bound hne hlow hγ_pos hβ_pos x₀ vInit
    (pressClip21_lyapunov_descent_explicit hne hf hLMax hLMax_pos hLObj_pos hfObj hlow hC hτ
      hvInit hγ_pos hγ_1 hγ_2 hγ_3 hγ_4) K hK

private lemma hasLipschitzGrad_mul_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.HasLipschitzGrad c (fun x : E ↦ c * (‖x‖ ^ 2 / 2)) (fun x : E ↦ c • x) := by
  have h0 := TauCeti.hasLipschitzGrad_half_norm_sq (E := E)
  refine ⟨hc, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd := (h0.hasFDerivAt x).const_smul c
    have heq : (c • fun y : E ↦ ‖y‖ ^ 2 / 2) = fun y : E ↦ c * (‖y‖ ^ 2 / 2) := rfl
    rw [heq] at hd
    refine hd.congr_fderiv ?_; ext v; simp [smul_eq_mul]
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc]

private lemma hasLipschitzGrad_sub_half_sq_real (c : ℝ) :
    TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ (x - c) ^ 2 / 2) (fun x : ℝ ↦ x - c) := by
  have h0 : TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ x ^ 2 / 2) (fun x : ℝ ↦ x) := by
    simpa [Real.norm_eq_abs, sq_abs] using TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h1 := (h0.hasFDerivAt (x - c)).comp x ((hasFDerivAt_id x).sub (hasFDerivAt_const c x))
    exact h1.congr_fderiv (by ext; simp)
  · simp [sub_sub_sub_cancel_right]

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`:
with `n = 2` distinct quadratic workers `f₀ x = ‖x‖ ^ 2 / 2` (`L₀ = 1`) and
`f₁ x = ‖x‖ ^ 2 / 4` (`L₁ = 1 / 2`), `LMax = 1`, `LObj = 3 / 4`, `fInf = 0`, contractive
compressor `C v = (9 / 10 : ℝ) • v` (`α = 19 / 100`), `x₀ = EuclideanSpace.single 0 (1 : ℝ)`
(`B = 1`), `vInit = 0`, active clipping threshold `τ = 19 / 20 < B`
(`η = 19 / 20`, sharp `β = 7239 / 40000`), and `γ = 1 / 100000`, all hypotheses of
`pressClip21_lyapunov_descent_of_F₀` and `pressClip21_lyapunov_descent` hold simultaneously on a
2-dimensional Hilbert space. -/
theorem pressClip21_nonvacuity_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : Fin 2 → E → ℝ := fun i x ↦ if i = 0 then ‖x‖ ^ 2 / 2 else ‖x‖ ^ 2 / 4
    let fObj : E → ℝ := fun y ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i y
    let C : E → E := fun v ↦ (9 / 10 : ℝ) • v
    let α : ℝ := 19 / 100
    let x₀ : E := EuclideanSpace.single 0 (1 : ℝ)
    let vInit : Fin 2 → E := 0
    let τ : ℝ := 19 / 20
    let γ : ℝ := 1 / 100000
    let hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    let B := Finset.sup' Finset.univ hne (fun i : Fin 2 ↦ ‖gradient (f i) x₀‖)
    let η := pressClip21Eta τ B
    let β := pressClip21Beta α η
    IsContractiveCompressor C α ∧
      B = 1 ∧ τ < B ∧ η = 19 / 20 ∧ β = 7239 / 40000 ∧ 0 < β ∧
      (∀ k : ℕ,
        pressClip21Lyapunov f 0 C γ τ β x₀ vInit (k + 1) ≤
          pressClip21Lyapunov f 0 C γ τ β x₀ vInit k -
            (γ / 2) * ‖gradient fObj (pressClip21Iter f C γ τ x₀ vInit k)‖ ^ 2) ∧
      (∀ (K : ℕ) (hK : 0 < K),
        ∫ k : Fin K,
          ‖gradient fObj (pressClip21Iter f C γ τ x₀ vInit k.1)‖ ^ 2
            ∂(uniformFinPMF K hK).toMeasure ≤
          2 * pressClip21Lyapunov f 0 C γ τ β x₀ vInit 0 / (γ * K)) := by
  intro E f fObj C α x₀ vInit τ γ hne B η β
  have hf0_eq : f 0 = fun x : E ↦ ‖x‖ ^ 2 / 2 := rfl
  have hf1_eq : f 1 = fun x : E ↦ (1 / 2 : ℝ) * (‖x‖ ^ 2 / 2) := by ext x; simp [f]; ring
  have hf0_raw : TauCeti.HasLipschitzGrad 1 (f 0) (fun x : E ↦ x) := by
    rw [hf0_eq]; exact TauCeti.hasLipschitzGrad_half_norm_sq (E := E)
  have hf1_raw : TauCeti.HasLipschitzGrad (1 / 2) (f 1) (fun x : E ↦ (1 / 2 : ℝ) • x) := by
    rw [hf1_eq]; exact hasLipschitzGrad_mul_half_norm_sq (by norm_num)
  have hgrad0 : ∀ x : E, gradient (f 0) x = x := HasLipschitzGrad.gradient_eq hf0_raw
  have hgrad1 : ∀ x : E, gradient (f 1) x = (1 / 2 : ℝ) • x := HasLipschitzGrad.gradient_eq hf1_raw
  let L : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 1 / 2
  have hf : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i)) := by
    rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · rw [show gradient (f 0) = fun x : E ↦ x from funext hgrad0]; exact hf0_raw
    · rw [show gradient (f 1) = fun x : E ↦ (1 / 2 : ℝ) • x from funext hgrad1]; exact hf1_raw
  have hLMax : ∀ i : Fin 2, L i ≤ (1 : ℝ) := by rw [Fin.forall_fin_two]; norm_num [L]
  have hfObj_eq : fObj = fun x : E ↦ (3 / 4 : ℝ) * (‖x‖ ^ 2 / 2) := by
    ext x; simp [fObj, Fin.sum_univ_two, f]; ring
  have hfObj_raw : TauCeti.HasLipschitzGrad (3 / 4) fObj (fun x : E ↦ (3 / 4 : ℝ) • x) := by
    rw [hfObj_eq]; exact hasLipschitzGrad_mul_half_norm_sq (by norm_num)
  have hfObj : TauCeti.HasLipschitzGrad (3 / 4) fObj (gradient fObj) := by
    rw [show gradient fObj = fun x : E ↦ (3 / 4 : ℝ) • x from
      funext (HasLipschitzGrad.gradient_eq hfObj_raw)]
    exact hfObj_raw
  have hlow : ∀ y : E, (0 : ℝ) ≤ fObj y := fun y ↦ by rw [hfObj_eq]; positivity
  have hC : IsContractiveCompressor C α := by
    rw [isContractiveCompressor_iff]
    refine ⟨by norm_num [α], by norm_num [α], fun v ↦ ?_⟩
    have hsub : C v - v = (-1 / 10 : ℝ) • v := by dsimp only [C]; module
    rw [hsub, norm_smul, Real.norm_of_nonpos (by norm_num), mul_pow]
    nlinarith [norm_nonneg v]
  have hx₀_norm : ‖x₀‖ = 1 := by
    dsimp only [x₀]
    rw [PiLp.norm_eq_of_L2]
    simp
  have hB_eq : B = 1 := by
    dsimp only [B]
    have hsup : Finset.sup' Finset.univ hne (fun i : Fin 2 ↦ ‖gradient (f i) x₀‖) =
        max ‖gradient (f 0) x₀‖ ‖gradient (f 1) x₀‖ := rfl
    rw [hsup, hgrad0 x₀, hgrad1 x₀, norm_smul, Real.norm_of_nonneg (by norm_num), hx₀_norm]
    norm_num
  have hη_eq : η = 19 / 20 := by
    dsimp only [η]; rw [hB_eq, pressClip21Eta_of_lt (by norm_num : τ < 1)]; norm_num [τ]
  have hsqrt_alpha : Real.sqrt (1 - α) = 9 / 10 := by
    rw [show (1 - α : ℝ) = (9 / 10) ^ 2 by norm_num [α], Real.sqrt_sq (by norm_num)]
  have hβ_eq : β = 7239 / 40000 := by
    dsimp only [β]; rw [hη_eq, pressClip21Beta_def, hsqrt_alpha]; norm_num
  have hβ_pos : 0 < β := by rw [hβ_eq]; norm_num
  have hγ_1 : 2 * Real.sqrt (1 - α) * (1 : ℝ) * γ ≤ 1 - Real.sqrt (1 - α) := by
    rw [hsqrt_alpha]; norm_num [γ]
  have hF₀_eq : (2 : ℝ)⁻¹ * (∑ i : Fin 2, f i x₀) - 0 = 3 / 8 := by
    have hval : (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i x₀ = fObj x₀ := rfl
    rw [sub_zero, hval, hfObj_eq]; dsimp only; rw [hx₀_norm]; norm_num
  have hγ_2 :
      B ≤ τ ∨ 2 * (1 : ℝ) * γ * (B - (1 - Real.sqrt (1 - α)) * τ) ≤
        (1 - Real.sqrt (1 - α)) * τ / 4 := by
    refine Or.inr ?_; rw [hB_eq, hsqrt_alpha]; norm_num [γ, τ]
  have hγ_3 :
      let β₁ := 2 * (max ((1 - β) * (1 + 2 / β)) ((1 - α) * (1 + 2 / α)) / β) *
        ((1 : ℝ) / (3 / 4)) ^ 2
      γ ≤ (1 - 1 / Real.sqrt 2) / ((3 / 4 : ℝ) * (1 + Real.sqrt (1 + 2 * β₁))) := by
    intro β₁
    have hβ₁_lt : β₁ < 1012 := by dsimp only [β₁]; rw [hβ_eq]; norm_num [α]
    have hsqrt_lt : Real.sqrt (1 + 2 * β₁) < 45 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hden_lt : (3 / 4 : ℝ) * (1 + Real.sqrt (1 + 2 * β₁)) < 69 / 2 := by linarith
    have hden_pos : 0 < (3 / 4 : ℝ) * (1 + Real.sqrt (1 + 2 * β₁)) := by positivity
    have hsqrt2_gt : 4 / 3 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hinv_lt : 1 / Real.sqrt 2 < 3 / 4 := by rw [div_lt_iff₀ (by positivity)]; linarith
    have hnum_ge : (1 / 4 : ℝ) ≤ 1 - 1 / Real.sqrt 2 := by linarith
    exact (by norm_num [γ] : γ ≤ (1 / 4 : ℝ) / (69 / 2)).trans
      (div_le_div₀ (by linarith) hnum_ge hden_pos hden_lt.le)
  have hγ_4 :
      let F₀ := (2 : ℝ)⁻¹ * (∑ i : Fin 2, f i x₀) - 0
      let G₀ := Real.sqrt ((2 : ℝ)⁻¹ * ∑ i : Fin 2,
        (max 0 (‖gradient (f i) x₀‖ - τ) + Real.sqrt (1 - α) * τ) ^ 2)
      let num := (1 - Real.sqrt (1 - α)) * τ
      F₀ + G₀ = 0 ∨ γ ≤ num ^ 2 / (16 * (1 : ℝ) ^ 2 *
        (Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (2 * β * (1 : ℝ)))) ^ 2) := by
    intro F₀ G₀ num
    refine Or.inr ?_
    have hG₀_lt : G₀ < 1 := by
      dsimp only [G₀]
      rw [Real.sqrt_lt' zero_lt_one, Fin.sum_univ_two, hgrad0 x₀, hgrad1 x₀,
        norm_smul, Real.norm_of_nonneg (by norm_num), hx₀_norm, hsqrt_alpha]
      norm_num [τ]
    have hnum' : num = 19 / 200 := by dsimp only [num]; rw [hsqrt_alpha]; norm_num [τ]
    have hF₀' : F₀ = 3 / 8 := hF₀_eq
    have hsqrtF_lt : Real.sqrt F₀ < 1 := by rw [hF₀', Real.sqrt_lt' zero_lt_one]; norm_num
    have hinside_lt : F₀ + G₀ * num / (2 * β * (1 : ℝ)) < 1 := by
      rw [hF₀', hβ_eq, hnum',
        show (3 / 8 : ℝ) + G₀ * (19 / 200) / (2 * (7239 / 40000) * 1) =
          3 / 8 + (1900 / 7239) * G₀ by ring]
      linarith [Real.sqrt_nonneg ((2 : ℝ)⁻¹ * ∑ i : Fin 2,
        (max 0 (‖gradient (f i) x₀‖ - τ) + Real.sqrt (1 - α) * τ) ^ 2)]
    have hsqrt2_lt : Real.sqrt (F₀ + G₀ * num / (2 * β * (1 : ℝ))) < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hden_lt : 16 * (1 : ℝ) ^ 2 *
        (Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (2 * β * (1 : ℝ)))) ^ 2 < 64 := by
      have hsum_nn : 0 ≤ Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (2 * β * (1 : ℝ))) :=
        by positivity
      nlinarith
    have hden_pos : 0 < 16 * (1 : ℝ) ^ 2 *
        (Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (2 * β * (1 : ℝ)))) ^ 2 := by
      have hF_pos : 0 < Real.sqrt F₀ := by rw [hF₀']; positivity
      have hs_pos : 0 < Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (2 * β * (1 : ℝ))) :=
        add_pos_of_pos_of_nonneg hF_pos (Real.sqrt_nonneg _)
      positivity
    have hfrac1 : (19 / 200 : ℝ) ^ 2 / 64 ≤ (19 / 200 : ℝ) ^ 2 / (16 * (1 : ℝ) ^ 2 *
        (Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * (19 / 200) / (2 * β * (1 : ℝ)))) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by rw [← hnum']; exact hden_pos)
        (by rw [← hnum']; exact hden_lt.le)
    rw [hnum']
    exact (by norm_num [γ] : γ ≤ (19 / 200 : ℝ) ^ 2 / 64).trans hfrac1
  have hdesc := pressClip21_lyapunov_descent_of_F₀ hne hf hLMax zero_lt_one (by norm_num) hfObj
    hlow hC (by norm_num : 0 < τ) rfl (by norm_num : 0 < γ) hγ_1 hγ_2 hγ_3 hγ_4
  refine ⟨hC, hB_eq, by rw [hB_eq]; norm_num [τ], hη_eq, hβ_eq, hβ_pos, hdesc, fun K hK ↦ ?_⟩
  exact pressClip21_telescoping_bound hne hlow (by norm_num : 0 < γ) hβ_pos x₀ vInit hdesc K hK

/-- Non-vacuity witness covering both previously collapsed regimes:
1. **Stationary initialization (`B = 0`, `F₀ = G₀ = 0`)**: with `n = 1`, `f x = x ^ 2 / 2`,
   `x₀ = 0`, `C = id` (`α = 1`), `τ = 1`, guarded `pressClip21Eta τ B = 1`, `β = 1 > 0`, and
   `γ = 1 / 10`, all hypotheses of `pressClip21_lyapunov_descent` and
   `pressClip21_lyapunov_descent_of_F₀` hold simultaneously.
2. **Active clipping with `η ≤ √(1 - α)` and `F₀ = 0, B > τ`**: with `n = 2`,
   `f₀ x = (x - 1) ^ 2 / 2`, `f₁ x = (x + 1) ^ 2 / 2`, `fInf = 1 / 2`, `x₀ = 0` (`B = 1`,
   `F₀ = 0`), `τ = 1 / 2` (`η = 1 / 2 ≤ 9 / 10 = √(1 - α)`), `C v = (9 / 10) • v`
   (`α = 19 / 100`), sharp `β = 39 / 400 > 0`, and `γ = 1 / 100000`, all hypotheses of
   `pressClip21_lyapunov_descent_explicit` and `pressClip21_convergence_explicit` hold
   simultaneously. -/
theorem pressClip21_stationary_and_small_eta_nonvacuity_witness :
    (let f : Fin 1 → ℝ → ℝ := fun _ x ↦ x ^ 2 / 2
     let fObj : ℝ → ℝ := fun y ↦ (1 : ℝ)⁻¹ * ∑ i : Fin 1, f i y
     let C : ℝ → ℝ := id; let α : ℝ := 1; let x₀ : ℝ := 0; let vInit : Fin 1 → ℝ := 0
     let τ : ℝ := 1; let γ : ℝ := 1 / 10
     let hne : (Finset.univ : Finset (Fin 1)).Nonempty := ⟨0, Finset.mem_univ 0⟩
     let B := Finset.sup' Finset.univ hne (fun i : Fin 1 ↦ ‖gradient (f i) x₀‖)
     let η := pressClip21Eta τ B
     let β := pressClip21Beta α η
     B = 0 ∧ η = 1 ∧ β = 1 ∧ 0 < β ∧
       (∀ k : ℕ,
         pressClip21Lyapunov f 0 C γ τ β x₀ vInit (k + 1) ≤
           pressClip21Lyapunov f 0 C γ τ β x₀ vInit k -
             (γ / 2) * ‖gradient fObj (pressClip21Iter f C γ τ x₀ vInit k)‖ ^ 2)) ∧
    (let f : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then (x - 1) ^ 2 / 2 else (x + 1) ^ 2 / 2
     let fObj : ℝ → ℝ := fun y ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i y
     let fInf : ℝ := 1 / 2; let C : ℝ → ℝ := fun v ↦ (9 / 10 : ℝ) • v
     let α : ℝ := 19 / 100; let x₀ : ℝ := 0; let vInit : Fin 2 → ℝ := 0
     let τ : ℝ := 1 / 2; let γ : ℝ := 1 / 100000
     let hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
     let B := Finset.sup' Finset.univ hne (fun i : Fin 2 ↦ ‖gradient (f i) x₀‖)
     let η := pressClip21Eta τ B
     let β := pressClip21Beta α η
     B = 1 ∧ τ < B ∧ η = 1 / 2 ∧ η ≤ Real.sqrt (1 - α) ∧ β = 39 / 400 ∧ 0 < β ∧
       fObj x₀ - fInf = 0 ∧
       (∀ k : ℕ,
         pressClip21Lyapunov f fInf C γ τ β x₀ vInit (k + 1) ≤
           pressClip21Lyapunov f fInf C γ τ β x₀ vInit k -
             (γ / 2) * ‖gradient fObj (pressClip21Iter f C γ τ x₀ vInit k)‖ ^ 2) ∧
       (∀ (K : ℕ) (hK : 0 < K),
         ∫ k : Fin K,
           ‖gradient fObj (pressClip21Iter f C γ τ x₀ vInit k.1)‖ ^ 2
             ∂(uniformFinPMF K hK).toMeasure ≤
           2 * pressClip21Lyapunov f fInf C γ τ β x₀ vInit 0 / (γ * K))) := by
  refine ⟨?_, ?_⟩
  · intro f fObj C α x₀ vInit τ γ hne B η β
    have h0 : TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ x ^ 2 / 2) (fun x : ℝ ↦ x) := by
      simpa [Real.norm_eq_abs, sq_abs] using TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)
    have hgrad : ∀ (i : Fin 1) (x : ℝ), gradient (f i) x = x := fun _ x ↦
      HasLipschitzGrad.gradient_eq h0 x
    have hf : ∀ i : Fin 1, TauCeti.HasLipschitzGrad (1 : ℝ) (f i) (gradient (f i)) := fun i ↦ by
      rw [show gradient (f i) = fun x : ℝ ↦ x from funext (hgrad i)]; exact h0
    have hfObj_eq : fObj = fun x : ℝ ↦ x ^ 2 / 2 := by ext x; simp [fObj, f]
    have hfObj : TauCeti.HasLipschitzGrad (1 : ℝ) fObj (gradient fObj) := by
      rw [hfObj_eq, show gradient (fun x : ℝ ↦ x ^ 2 / 2) = fun x : ℝ ↦ x from
        funext (HasLipschitzGrad.gradient_eq h0)]
      exact h0
    have hfObj' : TauCeti.HasLipschitzGrad (1 : ℝ)
        (fun y ↦ ((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, f i y)
        (gradient (fun y ↦ ((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, f i y)) := by
      simpa [fObj] using hfObj
    have hlow : ∀ y : ℝ, (0 : ℝ) ≤ fObj y := fun y ↦ by rw [hfObj_eq]; positivity
    have hlow' : ∀ y : ℝ, (0 : ℝ) ≤ ((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, f i y := by
      simpa [fObj] using hlow
    have hC : IsContractiveCompressor C α := by
      rw [isContractiveCompressor_iff]; refine ⟨zero_lt_one, le_rfl, fun v ↦ by simp [C, α]⟩
    have hB_eq : B = 0 := by dsimp only [B]; simp [hgrad 0 x₀, x₀]
    have hη_eq : η = 1 := by
      dsimp only [η]; rw [hB_eq, pressClip21Eta_of_le (by norm_num [τ] : (0 : ℝ) ≤ τ)]
    have hβ_eq : β = 1 := by dsimp only [β]; rw [hη_eq, pressClip21Beta_def]; norm_num [α]
    have hβ_pos : 0 < β := by rw [hβ_eq]; exact zero_lt_one
    have hγ_1 : 2 * Real.sqrt (1 - α) * (1 : ℝ) * γ ≤ 1 - Real.sqrt (1 - α) := by
      norm_num [α]
    have hγ_2 : B ≤ τ ∨ 2 * (1 : ℝ) * γ * (B - (1 - Real.sqrt (1 - α)) * τ) ≤
        (1 - Real.sqrt (1 - α)) * τ / 4 := Or.inl (by rw [hB_eq]; norm_num [τ])
    have hγ_3 :
        let β₁ := 2 * (max ((1 - β) * (1 + 2 / β)) ((1 - α) * (1 + 2 / α)) / β) *
          ((1 : ℝ) / 1) ^ 2
        γ ≤ (1 - 1 / Real.sqrt 2) / ((1 : ℝ) * (1 + Real.sqrt (1 + 2 * β₁))) := by
      intro β₁
      have hβ₁ : β₁ = 0 := by dsimp only [β₁]; rw [hβ_eq]; norm_num [α]
      rw [hβ₁]; norm_num
      have hsqrt2_gt : 5 / 4 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      have hinv : (Real.sqrt 2)⁻¹ < 4 / 5 := by
        rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]; linarith
      linarith
    have hγ_4 :
        let F₀ := ((1 : ℕ) : ℝ)⁻¹ * (∑ i : Fin 1, f i x₀) - 0
        let G₀ := Real.sqrt (((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1,
          (max 0 (‖gradient (f i) x₀‖ - τ) + Real.sqrt (1 - α) * τ) ^ 2)
        let num := (1 - Real.sqrt (1 - α)) * τ
        F₀ + G₀ = 0 ∨ γ ≤ num ^ 2 / (16 * (1 : ℝ) ^ 2 *
          (Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (2 * β * (1 : ℝ)))) ^ 2) := by
      refine Or.inl ?_
      simp [f, x₀, hgrad 0 x₀, α, τ]
    have hdesc := pressClip21_lyapunov_descent_of_F₀ hne hf (fun _ ↦ le_rfl) zero_lt_one
      zero_lt_one hfObj' hlow' hC (by norm_num : 0 < τ) (vInit := vInit) rfl
      (by norm_num : 0 < γ) hγ_1 hγ_2 hγ_3 hγ_4
    refine ⟨hB_eq, hη_eq, hβ_eq, hβ_pos, ?_⟩
    dsimp only [β, η, B]
    simpa only [fObj, Nat.cast_one] using hdesc
  · intro f fObj fInf C α x₀ vInit τ γ hne B η β
    have hg0 : ∀ x : ℝ, gradient (f 0) x = x - 1 :=
      HasLipschitzGrad.gradient_eq (hasLipschitzGrad_sub_half_sq_real 1)
    have hg1 : ∀ x : ℝ, gradient (f 1) x = x + 1 := fun x ↦ by
      have h := HasLipschitzGrad.gradient_eq (hasLipschitzGrad_sub_half_sq_real (-1)) x
      have hfun : f 1 = fun y : ℝ ↦ (y - (-1)) ^ 2 / 2 := by ext y; simp [f]
      rw [hfun, h]; ring
    have hf : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (1 : ℝ) (f i) (gradient (f i)) := by
      rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
      · rw [show gradient (f 0) = fun x : ℝ ↦ x - 1 from funext hg0]
        exact hasLipschitzGrad_sub_half_sq_real 1
      · have hfun : f 1 = fun y : ℝ ↦ (y - (-1)) ^ 2 / 2 := by ext y; simp [f]
        have hgrad : gradient (f 1) = fun y : ℝ ↦ y - (-1) := by ext y; rw [hg1 y]; ring
        rw [hgrad, hfun]
        exact hasLipschitzGrad_sub_half_sq_real (-1)
    have hfObj_eq : fObj = fun x : ℝ ↦ x ^ 2 / 2 + 1 / 2 := by
      ext x; simp [fObj, Fin.sum_univ_two, f]; ring
    have hfObj_raw : TauCeti.HasLipschitzGrad (1 : ℝ) fObj (fun x : ℝ ↦ x) := by
      have h0 : TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ x ^ 2 / 2) (fun x : ℝ ↦ x) := by
        simpa [Real.norm_eq_abs, sq_abs] using TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)
      refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp⟩
      have h1 := (h0.hasFDerivAt x).add (hasFDerivAt_const (1 / 2 : ℝ) x)
      have hfn : (fun y : ℝ ↦ y ^ 2 / 2) + (fun _ : ℝ ↦ (1 / 2 : ℝ)) = fObj := by
        ext y; rw [hfObj_eq]; rfl
      rw [hfn] at h1
      exact h1.congr_fderiv (by ext; simp)
    have hfObj : TauCeti.HasLipschitzGrad (1 : ℝ) fObj (gradient fObj) := by
      rw [show gradient fObj = fun x : ℝ ↦ x from
        funext (HasLipschitzGrad.gradient_eq hfObj_raw)]
      exact hfObj_raw
    have hfObj' : TauCeti.HasLipschitzGrad (1 : ℝ)
        (fun y ↦ ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, f i y)
        (gradient (fun y ↦ ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, f i y)) := by
      simpa [fObj] using hfObj
    have hlow : ∀ y : ℝ, fInf ≤ fObj y := fun y ↦ by
      rw [hfObj_eq]; dsimp only [fInf]; linarith [sq_nonneg y]
    have hlow' : ∀ y : ℝ, fInf ≤ ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, f i y := by
      simpa [fObj] using hlow
    have hC : IsContractiveCompressor C α := by
      rw [isContractiveCompressor_iff]
      refine ⟨by norm_num [α], by norm_num [α], fun v ↦ ?_⟩
      simp only [C, α, smul_eq_mul, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg v]
    have hB_eq : B = 1 := by
      dsimp only [B]
      have hsup : Finset.sup' Finset.univ hne (fun i : Fin 2 ↦ ‖gradient (f i) x₀‖) =
          max ‖gradient (f 0) x₀‖ ‖gradient (f 1) x₀‖ := rfl
      rw [hsup, hg0 x₀, hg1 x₀]; norm_num [x₀]
    have hη_eq : η = 1 / 2 := by
      dsimp only [η]; rw [hB_eq, pressClip21Eta_of_lt (by norm_num [τ] : τ < 1)]; norm_num [τ]
    have hsqrt_alpha : Real.sqrt (1 - α) = 9 / 10 := by
      rw [show (1 - α : ℝ) = (9 / 10) ^ 2 by norm_num [α], Real.sqrt_sq (by norm_num)]
    have hβ_eq : β = 39 / 400 := by
      dsimp only [β]; rw [hη_eq, pressClip21Beta_def, hsqrt_alpha]; norm_num
    have hβ_pos : 0 < β := by rw [hβ_eq]; norm_num
    have hF₀_eq : (2 : ℝ)⁻¹ * (∑ i : Fin 2, f i x₀) - fInf = 0 := by
      have hval : (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i x₀ = fObj x₀ := rfl
      rw [hval, hfObj_eq]; norm_num [x₀, fInf]
    have hγ_1 : 2 * Real.sqrt (1 - α) * (1 : ℝ) * γ ≤ 1 - Real.sqrt (1 - α) := by
      rw [hsqrt_alpha]; norm_num [γ]
    have hγ_2 : B ≤ τ ∨ 2 * (1 : ℝ) * γ * (B - (1 - Real.sqrt (1 - α)) * τ) ≤
        (1 - Real.sqrt (1 - α)) * τ / 4 := by
      refine Or.inr ?_; rw [hB_eq, hsqrt_alpha]; norm_num [γ, τ]
    have hγ_3 :
        let β₁ := 2 * (max ((1 - β) * (1 + 2 / β)) ((1 - α) * (1 + 2 / α)) / β) *
          ((1 : ℝ) / 1) ^ 2
        γ ≤ (1 - 1 / Real.sqrt 2) / ((1 : ℝ) * (1 + Real.sqrt (1 + 2 * β₁))) := by
      intro β₁
      have hβ₁_lt : β₁ < 1012 := by dsimp only [β₁]; rw [hβ_eq]; norm_num [α]
      have hsqrt_lt : Real.sqrt (1 + 2 * β₁) < 45 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith
      have hden_lt : (1 : ℝ) * (1 + Real.sqrt (1 + 2 * β₁)) < 46 := by linarith
      have hden_pos : 0 < (1 : ℝ) * (1 + Real.sqrt (1 + 2 * β₁)) := by positivity
      have hsqrt2_gt : 4 / 3 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      have hinv_lt : 1 / Real.sqrt 2 < 3 / 4 := by rw [div_lt_iff₀ (by positivity)]; linarith
      have hnum_ge : (1 / 4 : ℝ) ≤ 1 - 1 / Real.sqrt 2 := by linarith
      exact (by norm_num [γ] : γ ≤ (1 / 4 : ℝ) / 46).trans
        (div_le_div₀ (by linarith) hnum_ge hden_pos hden_lt.le)
    have hγ_4 :
        let F₀ := ((2 : ℕ) : ℝ)⁻¹ * (∑ i : Fin 2, f i x₀) - fInf
        let G₀ := Real.sqrt (((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2,
          (max 0 (‖gradient (f i) x₀‖ - τ) + Real.sqrt (1 - α) * τ) ^ 2)
        let num := (1 - Real.sqrt (1 - α)) * τ
        F₀ + G₀ = 0 ∨ γ ≤ num ^ 2 / (16 * (1 : ℝ) ^ 2 *
          (Real.sqrt F₀ + Real.sqrt (F₀ + G₀ * num / (2 * β * (1 : ℝ)))) ^ 2) := by
      intro F₀ G₀ num
      refine Or.inr ?_
      have hF₀' : F₀ = 0 := by dsimp only [F₀]; simpa only [Nat.cast_ofNat] using hF₀_eq
      have hG₀_eq : G₀ = 19 / 20 := by
        dsimp only [G₀]
        have hin : ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2,
            (max 0 (‖gradient (f i) x₀‖ - τ) + Real.sqrt (1 - α) * τ) ^ 2 = (19 / 20) ^ 2 := by
          rw [Fin.sum_univ_two, hg0 x₀, hg1 x₀, hsqrt_alpha]; norm_num [x₀, τ]
        rw [hin, Real.sqrt_sq (by norm_num)]
      have hnum' : num = 1 / 20 := by dsimp only [num]; rw [hsqrt_alpha]; norm_num [τ]
      have harg : F₀ + G₀ * num / (2 * β * (1 : ℝ)) = 19 / 78 := by
        rw [hF₀', hG₀_eq, hβ_eq, hnum']; norm_num
      rw [harg, hF₀', hnum', Real.sqrt_zero, zero_add, Real.sq_sqrt (by norm_num)]
      norm_num [γ]
    have hdesc := pressClip21_lyapunov_descent_explicit hne hf (fun _ ↦ le_rfl) zero_lt_one
      zero_lt_one hfObj' hlow' hC (by norm_num : 0 < τ) (vInit := vInit) rfl
      (by norm_num : 0 < γ) hγ_1 hγ_2 hγ_3 hγ_4
    refine ⟨hB_eq, by rw [hB_eq]; norm_num [τ], hη_eq, by rw [hη_eq, hsqrt_alpha]; norm_num,
      hβ_eq, hβ_pos, hF₀_eq, ?_, fun K hK ↦ ?_⟩
    · dsimp only [β, η, B]
      simpa only [fObj, Nat.cast_ofNat] using hdesc
    · dsimp only [β, η, B]
      simpa only [fObj, Nat.cast_ofNat] using pressClip21_convergence_explicit hne hf
        (fun _ ↦ le_rfl) zero_lt_one zero_lt_one hfObj' hlow' hC (by norm_num : 0 < τ)
        (vInit := vInit) rfl (by norm_num : 0 < γ) hγ_1 hγ_2 hγ_3 hγ_4 K hK

end RepairedConvergence

end Papers.arxiv_2305_18929

end
