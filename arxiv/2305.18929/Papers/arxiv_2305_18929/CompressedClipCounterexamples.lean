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

public import Papers.arxiv_2305_18929.CompressedClipLyapunov

/-!
# Press-Clip21-GD Parameter Counterexamples and Repaired Contraction Theory

Formalization, under standard Lean axioms, of counterexamples to the published contraction
parameter conditions and the repaired one-step error and Lyapunov contraction theory for
`Press-Clip21-GD` from Khirirat, Gorbunov, Horváth, Islamov, Karray, and Richtárik,
*"Clip21: Error Feedback for Gradient Clipping"* (`arXiv:2305.18929v1`):

1. **Counterexamples to the literal parameter and contraction conditions**:
   - `pressClip21_beta_zero_counterexample`: when `β = 0` (permitted by `β ∈ [0, α]`), every
     denominator `(1 : ℝ) * β`, `β`, and `Real.sqrt (2 * β) * LMax` in `φ_k`, `β₁`, and `β₂`
     vanishes, leaving those quantities undefined by division by zero.
   - `pressClip21_alpha_le_half_no_nonneg_beta`: whenever `α ≤ 1 / 2` and `θ₁, θ₂ > 0`, the
     published quantity `B₁` strictly exceeds `1`, forcing `β < 0`.
   - `pressClip21_active_contraction_counterexample`: even when the published formula gives
     `β > 0`, taking `max B₁ (B₂ * (1 - η) ^ 2)` instead of summing the clipping and compression
     Young terms can strictly underestimate `‖m - C (clip τ m)‖ ^ 2 / ‖m‖ ^ 2` when `‖m‖ = τ / η`.
2. **Repaired contraction parameter and single-step Lyapunov decrease**:
   `pressClip21Beta`, `pressClip21Beta_le_alpha`, `exists_pos_pressClip21Beta_iff`,
   `norm_sub_compress_clip_sq_le`, and `pressClip21_lyapunov_step`.

## Main declarations

* `Papers.arxiv_2305_18929.pressClip21_beta_zero_counterexample`,
  `Papers.arxiv_2305_18929.pressClip21_alpha_le_half_no_nonneg_beta`,
  `Papers.arxiv_2305_18929.pressClip21_active_contraction_counterexample`: counterexamples to
  the published parameter range and active-clipping contraction bound.
* `Papers.arxiv_2305_18929.pressClip21Beta`: repaired contraction parameter
  `1 - ((1 + θ₁) * (1 - η) ^ 2 + (1 + θ₁⁻¹) * (1 - α))`.
* `Papers.arxiv_2305_18929.exists_pos_pressClip21Beta_iff`: necessary and sufficient condition
  `√(1 - α) < η` for existence of `θ₁ > 0` with `pressClip21Beta α η θ₁ > 0`.
* `Papers.arxiv_2305_18929.norm_sub_compress_clip_sq_le`: unified one-step compressed-clipped
  residual contraction bound.
* `Papers.arxiv_2305_18929.pressClip21_lyapunov_step`: one-step Lyapunov decrease under bounded
  next-step worker residuals.

## Source correspondence

From `Clip21-neurIPS.tex` (`arXiv:2305.18929v1`), Appendices Q–R:

* Appendix Q (`thm:ClipPress21-GD`, lines 2258–2281) and Appendix R (lines 2500–2575):
  counterexamples `pressClip21_beta_zero_counterexample`,
  `pressClip21_alpha_le_half_no_nonneg_beta`, `pressClip21_active_contraction_counterexample`,
  repaired parameter `pressClip21Beta` and positivity characterization
  `exists_pos_pressClip21Beta_iff`, one-step residual contraction
  `norm_sub_compress_clip_sq_le`, and one-step Lyapunov bound `pressClip21_lyapunov_step`.

## Formalization Notes

* In `thm:ClipPress21-GD` (Appendix Q, lines 2258–2281 of `Clip21-neurIPS.tex`,
  `arXiv:2305.18929v1`) and its proof (Appendix R, lines 2521–2543):
  1. Allowing `β = 0` (`β ∈ [0, α]`) makes all denominators `(n : ℝ) * β`, `β`, and
     `Real.sqrt (2 * β) * LMax` in `φ_k`, `β₁`, and `β₂` vanish, leaving those quantities
     undefined by division by zero (`pressClip21_beta_zero_counterexample`).
  2. In `B₁ = (1 - α) + (1 + 1/θ₁)(1 + θ₂)(1 - α)`, the factor `(1 + 1/θ₁)(1 + θ₂) > 1` makes
     `B₁ > 2(1 - α) ≥ 1` whenever `α ≤ 1 / 2` (`pressClip21_alpha_le_half_no_nonneg_beta`).
  3. In the active-clipping step (lines 2530–2534), `(1 + 1/θ₁)(1 - α) ‖clip_τ(m)‖ ^ 2` is
     bounded by `(1 + 1/θ₁)(1 + 1/θ₂)(1 - α) ‖m - clip_τ(m)‖ ^ 2` instead of
     `(1 + 1/θ₁)(1 - α) ‖m‖ ^ 2`, which fails when `‖m‖ = τ / η`
     (`pressClip21_active_contraction_counterexample`). Applying Young's inequality directly to
     `m - C(clip_τ(m)) = (m - clip_τ(m)) + (clip_τ(m) - C(clip_τ(m)))` yields the sharp repaired
     parameter `pressClip21Beta α η θ₁`, which is positive for suitable `θ₁ > 0` iff
     `√(1 - α) < η` (`exists_pos_pressClip21Beta_iff`, `norm_sub_compress_clip_sq_le`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set PaperLib.Optimization
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_18929

/-! ### Counterexamples to the published parameter and contraction conditions -/

section ErrataCounterexamples

private lemma hasLipschitzGrad_half_sq_real :
    TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ x ^ 2 / 2) (fun x : ℝ ↦ x) := by
  simpa [Real.norm_eq_abs, sq_abs] using TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)

/-- Counterexample showing that allowing `β = 0` in `[0, α]` causes division by zero in `φ_k`,
`β₁`, and `β₂`: on `ℝ` (`n = 1`) with `f x = x ^ 2 / 2`, `fInf = 0`, `L = LMax = 1`,
`τ = 201 / 100`, `C v = v / 2` (`α = 3 / 4`), `x₀ = 1`, `θ₁ = 2`, and `θ₂ = 1`, all standing
assumptions hold, `B = 1 ≤ τ`, `η = 1`, `B₁ = 1`, and the formula produces `β = 0 ∈ [0, α]`,
making the denominators `(1 : ℝ) * β`, `β`, and `Real.sqrt (2 * β) * LMax` vanish. -/
theorem pressClip21_beta_zero_counterexample :
    let f : Fin 1 → ℝ → ℝ := fun _ x ↦ x ^ 2 / 2
    let fObj : ℝ → ℝ := fun x ↦ (1 : ℝ)⁻¹ * ∑ i : Fin 1, f i x
    let fInf : ℝ := 0; let L : ℝ := 1; let LMax : ℝ := 1; let τ : ℝ := 201 / 100
    let C : ℝ → ℝ := fun v ↦ v / 2; let α : ℝ := 3 / 4; let x₀ : ℝ := 1
    let θ₁ : ℝ := 2; let θ₂ : ℝ := 1
    let B : ℝ :=
      Finset.sup' Finset.univ ⟨(0 : Fin 1), Finset.mem_univ 0⟩ (fun i ↦ ‖gradient (f i) x₀‖)
    let η : ℝ := min 1 (τ / B)
    let B₁ : ℝ := (1 - α) + (1 + 1 / θ₁) * (1 + θ₂) * (1 - α)
    let B₂ : ℝ := (1 + θ₁) + (1 + 1 / θ₁) * (1 + 1 / θ₂) * (1 - α)
    let β : ℝ := 1 - max B₁ (B₂ * (1 - η) ^ 2)
    TauCeti.HasLipschitzGrad L (f 0) (gradient (f 0)) ∧
      TauCeti.HasLipschitzGrad L fObj (gradient fObj) ∧
      (∀ y : ℝ, fInf ≤ fObj y) ∧ IsContractiveCompressor C α ∧
      B = 1 ∧ B ≤ τ ∧ η = 1 ∧ B₁ = 1 ∧ β = 0 ∧ β ∈ Set.Icc 0 α ∧
      ((1 : ℝ) * β = 0 ∧ β = 0 ∧ Real.sqrt (2 * β) * LMax = 0) := by
  intro f fObj fInf L LMax τ C α x₀ θ₁ θ₂ B η B₁ B₂ β
  have hfObj_eq : fObj = fun x : ℝ ↦ x ^ 2 / 2 := by ext x; simp [fObj, f]
  have hgrad0 : ∀ x : ℝ, gradient (f 0) x = x :=
    HasLipschitzGrad.gradient_eq hasLipschitzGrad_half_sq_real
  have hf0_lip : TauCeti.HasLipschitzGrad L (f 0) (gradient (f 0)) := by
    rw [show gradient (f 0) = fun x : ℝ ↦ x from funext hgrad0]
    exact hasLipschitzGrad_half_sq_real
  have hfObj_lip : TauCeti.HasLipschitzGrad L fObj (gradient fObj) := by
    rw [hfObj_eq, show gradient (fun x : ℝ ↦ x ^ 2 / 2) = fun x : ℝ ↦ x from
      funext (HasLipschitzGrad.gradient_eq hasLipschitzGrad_half_sq_real)]
    exact hasLipschitzGrad_half_sq_real
  have hC : IsContractiveCompressor C α := by
    refine ⟨by norm_num [α], by norm_num [α], fun v ↦ ?_⟩
    simp only [C, α, Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg v]
  have hB_eq : B = 1 := by dsimp only [B]; simp [hgrad0, x₀]
  have hB_le : B ≤ τ := by rw [hB_eq]; norm_num [τ]
  have hη_eq : η = 1 := by dsimp only [η]; rw [hB_eq]; norm_num [τ]
  have hB₁_eq : B₁ = 1 := by norm_num [B₁, α, θ₁, θ₂]
  have hβ_eq : β = 0 := by norm_num [β, B₁, B₂, hη_eq, α, θ₁, θ₂]
  refine ⟨hf0_lip, hfObj_lip, fun y ↦ ?_, hC, hB_eq, hB_le, hη_eq, hB₁_eq, hβ_eq, ?_, ?_⟩
  · rw [hfObj_eq]; positivity
  · rw [hβ_eq]; exact ⟨le_rfl, by norm_num [α]⟩
  · simp [hβ_eq]

/-- For any `α ≤ 1 / 2`, any `η : ℝ`, and any `θ₁ > 0, θ₂ > 0`, the quantity
`B₁ = (1 - α) + (1 + 1 / θ₁) * (1 + θ₂) * (1 - α)` strictly exceeds `1`, so
`1 - max B₁ (B₂ * (1 - η) ^ 2) < 0`. -/
theorem pressClip21_alpha_le_half_no_nonneg_beta {α η θ₁ θ₂ : ℝ}
    (hα_le : α ≤ 1 / 2) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    let B₁ := (1 - α) + (1 + 1 / θ₁) * (1 + θ₂) * (1 - α)
    let B₂ := (1 + θ₁) + (1 + 1 / θ₁) * (1 + 1 / θ₂) * (1 - α)
    1 - max B₁ (B₂ * (1 - η) ^ 2) < 0 := by
  intro B₁ B₂
  have h1 : 1 < (1 + 1 / θ₁) * (1 + θ₂) := by nlinarith [one_div_pos.2 hθ₁]
  have hB₁ : 1 < B₁ := by dsimp only [B₁]; nlinarith
  linarith [le_max_left B₁ (B₂ * (1 - η) ^ 2)]

/-- Counterexample to the separate-maximum active-clipping contraction bound:
at `α = 9999 / 10000`, `η = 98 / 100`, `θ₁ = 1`, `θ₂ = 1`, the formula
`β_paper = 1 - max B₁ (B₂ * (1 - η) ^ 2)` equals `99919984 / 100000000 > 0`, yet for
`C v = (99 / 100 : ℝ) • v` and any `m` with `‖m‖ = τ / η` (`τ > 0`),
`‖m - C (clip τ m)‖ ^ 2 = (88804 / 100000000) * ‖m‖ ^ 2 > (80016 / 100000000) * ‖m‖ ^ 2 =
(1 - β_paper) * ‖m‖ ^ 2`. Also records parameters where both `B₁ < 1` and
`B₂ * (1 - η) ^ 2 < 1` while `B₁ + B₂ * (1 - η) ^ 2 > 1`. -/
theorem pressClip21_active_contraction_counterexample :
    let α : ℝ := 9999 / 10000; let η : ℝ := 98 / 100; let θ₁ : ℝ := 1; let θ₂ : ℝ := 1
    let B₁ : ℝ := (1 - α) + (1 + 1 / θ₁) * (1 + θ₂) * (1 - α)
    let B₂ : ℝ := (1 + θ₁) + (1 + 1 / θ₁) * (1 + 1 / θ₂) * (1 - α)
    let β_paper : ℝ := 1 - max B₁ (B₂ * (1 - η) ^ 2)
    let C : ℝ → ℝ := fun v ↦ (99 / 100 : ℝ) • v
    IsContractiveCompressor C α ∧
      β_paper = 99919984 / 100000000 ∧ 0 < β_paper ∧
      (∀ (τ : ℝ) (m : ℝ), 0 < τ → ‖m‖ = τ / η →
        ‖m - C (clip τ m)‖ ^ 2 = (88804 / 100000000) * ‖m‖ ^ 2 ∧
          (1 - β_paper) * ‖m‖ ^ 2 = (80016 / 100000000) * ‖m‖ ^ 2 ∧
          (1 - β_paper) * ‖m‖ ^ 2 < ‖m - C (clip τ m)‖ ^ 2) ∧
      (∃ (τ : ℝ) (m : ℝ), 0 < τ ∧ ‖m‖ = τ / η ∧
        (1 - β_paper) * ‖m‖ ^ 2 < ‖m - C (clip τ m)‖ ^ 2) ∧
      (let α' : ℝ := 85 / 100; let η' : ℝ := 73 / 100
       let θ₁' : ℝ := 1 / 2; let θ₂' : ℝ := 1 / 2
       let B₁' : ℝ := (1 - α') + (1 + 1 / θ₁') * (1 + θ₂') * (1 - α')
       let B₂' : ℝ := (1 + θ₁') + (1 + 1 / θ₁') * (1 + 1 / θ₂') * (1 - α')
       let β' : ℝ := 1 - max B₁' (B₂' * (1 - η') ^ 2)
       B₁' = 825 / 1000 ∧ B₁' < 1 ∧
         B₂' * (1 - η') ^ 2 = 207765 / 1000000 ∧ B₂' * (1 - η') ^ 2 < 1 ∧
         β' = 175 / 1000 ∧ 0 < β' ∧
         B₁' + B₂' * (1 - η') ^ 2 = 1032765 / 1000000 ∧ 1 < B₁' + B₂' * (1 - η') ^ 2) := by
  intro α η θ₁ θ₂ B₁ B₂ β_paper C
  have hC : IsContractiveCompressor C α := by
    refine ⟨by norm_num [α], by norm_num [α], fun v ↦ ?_⟩
    simp only [C, α, smul_eq_mul, Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg v]
  have hβ_eq : β_paper = 99919984 / 100000000 := by
    norm_num [β_paper, B₁, B₂, α, η, θ₁, θ₂]
  have hmain : ∀ (τ : ℝ) (m : ℝ), 0 < τ → ‖m‖ = τ / η →
      ‖m - C (clip τ m)‖ ^ 2 = (88804 / 100000000) * ‖m‖ ^ 2 ∧
        (1 - β_paper) * ‖m‖ ^ 2 = (80016 / 100000000) * ‖m‖ ^ 2 ∧
        (1 - β_paper) * ‖m‖ ^ 2 < ‖m - C (clip τ m)‖ ^ 2 := by
    intro τ m hτ hm
    have hlt : τ < ‖m‖ := by rw [hm]; dsimp only [η]; linarith
    have hm_pos : 0 < ‖m‖ := hτ.trans hlt
    have hτ_eq : τ = (98 / 100) * ‖m‖ := by rw [hm]; dsimp only [η]; ring
    have hclip : clip τ m = (98 / 100 : ℝ) • m := by
      rw [clip_of_lt_norm hlt, hτ_eq, mul_div_cancel_right₀ _ hm_pos.ne']
    have hres : m - C (clip τ m) = (298 / 10000 : ℝ) • m := by
      rw [hclip]; dsimp only [C]; ring
    have hlhs : ‖m - C (clip τ m)‖ ^ 2 = (88804 / 100000000) * ‖m‖ ^ 2 := by
      rw [hres, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; norm_num
    have hrhs : (1 - β_paper) * ‖m‖ ^ 2 = (80016 / 100000000) * ‖m‖ ^ 2 := by
      rw [hβ_eq]; ring
    have hm_sq_pos : 0 < ‖m‖ ^ 2 := sq_pos_of_pos hm_pos
    refine ⟨hlhs, hrhs, ?_⟩; rw [hlhs, hrhs]; nlinarith
  refine ⟨hC, hβ_eq, by rw [hβ_eq]; norm_num, hmain, ?_, ?_⟩
  · exact ⟨98 / 100, 1, by norm_num, by norm_num [η],
      (hmain (98 / 100) 1 (by norm_num) (by norm_num [η])).2.2⟩
  · dsimp only; norm_num

end ErrataCounterexamples

/-! ### Repaired contraction parameter and single-step contraction bounds -/

section RepairedContraction

/-- Repaired Lyapunov contraction parameter
`β = 1 - ((1 + θ₁) * (1 - η) ^ 2 + (1 + θ₁⁻¹) * (1 - α))`. -/
def pressClip21Beta (α η θ₁ : ℝ) : ℝ :=
  1 - ((1 + θ₁) * (1 - η) ^ 2 + (1 + θ₁⁻¹) * (1 - α))

/-- Unfolding formula for `pressClip21Beta`. -/
theorem pressClip21Beta_def (α η θ₁ : ℝ) :
    pressClip21Beta α η θ₁ = 1 - ((1 + θ₁) * (1 - η) ^ 2 + (1 + θ₁⁻¹) * (1 - α)) := rfl

/-- For `α ≤ 1` and `θ₁ > 0`, the repaired parameter satisfies `pressClip21Beta α η θ₁ ≤ α`. -/
theorem pressClip21Beta_le_alpha {α η θ₁ : ℝ} (hα_le : α ≤ 1)
    (hθ₁ : 0 < θ₁) : pressClip21Beta α η θ₁ ≤ α := by
  rw [pressClip21Beta_def]
  have h1 : 0 ≤ (1 + θ₁) * (1 - η) ^ 2 := by positivity
  have hinv : 0 ≤ θ₁⁻¹ := (inv_pos.2 hθ₁).le
  have hsub : 0 ≤ 1 - α := sub_nonneg.2 hα_le
  have h2 : 1 - α ≤ (1 + θ₁⁻¹) * (1 - α) := by nlinarith
  linarith

/-- Necessary and sufficient condition for a positive repaired contraction parameter:
for `0 < α ≤ 1` and `0 < η ≤ 1`, `(∃ θ₁ > 0, 0 < pressClip21Beta α η θ₁) ↔ √(1 - α) < η`. -/
theorem exists_pos_pressClip21Beta_iff {α η : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hη_pos : 0 < η) (hη_le : η ≤ 1) :
    (∃ θ₁ > 0, 0 < pressClip21Beta α η θ₁) ↔ Real.sqrt (1 - α) < η := by
  set a : ℝ := 1 - η
  set b : ℝ := Real.sqrt (1 - α)
  have h1η : 1 - η = a := rfl
  have ha_nn : 0 ≤ a := sub_nonneg.2 hη_le
  have ha_lt : a < 1 := sub_lt_self 1 hη_pos
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have hb_sq : b ^ 2 = 1 - α := Real.sq_sqrt (sub_nonneg.2 hα_le)
  have hb_lt : b < 1 :=
    lt_of_lt_of_eq (Real.sqrt_lt_sqrt (sub_nonneg.2 hα_le) (sub_lt_self 1 hα_pos)) Real.sqrt_one
  constructor
  · rintro ⟨θ₁, hθ₁, hpos⟩
    rw [pressClip21Beta_def, h1η, ← hb_sq] at hpos
    have hsq : 0 ≤ (Real.sqrt θ₁ * a - (Real.sqrt θ₁)⁻¹ * b) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt θ₁ * (Real.sqrt θ₁)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.2 hθ₁).ne'
    have hexp : (Real.sqrt θ₁ * a - (Real.sqrt θ₁)⁻¹ * b) ^ 2 =
        θ₁ * a ^ 2 - 2 * a * b + θ₁⁻¹ * b ^ 2 := by
      calc (Real.sqrt θ₁ * a - (Real.sqrt θ₁)⁻¹ * b) ^ 2
          = (Real.sqrt θ₁) ^ 2 * a ^ 2 -
              2 * (Real.sqrt θ₁ * (Real.sqrt θ₁)⁻¹) * a * b +
              ((Real.sqrt θ₁) ^ 2)⁻¹ * b ^ 2 := by ring
        _ = θ₁ * a ^ 2 - 2 * a * b + θ₁⁻¹ * b ^ 2 := by
            rw [Real.sq_sqrt hθ₁.le, hmul, mul_one]
    have h3 : (1 + θ₁) * a ^ 2 + (1 + θ₁⁻¹) * b ^ 2 =
        (a + b) ^ 2 + (Real.sqrt θ₁ * a - (Real.sqrt θ₁)⁻¹ * b) ^ 2 := by
      rw [hexp]; ring
    have hab_sq : (a + b) ^ 2 < 1 := by linarith [hpos, hsq, h3]
    have hab_lt : a + b < 1 := by
      by_contra! hle
      have hge : 1 ≤ (a + b) ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hle 2
      linarith
    linarith
  · intro hbη
    have hab_lt : a + b < 1 := by linarith
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos <;>
      rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
    · refine ⟨1, zero_lt_one, ?_⟩
      have h1a : 1 - α = 0 := by rw [← hb_sq, ← hb0]; norm_num
      rw [pressClip21Beta_def, h1η, ← ha0, h1a]; norm_num
    · refine ⟨b / (1 - b), div_pos hb_pos (sub_pos.2 hb_lt), ?_⟩
      rw [pressClip21Beta_def, h1η, ← ha0, ← hb_sq]
      have hcalc :
          1 - ((1 + b / (1 - b)) * 0 ^ 2 + (1 + (b / (1 - b))⁻¹) * b ^ 2) = 1 - b := by
        field_simp [hb_pos.ne', (sub_pos.2 hb_lt).ne']; ring
      linarith
    · refine ⟨(1 - a) / a, div_pos (sub_pos.2 ha_lt) ha_pos, ?_⟩
      have h1a : 1 - α = 0 := by rw [← hb_sq, ← hb0]; norm_num
      rw [pressClip21Beta_def, h1η, h1a]
      have hcalc :
          1 - ((1 + (1 - a) / a) * a ^ 2 + (1 + ((1 - a) / a)⁻¹) * 0) = 1 - a := by
        field_simp [ha_pos.ne', (sub_pos.2 ha_lt).ne']; ring
      linarith
    · refine ⟨b / a, div_pos hb_pos ha_pos, ?_⟩
      rw [pressClip21Beta_def, h1η, ← hb_sq]
      have hcalc :
          1 - ((1 + b / a) * a ^ 2 + (1 + (b / a)⁻¹) * b ^ 2) = 1 - (a + b) ^ 2 := by
        field_simp [ha_pos.ne', hb_pos.ne']; ring
      rw [hcalc]; nlinarith

/-- Unified one-step compressed-clipped contraction bound: for any `m` with `‖m‖ ≤ B`
(`τ > 0, B > 0, θ₁ > 0`),
`‖m - C (clip τ m)‖ ^ 2 ≤ (1 - pressClip21Beta α (min 1 (τ / B)) θ₁) * ‖m‖ ^ 2`. -/
theorem norm_sub_compress_clip_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α) {τ B θ₁ : ℝ}
    (hτ : 0 < τ) (hB : 0 < B) (hθ₁ : 0 < θ₁) {m : E} (hm : ‖m‖ ≤ B) :
    ‖m - C (clip τ m)‖ ^ 2 ≤ (1 - pressClip21Beta α (min 1 (τ / B)) θ₁) * ‖m‖ ^ 2 := by
  set η : ℝ := min 1 (τ / B)
  have hη_eq : η = if B ≤ τ then 1 else τ / B := by
    dsimp only [η]; split_ifs with hle
    · exact min_eq_left ((one_le_div hB).2 hle)
    · exact min_eq_right ((div_le_one hB).2 (not_le.1 hle).le)
  have hcf_ge : η ≤ clipFactor τ m := by
    rw [hη_eq]; exact clipFactor_le_clipFactor hτ.le hm
  have hclip_sq : ‖m - clip τ m‖ ^ 2 ≤ (1 - η) ^ 2 * ‖m‖ ^ 2 := by
    rw [norm_sub_clip_sq_eq hτ.le m]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (sub_nonneg.2 (clipFactor_le_one hτ.le m)) (sub_le_sub_left hcf_ge 1) 2) (sq_nonneg _)
  have hcomp_sq : ‖clip τ m - C (clip τ m)‖ ^ 2 ≤ (1 - α) * ‖m‖ ^ 2 :=
    (hC.sub_norm_sq_le (clip τ m)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_clip_le_norm hτ.le m) 2) hC.one_sub_nonneg)
  have hyoung := norm_add_sq_le_young hθ₁ (m - clip τ m) (clip τ m - C (clip τ m))
  have hsub : m - clip τ m + (clip τ m - C (clip τ m)) = m - C (clip τ m) := by abel
  rw [hsub] at hyoung
  have h1 : (1 + θ₁) * ‖m - clip τ m‖ ^ 2 ≤ (1 + θ₁) * ((1 - η) ^ 2 * ‖m‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hclip_sq (by positivity)
  have h2 :
      (1 + θ₁⁻¹) * ‖clip τ m - C (clip τ m)‖ ^ 2 ≤ (1 + θ₁⁻¹) * ((1 - α) * ‖m‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hcomp_sq (by positivity)
  rw [pressClip21Beta_def]; linarith

/-- One-step Lyapunov decrease for `Press-Clip21-GD` at iteration `k` whenever the next-step
worker residuals satisfy `‖∇ f_i(x_{k+1}) - v_k^i‖ ≤ M` and `γ` obeys the quadratic stepsize
bound associated with `β = pressClip21Beta α (min 1 (τ / M)) θ₁ > 0`. -/
theorem pressClip21_lyapunov_step {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) (fInf : ℝ)
    {f : Fin n → E → ℝ} {L : Fin n → ℝ} {LMax LObj : ℝ}
    (hf : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L i ≤ LMax)
    (hfObj : TauCeti.HasLipschitzGrad LObj (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
      (gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)))
    {C : E → E} {α : ℝ} (hC : IsContractiveCompressor C α)
    {γ τ θ₁ M : ℝ} (hτ : 0 < τ) (hθ₁ : 0 < θ₁) (hM : 0 < M)
    (hβ_pos : 0 < pressClip21Beta α (min 1 (τ / M)) θ₁) (hγ_pos : 0 < γ)
    (hγ_quad :
      let β := pressClip21Beta α (min 1 (τ / M)) θ₁
      let β₁ := 2 * (max ((1 - β) * (1 + 2 / β)) ((1 - α) * (1 + 2 / α)) / β) *
        (LMax / LObj) ^ 2
      γ ≤ (1 - 1 / Real.sqrt 2) / (LObj * (1 + Real.sqrt (1 + 2 * β₁))))
    (x₀ : E) (vInit : Fin n → E) (k : ℕ)
    (hm : ∀ i : Fin n,
      ‖gradient (f i) (pressClip21Iter f C γ τ x₀ vInit (k + 1)) -
        pressClip21Vel f C γ τ x₀ vInit k i‖ ≤ M) :
    let β := pressClip21Beta α (min 1 (τ / M)) θ₁
    let fObj : E → ℝ := fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y
    pressClip21Lyapunov f fInf C γ τ β x₀ vInit (k + 1) ≤
      pressClip21Lyapunov f fInf C γ τ β x₀ vInit k -
        (γ / 2) * ‖gradient fObj (pressClip21Iter f C γ τ x₀ vInit k)‖ ^ 2 -
        (γ / 4) * ‖pressClip21AvgVel f C γ τ x₀ vInit k‖ ^ 2 := by
  intro β fObj
  have hβ_ne : β ≠ 0 := hβ_pos.ne'
  have hβ_le : β ≤ 1 := (pressClip21Beta_le_alpha hC.le_one hθ₁).trans hC.le_one
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by simpa using hne.card_pos)
  set xk := pressClip21Iter f C γ τ x₀ vInit k
  set xNext := pressClip21Iter f C γ τ x₀ vInit (k + 1)
  set vAvg := pressClip21AvgVel f C γ τ x₀ vInit k
  have herr : ∀ i : Fin n,
      ‖gradient (f i) xNext - pressClip21Vel f C γ τ x₀ vInit (k + 1) i‖ ^ 2 ≤
        (1 - β / 2) * ‖gradient (f i) xk - pressClip21Vel f C γ τ x₀ vInit k i‖ ^ 2 +
        (1 - β) * (1 + 2 / β) * LMax ^ 2 * ‖xNext - xk‖ ^ 2 := by
    intro i
    set vk := pressClip21Vel f C γ τ x₀ vInit k i
    set mNext := gradient (f i) xNext - vk
    have hsub : gradient (f i) xNext - pressClip21Vel f C γ τ x₀ vInit (k + 1) i =
        mNext - C (clip τ mNext) := by
      rw [pressClip21Vel_succ_eq]; dsimp only [mNext, xNext, vk]; abel
    have hc1 := norm_sub_compress_clip_sq_le hC hτ hM hθ₁ (hm i)
    have hyoung := norm_add_sq_le_young (θ := β / 2) (by positivity)
      (gradient (f i) xk - vk) (gradient (f i) xNext - gradient (f i) xk)
    have hm_eq :
        gradient (f i) xk - vk + (gradient (f i) xNext - gradient (f i) xk) = mNext := by
      dsimp only [mNext]; abel
    rw [hm_eq, show (β / 2)⁻¹ = 2 / β by ring] at hyoung
    have h1_β_nn : 0 ≤ 1 - β := sub_nonneg.2 hβ_le
    have hcoef1 : (1 - β) * (1 + β / 2) ≤ 1 - β / 2 := by nlinarith [sq_nonneg β]
    have hsmooth :
        ‖gradient (f i) xNext - gradient (f i) xk‖ ^ 2 ≤ LMax ^ 2 * ‖xNext - xk‖ ^ 2 := by
      have hlip : ‖gradient (f i) xNext - gradient (f i) xk‖ ≤ LMax * ‖xNext - xk‖ :=
        ((hf i).lipschitz xNext xk).trans
          (mul_le_mul_of_nonneg_right (hLMax i) (norm_nonneg _))
      calc ‖gradient (f i) xNext - gradient (f i) xk‖ ^ 2
          ≤ (LMax * ‖xNext - xk‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
        _ = LMax ^ 2 * ‖xNext - xk‖ ^ 2 := by ring
    have hcoef2_nn : 0 ≤ (1 - β) * (1 + 2 / β) := mul_nonneg h1_β_nn (by positivity)
    rw [hsub]
    calc ‖mNext - C (clip τ mNext)‖ ^ 2 ≤ (1 - β) * ‖mNext‖ ^ 2 := hc1
      _ ≤ (1 - β) * ((1 + β / 2) * ‖gradient (f i) xk - vk‖ ^ 2 +
            (1 + 2 / β) * ‖gradient (f i) xNext - gradient (f i) xk‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hyoung h1_β_nn
      _ ≤ (1 - β / 2) * ‖gradient (f i) xk - vk‖ ^ 2 +
            (1 - β) * (1 + 2 / β) * (LMax ^ 2 * ‖xNext - xk‖ ^ 2) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc]; gcongr
      _ = (1 - β / 2) * ‖gradient (f i) xk - vk‖ ^ 2 +
            (1 - β) * (1 + 2 / β) * LMax ^ 2 * ‖xNext - xk‖ ^ 2 := by ring
  set Ek := (n : ℝ)⁻¹ * ∑ i : Fin n,
    ‖gradient (f i) xk - pressClip21Vel f C γ τ x₀ vInit k i‖ ^ 2
  set ENext := (n : ℝ)⁻¹ * ∑ i : Fin n,
    ‖gradient (f i) xNext - pressClip21Vel f C γ τ x₀ vInit (k + 1) i‖ ^ 2
  have hENext : (γ / β) * ENext ≤ (γ / β) * Ek - (γ / 2) * Ek +
      (γ / β) * (1 - β) * (1 + 2 / β) * LMax ^ 2 * ‖xNext - xk‖ ^ 2 := by
    have hsum : ENext ≤
        (1 - β / 2) * Ek + (1 - β) * (1 + 2 / β) * LMax ^ 2 * ‖xNext - xk‖ ^ 2 := by
      have h1 : ENext ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((1 - β / 2) * ‖gradient (f i) xk - pressClip21Vel f C γ τ x₀ vInit k i‖ ^ 2 +
            (1 - β) * (1 + 2 / β) * LMax ^ 2 * ‖xNext - xk‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ herr i) (inv_nonneg.2 hn_pos.le)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_add] at h1
      have h2 : (n : ℝ)⁻¹ * ((1 - β / 2) * ∑ i : Fin n,
          ‖gradient (f i) xk - pressClip21Vel f C γ τ x₀ vInit k i‖ ^ 2) =
          (1 - β / 2) * Ek := by
        dsimp only [Ek]; ring
      have h3 :
          (n : ℝ)⁻¹ * (↑n * ((1 - β) * (1 + 2 / β) * LMax ^ 2 * ‖xNext - xk‖ ^ 2)) =
          (1 - β) * (1 + 2 / β) * LMax ^ 2 * ‖xNext - xk‖ ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg hγ_pos.le hβ_pos.le)
    have halg : (γ / β) * ((1 - β / 2) * Ek +
          (1 - β) * (1 + 2 / β) * LMax ^ 2 * ‖xNext - xk‖ ^ 2) =
        (γ / β) * Ek - (γ / 2) * Ek +
          (γ / β) * (1 - β) * (1 + 2 / β) * LMax ^ 2 * ‖xNext - xk‖ ^ 2 := by
      field_simp [hβ_ne]
    linarith
  have hdesc := descent_inexact_step hγ_pos hfObj xk vAvg
  have hxNext_eq : xk - γ • vAvg = xNext := rfl
  rw [hxNext_eq] at hdesc
  have hgrad_err : ‖gradient fObj xk - vAvg‖ ^ 2 ≤ Ek := by
    have havg : gradient fObj xk = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) xk :=
      gradient_avg f fun i ↦ HasLipschitzGrad.differentiable (hf i) xk
    have hdiff : gradient fObj xk - vAvg =
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          (gradient (f i) xk - pressClip21Vel f C γ τ x₀ vInit k i) := by
      dsimp only [vAvg]
      rw [havg, pressClip21AvgVel_def, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff]; exact norm_avg_sq_le_avg_norm_sq (by simpa using hne.card_pos) _
  dsimp only at hγ_quad
  set β₁_paper : ℝ :=
    2 * (max ((1 - β) * (1 + 2 / β)) ((1 - α) * (1 + 2 / α)) / β) * (LMax / LObj) ^ 2
  have hsqrt2_gt : 1 < Real.sqrt 2 :=
    lt_of_eq_of_lt Real.sqrt_one.symm (Real.sqrt_lt_sqrt zero_le_one one_lt_two)
  have hnum_pos : 0 < 1 - 1 / Real.sqrt 2 := by
    rw [sub_pos, div_lt_one (zero_lt_one.trans hsqrt2_gt)]; exact hsqrt2_gt
  have hden_pos_paper : 0 < 1 + Real.sqrt (1 + 2 * β₁_paper) := by positivity
  have hLObj_pos : 0 < LObj := by
    by_contra! hle
    have hdiv :
        (1 - 1 / Real.sqrt 2) / (LObj * (1 + Real.sqrt (1 + 2 * β₁_paper))) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hnum_pos.le
        (mul_nonpos_of_nonpos_of_nonneg hle hden_pos_paper.le)
    linarith
  set β₂_q : ℝ := (4 * (1 - β) * (1 + 2 / β) / β) * (LMax / LObj) ^ 2
  have hβ₂_nn : 0 ≤ β₂_q := mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.2 hβ_le)) (by positivity)) hβ_pos.le) (sq_nonneg _)
  have hβ₂_le : β₂_q ≤ 2 * β₁_paper := by
    have hdiv : (1 - β) * (1 + 2 / β) / β ≤
        max ((1 - β) * (1 + 2 / β)) ((1 - α) * (1 + 2 / α)) / β :=
      div_le_div_of_nonneg_right (le_max_left _ _) hβ_pos.le
    calc β₂_q = 4 * ((1 - β) * (1 + 2 / β) / β) * (LMax / LObj) ^ 2 := by ring
      _ ≤ 4 * (max ((1 - β) * (1 + 2 / β)) ((1 - α) * (1 + 2 / α)) / β) *
            (LMax / LObj) ^ 2 := by gcongr
      _ = 2 * β₁_paper := by dsimp only [β₁_paper]; ring
  have hγ_q_le : γ ≤ 2 / (LObj * (2 + Real.sqrt ((2 : ℝ) ^ 2 + 4 * β₂_q))) := by
    have h2 :
        LObj * (1 + Real.sqrt (1 + β₂_q)) ≤ LObj * (1 + Real.sqrt (1 + 2 * β₁_paper)) := by
      gcongr
    have h3 : (1 - 1 / Real.sqrt 2) / (LObj * (1 + Real.sqrt (1 + 2 * β₁_paper))) ≤
        1 / (LObj * (1 + Real.sqrt (1 + β₂_q))) :=
      div_le_div₀ zero_le_one (by linarith [one_div_pos.2 (zero_lt_one.trans hsqrt2_gt)])
        (mul_pos hLObj_pos (by positivity)) h2
    have h4 : 1 / (LObj * (1 + Real.sqrt (1 + β₂_q))) =
        2 / (LObj * (2 + Real.sqrt ((2 : ℝ) ^ 2 + 4 * β₂_q))) := by
      have hsq4 : Real.sqrt ((2 : ℝ) ^ 2 + 4 * β₂_q) = 2 * Real.sqrt (1 + β₂_q) := by
        rw [show (2 : ℝ) ^ 2 + 4 * β₂_q = 2 ^ 2 * (1 + β₂_q) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
      rw [hsq4]; field_simp [hLObj_pos.ne']
    linarith
  have hquad :=
    stepsize_quadratic_bound hLObj_pos zero_le_two hβ₂_nn (by positivity) hγ_pos hγ_q_le
  have hcoef_step : 1 / (4 * γ) ≤
      1 / (2 * γ) - LObj / 2 - (γ / β) * (1 - β) * (1 + 2 / β) * LMax ^ 2 := by
    have hrew :
        1 / (2 * γ) - LObj / 2 - (γ / β) * (1 - β) * (1 + 2 / β) * LMax ^ 2 -
          1 / (4 * γ) =
        (1 / γ - 2 * LObj - γ * β₂_q * LObj ^ 2) / 4 := by
      dsimp only [β₂_q]; field_simp [hγ_pos.ne', hLObj_pos.ne', hβ_ne]; ring
    linarith
  have hdx_sq : ‖xNext - xk‖ ^ 2 = γ ^ 2 * ‖vAvg‖ ^ 2 := by
    have hsub : xNext - xk = -(γ • vAvg) := by
      dsimp only [xNext, xk, vAvg]; rw [pressClip21Iter_succ]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow]
  have hstep_sq : (1 / (4 * γ)) * ‖xNext - xk‖ ^ 2 = (γ / 4) * ‖vAvg‖ ^ 2 := by
    rw [hdx_sq]; field_simp [hγ_pos.ne']
  have hlyap_xk :
      pressClip21Lyapunov f fInf C γ τ β x₀ vInit k = fObj xk - fInf + (γ / β) * Ek := by
    rw [pressClip21Lyapunov_def]; dsimp only [fObj, xk, Ek]; ring
  have hlyap_xNext : pressClip21Lyapunov f fInf C γ τ β x₀ vInit (k + 1) =
      fObj xNext - fInf + (γ / β) * ENext := by
    rw [pressClip21Lyapunov_def]; dsimp only [fObj, xNext, ENext]; ring
  have hgrad_err_mul : (γ / 2) * ‖gradient fObj xk - vAvg‖ ^ 2 ≤ (γ / 2) * Ek :=
    mul_le_mul_of_nonneg_left hgrad_err (by positivity)
  have hstep_mul : (1 / (4 * γ)) * ‖xNext - xk‖ ^ 2 ≤
      (1 / (2 * γ) - LObj / 2 - (γ / β) * (1 - β) * (1 + 2 / β) * LMax ^ 2) *
        ‖xNext - xk‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef_step (sq_nonneg _)
  linarith

end RepairedContraction

end Papers.arxiv_2305_18929

end
