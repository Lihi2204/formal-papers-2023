module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Fan, Christos Thrampoulidis, Mark
   Schmidt, "Fast Convergence of Random Reshuffling under Over-Parameterization and the
   Polyak-\L ojasiewicz Condition", arXiv:2304.00459 (v1), https://arxiv.org/abs/2304.00459.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.GrowthConditions
public import Papers.arxiv_2304_00459.ProbabilityMeasures
import Papers.arxiv_2304_00459.DriftBounds
import Papers.arxiv_2304_00459.GrowthAndSGD
import Papers.arxiv_2304_00459.RandomReshufflingDrift

/-!
# Linear Convergence of Random Reshuffling and Incremental Gradient

Formalizes Section 5 Theorems 1 and 2 and the Section 4 Table 1 interpolating invex convergence
rates from Fan, Thrampoulidis, and Schmidt (`arXiv:2304.00459v1`) for Random Reshuffling (RR) and
Incremental Gradient (IG) on $\mu$-Polyak–Łojasiewicz finite-sum objectives under noisy strong
growth, noisy weak growth, or component-wise invexity with interpolation.

All theorems in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2304_00459

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

/-! ### Private algebraic, step-size, and recurrence helpers -/

private lemma hasLipschitzGrad_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L₁ L₂ : ℝ} {F : E → ℝ} {G : E → E}
    (h₁ : TauCeti.HasLipschitzGrad L₁ F G) (h₂ : TauCeti.HasLipschitzGrad L₂ F G) :
    TauCeti.HasLipschitzGrad (min L₁ L₂) F G := by
  rcases le_total L₁ L₂ with h | h
  · simpa [min_eq_left h] using h₁
  · simpa [min_eq_right h] using h₂

private lemma pos_of_le_one_div_mul {k L_max η : ℝ}
    (hLmax : 0 ≤ L_max) (hη : 0 < η) (hle : η ≤ 1 / (k * L_max)) : 0 < L_max := by
  by_contra h
  push Not at h
  rw [le_antisymm h hLmax, mul_zero, div_zero] at hle
  linarith

private lemma mu_le_componentLipMax_of_pl
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {L μ fStar : ℝ} {L_i : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hne : ∃ x : E, fStar < TauCeti.finiteSumObj f x) :
    μ ≤ componentLipMax hn L_i :=
  (mu_le_lip_of_isPolyakLojasiewicz
    (hasLipschitzGrad_min hsmooth (hasLipschitzGrad_finiteSumObj_componentLipMax hn hsmooth_i))
    hpl hne).trans (min_le_right _ _)

private lemma eq_of_not_exists_lt {E : Type*} {F : E → ℝ} {fStar : ℝ}
    (hle : ∀ x : E, fStar ≤ F x) (hne : ¬ ∃ x : E, fStar < F x) (x : E) : F x = fStar :=
  le_antisymm (not_lt.1 fun h ↦ hne ⟨x, h⟩) (hle x)

private lemma rrInnerStep_zero_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (g : Fin n → E → E) (π : Equiv.Perm (Fin n)) (x : E) (j : ℕ) :
    rrInnerStep g 0 π x j = x := by
  induction j with
  | zero => exact rrInnerStep_zero g 0 π x
  | succ j ih =>
    by_cases hj : j < n
    · rw [rrInnerStep_succ_of_lt g 0 π x hj, ih, zero_smul, sub_zero]
    · rw [rrInnerStep_succ_of_ge g 0 π x (Nat.not_lt.1 hj), ih]

private lemma rrRun_zero_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (g : Fin n → E → E) (x₀ : E) (T : ℕ) (ω : Fin T → Equiv.Perm (Fin n)) :
    rrRun g 0 x₀ T ω = x₀ := by
  induction T with
  | zero => exact rrRun_zero g 0 x₀ ω
  | succ T ih => rw [rrRun_succ, ih, rrEpoch_def, rrInnerStep_zero_step]

private lemma igIter_zero_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (g : Fin n → E → E) (π : Equiv.Perm (Fin n)) (x₀ : E) (T : ℕ) :
    igIter g 0 π x₀ T = x₀ := by
  induction T with
  | zero => exact igIter_zero g 0 π x₀
  | succ T ih => rw [igIter_succ, ih, rrEpoch_def, rrInnerStep_zero_step]

private lemma quad_step_le_one_of_le_div_sqrt
    {A B η : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / (A * Real.sqrt B)) :
    A ^ 2 * B * η ^ 2 ≤ 1 := by
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · norm_num
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · norm_num
  have hden : 0 < A * Real.sqrt B := mul_pos hA_pos (Real.sqrt_pos.2 hB_pos)
  have hprod : η * (A * Real.sqrt B) ≤ 1 := (le_div_iff₀ hden).1 hη
  have hsq : (η * (A * Real.sqrt B)) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hη0 hden.le]
  calc A ^ 2 * B * η ^ 2
      = (η * (A * Real.sqrt B)) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hB]; ring
    _ ≤ 1 := hsq

private lemma rr_step_aux {n : ℕ} (hn : 0 < n) {L_max η : ℝ}
    (hLmax : 0 < L_max) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / (2 * (n : ℝ) * L_max)) :
    η * (n : ℝ) * L_max ≤ 1 ∧
      2 * L_max ^ 2 * (n : ℝ) ^ 2 * η ^ 2 ≤ 1 / 2 ∧
      3 * η ^ 2 * (n : ℝ) ^ 2 * L_max ^ 2 ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hquad := quad_step_le_one_of_le_div_sqrt
    (A := 2 * (n : ℝ) * L_max) (B := 1) (by positivity) zero_le_one hη0 (by simpa using hη1)
  have hprod : η * (2 * (n : ℝ) * L_max) ≤ 1 := (le_div_iff₀ (by positivity)).1 hη1
  have hid : (2 * (n : ℝ) * L_max) ^ 2 * 1 * η ^ 2 = 4 * L_max ^ 2 * (n : ℝ) ^ 2 * η ^ 2 := by
    ring
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma ig_step_aux {n : ℕ} (hn : 0 < n) {L_max η : ℝ}
    (hLmax : 0 < L_max) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / (Real.sqrt 2 * (n : ℝ) * L_max)) :
    η * (n : ℝ) * L_max ≤ 1 ∧ 2 * η ^ 2 * (n : ℝ) ^ 2 * L_max ^ 2 ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hs2_ge : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 one_le_two
  have hprod : η * (Real.sqrt 2 * (n : ℝ) * L_max) ≤ 1 := (le_div_iff₀ (by positivity)).1 hη1
  have hquad := quad_step_le_one_of_le_div_sqrt
    (A := (n : ℝ) * L_max) (B := 2) (by positivity) zero_le_two hη0
    (by convert hη1 using 2; ring)
  have hmul := mul_le_mul_of_nonneg_right hs2_ge (by positivity : 0 ≤ η * (n : ℝ) * L_max)
  exact ⟨by linarith, by linarith [show ((n : ℝ) * L_max) ^ 2 * 2 * η ^ 2 =
    2 * η ^ 2 * (n : ℝ) ^ 2 * L_max ^ 2 by ring]⟩

private lemma mul_geom_sum_le_div {c b : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hb : 0 ≤ b) (T : ℕ) :
    b * ∑ j ∈ Finset.range T, (1 - c) ^ j ≤ b / c := by
  have hr0 : 0 ≤ 1 - c := sub_nonneg.2 hc1
  rw [geom_sum_eq (by linarith : 1 - c ≠ 1) T,
    show ((1 - c) ^ T - 1) / ((1 - c) - 1) = (1 - (1 - c) ^ T) / c by
      rw [show (1 - c) - 1 = -c by ring, div_neg, ← neg_div]; congr 1; ring]
  have hdiv : (1 - (1 - c) ^ T) / c ≤ 1 / c :=
    div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0 T)) hc0.le
  exact (mul_le_mul_of_nonneg_left hdiv hb).trans_eq (by ring)

private lemma seq_linear_pl_bound {δ : ℕ → ℝ} {c b : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hb : 0 ≤ b)
    (hstep : ∀ t : ℕ, δ (t + 1) ≤ (1 - c) * δ t + b) (T : ℕ) :
    δ T ≤ (1 - c) ^ T * δ 0 + b / c := by
  have h1c : 0 ≤ 1 - c := sub_nonneg.2 hc1
  have hrec : δ T ≤ (1 - c) ^ T * δ 0 + b * ∑ j ∈ Finset.range T, (1 - c) ^ j := by
    induction T with
    | zero => simp
    | succ T ih =>
      calc δ (T + 1)
          ≤ (1 - c) * δ T + b := hstep T
        _ ≤ (1 - c) * ((1 - c) ^ T * δ 0 + b * ∑ j ∈ Finset.range T, (1 - c) ^ j) + b :=
            add_le_add_left (mul_le_mul_of_nonneg_left ih h1c) b
        _ = (1 - c) ^ (T + 1) * δ 0 + b * ∑ j ∈ Finset.range (T + 1), (1 - c) ^ j := by
            rw [Finset.sum_range_succ', pow_zero, pow_succ']
            simp_rw [pow_succ']
            rw [← Finset.mul_sum]
            ring
  exact hrec.trans (add_le_add_right (mul_geom_sum_le_div hc0 hc1 hb T) _)

private lemma integral_uniform_sub_const {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (φ : Equiv.Perm (Fin n) → ℝ) (c : ℝ) :
    ∫ π : Equiv.Perm (Fin n), (φ π - c) ∂Equiv.Perm.uniformMeasure (Fin n) =
      (∫ π : Equiv.Perm (Fin n), φ π ∂Equiv.Perm.uniformMeasure (Fin n)) - c := by
  rw [MeasureTheory.integral_sub
        (Equiv.Perm.integrable_uniformMeasure _) (Equiv.Perm.integrable_uniformMeasure _),
    MeasureTheory.integral_const, probReal_univ, one_smul]

private lemma epoch_pl_step_of_descent
    {nextVal F_x fStar L_max η μ c_half drift normGradSq : ℝ}
    (c_grad A_grad A_sub noise r : ℝ)
    (hF_sub : 0 ≤ F_x - fStar) (hpl_grad : 2 * μ * (F_x - fStar) ≤ normGradSq)
    (hgrad_nn : 0 ≤ normGradSq) (hη0 : 0 ≤ η) (hc_grad : 0 ≤ c_grad)
    (hdesc : nextVal ≤ F_x - c_half * normGradSq + L_max ^ 2 * η / 2 * drift)
    (hdrift : drift ≤ A_grad * normGradSq + A_sub * (F_x - fStar) + noise)
    (hgrad_coef : c_grad ≤ c_half - L_max ^ 2 * η / 2 * A_grad)
    (hsub_coef : r ≤ 2 * μ * c_grad - L_max ^ 2 * η / 2 * A_sub) :
    nextVal - fStar ≤ (1 - r) * (F_x - fStar) + L_max ^ 2 * η / 2 * noise := by
  have hsubst := mul_le_mul_of_nonneg_left hdrift (by positivity : 0 ≤ L_max ^ 2 * η / 2)
  have hgrad := mul_le_mul_of_nonneg_right hgrad_coef hgrad_nn
  have hpl_step := mul_le_mul_of_nonneg_left hpl_grad hc_grad
  have hsub := mul_le_mul_of_nonneg_right hsub_coef hF_sub
  linarith [show F_x - c_half * normGradSq +
      L_max ^ 2 * η / 2 * (A_grad * normGradSq + A_sub * (F_x - fStar) + noise) =
    F_x - (c_half - L_max ^ 2 * η / 2 * A_grad) * normGradSq +
      (L_max ^ 2 * η / 2 * A_sub) * (F_x - fStar) + L_max ^ 2 * η / 2 * noise by ring,
    show c_grad * (2 * μ * (F_x - fStar)) - (L_max ^ 2 * η / 2 * A_sub) * (F_x - fStar) =
      (2 * μ * c_grad - L_max ^ 2 * η / 2 * A_sub) * (F_x - fStar) by ring,
    show F_x - r * (F_x - fStar) - fStar = (1 - r) * (F_x - fStar) by ring]

private lemma rrRun_linear_pl_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L μ fStar σ η : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / (2 * (n : ℝ) * componentLipMax hn L_i))
    (hstep : 0 < componentLipMax hn L_i → 0 < η → ∀ x : E,
      ∫ π : Equiv.Perm (Fin n),
        (TauCeti.finiteSumObj f (rrEpoch g η π x) - fStar)
        ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      (1 - 1 / 4 * (n : ℝ) * μ * η) * (TauCeti.finiteSumObj f x - fStar) +
        (componentLipMax hn L_i) ^ 2 * η ^ 3 * (n : ℝ) ^ 2 * σ ^ 2)
    (x₀ : E) (T : ℕ) :
    ∫ ω : Fin T → Equiv.Perm (Fin n),
        (TauCeti.finiteSumObj f (rrRun g η x₀ T ω) - fStar)
        ∂rrProductMeasure T n ≤
      (1 - 1 / 4 * (n : ℝ) * μ * η) ^ T * (TauCeti.finiteSumObj f x₀ - fStar) +
        4 * (componentLipMax hn L_i) ^ 2 * η ^ 2 * (n : ℝ) * σ ^ 2 / μ := by
  rcases eq_or_lt_of_le hη0 with rfl | hη_pos
  · simp [rrRun_zero_step]
  · by_cases hne : ∃ x : E, fStar < TauCeti.finiteSumObj f x
    · set L_max := componentLipMax hn L_i
      have hLmax : 0 < L_max := pos_of_le_one_div_mul
        (componentLipMax_nonneg hn fun i ↦ (hsmooth_i i).nonneg) hη_pos
        (by convert hη1 using 2)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      have hμ_pos : 0 < μ := hpl.pos
      have hμ_le_Lmax : μ ≤ L_max := mu_le_componentLipMax_of_pl hn hsmooth hsmooth_i hpl hne
      set c : ℝ := 1 / 4 * (n : ℝ) * μ * η
      set b : ℝ := L_max ^ 2 * η ^ 3 * (n : ℝ) ^ 2 * σ ^ 2
      have hc0 : 0 < c := by positivity
      have hc1 : c ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left hμ_le_Lmax (by positivity : 0 ≤ 1 / 4 * (n : ℝ) * η)
        have h2 : η * (2 * (n : ℝ) * L_max) ≤ 1 := (le_div_iff₀ (by positivity)).1 hη1
        dsimp only [c]
        linarith
      have hrec := seq_linear_pl_bound
        (δ := fun t ↦ ∫ ω : Fin t → Equiv.Perm (Fin n),
          (TauCeti.finiteSumObj f (rrRun g η x₀ t ω) - fStar) ∂rrProductMeasure t n)
        hc0 hc1 (by positivity : 0 ≤ b) (fun t ↦ by
          rw [integral_rrProductMeasure_succ]
          refine (MeasureTheory.integral_mono
            (integrable_rrProductMeasure t n _) (integrable_rrProductMeasure t n _) fun ω' ↦ by
              simp only [rrRun_snoc]
              exact hstep hLmax hη_pos (rrRun g η x₀ t ω')).trans_eq ?_
          rw [MeasureTheory.integral_add
                (integrable_rrProductMeasure t n _) (integrable_rrProductMeasure t n _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const, probReal_univ,
              one_smul])
        T
      have hdiv_eq : b / c = 4 * L_max ^ 2 * η ^ 2 * (n : ℝ) * σ ^ 2 / μ := by
        dsimp only [b, c]
        field_simp [hn_pos.ne', hμ_pos.ne', hη_pos.ne']
      rw [integral_rrProductMeasure_zero] at hrec
      simpa only [rrRun_zero, hdiv_eq] using hrec
    · simp only [eq_of_not_exists_lt hpl.le_apply hne, sub_self, mul_zero, zero_add,
        MeasureTheory.integral_zero]
      exact div_nonneg (by positivity) hpl.pos.le

private lemma igIter_linear_pl_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n)
    {L μ fStar σ η : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (π : Equiv.Perm (Fin n))
    (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / (Real.sqrt 2 * (n : ℝ) * componentLipMax hn L_i))
    (hstep : 0 < componentLipMax hn L_i → 0 < η → ∀ x : E,
      TauCeti.finiteSumObj f (rrEpoch g η π x) - fStar ≤
        (1 - 1 / 2 * (n : ℝ) * μ * η) * (TauCeti.finiteSumObj f x - fStar) +
          (componentLipMax hn L_i) ^ 2 * η ^ 3 * (n : ℝ) ^ 3 * σ ^ 2)
    (x₀ : E) (T : ℕ) :
    TauCeti.finiteSumObj f (igIter g η π x₀ T) - fStar ≤
      (1 - 1 / 2 * (n : ℝ) * μ * η) ^ T * (TauCeti.finiteSumObj f x₀ - fStar) +
        2 * (componentLipMax hn L_i) ^ 2 * η ^ 2 * (n : ℝ) ^ 2 * σ ^ 2 / μ := by
  rcases eq_or_lt_of_le hη0 with rfl | hη_pos
  · simp [igIter_zero_step]
  · by_cases hne : ∃ x : E, fStar < TauCeti.finiteSumObj f x
    · set L_max := componentLipMax hn L_i
      have hLmax : 0 < L_max := pos_of_le_one_div_mul
        (componentLipMax_nonneg hn fun i ↦ (hsmooth_i i).nonneg) hη_pos
        (by convert hη1 using 2)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      have hμ_pos : 0 < μ := hpl.pos
      have hμ_le_Lmax : μ ≤ L_max := mu_le_componentLipMax_of_pl hn hsmooth hsmooth_i hpl hne
      set c : ℝ := 1 / 2 * (n : ℝ) * μ * η
      set b : ℝ := L_max ^ 2 * η ^ 3 * (n : ℝ) ^ 3 * σ ^ 2
      have hc0 : 0 < c := by positivity
      have hc1 : c ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left hμ_le_Lmax (by positivity : 0 ≤ 1 / 2 * (n : ℝ) * η)
        have hs2_ge : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 one_le_two
        have hp : η * (Real.sqrt 2 * (n : ℝ) * L_max) ≤ 1 := (le_div_iff₀ (by positivity)).1 hη1
        have hm := mul_le_mul_of_nonneg_right hs2_ge (by positivity : 0 ≤ η * (n : ℝ) * L_max)
        dsimp only [c]
        linarith
      have hrec := seq_linear_pl_bound
        (δ := fun t ↦ TauCeti.finiteSumObj f (igIter g η π x₀ t) - fStar)
        hc0 hc1 (by positivity : 0 ≤ b) (fun t ↦ by
          rw [igIter_succ]
          exact hstep hLmax hη_pos (igIter g η π x₀ t)) T
      have hdiv_eq : b / c = 2 * L_max ^ 2 * η ^ 2 * (n : ℝ) ^ 2 * σ ^ 2 / μ := by
        dsimp only [b, c]
        field_simp [hn_pos.ne', hμ_pos.ne', hη_pos.ne']
      simpa only [igIter_zero, hdiv_eq] using hrec
    · simp only [eq_of_not_exists_lt hpl.le_apply hne, sub_self, mul_zero, zero_add]
      exact div_nonneg (by positivity) hpl.pos.le

/-! ### Theorem 1: Random Reshuffling + $\mu$-PL -/

section RandomReshufflingConvergence

/-- **Theorem 1 (Random Reshuffling + $\mu$-PL under Noisy SGC):** linear convergence of RR
under $\eta \le (2 n L_{\max})^{-1}$ and $8 L_{\max}^2 n \rho \eta^2 \le 1$. -/
theorem integral_finiteSumObj_rrRun_sub_le_of_noisyStrongGrowth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L μ fStar ρ σ η : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsgc : Optimization.HasNoisyStrongGrowth ρ σ g)
    (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / (2 * (n : ℝ) * componentLipMax hn L_i))
    (hη2 : 8 * (componentLipMax hn L_i) ^ 2 * (n : ℝ) * ρ * η ^ 2 ≤ 1)
    (x₀ : E) (T : ℕ) :
    ∫ ω : Fin T → Equiv.Perm (Fin n),
        (TauCeti.finiteSumObj f (rrRun g η x₀ T ω) - fStar)
        ∂rrProductMeasure T n ≤
      (1 - 1 / 4 * (n : ℝ) * μ * η) ^ T * (TauCeti.finiteSumObj f x₀ - fStar) +
        4 * (componentLipMax hn L_i) ^ 2 * η ^ 2 * (n : ℝ) * σ ^ 2 / μ := by
  refine rrRun_linear_pl_bound hn hsmooth hsmooth_i hpl hη0 hη1 (fun hLmax _ x ↦ ?_) x₀ T
  set L_max := componentLipMax hn L_i
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  obtain ⟨hη_lin, hη_half, hη_three⟩ := rr_step_aux hn hLmax hη0 hη1
  have hsmooth_max := hasLipschitzGrad_finiteSumObj_componentLipMax hn hsmooth_i
  have hdesc := integral_finiteSumObj_rrEpoch_sub_le hn hsmooth_max hsmooth_i hη0 hη_lin x
  rw [integral_uniform_sub_const]
  refine (epoch_pl_step_of_descent
    (1 / 8 * (n : ℝ) * η) (2 * η ^ 2 * (n : ℝ) ^ 2 * (ρ + (n : ℝ))) 0
    (2 * η ^ 2 * (n : ℝ) ^ 2 * σ ^ 2) (1 / 4 * (n : ℝ) * μ * η)
    (hpl.sub_nonneg x) (hpl.two_mul_sub_le_norm_sq x) (sq_nonneg _) hη0 (by positivity) hdesc
    ((integral_sum_norm_rrInnerStep_sub_sq_le_of_noisyStrongGrowth
      hn hsmooth_i hsgc hη0 hη_three x).trans_eq (by ring))
    ?_ (by ring_nf; exact le_rfl)).trans_eq (by ring)
  have h1 := mul_le_mul_of_nonneg_left hη_half (by positivity : 0 ≤ (n : ℝ) * η)
  have h2 := mul_le_mul_of_nonneg_left hη2 (by positivity : 0 ≤ (n : ℝ) * η)
  linarith [show L_max ^ 2 * η / 2 * (2 * η ^ 2 * (n : ℝ) ^ 2 * (ρ + (n : ℝ))) =
    1 / 2 * ((n : ℝ) * η * (2 * L_max ^ 2 * (n : ℝ) ^ 2 * η ^ 2)) +
      1 / 8 * ((n : ℝ) * η * (8 * L_max ^ 2 * (n : ℝ) * ρ * η ^ 2)) by ring]

/-- Specialization of `integral_finiteSumObj_rrRun_sub_le_of_noisyStrongGrowth` to
$\eta \le \min\{(2 n L_{\max})^{-1}, (2\sqrt{2}\, L_{\max}\sqrt{n\rho})^{-1}\}$. -/
theorem integral_finiteSumObj_rrRun_sub_le_of_noisyStrongGrowth_of_le_min
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L μ fStar ρ σ η : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsgc : Optimization.HasNoisyStrongGrowth ρ σ g)
    (hη0 : 0 ≤ η)
    (hη : η ≤ min (1 / (2 * (n : ℝ) * componentLipMax hn L_i))
      (1 / (2 * Real.sqrt 2 * componentLipMax hn L_i * Real.sqrt ((n : ℝ) * ρ))))
    (x₀ : E) (T : ℕ) :
    ∫ ω : Fin T → Equiv.Perm (Fin n),
        (TauCeti.finiteSumObj f (rrRun g η x₀ T ω) - fStar)
        ∂rrProductMeasure T n ≤
      (1 - 1 / 4 * (n : ℝ) * μ * η) ^ T * (TauCeti.finiteSumObj f x₀ - fStar) +
        4 * (componentLipMax hn L_i) ^ 2 * η ^ 2 * (n : ℝ) * σ ^ 2 / μ := by
  have hLmax_nn := componentLipMax_nonneg hn fun i ↦ (hsmooth_i i).nonneg
  have hρ_nn := hsgc.rho_nonneg
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_lt_two.le
  have hquad := quad_step_le_one_of_le_div_sqrt
    (A := 2 * Real.sqrt 2 * componentLipMax hn L_i) (B := (n : ℝ) * ρ)
    (by positivity) (by positivity) hη0 (hη.trans (min_le_right _ _))
  have hid : (2 * Real.sqrt 2 * componentLipMax hn L_i) ^ 2 = 8 * (componentLipMax hn L_i) ^ 2 := by
    rw [mul_pow, mul_pow, hsq2]; ring
  have hη2 : 8 * (componentLipMax hn L_i) ^ 2 * (n : ℝ) * ρ * η ^ 2 ≤ 1 := by
    linarith [show 8 * (componentLipMax hn L_i) ^ 2 * (n : ℝ) * ρ * η ^ 2 =
      (2 * Real.sqrt 2 * componentLipMax hn L_i) ^ 2 * ((n : ℝ) * ρ) * η ^ 2 by rw [hid]; ring]
  exact integral_finiteSumObj_rrRun_sub_le_of_noisyStrongGrowth
    hn hsmooth hsmooth_i hpl hsgc hη0 (hη.trans (min_le_left _ _)) hη2 x₀ T

/-- **Theorem 1 (Random Reshuffling + $\mu$-PL under Noisy WGC):** linear convergence of RR
under $\eta \le (2 n L_{\max})^{-1}$ and $8 L_{\max}^2 n (\alpha L / \mu) \eta^2 \le 1$. -/
theorem integral_finiteSumObj_rrRun_sub_le_of_noisyWeakGrowth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L μ fStar α σ η : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hwgc : Optimization.HasNoisyWeakGrowth α L fStar σ f g)
    (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / (2 * (n : ℝ) * componentLipMax hn L_i))
    (hη2 : 8 * (componentLipMax hn L_i) ^ 2 * (n : ℝ) * (α * L / μ) * η ^ 2 ≤ 1)
    (x₀ : E) (T : ℕ) :
    ∫ ω : Fin T → Equiv.Perm (Fin n),
        (TauCeti.finiteSumObj f (rrRun g η x₀ T ω) - fStar)
        ∂rrProductMeasure T n ≤
      (1 - 1 / 4 * (n : ℝ) * μ * η) ^ T * (TauCeti.finiteSumObj f x₀ - fStar) +
        4 * (componentLipMax hn L_i) ^ 2 * η ^ 2 * (n : ℝ) * σ ^ 2 / μ := by
  refine rrRun_linear_pl_bound hn hsmooth hsmooth_i hpl hη0 hη1 (fun hLmax _ x ↦ ?_) x₀ T
  set L_max := componentLipMax hn L_i
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hμ_pos : 0 < μ := hpl.pos
  obtain ⟨hη_lin, hη_half, hη_three⟩ := rr_step_aux hn hLmax hη0 hη1
  have hsmooth_max := hasLipschitzGrad_finiteSumObj_componentLipMax hn hsmooth_i
  have hdesc := integral_finiteSumObj_rrEpoch_sub_le hn hsmooth_max hsmooth_i hη0 hη_lin x
  rw [integral_uniform_sub_const]
  refine (epoch_pl_step_of_descent
    (1 / 4 * (n : ℝ) * η) (2 * η ^ 2 * (n : ℝ) ^ 3) (4 * η ^ 2 * (n : ℝ) ^ 2 * α * L)
    (2 * η ^ 2 * (n : ℝ) ^ 2 * σ ^ 2) (1 / 4 * (n : ℝ) * μ * η)
    (hpl.sub_nonneg x) (hpl.two_mul_sub_le_norm_sq x) (sq_nonneg _) hη0 (by positivity) hdesc
    ((integral_sum_norm_rrInnerStep_sub_sq_le_of_noisyWeakGrowth
      hn hsmooth_i hwgc hη0 hη_three x).trans_eq (by ring)) ?_ ?_).trans_eq (by ring)
  · have h1 := mul_le_mul_of_nonneg_left hη_half (by positivity : 0 ≤ (n : ℝ) * η)
    linarith [show L_max ^ 2 * η / 2 * (2 * η ^ 2 * (n : ℝ) ^ 3) =
      1 / 2 * ((n : ℝ) * η * (2 * L_max ^ 2 * (n : ℝ) ^ 2 * η ^ 2)) by ring]
  · have h2 := mul_le_mul_of_nonneg_left hη2 (by positivity : 0 ≤ 1 / 4 * (n : ℝ) * μ * η)
    have hid : L_max ^ 2 * η / 2 * (4 * η ^ 2 * (n : ℝ) ^ 2 * α * L) =
        (1 / 4 * (n : ℝ) * μ * η) * (8 * L_max ^ 2 * (n : ℝ) * (α * L / μ) * η ^ 2) := by
      field_simp [hμ_pos.ne']
      ring
    linarith [show 2 * μ * (1 / 4 * (n : ℝ) * η) = 1 / 2 * (n : ℝ) * μ * η by ring]

/-- Specialization of `integral_finiteSumObj_rrRun_sub_le_of_noisyWeakGrowth` to
$\eta \le \min\{(2 n L_{\max})^{-1}, (2\sqrt{2}\, L_{\max}\sqrt{n}\sqrt{\alpha L / \mu})^{-1}\}$. -/
theorem integral_finiteSumObj_rrRun_sub_le_of_noisyWeakGrowth_of_le_min
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L μ fStar α σ η : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hwgc : Optimization.HasNoisyWeakGrowth α L fStar σ f g)
    (hη0 : 0 ≤ η)
    (hη : η ≤ min (1 / (2 * (n : ℝ) * componentLipMax hn L_i))
      (1 / (2 * Real.sqrt 2 * componentLipMax hn L_i *
        Real.sqrt (n : ℝ) * Real.sqrt (α * L / μ))))
    (x₀ : E) (T : ℕ) :
    ∫ ω : Fin T → Equiv.Perm (Fin n),
        (TauCeti.finiteSumObj f (rrRun g η x₀ T ω) - fStar)
        ∂rrProductMeasure T n ≤
      (1 - 1 / 4 * (n : ℝ) * μ * η) ^ T * (TauCeti.finiteSumObj f x₀ - fStar) +
        4 * (componentLipMax hn L_i) ^ 2 * η ^ 2 * (n : ℝ) * σ ^ 2 / μ := by
  have hLmax_nn := componentLipMax_nonneg hn fun i ↦ (hsmooth_i i).nonneg
  have hα_nn := hwgc.alpha_nonneg
  have hL_nn := hsmooth.nonneg
  have hμ_pos := hpl.pos
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_lt_two.le
  have hsqn : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hquad := quad_step_le_one_of_le_div_sqrt
    (A := 2 * Real.sqrt 2 * componentLipMax hn L_i * Real.sqrt (n : ℝ))
    (B := α * L / μ) (by positivity) (by positivity) hη0 (hη.trans (min_le_right _ _))
  have hid : (2 * Real.sqrt 2 * componentLipMax hn L_i * Real.sqrt (n : ℝ)) ^ 2 =
      8 * (componentLipMax hn L_i) ^ 2 * (n : ℝ) := by
    rw [mul_pow, mul_pow, mul_pow, hsq2, hsqn]; ring
  have hη2 : 8 * (componentLipMax hn L_i) ^ 2 * (n : ℝ) * (α * L / μ) * η ^ 2 ≤ 1 := by
    linarith [show 8 * (componentLipMax hn L_i) ^ 2 * (n : ℝ) * (α * L / μ) * η ^ 2 =
      (2 * Real.sqrt 2 * componentLipMax hn L_i * Real.sqrt (n : ℝ)) ^ 2 *
        (α * L / μ) * η ^ 2 by rw [hid]]
  exact integral_finiteSumObj_rrRun_sub_le_of_noisyWeakGrowth
    hn hsmooth hsmooth_i hpl hwgc hη0 (hη.trans (min_le_left _ _)) hη2 x₀ T

/-- **Table 1 (`RR/PL Interp+Invex`):** linear convergence of RR under finite-sum interpolation
and component-wise invexity. -/
theorem integral_finiteSumObj_rrRun_sub_le_of_interp_invex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L μ η : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E} {xStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hmin : IsMinOn (TauCeti.finiteSumObj f) Set.univ xStar)
    (hinvex : ∀ i : Fin n, ∀ z : E, g i z = 0 → IsMinOn (f i) Set.univ z)
    (hinterp : Optimization.IsInterpolatingFiniteSum g)
    (hpl : TauCeti.IsPolyakLojasiewicz μ (TauCeti.finiteSumObj f xStar)
      (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hη0 : 0 ≤ η)
    (hη : η ≤ min (1 / (2 * (n : ℝ) * componentLipMax hn L_i))
      (1 / (2 * Real.sqrt 2 * componentLipMax hn L_i *
        Real.sqrt ((n : ℝ) * (componentLipMax hn L_i / μ)))))
    (x₀ : E) (T : ℕ) :
    ∫ ω : Fin T → Equiv.Perm (Fin n),
        (TauCeti.finiteSumObj f (rrRun g η x₀ T ω) - TauCeti.finiteSumObj f xStar)
        ∂rrProductMeasure T n ≤
      (1 - 1 / 4 * (n : ℝ) * μ * η) ^ T *
        (TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar) := by
  by_cases hne : ∃ x : E, TauCeti.finiteSumObj f xStar < TauCeti.finiteSumObj f x
  · have hsgc := hasStrongGrowth_of_isInterpolatingFiniteSum_of_invex
      hn hsmooth hsmooth_i hmin hinvex hinterp hpl hne
    simpa using integral_finiteSumObj_rrRun_sub_le_of_noisyStrongGrowth_of_le_min
      hn hsmooth hsmooth_i hpl hsgc.hasNoisyStrongGrowth hη0 hη x₀ T
  · simp [eq_of_not_exists_lt hpl.le_apply hne]

end RandomReshufflingConvergence

/-! ### Theorem 2: Incremental Gradient + $\mu$-PL -/

section IncrementalGradientConvergence

/-- **Theorem 2 (Incremental Gradient + $\mu$-PL under Noisy SGC):** linear convergence of IG
under $\eta \le (\sqrt{2}\, n L_{\max})^{-1}$ and $4 L_{\max}^2 n^2 \rho \eta^2 \le 1$. -/
theorem finiteSumObj_igIter_sub_le_of_noisyStrongGrowth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n)
    {L μ fStar ρ σ η : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsgc : Optimization.HasNoisyStrongGrowth ρ σ g)
    (π : Equiv.Perm (Fin n))
    (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / (Real.sqrt 2 * (n : ℝ) * componentLipMax hn L_i))
    (hη2 : 4 * (componentLipMax hn L_i) ^ 2 * (n : ℝ) ^ 2 * ρ * η ^ 2 ≤ 1)
    (x₀ : E) (T : ℕ) :
    TauCeti.finiteSumObj f (igIter g η π x₀ T) - fStar ≤
      (1 - 1 / 2 * (n : ℝ) * μ * η) ^ T * (TauCeti.finiteSumObj f x₀ - fStar) +
        2 * (componentLipMax hn L_i) ^ 2 * η ^ 2 * (n : ℝ) ^ 2 * σ ^ 2 / μ := by
  refine igIter_linear_pl_bound hn hsmooth hsmooth_i hpl π hη0 hη1 (fun hLmax _ x ↦ ?_) x₀ T
  set L_max := componentLipMax hn L_i
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  obtain ⟨hη_lin, hη_two⟩ := ig_step_aux hn hLmax hη0 hη1
  have hsmooth_max := hasLipschitzGrad_finiteSumObj_componentLipMax hn hsmooth_i
  have hdesc := finiteSumObj_rrEpoch_sub_le hn hsmooth_max hsmooth_i π hη0 hη_lin x
  refine (epoch_pl_step_of_descent
    (1 / 4 * (n : ℝ) * η) (2 * η ^ 2 * (n : ℝ) ^ 3 * ρ) 0
    (2 * η ^ 2 * (n : ℝ) ^ 3 * σ ^ 2) (1 / 2 * (n : ℝ) * μ * η)
    (hpl.sub_nonneg x) (hpl.two_mul_sub_le_norm_sq x) (sq_nonneg _) hη0 (by positivity) hdesc
    ((sum_norm_rrInnerStep_sub_sq_le_of_noisyStrongGrowth
      hn hsmooth_i hsgc π hη0 hη_two x).trans_eq (by ring))
    ?_ (by ring_nf; exact le_rfl)).trans_eq (by ring)
  have h2 := mul_le_mul_of_nonneg_left hη2 (by positivity : 0 ≤ (n : ℝ) * η)
  linarith [show L_max ^ 2 * η / 2 * (2 * η ^ 2 * (n : ℝ) ^ 3 * ρ) =
    1 / 4 * ((n : ℝ) * η * (4 * L_max ^ 2 * (n : ℝ) ^ 2 * ρ * η ^ 2)) by ring]

/-- Specialization of `finiteSumObj_igIter_sub_le_of_noisyStrongGrowth` to
$\eta \le \min\{(\sqrt{2}\, n L_{\max})^{-1}, (2 L_{\max} n \sqrt{\rho})^{-1}\}$. -/
theorem finiteSumObj_igIter_sub_le_of_noisyStrongGrowth_of_le_min
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n)
    {L μ fStar ρ σ η : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsgc : Optimization.HasNoisyStrongGrowth ρ σ g)
    (π : Equiv.Perm (Fin n))
    (hη0 : 0 ≤ η)
    (hη : η ≤ min (1 / (Real.sqrt 2 * (n : ℝ) * componentLipMax hn L_i))
      (1 / (2 * componentLipMax hn L_i * (n : ℝ) * Real.sqrt ρ)))
    (x₀ : E) (T : ℕ) :
    TauCeti.finiteSumObj f (igIter g η π x₀ T) - fStar ≤
      (1 - 1 / 2 * (n : ℝ) * μ * η) ^ T * (TauCeti.finiteSumObj f x₀ - fStar) +
        2 * (componentLipMax hn L_i) ^ 2 * η ^ 2 * (n : ℝ) ^ 2 * σ ^ 2 / μ := by
  have hLmax_nn := componentLipMax_nonneg hn fun i ↦ (hsmooth_i i).nonneg
  have hρ_nn := hsgc.rho_nonneg
  have hquad := quad_step_le_one_of_le_div_sqrt
    (A := 2 * componentLipMax hn L_i * (n : ℝ)) (B := ρ)
    (by positivity) hρ_nn hη0 (hη.trans (min_le_right _ _))
  have hη2 : 4 * (componentLipMax hn L_i) ^ 2 * (n : ℝ) ^ 2 * ρ * η ^ 2 ≤ 1 := by
    linarith [show 4 * (componentLipMax hn L_i) ^ 2 * (n : ℝ) ^ 2 * ρ * η ^ 2 =
      (2 * componentLipMax hn L_i * (n : ℝ)) ^ 2 * ρ * η ^ 2 by ring]
  exact finiteSumObj_igIter_sub_le_of_noisyStrongGrowth
    hn hsmooth hsmooth_i hpl hsgc π hη0 (hη.trans (min_le_left _ _)) hη2 x₀ T

/-- **Theorem 2 (Incremental Gradient + $\mu$-PL under Noisy WGC):** linear convergence of IG
under $\eta \le (\sqrt{2}\, n L_{\max})^{-1}$ and
$4 L_{\max}^2 n^2 (\alpha L / \mu) \eta^2 \le 1$. -/
theorem finiteSumObj_igIter_sub_le_of_noisyWeakGrowth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n)
    {L μ fStar α σ η : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hwgc : Optimization.HasNoisyWeakGrowth α L fStar σ f g)
    (π : Equiv.Perm (Fin n))
    (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / (Real.sqrt 2 * (n : ℝ) * componentLipMax hn L_i))
    (hη2 : 4 * (componentLipMax hn L_i) ^ 2 * (n : ℝ) ^ 2 * (α * L / μ) * η ^ 2 ≤ 1)
    (x₀ : E) (T : ℕ) :
    TauCeti.finiteSumObj f (igIter g η π x₀ T) - fStar ≤
      (1 - 1 / 2 * (n : ℝ) * μ * η) ^ T * (TauCeti.finiteSumObj f x₀ - fStar) +
        2 * (componentLipMax hn L_i) ^ 2 * η ^ 2 * (n : ℝ) ^ 2 * σ ^ 2 / μ := by
  refine igIter_linear_pl_bound hn hsmooth hsmooth_i hpl π hη0 hη1 (fun hLmax _ x ↦ ?_) x₀ T
  set L_max := componentLipMax hn L_i
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hμ_pos : 0 < μ := hpl.pos
  obtain ⟨hη_lin, hη_two⟩ := ig_step_aux hn hLmax hη0 hη1
  have hsmooth_max := hasLipschitzGrad_finiteSumObj_componentLipMax hn hsmooth_i
  have hdesc := finiteSumObj_rrEpoch_sub_le hn hsmooth_max hsmooth_i π hη0 hη_lin x
  refine (epoch_pl_step_of_descent
    ((n : ℝ) * η / 2) 0 (4 * η ^ 2 * (n : ℝ) ^ 3 * α * L)
    (2 * η ^ 2 * (n : ℝ) ^ 3 * σ ^ 2) (1 / 2 * (n : ℝ) * μ * η)
    (hpl.sub_nonneg x) (hpl.two_mul_sub_le_norm_sq x) (sq_nonneg _) hη0 (by positivity) hdesc
    ((sum_norm_rrInnerStep_sub_sq_le_of_noisyWeakGrowth
      hn hsmooth_i hwgc π hη0 hη_two x).trans_eq (by ring))
    (by ring_nf; exact le_rfl) ?_).trans_eq (by ring)
  have h2 := mul_le_mul_of_nonneg_left hη2 (by positivity : 0 ≤ 1 / 2 * (n : ℝ) * μ * η)
  have hid : L_max ^ 2 * η / 2 * (4 * η ^ 2 * (n : ℝ) ^ 3 * α * L) =
      (1 / 2 * (n : ℝ) * μ * η) * (4 * L_max ^ 2 * (n : ℝ) ^ 2 * (α * L / μ) * η ^ 2) := by
    field_simp [hμ_pos.ne']
  linarith [show 2 * μ * ((n : ℝ) * η / 2) = (n : ℝ) * μ * η by ring]

/-- Specialization of `finiteSumObj_igIter_sub_le_of_noisyWeakGrowth` to
$\eta \le \min\{(\sqrt{2}\, n L_{\max})^{-1}, (2 L_{\max} n \sqrt{\alpha L / \mu})^{-1}\}$. -/
theorem finiteSumObj_igIter_sub_le_of_noisyWeakGrowth_of_le_min
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n)
    {L μ fStar α σ η : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hwgc : Optimization.HasNoisyWeakGrowth α L fStar σ f g)
    (π : Equiv.Perm (Fin n))
    (hη0 : 0 ≤ η)
    (hη : η ≤ min (1 / (Real.sqrt 2 * (n : ℝ) * componentLipMax hn L_i))
      (1 / (2 * componentLipMax hn L_i * (n : ℝ) * Real.sqrt (α * L / μ))))
    (x₀ : E) (T : ℕ) :
    TauCeti.finiteSumObj f (igIter g η π x₀ T) - fStar ≤
      (1 - 1 / 2 * (n : ℝ) * μ * η) ^ T * (TauCeti.finiteSumObj f x₀ - fStar) +
        2 * (componentLipMax hn L_i) ^ 2 * η ^ 2 * (n : ℝ) ^ 2 * σ ^ 2 / μ := by
  have hLmax_nn := componentLipMax_nonneg hn fun i ↦ (hsmooth_i i).nonneg
  have hα_nn := hwgc.alpha_nonneg
  have hL_nn := hsmooth.nonneg
  have hμ_pos := hpl.pos
  have hquad := quad_step_le_one_of_le_div_sqrt
    (A := 2 * componentLipMax hn L_i * (n : ℝ)) (B := α * L / μ)
    (by positivity) (by positivity) hη0 (hη.trans (min_le_right _ _))
  have hη2 : 4 * (componentLipMax hn L_i) ^ 2 * (n : ℝ) ^ 2 * (α * L / μ) * η ^ 2 ≤ 1 := by
    linarith [show 4 * (componentLipMax hn L_i) ^ 2 * (n : ℝ) ^ 2 * (α * L / μ) * η ^ 2 =
      (2 * componentLipMax hn L_i * (n : ℝ)) ^ 2 * (α * L / μ) * η ^ 2 by ring]
  exact finiteSumObj_igIter_sub_le_of_noisyWeakGrowth
    hn hsmooth hsmooth_i hpl hwgc π hη0 (hη.trans (min_le_left _ _)) hη2 x₀ T

/-- **Table 1 (`IG/PL Interp+Invex`):** linear convergence of IG under finite-sum interpolation
and component-wise invexity. -/
theorem finiteSumObj_igIter_sub_le_of_interp_invex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n)
    {L μ η : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E} {xStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hmin : IsMinOn (TauCeti.finiteSumObj f) Set.univ xStar)
    (hinvex : ∀ i : Fin n, ∀ z : E, g i z = 0 → IsMinOn (f i) Set.univ z)
    (hinterp : Optimization.IsInterpolatingFiniteSum g)
    (hpl : TauCeti.IsPolyakLojasiewicz μ (TauCeti.finiteSumObj f xStar)
      (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (π : Equiv.Perm (Fin n))
    (hη0 : 0 ≤ η)
    (hη : η ≤ min (1 / (Real.sqrt 2 * (n : ℝ) * componentLipMax hn L_i))
      (1 / (2 * componentLipMax hn L_i * (n : ℝ) * Real.sqrt (componentLipMax hn L_i / μ))))
    (x₀ : E) (T : ℕ) :
    TauCeti.finiteSumObj f (igIter g η π x₀ T) - TauCeti.finiteSumObj f xStar ≤
      (1 - 1 / 2 * (n : ℝ) * μ * η) ^ T *
        (TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar) := by
  by_cases hne : ∃ x : E, TauCeti.finiteSumObj f xStar < TauCeti.finiteSumObj f x
  · have hsgc := hasStrongGrowth_of_isInterpolatingFiniteSum_of_invex
      hn hsmooth hsmooth_i hmin hinvex hinterp hpl hne
    simpa using finiteSumObj_igIter_sub_le_of_noisyStrongGrowth_of_le_min
      hn hsmooth hsmooth_i hpl hsgc.hasNoisyStrongGrowth π hη0 hη x₀ T
  · simp [eq_of_not_exists_lt hpl.le_apply hne]

end IncrementalGradientConvergence

end Papers.arxiv_2304_00459

end
