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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2304_00459.ProbabilityMeasures
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# One-Epoch Descent, Pathwise Inner-Epoch Drift, and Recurrence Complexity

This module formalizes Appendix C Lemmas 2, 3, and 5 of Fan, Thrampoulidis, and Schmidt
(`arXiv:2304.00459v1`): `finiteSumObj_rrEpoch_sub_le` (Lemma 2),
`sum_norm_rrInnerStep_sub_sq_le` (Lemma 3), and `recurrence_sample_complexity` (Lemma 5).

All theorems in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2304_00459

open MeasureTheory ProbabilityTheory
open scoped BigOperators Finset RealInnerProductSpace

section Helpers

private lemma norm_sum_sq_le_card_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (v : Fin k → E) :
    ‖∑ j : Fin k, v j‖ ^ 2 ≤ (k : ℝ) * ∑ j : Fin k, ‖v j‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hjen := Optimization.norm_finiteSumGrad_sq_le hk (fun j (_ : E) ↦ v j) (0 : E)
    rw [TauCeti.finiteSumGrad_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)), mul_pow] at hjen
    have hmul := mul_le_mul_of_nonneg_left hjen (sq_nonneg (k : ℝ))
    have h1 : (k : ℝ) ^ 2 * ((k : ℝ)⁻¹ ^ 2 * ‖∑ j : Fin k, v j‖ ^ 2) =
        ‖∑ j : Fin k, v j‖ ^ 2 := by field_simp [hk0]
    have h2 : (k : ℝ) ^ 2 * ((k : ℝ)⁻¹ * ∑ j : Fin k, ‖v j‖ ^ 2) =
        (k : ℝ) * ∑ j : Fin k, ‖v j‖ ^ 2 := by field_simp [hk0]
    linarith

private lemma sum_fin_le_sum_fin_of_le_of_nonneg {k n : ℕ} (hk : k ≤ n) (a : ℕ → ℝ)
    (ha : ∀ m, 0 ≤ a m) :
    ∑ j : Fin k, a j ≤ ∑ i : Fin n, a i := by
  let emb : Fin k → Fin n := fun j ↦ ⟨j, Nat.lt_of_lt_of_le j.isLt hk⟩
  have hinj : Function.Injective emb := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  have himg : ∑ j : Fin k, a j = ∑ i ∈ Finset.univ.image emb, a i := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  rw [himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ ha i

private lemma two_mul_sum_fin_val_le (n : ℕ) :
    2 * ∑ i : Fin n, (i : ℝ) ≤ (n : ℝ) ^ 2 := by
  have heq : 2 * ∑ i : Fin n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
      rw [mul_add, ih]; ring
  rw [heq]; nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma two_mul_sq_step_le_one_of_le_div_sqrt_two {n : ℕ} (hn : 0 < n) {L_max η : ℝ}
    (hL : 0 ≤ L_max) (hη0 : 0 ≤ η) (hη : η ≤ 1 / (Real.sqrt 2 * (n : ℝ) * L_max)) :
    2 * η ^ 2 * (n : ℝ) ^ 2 * L_max ^ 2 ≤ 1 := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · norm_num
  · have hden : 0 < Real.sqrt 2 * (n : ℝ) * L_max := by positivity
    have hprod : η * (Real.sqrt 2 * (n : ℝ) * L_max) ≤ 1 := (le_div_iff₀ hden).mp hη
    have hsq : (η * (Real.sqrt 2 * (n : ℝ) * L_max)) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hη0 hden.le]
    have hmul_eq : 2 * η ^ 2 * (n : ℝ) ^ 2 * L_max ^ 2 =
        (η * (Real.sqrt 2 * (n : ℝ) * L_max)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_lt_two.le]; ring
    linarith

private lemma grad_sub_lip_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (i : Fin n) (u v : E) :
    ‖g i u - g i v‖ ^ 2 ≤ (componentLipMax hn L_i) ^ 2 * ‖u - v‖ ^ 2 := by
  set L_max := componentLipMax hn L_i
  have hLmax0 : 0 ≤ L_max := componentLipMax_nonneg hn fun k ↦ (hsmooth_i k).nonneg
  have hlip : ‖g i u - g i v‖ ≤ L_max * ‖u - v‖ :=
    ((hsmooth_i i).lipschitz u v).trans
      (mul_le_mul_of_nonneg_right (le_componentLipMax hn L_i i) (norm_nonneg _))
  have hsq : ‖g i u - g i v‖ ^ 2 ≤ (L_max * ‖u - v‖) ^ 2 := by
    nlinarith [norm_nonneg (g i u - g i v), mul_nonneg hLmax0 (norm_nonneg (u - v))]
  linarith [show (L_max * ‖u - v‖) ^ 2 = L_max ^ 2 * ‖u - v‖ ^ 2 by ring]

end Helpers

/-! ### Lemma 2: One-Epoch Descent Inequality -/

section OneEpochDescent

/-- **One-epoch descent inequality (Lemma 2, pathwise bound):** for any permutation $\pi$ and step
size $\eta \ge 0$ with $\eta n L \le 1$,
$$F(x_n) \le F(x_0) - \frac{n\eta}{2}\|\nabla F(x_0)\|^2
  + \frac{L_{\max}^2 \eta}{2}\sum_{j=0}^{n-1}\|x_j - x_0\|^2.$$ -/
theorem finiteSumObj_rrEpoch_sub_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {L : ℝ} {L_i : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (π : Equiv.Perm (Fin n))
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η * (n : ℝ) * L ≤ 1)
    (x : E) :
    TauCeti.finiteSumObj f (rrEpoch g η π x) ≤
      TauCeti.finiteSumObj f x - (n : ℝ) * η / 2 * ‖TauCeti.finiteSumGrad g x‖ ^ 2 +
        (componentLipMax hn L_i) ^ 2 * η / 2 *
          ∑ j : Fin n, ‖rrInnerStep g η π x j - x‖ ^ 2 := by
  set L_max := componentLipMax hn L_i
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set gBar : E := (n : ℝ)⁻¹ • ∑ j : Fin n, g (π j) (rrInnerStep g η π x j)
  have hdisp : rrEpoch g η π x - x = -(((n : ℝ) * η) • gBar) := by
    rw [rrEpoch_sub_eq_neg_smul_sum]; congr 1; dsimp only [gBar]
    rw [smul_smul, show (n : ℝ) * η * (n : ℝ)⁻¹ = η * ((n : ℝ) * (n : ℝ)⁻¹) by ring,
      mul_inv_cancel₀ hn0, mul_one]
  have hquad := hsmooth.apply_le_add_inner_add_div_norm_sq x (rrEpoch g η π x)
  set a : E := TauCeti.finiteSumGrad g x
  have hinner_id :
      ⟪a, rrEpoch g η π x - x⟫ + L / 2 * ‖rrEpoch g η π x - x‖ ^ 2 =
        -((n : ℝ) * η / 2) * ‖a‖ ^ 2 -
          ((n : ℝ) * η / 2) * (1 - (n : ℝ) * L * η) * ‖gBar‖ ^ 2 +
          ((n : ℝ) * η / 2) * ‖a - gBar‖ ^ 2 := by
    rw [hdisp, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hη0), mul_pow]
    have hsub := norm_sub_sq_real a gBar
    calc -((n : ℝ) * η * ⟪a, gBar⟫) + L / 2 * (((n : ℝ) * η) ^ 2 * ‖gBar‖ ^ 2)
        = -((n : ℝ) * η / 2) * (2 * ⟪a, gBar⟫) + L / 2 * ((n : ℝ) * η) ^ 2 * ‖gBar‖ ^ 2 := by ring
      _ = -((n : ℝ) * η / 2) * (‖a‖ ^ 2 + ‖gBar‖ ^ 2 - ‖a - gBar‖ ^ 2) +
            L / 2 * ((n : ℝ) * η) ^ 2 * ‖gBar‖ ^ 2 := by congr 2; linarith
      _ = -((n : ℝ) * η / 2) * ‖a‖ ^ 2 -
            ((n : ℝ) * η / 2) * (1 - (n : ℝ) * L * η) * ‖gBar‖ ^ 2 +
            ((n : ℝ) * η / 2) * ‖a - gBar‖ ^ 2 := by ring
  have hmid_nn : 0 ≤ ((n : ℝ) * η / 2) * (1 - (n : ℝ) * L * η) * ‖gBar‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity)
      (by linarith [show (n : ℝ) * L * η = η * (n : ℝ) * L by ring])) (sq_nonneg _)
  have ha_eq : a = (n : ℝ)⁻¹ • ∑ j : Fin n, g (π j) x := by
    dsimp only [a]; rw [TauCeti.finiteSumGrad_def]
    exact congrArg ((n : ℝ)⁻¹ • ·) (Equiv.sum_comp π (fun i ↦ g i x)).symm
  have hdiff_eq :
      a - gBar = (n : ℝ)⁻¹ • ∑ j : Fin n, (g (π j) x - g (π j) (rrInnerStep g η π x j)) := by
    rw [ha_eq]; dsimp only [gBar]; rw [← smul_sub, ← Finset.sum_sub_distrib]
  have hdiff_bound : ‖a - gBar‖ ^ 2 ≤
      (n : ℝ)⁻¹ * (L_max ^ 2 * ∑ j : Fin n, ‖rrInnerStep g η π x j - x‖ ^ 2) := by
    rw [hdiff_eq]
    have hjen := Optimization.norm_finiteSumGrad_sq_le hn
      (fun j (_ : E) ↦ g (π j) x - g (π j) (rrInnerStep g η π x j)) (0 : E)
    rw [TauCeti.finiteSumGrad_def] at hjen
    refine hjen.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n)))
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_sub_rev (g (π j) x)]
    exact grad_sub_lip_sq hn hsmooth_i (π j) (rrInnerStep g η π x j) x
  have hscale : ((n : ℝ) * η / 2) * ‖a - gBar‖ ^ 2 ≤
      L_max ^ 2 * η / 2 * ∑ j : Fin n, ‖rrInnerStep g η π x j - x‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hdiff_bound (by positivity : 0 ≤ (n : ℝ) * η / 2)
    have hid : ((n : ℝ) * η / 2) *
        ((n : ℝ)⁻¹ * (L_max ^ 2 * ∑ j : Fin n, ‖rrInnerStep g η π x j - x‖ ^ 2)) =
        L_max ^ 2 * η / 2 * ∑ j : Fin n, ‖rrInnerStep g η π x j - x‖ ^ 2 := by
      field_simp [hn0]
    linarith
  linarith

/-- Corollary of `finiteSumObj_rrEpoch_sub_le` under $\eta \le (n L)^{-1}$. -/
theorem finiteSumObj_rrEpoch_sub_le_of_le_div
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {L : ℝ} {L_i : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (π : Equiv.Perm (Fin n))
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / ((n : ℝ) * L))
    (x : E) :
    TauCeti.finiteSumObj f (rrEpoch g η π x) ≤
      TauCeti.finiteSumObj f x - (n : ℝ) * η / 2 * ‖TauCeti.finiteSumGrad g x‖ ^ 2 +
        (componentLipMax hn L_i) ^ 2 * η / 2 *
          ∑ j : Fin n, ‖rrInnerStep g η π x j - x‖ ^ 2 := by
  have hη' : η * (n : ℝ) * L ≤ 1 := by
    rcases eq_or_lt_of_le hsmooth.nonneg with rfl | hL_pos
    · simp only [mul_zero, div_zero] at hη ⊢; norm_num
    · have hmul := (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hn) hL_pos)).mp hη
      linarith [show η * ((n : ℝ) * L) = η * (n : ℝ) * L by ring]
  exact finiteSumObj_rrEpoch_sub_le hn hsmooth hsmooth_i π hη0 hη' x

/-- **One-epoch descent inequality (Lemma 2, literal `Fin (n + 1)` sum):**
$$F(x_n) \le F(x_0) - \frac{n\eta}{2}\|\nabla F(x_0)\|^2
  + \frac{L_{\max}^2 \eta}{2}\sum_{j=0}^{n}\|x_j - x_0\|^2.$$ -/
theorem finiteSumObj_rrEpoch_sub_le_fin_succ
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {L : ℝ} {L_i : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (π : Equiv.Perm (Fin n))
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η * (n : ℝ) * L ≤ 1)
    (x : E) :
    TauCeti.finiteSumObj f (rrEpoch g η π x) ≤
      TauCeti.finiteSumObj f x - (n : ℝ) * η / 2 * ‖TauCeti.finiteSumGrad g x‖ ^ 2 +
        (componentLipMax hn L_i) ^ 2 * η / 2 *
          ∑ j : Fin (n + 1), ‖rrInnerStep g η π x j - x‖ ^ 2 := by
  have hbase := finiteSumObj_rrEpoch_sub_le hn hsmooth hsmooth_i π hη0 hη x
  have hsum :
      ∑ j : Fin n, ‖rrInnerStep g η π x j - x‖ ^ 2 ≤
        ∑ j : Fin (n + 1), ‖rrInnerStep g η π x j - x‖ ^ 2 := by
    rw [Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ (componentLipMax hn L_i) ^ 2 * η / 2)]

/-- **One-epoch descent inequality (Lemma 2, single-epoch expected bound):** taking expectation over
a uniform permutation $\pi \in \mathrm{Perm}(\mathrm{Fin}\, n)$ yields
$$\mathbb{E}[F(x_n)] \le F(x_0) - \frac{n\eta}{2}\|\nabla F(x_0)\|^2
  + \frac{L_{\max}^2 \eta}{2}\mathbb{E}\Bigl[\sum_{j=0}^{n-1}\|x_j - x_0\|^2\Bigr].$$ -/
theorem integral_finiteSumObj_rrEpoch_sub_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L : ℝ} {L_i : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η * (n : ℝ) * L ≤ 1)
    (x : E) :
    ∫ π, TauCeti.finiteSumObj f (rrEpoch g η π x) ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      TauCeti.finiteSumObj f x - (n : ℝ) * η / 2 * ‖TauCeti.finiteSumGrad g x‖ ^ 2 +
        (componentLipMax hn L_i) ^ 2 * η / 2 *
          ∫ π, (∑ j : Fin n, ‖rrInnerStep g η π x j - x‖ ^ 2)
            ∂Equiv.Perm.uniformMeasure (Fin n) := by
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  let c : ℝ := TauCeti.finiteSumObj f x - (n : ℝ) * η / 2 * ‖TauCeti.finiteSumGrad g x‖ ^ 2
  let α : ℝ := (componentLipMax hn L_i) ^ 2 * η / 2
  have hmono :
      ∫ π, TauCeti.finiteSumObj f (rrEpoch g η π x) ∂μ ≤
        ∫ π, (c + α * ∑ j : Fin n, ‖rrInnerStep g η π x j - x‖ ^ 2) ∂μ :=
    integral_mono (Equiv.Perm.integrable_uniformMeasure _) (Equiv.Perm.integrable_uniformMeasure _)
      fun π ↦ finiteSumObj_rrEpoch_sub_le hn hsmooth hsmooth_i π hη0 hη x
  refine hmono.trans_eq ?_
  rw [integral_add (Equiv.Perm.integrable_uniformMeasure _)
        (Equiv.Perm.integrable_uniformMeasure _),
    integral_const, probReal_univ, one_smul, integral_const_mul]

/-- **One-epoch descent inequality (Lemma 2, multi-epoch total expectation):** over
`rrProductMeasure (t + 1) n`,
$$\mathbb{E}[F(x_0^{t+1})]
  \le \mathbb{E}[F(x_0^t)] - \frac{n\eta}{2}\mathbb{E}\bigl[\|\nabla F(x_0^t)\|^2\bigr]
    + \frac{L_{\max}^2 \eta}{2}\mathbb{E}\Bigl[\sum_{j=0}^{n-1}\|x_j^t - x_0^t\|^2\Bigr].$$ -/
theorem integral_finiteSumObj_rrRun_succ_sub_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L : ℝ} {L_i : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η * (n : ℝ) * L ≤ 1)
    (x₀ : E) (t : ℕ) :
    ∫ ω : Fin (t + 1) → Equiv.Perm (Fin n),
        TauCeti.finiteSumObj f (rrRun g η x₀ (t + 1) ω) ∂rrProductMeasure (t + 1) n ≤
      ∫ ω' : Fin t → Equiv.Perm (Fin n),
          TauCeti.finiteSumObj f (rrRun g η x₀ t ω') ∂rrProductMeasure t n -
        (n : ℝ) * η / 2 *
          ∫ ω' : Fin t → Equiv.Perm (Fin n),
            ‖TauCeti.finiteSumGrad g (rrRun g η x₀ t ω')‖ ^ 2 ∂rrProductMeasure t n +
        (componentLipMax hn L_i) ^ 2 * η / 2 *
          ∫ ω : Fin (t + 1) → Equiv.Perm (Fin n),
            (∑ j : Fin n,
              ‖rrInnerStep g η (ω (Fin.last t)) (rrRun g η x₀ t (Fin.init ω)) j -
                rrRun g η x₀ t (Fin.init ω)‖ ^ 2)
            ∂rrProductMeasure (t + 1) n := by
  let Ψ₁ : E → Equiv.Perm (Fin n) → ℝ := fun x π ↦ TauCeti.finiteSumObj f (rrEpoch g η π x)
  let Ψ₂ : E → Equiv.Perm (Fin n) → ℝ :=
    fun x π ↦ ∑ j : Fin n, ‖rrInnerStep g η π x j - x‖ ^ 2
  have hlhs :
      ∫ ω : Fin (t + 1) → Equiv.Perm (Fin n),
          TauCeti.finiteSumObj f (rrRun g η x₀ (t + 1) ω) ∂rrProductMeasure (t + 1) n =
        ∫ ω' : Fin t → Equiv.Perm (Fin n),
          (∫ π, Ψ₁ (rrRun g η x₀ t ω') π ∂Equiv.Perm.uniformMeasure (Fin n))
          ∂rrProductMeasure t n := by
    simp_rw [rrRun_succ]; exact integral_rrProductMeasure_last t n g η x₀ Ψ₁
  have hdrift_eq :
      ∫ ω : Fin (t + 1) → Equiv.Perm (Fin n),
          (∑ j : Fin n, ‖rrInnerStep g η (ω (Fin.last t))
            (rrRun g η x₀ t (Fin.init ω)) j - rrRun g η x₀ t (Fin.init ω)‖ ^ 2)
          ∂rrProductMeasure (t + 1) n =
        ∫ ω' : Fin t → Equiv.Perm (Fin n),
          (∫ π, Ψ₂ (rrRun g η x₀ t ω') π ∂Equiv.Perm.uniformMeasure (Fin n))
          ∂rrProductMeasure t n := integral_rrProductMeasure_last t n g η x₀ Ψ₂
  rw [hlhs, hdrift_eq]
  have hmono :
      ∫ ω' : Fin t → Equiv.Perm (Fin n),
          (∫ π, Ψ₁ (rrRun g η x₀ t ω') π ∂Equiv.Perm.uniformMeasure (Fin n))
          ∂rrProductMeasure t n ≤
        ∫ ω' : Fin t → Equiv.Perm (Fin n),
          (TauCeti.finiteSumObj f (rrRun g η x₀ t ω') -
            ((n : ℝ) * η / 2) * ‖TauCeti.finiteSumGrad g (rrRun g η x₀ t ω')‖ ^ 2 +
            ((componentLipMax hn L_i) ^ 2 * η / 2) *
              (∫ π, Ψ₂ (rrRun g η x₀ t ω') π ∂Equiv.Perm.uniformMeasure (Fin n)))
          ∂rrProductMeasure t n :=
    integral_mono (integrable_rrProductMeasure t n _) (integrable_rrProductMeasure t n _)
      fun ω' ↦ integral_finiteSumObj_rrEpoch_sub_le hn hsmooth hsmooth_i hη0 hη
        (rrRun g η x₀ t ω')
  refine hmono.trans_eq ?_
  rw [integral_add (integrable_rrProductMeasure t n _) (integrable_rrProductMeasure t n _),
    integral_sub (integrable_rrProductMeasure t n _) (integrable_rrProductMeasure t n _),
    integral_const_mul, integral_const_mul]

/-- **One-epoch descent inequality (Lemma 2, multi-epoch total expectation with `Fin (n + 1)`
sum):** over `rrProductMeasure (t + 1) n`,
$$\mathbb{E}[F(x_0^{t+1})]
  \le \mathbb{E}[F(x_0^t)] - \frac{n\eta}{2}\mathbb{E}\bigl[\|\nabla F(x_0^t)\|^2\bigr]
    + \frac{L_{\max}^2 \eta}{2}\mathbb{E}\Bigl[\sum_{j=0}^{n}\|x_j^t - x_0^t\|^2\Bigr].$$ -/
theorem integral_finiteSumObj_rrRun_succ_sub_le_fin_succ
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L : ℝ} {L_i : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η * (n : ℝ) * L ≤ 1)
    (x₀ : E) (t : ℕ) :
    ∫ ω : Fin (t + 1) → Equiv.Perm (Fin n),
        TauCeti.finiteSumObj f (rrRun g η x₀ (t + 1) ω) ∂rrProductMeasure (t + 1) n ≤
      ∫ ω' : Fin t → Equiv.Perm (Fin n),
          TauCeti.finiteSumObj f (rrRun g η x₀ t ω') ∂rrProductMeasure t n -
        (n : ℝ) * η / 2 *
          ∫ ω' : Fin t → Equiv.Perm (Fin n),
            ‖TauCeti.finiteSumGrad g (rrRun g η x₀ t ω')‖ ^ 2 ∂rrProductMeasure t n +
        (componentLipMax hn L_i) ^ 2 * η / 2 *
          ∫ ω : Fin (t + 1) → Equiv.Perm (Fin n),
            (∑ j : Fin (n + 1), ‖rrInnerStep g η (ω (Fin.last t))
              (rrRun g η x₀ t (Fin.init ω)) j - rrRun g η x₀ t (Fin.init ω)‖ ^ 2)
            ∂rrProductMeasure (t + 1) n := by
  have hbase := integral_finiteSumObj_rrRun_succ_sub_le hn hsmooth hsmooth_i hη0 hη x₀ t
  have hmono :
      ∫ ω : Fin (t + 1) → Equiv.Perm (Fin n),
          (∑ j : Fin n, ‖rrInnerStep g η (ω (Fin.last t))
            (rrRun g η x₀ t (Fin.init ω)) j - rrRun g η x₀ t (Fin.init ω)‖ ^ 2)
          ∂rrProductMeasure (t + 1) n ≤
        ∫ ω : Fin (t + 1) → Equiv.Perm (Fin n),
          (∑ j : Fin (n + 1), ‖rrInnerStep g η (ω (Fin.last t))
            (rrRun g η x₀ t (Fin.init ω)) j - rrRun g η x₀ t (Fin.init ω)‖ ^ 2)
          ∂rrProductMeasure (t + 1) n :=
    integral_mono (integrable_rrProductMeasure (t + 1) n _)
      (integrable_rrProductMeasure (t + 1) n _) fun ω ↦ by
      rw [Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hmono
    (by positivity : 0 ≤ (componentLipMax hn L_i) ^ 2 * η / 2)]

end OneEpochDescent

/-! ### Lemma 3: Pathwise Inner-Epoch Drift Bounds (Incremental Gradient) -/

section DeterministicDrift

private lemma norm_rrInnerStep_sub_sq_le_ig
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (π : Equiv.Perm (Fin n)) {η : ℝ} (hη0 : 0 ≤ η) (x : E) (i : Fin n) :
    ‖rrInnerStep g η π x i - x‖ ^ 2 ≤
      2 * η ^ 2 * (componentLipMax hn L_i) ^ 2 * (i : ℝ) *
          (∑ m : Fin n, ‖rrInnerStep g η π x m - x‖ ^ 2) +
        2 * η ^ 2 * (i : ℝ) * (∑ k : Fin n, ‖g k x‖ ^ 2) := by
  set L_max := componentLipMax hn L_i
  set S : ℝ := ∑ m : Fin n, ‖rrInnerStep g η π x m - x‖ ^ 2
  set G : ℝ := ∑ k : Fin n, ‖g k x‖ ^ 2
  let idx : Fin i.val → Fin n := fun j ↦ ⟨j, Nat.lt_trans j.isLt i.isLt⟩
  have hdisp := rrInnerStep_sub_eq_neg_smul_sum g η π x i.isLt.le
  have hnorm : ‖rrInnerStep g η π x i - x‖ ^ 2 =
      η ^ 2 * ‖∑ j : Fin i.val, g (π (idx j)) (rrInnerStep g η π x j)‖ ^ 2 := by
    rw [hdisp, norm_neg, norm_smul, Real.norm_of_nonneg hη0, mul_pow]
  let u : E := ∑ j : Fin i.val, (g (π (idx j)) (rrInnerStep g η π x j) - g (π (idx j)) x)
  let v : E := ∑ j : Fin i.val, g (π (idx j)) x
  have hsplit : ∑ j : Fin i.val, g (π (idx j)) (rrInnerStep g η π x j) = u + v := by
    dsimp only [u, v]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by abel
  have hu_bound : ‖u‖ ^ 2 ≤ (i : ℝ) * (L_max ^ 2 * S) := by
    refine (norm_sum_sq_le_card_mul _).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have hterm :
        ∑ j : Fin i.val, ‖g (π (idx j)) (rrInnerStep g η π x j) - g (π (idx j)) x‖ ^ 2 ≤
          ∑ j : Fin i.val, L_max ^ 2 * ‖rrInnerStep g η π x j - x‖ ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ grad_sub_lip_sq hn hsmooth_i (π (idx j)) _ _
    refine hterm.trans ?_; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_fin_le_sum_fin_of_le_of_nonneg i.isLt.le
      (fun m ↦ ‖rrInnerStep g η π x m - x‖ ^ 2) (fun _ ↦ sq_nonneg _)) (sq_nonneg _)
  have hv_bound : ‖v‖ ^ 2 ≤ (i : ℝ) * G := by
    refine (norm_sum_sq_le_card_mul _).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have hsub := sum_fin_le_sum_fin_of_le_of_nonneg i.isLt.le
      (fun m ↦ if hm : m < n then ‖g (π ⟨m, hm⟩) x‖ ^ 2 else 0)
      (fun m ↦ by split_ifs <;> positivity)
    have hlhs : ∑ j : Fin i.val, ‖g (π (idx j)) x‖ ^ 2 =
        ∑ j : Fin i.val, if hj : (j : ℕ) < n then ‖g (π ⟨j, hj⟩) x‖ ^ 2 else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        split_ifs with hj <;> [rfl; exact absurd (Nat.lt_trans j.isLt i.isLt) hj]
    have hrhs : (∑ m : Fin n, if hm : (m : ℕ) < n then ‖g (π ⟨m, hm⟩) x‖ ^ 2 else 0) = G := by
      have heq : (∑ m : Fin n, if hm : (m : ℕ) < n then ‖g (π ⟨m, hm⟩) x‖ ^ 2 else 0) =
          ∑ m : Fin n, ‖g (π m) x‖ ^ 2 :=
        Finset.sum_congr rfl fun m _ ↦ by split_ifs with hm <;> [rfl; exact absurd m.isLt hm]
      rw [heq]; exact Equiv.sum_comp π (fun k ↦ ‖g k x‖ ^ 2)
    linarith
  have hsum_uv : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    have h1 := norm_add_sq_real u v; have h2 : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at h2; linarith
  rw [hnorm, hsplit]
  have hcomb : ‖u + v‖ ^ 2 ≤ 2 * L_max ^ 2 * (i : ℝ) * S + 2 * (i : ℝ) * G := by
    linarith [show 2 * ((i : ℝ) * (L_max ^ 2 * S)) = 2 * L_max ^ 2 * (i : ℝ) * S by ring]
  nlinarith [mul_le_mul_of_nonneg_left hcomb (sq_nonneg η),
    show η ^ 2 * (2 * L_max ^ 2 * (i : ℝ) * S + 2 * (i : ℝ) * G) =
      2 * η ^ 2 * L_max ^ 2 * (i : ℝ) * S + 2 * η ^ 2 * (i : ℝ) * G by ring]

/-- **Pathwise inner-epoch drift bound (Lemma 3, general form):** for any permutation $\pi$ and
step size $\eta \ge 0$ satisfying $2 \eta^2 n^2 L_{\max}^2 \le 1$,
$$\sum_{i=0}^{n-1} \|x_i - x_0\|^2
  \le 2 \eta^2 n^3 \Bigl(\frac{1}{n}\sum_{i=0}^{n-1} \|g_i(x_0)\|^2\Bigr).$$ -/
theorem sum_norm_rrInnerStep_sub_sq_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {L_i : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (π : Equiv.Perm (Fin n))
    {η : ℝ} (hη0 : 0 ≤ η)
    (hη : 2 * η ^ 2 * (n : ℝ) ^ 2 * (componentLipMax hn L_i) ^ 2 ≤ 1)
    (x : E) :
    ∑ i : Fin n, ‖rrInnerStep g η π x i - x‖ ^ 2 ≤
      2 * η ^ 2 * (n : ℝ) ^ 3 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2) := by
  set L_max := componentLipMax hn L_i
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set S : ℝ := ∑ m : Fin n, ‖rrInnerStep g η π x m - x‖ ^ 2
  set G : ℝ := ∑ k : Fin n, ‖g k x‖ ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : S ≤ ∑ i : Fin n, (2 * η ^ 2 * L_max ^ 2 * (i : ℝ) * S + 2 * η ^ 2 * (i : ℝ) * G) :=
    Finset.sum_le_sum fun i _ ↦ norm_rrInnerStep_sub_sq_le_ig hn hsmooth_i π hη0 x i
  have ha : ∑ i : Fin n, 2 * η ^ 2 * L_max ^ 2 * (i : ℝ) * S =
      η ^ 2 * L_max ^ 2 * S * (2 * ∑ i : Fin n, (i : ℝ)) := by
    simp_rw [show ∀ i : Fin n, 2 * η ^ 2 * L_max ^ 2 * (i : ℝ) * S =
      (η ^ 2 * L_max ^ 2 * S * 2) * (i : ℝ) by intro i; ring, ← Finset.mul_sum]; ring
  have hb : ∑ i : Fin n, 2 * η ^ 2 * (i : ℝ) * G = η ^ 2 * G * (2 * ∑ i : Fin n, (i : ℝ)) := by
    simp_rw [show ∀ i : Fin n, 2 * η ^ 2 * (i : ℝ) * G = (η ^ 2 * G * 2) * (i : ℝ) by
      intro i; ring, ← Finset.mul_sum]; ring
  have h3 : (η ^ 2 * L_max ^ 2 * S + η ^ 2 * G) * (2 * ∑ i : Fin n, (i : ℝ)) ≤
      (η ^ 2 * L_max ^ 2 * S + η ^ 2 * G) * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (two_mul_sum_fin_val_le n) (by positivity)
  rw [Finset.sum_add_distrib, ha, hb] at h1
  have hsum_all : S ≤ η ^ 2 * (n : ℝ) ^ 2 * L_max ^ 2 * S + η ^ 2 * (n : ℝ) ^ 2 * G := by
    linarith [show (η ^ 2 * L_max ^ 2 * S + η ^ 2 * G) * (n : ℝ) ^ 2 =
      η ^ 2 * (n : ℝ) ^ 2 * L_max ^ 2 * S + η ^ 2 * (n : ℝ) ^ 2 * G by ring]
  have hhalf : 2 * (η ^ 2 * (n : ℝ) ^ 2 * L_max ^ 2 * S) ≤ S := by
    nlinarith [show 2 * (η ^ 2 * (n : ℝ) ^ 2 * L_max ^ 2 * S) =
      (2 * η ^ 2 * (n : ℝ) ^ 2 * L_max ^ 2) * S by ring, mul_le_mul_of_nonneg_right hη hS0]
  have hmul_n : 2 * η ^ 2 * (n : ℝ) ^ 2 * G = 2 * η ^ 2 * (n : ℝ) ^ 3 * ((n : ℝ)⁻¹ * G) := by
    field_simp [hn0]
  linarith

/-- Corollary of `sum_norm_rrInnerStep_sub_sq_le` under $\eta \le (\sqrt{2}\, n L_{\max})^{-1}$. -/
theorem sum_norm_rrInnerStep_sub_sq_le_of_le_div
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {L_i : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (π : Equiv.Perm (Fin n))
    {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / (Real.sqrt 2 * (n : ℝ) * componentLipMax hn L_i))
    (x : E) :
    ∑ i : Fin n, ‖rrInnerStep g η π x i - x‖ ^ 2 ≤
      2 * η ^ 2 * (n : ℝ) ^ 3 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2) :=
  sum_norm_rrInnerStep_sub_sq_le hn hsmooth_i π hη0
    (two_mul_sq_step_le_one_of_le_div_sqrt_two hn
      (componentLipMax_nonneg hn fun i ↦ (hsmooth_i i).nonneg) hη0 hη) x

/-- **Pathwise drift under noisy strong growth (Lemma 3, SGC bound):**
$$\sum_{i=0}^{n-1} \|x_i - x_0\|^2
  \le 2 \eta^2 n^3 \rho \|\nabla F(x_0)\|^2 + 2 \eta^2 n^3 \sigma^2.$$ -/
theorem sum_norm_rrInnerStep_sub_sq_le_of_noisyStrongGrowth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {L_i : Fin n → ℝ} {ρ σ : ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hsgc : Optimization.HasNoisyStrongGrowth ρ σ g)
    (π : Equiv.Perm (Fin n)) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : 2 * η ^ 2 * (n : ℝ) ^ 2 * (componentLipMax hn L_i) ^ 2 ≤ 1) (x : E) :
    ∑ i : Fin n, ‖rrInnerStep g η π x i - x‖ ^ 2 ≤
      2 * η ^ 2 * (n : ℝ) ^ 3 * ρ * ‖TauCeti.finiteSumGrad g x‖ ^ 2 +
        2 * η ^ 2 * (n : ℝ) ^ 3 * σ ^ 2 := by
  have hbase := sum_norm_rrInnerStep_sub_sq_le hn hsmooth_i π hη0 hη x
  have hbound :=
    mul_le_mul_of_nonneg_left (hsgc.bound x) (by positivity : 0 ≤ 2 * η ^ 2 * (n : ℝ) ^ 3)
  linarith [show 2 * η ^ 2 * (n : ℝ) ^ 3 * (ρ * ‖TauCeti.finiteSumGrad g x‖ ^ 2 + σ ^ 2) =
    2 * η ^ 2 * (n : ℝ) ^ 3 * ρ * ‖TauCeti.finiteSumGrad g x‖ ^ 2 +
      2 * η ^ 2 * (n : ℝ) ^ 3 * σ ^ 2 by ring]

/-- Corollary of `sum_norm_rrInnerStep_sub_sq_le_of_noisyStrongGrowth` under
$\eta \le (\sqrt{2}\, n L_{\max})^{-1}$. -/
theorem sum_norm_rrInnerStep_sub_sq_le_of_noisyStrongGrowth_of_le_div
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {L_i : Fin n → ℝ} {ρ σ : ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hsgc : Optimization.HasNoisyStrongGrowth ρ σ g)
    (π : Equiv.Perm (Fin n)) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / (Real.sqrt 2 * (n : ℝ) * componentLipMax hn L_i)) (x : E) :
    ∑ i : Fin n, ‖rrInnerStep g η π x i - x‖ ^ 2 ≤
      2 * η ^ 2 * (n : ℝ) ^ 3 * ρ * ‖TauCeti.finiteSumGrad g x‖ ^ 2 +
        2 * η ^ 2 * (n : ℝ) ^ 3 * σ ^ 2 :=
  sum_norm_rrInnerStep_sub_sq_le_of_noisyStrongGrowth hn hsmooth_i hsgc π hη0
    (two_mul_sq_step_le_one_of_le_div_sqrt_two hn
      (componentLipMax_nonneg hn fun i ↦ (hsmooth_i i).nonneg) hη0 hη) x

/-- **Pathwise drift under noisy weak growth (Lemma 3, WGC bound):**
$$\sum_{i=0}^{n-1} \|x_i - x_0\|^2
  \le 4 \eta^2 n^3 \alpha L (F(x_0) - f_\star) + 2 \eta^2 n^3 \sigma^2.$$ -/
theorem sum_norm_rrInnerStep_sub_sq_le_of_noisyWeakGrowth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {L_i : Fin n → ℝ} {α L fStar σ : ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hwgc : Optimization.HasNoisyWeakGrowth α L fStar σ f g)
    (π : Equiv.Perm (Fin n)) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : 2 * η ^ 2 * (n : ℝ) ^ 2 * (componentLipMax hn L_i) ^ 2 ≤ 1) (x : E) :
    ∑ i : Fin n, ‖rrInnerStep g η π x i - x‖ ^ 2 ≤
      4 * η ^ 2 * (n : ℝ) ^ 3 * α * L * (TauCeti.finiteSumObj f x - fStar) +
        2 * η ^ 2 * (n : ℝ) ^ 3 * σ ^ 2 := by
  have hbase := sum_norm_rrInnerStep_sub_sq_le hn hsmooth_i π hη0 hη x
  have hbound :=
    mul_le_mul_of_nonneg_left (hwgc.bound x) (by positivity : 0 ≤ 2 * η ^ 2 * (n : ℝ) ^ 3)
  linarith [show 2 * η ^ 2 * (n : ℝ) ^ 3 *
      (2 * α * L * (TauCeti.finiteSumObj f x - fStar) + σ ^ 2) =
    4 * η ^ 2 * (n : ℝ) ^ 3 * α * L * (TauCeti.finiteSumObj f x - fStar) +
      2 * η ^ 2 * (n : ℝ) ^ 3 * σ ^ 2 by ring]

/-- Corollary of `sum_norm_rrInnerStep_sub_sq_le_of_noisyWeakGrowth` under
$\eta \le (\sqrt{2}\, n L_{\max})^{-1}$. -/
theorem sum_norm_rrInnerStep_sub_sq_le_of_noisyWeakGrowth_of_le_div
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {L_i : Fin n → ℝ} {α L fStar σ : ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hwgc : Optimization.HasNoisyWeakGrowth α L fStar σ f g)
    (π : Equiv.Perm (Fin n)) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / (Real.sqrt 2 * (n : ℝ) * componentLipMax hn L_i)) (x : E) :
    ∑ i : Fin n, ‖rrInnerStep g η π x i - x‖ ^ 2 ≤
      4 * η ^ 2 * (n : ℝ) ^ 3 * α * L * (TauCeti.finiteSumObj f x - fStar) +
        2 * η ^ 2 * (n : ℝ) ^ 3 * σ ^ 2 :=
  sum_norm_rrInnerStep_sub_sq_le_of_noisyWeakGrowth hn hsmooth_i hwgc π hη0
    (two_mul_sq_step_le_one_of_le_div_sqrt_two hn
      (componentLipMax_nonneg hn fun i ↦ (hsmooth_i i).nonneg) hη0 hη) x

end DeterministicDrift

/-! ### Lemma 5: Linear Recurrence Sample Complexity -/

section RecurrenceComplexity

/-- **Linear recurrence sample complexity (Lemma 5):** if $\delta_T \le (1 - \eta \mu n)^T \delta_0$
with $\min\{\eta_1^{-1}, \eta_2^{-1}\} \le \eta$ and $\eta \mu n \le 1$, then any number of epochs
$T$ with total gradient evaluations
$n T \ge \max\{\eta_1, \eta_2\}\mu^{-1}\log(\delta_0/\varepsilon)$ achieves
$\delta_T \le \varepsilon$. -/
theorem recurrence_sample_complexity
    {δ_T δ_0 ε η μ η_1 η_2 : ℝ} {n T : ℕ}
    (hδ_T : δ_T ≤ (1 - η * μ * (n : ℝ)) ^ T * δ_0)
    (hη : 0 < η) (hμ : 0 < μ) (hn : 0 < n) (hstep : η * μ * (n : ℝ) ≤ 1)
    (hη1 : 0 < η_1) (hη2 : 0 < η_2) (hη_ge : min η_1⁻¹ η_2⁻¹ ≤ η)
    (hδ0 : 0 < δ_0) (hε : 0 < ε)
    (hK : max η_1 η_2 * μ⁻¹ * Real.log (δ_0 / ε) ≤ (n : ℝ) * (T : ℝ)) :
    δ_T ≤ ε := by
  have h1 : 0 ≤ 1 - η * μ * (n : ℝ) := by linarith
  have h2 : 1 - η * μ * (n : ℝ) ≤ Real.exp (-(η * μ * (n : ℝ))) := by
    linarith [Real.add_one_le_exp (-(η * μ * (n : ℝ)))]
  have hpow : (1 - η * μ * (n : ℝ)) ^ T ≤ Real.exp ((T : ℝ) * -(η * μ * (n : ℝ))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ h1 h2 T
  have hlog : Real.log (δ_0 / ε) ≤ (n : ℝ) * (T : ℝ) * μ * η := by
    rcases le_or_gt (Real.log (δ_0 / ε)) 0 with hlog_le | hlog_pos
    · have hrhs_nn : 0 ≤ (n : ℝ) * (T : ℝ) * μ * η := by positivity
      linarith
    · have hinv_le : η⁻¹ ≤ max η_1 η_2 := by
        rcases min_le_iff.mp hη_ge with h1' | h2'
        · exact ((inv_le_comm₀ hη1 hη).mp h1').trans (le_max_left _ _)
        · exact ((inv_le_comm₀ hη2 hη).mp h2').trans (le_max_right _ _)
      have hpos_fac : 0 < μ⁻¹ * Real.log (δ_0 / ε) := mul_pos (inv_pos.mpr hμ) hlog_pos
      have hmul1 : η⁻¹ * μ⁻¹ * Real.log (δ_0 / ε) ≤
          max η_1 η_2 * μ⁻¹ * Real.log (δ_0 / ε) := by
        nlinarith [mul_le_mul_of_nonneg_right hinv_le hpos_fac.le]
      have hmul2 := mul_le_mul_of_nonneg_left (hmul1.trans hK) (mul_nonneg hη.le hμ.le)
      have hleft_id : η * μ * (η⁻¹ * μ⁻¹ * Real.log (δ_0 / ε)) = Real.log (δ_0 / ε) := by
        field_simp [hη.ne', hμ.ne']
      linarith [show η * μ * ((n : ℝ) * (T : ℝ)) = (n : ℝ) * (T : ℝ) * μ * η by ring]
  have hexp_le : Real.exp ((T : ℝ) * -(η * μ * (n : ℝ))) ≤ ε / δ_0 := by
    have hlog_eq : Real.log (ε / δ_0) = -Real.log (δ_0 / ε) := by rw [← Real.log_inv, inv_div]
    rw [← Real.exp_log (div_pos hε hδ0), Real.exp_le_exp, hlog_eq]
    linarith [show (T : ℝ) * -(η * μ * (n : ℝ)) = -((n : ℝ) * (T : ℝ) * μ * η) by ring]
  have hprod_le : Real.exp ((T : ℝ) * -(η * μ * (n : ℝ))) * δ_0 ≤ ε := by
    calc Real.exp ((T : ℝ) * -(η * μ * (n : ℝ))) * δ_0
        ≤ (ε / δ_0) * δ_0 := mul_le_mul_of_nonneg_right hexp_le hδ0.le
      _ = ε := div_mul_cancel₀ ε hδ0.ne'
  linarith [mul_le_mul_of_nonneg_right hpow hδ0.le]

/-- Specialization of `recurrence_sample_complexity` for the exact maximal step-size choice
$\eta = \min\{\eta_1^{-1}, \eta_2^{-1}\}$. -/
theorem recurrence_sample_complexity_of_eq_min
    {δ_T δ_0 ε η μ η_1 η_2 : ℝ} {n T : ℕ}
    (hδ_T : δ_T ≤ (1 - η * μ * (n : ℝ)) ^ T * δ_0)
    (hη : 0 < η) (hμ : 0 < μ) (hn : 0 < n) (hstep : η * μ * (n : ℝ) ≤ 1)
    (hη1 : 0 < η_1) (hη2 : 0 < η_2) (hη_eq : η = min η_1⁻¹ η_2⁻¹)
    (hδ0 : 0 < δ_0) (hε : 0 < ε)
    (hK : max η_1 η_2 * μ⁻¹ * Real.log (δ_0 / ε) ≤ (n : ℝ) * (T : ℝ)) :
    δ_T ≤ ε :=
  recurrence_sample_complexity hδ_T hη hμ hn hstep hη1 hη2 hη_eq.ge hδ0 hε hK

/-- **Linear recurrence sample complexity (Lemma 5, existential step-size form):** if a family of
bounds $\delta_T(\eta)$ satisfies $\delta_T(\eta) \le (1 - \eta \mu n)^T \delta_0$ for all
$0 < \eta \le \min\{\eta_1^{-1}, \eta_2^{-1}\}$ with $\eta \mu n \le 1$, then there exists
$0 < \eta \le \min\{\eta_1^{-1}, \eta_2^{-1}\}$ such that every epoch count $T$ with
$n T \ge \max\{\eta_1, \eta_2\} \mu^{-1} \log(\delta_0 / \varepsilon)$ achieves
$\delta_T(\eta) \le \varepsilon$. -/
theorem recurrence_sample_complexity_exists_step
    (δ_T : ℝ → ℕ → ℝ) {δ_0 ε μ η_1 η_2 : ℝ} {n : ℕ}
    (hrec : ∀ η : ℝ, 0 < η → η ≤ min η_1⁻¹ η_2⁻¹ → η * μ * (n : ℝ) ≤ 1 →
      ∀ T : ℕ, δ_T η T ≤ (1 - η * μ * (n : ℝ)) ^ T * δ_0)
    (hμ : 0 < μ) (hn : 0 < n) (hη1 : 0 < η_1) (hη2 : 0 < η_2)
    (hstep : min η_1⁻¹ η_2⁻¹ * μ * (n : ℝ) ≤ 1) (hδ0 : 0 < δ_0) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ min η_1⁻¹ η_2⁻¹ ∧
      ∀ T : ℕ, max η_1 η_2 * μ⁻¹ * Real.log (δ_0 / ε) ≤ (n : ℝ) * (T : ℝ) → δ_T η T ≤ ε :=
  have hη : 0 < min η_1⁻¹ η_2⁻¹ := lt_min (inv_pos.mpr hη1) (inv_pos.mpr hη2)
  ⟨min η_1⁻¹ η_2⁻¹, hη, le_rfl, fun T hK ↦ recurrence_sample_complexity_of_eq_min
    (hrec (min η_1⁻¹ η_2⁻¹) hη le_rfl hstep T) hη hμ hn hstep hη1 hη2 rfl hδ0 hε hK⟩

end RecurrenceComplexity

end Papers.arxiv_2304_00459

end
