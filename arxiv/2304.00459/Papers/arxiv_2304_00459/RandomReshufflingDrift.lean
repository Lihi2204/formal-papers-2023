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
public import PaperLib.Probability.Combinatorics.RandomPermutation.SampleMeanVariance
public import Papers.arxiv_2304_00459.ProbabilityMeasures

/-!
# Expected Inner-Epoch Drift Bounds for Random Reshuffling (Lemma 4)

Formalizes Appendix C Lemma 4 of Fan, Thrampoulidis, and Schmidt
(`arXiv:2304.00459v1`) for both a single uniform random permutation epoch and multi-epoch Random
Reshuffling trajectories under `rrProductMeasure (t + 1) n`: single-epoch expected drift bounds
(`integral_sum_norm_rrInnerStep_sub_sq_le`, noisy SGC/WGC variants, and `_of_le_div` forms without
positivity of $L_{\max}$), and multi-epoch total-expectation drift bounds
(`integral_sum_norm_rrInnerStep_rrRun_sub_sq_le_of_noisyStrongGrowth`,
`integral_sum_norm_rrInnerStep_rrRun_sub_sq_le_of_noisyWeakGrowth`, and `_of_le_div` forms).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2304_00459

open MeasureTheory ProbabilityTheory
open scoped BigOperators Finset RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Helpers

private lemma norm_add_three_sq_le (u v w : E) :
    ‖u + v + w‖ ^ 2 ≤ 3 * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 + 3 * ‖w‖ ^ 2 := by
  have h1 := norm_add_sq_real (u + v) w
  have h2 := norm_add_sq_real u v
  have h3 : ⟪u + v, w⟫ = ⟪u, w⟫ + ⟪v, w⟫ := inner_add_left u v w
  linarith [norm_sub_sq_real u v, norm_sub_sq_real v w, norm_sub_sq_real u w,
    sq_nonneg ‖u - v‖, sq_nonneg ‖v - w‖, sq_nonneg ‖u - w‖]

private lemma norm_sum_sq_le_card_mul {k : ℕ} (v : Fin k → E) :
    ‖∑ j : Fin k, v j‖ ^ 2 ≤ (k : ℝ) * ∑ j : Fin k, ‖v j‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hjen := Optimization.norm_finiteSumGrad_sq_le hk (fun j (_ : E) ↦ v j) (0 : E)
    rw [TauCeti.finiteSumGrad_def, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at hjen
    calc ‖∑ j : Fin k, v j‖ ^ 2
        = (k : ℝ) ^ 2 * (((k : ℝ)⁻¹) ^ 2 * ‖∑ j : Fin k, v j‖ ^ 2) := by field_simp [hk0]
      _ ≤ (k : ℝ) ^ 2 * ((k : ℝ)⁻¹ * ∑ j : Fin k, ‖v j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hjen (sq_nonneg _)
      _ = (k : ℝ) * ∑ j : Fin k, ‖v j‖ ^ 2 := by field_simp [hk0]

private lemma sum_fin_le_sum_fin_of_le_of_nonneg {k n : ℕ} (hk : k ≤ n) (a : ℕ → ℝ)
    (ha : ∀ m, 0 ≤ a m) : ∑ j : Fin k, a j ≤ ∑ i : Fin n, a i := by
  let emb : Fin k → Fin n := fun j ↦ ⟨j, Nat.lt_of_lt_of_le j.isLt hk⟩
  have hinj : Function.Injective emb := fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  have himg : ∑ j : Fin k, a j = ∑ i ∈ Finset.univ.image emb, a i := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  rw [himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ ha i

private lemma two_mul_sum_fin_val_eq (n : ℕ) :
    2 * ∑ i : Fin n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    rw [mul_add, ih]; ring

private lemma two_mul_sum_fin_val_le (n : ℕ) : 2 * ∑ i : Fin n, (i : ℝ) ≤ (n : ℝ) ^ 2 := by
  rw [two_mul_sum_fin_val_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma six_mul_sum_fin_val_sq_eq (n : ℕ) :
    6 * ∑ i : Fin n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    rw [mul_add, ih]; ring

private lemma three_mul_sum_fin_val_sq_le (n : ℕ) : 3 * ∑ i : Fin n, (i : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h6 := six_mul_sum_fin_val_sq_eq n
    nlinarith [sq_nonneg (n : ℝ)]

private lemma six_mul_sum_fin_val_mul_sub_eq (n : ℕ) :
    6 * ∑ i : Fin n, (i : ℝ) * ((n : ℝ) - (i : ℝ)) = (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
  have h1 : ∑ i : Fin n, (i : ℝ) * ((n : ℝ) - (i : ℝ)) =
      (n : ℝ) * ∑ i : Fin n, (i : ℝ) - ∑ i : Fin n, (i : ℝ) ^ 2 := by
    simp_rw [mul_sub, ← sq, mul_comm _ (n : ℝ), Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h4 : 6 * ∑ i : Fin n, (i : ℝ) * ((n : ℝ) - (i : ℝ)) =
      3 * (n : ℝ) * (2 * ∑ i : Fin n, (i : ℝ)) - 6 * ∑ i : Fin n, (i : ℝ) ^ 2 := by rw [h1]; ring
  rw [h4, two_mul_sum_fin_val_eq, six_mul_sum_fin_val_sq_eq]; ring

private lemma avg_norm_sub_mean_sq_le {n : ℕ} (hn : 0 < n) (v : Fin n → E) :
    (n : ℝ)⁻¹ * ∑ k : Fin n, ‖v k - (n : ℝ)⁻¹ • ∑ m : Fin n, v m‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ k : Fin n, ‖v k‖ ^ 2 := by
  set vBar : E := (n : ℝ)⁻¹ • ∑ m : Fin n, v m
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_v : ∑ k : Fin n, v k = (n : ℝ) • vBar := by
    dsimp only [vBar]; rw [smul_smul, mul_inv_cancel₀ hn0, one_smul]
  have hsum_inner : ∑ k : Fin n, ⟪v k, vBar⟫ = (n : ℝ) * ‖vBar‖ ^ 2 := by
    rw [← sum_inner, hsum_v, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hsum_sq :
      ∑ k : Fin n, ‖v k - vBar‖ ^ 2 = ∑ k : Fin n, ‖v k‖ ^ 2 - (n : ℝ) * ‖vBar‖ ^ 2 := by
    simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum_inner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  rw [hsum_sq, mul_sub]
  linarith [show 0 ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ‖vBar‖ ^ 2) by positivity]

private lemma integral_finset_sum_uniform {ι : Type*} {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (s : Finset ι) (f : ι → Equiv.Perm (Fin n) → ℝ) :
    ∫ π : Equiv.Perm (Fin n), ∑ i ∈ s, f i π ∂Equiv.Perm.uniformMeasure (Fin n) =
      ∑ i ∈ s, ∫ π : Equiv.Perm (Fin n), f i π ∂Equiv.Perm.uniformMeasure (Fin n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _), ih]

private lemma three_mul_sq_step_le_one_of_le_div_sqrt_three {n : ℕ} (hn : 0 < n) {L_max η : ℝ}
    (hL : 0 ≤ L_max) (hη0 : 0 ≤ η) (hη : η ≤ 1 / (Real.sqrt 3 * (n : ℝ) * L_max)) :
    3 * η ^ 2 * (n : ℝ) ^ 2 * L_max ^ 2 ≤ 1 := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · norm_num
  · have hden : 0 < Real.sqrt 3 * (n : ℝ) * L_max :=
      mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Nat.cast_pos.mpr hn)) hL_pos
    have hprod : η * (Real.sqrt 3 * (n : ℝ) * L_max) ≤ 1 := (le_div_iff₀ hden).mp hη
    have hsq : (η * (Real.sqrt 3 * (n : ℝ) * L_max)) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hη0 hden.le]
    have hsq_eq : (η * (Real.sqrt 3 * (n : ℝ) * L_max)) ^ 2 =
        3 * η ^ 2 * (n : ℝ) ^ 2 * L_max ^ 2 := by
      calc (η * (Real.sqrt 3 * (n : ℝ) * L_max)) ^ 2
          = (Real.sqrt 3) ^ 2 * η ^ 2 * (n : ℝ) ^ 2 * L_max ^ 2 := by ring
        _ = 3 * η ^ 2 * (n : ℝ) ^ 2 * L_max ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
    linarith

private lemma norm_rrInnerStep_sub_sq_le
    {n : ℕ} (hn : 0 < n) {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    {η : ℝ} (hη0 : 0 ≤ η) (x : E) (i : Fin n) (π : Equiv.Perm (Fin n)) :
    ‖rrInnerStep g η π x i - x‖ ^ 2 ≤
      3 * η ^ 2 * (componentLipMax hn L_i) ^ 2 *
          (∑ j : Fin n, ‖rrInnerStep g η π x j - x‖ ^ 2) * (i : ℝ) +
        3 * η ^ 2 *
          ‖Equiv.Perm.prefixSampleMean (fun k ↦ g k x) i.isLt.le π -
            TauCeti.finiteSumGrad g x‖ ^ 2 * (i : ℝ) ^ 2 +
        3 * η ^ 2 * ‖TauCeti.finiteSumGrad g x‖ ^ 2 * (i : ℝ) ^ 2 := by
  set L_max := componentLipMax hn L_i
  set gBar : E := TauCeti.finiteSumGrad g x
  set S : ℝ := ∑ j : Fin n, ‖rrInnerStep g η π x j - x‖ ^ 2
  rcases Nat.eq_zero_or_pos i.val with hi0 | hi1
  · obtain rfl : i = ⟨0, hn⟩ := Fin.ext hi0; simp
  · have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi1.ne'
    let idx : Fin i.val → Fin n := fun j ↦ ⟨j, Nat.lt_trans j.isLt i.isLt⟩
    have hnorm : ‖rrInnerStep g η π x i - x‖ ^ 2 =
        η ^ 2 * ‖∑ j : Fin i.val, g (π (idx j)) (rrInnerStep g η π x j)‖ ^ 2 := by
      rw [rrInnerStep_sub_eq_neg_smul_sum g η π x i.isLt.le, norm_neg, norm_smul,
        Real.norm_of_nonneg hη0, mul_pow]
    let u : E := ∑ j : Fin i.val, (g (π (idx j)) (rrInnerStep g η π x j) - g (π (idx j)) x)
    let v : E := ∑ j : Fin i.val, (g (π (idx j)) x - gBar)
    let w : E := ∑ _j : Fin i.val, gBar
    have hsplit : ∑ j : Fin i.val, g (π (idx j)) (rrInnerStep g η π x j) = u + v + w := by
      dsimp only [u, v, w]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by abel
    have hu_bound : ‖u‖ ^ 2 ≤ (i : ℝ) * (L_max ^ 2 * S) := by
      refine (norm_sum_sq_le_card_mul _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      have hterm : ∑ j : Fin i.val, ‖g (π (idx j)) (rrInnerStep g η π x j) - g (π (idx j)) x‖ ^ 2 ≤
          ∑ j : Fin i.val, L_max ^ 2 * ‖rrInnerStep g η π x j - x‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hlip := ((hsmooth_i (π (idx j))).lipschitz (rrInnerStep g η π x j) x).trans
          (mul_le_mul_of_nonneg_right (le_componentLipMax hn L_i (π (idx j))) (norm_nonneg _))
        exact (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans_eq (by ring)
      refine hterm.trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_fin_le_sum_fin_of_le_of_nonneg i.isLt.le
        (fun m ↦ ‖rrInnerStep g η π x m - x‖ ^ 2) (fun _ ↦ sq_nonneg _)) (sq_nonneg _)
    have hv_norm : ‖v‖ ^ 2 = (i : ℝ) ^ 2 *
        ‖Equiv.Perm.prefixSampleMean (fun k ↦ g k x) i.isLt.le π - gBar‖ ^ 2 := by
      have hv_eq : v = (i : ℝ) •
          (Equiv.Perm.prefixSampleMean (fun k ↦ g k x) i.isLt.le π - gBar) := by
        dsimp only [v]
        rw [Equiv.Perm.prefixSampleMean_def, smul_sub, smul_smul, mul_inv_cancel₀ hi_ne, one_smul,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [hv_eq, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_pow]
    have hw_norm : ‖w‖ ^ 2 = (i : ℝ) ^ 2 * ‖gBar‖ ^ 2 := by
      have hw_eq : w = (i : ℝ) • gBar := by
        dsimp only [w]; rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [hw_eq, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_pow]
    have hsum_uvw := norm_add_three_sq_le u v w
    rw [hnorm, hsplit]
    calc η ^ 2 * ‖u + v + w‖ ^ 2
        ≤ η ^ 2 * (3 * (i : ℝ) * (L_max ^ 2 * S) + 3 * (i : ℝ) ^ 2 *
              ‖Equiv.Perm.prefixSampleMean (fun k ↦ g k x) i.isLt.le π - gBar‖ ^ 2 +
            3 * (i : ℝ) ^ 2 * ‖gBar‖ ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg η)
      _ = _ := by ring

private lemma integral_norm_rrInnerStep_sub_sq_le
    {n : ℕ} (hn2 : 2 ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    {η : ℝ} (hη0 : 0 ≤ η) (x : E) (i : Fin n) :
    have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) hn2
    ∫ π, ‖rrInnerStep g η π x i - x‖ ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      (3 * η ^ 2 * (componentLipMax hn L_i) ^ 2 *
          ∫ π, (∑ j : Fin n, ‖rrInnerStep g η π x j - x‖ ^ 2)
            ∂Equiv.Perm.uniformMeasure (Fin n)) * (i : ℝ) +
        (3 * η ^ 2 * ((n : ℝ)⁻¹ * ∑ k : Fin n, ‖g k x‖ ^ 2) / ((n : ℝ) - 1)) *
          ((i : ℝ) * ((n : ℝ) - (i : ℝ))) +
        (3 * η ^ 2 * ‖TauCeti.finiteSumGrad g x‖ ^ 2) * (i : ℝ) ^ 2 := by
  intro hn
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  set gBar : E := TauCeti.finiteSumGrad g x
  set G : ℝ := (n : ℝ)⁻¹ * ∑ k : Fin n, ‖g k x‖ ^ 2
  rcases Nat.eq_zero_or_pos i.val with hi0 | hi1
  · obtain rfl : i = ⟨0, hn⟩ := Fin.ext hi0; simp
  · have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi1.ne'
    have hmono := integral_mono (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _) (norm_rrInnerStep_sub_sq_le hn hsmooth_i hη0 x i)
    rw [integral_add (Equiv.Perm.integrable_uniformMeasure _)
          (Equiv.Perm.integrable_uniformMeasure _),
      integral_add (Equiv.Perm.integrable_uniformMeasure _)
          (Equiv.Perm.integrable_uniformMeasure _),
      integral_mul_const, integral_const_mul, integral_mul_const, integral_const_mul,
      integral_const, probReal_univ, one_smul] at hmono
    have hv := prefixSampleMean_norm_sub_sq_integral_eq n i.val (fun k ↦ g k x) hi1 i.isLt.le
    dsimp only at hv
    have hvar_le :
        ∫ π, ‖Equiv.Perm.prefixSampleMean (fun k ↦ g k x) i.isLt.le π - gBar‖ ^ 2 ∂μ ≤
          ((n - i : ℝ) / ((i : ℝ) * (n - 1 : ℝ))) * G := by
      rw [show gBar = (n : ℝ)⁻¹ • ∑ k : Fin n, g k x from TauCeti.finiteSumGrad_def g x, hv]
      exact mul_le_mul_of_nonneg_left (avg_norm_sub_mean_sq_le hn (fun k ↦ g k x))
        (div_nonneg (sub_nonneg.mpr (by exact_mod_cast i.isLt.le))
          (mul_nonneg (Nat.cast_nonneg _) hnm1_pos.le))
    have hmid := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvar_le (by positivity : 0 ≤ 3 * η ^ 2)) (sq_nonneg (i : ℝ))
    have hsimp : 3 * η ^ 2 * (((n - i : ℝ) / ((i : ℝ) * (n - 1 : ℝ))) * G) * (i : ℝ) ^ 2 =
        (3 * η ^ 2 * G / ((n : ℝ) - 1)) * ((i : ℝ) * ((n : ℝ) - (i : ℝ))) := by
      field_simp [hi_ne, hnm1_pos.ne']
    linarith

private lemma integral_rrRun_step_le
    {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (g : Fin n → E → E) (η : ℝ) (x₀ : E) (t : ℕ) (a b c : ℝ) (u v : E → ℝ)
    (hpt : ∀ x : E,
      ∫ π, (∑ i : Fin n, ‖rrInnerStep g η π x i - x‖ ^ 2) ∂Equiv.Perm.uniformMeasure (Fin n) ≤
        a * u x + b * v x + c) :
    ∫ ω : Fin (t + 1) → Equiv.Perm (Fin n),
        (∑ i : Fin n,
          ‖rrInnerStep g η (ω (Fin.last t)) (rrRun g η x₀ t (Fin.init ω)) i -
            rrRun g η x₀ t (Fin.init ω)‖ ^ 2)
        ∂rrProductMeasure (t + 1) n ≤
      a * ∫ ω' : Fin t → Equiv.Perm (Fin n), u (rrRun g η x₀ t ω') ∂rrProductMeasure t n +
        b * ∫ ω' : Fin t → Equiv.Perm (Fin n), v (rrRun g η x₀ t ω') ∂rrProductMeasure t n +
        c := by
  let Ψ : E → Equiv.Perm (Fin n) → ℝ :=
    fun x π ↦ ∑ i : Fin n, ‖rrInnerStep g η π x i - x‖ ^ 2
  rw [integral_rrProductMeasure_last t n g η x₀ Ψ]
  refine (integral_mono (integrable_rrProductMeasure t n _) (integrable_rrProductMeasure t n _)
    fun ω' ↦ hpt (rrRun g η x₀ t ω')).trans_eq ?_
  rw [integral_add (integrable_rrProductMeasure t n _) (integrable_rrProductMeasure t n _),
    integral_add (integrable_rrProductMeasure t n _) (integrable_rrProductMeasure t n _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]

end Helpers

/-! ### Single-Epoch Expected Drift Bounds -/

section SingleEpochRRDrift

/-- General expected inner-epoch drift bound for Random Reshuffling: for a uniform random
permutation $\pi \in \mathrm{Perm}(\mathrm{Fin}\, n)$ and step size $\eta \ge 0$ satisfying
$3 \eta^2 n^2 L_{\max}^2 \le 1$,
$$\mathbb{E}\Bigl[\sum_{i=0}^{n-1} \|x_i - x_0\|^2\Bigr]
  \le 2 \eta^2 n^2 \Bigl(\frac{1}{n}\sum_{i=0}^{n-1}\|g_i(x_0)\|^2\Bigr)
    + 2 \eta^2 n^3 \|\nabla F(x_0)\|^2.$$ -/
theorem integral_sum_norm_rrInnerStep_sub_sq_le
    {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    {η : ℝ} (hη0 : 0 ≤ η)
    (hη : 3 * η ^ 2 * (n : ℝ) ^ 2 * (componentLipMax hn L_i) ^ 2 ≤ 1)
    (x : E) :
    ∫ π, (∑ i : Fin n, ‖rrInnerStep g η π x i - x‖ ^ 2) ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      2 * η ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2) +
        2 * η ^ 2 * (n : ℝ) ^ 3 * ‖TauCeti.finiteSumGrad g x‖ ^ 2 := by
  by_cases hn1 : n = 1
  · subst hn1
    have hlhs : ∫ π, (∑ i : Fin 1, ‖rrInnerStep g η π x i - x‖ ^ 2)
        ∂Equiv.Perm.uniformMeasure (Fin 1) = 0 := by simp
    rw [hlhs]; positivity
  · have hn2 : 2 ≤ n := by omega
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    let μ := Equiv.Perm.uniformMeasure (Fin n)
    set L_max := componentLipMax hn L_i
    set gBar : E := TauCeti.finiteSumGrad g x
    set ES : ℝ := ∫ π, (∑ j : Fin n, ‖rrInnerStep g η π x j - x‖ ^ 2) ∂μ
    set G : ℝ := (n : ℝ)⁻¹ * ∑ k : Fin n, ‖g k x‖ ^ 2
    have hES0 : 0 ≤ ES := integral_nonneg fun π ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hG0 : 0 ≤ G :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hES_eq : ES = ∑ i : Fin n, ∫ π, ‖rrInnerStep g η π x i - x‖ ^ 2 ∂μ :=
      integral_finset_sum_uniform (Finset.univ : Finset (Fin n))
        fun i π ↦ ‖rrInnerStep g η π x i - x‖ ^ 2
    have h1 : ES ≤ ∑ i : Fin n, ((3 * η ^ 2 * L_max ^ 2 * ES) * (i : ℝ) +
          (3 * η ^ 2 * G / ((n : ℝ) - 1)) * ((i : ℝ) * ((n : ℝ) - (i : ℝ))) +
          (3 * η ^ 2 * ‖gBar‖ ^ 2) * (i : ℝ) ^ 2) :=
      hES_eq.le.trans (Finset.sum_le_sum fun i _ ↦
        integral_norm_rrInnerStep_sub_sq_le hn2 hsmooth_i hη0 x i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum] at h1
    have ht1 : ((3 / 2) * η ^ 2 * L_max ^ 2 * ES) * (2 * ∑ i : Fin n, (i : ℝ)) ≤
        (3 / 2) * η ^ 2 * (n : ℝ) ^ 2 * L_max ^ 2 * ES :=
      (mul_le_mul_of_nonneg_left (two_mul_sum_fin_val_le n) (by positivity)).trans_eq (by ring)
    have ht2 : (3 * η ^ 2 * G / ((n : ℝ) - 1)) * ∑ i : Fin n, (i : ℝ) * ((n : ℝ) - (i : ℝ)) ≤
        η ^ 2 * (n : ℝ) ^ 2 * G := by
      have hsum : ∑ i : Fin n, (i : ℝ) * ((n : ℝ) - (i : ℝ)) =
          (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6 := by linarith [six_mul_sum_fin_val_mul_sub_eq n]
      have hsimpl : (3 * η ^ 2 * G / ((n : ℝ) - 1)) * ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6) =
          η ^ 2 * G * ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
        rw [show (n : ℝ) ^ 2 - 1 = ((n : ℝ) - 1) * ((n : ℝ) + 1) by ring]
        field_simp [hnm1_pos.ne']; ring
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hquad : (n : ℝ) * ((n : ℝ) + 1) / 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      rw [hsum, hsimpl]
      exact (mul_le_mul_of_nonneg_left hquad (by positivity)).trans_eq (by ring)
    have ht3 : (η ^ 2 * ‖gBar‖ ^ 2) * (3 * ∑ i : Fin n, (i : ℝ) ^ 2) ≤
        η ^ 2 * (n : ℝ) ^ 3 * ‖gBar‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (three_mul_sum_fin_val_sq_le n) (by positivity)).trans_eq (by ring)
    have hhalf : 2 * ((3 / 2) * η ^ 2 * (n : ℝ) ^ 2 * L_max ^ 2 * ES) ≤ ES :=
      (mul_le_mul_of_nonneg_right hη hES0).trans_eq' (by ring) |>.trans_eq (one_mul ES)
    linarith

/-- Corollary of `integral_sum_norm_rrInnerStep_sub_sq_le` under
$\eta \le (\sqrt{3}\, n L_{\max})^{-1}$. -/
theorem integral_sum_norm_rrInnerStep_sub_sq_le_of_le_div
    {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / (Real.sqrt 3 * (n : ℝ) * componentLipMax hn L_i))
    (x : E) :
    ∫ π, (∑ i : Fin n, ‖rrInnerStep g η π x i - x‖ ^ 2) ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      2 * η ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2) +
        2 * η ^ 2 * (n : ℝ) ^ 3 * ‖TauCeti.finiteSumGrad g x‖ ^ 2 :=
  integral_sum_norm_rrInnerStep_sub_sq_le hn hsmooth_i hη0
    (three_mul_sq_step_le_one_of_le_div_sqrt_three hn
      (componentLipMax_nonneg hn fun i ↦ (hsmooth_i i).nonneg) hη0 hη) x

/-- Expected single-epoch inner drift under noisy strong growth:
$$\mathbb{E}\Bigl[\sum_{i=0}^{n-1}\|x_i - x_0\|^2\Bigr]
  \le 2 \eta^2 n^2 (\rho + n)\|\nabla F(x_0)\|^2 + 2 \eta^2 n^2 \sigma^2.$$ -/
theorem integral_sum_norm_rrInnerStep_sub_sq_le_of_noisyStrongGrowth
    {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L_i : Fin n → ℝ} {ρ σ : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hsgc : Optimization.HasNoisyStrongGrowth ρ σ g)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hη : 3 * η ^ 2 * (n : ℝ) ^ 2 * (componentLipMax hn L_i) ^ 2 ≤ 1)
    (x : E) :
    ∫ π, (∑ i : Fin n, ‖rrInnerStep g η π x i - x‖ ^ 2) ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      2 * η ^ 2 * (n : ℝ) ^ 2 * (ρ + (n : ℝ)) * ‖TauCeti.finiteSumGrad g x‖ ^ 2 +
        2 * η ^ 2 * (n : ℝ) ^ 2 * σ ^ 2 := by
  have hbase := integral_sum_norm_rrInnerStep_sub_sq_le hn hsmooth_i hη0 hη x
  have hbound :=
    mul_le_mul_of_nonneg_left (hsgc.bound x) (by positivity : 0 ≤ 2 * η ^ 2 * (n : ℝ) ^ 2)
  linarith [show 2 * η ^ 2 * (n : ℝ) ^ 2 * (ρ * ‖TauCeti.finiteSumGrad g x‖ ^ 2 + σ ^ 2) +
      2 * η ^ 2 * (n : ℝ) ^ 3 * ‖TauCeti.finiteSumGrad g x‖ ^ 2 =
    2 * η ^ 2 * (n : ℝ) ^ 2 * (ρ + (n : ℝ)) * ‖TauCeti.finiteSumGrad g x‖ ^ 2 +
      2 * η ^ 2 * (n : ℝ) ^ 2 * σ ^ 2 by ring]

/-- Corollary of `integral_sum_norm_rrInnerStep_sub_sq_le_of_noisyStrongGrowth` under
$\eta \le (\sqrt{3}\, n L_{\max})^{-1}$. -/
theorem integral_sum_norm_rrInnerStep_sub_sq_le_of_noisyStrongGrowth_of_le_div
    {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L_i : Fin n → ℝ} {ρ σ : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hsgc : Optimization.HasNoisyStrongGrowth ρ σ g)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / (Real.sqrt 3 * (n : ℝ) * componentLipMax hn L_i))
    (x : E) :
    ∫ π, (∑ i : Fin n, ‖rrInnerStep g η π x i - x‖ ^ 2) ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      2 * η ^ 2 * (n : ℝ) ^ 2 * (ρ + (n : ℝ)) * ‖TauCeti.finiteSumGrad g x‖ ^ 2 +
        2 * η ^ 2 * (n : ℝ) ^ 2 * σ ^ 2 :=
  integral_sum_norm_rrInnerStep_sub_sq_le_of_noisyStrongGrowth hn hsmooth_i hsgc hη0
    (three_mul_sq_step_le_one_of_le_div_sqrt_three hn
      (componentLipMax_nonneg hn fun i ↦ (hsmooth_i i).nonneg) hη0 hη) x

/-- Expected single-epoch inner drift under noisy weak growth:
$$\mathbb{E}\Bigl[\sum_{i=0}^{n-1}\|x_i - x_0\|^2\Bigr]
  \le 4 \eta^2 n^2 \alpha L (F(x_0) - f_\star)
    + 2 \eta^2 n^3 \|\nabla F(x_0)\|^2 + 2 \eta^2 n^2 \sigma^2.$$ -/
theorem integral_sum_norm_rrInnerStep_sub_sq_le_of_noisyWeakGrowth
    {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L_i : Fin n → ℝ} {α L fStar σ : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hwgc : Optimization.HasNoisyWeakGrowth α L fStar σ f g)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hη : 3 * η ^ 2 * (n : ℝ) ^ 2 * (componentLipMax hn L_i) ^ 2 ≤ 1)
    (x : E) :
    ∫ π, (∑ i : Fin n, ‖rrInnerStep g η π x i - x‖ ^ 2) ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      4 * η ^ 2 * (n : ℝ) ^ 2 * α * L * (TauCeti.finiteSumObj f x - fStar) +
        2 * η ^ 2 * (n : ℝ) ^ 3 * ‖TauCeti.finiteSumGrad g x‖ ^ 2 +
        2 * η ^ 2 * (n : ℝ) ^ 2 * σ ^ 2 := by
  have hbase := integral_sum_norm_rrInnerStep_sub_sq_le hn hsmooth_i hη0 hη x
  have hbound :=
    mul_le_mul_of_nonneg_left (hwgc.bound x) (by positivity : 0 ≤ 2 * η ^ 2 * (n : ℝ) ^ 2)
  linarith [show 2 * η ^ 2 * (n : ℝ) ^ 2 *
      (2 * α * L * (TauCeti.finiteSumObj f x - fStar) + σ ^ 2) +
      2 * η ^ 2 * (n : ℝ) ^ 3 * ‖TauCeti.finiteSumGrad g x‖ ^ 2 =
    4 * η ^ 2 * (n : ℝ) ^ 2 * α * L * (TauCeti.finiteSumObj f x - fStar) +
      2 * η ^ 2 * (n : ℝ) ^ 3 * ‖TauCeti.finiteSumGrad g x‖ ^ 2 +
      2 * η ^ 2 * (n : ℝ) ^ 2 * σ ^ 2 by ring]

/-- Corollary of `integral_sum_norm_rrInnerStep_sub_sq_le_of_noisyWeakGrowth` under
$\eta \le (\sqrt{3}\, n L_{\max})^{-1}$. -/
theorem integral_sum_norm_rrInnerStep_sub_sq_le_of_noisyWeakGrowth_of_le_div
    {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L_i : Fin n → ℝ} {α L fStar σ : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hwgc : Optimization.HasNoisyWeakGrowth α L fStar σ f g)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / (Real.sqrt 3 * (n : ℝ) * componentLipMax hn L_i))
    (x : E) :
    ∫ π, (∑ i : Fin n, ‖rrInnerStep g η π x i - x‖ ^ 2) ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      4 * η ^ 2 * (n : ℝ) ^ 2 * α * L * (TauCeti.finiteSumObj f x - fStar) +
        2 * η ^ 2 * (n : ℝ) ^ 3 * ‖TauCeti.finiteSumGrad g x‖ ^ 2 +
        2 * η ^ 2 * (n : ℝ) ^ 2 * σ ^ 2 :=
  integral_sum_norm_rrInnerStep_sub_sq_le_of_noisyWeakGrowth hn hsmooth_i hwgc hη0
    (three_mul_sq_step_le_one_of_le_div_sqrt_three hn
      (componentLipMax_nonneg hn fun i ↦ (hsmooth_i i).nonneg) hη0 hη) x

end SingleEpochRRDrift

/-! ### Multi-Epoch Trajectory Total-Expectation Drift Bounds -/

section MultiEpochRRDrift

/-- Multi-epoch total-expectation inner drift under noisy strong growth over
`rrProductMeasure (t + 1) n`:
$$\mathbb{E}\Bigl[\sum_{i=0}^{n-1}\|x_i^t - x_0^t\|^2\Bigr]
  \le 2 n^2 \eta^2 (\rho + n)\mathbb{E}\bigl[\|\nabla F(x_0^t)\|^2\bigr]
    + 2 \eta^2 n^2 \sigma^2.$$ -/
theorem integral_sum_norm_rrInnerStep_rrRun_sub_sq_le_of_noisyStrongGrowth
    {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L_i : Fin n → ℝ} {ρ σ : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hsgc : Optimization.HasNoisyStrongGrowth ρ σ g)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hη : 3 * η ^ 2 * (n : ℝ) ^ 2 * (componentLipMax hn L_i) ^ 2 ≤ 1)
    (x₀ : E) (t : ℕ) :
    ∫ ω : Fin (t + 1) → Equiv.Perm (Fin n),
        (∑ i : Fin n,
          ‖rrInnerStep g η (ω (Fin.last t)) (rrRun g η x₀ t (Fin.init ω)) i -
            rrRun g η x₀ t (Fin.init ω)‖ ^ 2)
        ∂rrProductMeasure (t + 1) n ≤
      2 * (n : ℝ) ^ 2 * η ^ 2 * (ρ + (n : ℝ)) *
          ∫ ω' : Fin t → Equiv.Perm (Fin n),
            ‖TauCeti.finiteSumGrad g (rrRun g η x₀ t ω')‖ ^ 2 ∂rrProductMeasure t n +
        2 * η ^ 2 * (n : ℝ) ^ 2 * σ ^ 2 := by
  have h := integral_rrRun_step_le g η x₀ t
    0 (2 * (n : ℝ) ^ 2 * η ^ 2 * (ρ + (n : ℝ))) (2 * η ^ 2 * (n : ℝ) ^ 2 * σ ^ 2)
    (fun _ ↦ 0) (fun x ↦ ‖TauCeti.finiteSumGrad g x‖ ^ 2) fun x ↦ by
      have h1 := integral_sum_norm_rrInnerStep_sub_sq_le_of_noisyStrongGrowth
        hn hsmooth_i hsgc hη0 hη x
      linarith [show 2 * (n : ℝ) ^ 2 * η ^ 2 * (ρ + (n : ℝ)) =
        2 * η ^ 2 * (n : ℝ) ^ 2 * (ρ + (n : ℝ)) by ring]
  simpa using h

/-- Corollary of `integral_sum_norm_rrInnerStep_rrRun_sub_sq_le_of_noisyStrongGrowth` under
$\eta \le (\sqrt{3}\, n L_{\max})^{-1}$. -/
theorem integral_sum_norm_rrInnerStep_rrRun_sub_sq_le_of_noisyStrongGrowth_of_le_div
    {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L_i : Fin n → ℝ} {ρ σ : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hsgc : Optimization.HasNoisyStrongGrowth ρ σ g)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / (Real.sqrt 3 * (n : ℝ) * componentLipMax hn L_i))
    (x₀ : E) (t : ℕ) :
    ∫ ω : Fin (t + 1) → Equiv.Perm (Fin n),
        (∑ i : Fin n,
          ‖rrInnerStep g η (ω (Fin.last t)) (rrRun g η x₀ t (Fin.init ω)) i -
            rrRun g η x₀ t (Fin.init ω)‖ ^ 2)
        ∂rrProductMeasure (t + 1) n ≤
      2 * (n : ℝ) ^ 2 * η ^ 2 * (ρ + (n : ℝ)) *
          ∫ ω' : Fin t → Equiv.Perm (Fin n),
            ‖TauCeti.finiteSumGrad g (rrRun g η x₀ t ω')‖ ^ 2 ∂rrProductMeasure t n +
        2 * η ^ 2 * (n : ℝ) ^ 2 * σ ^ 2 :=
  integral_sum_norm_rrInnerStep_rrRun_sub_sq_le_of_noisyStrongGrowth hn hsmooth_i hsgc hη0
    (three_mul_sq_step_le_one_of_le_div_sqrt_three hn
      (componentLipMax_nonneg hn fun i ↦ (hsmooth_i i).nonneg) hη0 hη) x₀ t

/-- Multi-epoch total-expectation inner drift under noisy weak growth over
`rrProductMeasure (t + 1) n`:
$$\mathbb{E}\Bigl[\sum_{i=0}^{n-1}\|x_i^t - x_0^t\|^2\Bigr]
  \le 4 \eta^2 n^2 \alpha L \mathbb{E}[F(x_0^t) - f_\star]
    + 2 \eta^2 n^3 \mathbb{E}\bigl[\|\nabla F(x_0^t)\|^2\bigr]
    + 2 \eta^2 n^2 \sigma^2.$$ -/
theorem integral_sum_norm_rrInnerStep_rrRun_sub_sq_le_of_noisyWeakGrowth
    {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L_i : Fin n → ℝ} {α L fStar σ : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hwgc : Optimization.HasNoisyWeakGrowth α L fStar σ f g)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hη : 3 * η ^ 2 * (n : ℝ) ^ 2 * (componentLipMax hn L_i) ^ 2 ≤ 1)
    (x₀ : E) (t : ℕ) :
    ∫ ω : Fin (t + 1) → Equiv.Perm (Fin n),
        (∑ i : Fin n,
          ‖rrInnerStep g η (ω (Fin.last t)) (rrRun g η x₀ t (Fin.init ω)) i -
            rrRun g η x₀ t (Fin.init ω)‖ ^ 2)
        ∂rrProductMeasure (t + 1) n ≤
      4 * η ^ 2 * (n : ℝ) ^ 2 * α * L *
          ∫ ω' : Fin t → Equiv.Perm (Fin n),
            (TauCeti.finiteSumObj f (rrRun g η x₀ t ω') - fStar) ∂rrProductMeasure t n +
        2 * η ^ 2 * (n : ℝ) ^ 3 *
          ∫ ω' : Fin t → Equiv.Perm (Fin n),
            ‖TauCeti.finiteSumGrad g (rrRun g η x₀ t ω')‖ ^ 2 ∂rrProductMeasure t n +
        2 * η ^ 2 * (n : ℝ) ^ 2 * σ ^ 2 :=
  integral_rrRun_step_le g η x₀ t
    (4 * η ^ 2 * (n : ℝ) ^ 2 * α * L) (2 * η ^ 2 * (n : ℝ) ^ 3) (2 * η ^ 2 * (n : ℝ) ^ 2 * σ ^ 2)
    (fun x ↦ TauCeti.finiteSumObj f x - fStar) (fun x ↦ ‖TauCeti.finiteSumGrad g x‖ ^ 2)
    fun x ↦ integral_sum_norm_rrInnerStep_sub_sq_le_of_noisyWeakGrowth hn hsmooth_i hwgc hη0 hη x

/-- Corollary of `integral_sum_norm_rrInnerStep_rrRun_sub_sq_le_of_noisyWeakGrowth` under
$\eta \le (\sqrt{3}\, n L_{\max})^{-1}$. -/
theorem integral_sum_norm_rrInnerStep_rrRun_sub_sq_le_of_noisyWeakGrowth_of_le_div
    {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L_i : Fin n → ℝ} {α L fStar σ : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hwgc : Optimization.HasNoisyWeakGrowth α L fStar σ f g)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / (Real.sqrt 3 * (n : ℝ) * componentLipMax hn L_i))
    (x₀ : E) (t : ℕ) :
    ∫ ω : Fin (t + 1) → Equiv.Perm (Fin n),
        (∑ i : Fin n,
          ‖rrInnerStep g η (ω (Fin.last t)) (rrRun g η x₀ t (Fin.init ω)) i -
            rrRun g η x₀ t (Fin.init ω)‖ ^ 2)
        ∂rrProductMeasure (t + 1) n ≤
      4 * η ^ 2 * (n : ℝ) ^ 2 * α * L *
          ∫ ω' : Fin t → Equiv.Perm (Fin n),
            (TauCeti.finiteSumObj f (rrRun g η x₀ t ω') - fStar) ∂rrProductMeasure t n +
        2 * η ^ 2 * (n : ℝ) ^ 3 *
          ∫ ω' : Fin t → Equiv.Perm (Fin n),
            ‖TauCeti.finiteSumGrad g (rrRun g η x₀ t ω')‖ ^ 2 ∂rrProductMeasure t n +
        2 * η ^ 2 * (n : ℝ) ^ 2 * σ ^ 2 :=
  integral_sum_norm_rrInnerStep_rrRun_sub_sq_le_of_noisyWeakGrowth hn hsmooth_i hwgc hη0
    (three_mul_sq_step_le_one_of_le_div_sqrt_three hn
      (componentLipMax_nonneg hn fun i ↦ (hsmooth_i i).nonneg) hη0 hη) x₀ t

end MultiEpochRRDrift

end Papers.arxiv_2304_00459

end
