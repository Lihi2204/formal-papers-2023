module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ole Christensen, Marzieh Hasannasab,
   Friedrich Philipp, Diana Stoeva, "The mystery of Carleson frames", arXiv:2312.11978,
   https://arxiv.org/abs/2312.11978, DOI: https://doi.org/10.1016/j.acha.2024.101659. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_11978/README.md.
-/

public import Papers.arxiv_2312_11978.CarlesonSeq
public import Papers.arxiv_2312_11978.SeedOperator

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Carleson Frames and Subsampled Orbits

Formalization of Theorem `19408bf`, Theorem `19408b`, and Example 1 from Sections 1–2 of
Christensen, Hasannasab, Philipp, and Stoeva, *The mystery of Carleson frames*
(`arXiv:2312.11978`):

* **Theorem `19408bf`** (`main.tex:688-695`):
  `theorem_19408bf`, establishing that `{T^k φ}_{k=0}^∞` is a Hilbert frame for `H` whenever
  `Λ` satisfies `carlesonCondition Λ` and `0 < C₁ ≤ ‖m k‖ ≤ C₂`.
* **Theorem `19408b`** (`main.tex:750-766`):
  `carlesonCondition_pow`, `theorem_19408b_i`, `theorem_19408b_ii`, `theorem_19408b_iii`, and
  the bundled `theorem_19408b`, deriving `carlesonCondition (fun k ↦ Λ k ^ (N : ℕ))` for all
  `N : ℕ+` from `Λ k ∈ Metric.ball (0 : ℂ) 1`, `StrictMono (fun k ↦ ‖Λ k‖)`, and
  `carlesonCondition (fun k ↦ (‖Λ k‖ : ℂ))` and proving that subsampled and shifted orbits form
  Hilbert frames.
* **Example 1** (`main.tex:835`): `example_one_geometricSeq`, `example_one_carlesonFrame_of_gt_one`,
  and `example_one_carlesonFrame` on `lp (fun _ : ℕ+ ↦ ℂ) 2`.

All declarations live in `Papers.arxiv_2312_11978` and use only standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2312_11978

open Filter Metric Set Topology
open scoped ENNReal InnerProductSpace lp

/-! ### 1. Theorem 19408bf: Carleson Frames -/

section Theorem19408bf

/-- **Theorem 19408bf** (`main.tex:688-695`): if
`Λ : ℕ+ → ℂ` satisfies `carlesonCondition Λ`, `e : HilbertBasis ℕ+ ℂ H`, `T (e k) = Λ k • e k`,
and `0 < C₁ ≤ ‖m k‖ ≤ C₂` for all `k : ℕ+`, then `{T^k φ}_{k=0}^∞` is a Hilbert frame for `H`,
where `φ := carlesonSeedVector e Λ m`. -/
theorem theorem_19408bf
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ m : ℕ+ → ℂ} (hΛ : carlesonCondition Λ)
    {T : H →L[ℂ] H} (hT : ∀ k : ℕ+, T (e k) = Λ k • e k)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂) :
    ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
      (fun k : ℕ ↦ (T ^ k) (carlesonSeedVector e Λ m)) A B := by
  have hsep : Complex.IsUniformlySeparatedSeq Λ :=
    carlesonCondition_iff_isUniformlySeparatedSeq.mp hΛ
  let M : H ≃L[ℂ] H := diagMultiplierCLE e hC₁ hlo hhi
  have hunit := isHilbertFrame_pow_carlesonSeedVector_unit_of_isUniformlySeparatedSeq e hsep hT
  rw [← InnerProductSpace.exists_isHilbertFrame_map_continuousLinearEquiv_iff M] at hunit
  have heq : (fun k : ℕ ↦ M ((T ^ k) (carlesonSeedVector e Λ (fun _ ↦ 1)))) =
      fun k : ℕ ↦ (T ^ k) (carlesonSeedVector e Λ m) := by
    funext k
    rw [← pow_diagMultiplierCLE_comm_of_basis_eigen e hC₁ hlo hhi hT k,
      diagMultiplierCLE_carlesonSeedVector_unit e hsep hC₁ hlo hhi]
  rwa [heq] at hunit

end Theorem19408bf

/-! ### 2. Theorem 19408b: Power Stability and Subsampled Carleson Frames -/

section Theorem19408b

private lemma tendsto_pnat_add_one :
    Tendsto (fun k : ℕ+ ↦ k + 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ le_trans ha (by
    change (a : ℕ) ≤ ((a + 1 : ℕ+) : ℕ)
    rw [PNat.add_coe, PNat.one_coe]
    omega)⟩

/-- **Power stability of the Carleson condition** (`main.tex:768-791`): if
`Λ k ∈ Metric.ball (0 : ℂ) 1`, `‖Λ k‖` is strictly increasing, and `k ↦ (‖Λ k‖ : ℂ)` satisfies
`carlesonCondition`, then `k ↦ Λ k ^ (N : ℕ)` satisfies `carlesonCondition` for every `N : ℕ+`. -/
theorem carlesonCondition_pow {Λ : ℕ+ → ℂ}
    (hball : ∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1)
    (hmono : StrictMono (fun k : ℕ+ ↦ ‖Λ k‖))
    (habs : carlesonCondition (fun k : ℕ+ ↦ (‖Λ k‖ : ℂ))) (N : ℕ+) :
    carlesonCondition (fun k : ℕ+ ↦ Λ k ^ (N : ℕ)) := by
  let r : ℕ+ → ℝ := fun k ↦ ‖Λ k‖
  have hr_nn : ∀ k : ℕ+, 0 ≤ r k := fun k ↦ norm_nonneg (Λ k)
  have hr_lt : ∀ k : ℕ+, r k < 1 := fun k ↦ mem_ball_zero_iff.mp (hball k)
  obtain ⟨c, hc, hratio⟩ := prop_1406a_ii hr_nn hr_lt hmono habs
  have hN_ne : (N : ℕ) ≠ 0 := N.pos.ne'
  have hpow_ball : ∀ k : ℕ+, Λ k ^ (N : ℕ) ∈ Metric.ball (0 : ℂ) 1 := fun k ↦ by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (hr_nn k) (hr_lt k) hN_ne
  have hpow_mono : StrictMono (fun k : ℕ+ ↦ ‖Λ k ^ (N : ℕ)‖) := fun i j hij ↦ by
    simp only [norm_pow]
    exact pow_lt_pow_left₀ (hmono hij) (hr_nn i) hN_ne
  have hpow_inj : Function.Injective (fun k : ℕ+ ↦ Λ k ^ (N : ℕ)) :=
    fun _ _ h ↦ hpow_mono.injective (congrArg norm h)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt N.pos) with hN1 | hNgt
  · have hpow_eq : (fun k : ℕ+ ↦ Λ k ^ (N : ℕ)) = Λ := by
      funext k; rw [← hN1, pow_one]
    rw [hpow_eq]
    refine prop_1406a_i hball (fun _ _ h ↦ hmono.injective (congrArg norm h)) hc hratio
  · have hr_tendsto : Tendsto r atTop (𝓝 1) := by
      simpa only [r, Complex.norm_of_nonneg (hr_nn _)] using prop_1406a_iii habs
    let S : ℕ+ → ℝ := fun k ↦ ∑ i ∈ Finset.range (N : ℕ), r k ^ i
    have hS_pos : ∀ k : ℕ+, 0 < S k := fun k ↦ by
      have h1 : (1 : ℝ) ≤ S k := by
        calc (1 : ℝ) = r k ^ 0 := (pow_zero _).symm
          _ ≤ ∑ i ∈ Finset.range (N : ℕ), r k ^ i :=
            Finset.single_le_sum (fun i _ ↦ pow_nonneg (hr_nn k) i)
              (Finset.mem_range.mpr N.pos)
      linarith
    have hS_tendsto : Tendsto S atTop (𝓝 ((N : ℕ) : ℝ)) := by
      have hfin : ∀ s : Finset ℕ,
          Tendsto (fun k : ℕ+ ↦ ∑ i ∈ s, r k ^ i) atTop (𝓝 (∑ _i ∈ s, (1 : ℝ))) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simpa only [Finset.sum_insert ha, one_pow] using (hr_tendsto.pow a).add ih
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using
        hfin (Finset.range (N : ℕ))
    have hS_div_tendsto : Tendsto (fun k : ℕ+ ↦ S (k + 1) / S k) atTop (𝓝 1) := by
      have hN_pos : (0 : ℝ) < ((N : ℕ) : ℝ) := Nat.cast_pos.mpr N.pos
      have h1 : Tendsto (fun k : ℕ+ ↦ S (k + 1) / S k) atTop
          (𝓝 (((N : ℕ) : ℝ) / ((N : ℕ) : ℝ))) :=
        (hS_tendsto.comp tendsto_pnat_add_one).div hS_tendsto hN_pos.ne'
      simpa only [div_self hN_pos.ne'] using h1
    let c' : ℝ := (1 + c) / 2
    have hc'_mem : c' ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp only [c']
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have h1_lt : (1 : ℝ) < c' / c := by
      rw [one_lt_div hc.1]
      dsimp only [c']
      linarith [hc.2]
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hS_div_tendsto.eventually (gt_mem_nhds h1_lt))
    have htail : carlesonCondition (fun k : ℕ+ ↦ Λ (k + K₀) ^ (N : ℕ)) := by
      refine prop_1406a_i_of_ball (fun k ↦ hpow_ball (k + K₀)) hc'_mem fun k ↦ ?_
      have hfac : ∀ m : ℕ+, 1 - r m ^ (N : ℕ) = (1 - r m) * S m := fun m ↦ by
        dsimp only [S]
        rw [mul_comm, geom_sum_mul_neg]
      have hle_K₀ : K₀ ≤ k + K₀ := by
        change (K₀ : ℕ) ≤ ((k + K₀ : ℕ+) : ℕ)
        rw [PNat.add_coe]
        omega
      have hS_ratio_le : S (k + K₀ + 1) / S (k + K₀) ≤ c' / c := (hK₀ (k + K₀) hle_K₀).le
      have hS_ratio_nn : 0 ≤ S (k + K₀ + 1) / S (k + K₀) :=
        div_nonneg (hS_pos _).le (hS_pos _).le
      have hstep : (1 - ‖Λ (k + 1 + K₀) ^ (N : ℕ)‖) / (1 - ‖Λ (k + K₀) ^ (N : ℕ)‖) =
          ((1 - r (k + K₀ + 1)) / (1 - r (k + K₀))) * (S (k + K₀ + 1) / S (k + K₀)) := by
        have hidx : k + 1 + K₀ = k + K₀ + 1 := add_right_comm k 1 K₀
        rw [hidx, norm_pow, norm_pow]
        change (1 - r (k + K₀ + 1) ^ (N : ℕ)) / (1 - r (k + K₀) ^ (N : ℕ)) = _
        rw [hfac (k + K₀ + 1), hfac (k + K₀), mul_div_mul_comm]
      rw [hstep]
      calc ((1 - r (k + K₀ + 1)) / (1 - r (k + K₀))) * (S (k + K₀ + 1) / S (k + K₀))
          ≤ c * (c' / c) := mul_le_mul (hratio (k + K₀)) hS_ratio_le hS_ratio_nn hc.1.le
        _ = c' := mul_div_cancel₀ c' hc.1.ne'
    exact prop_1406a_iv_add hpow_ball hpow_inj (m := K₀) htail

/-- **Theorem 19408b (i)** (`main.tex:750-762, 794-815`):
for any `N : ℕ+`, the subsampled family `{(T ^ ((N : ℕ) * k)) φ}_{k=0}^∞` is a Hilbert frame for
`H`. -/
theorem theorem_19408b_i
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ m : ℕ+ → ℂ}
    (hball : ∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1)
    (hmono : StrictMono (fun k : ℕ+ ↦ ‖Λ k‖))
    (habs : carlesonCondition (fun k : ℕ+ ↦ (‖Λ k‖ : ℂ)))
    {T : H →L[ℂ] H} (hT : ∀ k : ℕ+, T (e k) = Λ k • e k)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂)
    (N : ℕ+) :
    ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
      (fun k : ℕ ↦ (T ^ ((N : ℕ) * k)) (carlesonSeedVector e Λ m)) A B := by
  have hpow_car := carlesonCondition_pow hball hmono habs N
  have hT_pow : ∀ k : ℕ+, (T ^ (N : ℕ)) (e k) = (Λ k ^ (N : ℕ)) • e k :=
    fun k ↦ pow_apply_basis_of_eigen e hT (N : ℕ) k
  let w : ℕ+ → ℝ := fun k ↦ √((1 - ‖Λ k‖ ^ 2) / (1 - ‖Λ k ^ (N : ℕ)‖ ^ 2))
  let m' : ℕ+ → ℂ := fun k ↦ m k * (w k : ℂ)
  have hratio_bounds : ∀ k : ℕ+, 1 / (2 * (N : ℝ)) ≤
      (1 - ‖Λ k‖ ^ 2) / (1 - ‖Λ k ^ (N : ℕ)‖ ^ 2) ∧
      (1 - ‖Λ k‖ ^ 2) / (1 - ‖Λ k ^ (N : ℕ)‖ ^ 2) ≤ 1 := fun k ↦ by
    have hr0 : 0 ≤ ‖Λ k‖ := norm_nonneg _
    have hr1 : ‖Λ k‖ < 1 := mem_ball_zero_iff.mp (hball k)
    have h1r_pos : 0 < 1 - ‖Λ k‖ := sub_pos.mpr hr1
    let S₂ : ℝ := ∑ i ∈ Finset.range (2 * (N : ℕ)), ‖Λ k‖ ^ i
    have hS₂_ge : 1 + ‖Λ k‖ ≤ S₂ := by
      have h01 : Finset.range 2 ⊆ Finset.range (2 * (N : ℕ)) :=
        Finset.range_mono (by have := N.pos; omega)
      calc 1 + ‖Λ k‖ = ∑ i ∈ Finset.range 2, ‖Λ k‖ ^ i := by
            simp [Finset.sum_range_succ]
        _ ≤ S₂ := Finset.sum_le_sum_of_subset_of_nonneg h01 fun i _ _ ↦ pow_nonneg hr0 i
    have hS₂_le : S₂ ≤ 2 * (N : ℝ) := by
      calc S₂ ≤ ∑ _i ∈ Finset.range (2 * (N : ℕ)), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ pow_le_one₀ hr0 hr1.le
        _ = 2 * (N : ℝ) := by simp [Nat.cast_mul]
    have hS₂_pos : 0 < S₂ := by linarith
    have hfac1 : 1 - ‖Λ k‖ ^ 2 = (1 - ‖Λ k‖) * (1 + ‖Λ k‖) := by ring
    have h2N : (N : ℕ) * 2 = 2 * (N : ℕ) := mul_comm _ _
    have hfac2 : 1 - ‖Λ k ^ (N : ℕ)‖ ^ 2 = (1 - ‖Λ k‖) * S₂ := by
      rw [norm_pow, ← pow_mul, h2N]
      dsimp only [S₂]
      rw [mul_comm (1 - ‖Λ k‖), geom_sum_mul_neg]
    have hrew : (1 - ‖Λ k‖ ^ 2) / (1 - ‖Λ k ^ (N : ℕ)‖ ^ 2) = (1 + ‖Λ k‖) / S₂ := by
      rw [hfac1, hfac2, mul_div_mul_left _ _ h1r_pos.ne']
    rw [hrew]
    refine ⟨?_, (div_le_one hS₂_pos).mpr hS₂_ge⟩
    calc 1 / (2 * (N : ℝ)) ≤ (1 + ‖Λ k‖) / (2 * (N : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (1 + ‖Λ k‖) / S₂ := div_le_div_of_nonneg_left (by linarith) hS₂_pos hS₂_le
  have hw_lo : ∀ k : ℕ+, 1 / √(2 * (N : ℝ)) ≤ w k := fun k ↦ by
    dsimp only [w]
    calc 1 / √(2 * (N : ℝ)) = √(1 / (2 * (N : ℝ))) := by rw [one_div, one_div, Real.sqrt_inv]
      _ ≤ √((1 - ‖Λ k‖ ^ 2) / (1 - ‖Λ k ^ (N : ℕ)‖ ^ 2)) :=
          Real.sqrt_le_sqrt (hratio_bounds k).1
  have hw_hi : ∀ k : ℕ+, w k ≤ 1 := fun k ↦ by
    dsimp only [w]
    calc √((1 - ‖Λ k‖ ^ 2) / (1 - ‖Λ k ^ (N : ℕ)‖ ^ 2)) ≤ √1 :=
          Real.sqrt_le_sqrt (hratio_bounds k).2
      _ = 1 := Real.sqrt_one
  have hC₁' : 0 < C₁ / √(2 * (N : ℝ)) := div_pos hC₁ (Real.sqrt_pos.mpr (by positivity))
  have hm_lo : ∀ k : ℕ+, C₁ / √(2 * (N : ℝ)) ≤ ‖m' k‖ := fun k ↦ by
    dsimp only [m']
    rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_one_div]
    exact mul_le_mul (hlo k) (hw_lo k) (by positivity) (hC₁.le.trans (hlo k))
  have hC₂ : 0 ≤ C₂ := hC₁.le.trans ((hlo 1).trans (hhi 1))
  have hm_hi : ∀ k : ℕ+, ‖m' k‖ ≤ C₂ := fun k ↦ by
    dsimp only [m']
    rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc ‖m k‖ * w k ≤ C₂ * 1 :=
          mul_le_mul (hhi k) (hw_hi k) (Real.sqrt_nonneg _) hC₂
      _ = C₂ := mul_one C₂
  have hseed : carlesonSeedVector e (fun k : ℕ+ ↦ Λ k ^ (N : ℕ)) m' =
      carlesonSeedVector e Λ m := by
    refine carlesonSeedVector_congr e fun k ↦ ?_
    have hr1 : ‖Λ k‖ < 1 := mem_ball_zero_iff.mp (hball k)
    have hpow1 : ‖Λ k ^ (N : ℕ)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hr1 N.pos.ne'
    have hden_pos : 0 < 1 - ‖Λ k ^ (N : ℕ)‖ ^ 2 := by nlinarith [norm_nonneg (Λ k ^ (N : ℕ))]
    have hnum_nn : 0 ≤ 1 - ‖Λ k‖ ^ 2 := by nlinarith [norm_nonneg (Λ k)]
    have hreal : w k * √(1 - ‖Λ k ^ (N : ℕ)‖ ^ 2) = √(1 - ‖Λ k‖ ^ 2) := by
      dsimp only [w]
      rw [Real.sqrt_div hnum_nn, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hden_pos).ne']
    dsimp only [m']
    rw [mul_assoc, ← Complex.ofReal_mul, hreal]
  obtain ⟨A, B, hf⟩ := theorem_19408bf e hpow_car hT_pow hC₁' hm_lo hm_hi
  refine ⟨A, B, ?_⟩
  have hfun : (fun k : ℕ ↦ ((T ^ (N : ℕ)) ^ k) (carlesonSeedVector e (fun k ↦ Λ k ^ (N : ℕ)) m')) =
      fun k : ℕ ↦ (T ^ ((N : ℕ) * k)) (carlesonSeedVector e Λ m) := by
    funext k
    rw [← pow_mul, hseed]
  rwa [hfun] at hf

private lemma surjective_pow_of_strictMono_norm_ne_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ : ℕ+ → ℂ}
    (hmono : StrictMono (fun k : ℕ+ ↦ ‖Λ k‖)) (hΛ1 : Λ 1 ≠ 0)
    {T : H →L[ℂ] H} (hT : ∀ k : ℕ+, T (e k) = Λ k • e k) (m : ℕ) :
    Function.Surjective (T ^ m) :=
  surjective_pow_of_basis_eigen e hT
    ⟨‖Λ 1‖, norm_pos_iff.mpr hΛ1, fun k ↦ hmono.monotone (one_le : (1 : ℕ+) ≤ k)⟩ m

/-- **Theorem 19408b (ii)** (`main.tex:763, 818-823`): if `Λ 1 ≠ 0`, then
for any `N : ℕ+` and `K : ℕ`, the shifted subsampled family `{(T ^ ((N : ℕ) * (k + K))) φ}_{k=0}^∞`
is a Hilbert frame for `H`. -/
theorem theorem_19408b_ii
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ m : ℕ+ → ℂ}
    (hball : ∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1)
    (hmono : StrictMono (fun k : ℕ+ ↦ ‖Λ k‖))
    (habs : carlesonCondition (fun k : ℕ+ ↦ (‖Λ k‖ : ℂ)))
    (hΛ1 : Λ 1 ≠ 0)
    {T : H →L[ℂ] H} (hT : ∀ k : ℕ+, T (e k) = Λ k • e k)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂)
    (N : ℕ+) (K : ℕ) :
    ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
      (fun k : ℕ ↦ (T ^ ((N : ℕ) * (k + K))) (carlesonSeedVector e Λ m)) A B := by
  obtain ⟨A₀, B₀, hf₀⟩ := theorem_19408b_i e hball hmono habs hT hC₁ hlo hhi N
  have hsurj : Function.Surjective (T ^ ((N : ℕ) * K)) :=
    surjective_pow_of_strictMono_norm_ne_zero e hmono hΛ1 hT ((N : ℕ) * K)
  obtain ⟨A, B, hf⟩ := hf₀.comp_clm_of_surjective (T ^ ((N : ℕ) * K)) hsurj
  refine ⟨A, B, ?_⟩
  have hfun : (fun k : ℕ ↦ (T ^ ((N : ℕ) * K)) ((T ^ ((N : ℕ) * k)) (carlesonSeedVector e Λ m))) =
      fun k : ℕ ↦ (T ^ ((N : ℕ) * (k + K))) (carlesonSeedVector e Λ m) := by
    funext k
    rw [← mul_apply_eq_comp, ← pow_add, mul_add, add_comm ((N : ℕ) * K)]
  rwa [hfun] at hf

/-- **Theorem 19408b (iii)** (`main.tex:764-765, 824-825`): if `Λ 1 ≠ 0`, then
for any `N : ℕ+` and any `j : ℕ`, the shifted family `{(T ^ (j + (N : ℕ) * k)) φ}_{k=0}^∞` is a
Hilbert frame for `H` (generalizing `j < N` in the source statement). -/
theorem theorem_19408b_iii
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ m : ℕ+ → ℂ}
    (hball : ∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1)
    (hmono : StrictMono (fun k : ℕ+ ↦ ‖Λ k‖))
    (habs : carlesonCondition (fun k : ℕ+ ↦ (‖Λ k‖ : ℂ)))
    (hΛ1 : Λ 1 ≠ 0)
    {T : H →L[ℂ] H} (hT : ∀ k : ℕ+, T (e k) = Λ k • e k)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂)
    (N : ℕ+) (j : ℕ) :
    ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
      (fun k : ℕ ↦ (T ^ (j + (N : ℕ) * k)) (carlesonSeedVector e Λ m)) A B := by
  obtain ⟨A₀, B₀, hf₀⟩ := theorem_19408b_i e hball hmono habs hT hC₁ hlo hhi N
  have hsurj : Function.Surjective (T ^ j) :=
    surjective_pow_of_strictMono_norm_ne_zero e hmono hΛ1 hT j
  obtain ⟨A, B, hf⟩ := hf₀.comp_clm_of_surjective (T ^ j) hsurj
  refine ⟨A, B, ?_⟩
  have hfun : (fun k : ℕ ↦ (T ^ j) ((T ^ ((N : ℕ) * k)) (carlesonSeedVector e Λ m))) =
      fun k : ℕ ↦ (T ^ (j + (N : ℕ) * k)) (carlesonSeedVector e Λ m) := by
    funext k
    rw [← mul_apply_eq_comp, ← pow_add]
  rwa [hfun] at hf

/-- **Theorem 19408b** (`main.tex:750-766`): bundled
statement combining parts (i)–(iii). -/
theorem theorem_19408b
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ m : ℕ+ → ℂ}
    (hball : ∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1)
    (hmono : StrictMono (fun k : ℕ+ ↦ ‖Λ k‖))
    (habs : carlesonCondition (fun k : ℕ+ ↦ (‖Λ k‖ : ℂ)))
    {T : H →L[ℂ] H} (hT : ∀ k : ℕ+, T (e k) = Λ k • e k)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂) :
    (∀ N : ℕ+, ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
      (fun k : ℕ ↦ (T ^ ((N : ℕ) * k)) (carlesonSeedVector e Λ m)) A B) ∧
    (Λ 1 ≠ 0 → ∀ (N : ℕ+) (K : ℕ), ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
      (fun k : ℕ ↦ (T ^ ((N : ℕ) * (k + K))) (carlesonSeedVector e Λ m)) A B) ∧
    (Λ 1 ≠ 0 → ∀ (N : ℕ+) (j : ℕ), j < (N : ℕ) → ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
      (fun k : ℕ ↦ (T ^ (j + (N : ℕ) * k)) (carlesonSeedVector e Λ m)) A B) :=
  ⟨fun N ↦ theorem_19408b_i e hball hmono habs hT hC₁ hlo hhi N,
   fun hΛ1 N K ↦ theorem_19408b_ii e hball hmono habs hΛ1 hT hC₁ hlo hhi N K,
   fun hΛ1 N j _ ↦ theorem_19408b_iii e hball hmono habs hΛ1 hT hC₁ hlo hhi N j⟩

end Theorem19408b

/-! ### 3. Example 1: Geometric Approach to the Unit Circle -/

section ExampleOne

/-- **Section 2, Example 1** (`main.tex:835`): for any `α > 1`, the sequence
`Λ k = 1 - α ^ (-k)` lies in `Metric.ball (0 : ℂ) 1`, has strictly increasing norms satisfying
`carlesonCondition`, and satisfies `Λ 1 ≠ 0`. -/
theorem example_one_geometricSeq {α : ℝ} (hα : 1 < α) :
    let Λ : ℕ+ → ℂ := fun k ↦ ((1 - α ^ (-(k : ℤ)) : ℝ) : ℂ)
    (∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1) ∧
      StrictMono (fun k : ℕ+ ↦ ‖Λ k‖) ∧
      carlesonCondition (fun k : ℕ+ ↦ (‖Λ k‖ : ℂ)) ∧
      Λ 1 ≠ 0 := by
  intro Λ
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hpow_pos : ∀ k : ℕ+, 0 < α ^ (-(k : ℤ)) := fun k ↦ by positivity
  have hpow_lt_one : ∀ k : ℕ+, α ^ (-(k : ℤ)) < 1 := fun k ↦ by
    rw [zpow_neg, zpow_natCast, inv_lt_one_iff₀]
    refine Or.inr ?_
    have hk1 : (1 : ℕ) ≤ (k : ℕ) := k.pos
    calc (1 : ℝ) < α := hα
      _ = α ^ 1 := (pow_one α).symm
      _ ≤ α ^ (k : ℕ) := pow_le_pow_right₀ hα.le hk1
  have hval_pos : ∀ k : ℕ+, 0 < 1 - α ^ (-(k : ℤ)) := fun k ↦ sub_pos.mpr (hpow_lt_one k)
  have hval_lt : ∀ k : ℕ+, 1 - α ^ (-(k : ℤ)) < 1 := fun k ↦ by linarith [hpow_pos k]
  have hnorm : ∀ k : ℕ+, ‖Λ k‖ = 1 - α ^ (-(k : ℤ)) := fun k ↦
    Complex.norm_of_nonneg (hval_pos k).le
  have hball : ∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1 := fun k ↦ by
    rw [mem_ball_zero_iff, hnorm k]
    exact hval_lt k
  have hmono : StrictMono (fun k : ℕ+ ↦ ‖Λ k‖) := fun i j hij ↦ by
    dsimp only
    rw [hnorm i, hnorm j]
    have hij' : -(j : ℤ) < -(i : ℤ) := neg_lt_neg (Int.ofNat_lt.mpr hij)
    linarith [zpow_lt_zpow_right₀ hα hij']
  have habs_ball : ∀ k : ℕ+, ((‖Λ k‖ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := fun k ↦ by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (norm_nonneg _), hnorm k]
    exact hval_lt k
  have hratio : ∀ k : ℕ+,
      (1 - ‖((‖Λ (k + 1)‖ : ℂ))‖) / (1 - ‖((‖Λ k‖ : ℂ))‖) ≤ α⁻¹ := fun k ↦ by
    rw [Complex.norm_of_nonneg (norm_nonneg _), Complex.norm_of_nonneg (norm_nonneg _),
      hnorm (k + 1), hnorm k]
    simp only [sub_sub_cancel]
    have hcast : (((k + 1 : ℕ+) : ℕ) : ℤ) = (k : ℤ) + 1 := by
      rw [PNat.add_coe, PNat.one_coe, Nat.cast_add, Nat.cast_one]
    have hstep : α ^ (-(((k + 1 : ℕ+) : ℕ) : ℤ)) = α⁻¹ * α ^ (-(k : ℤ)) := by
      rw [hcast, neg_add, zpow_add₀ hα_pos.ne', mul_comm, zpow_neg_one]
    rw [hstep, mul_div_cancel_right₀ _ (hpow_pos k).ne']
  have habs : carlesonCondition (fun k : ℕ+ ↦ (‖Λ k‖ : ℂ)) :=
    prop_1406a_i_of_ball habs_ball ⟨inv_pos.mpr hα_pos, inv_lt_one_of_one_lt₀ hα⟩ hratio
  have h1 : Λ 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm 1]; exact (hval_pos 1).ne')
  exact ⟨hball, hmono, habs, h1⟩

/-- **Section 2, Example 1 (full Theorem `19408b` instantiation for arbitrary `α > 1`)**
(`main.tex:835`): for any `α > 1`, `Λ k = 1 - α ^ (-k)` and `m _ = 1` on `lp (fun _ : ℕ+ ↦ ℂ) 2`
satisfy all conclusions of Theorem `19408b`. -/
theorem example_one_carlesonFrame_of_gt_one {α : ℝ} (hα : 1 < α) :
    let H := lp (fun _ : ℕ+ ↦ ℂ) 2
    let e : HilbertBasis ℕ+ ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)
    let Λ : ℕ+ → ℂ := fun k ↦ ((1 - α ^ (-(k : ℤ)) : ℝ) : ℂ)
    let m : ℕ+ → ℂ := fun _ ↦ 1
    ∃ (T : H →L[ℂ] H),
      (∀ k : ℕ+, T (e k) = Λ k • e k) ∧
      (∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1) ∧
      StrictMono (fun k : ℕ+ ↦ ‖Λ k‖) ∧
      carlesonCondition (fun k : ℕ+ ↦ (‖Λ k‖ : ℂ)) ∧
      Λ 1 ≠ 0 ∧
      (∀ N : ℕ+, ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
        (fun k : ℕ ↦ (T ^ ((N : ℕ) * k)) (carlesonSeedVector e Λ m)) A B) ∧
      (∀ (N : ℕ+) (K : ℕ), ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
        (fun k : ℕ ↦ (T ^ ((N : ℕ) * (k + K))) (carlesonSeedVector e Λ m)) A B) ∧
      (∀ (N : ℕ+) (j : ℕ), j < (N : ℕ) → ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
        (fun k : ℕ ↦ (T ^ (j + (N : ℕ) * k)) (carlesonSeedVector e Λ m)) A B) := by
  intro H e Λ m
  obtain ⟨hball, hmono, habs, hΛ1⟩ := example_one_geometricSeq hα
  let T : H →L[ℂ] H := carlesonDiagCLM e hball
  have hT : ∀ k : ℕ+, T (e k) = Λ k • e k := fun k ↦ carlesonDiagCLM_apply_basis e hball k
  have hm_lo : ∀ k : ℕ+, (1 : ℝ) ≤ ‖m k‖ := fun _ ↦ by simp [m]
  have hm_hi : ∀ k : ℕ+, ‖m k‖ ≤ (1 : ℝ) := fun _ ↦ by simp [m]
  obtain ⟨hi, hii, hiii⟩ :=
    theorem_19408b e hball hmono habs hT zero_lt_one hm_lo hm_hi
  exact ⟨T, hT, hball, hmono, habs, hΛ1, hi, hii hΛ1, hiii hΛ1⟩

/-- **Non-vacuity witness for Theorem `19408b`**: concrete instantiation on `lp (fun _ : ℕ+ ↦ ℂ) 2`
with `Λ k = 1 - 2 ^ (-k)` and `m _ = 1`. -/
theorem example_one_carlesonFrame :
    let H := lp (fun _ : ℕ+ ↦ ℂ) 2
    let e : HilbertBasis ℕ+ ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)
    let Λ : ℕ+ → ℂ := fun k ↦ ((1 - (2 : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ)
    let m : ℕ+ → ℂ := fun _ ↦ 1
    ∃ (T : H →L[ℂ] H),
      (∀ k : ℕ+, T (e k) = Λ k • e k) ∧
      (∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1) ∧
      StrictMono (fun k : ℕ+ ↦ ‖Λ k‖) ∧
      carlesonCondition (fun k : ℕ+ ↦ (‖Λ k‖ : ℂ)) ∧
      Λ 1 ≠ 0 ∧
      (∀ N : ℕ+, ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
        (fun k : ℕ ↦ (T ^ ((N : ℕ) * k)) (carlesonSeedVector e Λ m)) A B) ∧
      (∀ (N : ℕ+) (K : ℕ), ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
        (fun k : ℕ ↦ (T ^ ((N : ℕ) * (k + K))) (carlesonSeedVector e Λ m)) A B) ∧
      (∀ (N : ℕ+) (j : ℕ), j < (N : ℕ) → ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
        (fun k : ℕ ↦ (T ^ (j + (N : ℕ) * k)) (carlesonSeedVector e Λ m)) A B) :=
  example_one_carlesonFrame_of_gt_one (by norm_num)

end ExampleOne

end Papers.arxiv_2312_11978
