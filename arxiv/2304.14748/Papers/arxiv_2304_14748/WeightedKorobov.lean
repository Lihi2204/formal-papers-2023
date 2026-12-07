module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Geng, Heping Wang, "On the power of
   standard information for tractability for $L_\infty$ approximation of periodic functions in
   the worst case setting", arXiv:2304.14748, https://arxiv.org/abs/2304.14748. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14748.KorobovSpaces
public import Papers.arxiv_2304_14748.MainBounds
public import Papers.arxiv_2304_14748.AverageCaseEquiv
public import Papers.arxiv_2304_14748.ProductTractability

/-!
# Weighted Korobov Space Tractability Theorems (Theorems 5.1–5.2 and Remark 5.3)

Instantiates the abstract product-weight tractability engine on the weighted Korobov spaces
$H(K_{d, \mathbf{r}, \mathbf{g}})$ (`KorobovSpace`) and Kuo–Wasilkowski–Woźniakowski Korobov
spaces `KwwKorobovSpace` from Section 5 (`Subsection 5.1`) of Geng and Wang (`arXiv:2304.14748v1`,
`main.tex:1426-1524`).

## Main declarations

* `Papers.arxiv_2304_14748.factKorobovPos`, `factKorobovSum`: `Fact` wrappers for positivity
  and trace summability of `korobovWeight`.
* `Papers.arxiv_2304_14748.korobovParams_productHyp`: verification of the abstract product-weight
  hypotheses for `korobovWeight` under `IsKorobovParams`.
* `Papers.arxiv_2304_14748.thm5_1_korobov_avg`: Theorem 5.1 (Parts 1, 2, 4, 5, 6, 7; item 3 is
  omitted in `main.tex`), characterizing average-case $L_2$ tractability on $C([0,1]^d, \mathbb{R})$
  for $\Lambda^{\mathrm{all}}$.
* `Papers.arxiv_2304_14748.thm5_2_korobov_worst`: Theorem 5.2 (Parts 1, 2, 4, 5, 6, 7; item 3
  is omitted in `main.tex`), characterizing worst-case $L_\infty$ tractability on `KorobovSpace`
  for both $\Lambda^{\mathrm{all}}$ and $\Lambda^{\mathrm{std}}$, with the sharp $\ge 1$ condition
  in Part 4 repairing the printed $> 1$ typo at `main.tex:1490`.
* `Papers.arxiv_2304_14748.kwwKorobovWeight_eq_korobovWeight`,
  `summable_kwwKorobovWeight_inv_sq`, `factKwwKorobovPos`, `factKwwKorobovSum`,
  `remark5_4_kwwKorobov_algSPT_pt_iff`, `remark5_4_kwwKorobov_tractability_all_iff_std`:
  Remark 5.3 (`main.tex:1503-1524`) equating KWW Korobov weights with constant-smoothness
  product Korobov weights and equating $\Lambda^{\mathrm{all}}$ and $\Lambda^{\mathrm{std}}$ for
  general dimension-dependent KWW weights.

## Source correspondence

From `main.tex` (`arXiv:2304.14748v1`, Section 5, Subsection 5.1):
* Theorem 5.1 (`main.tex:1426-1456`): `thm5_1_korobov_avg` (note item 3 is omitted in the
  numbering of `main.tex`).
* Theorem 5.2 (`main.tex:1472-1500`): `thm5_2_korobov_worst`.
* Remark 5.3 (`main.tex:1503-1524`): `remark5_4_kwwKorobov_algSPT_pt_iff`,
  `remark5_4_kwwKorobov_tractability_all_iff_std`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2304_14748

/-! ### 1. Product-Weight Hypothesis Verification for Weighted Korobov Spaces -/

section KorobovProductSetup

/-- `Fact` witness for positivity of `korobovWeight d r g h ^ 2` under `IsKorobovParams`. -/
theorem factKorobovPos {r g : ℕ → ℝ} (hp : IsKorobovParams r g) (d : ℕ) :
    Fact (∀ h : Fin d → ℤ, 0 < korobovWeight d r g h ^ 2) :=
  ⟨fun h ↦ korobovWeight_sq_pos hp.g_pos d h⟩

/-- `Fact` witness for summability of `(korobovWeight d r g h ^ 2)⁻¹` under `IsKorobovParams`. -/
theorem factKorobovSum {r g : ℕ → ℝ} (hp : IsKorobovParams r g) (d : ℕ) :
    Fact (Summable fun h : Fin d → ℤ ↦ (korobovWeight d r g h ^ 2)⁻¹) :=
  ⟨summable_korobovWeight_inv_sq hp d⟩

/-- Verification of the abstract product-weight hypotheses for `korobovWeight` directly from
`0 < g j`, `1 / 2 < r 0`, and `Monotone r`. -/
theorem korobovParams_productHyp_of {r g : ℕ → ℝ} (hg_pos : ∀ j, 0 < g j)
    (hr0 : 1 / 2 < r 0) (hr_mono : Monotone r) :
    let w : ℕ → ℤ → ℝ := fun j m ↦ (korobovUnivariateWeight (r j) (g j) m ^ 2)⁻¹
    ∃ τ₀ C₀ : ℝ,
      (∀ j m, 0 ≤ w j m) ∧ (∀ j, w j 0 = 1) ∧ (∀ j, w j 1 = g j) ∧
      (∀ j, w j (-1) = g j) ∧ (∀ j m, m ≠ 0 → w j m ≤ g j) ∧
      0 < τ₀ ∧ τ₀ < 1 ∧
      (∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
        (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀) ∧
      (∀ d (h : Fin d → ℤ), (korobovWeight d r g h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j)) := by
  intro w
  let τ₀ : ℝ := (1 / (2 * r 0) + 1) / 2
  let α₀ : ℝ := r 0 * τ₀
  let C₀ : ℝ := 2 * (riemannZeta ((2 * r 0 * τ₀ : ℝ) : ℂ)).re
  have h2r0_gt1 : 1 < 2 * r 0 := by linarith
  have hinv_pos : 0 < 1 / (2 * r 0) := by positivity
  have hinv_lt1 : 1 / (2 * r 0) < 1 := (div_lt_one (by positivity)).mpr h2r0_gt1
  have hτ0_pos : 0 < τ₀ := by dsimp [τ₀]; linarith
  have hτ0_lt1 : τ₀ < 1 := by dsimp [τ₀]; linarith
  have h2α0_eq : 2 * α₀ = 2 * r 0 * τ₀ := by dsimp [α₀]; ring
  have h2α0_gt1 : 1 < 2 * α₀ := by
    dsimp [α₀, τ₀]
    rw [show 2 * (r 0 * ((1 / (2 * r 0) + 1) / 2)) = (1 + 2 * r 0) / 2 by
      field_simp [(by linarith : r 0 ≠ 0)]]
    linarith
  have hα0_gt : 1 / 2 < α₀ := by linarith
  let u : ℤ → ℝ := fun m ↦ (korobovUnivariateWeight α₀ 1 m ^ 2)⁻¹
  let u_ne : ℤ → ℝ := fun m ↦ if m = 0 then 0 else u m
  have hu_sum : Summable u := summable_korobovUnivariateWeight_inv_sq hα0_gt zero_lt_one
  have hu_tsum : ∑' m : ℤ, u m = 1 + C₀ := by
    have h := tsum_korobovUnivariateWeight_inv_sq hα0_gt zero_lt_one
    simpa [u, C₀, h2α0_eq] using h
  have hu0_sum : Summable fun m : ℤ ↦ if m = 0 then u 0 else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ by
      simp [h] at hm
  have hu_ne_sum : Summable u_ne := by
    have heq : u_ne = fun m ↦ u m - (if m = 0 then u 0 else 0) := funext fun m ↦ by
      dsimp [u_ne]; split_ifs with hm <;> simp [hm]
    rw [heq]
    exact hu_sum.sub hu0_sum
  have hu_ne_tsum : ∑' m : ℤ, u_ne m = C₀ := by
    have hsplit : u = fun m ↦ (if m = 0 then u 0 else 0) + u_ne m := funext fun m ↦ by
      dsimp [u_ne]; split_ifs with hm <;> simp [hm]
    have hsum_eq : ∑' m : ℤ, u m =
        (∑' m : ℤ, if m = 0 then u 0 else 0) + ∑' m : ℤ, u_ne m := by
      conv_lhs => rw [hsplit]
      exact hu0_sum.tsum_add hu_ne_sum
    have hu0_val : u 0 = 1 := by simp [u]
    rw [tsum_ite_eq, hu0_val, hu_tsum] at hsum_eq
    linarith
  have hw_nn : ∀ j m, 0 ≤ w j m := fun j m ↦ inv_nonneg.mpr (sq_nonneg _)
  have hw0 : ∀ j, w j 0 = 1 := fun j ↦ by simp [w]
  have hw1 : ∀ j, w j 1 = g j := fun j ↦ by
    dsimp [w]
    rw [korobovUnivariateWeight_inv_sq (hg_pos j)]
    simp
  have hwm1 : ∀ j, w j (-1) = g j := fun j ↦ by
    dsimp [w]
    rw [korobovUnivariateWeight_inv_sq (hg_pos j)]
    simp
  have hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j := fun j m hm ↦ by
    dsimp [w]
    rw [korobovUnivariateWeight_inv_sq (hg_pos j), ite_eq_right hm]
    have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have hpow : |(m : ℝ)| ^ (-(2 * r j)) ≤ 1 := by
      rw [Real.rpow_neg (abs_nonneg _)]
      exact inv_le_one_of_one_le₀
        (Real.one_le_rpow hm_abs (by linarith [lt_of_lt_of_le hr0 (hr_mono (Nat.zero_le j))]))
    exact mul_le_of_le_one_right (hg_pos j).le hpow
  have hw_tau : ∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀ := by
    intro j
    have hpt : ∀ m : ℤ, m ≠ 0 → w j m ^ τ₀ ≤ g j ^ τ₀ * u_ne m := fun m hm ↦ by
      dsimp [w, u_ne, u]
      rw [ite_eq_right hm, korobovUnivariateWeight_inv_sq (hg_pos j), ite_eq_right hm,
        korobovUnivariateWeight_inv_sq zero_lt_one, ite_eq_right hm, one_mul,
        Real.mul_rpow (hg_pos j).le (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _)]
      have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      have hexp : -(2 * r j) * τ₀ ≤ -(2 * α₀) := by
        rw [h2α0_eq]
        have hr_le : r 0 ≤ r j := hr_mono (Nat.zero_le j)
        nlinarith
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm_abs hexp)
        (Real.rpow_nonneg (hg_pos j).le _)
    have hdom : Summable fun m : ℤ ↦
        (if m = 0 then (1 : ℝ) else 0) + g j ^ τ₀ * u_ne m := by
      refine Summable.add (summable_of_ne_finset_zero (s := {0}) fun m hm ↦
        ite_eq_right_iff.mpr fun h ↦ by simp [h] at hm) (hu_ne_sum.mul_left _)
    have hsum_j : Summable fun m : ℤ ↦ w j m ^ τ₀ := by
      refine hdom.of_nonneg_of_le (fun m ↦ Real.rpow_nonneg (hw_nn j m) τ₀) fun m ↦ ?_
      by_cases hm : m = 0
      · have h0_nn : 0 ≤ u_ne 0 := by simp [u_ne]
        simp [hm, hw0 j, mul_nonneg (Real.rpow_nonneg (hg_pos j).le _) h0_nn]
      · simp only [hm, ↓reduceIte, zero_add]
        exact hpt m hm
    have hsum_ne : Summable fun m : ℤ ↦ if m = 0 then (0 : ℝ) else w j m ^ τ₀ := by
      have heq : (fun m : ℤ ↦ if m = 0 then (0 : ℝ) else w j m ^ τ₀) =
          fun m ↦ w j m ^ τ₀ - (if m = 0 then (1 : ℝ) else 0) := funext fun m ↦ by
        split_ifs with hm <;> simp [hm, hw0 j]
      rw [heq]
      exact hsum_j.sub (summable_of_ne_finset_zero (s := {0}) fun m hm ↦
        ite_eq_right_iff.mpr fun h ↦ by simp [h] at hm)
    refine ⟨hsum_j, ?_⟩
    calc (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀)
        ≤ ∑' m : ℤ, g j ^ τ₀ * u_ne m := hsum_ne.tsum_le_tsum (fun m ↦ by
          by_cases hm : m = 0
          · have h0_nn : 0 ≤ u_ne 0 := by simp [u_ne]
            simp [hm, mul_nonneg (Real.rpow_nonneg (hg_pos j).le _) h0_nn]
          · simp only [hm, ↓reduceIte]
            exact hpt m hm) (hu_ne_sum.mul_left _)
      _ = g j ^ τ₀ * ∑' m : ℤ, u_ne m := tsum_mul_left
      _ = C₀ * g j ^ τ₀ := by rw [hu_ne_tsum, mul_comm]
  exact ⟨τ₀, C₀, hw_nn, hw0, hw1, hwm1, hw_le, hτ0_pos, hτ0_lt1, hw_tau,
    fun d h ↦ korobovWeight_inv_sq_eq_prod d r g h⟩

/-- Verification of all abstract product-weight hypotheses (`ProductTractability`) for
`korobovWeight` under `IsKorobovParams r g`. -/
theorem korobovParams_productHyp {r g : ℕ → ℝ} (hp : IsKorobovParams r g) :
    let w : ℕ → ℤ → ℝ := fun j m ↦ (korobovUnivariateWeight (r j) (g j) m ^ 2)⁻¹
    ∃ τ₀ C₀ : ℝ,
      (∀ j m, 0 ≤ w j m) ∧ (∀ j, w j 0 = 1) ∧ (∀ j, w j 1 = g j) ∧
      (∀ j, w j (-1) = g j) ∧ (∀ j m, m ≠ 0 → w j m ≤ g j) ∧
      0 < τ₀ ∧ τ₀ < 1 ∧
      (∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
        (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀) ∧
      (∀ d (h : Fin d → ℤ), (korobovWeight d r g h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j)) :=
  korobovParams_productHyp_of hp.g_pos hp.r_zero_gt_half hp.r_mono

end KorobovProductSetup

/-! ### 2. Theorems 5.1 and 5.2 for Weighted Korobov Spaces -/

section Theorems51And52

/-- **Theorem 5.1 (`main.tex:1426-1456`)**: for the average-case $L_2$ approximation problem
$\tilde I = \{\tilde I_d\}_{d \ge 1}$ on $C([0,1]^d, \mathbb{R})$ with covariance kernel
$K_{d, \mathbf{r}, \mathbf{g}}$ (`IsKorobovParams r g`) and $\Lambda^{\mathrm{all}}$ (noting that
item 3 is omitted in the numbering of `main.tex`):
1. `ALG-SPT` iff `ALG-PT` iff `1 < liminf_{j → ∞} ln(1 / g_j) / ln j` (`abs` or `nor`).
2. Under `nor`, `ALG-QPT` iff `sup_d (1 / ln_+ d) ∑_{j < d} g_j ln_+(1 / g_j) < ∞`.
4. `ALG-UWT` iff `1 ≤ liminf_{j → ∞} ln(1 / g_j) / ln j` (`abs` or `nor`).
5. `ALG-(s, t)-WT` holds unconditionally for all `s > 0` and `t > 1` (`abs` or `nor`).
6. For `s > 0`, `ALG-(s, 1)-WT` iff `ALG-WT` iff `g_j → 0` (`abs` or `nor`).
7. For `s > 0` and `0 < t < 1`, `ALG-(s, t)-WT` iff `j^{1 - t} g_j ln_+(1 / g_j) → 0`
   (`abs` or `nor`). -/
theorem thm5_1_korobov_avg {r g : ℕ → ℝ} (hp : IsKorobovParams r g) :
    let nAvg : ErrorCriterion → ℕ → ℝ → ℕ := fun star d ε ↦
      if 1 ≤ d then
        let _ := factKorobovSum hp d
        avgInfoComplexity d
          (periodicGaussianMeasure d (korobovWeight d r g)
            (korobovWeight_holder_summable hp d))
          star ε
      else 0
    (∀ star : ErrorCriterion,
      (IsAlgSPT (nAvg star) ↔
        (1 : EReal) < Filter.liminf
          (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop) ∧
      (IsAlgPT (nAvg star) ↔
        (1 : EReal) < Filter.liminf
          (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop)) ∧
    (IsAlgQPT (nAvg ErrorCriterion.nor) ↔
      ∃ K : ℝ, ∀ d : ℕ,
        (1 / logPlus (d : ℝ)) * ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ ≤ K) ∧
    (∀ star : ErrorCriterion,
      IsAlgUWT (nAvg star) ↔
        (1 : EReal) ≤ Filter.liminf
          (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop) ∧
    (∀ (star : ErrorCriterion) (s t : ℝ), 0 < s → 1 < t → IsAlgSTWT (nAvg star) s t) ∧
    (∀ (star : ErrorCriterion) (s : ℝ), 0 < s →
      (IsAlgSTWT (nAvg star) s 1 ↔ Tendsto g atTop (𝓝 0)) ∧
      (IsAlgWT (nAvg star) ↔ Tendsto g atTop (𝓝 0))) ∧
    (∀ (star : ErrorCriterion) (s t : ℝ), 0 < s → 0 < t → t < 1 →
      (IsAlgSTWT (nAvg star) s t ↔
        Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (1 - t) * g j * logPlus (g j)⁻¹) atTop (𝓝 0))) := by
  intro nAvg
  let _ := factKorobovPos hp
  let _ := factKorobovSum hp
  let ω : (d : ℕ) → (Fin d → ℤ) → ℝ := fun d ↦ korobovWeight d r g
  let w : ℕ → ℤ → ℝ := fun j m ↦ (korobovUnivariateWeight (r j) (g j) m ^ 2)⁻¹
  obtain ⟨τ₀, C₀, hw_nn, hw0, hw1, hwm1, hw_le, hτ0, hτ1, hw_tau, hw_prod⟩ :=
    korobovParams_productHyp hp
  have heq_avg : ∀ star : ErrorCriterion,
      (IsAlgSPT (nAvg star) ↔ IsAlgSPT (prodWorstAll ω star)) ∧
      (IsAlgPT (nAvg star) ↔ IsAlgPT (prodWorstAll ω star)) ∧
      (IsAlgQPT (nAvg star) ↔ IsAlgQPT (prodWorstAll ω star)) ∧
      (IsAlgWT (nAvg star) ↔ IsAlgWT (prodWorstAll ω star)) ∧
      (∀ s t : ℝ, 0 < s → 0 < t →
        (IsAlgSTWT (nAvg star) s t ↔ IsAlgSTWT (prodWorstAll ω star) s t)) ∧
      (IsAlgUWT (nAvg star) ↔ IsAlgUWT (prodWorstAll ω star)) := fun star ↦ by
    have hprod_eq : prodWorstAll ω star = fun d ε ↦
        infoComplexity
          (fun n ↦ minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
            (periodicEmbeddingInfty d (ω d)) n InfoClass.all)
          star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) ε :=
      funext₂ fun d ε ↦ prodWorstAll_def ω star d ε
    rw [hprod_eq]
    have h := avgCase_tractability_iff_worstCase_all star ω
      (fun d ↦ korobovWeight_symm d r g) (fun d ↦ korobovWeight_holder_summable hp d)
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  have h1 := product_algSPT_pt_iff ω w g τ₀ C₀ hp.g_zero_le_one hp.g_anti hp.g_pos
    hw_nn hw0 hw1 hwm1 hw_le hτ0 hτ1 hw_tau hw_prod
  have h2 := product_algQPT_nor_iff ω w g τ₀ C₀ hp.g_zero_le_one hp.g_anti hp.g_pos
    hw_nn hw0 hw1 hwm1 hw_le hτ0 hτ1 hw_tau hw_prod
  have h4 := product_algUWT_iff ω w g τ₀ C₀ hp.g_zero_le_one hp.g_anti hp.g_pos
    hw_nn hw0 hw1 hwm1 hw_le hτ0 hτ1 hw_tau hw_prod
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro star
    cases star with
    | abs => exact ⟨(heq_avg .abs).1.trans h1.1, (heq_avg .abs).2.1.trans h1.2.2.1⟩
    | nor => exact ⟨(heq_avg .nor).1.trans h1.2.1, (heq_avg .nor).2.1.trans h1.2.2.2⟩
  · exact (heq_avg .nor).2.2.1.trans h2
  · intro star
    cases star with
    | abs => exact (heq_avg .abs).2.2.2.2.2.trans h4.1
    | nor => exact (heq_avg .nor).2.2.2.2.2.trans h4.2
  · intro star s t hs ht
    exact ((heq_avg star).2.2.2.2.1 s t hs (zero_lt_one.trans ht)).mpr
      (product_algSTWT_gt_one ω w g τ₀ C₀ hp.g_zero_le_one hp.g_anti hp.g_pos
        hw_nn hw0 hw1 hwm1 hw_le hτ0 hτ1 hw_tau hw_prod star hs ht)
  · intro star s hs
    have h6 := product_algWT_iff ω w g τ₀ C₀ hp.g_zero_le_one hp.g_anti hp.g_pos
      hw_nn hw0 hw1 hwm1 hw_le hτ0 hτ1 hw_tau hw_prod hs
    cases star with
    | abs => exact ⟨((heq_avg .abs).2.2.2.2.1 s 1 hs zero_lt_one).trans h6.1,
        (heq_avg .abs).2.2.2.1.trans h6.2.1⟩
    | nor => exact ⟨((heq_avg .nor).2.2.2.2.1 s 1 hs zero_lt_one).trans h6.2.2.1,
        (heq_avg .nor).2.2.2.1.trans h6.2.2.2⟩
  · intro star s t hs ht0 ht1
    have h7 := product_algSTWT_lt_one_iff ω w g τ₀ C₀ hp.g_zero_le_one hp.g_anti hp.g_pos
      hw_nn hw0 hw1 hwm1 hw_le hτ0 hτ1 hw_tau hw_prod hs ht0 ht1
    cases star with
    | abs => exact ((heq_avg .abs).2.2.2.2.1 s t hs ht0).trans h7.1
    | nor => exact ((heq_avg .nor).2.2.2.2.1 s t hs ht0).trans h7.2

/-- **Theorem 5.2 (`main.tex:1472-1500`)**: for the worst-case $L_\infty$ approximation problem
$\mathrm{APP} = \{\mathrm{APP}_{\infty, d}\}_{d \ge 1}$ over weighted Korobov spaces
`KorobovSpace d r g` (`IsKorobovParams r g`) with either $\Lambda^{\mathrm{all}}$ or
$\Lambda^{\mathrm{std}}$ (noting that item 3 is omitted in `main.tex`, and Part 4 states the
sharp $\ge 1$ characterization repairing the strict $> 1$ typo at `main.tex:1490`):
1. `ALG-SPT` iff `ALG-PT` iff `1 < liminf_{j → ∞} ln(1 / g_j) / ln j` (`abs` or `nor`).
2. Under `nor`, `ALG-QPT` iff `sup_d (1 / ln_+ d) ∑_{j < d} g_j ln_+(1 / g_j) < ∞`.
4. `ALG-UWT` iff `1 ≤ liminf_{j → ∞} ln(1 / g_j) / ln j` (`abs` or `nor`).
5. `ALG-(s, t)-WT` holds unconditionally for all `s > 0` and `t > 1` (`abs` or `nor`).
6. For `s > 0`, `ALG-(s, 1)-WT` iff `ALG-WT` iff `g_j → 0` (`abs` or `nor`).
7. For `s > 0` and `0 < t < 1`, `ALG-(s, t)-WT` iff `j^{1 - t} g_j ln_+(1 / g_j) → 0`
   (`abs` or `nor`). -/
theorem thm5_2_korobov_worst {r g : ℕ → ℝ} (hp : IsKorobovParams r g) :
    let nWorst : InfoClass → ErrorCriterion → ℕ → ℝ → ℕ := fun Λ star d ε ↦
      let _ := factKorobovPos hp d
      let _ := factKorobovSum hp d
      infoComplexity
        (fun n ↦ minWorstCaseErr ℂ (KorobovSpace d r g) (UnitAddTorus (Fin d))
          (periodicEmbeddingInfty d (korobovWeight d r g)) n Λ)
        star (initialErr ℂ (periodicEmbeddingInfty d (korobovWeight d r g))) ε
    (∀ (Λ : InfoClass) (star : ErrorCriterion),
      (IsAlgSPT (nWorst Λ star) ↔
        (1 : EReal) < Filter.liminf
          (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop) ∧
      (IsAlgPT (nWorst Λ star) ↔
        (1 : EReal) < Filter.liminf
          (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop)) ∧
    (∀ Λ : InfoClass,
      IsAlgQPT (nWorst Λ ErrorCriterion.nor) ↔
        ∃ K : ℝ, ∀ d : ℕ,
          (1 / logPlus (d : ℝ)) * ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ ≤ K) ∧
    (∀ (Λ : InfoClass) (star : ErrorCriterion),
      IsAlgUWT (nWorst Λ star) ↔
        (1 : EReal) ≤ Filter.liminf
          (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop) ∧
    (∀ (Λ : InfoClass) (star : ErrorCriterion) (s t : ℝ), 0 < s → 1 < t →
      IsAlgSTWT (nWorst Λ star) s t) ∧
    (∀ (Λ : InfoClass) (star : ErrorCriterion) (s : ℝ), 0 < s →
      (IsAlgSTWT (nWorst Λ star) s 1 ↔ Tendsto g atTop (𝓝 0)) ∧
      (IsAlgWT (nWorst Λ star) ↔ Tendsto g atTop (𝓝 0))) ∧
    (∀ (Λ : InfoClass) (star : ErrorCriterion) (s t : ℝ), 0 < s → 0 < t → t < 1 →
      (IsAlgSTWT (nWorst Λ star) s t ↔
        Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (1 - t) * g j * logPlus (g j)⁻¹) atTop (𝓝 0))) := by
  intro nWorst
  let _ := factKorobovPos hp
  let _ := factKorobovSum hp
  let ω : (d : ℕ) → (Fin d → ℤ) → ℝ := fun d ↦ korobovWeight d r g
  have havg := thm5_1_korobov_avg hp
  have heq_all_std : ∀ (Λ : InfoClass) (star : ErrorCriterion),
      (IsAlgSPT (nWorst Λ star) ↔ IsAlgSPT (prodWorstAll ω star)) ∧
      (IsAlgPT (nWorst Λ star) ↔ IsAlgPT (prodWorstAll ω star)) ∧
      (IsAlgQPT (nWorst Λ star) ↔ IsAlgQPT (prodWorstAll ω star)) ∧
      (IsAlgWT (nWorst Λ star) ↔ IsAlgWT (prodWorstAll ω star)) ∧
      (∀ s t : ℝ, 0 < s → 0 < t →
        (IsAlgSTWT (nWorst Λ star) s t ↔ IsAlgSTWT (prodWorstAll ω star) s t)) ∧
      (IsAlgUWT (nWorst Λ star) ↔ IsAlgUWT (prodWorstAll ω star)) := fun Λ star ↦ by
    have hprod_eq : prodWorstAll ω star = fun d ε ↦
        infoComplexity
          (fun n ↦ minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
            (periodicEmbeddingInfty d (ω d)) n InfoClass.all)
          star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) ε :=
      funext₂ fun d ε ↦ prodWorstAll_def ω star d ε
    rw [hprod_eq]
    cases Λ with
    | all => exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, fun _ _ _ _ ↦ Iff.rfl, Iff.rfl⟩
    | std =>
      have h := thm2_4_periodic_tractability star ω
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm,
        fun s t hs ht ↦ (h.2.2.2.2.1 s t hs ht).symm, h.2.2.2.2.2.1.symm⟩
  have heq_avg : ∀ star : ErrorCriterion,
      (IsAlgSPT (prodWorstAll ω star) ↔
        IsAlgSPT (fun d ε ↦ if 1 ≤ d then avgInfoComplexity d
          (periodicGaussianMeasure d (korobovWeight d r g)
            (korobovWeight_holder_summable hp d))
          star ε else 0)) ∧
      (IsAlgPT (prodWorstAll ω star) ↔
        IsAlgPT (fun d ε ↦ if 1 ≤ d then avgInfoComplexity d
          (periodicGaussianMeasure d (korobovWeight d r g)
            (korobovWeight_holder_summable hp d))
          star ε else 0)) ∧
      (IsAlgQPT (prodWorstAll ω star) ↔
        IsAlgQPT (fun d ε ↦ if 1 ≤ d then avgInfoComplexity d
          (periodicGaussianMeasure d (korobovWeight d r g)
            (korobovWeight_holder_summable hp d))
          star ε else 0)) ∧
      (IsAlgWT (prodWorstAll ω star) ↔
        IsAlgWT (fun d ε ↦ if 1 ≤ d then avgInfoComplexity d
          (periodicGaussianMeasure d (korobovWeight d r g)
            (korobovWeight_holder_summable hp d))
          star ε else 0)) ∧
      (∀ s t : ℝ, 0 < s → 0 < t →
        (IsAlgSTWT (prodWorstAll ω star) s t ↔
          IsAlgSTWT (fun d ε ↦ if 1 ≤ d then avgInfoComplexity d
            (periodicGaussianMeasure d (korobovWeight d r g)
              (korobovWeight_holder_summable hp d))
            star ε else 0) s t)) ∧
      (IsAlgUWT (prodWorstAll ω star) ↔
        IsAlgUWT (fun d ε ↦ if 1 ≤ d then avgInfoComplexity d
          (periodicGaussianMeasure d (korobovWeight d r g)
            (korobovWeight_holder_summable hp d))
          star ε else 0)) := fun star ↦ by
    have hprod_eq : prodWorstAll ω star = fun d ε ↦
        infoComplexity
          (fun n ↦ minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
            (periodicEmbeddingInfty d (ω d)) n InfoClass.all)
          star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) ε :=
      funext₂ fun d ε ↦ prodWorstAll_def ω star d ε
    rw [hprod_eq]
    have h := avgCase_tractability_iff_worstCase_all star ω
      (fun d ↦ korobovWeight_symm d r g) (fun d ↦ korobovWeight_holder_summable hp d)
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm,
      fun s t hs ht ↦ (h.2.2.2.2.1 s t hs ht).symm, h.2.2.2.2.2.1.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Λ star
    exact ⟨(heq_all_std Λ star).1.trans ((heq_avg star).1.trans (havg.1 star).1),
      (heq_all_std Λ star).2.1.trans ((heq_avg star).2.1.trans (havg.1 star).2)⟩
  · intro Λ
    exact (heq_all_std Λ .nor).2.2.1.trans ((heq_avg .nor).2.2.1.trans havg.2.1)
  · intro Λ star
    exact (heq_all_std Λ star).2.2.2.2.2.trans ((heq_avg star).2.2.2.2.2.trans (havg.2.2.1 star))
  · intro Λ star s t hs ht
    exact ((heq_all_std Λ star).2.2.2.2.1 s t hs (zero_lt_one.trans ht)).mpr
      (((heq_avg star).2.2.2.2.1 s t hs (zero_lt_one.trans ht)).mpr (havg.2.2.2.1 star s t hs ht))
  · intro Λ star s hs
    exact ⟨((heq_all_std Λ star).2.2.2.2.1 s 1 hs zero_lt_one).trans
        (((heq_avg star).2.2.2.2.1 s 1 hs zero_lt_one).trans (havg.2.2.2.2.1 star s hs).1),
      (heq_all_std Λ star).2.2.2.1.trans
        ((heq_avg star).2.2.2.1.trans (havg.2.2.2.2.1 star s hs).2)⟩
  · intro Λ star s t hs ht0 ht1
    exact ((heq_all_std Λ star).2.2.2.2.1 s t hs ht0).trans
      (((heq_avg star).2.2.2.2.1 s t hs ht0).trans (havg.2.2.2.2.2 star s t hs ht0 ht1))

end Theorems51And52

/-! ### 3. Remark 5.3: Kuo–Wasilkowski–Woźniakowski Korobov Spaces -/

section Remark54

/-- Pointwise identification between the KWW Korobov weight for product sequence `g` and
`korobovWeight` with constant smoothness `α / 2`. -/
theorem kwwKorobovWeight_eq_korobovWeight (d : ℕ) (α : ℝ) (g : ℕ → ℝ) (h : Fin d → ℤ) :
    kwwKorobovWeight d α (fun j ↦ g j.1) h = korobovWeight d (fun _ ↦ α / 2) g h := by
  rw [kwwKorobovWeight_def, korobovWeight_def]
  exact Finset.prod_congr rfl fun j _ ↦ (korobovUnivariateWeight_def (α / 2) (g j.1) (h j)).symm

private lemma summable_prod_korobovUnivariate (d : ℕ) {α : ℝ} (hα : 1 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j : Fin d, 0 < γ j) :
    Summable fun h : Fin d → ℤ ↦
      ∏ j : Fin d, (korobovUnivariateWeight (α / 2) (γ j) (h j) ^ 2)⁻¹ := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    have h0 : Summable fun m : ℤ ↦ (korobovUnivariateWeight (α / 2) (γ 0) m ^ 2)⁻¹ :=
      summable_korobovUnivariateWeight_inv_sq (by linarith) (hγ 0)
    have htail : Summable fun h' : Fin d → ℤ ↦
        ∏ j : Fin d, (korobovUnivariateWeight (α / 2) (γ j.succ) (h' j) ^ 2)⁻¹ :=
      ih (fun j ↦ hγ j.succ)
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
      Fin.consEquiv fun _ : Fin (d + 1) ↦ ℤ
    have hprod_sum : Summable fun p : ℤ × (Fin d → ℤ) ↦
        (korobovUnivariateWeight (α / 2) (γ 0) p.1 ^ 2)⁻¹ *
          ∏ j : Fin d, (korobovUnivariateWeight (α / 2) (γ j.succ) (p.2 j) ^ 2)⁻¹ :=
      Summable.mul_of_nonneg h0 htail
        (fun _ ↦ inv_nonneg.mpr (sq_nonneg _))
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _))
    refine e.summable_iff.mp (hprod_sum.congr fun ⟨m, h'⟩ ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Fin.prod_univ_succ]
    simp [e]

/-- Summability of `(kwwKorobovWeight d α γ h ^ 2)⁻¹` for arbitrary `1 < α` and positive weights
`γ : Fin d → ℝ`. -/
theorem summable_kwwKorobovWeight_inv_sq {d : ℕ} {α : ℝ} (hα : 1 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j : Fin d, 0 < γ j) :
    Summable fun h : Fin d → ℤ ↦ (kwwKorobovWeight d α γ h ^ 2)⁻¹ := by
  have hfac : ∀ h : Fin d → ℤ,
      (kwwKorobovWeight d α γ h ^ 2)⁻¹ =
        ∏ j : Fin d, (korobovUnivariateWeight (α / 2) (γ j) (h j) ^ 2)⁻¹ := fun h ↦ by
    rw [kwwKorobovWeight_inv_sq hγ α h]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [korobovUnivariateWeight_inv_sq (hγ j) (α / 2) (h j)]
      ring_nf
  exact (summable_prod_korobovUnivariate d hα hγ).congr fun h ↦ (hfac h).symm

/-- `Fact` witness for positivity of `kwwKorobovWeight d α γ h ^ 2` when `∀ j, 0 < γ j`. -/
theorem factKwwKorobovPos {d : ℕ} (α : ℝ) {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) :
    Fact (∀ h : Fin d → ℤ, 0 < kwwKorobovWeight d α γ h ^ 2) :=
  ⟨fun h ↦ sq_pos_of_pos (kwwKorobovWeight_pos hγ α h)⟩

/-- `Fact` witness for summability of `(kwwKorobovWeight d α γ h ^ 2)⁻¹` for `1 < α` and
`∀ j, 0 < γ j`. -/
theorem factKwwKorobovSum {d : ℕ} {α : ℝ} (hα : 1 < α) {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) :
    Fact (Summable fun h : Fin d → ℤ ↦ (kwwKorobovWeight d α γ h ^ 2)⁻¹) :=
  ⟨summable_kwwKorobovWeight_inv_sq hα hγ⟩

/-- **Remark 5.3 (`main.tex:1503-1524`, product weights)**: for `α > 1` and product weight sequence
`1 ≥ g 0 ≥ g 1 ≥ ... > 0`, the KWW Korobov space `KwwKorobovSpace d α (fun j ↦ g j.1)` satisfies
the exact `ALG-SPT` and `ALG-PT` equivalences under both `Λ^all` and `Λ^std` and both `abs` and
`nor`. -/
theorem remark5_4_kwwKorobov_algSPT_pt_iff {α : ℝ} (hα : 1 < α) {g : ℕ → ℝ}
    (hg0 : g 0 ≤ 1) (hg_anti : Antitone g) (hg_pos : ∀ j, 0 < g j) :
    let γ : (d : ℕ) → Fin d → ℝ := fun _ j ↦ g j.1
    let nKww : InfoClass → ErrorCriterion → ℕ → ℝ → ℕ := fun Λ star d ε ↦
      let _ := factKwwKorobovPos α (fun j : Fin d ↦ hg_pos j.1)
      let _ := factKwwKorobovSum hα (fun j : Fin d ↦ hg_pos j.1)
      infoComplexity
        (fun n ↦ minWorstCaseErr ℂ (KwwKorobovSpace d α (γ d)) (UnitAddTorus (Fin d))
          (periodicEmbeddingInfty d (kwwKorobovWeight d α (γ d))) n Λ)
        star (initialErr ℂ (periodicEmbeddingInfty d (kwwKorobovWeight d α (γ d)))) ε
    ∀ (Λ : InfoClass) (star : ErrorCriterion),
      (IsAlgSPT (nKww Λ star) ↔
        (1 : EReal) < Filter.liminf
          (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop) ∧
      (IsAlgPT (nKww Λ star) ↔
        (1 : EReal) < Filter.liminf
          (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop) := by
  intro γ nKww Λ star
  let _ : ∀ d, Fact (∀ h : Fin d → ℤ, 0 < kwwKorobovWeight d α (γ d) h ^ 2) := fun d ↦
    factKwwKorobovPos α (fun j : Fin d ↦ hg_pos j.1)
  let _ : ∀ d, Fact (Summable fun h : Fin d → ℤ ↦ (kwwKorobovWeight d α (γ d) h ^ 2)⁻¹) :=
    fun d ↦ factKwwKorobovSum hα (fun j : Fin d ↦ hg_pos j.1)
  let ω : (d : ℕ) → (Fin d → ℤ) → ℝ := fun d ↦ kwwKorobovWeight d α (γ d)
  let w : ℕ → ℤ → ℝ := fun j m ↦ (korobovUnivariateWeight (α / 2) (g j) m ^ 2)⁻¹
  obtain ⟨τ₀, C₀, hw_nn, hw0, hw1, hwm1, hw_le, hτ0, hτ1, hw_tau, hw_prod_kor⟩ :=
    korobovParams_productHyp_of hg_pos (by linarith : 1 / 2 < α / 2) monotone_const
  have hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j) := fun d h ↦ by
    dsimp [ω, γ]
    rw [kwwKorobovWeight_eq_korobovWeight d α g h]
    exact hw_prod_kor d h
  have h1 := product_algSPT_pt_iff ω w g τ₀ C₀ hg0 hg_anti hg_pos
    hw_nn hw0 hw1 hwm1 hw_le hτ0 hτ1 hw_tau hw_prod
  have hprod_eq : prodWorstAll ω star = nKww .all star :=
    funext₂ fun d ε ↦ prodWorstAll_def ω star d ε
  have h24 := thm2_4_periodic_tractability star ω
  have h_all :
      (IsAlgSPT (nKww .all star) ↔
        (1 : EReal) < Filter.liminf
          (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop) ∧
      (IsAlgPT (nKww .all star) ↔
        (1 : EReal) < Filter.liminf
          (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop) := by
    rw [← hprod_eq]
    cases star with
    | abs => exact ⟨h1.1, h1.2.2.1⟩
    | nor => exact ⟨h1.2.1, h1.2.2.2⟩
  cases Λ with
  | all => exact h_all
  | std => exact ⟨h24.1.symm.trans h_all.1, h24.2.1.symm.trans h_all.2⟩

/-- **Remark 5.3 (`main.tex:1503-1524`, general dimension-dependent weights)**: for `1 < α` and
any dimension-dependent positive KWW weights `γ : (d : ℕ) → Fin d → ℝ`, Theorem 2.4 equates all
twelve algebraic and exponential tractability notions and both `SPT` exponents between
$\Lambda^{\mathrm{all}}$ and $\Lambda^{\mathrm{std}}$ on `KwwKorobovSpace d α (γ d)`. -/
theorem remark5_4_kwwKorobov_tractability_all_iff_std {α : ℝ} (hα : 1 < α)
    (γ : (d : ℕ) → Fin d → ℝ) (hγ_pos : ∀ d j, 0 < γ d j) (star : ErrorCriterion) :
    let nAll : ℕ → ℝ → ℕ := fun d ε ↦
      let _ := factKwwKorobovPos α (hγ_pos d)
      let _ := factKwwKorobovSum hα (hγ_pos d)
      infoComplexity
        (fun n ↦ minWorstCaseErr ℂ (KwwKorobovSpace d α (γ d)) (UnitAddTorus (Fin d))
          (periodicEmbeddingInfty d (kwwKorobovWeight d α (γ d))) n InfoClass.all)
        star (initialErr ℂ (periodicEmbeddingInfty d (kwwKorobovWeight d α (γ d)))) ε
    let nStd : ℕ → ℝ → ℕ := fun d ε ↦
      let _ := factKwwKorobovPos α (hγ_pos d)
      let _ := factKwwKorobovSum hα (hγ_pos d)
      infoComplexity
        (fun n ↦ minWorstCaseErr ℂ (KwwKorobovSpace d α (γ d)) (UnitAddTorus (Fin d))
          (periodicEmbeddingInfty d (kwwKorobovWeight d α (γ d))) n InfoClass.std)
        star (initialErr ℂ (periodicEmbeddingInfty d (kwwKorobovWeight d α (γ d)))) ε
    (IsAlgSPT nAll ↔ IsAlgSPT nStd) ∧
    (IsAlgPT nAll ↔ IsAlgPT nStd) ∧
    (IsAlgQPT nAll ↔ IsAlgQPT nStd) ∧
    (IsAlgWT nAll ↔ IsAlgWT nStd) ∧
    (∀ s t : ℝ, 0 < s → 0 < t → (IsAlgSTWT nAll s t ↔ IsAlgSTWT nStd s t)) ∧
    (IsAlgUWT nAll ↔ IsAlgUWT nStd) ∧
    (IsExpSPT nAll ↔ IsExpSPT nStd) ∧
    (IsExpPT nAll ↔ IsExpPT nStd) ∧
    (IsExpQPT nAll ↔ IsExpQPT nStd) ∧
    (IsExpWT nAll ↔ IsExpWT nStd) ∧
    (∀ s t : ℝ, 0 < s → 0 < t → (IsExpSTWT nAll s t ↔ IsExpSTWT nStd s t)) ∧
    (IsExpUWT nAll ↔ IsExpUWT nStd) ∧
    algSPTExponent nAll = algSPTExponent nStd ∧
    expSPTExponent nAll = expSPTExponent nStd := by
  let _ : ∀ d, Fact (∀ h : Fin d → ℤ, 0 < kwwKorobovWeight d α (γ d) h ^ 2) :=
    fun d ↦ factKwwKorobovPos α (hγ_pos d)
  let _ : ∀ d, Fact (Summable fun h : Fin d → ℤ ↦ (kwwKorobovWeight d α (γ d) h ^ 2)⁻¹) :=
    fun d ↦ factKwwKorobovSum hα (hγ_pos d)
  exact thm2_4_periodic_tractability star (fun d ↦ kwwKorobovWeight d α (γ d))

end Remark54

end Papers.arxiv_2304_14748
