module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Faulhuber, Stefan Steinerberger,
   "Maximal Polarization for Periodic Configurations on the Real Line", arXiv:2305.01532,
   https://arxiv.org/abs/2305.01532v2, DOI: https://doi.org/10.1093/imrn/rnae003. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01532.PartOneFourier

/-!
# Small-`n` Polarization and Shifting One Point (`arXiv:2305.01532`, Section 6)

This module formalizes Section 6 (`polarization_final_arxiv.tex:932-953`, small `$n$`, shifting
one point, and unconditional `$n = 2$` maximal polarization) of Faulhuber and Steinerberger
(*Maximal polarization for periodic configurations on the real line*, IMRN 2024,
`arXiv:2305.01532v2`):

1. **Shifting one point**: `shiftFirstPointConfig`, strict decrease of `minCircleThetaSum` for
   `$2 \le n$` and `$x_1 \in (0, 1)$` (`minCircleThetaSum_shiftFirstPointConfig_lt`), and
   maximal-polarization characterization iff `$x_1 = 0$` (equivalently equispaced) on
   `UnitAddCircle`, `realGaussSum`, and `periodicConfig`.
2. **Unconditional `$n = 2$` maximal polarization and `$n = 1$` translation invariance**: Global
   `$n = 2$` maximal polarization (`circleThetaSum_min_maximized_fin_two`,
   `realGaussSum_min_maximized_fin_two`, `periodicConfig_min_maximized_fin_two`) and the `$n = 1$`
   translation-invariance witnesses (`shiftFirstPoint_fin_one_eq`,
   `not_shiftFirstPoint_iff_fin_one`, `shiftFirstPoint_realGaussSum_fin_one_eq`,
   `shiftFirstPoint_periodicConfig_fin_one_eq`,
   `not_shiftFirstPoint_periodicConfig_iff_fin_one`).

All declarations in this module hold unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_01532.shiftFirstPointConfig`,
  `Papers.arxiv_2305_01532.minCircleThetaSum_shiftFirstPointConfig_lt`,
  `Papers.arxiv_2305_01532.isEquispaced_shiftFirstPointConfig_iff`,
  `Papers.arxiv_2305_01532.shiftFirstPoint_circleThetaSum_max_min_iff`,
  `Papers.arxiv_2305_01532.shiftFirstPoint_realGaussSum_max_min_iff`,
  `Papers.arxiv_2305_01532.shiftFirstPoint_periodicConfig_max_min_iff`.
* `Papers.arxiv_2305_01532.circleThetaSum_min_maximized_fin_two`,
  `Papers.arxiv_2305_01532.realGaussSum_min_maximized_fin_two`,
  `Papers.arxiv_2305_01532.periodicConfig_min_maximized_fin_two`,
  `Papers.arxiv_2305_01532.shiftFirstPoint_fin_one_eq`,
  `Papers.arxiv_2305_01532.not_shiftFirstPoint_iff_fin_one`,
  `Papers.arxiv_2305_01532.shiftFirstPoint_realGaussSum_fin_one_eq`,
  `Papers.arxiv_2305_01532.shiftFirstPoint_periodicConfig_fin_one_eq`,
  `Papers.arxiv_2305_01532.not_shiftFirstPoint_periodicConfig_iff_fin_one`.

## Source correspondence

* `polarization_final_arxiv.tex`:
  * Section 1 (`polarization_final_arxiv.tex:154`) and Section 6
    (`polarization_final_arxiv.tex:933`): `circleThetaSum_min_maximized_fin_two`,
    `realGaussSum_min_maximized_fin_two`, `periodicConfig_min_maximized_fin_two`.
  * Section 6, Lemma 6.1 (`polarization_final_arxiv.tex:934-953`): `shiftFirstPointConfig`,
    `minCircleThetaSum_shiftFirstPointConfig_lt`, `isEquispaced_shiftFirstPointConfig_iff`,
    `shiftFirstPoint_circleThetaSum_max_min_iff`, `shiftFirstPoint_realGaussSum_max_min_iff`,
    `shiftFirstPoint_periodicConfig_max_min_iff`, `shiftFirstPoint_fin_one_eq`,
    `not_shiftFirstPoint_iff_fin_one`, `shiftFirstPoint_realGaussSum_fin_one_eq`,
    `shiftFirstPoint_periodicConfig_fin_one_eq`, `not_shiftFirstPoint_periodicConfig_iff_fin_one`.

## Formalization Notes

* In Section 6 (Lemma 6.1, `polarization_final_arxiv.tex:934-936`), fixing `$x_k = (k - 1) / n$`
  for `$k = 2, \ldots, n$` and varying `$x_1 \in [0, 1)$` implicitly assumes `$2 \le n$`: when
  `$n = 1$`, no reference points are fixed to break translation invariance, so every
  `$x_1 \in [0, 1)$` achieves the same polarization minimum as `$x_1 = 0$`
  (`shiftFirstPoint_fin_one_eq`, `not_shiftFirstPoint_iff_fin_one`,
  `shiftFirstPoint_periodicConfig_fin_one_eq`, `not_shiftFirstPoint_periodicConfig_iff_fin_one`).
  Also, at `$n = 2$` the open intervals `$(0, 1 - 1/n)$` and `$(1/n, 1)$` in lines 950–952 omit
  the coalesced midpoint `$x_1 = 1/2$`, which is treated directly in
  `minCircleThetaSum_shiftFirstPointConfig_lt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_01532

private lemma minCircleThetaSum_eq_of_isEquispaced (α : ℝ) {n : ℕ}
    {x : Fin n → UnitAddCircle} (hx : AddCircle.IsEquispaced x) :
    minCircleThetaSum α x = minCircleThetaSum α (fun j ↦ (realGrid n j : UnitAddCircle)) := by
  obtain ⟨σ, z, hσ⟩ := (AddCircle.isEquispaced_def x).mp hx
  have hfun : x ∘ σ = fun j : Fin n ↦ (realGrid n j : UnitAddCircle) + z := by
    ext j; simp [hσ j, realGrid_def]
  rw [← minCircleThetaSum_comp_equiv α x σ, hfun, minCircleThetaSum_add_const]

/-- Configuration placing the first point at `x₁` and the remaining points at `j / n`. -/
def shiftFirstPointConfig (n : ℕ) (x₁ : ℝ) : Fin n → ℝ :=
  fun j ↦ if (j : ℕ) = 0 then x₁ else (j : ℝ) / n

/-- Definitional unfolding of `shiftFirstPointConfig`. -/
theorem shiftFirstPointConfig_def (n : ℕ) (x₁ : ℝ) :
    shiftFirstPointConfig n x₁ = fun j : Fin n ↦ if (j : ℕ) = 0 then x₁ else (j : ℝ) / n := by
  rfl

private lemma shiftFirstPointConfig_apply (n : ℕ) (x₁ : ℝ) (j : Fin n) :
    shiftFirstPointConfig n x₁ j = if (j : ℕ) = 0 then x₁ else (j : ℝ) / n := rfl

/-- Evaluation of `shiftFirstPointConfig` at index `0`. -/
@[simp]
theorem shiftFirstPointConfig_zero (n : ℕ) [NeZero n] (x₁ : ℝ) :
    shiftFirstPointConfig n x₁ 0 = x₁ := by simp [shiftFirstPointConfig_apply]

/-- Evaluation of `shiftFirstPointConfig` at any nonzero index `(j : ℕ) ≠ 0`. -/
@[simp]
theorem shiftFirstPointConfig_of_ne_zero {n : ℕ} (x₁ : ℝ) {j : Fin n} (hj : (j : ℕ) ≠ 0) :
    shiftFirstPointConfig n x₁ j = (j : ℝ) / n := by simp [shiftFirstPointConfig_apply, hj]

/-- At `x₁ = 0`, `shiftFirstPointConfig n 0` coincides with `realGrid n`. -/
@[simp]
theorem shiftFirstPointConfig_zero_eq_realGrid (n : ℕ) :
    shiftFirstPointConfig n 0 = realGrid n := by
  ext j; rw [shiftFirstPointConfig_apply, realGrid_def]; split_ifs with hj <;> simp [hj]

private lemma circleThetaSum_shiftFirstPointConfig_sub_realGrid (α : ℝ) {n : ℕ} (hn : 0 < n)
    (x₁ : ℝ) (y : UnitAddCircle) :
    circleThetaSum α (fun j ↦ (shiftFirstPointConfig n x₁ j : UnitAddCircle)) y -
        circleThetaSum α (fun j ↦ (realGrid n j : UnitAddCircle)) y =
      AddCircle.periodicTheta α (y - (x₁ : UnitAddCircle)) - AddCircle.periodicTheta α y := by
  let j₀ : Fin n := ⟨0, hn⟩
  simp only [circleThetaSum_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have htail :
      (∑ j ∈ Finset.univ.erase j₀,
        AddCircle.periodicTheta α (y - (shiftFirstPointConfig n x₁ j : UnitAddCircle))) =
      ∑ j ∈ Finset.univ.erase j₀,
        AddCircle.periodicTheta α (y - (realGrid n j : UnitAddCircle)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_ne : (j : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
    rw [shiftFirstPointConfig_of_ne_zero x₁ hj_ne, realGrid_def]
  have hj₀_shift : shiftFirstPointConfig n x₁ j₀ = x₁ := by simp [shiftFirstPointConfig_apply, j₀]
  have hj₀_grid : (realGrid n j₀ : UnitAddCircle) = 0 := by simp [realGrid_def, j₀]
  rw [htail, hj₀_shift, hj₀_grid, sub_zero]; ring

/-- Strict decrease of `minCircleThetaSum` when shifting one point away from `0` for `2 ≤ n` and
`x₁ ∈ (0, 1)`. -/
theorem minCircleThetaSum_shiftFirstPointConfig_lt {α : ℝ} (hα : 0 < α) {n : ℕ}
    (hn : 2 ≤ n) {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Ioo (0 : ℝ) 1) :
    minCircleThetaSum α (fun j ↦ (shiftFirstPointConfig n x₁ j : UnitAddCircle)) <
      minCircleThetaSum α (fun j ↦ (realGrid n j : UnitAddCircle)) := by
  have hn_pos : 0 < n := by omega
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  let x₀ : ℝ := 1 / (2 * (n : ℝ))
  have hx₀_nonneg : 0 ≤ x₀ := by positivity
  have hx₀_lt_half : x₀ < 1 / 2 := by
    dsimp [x₀]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have h2x₀ : 2 * x₀ = 1 / (n : ℝ) := by dsimp [x₀]; field_simp [hn_ne]
  have hmid_step (ℓ : ℤ)
      (hlt : AddCircle.periodicTheta α
          ((((((ℓ : ℝ) + 1 / 2) / n : ℝ) : UnitAddCircle) - (x₁ : UnitAddCircle))) <
        AddCircle.periodicTheta α ((((ℓ : ℝ) + 1 / 2) / n : ℝ) : UnitAddCircle)) :
      minCircleThetaSum α (fun j ↦ (shiftFirstPointConfig n x₁ j : UnitAddCircle)) <
        minCircleThetaSum α (fun j ↦ (realGrid n j : UnitAddCircle)) := by
    let ym : UnitAddCircle := ((((ℓ : ℝ) + 1 / 2) / n : ℝ) : UnitAddCircle)
    have hdiff := circleThetaSum_shiftFirstPointConfig_sub_realGrid α hn_pos x₁ ym
    exact (minCircleThetaSum_le hα _ ym).trans_lt ((by linarith :
      circleThetaSum α (fun j ↦ (shiftFirstPointConfig n x₁ j : UnitAddCircle)) ym <
        circleThetaSum α (fun j ↦ (realGrid n j : UnitAddCircle)) ym).trans_eq
      (minCircleThetaSum_equispaced_eq_midpoint_int hα hn_pos ℓ).symm)
  by_cases hcase1 : x₁ < 1 - 1 / (n : ℝ)
  · refine hmid_step (-1) ?_
    have hy_eq : (((((-1 : ℤ) : ℝ) + 1 / 2) / n : ℝ) : UnitAddCircle) =
        ((-x₀ : ℝ) : UnitAddCircle) := by
      dsimp [x₀]; congr 1; push_cast; field_simp [hn_ne]; ring
    rw [hy_eq, ← AddCircle.coe_sub, AddCircle.periodicTheta_coe, AddCircle.periodicTheta_coe,
      show -x₀ - x₁ = -(x₀ + x₁) by ring, Real.periodicTheta_neg, Real.periodicTheta_neg]
    exact Real.periodicTheta_lt_of_mem_Ioo hα hx₀_nonneg hx₀_lt_half
      (by linarith [hx₁.1]) (by linarith [h2x₀])
  · by_cases hcase2 : 1 / (n : ℝ) < x₁
    · refine hmid_step 0 ?_
      have hy_eq : (((((0 : ℤ) : ℝ) + 1 / 2) / n : ℝ) : UnitAddCircle) =
          ((x₀ : ℝ) : UnitAddCircle) := by
        dsimp [x₀]; congr 1; push_cast; field_simp [hn_ne]; ring
      rw [hy_eq, ← AddCircle.coe_sub, AddCircle.periodicTheta_coe, AddCircle.periodicTheta_coe,
        show x₀ - x₁ = -(x₁ - x₀) by ring, Real.periodicTheta_neg]
      exact Real.periodicTheta_lt_of_mem_Ioo hα hx₀_nonneg hx₀_lt_half
        (by linarith [h2x₀]) (by linarith [hx₁.2])
    · push Not at hcase1 hcase2
      have hn_le_two : (n : ℝ) ≤ 2 :=
        (one_div_le_one_div (by positivity) (by positivity)).mp
          (by linarith : (1 : ℝ) / 2 ≤ 1 / n)
      have hn_eq : n = 2 := le_antisymm (by exact_mod_cast hn_le_two) hn
      subst hn_eq
      have hx₁_eq : x₁ = 1 / 2 := by norm_num at hcase1 hcase2; linarith
      subst hx₁_eq
      have hshift_at_zero :
          circleThetaSum α (fun j ↦ (shiftFirstPointConfig 2 (1 / 2) j : UnitAddCircle)) 0 =
            2 * Real.periodicTheta α (1 / 2) := by
        rw [circleThetaSum_def, Fin.sum_univ_two]
        have h0 : shiftFirstPointConfig 2 (1 / 2) 0 = 1 / 2 := by simp
        have h1 : shiftFirstPointConfig 2 (1 / 2) 1 = 1 / 2 := by
          norm_num [shiftFirstPointConfig_apply]
        rw [h0, h1, zero_sub, ← AddCircle.coe_neg, AddCircle.periodicTheta_coe,
          Real.periodicTheta_neg]; ring
      have hgrid_min :
          minCircleThetaSum α (fun j ↦ (realGrid 2 j : UnitAddCircle)) =
            2 * Real.periodicTheta α (1 / 4) := by
        rw [minCircleThetaSum_equispaced_eq_midpoint_int hα (by omega) 0, circleThetaSum_def,
          Fin.sum_univ_two]
        have hm : (((((0 : ℤ) : ℝ) + 1 / 2) / (2 : ℕ) : ℝ)) = 1 / 4 := by norm_num
        have hr0 : realGrid 2 0 = 0 := by norm_num [realGrid_def]
        have hr1 : realGrid 2 1 = 1 / 2 := by norm_num [realGrid_def]
        rw [hm, hr0, hr1, ← AddCircle.coe_sub, ← AddCircle.coe_sub, AddCircle.periodicTheta_coe,
          AddCircle.periodicTheta_coe, sub_zero, show (1 / 4 : ℝ) - 1 / 2 = -(1 / 4) by norm_num,
          Real.periodicTheta_neg]; ring
      have hlt_theta : Real.periodicTheta α (1 / 2) < Real.periodicTheta α (1 / 4) :=
        Real.periodicTheta_strictAntiOn_Icc_half hα
          ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
      exact (minCircleThetaSum_le hα _ 0).trans_lt
        ((hshift_at_zero.trans_lt (by linarith)).trans_eq hgrid_min.symm)

/-- For `2 ≤ n` and `x₁ ∈ [0, 1)`, `shiftFirstPointConfig n x₁` projects to an equispaced
configuration on `UnitAddCircle` if and only if `x₁ = 0`. -/
theorem isEquispaced_shiftFirstPointConfig_iff {n : ℕ} (hn : 2 ≤ n) {x₁ : ℝ}
    (hx₁ : x₁ ∈ Set.Ico (0 : ℝ) 1) :
    AddCircle.IsEquispaced (fun j ↦ (shiftFirstPointConfig n x₁ j : UnitAddCircle)) ↔
      x₁ = 0 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_contra hx0
    have hlt := minCircleThetaSum_shiftFirstPointConfig_lt one_pos hn
      ⟨lt_of_le_of_ne hx₁.1 (Ne.symm hx0), hx₁.2⟩
    exact hlt.ne (minCircleThetaSum_eq_of_isEquispaced 1 hx)
  · rintro rfl; rw [shiftFirstPointConfig_zero_eq_realGrid]; exact isEquispaced_coe_realGrid n

/-- Shifting one point on `UnitAddCircle`: for `0 < α`, `2 ≤ n`, and `x₁ ∈ [0, 1)`,
`minCircleThetaSum α (shiftFirstPointConfig n x₁)` is bounded above by the equispaced minimum,
with equality if and only if `x₁ = 0`. -/
theorem shiftFirstPoint_circleThetaSum_max_min_iff {α : ℝ} (hα : 0 < α) {n : ℕ}
    (hn : 2 ≤ n) {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Ico (0 : ℝ) 1) :
    minCircleThetaSum α (fun j ↦ (shiftFirstPointConfig n x₁ j : UnitAddCircle)) ≤
      minCircleThetaSum α (fun j ↦ (realGrid n j : UnitAddCircle)) ∧
    (minCircleThetaSum α (fun j ↦ (shiftFirstPointConfig n x₁ j : UnitAddCircle)) =
      minCircleThetaSum α (fun j ↦ (realGrid n j : UnitAddCircle)) ↔ x₁ = 0) := by
  rcases eq_or_lt_of_le hx₁.1 with rfl | hx₁_pos
  · simp
  · have hlt := minCircleThetaSum_shiftFirstPointConfig_lt hα hn ⟨hx₁_pos, hx₁.2⟩
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun h0 ↦ absurd h0 hx₁_pos.ne'⟩⟩

/-- Shifting one point for unit-period Gaussian sums `minRealGaussSum 1 α`: for `0 < α`,
`2 ≤ n`, and `x₁ ∈ [0, 1)`, `minRealGaussSum 1 α (shiftFirstPointConfig n x₁)` is bounded above
by `minRealGaussSum 1 α (realGrid n)`, with equality if and only if `x₁ = 0`. -/
theorem shiftFirstPoint_realGaussSum_max_min_iff {α : ℝ} (hα : 0 < α) {n : ℕ}
    (hn : 2 ≤ n) {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Ico (0 : ℝ) 1) :
    minRealGaussSum 1 α (shiftFirstPointConfig n x₁) ≤ minRealGaussSum 1 α (realGrid n) ∧
    (minRealGaussSum 1 α (shiftFirstPointConfig n x₁) =
      minRealGaussSum 1 α (realGrid n) ↔ x₁ = 0) := by
  have hc : 0 < 1 / ((1 : ℝ) * Real.sqrt α) := by positivity
  have hα' : 0 < 1 / (α * (1 : ℝ) ^ 2) := by positivity
  rw [minRealGaussSum_eq_mul_minCircleThetaSum one_pos hα,
    minRealGaussSum_eq_mul_minCircleThetaSum one_pos hα]
  simp only [div_one]
  have hcircle := shiftFirstPoint_circleThetaSum_max_min_iff hα' hn hx₁
  exact ⟨mul_le_mul_of_nonneg_left hcircle.1 hc.le, (mul_right_inj' hc.ne').trans hcircle.2⟩

private lemma sInf_periodicConfig_eq_minRealGaussSum {P α : ℝ} (hP : 0 < P) (hα : 0 < α)
    {n : ℕ} {x : Fin n → ℝ} (hx_mem : ∀ j, x j ∈ Set.Ico (0 : ℝ) 1)
    (hx_inj : Function.Injective x) :
    sInf (Set.range fun y ↦ ∑' γ : periodicConfig P x, phiGauss α (y - γ)) =
      minRealGaussSum P α (fun j ↦ P * x j) := by
  rw [minRealGaussSum_def]; simp_rw [tsum_periodicConfig_eq_realGaussSum hP hα hx_mem hx_inj]

/-- Shifting one point for unit-period point-set configurations `periodicConfig 1`: for `0 < α`,
`2 ≤ n`, and `x₁ ∈ [0, 1)`, the infimum of the Gaussian sum over
`periodicConfig 1 (shiftFirstPointConfig n x₁)` is maximized if and only if `x₁ = 0`. -/
theorem shiftFirstPoint_periodicConfig_max_min_iff {α : ℝ} (hα : 0 < α) {n : ℕ}
    (hn : 2 ≤ n) {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Ico (0 : ℝ) 1) :
    sInf (Set.range fun y ↦
        ∑' γ : periodicConfig 1 (shiftFirstPointConfig n x₁), phiGauss α (y - γ)) ≤
      sInf (Set.range fun y ↦ ∑' γ : periodicConfig 1 (realGrid n), phiGauss α (y - γ)) ∧
    (sInf (Set.range fun y ↦
        ∑' γ : periodicConfig 1 (shiftFirstPointConfig n x₁), phiGauss α (y - γ)) =
      sInf (Set.range fun y ↦
        ∑' γ : periodicConfig 1 (realGrid n), phiGauss α (y - γ)) ↔ x₁ = 0) := by
  classical
  have hn_pos : 0 < n := by omega
  have hgrid_eq :
      sInf (Set.range fun y ↦ ∑' γ : periodicConfig 1 (realGrid n), phiGauss α (y - γ)) =
        minRealGaussSum 1 α (realGrid n) := by
    simpa only [one_mul] using sInf_periodicConfig_eq_minRealGaussSum one_pos hα
      (realGrid_mem_Ico hn_pos) (realGrid_injective n)
  have hmem_shift (j : Fin n) : shiftFirstPointConfig n x₁ j ∈ Set.Ico (0 : ℝ) 1 := by
    rw [shiftFirstPointConfig_apply]
    split_ifs with hj
    · exact hx₁
    · simpa only [← realGrid_def] using realGrid_mem_Ico hn_pos j
  by_cases hgrid_hit : ∃ m : Fin n, (m : ℕ) ≠ 0 ∧ x₁ = realGrid n m
  · obtain ⟨m, hm_ne, rfl⟩ := hgrid_hit
    have hm_pos : 0 < realGrid n m := by
      rw [realGrid_def]; have : 0 < (m : ℕ) := Nat.pos_of_ne_zero hm_ne; positivity
    have hsub : periodicConfig 1 (shiftFirstPointConfig n (realGrid n m)) ⊆
        periodicConfig 1 (realGrid n) := by
      intro γ hγ; rw [mem_periodicConfig] at hγ ⊢
      obtain ⟨k_idx, k, rfl⟩ := hγ
      by_cases hk0 : (k_idx : ℕ) = 0
      · exact ⟨m, k, by simp [shiftFirstPointConfig_apply, hk0]⟩
      · exact ⟨k_idx, k, by rw [shiftFirstPointConfig_of_ne_zero _ hk0, realGrid_def]⟩
    have h0_mem : (0 : ℝ) ∈ periodicConfig 1 (realGrid n) := by
      rw [mem_periodicConfig]; exact ⟨⟨0, hn_pos⟩, 0, by simp [realGrid_def]⟩
    have h0_not_mem : (0 : ℝ) ∉ periodicConfig 1 (shiftFirstPointConfig n (realGrid n m)) := by
      rw [mem_periodicConfig]; rintro ⟨j, k, hk⟩
      have hpos_j : 0 < shiftFirstPointConfig n (realGrid n m) j := by
        rw [shiftFirstPointConfig_apply]
        split_ifs with hj
        · exact hm_pos
        · have : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj; positivity
      have hlt_j : shiftFirstPointConfig n (realGrid n m) j < 1 := (hmem_shift j).2
      rcases le_or_gt k (-1) with hk_le | hk_gt
      · linarith [show (k : ℝ) ≤ -1 by exact_mod_cast hk_le]
      · linarith [show (0 : ℝ) ≤ k by exact_mod_cast (by omega : (0 : ℤ) ≤ k)]
    obtain ⟨y₀, hy₀⟩ := exists_eq_minRealGaussSum one_pos hα (realGrid n)
    have hsum_T : Summable (fun γ : periodicConfig 1 (realGrid n) ↦ phiGauss α (y₀ - γ)) :=
      summable_periodicConfig_phiGauss one_pos hα (realGrid_mem_Ico hn_pos)
        (realGrid_injective n) y₀
    have hsum_S := hsum_T.comp_injective (Set.inclusion_injective hsub)
    let γ₀ : periodicConfig 1 (realGrid n) := ⟨0, h0_mem⟩
    let g' : periodicConfig 1 (realGrid n) → ℝ :=
      fun γ ↦ if γ = γ₀ then 0 else phiGauss α (y₀ - γ)
    have hg'_sum : Summable g' := Summable.of_nonneg_of_le
      (fun γ ↦ by dsimp [g']; split_ifs <;> [exact le_rfl; exact (phiGauss_pos α _).le])
      (fun γ ↦ by dsimp [g']; split_ifs <;> [exact (phiGauss_pos α _).le; exact le_rfl]) hsum_T
    have hle_ite : (∑' γ : periodicConfig 1 (shiftFirstPointConfig n (realGrid n m)),
          phiGauss α (y₀ - γ)) ≤ ∑' γ : periodicConfig 1 (realGrid n), g' γ := by
      refine Summable.tsum_le_tsum_of_inj (Set.inclusion hsub) (Set.inclusion_injective hsub)
        (fun γ _ ↦ by dsimp [g']; split_ifs <;> [exact le_rfl; exact (phiGauss_pos α _).le])
        (fun γ ↦ ?_) hsum_S hg'_sum
      have hne : Set.inclusion hsub γ ≠ γ₀ := fun h ↦ by
        have hval : (γ : ℝ) = 0 := Subtype.ext_iff.mp h; exact h0_not_mem (hval ▸ γ.2)
      simp [g', hne]
    have htsum_lt :
        (∑' γ : periodicConfig 1 (shiftFirstPointConfig n (realGrid n m)),
            phiGauss α (y₀ - γ)) < ∑' γ : periodicConfig 1 (realGrid n), phiGauss α (y₀ - γ) := by
      rw [hsum_T.tsum_eq_add_tsum_ite γ₀]; linarith [phiGauss_pos α (y₀ - (γ₀ : ℝ))]
    have hbdd_S : BddBelow (Set.range fun y ↦
        ∑' γ : periodicConfig 1 (shiftFirstPointConfig n (realGrid n m)), phiGauss α (y - γ)) :=
      ⟨0, by rintro _ ⟨y, rfl⟩; exact tsum_nonneg fun _ ↦ (phiGauss_pos α _).le⟩
    have hT_eq : (∑' γ : periodicConfig 1 (realGrid n), phiGauss α (y₀ - γ)) =
        sInf (Set.range fun y ↦ ∑' γ : periodicConfig 1 (realGrid n), phiGauss α (y - γ)) := by
      rw [tsum_periodicConfig_eq_realGaussSum one_pos hα (realGrid_mem_Ico hn_pos)
        (realGrid_injective n), show (fun j ↦ (1 : ℝ) * realGrid n j) = realGrid n by simp,
        hy₀, hgrid_eq]
    have hlt_inf := (csInf_le hbdd_S ⟨y₀, rfl⟩).trans_lt (htsum_lt.trans_eq hT_eq)
    exact ⟨hlt_inf.le, ⟨fun heq ↦ absurd heq hlt_inf.ne, fun h0 ↦ absurd h0 hm_pos.ne'⟩⟩
  · push Not at hgrid_hit
    have hinj : Function.Injective (shiftFirstPointConfig n x₁) := by
      intro i j hij
      rw [shiftFirstPointConfig_apply, shiftFirstPointConfig_apply] at hij
      split_ifs at hij with hi hj
      · exact Fin.ext (hi.trans hj.symm)
      · exact absurd (hij.trans (realGrid_def n j).symm) (hgrid_hit j hj)
      · exact absurd (hij.symm.trans (realGrid_def n i).symm) (hgrid_hit i hi)
      · exact realGrid_injective n ((realGrid_def n i).trans (hij.trans (realGrid_def n j).symm))
    have hshift_eq :
        sInf (Set.range fun y ↦
            ∑' γ : periodicConfig 1 (shiftFirstPointConfig n x₁), phiGauss α (y - γ)) =
          minRealGaussSum 1 α (shiftFirstPointConfig n x₁) := by
      simpa only [one_mul] using sInf_periodicConfig_eq_minRealGaussSum one_pos hα hmem_shift hinj
    rw [hshift_eq, hgrid_eq]
    exact shiftFirstPoint_realGaussSum_max_min_iff hα hn hx₁

/-- Unconditional global `n = 2` maximal polarization on `UnitAddCircle` proved under standard
Lean axioms: for all `α > 0` and all `x : Fin 2 → UnitAddCircle`, `minCircleThetaSum α x` is
maximized if and only if `x` is equispaced. -/
theorem circleThetaSum_min_maximized_fin_two {α : ℝ} (hα : 0 < α)
    (x : Fin 2 → UnitAddCircle) :
    minCircleThetaSum α x ≤ minCircleThetaSum α (fun j ↦ (realGrid 2 j : UnitAddCircle)) ∧
    (minCircleThetaSum α x = minCircleThetaSum α (fun j ↦ (realGrid 2 j : UnitAddCircle)) ↔
      AddCircle.IsEquispaced x) := by
  let z : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle) - x 1
  let u₀ : UnitAddCircle := x 0 + z
  let x₁ : ℝ := (AddCircle.equivIco (1 : ℝ) 0 u₀).1
  have hx₁_mem : x₁ ∈ Set.Ico (0 : ℝ) 1 := by
    simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 u₀).2
  have hx₁_coe : (x₁ : UnitAddCircle) = u₀ :=
    AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := u₀)
  have hx_shift : (fun j : Fin 2 ↦ x j + z) =
      fun j : Fin 2 ↦ (shiftFirstPointConfig 2 x₁ j : UnitAddCircle) := by
    ext j; fin_cases j <;> dsimp only
    · simp [hx₁_coe, u₀]
    · change x 1 + z = (shiftFirstPointConfig 2 x₁ 1 : UnitAddCircle)
      rw [show shiftFirstPointConfig 2 x₁ 1 = 1 / 2 by norm_num [shiftFirstPointConfig_apply]]
      dsimp [z]; abel
  rw [← minCircleThetaSum_add_const α x z, ← AddCircle.isEquispaced_add_const x z, hx_shift,
    isEquispaced_shiftFirstPointConfig_iff le_rfl hx₁_mem]
  exact shiftFirstPoint_circleThetaSum_max_min_iff hα le_rfl hx₁_mem

/-- Unconditional global `n = 2` maximal polarization for fixed-density Gaussian sums
`minRealGaussSum` proved under standard Lean axioms. -/
theorem realGaussSum_min_maximized_fin_two {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (x : Fin 2 → ℝ) :
    minRealGaussSum ((2 : ℝ) / δ) α (fun j ↦ ((2 : ℝ) / δ) * x j) ≤
      minRealGaussSum ((2 : ℝ) / δ) α (fun j ↦ ((2 : ℝ) / δ) * realGrid 2 j) ∧
    (minRealGaussSum ((2 : ℝ) / δ) α (fun j ↦ ((2 : ℝ) / δ) * x j) =
      minRealGaussSum ((2 : ℝ) / δ) α (fun j ↦ ((2 : ℝ) / δ) * realGrid 2 j) ↔
        AddCircle.IsEquispaced (fun j ↦ (x j : UnitAddCircle))) := by
  have hP : 0 < (2 : ℝ) / δ := div_pos two_pos hδ
  have hc : 0 < 1 / (((2 : ℝ) / δ) * Real.sqrt α) := by positivity
  have hcancel (z : Fin 2 → ℝ) :
      (fun j ↦ ((((2 : ℝ) / δ) * z j) / ((2 : ℝ) / δ) : UnitAddCircle)) =
        fun j ↦ (z j : UnitAddCircle) := by ext j; rw [mul_div_cancel_left₀ _ hP.ne']
  rw [minRealGaussSum_eq_mul_minCircleThetaSum hP hα,
    minRealGaussSum_eq_mul_minCircleThetaSum hP hα, hcancel x, hcancel (realGrid 2)]
  have hcircle := circleThetaSum_min_maximized_fin_two
    (by positivity : 0 < 1 / (α * ((2 : ℝ) / δ) ^ 2)) (fun j ↦ (x j : UnitAddCircle))
  exact ⟨mul_le_mul_of_nonneg_left hcircle.1 hc.le, (mul_right_inj' hc.ne').trans hcircle.2⟩

/-- Unconditional global `n = 2` maximal polarization over fixed-density periodic configurations
`periodicConfig (2 / δ) x` proved under standard Lean axioms. -/
theorem periodicConfig_min_maximized_fin_two {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    {x : Fin 2 → ℝ} (hx_mem : ∀ j, x j ∈ Set.Ico (0 : ℝ) 1) (hx_inj : Function.Injective x) :
    sInf (Set.range fun y ↦ ∑' γ : periodicConfig ((2 : ℝ) / δ) x, phiGauss α (y - γ)) ≤
      sInf (Set.range fun y ↦
        ∑' γ : periodicConfig ((2 : ℝ) / δ) (realGrid 2), phiGauss α (y - γ)) ∧
    (sInf (Set.range fun y ↦ ∑' γ : periodicConfig ((2 : ℝ) / δ) x, phiGauss α (y - γ)) =
      sInf (Set.range fun y ↦
        ∑' γ : periodicConfig ((2 : ℝ) / δ) (realGrid 2), phiGauss α (y - γ)) ↔
      AddCircle.IsEquispaced (fun j ↦ (x j : UnitAddCircle))) := by
  have hP : 0 < (2 : ℝ) / δ := div_pos two_pos hδ
  rw [sInf_periodicConfig_eq_minRealGaussSum hP hα hx_mem hx_inj,
    sInf_periodicConfig_eq_minRealGaussSum hP hα (realGrid_mem_Ico (by omega))
      (realGrid_injective 2)]
  exact realGaussSum_min_maximized_fin_two hδ hα x

/-- Translation invariance at `n = 1`: every shift `x₁` preserves `minCircleThetaSum` when no
second point is present to fix a reference frame. -/
theorem shiftFirstPoint_fin_one_eq (α x₁ : ℝ) :
    minCircleThetaSum α (fun j ↦ (shiftFirstPointConfig 1 x₁ j : UnitAddCircle)) =
      minCircleThetaSum α (fun j ↦ (realGrid 1 j : UnitAddCircle)) := by
  have hshift : (fun j : Fin 1 ↦ (shiftFirstPointConfig 1 x₁ j : UnitAddCircle)) =
      fun j : Fin 1 ↦ (realGrid 1 j : UnitAddCircle) + (x₁ : UnitAddCircle) := by
    ext j; fin_cases j; simp [realGrid_def]
  rw [hshift, minCircleThetaSum_add_const]

/-- Concrete `n = 1` witness (`x₁ = 1 / 2`) showing that the `x₁ = 0` uniqueness equivalence of
Lemma 6.1 (`polarization_final_arxiv.tex:934-936`) requires `2 ≤ n`. -/
theorem not_shiftFirstPoint_iff_fin_one :
    (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ≠ 0 ∧
      minCircleThetaSum 1 (fun j ↦ (shiftFirstPointConfig 1 (1 / 2) j : UnitAddCircle)) =
        minCircleThetaSum 1 (fun j ↦ (realGrid 1 j : UnitAddCircle)) :=
  ⟨⟨by norm_num, by norm_num⟩, by norm_num, shiftFirstPoint_fin_one_eq 1 (1 / 2)⟩

/-- Translation invariance at `n = 1` for unit-period Gaussian sums `minRealGaussSum 1 α`: every
shift `x₁` preserves `minRealGaussSum 1 α`. -/
theorem shiftFirstPoint_realGaussSum_fin_one_eq {α : ℝ} (hα : 0 < α) (x₁ : ℝ) :
    minRealGaussSum 1 α (shiftFirstPointConfig 1 x₁) =
      minRealGaussSum 1 α (realGrid 1) := by
  rw [minRealGaussSum_eq_mul_minCircleThetaSum one_pos hα,
    minRealGaussSum_eq_mul_minCircleThetaSum one_pos hα]
  simp only [div_one, shiftFirstPoint_fin_one_eq]

/-- Translation invariance at `n = 1` for `1`-periodic point-set configurations
`periodicConfig 1`: every shift `x₁ ∈ [0, 1)` preserves the infimum of `p_α`. -/
theorem shiftFirstPoint_periodicConfig_fin_one_eq {α : ℝ} (hα : 0 < α) {x₁ : ℝ}
    (hx₁ : x₁ ∈ Set.Ico (0 : ℝ) 1) :
    sInf (Set.range fun y ↦
        ∑' γ : periodicConfig 1 (shiftFirstPointConfig 1 x₁), phiGauss α (y - γ)) =
      sInf (Set.range fun y ↦ ∑' γ : periodicConfig 1 (realGrid 1), phiGauss α (y - γ)) := by
  have hx_mem : ∀ j : Fin 1, shiftFirstPointConfig 1 x₁ j ∈ Set.Ico (0 : ℝ) 1 := fun j ↦ by
    fin_cases j; simpa [shiftFirstPointConfig_apply] using hx₁
  have hx_inj : Function.Injective (shiftFirstPointConfig 1 x₁) := fun a b _ ↦ Subsingleton.elim a b
  rw [sInf_periodicConfig_eq_minRealGaussSum one_pos hα hx_mem hx_inj,
    sInf_periodicConfig_eq_minRealGaussSum one_pos hα (realGrid_mem_Ico one_pos)
      (realGrid_injective 1)]
  simpa only [one_mul] using shiftFirstPoint_realGaussSum_fin_one_eq hα x₁

/-- Concrete `n = 1` witness (`x₁ = 1 / 2`) showing that the `x₁ = 0` uniqueness equivalence of
Lemma 6.1 (`polarization_final_arxiv.tex:934-936`) also fails for `periodicConfig 1` (`p_α`)
without `2 ≤ n`. -/
theorem not_shiftFirstPoint_periodicConfig_iff_fin_one :
    (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ≠ 0 ∧
      sInf (Set.range fun y ↦
          ∑' γ : periodicConfig 1 (shiftFirstPointConfig 1 (1 / 2)), phiGauss 1 (y - γ)) =
        sInf (Set.range fun y ↦ ∑' γ : periodicConfig 1 (realGrid 1), phiGauss 1 (y - γ)) :=
  ⟨⟨by norm_num, by norm_num⟩, by norm_num,
    shiftFirstPoint_periodicConfig_fin_one_eq one_pos ⟨by norm_num, by norm_num⟩⟩

end Papers.arxiv_2305_01532
