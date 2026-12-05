module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Patel, Patrick De Leenheer, "On the
   spectral radius properties of a key matrix in periodic impulse control", arXiv:2310.07616,
   https://arxiv.org/abs/2310.07616. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07616.NearZeroPerturbation
public import Papers.arxiv_2310_07616.SpectralRadiusConvexity

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stability Thresholds, Optimal Impulse Periods, and Applications

Formalization of the main stability and optimal-period theorems, the self-promoting unstable
regime, the stable matrix diagonal-negativity and strict-decrease theorem, the Figure 1 concrete
illustrations, and the Section 5.2 soil-transmitted helminth (STH) applications from Swati Patel
and Patrick De Leenheer, *"On the spectral radius properties of a key matrix in periodic impulse
control"* (`arXiv:2310.07616`), under standard Lean axioms.

## Main declarations

* Main stability and optimal-period theorem (Section 4, Theorem `\ref{main-stability}`):
  `Papers.arxiv_2310_07616.existsUnique_stability_threshold`,
  `Papers.arxiv_2310_07616.existsUnique_optimal_period`,
  `Papers.arxiv_2310_07616.existsUnique_threshold_and_optimal_period`,
  `Papers.arxiv_2310_07616.existsUnique_threshold_and_optimal_period_of_existsUnique`,
  `Papers.arxiv_2310_07616.tendsto_impulsiveTrajectory_zero_of_lt_threshold`,
  `Papers.arxiv_2310_07616.existsUnique_threshold_optimal_period_and_stability`.
* Unstable self-promoting case (`A k k > 0`, Section 4, Remark):
  `Papers.arxiv_2310_07616.strictMonoOn_matSpectralRadius_of_pos_diag`,
  `Papers.arxiv_2310_07616.existsUnique_threshold_of_pos_diag_of_lt_one`,
  `Papers.arxiv_2310_07616.tendsto_impulsiveTrajectory_zero_of_pos_diag_of_lt_one`.
* Stable case (Section 4, Lemma `\ref{all-neg}` and Theorem `\ref{main-stability2}`):
  `Papers.arxiv_2310_07616.IsDiagonallySymmetrizable.isUnit_of_largestEigenvalue_neg`,
  `Papers.arxiv_2310_07616.IsDiagonallySymmetrizable.diag_neg_of_largestEigenvalue_neg`,
  `Papers.arxiv_2310_07616.strictAntiOn_matSpectralRadius_of_stable`,
  `Papers.arxiv_2310_07616.matSpectralRadius_lt_one_of_stable`,
  `Papers.arxiv_2310_07616.tendsto_impulsiveTrajectory_zero_of_stable`.
* Figure 1 concrete examples:
  `Papers.arxiv_2310_07616.fig1D`, `Papers.arxiv_2310_07616.fig1ATopLeft`,
  `Papers.arxiv_2310_07616.fig1ABottomLeft`, `Papers.arxiv_2310_07616.fig1ABottomRight`,
  `Papers.arxiv_2310_07616.fig1_topLeft_behavior`,
  `Papers.arxiv_2310_07616.fig1_bottomLeft_behavior`,
  `Papers.arxiv_2310_07616.fig1_bottomRight_behavior`.
* Section 5.2 STH applications:
  `Papers.arxiv_2310_07616.sthRoundworm_stability_and_optimal_period`,
  `Papers.arxiv_2310_07616.sthWhipworm_stability_and_optimal_period`,
  `Papers.arxiv_2310_07616.sthHookworm_stability_and_optimal_period`,
  `Papers.arxiv_2310_07616.sthSpecies_stability_and_optimal_period`.

## Source correspondence

* `Manuscript_arXiv.tex`:
  - Section 4, Theorem `\ref{main-stability}` (lines 527–555):
    `existsUnique_stability_threshold`, `existsUnique_optimal_period`,
    `existsUnique_threshold_and_optimal_period`,
    `existsUnique_threshold_optimal_period_and_stability`.
  - Section 4, Remark (`A_{kk} > 0`, lines 560–578):
    `strictMonoOn_matSpectralRadius_of_pos_diag`,
    `existsUnique_threshold_of_pos_diag_of_lt_one`.
  - Section 4, Lemma `\ref{all-neg}` (lines 582–599):
    `IsDiagonallySymmetrizable.diag_neg_of_largestEigenvalue_neg`.
  - Section 4, Theorem `\ref{main-stability2}` (lines 601–618):
    `strictAntiOn_matSpectralRadius_of_stable`, `matSpectralRadius_lt_one_of_stable`,
    `tendsto_impulsiveTrajectory_zero_of_stable`.
  - Section 4, Figure 1 caption (lines 625–645):
    `fig1D`, `fig1ATopLeft`, `fig1ABottomLeft`, `fig1ABottomRight`,
    `fig1_topLeft_behavior`, `fig1_bottomLeft_behavior`, `fig1_bottomRight_behavior`.
  - Section 5.2.3, STH implications (lines 763–770):
    `sthRoundworm_stability_and_optimal_period`, `sthWhipworm_stability_and_optimal_period`,
    `sthHookworm_stability_and_optimal_period`, `sthSpecies_stability_and_optimal_period`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_07616

open Filter Matrix Polynomial Set Topology
open scoped Matrix

/-! ### 1. Main Stability and Optimal Period Theorem -/

section MainStability

private lemma matSpectralRadius_mul_exp_zero_of_strictMax {N : ℕ}
    {D A : Matrix (Fin N) (Fin N) ℝ} (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i)
    {k : Fin N} (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) :
    matSpectralRadius (D * NormedSpace.exp ((0 : ℝ) • A)) = D k k := by
  rw [zero_smul, NormedSpace.exp_zero, mul_one]
  exact matSpectralRadius_of_isDiag_strictMax hDdiag hDpos hk

private lemma strictConvexOn_threshold_lt_and_gt {f : ℝ → ℝ}
    (hf_conv : StrictConvexOn ℝ (Ici (0 : ℝ)) f) (hf0 : f 0 ≤ 1)
    {τs : ℝ} (hτs_pos : 0 < τs) (hfτs : f τs = 1) :
    (∀ τ ∈ Ioo (0 : ℝ) τs, f τ < 1) ∧ (∀ τ > τs, 1 < f τ) := by
  constructor
  · intro τ hτ
    let a : ℝ := (τs - τ) / τs
    let b : ℝ := τ / τs
    have ha : 0 < a := div_pos (sub_pos.mpr hτ.2) hτs_pos
    have hb : 0 < b := div_pos hτ.1 hτs_pos
    have hab : a + b = 1 := by
      dsimp only [a, b]
      field_simp [hτs_pos.ne']
      ring
    have hcomb : a • (0 : ℝ) + b • τs = τ := by
      dsimp only [a, b]
      rw [smul_zero, zero_add, smul_eq_mul, div_mul_cancel₀ _ hτs_pos.ne']
    have hlt := hf_conv.2 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
      (show τs ∈ Ici 0 from hτs_pos.le) hτs_pos.ne ha hb hab
    rw [hcomb, smul_eq_mul, smul_eq_mul, hfτs, mul_one] at hlt
    have hle : a * f 0 + b ≤ a * 1 + b :=
      add_le_add_left (mul_le_mul_of_nonneg_left hf0 ha.le) b
    linarith
  · intro τ hτ
    have hτ_pos : 0 < τ := hτs_pos.trans hτ
    let a : ℝ := (τ - τs) / τ
    let b : ℝ := τs / τ
    have ha : 0 < a := div_pos (sub_pos.mpr hτ) hτ_pos
    have hb : 0 < b := div_pos hτs_pos hτ_pos
    have hab : a + b = 1 := by
      dsimp only [a, b]
      field_simp [hτ_pos.ne']
      ring
    have hcomb : a • (0 : ℝ) + b • τ = τs := by
      dsimp only [a, b]
      rw [smul_zero, zero_add, smul_eq_mul, div_mul_cancel₀ _ hτ_pos.ne']
    have hlt := hf_conv.2 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
      (show τ ∈ Ici 0 from hτ_pos.le) hτ_pos.ne ha hb hab
    rw [hcomb, smul_eq_mul, smul_eq_mul, hfτs] at hlt
    have hle : a * f 0 + b * f τ ≤ a * 1 + b * f τ :=
      add_le_add_left (mul_le_mul_of_nonneg_left hf0 ha.le) _
    have hmul : b * 1 < b * f τ := by linarith
    exact lt_of_mul_lt_mul_left hmul hb.le

private lemma threshold_unique_of_lt_and_gt {f : ℝ → ℝ} {τs τs' : ℝ}
    (hlt : ∀ τ ∈ Ioo (0 : ℝ) τs, f τ < 1) (hgt : ∀ τ > τs, 1 < f τ)
    (hpos' : 0 < τs') (heq' : f τs' = 1) :
    τs' = τs := by
  rcases lt_trichotomy τs' τs with h1 | h2 | h3
  · exact absurd heq' (hlt τs' ⟨hpos', h1⟩).ne
  · exact h2
  · exact absurd heq' (hgt τs' h3).ne'

/-- **Existence and uniqueness of the stability threshold `τ_s`** for an unstable, nonsingular,
diagonally symmetrizable matrix `A` with `D` positive diagonal in `(0, 1]`, strict maximum at
`k`, and `A k k < 0`: there is a unique `τs > 0` such that `r(D exp (τ A)) < 1` on `(0, τs)`,
`= 1` at `τs`, and `> 1` on `(τs, +∞)`. -/
theorem existsUnique_stability_threshold {N : ℕ} {D A : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDmem : ∀ i : Fin N, D i i ∈ Ioc (0 : ℝ) 1) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) (hA : IsDiagonallySymmetrizable A)
    (hunitA : IsUnit A) (hpos : 0 < largestEigenvalue A) (hAkk : A k k < 0) :
    ∃! τs : ℝ, 0 < τs ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs, matSpectralRadius (D * NormedSpace.exp (τ • A)) < 1) ∧
      matSpectralRadius (D * NormedSpace.exp (τs • A)) = 1 ∧
      ∀ τ > τs, 1 < matSpectralRadius (D * NormedSpace.exp (τ • A)) := by
  let r : ℝ → ℝ := fun τ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))
  have hN : 0 < N := k.pos
  have hDpos : ∀ i : Fin N, 0 < D i i := fun i ↦ (hDmem i).1
  have hr0 : r 0 ≤ 1 := by
    rw [show r 0 = D k k from matSpectralRadius_mul_exp_zero_of_strictMax hDdiag hDpos hk]
    exact (hDmem k).2
  obtain ⟨ε, hε, hlt_diag⟩ := exists_Ioo_matSpectralRadius_lt_diag hDdiag hDpos hk hAkk
  let τ₁ : ℝ := ε / 2
  have hτ₁_pos : 0 < τ₁ := half_pos hε
  have hr_τ₁ : r τ₁ < 1 :=
    (hlt_diag τ₁ ⟨hτ₁_pos, half_lt_self hε⟩).trans_le (hDmem k).2
  have htend : Tendsto r atTop atTop :=
    tendsto_matSpectralRadius_mul_exp_atTop hN hDdiag hDpos hA hpos
  obtain ⟨T₀, hT₀⟩ := tendsto_atTop_atTop.mp htend 2
  let T : ℝ := max (τ₁ + 1) T₀
  have hτ₁_T : τ₁ ≤ T := le_trans (by linarith) (le_max_left _ _)
  have h1_T : 1 < r T := lt_of_lt_of_le (by norm_num) (hT₀ T (le_max_right _ _))
  have hcont : Continuous r := continuous_matSpectralRadius_mul_exp hDdiag hDpos hA
  have hivt : (1 : ℝ) ∈ Icc (r τ₁) (r T) := ⟨hr_τ₁.le, h1_T.le⟩
  obtain ⟨τs, hτs_mem, hr_τs⟩ :=
    intermediate_value_Icc hτ₁_T hcont.continuousOn hivt
  have hτs_pos : 0 < τs := lt_of_lt_of_le hτ₁_pos hτs_mem.1
  have hstrict_conv : StrictConvexOn ℝ (Ici (0 : ℝ)) r :=
    strictConvexOn_matSpectralRadius_mul_exp hN hDdiag hDpos hA hunitA
  obtain ⟨hlt_s, hgt_s⟩ := strictConvexOn_threshold_lt_and_gt hstrict_conv hr0 hτs_pos hr_τs
  refine ⟨τs, ⟨hτs_pos, hlt_s, hr_τs, hgt_s⟩, ?_⟩
  rintro τs' ⟨hpos', _, heq', _⟩
  exact threshold_unique_of_lt_and_gt hlt_s hgt_s hpos' heq'

/-- **Existence and uniqueness of the optimal impulse period `τ_m ∈ (0, τ_s)`**: under the
hypotheses of the main stability theorem, if `τs > 0` is the stability threshold, there exists a
unique global minimizer `τm ≥ 0` of `τ ↦ r(D exp (τ A))` on `[0, +∞)`; moreover, `τm ∈ (0, τs)`,
`r(D exp (τm A)) < 1`, and `sInf ((fun τ ↦ r(D exp (τ A))) '' Ici 0) = r(D exp (τm A))`. -/
theorem existsUnique_optimal_period {N : ℕ} {D A : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDmem : ∀ i : Fin N, D i i ∈ Ioc (0 : ℝ) 1) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) (hA : IsDiagonallySymmetrizable A)
    (hunitA : IsUnit A) (hAkk : A k k < 0) {τs : ℝ} (hτs_pos : 0 < τs)
    (hr_τs : matSpectralRadius (D * NormedSpace.exp (τs • A)) = 1)
    (hgt : ∀ τ > τs, 1 < matSpectralRadius (D * NormedSpace.exp (τ • A))) :
    (∃! τm : ℝ, 0 ≤ τm ∧
      IsMinOn (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) (Ici 0) τm) ∧
    (∀ τm : ℝ, 0 ≤ τm →
      IsMinOn (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) (Ici 0) τm →
      τm ∈ Ioo (0 : ℝ) τs ∧
        matSpectralRadius (D * NormedSpace.exp (τm • A)) < 1 ∧
        sInf ((fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) '' Ici 0) =
          matSpectralRadius (D * NormedSpace.exp (τm • A))) := by
  let r : ℝ → ℝ := fun τ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))
  have hN : 0 < N := k.pos
  have hDpos : ∀ i : Fin N, 0 < D i i := fun i ↦ (hDmem i).1
  have hr0 : r 0 = D k k := matSpectralRadius_mul_exp_zero_of_strictMax hDdiag hDpos hk
  have hcont : Continuous r := continuous_matSpectralRadius_mul_exp hDdiag hDpos hA
  have hIcc_ne : (Icc (0 : ℝ) τs).Nonempty := ⟨0, ⟨le_rfl, hτs_pos.le⟩⟩
  obtain ⟨τm, hτm_Icc, hτm_min_Icc⟩ :=
    isCompact_Icc.exists_isMinOn hIcc_ne hcont.continuousOn
  obtain ⟨ε, hε, hlt_diag⟩ := exists_Ioo_matSpectralRadius_lt_diag hDdiag hDpos hk hAkk
  let τ₂ : ℝ := min (ε / 2) (τs / 2)
  have hτ₂_pos : 0 < τ₂ := lt_min (half_pos hε) (half_pos hτs_pos)
  have hτ₂_lt_ε : τ₂ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hτ₂_lt_τs : τ₂ < τs := (min_le_right _ _).trans_lt (half_lt_self hτs_pos)
  have hr_τ₂_lt_diag : r τ₂ < D k k := hlt_diag τ₂ ⟨hτ₂_pos, hτ₂_lt_ε⟩
  have hr_τ₂_lt_one : r τ₂ < 1 := hr_τ₂_lt_diag.trans_le (hDmem k).2
  have hr_τm_le_τ₂ : r τm ≤ r τ₂ := hτm_min_Icc ⟨hτ₂_pos.le, hτ₂_lt_τs.le⟩
  have hr_τm_lt_one : r τm < 1 := hr_τm_le_τ₂.trans_lt hr_τ₂_lt_one
  have hτm_min_Ici : IsMinOn r (Ici 0) τm := fun τ hτ ↦ by
    rcases le_or_gt τ τs with hle | hgtτ
    · exact hτm_min_Icc ⟨hτ, hle⟩
    · exact (hr_τm_lt_one.trans (hgt τ hgtτ)).le
  have hstrict_conv : StrictConvexOn ℝ (Ici (0 : ℝ)) r :=
    strictConvexOn_matSpectralRadius_mul_exp hN hDdiag hDpos hA hunitA
  have huniq : ∀ τ' : ℝ, 0 ≤ τ' → IsMinOn r (Ici 0) τ' → τ' = τm := fun τ' hτ' hmin' ↦
    unique_isMinOn_of_strictConvexOn hstrict_conv hmin' hτm_min_Ici hτ' hτm_Icc.1
  have hne0 : τm ≠ 0 := fun h0 ↦ by
    have hlt0 : r τm < r 0 := hr0 ▸ hr_τm_le_τ₂.trans_lt hr_τ₂_lt_diag
    rw [h0] at hlt0
    exact hlt0.false
  have hneτs : τm ≠ τs := fun hs ↦ by
    have hlt1 := hr_τm_lt_one
    rw [hs] at hlt1
    dsimp only [r] at hlt1
    rw [hr_τs] at hlt1
    exact lt_irrefl 1 hlt1
  have hmem_Ioo : τm ∈ Ioo (0 : ℝ) τs :=
    ⟨lt_of_le_of_ne hτm_Icc.1 hne0.symm, lt_of_le_of_ne hτm_Icc.2 hneτs⟩
  have hleast : IsLeast (r '' Ici 0) (r τm) :=
    ⟨⟨τm, hτm_Icc.1, rfl⟩, by rintro _ ⟨τ, hτ, rfl⟩; exact hτm_min_Ici hτ⟩
  refine ⟨⟨τm, ⟨hτm_Icc.1, hτm_min_Ici⟩, fun τ' ⟨hτ', hmin'⟩ ↦ huniq τ' hτ' hmin'⟩, ?_⟩
  intro τ' hτ' hmin'
  rw [huniq τ' hτ' hmin']
  exact ⟨hmem_Ioo, hr_τm_lt_one, hleast.csInf_eq⟩

/-- **Main stability and optimal-period theorem**: if `D` is diagonal with entries in `(0, 1]` and
a strict maximum at `k`, and `A` is nonsingular, diagonally symmetrizable, unstable
(`0 < largestEigenvalue A`), and satisfies `A k k < 0`, then:
1. There exists a unique threshold `τs > 0` such that `r(D exp (τ A)) < 1` on `(0, τs)`,
   `= 1` at `τs`, and `> 1` on `(τs, +∞)`.
2. There exists a unique global minimizer `τm ≥ 0` of `τ ↦ r(D exp (τ A))` on `[0, +∞)`, and
   it satisfies `τm ∈ (0, τs)`, `r(D exp (τm A)) < 1`, and
   `sInf (r '' Ici 0) = r(D exp (τm A))`. -/
theorem existsUnique_threshold_and_optimal_period {N : ℕ} {D A : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDmem : ∀ i : Fin N, D i i ∈ Ioc (0 : ℝ) 1) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) (hA : IsDiagonallySymmetrizable A)
    (hunitA : IsUnit A) (hpos : 0 < largestEigenvalue A) (hAkk : A k k < 0) :
    ∃! τs : ℝ, 0 < τs ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs, matSpectralRadius (D * NormedSpace.exp (τ • A)) < 1) ∧
      matSpectralRadius (D * NormedSpace.exp (τs • A)) = 1 ∧
      (∀ τ > τs, 1 < matSpectralRadius (D * NormedSpace.exp (τ • A))) ∧
      (∃! τm : ℝ, 0 ≤ τm ∧
        IsMinOn (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) (Ici 0) τm) ∧
      (∀ τm : ℝ, 0 ≤ τm →
        IsMinOn (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) (Ici 0) τm →
        τm ∈ Ioo (0 : ℝ) τs ∧
          matSpectralRadius (D * NormedSpace.exp (τm • A)) < 1 ∧
          sInf ((fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) '' Ici 0) =
            matSpectralRadius (D * NormedSpace.exp (τm • A))) := by
  obtain ⟨τs, ⟨hτs_pos, hlt, heq, hgt⟩, huniq⟩ :=
    existsUnique_stability_threshold hDdiag hDmem hk hA hunitA hpos hAkk
  obtain ⟨hopt_uniq, hopt_props⟩ :=
    existsUnique_optimal_period hDdiag hDmem hk hA hunitA hAkk hτs_pos heq hgt
  refine ⟨τs, ⟨hτs_pos, hlt, heq, hgt, hopt_uniq, hopt_props⟩, ?_⟩
  rintro τs' ⟨hpos', hlt', heq', hgt', _, _⟩
  exact huniq τs' ⟨hpos', hlt', heq', hgt'⟩

/-- Variant of `existsUnique_threshold_and_optimal_period` taking the `∃! k` uniqueness hypothesis
directly. -/
theorem existsUnique_threshold_and_optimal_period_of_existsUnique {N : ℕ}
    {D A : Matrix (Fin N) (Fin N) ℝ} (hDdiag : D.IsDiag)
    (hDmem : ∀ i : Fin N, D i i ∈ Ioc (0 : ℝ) 1)
    (hk : ∃! k : Fin N, ∀ i : Fin N, i ≠ k → D i i < D k k)
    (hA : IsDiagonallySymmetrizable A) (hunitA : IsUnit A)
    (hpos : 0 < largestEigenvalue A)
    (hAkk : ∀ k : Fin N, (∀ i : Fin N, i ≠ k → D i i < D k k) → A k k < 0) :
    ∃! τs : ℝ, 0 < τs ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs, matSpectralRadius (D * NormedSpace.exp (τ • A)) < 1) ∧
      matSpectralRadius (D * NormedSpace.exp (τs • A)) = 1 ∧
      (∀ τ > τs, 1 < matSpectralRadius (D * NormedSpace.exp (τ • A))) ∧
      (∃! τm : ℝ, 0 ≤ τm ∧
        IsMinOn (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) (Ici 0) τm) ∧
      (∀ τm : ℝ, 0 ≤ τm →
        IsMinOn (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) (Ici 0) τm →
        τm ∈ Ioo (0 : ℝ) τs ∧
          matSpectralRadius (D * NormedSpace.exp (τm • A)) < 1 ∧
          sInf ((fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) '' Ici 0) =
            matSpectralRadius (D * NormedSpace.exp (τm • A))) := by
  obtain ⟨k, hk_max, _⟩ := hk
  exact existsUnique_threshold_and_optimal_period hDdiag hDmem hk_max hA hunitA hpos
    (hAkk k hk_max)

/-- Asymptotic stability corollary: if `τ ∈ (0, τs)` lies below the stability threshold, every
impulsive trajectory `impulsiveTrajectory A D τ x₀` converges to `0` as `t → +∞`. -/
theorem tendsto_impulsiveTrajectory_zero_of_lt_threshold {N : ℕ}
    {A D : Matrix (Fin N) (Fin N) ℝ} {τs : ℝ}
    (hlt : ∀ τ ∈ Ioo (0 : ℝ) τs, matSpectralRadius (D * NormedSpace.exp (τ • A)) < 1)
    {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) τs) (x₀ : Fin N → ℝ) :
    Tendsto (impulsiveTrajectory A D τ x₀) atTop (𝓝 0) :=
  tendsto_impulsiveTrajectory_zero_of_matSpectralRadius_lt_one hτ.1 (hlt τ hτ) x₀

/-- Bundled stability, optimal-period, and trajectory-convergence formulation of the main
stability theorem. -/
theorem existsUnique_threshold_optimal_period_and_stability {N : ℕ}
    {D A : Matrix (Fin N) (Fin N) ℝ} (hDdiag : D.IsDiag)
    (hDmem : ∀ i : Fin N, D i i ∈ Ioc (0 : ℝ) 1) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) (hA : IsDiagonallySymmetrizable A)
    (hunitA : IsUnit A) (hpos : 0 < largestEigenvalue A) (hAkk : A k k < 0) :
    ∃! τs : ℝ, 0 < τs ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs, matSpectralRadius (D * NormedSpace.exp (τ • A)) < 1) ∧
      matSpectralRadius (D * NormedSpace.exp (τs • A)) = 1 ∧
      (∀ τ > τs, 1 < matSpectralRadius (D * NormedSpace.exp (τ • A))) ∧
      (∃! τm : ℝ, 0 ≤ τm ∧
        IsMinOn (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) (Ici 0) τm) ∧
      (∀ τm : ℝ, 0 ≤ τm →
        IsMinOn (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) (Ici 0) τm →
        τm ∈ Ioo (0 : ℝ) τs ∧
          matSpectralRadius (D * NormedSpace.exp (τm • A)) < 1 ∧
          sInf ((fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) '' Ici 0) =
            matSpectralRadius (D * NormedSpace.exp (τm • A))) ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs, ∀ x₀ : Fin N → ℝ,
        Tendsto (impulsiveTrajectory A D τ x₀) atTop (𝓝 0)) := by
  obtain ⟨τs, ⟨hτs_pos, hlt, heq, hgt, hopt_uniq, hopt_props⟩, _⟩ :=
    existsUnique_threshold_and_optimal_period hDdiag hDmem hk hA hunitA hpos hAkk
  refine ⟨τs, ⟨hτs_pos, hlt, heq, hgt, hopt_uniq, hopt_props, fun τ hτ x₀ ↦
    tendsto_impulsiveTrajectory_zero_of_lt_threshold hlt hτ x₀⟩, ?_⟩
  rintro τs' ⟨hpos', _, heq', _, _, _, _⟩
  exact threshold_unique_of_lt_and_gt hlt hgt hpos' heq'

end MainStability

/-! ### 2. Unstable Self-Promoting Regime (`A k k > 0`) -/

section PosDiagUnstable

/-- **Unstable self-promoting case (`A k k > 0`)**: under the hypotheses of the main stability
theorem except with `0 < A k k` in place of `A k k < 0`, the map `τ ↦ r(D exp (τ A))` is
strictly increasing on `[0, +∞)`, diverges to `+∞` as `τ → +∞`, and attains its unique global
minimum on `[0, +∞)` at `τ = 0`. -/
theorem strictMonoOn_matSpectralRadius_of_pos_diag {N : ℕ} {D A : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDmem : ∀ i : Fin N, D i i ∈ Ioc (0 : ℝ) 1) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) (hA : IsDiagonallySymmetrizable A)
    (hunitA : IsUnit A) (hpos : 0 < largestEigenvalue A) (hAkk : 0 < A k k) :
    StrictMonoOn (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) (Ici 0) ∧
      Tendsto (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) atTop atTop ∧
      IsMinOn (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) (Ici 0) 0 ∧
      ∀ τ ∈ Ici (0 : ℝ),
        IsMinOn (fun t : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (t • A))) (Ici 0) τ →
          τ = 0 := by
  let r : ℝ → ℝ := fun τ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))
  have hN : 0 < N := k.pos
  have hDpos : ∀ i : Fin N, 0 < D i i := fun i ↦ (hDmem i).1
  have hr0 : r 0 = D k k := matSpectralRadius_mul_exp_zero_of_strictMax hDdiag hDpos hk
  obtain ⟨ε, hε, hgt_diag⟩ := exists_Ioo_diag_lt_matSpectralRadius hDdiag hDpos hk hAkk
  have hstrict_conv : StrictConvexOn ℝ (Ici (0 : ℝ)) r :=
    strictConvexOn_matSpectralRadius_mul_exp hN hDdiag hDpos hA hunitA
  have hzero_lt : ∀ τ : ℝ, 0 < τ → r 0 < r τ := by
    intro τ hτ
    by_contra hle
    push Not at hle
    let τ₃ : ℝ := min (ε / 2) (τ / 2)
    have hτ₃_pos : 0 < τ₃ := lt_min (half_pos hε) (half_pos hτ)
    have hτ₃_lt_ε : τ₃ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hτ₃_lt_τ : τ₃ < τ := (min_le_right _ _).trans_lt (half_lt_self hτ)
    have hr_τ₃_gt : r 0 < r τ₃ := by
      rw [hr0]
      exact hgt_diag τ₃ ⟨hτ₃_pos, hτ₃_lt_ε⟩
    let a : ℝ := (τ - τ₃) / τ
    let b : ℝ := τ₃ / τ
    have ha : 0 < a := div_pos (sub_pos.mpr hτ₃_lt_τ) hτ
    have hb : 0 < b := div_pos hτ₃_pos hτ
    have hab : a + b = 1 := by
      dsimp only [a, b]
      field_simp [hτ.ne']
      ring
    have hcomb : a • (0 : ℝ) + b • τ = τ₃ := by
      dsimp only [a, b]
      rw [smul_zero, zero_add, smul_eq_mul, div_mul_cancel₀ _ hτ.ne']
    have hlt := hstrict_conv.2 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
      (show τ ∈ Ici 0 from hτ.le) hτ.ne ha hb hab
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hlt
    have hbound : a * r 0 + b * r τ ≤ a * r 0 + b * r 0 :=
      add_le_add_right (mul_le_mul_of_nonneg_left hle hb.le) _
    have hsum : a * r 0 + b * r 0 = r 0 := by rw [← add_mul, hab, one_mul]
    linarith
  have hmono : StrictMonoOn r (Ici 0) := by
    intro τ₁ hτ₁ τ₂ hτ₂ hlt
    rcases eq_or_lt_of_le (mem_Ici.mp hτ₁) with rfl | hτ₁_pos
    · exact hzero_lt τ₂ hlt
    · have h0_lt_τ₁ : r 0 < r τ₁ := hzero_lt τ₁ hτ₁_pos
      have hτ₂_pos : 0 < τ₂ := hτ₁_pos.trans hlt
      let a : ℝ := (τ₂ - τ₁) / τ₂
      let b : ℝ := τ₁ / τ₂
      have ha : 0 < a := div_pos (sub_pos.mpr hlt) hτ₂_pos
      have hb : 0 < b := div_pos hτ₁_pos hτ₂_pos
      have hab : a + b = 1 := by
        dsimp only [a, b]
        field_simp [hτ₂_pos.ne']
        ring
      have hcomb : a • (0 : ℝ) + b • τ₂ = τ₁ := by
        dsimp only [a, b]
        rw [smul_zero, zero_add, smul_eq_mul, div_mul_cancel₀ _ hτ₂_pos.ne']
      have hconv_lt := hstrict_conv.2 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
        (show τ₂ ∈ Ici 0 from hτ₂_pos.le) hτ₂_pos.ne ha hb hab
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv_lt
      have hstrict : a * r 0 + b * r τ₂ < a * r τ₁ + b * r τ₂ :=
        add_lt_add_left (mul_lt_mul_of_pos_left h0_lt_τ₁ ha) _
      have hsum : a * r τ₁ + b * r τ₁ = r τ₁ := by rw [← add_mul, hab, one_mul]
      have hmul : b * r τ₁ < b * r τ₂ := by linarith
      exact lt_of_mul_lt_mul_left hmul hb.le
  have htend : Tendsto r atTop atTop :=
    tendsto_matSpectralRadius_mul_exp_atTop hN hDdiag hDpos hA hpos
  have hmin0 : IsMinOn r (Ici 0) 0 := fun τ hτ ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp hτ) with rfl | hτ_pos
    · exact le_rfl
    · exact (hzero_lt τ hτ_pos).le
  have hmin_uniq : ∀ τ ∈ Ici (0 : ℝ), IsMinOn r (Ici 0) τ → τ = 0 := fun τ hτ hmin ↦ by
    by_contra hne
    have hτ_pos : 0 < τ := lt_of_le_of_ne (mem_Ici.mp hτ) (Ne.symm hne)
    exact (hzero_lt τ hτ_pos).not_ge (hmin (show (0 : ℝ) ∈ Ici 0 from le_rfl))
  exact ⟨hmono, htend, hmin0, hmin_uniq⟩

/-- When additionally `D k k < 1` in the `A k k > 0` unstable case, there is a unique threshold
`τs > 0` such that `r(D exp (τ A)) < 1` on `[0, τs)`, `= 1` at `τs`, and `> 1` on `(τs, +∞)`,
and `τ = 0` is the unique global minimizer on `[0, +∞)`. -/
theorem existsUnique_threshold_of_pos_diag_of_lt_one {N : ℕ} {D A : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDmem : ∀ i : Fin N, D i i ∈ Ioc (0 : ℝ) 1) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) (hDkk : D k k < 1)
    (hA : IsDiagonallySymmetrizable A) (hunitA : IsUnit A)
    (hpos : 0 < largestEigenvalue A) (hAkk : 0 < A k k) :
    (∃! τs : ℝ, 0 < τs ∧
      (∀ τ ∈ Ico (0 : ℝ) τs, matSpectralRadius (D * NormedSpace.exp (τ • A)) < 1) ∧
      matSpectralRadius (D * NormedSpace.exp (τs • A)) = 1 ∧
      ∀ τ > τs, 1 < matSpectralRadius (D * NormedSpace.exp (τ • A))) ∧
    IsMinOn (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) (Ici 0) 0 ∧
    ∀ τ ∈ Ici (0 : ℝ),
      IsMinOn (fun t : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (t • A))) (Ici 0) τ →
        τ = 0 := by
  let r : ℝ → ℝ := fun τ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))
  have hDpos : ∀ i : Fin N, 0 < D i i := fun i ↦ (hDmem i).1
  obtain ⟨hmono, htend, hmin0, hmin_uniq⟩ :=
    strictMonoOn_matSpectralRadius_of_pos_diag hDdiag hDmem hk hA hunitA hpos hAkk
  have hr0 : r 0 < 1 := by
    dsimp only [r]
    rw [matSpectralRadius_mul_exp_zero_of_strictMax hDdiag hDpos hk]
    exact hDkk
  obtain ⟨T₀, hT₀⟩ := tendsto_atTop_atTop.mp htend 2
  let T : ℝ := max 1 T₀
  have hT_nonneg : (0 : ℝ) ≤ T := zero_le_one.trans (le_max_left _ _)
  have h1_T : 1 < r T := lt_of_lt_of_le (by norm_num) (hT₀ T (le_max_right _ _))
  have hcont : Continuous r := continuous_matSpectralRadius_mul_exp hDdiag hDpos hA
  obtain ⟨τs, hτs_mem, hr_τs⟩ :=
    intermediate_value_Icc hT_nonneg hcont.continuousOn ⟨hr0.le, h1_T.le⟩
  have hτs_pos : 0 < τs := by
    by_contra hle
    have h0 : τs = 0 := le_antisymm (not_lt.mp hle) hτs_mem.1
    rw [h0] at hr_τs
    exact hr0.ne hr_τs
  have hlt_Ico : ∀ τ ∈ Ico (0 : ℝ) τs, r τ < 1 := fun τ hτ ↦ by
    rw [← hr_τs]
    exact hmono hτ.1 hτs_pos.le hτ.2
  have hgt_Ioi : ∀ τ > τs, 1 < r τ := fun τ hτ ↦ by
    rw [← hr_τs]
    exact hmono hτs_pos.le (hτs_pos.le.trans hτ.le) hτ
  refine ⟨⟨τs, ⟨hτs_pos, hlt_Ico, hr_τs, hgt_Ioi⟩, ?_⟩, hmin0, hmin_uniq⟩
  rintro τs' ⟨hpos', _, heq', _⟩
  rcases lt_trichotomy τs' τs with h1 | h2 | h3
  · exact absurd heq' (hlt_Ico τs' ⟨hpos'.le, h1⟩).ne
  · exact h2
  · exact absurd heq' (hgt_Ioi τs' h3).ne'

/-- Asymptotic stability corollary in the `A k k > 0`, `D k k < 1` case for `τ ∈ (0, τs)`. -/
theorem tendsto_impulsiveTrajectory_zero_of_pos_diag_of_lt_one {N : ℕ}
    {A D : Matrix (Fin N) (Fin N) ℝ} {τs : ℝ}
    (hlt : ∀ τ ∈ Ico (0 : ℝ) τs, matSpectralRadius (D * NormedSpace.exp (τ • A)) < 1)
    {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) τs) (x₀ : Fin N → ℝ) :
    Tendsto (impulsiveTrajectory A D τ x₀) atTop (𝓝 0) :=
  tendsto_impulsiveTrajectory_zero_of_matSpectralRadius_lt_one hτ.1
    (hlt τ ⟨hτ.1.le, hτ.2⟩) x₀

end PosDiagUnstable

/-! ### 3. Stable Matrices: Diagonal Negativity and Strict Decrease -/

section StableCase

/-- If `A` is diagonally symmetrizable and stable (`largestEigenvalue A < 0`), then `A` is
invertible (`IsUnit A`) and every real eigenvalue of `A` is strictly negative. -/
theorem IsDiagonallySymmetrizable.isUnit_of_largestEigenvalue_neg {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsDiagonallySymmetrizable A)
    (hneg : largestEigenvalue A < 0) :
    IsUnit A ∧ ∀ μ ∈ spectrum ℝ A, μ < 0 := by
  refine ⟨?_, fun μ hμ ↦ (hA.le_largestEigenvalue_of_mem_spectrum_real hμ).trans_lt hneg⟩
  by_contra hnu
  have hzero : (0 : ℝ) ∈ spectrum ℝ A := by
    rwa [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff]
  exact (hA.le_largestEigenvalue_of_mem_spectrum_real hzero).not_gt hneg

/-- **All-negative diagonal lemma**: if `A` is diagonally symmetrizable and stable
(`largestEigenvalue A < 0`), then every diagonal entry `A i i` is strictly negative. -/
theorem IsDiagonallySymmetrizable.diag_neg_of_largestEigenvalue_neg {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsDiagonallySymmetrizable A)
    (hneg : largestEigenvalue A < 0) :
    ∀ i : Fin N, A i i < 0 :=
  fun i ↦ (hA.diag_le_largestEigenvalue i).trans_lt hneg

/-- **Stable-matrix strict decrease theorem**: if `D` is diagonal with entries in `(0, 1]` and
strict maximum at `k`, and `A` is diagonally symmetrizable and stable (`largestEigenvalue A < 0`),
then `τ ↦ r(D exp (τ A))` is strictly decreasing on `[0, +∞)`, converges to `0` as `τ → +∞`, and
admits no global minimizer on `[0, +∞)`. -/
theorem strictAntiOn_matSpectralRadius_of_stable {N : ℕ} {D A : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDmem : ∀ i : Fin N, D i i ∈ Ioc (0 : ℝ) 1) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) (hA : IsDiagonallySymmetrizable A)
    (hneg : largestEigenvalue A < 0) :
    StrictAntiOn (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) (Ici 0) ∧
      Tendsto (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) atTop (𝓝 0) ∧
      ¬ ∃ τ ∈ Ici (0 : ℝ),
        IsMinOn (fun t : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (t • A))) (Ici 0) τ := by
  let r : ℝ → ℝ := fun τ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))
  have hN : 0 < N := k.pos
  have hDpos : ∀ i : Fin N, 0 < D i i := fun i ↦ (hDmem i).1
  have hunitA : IsUnit A := (hA.isUnit_of_largestEigenvalue_neg hneg).1
  have hAkk : A k k < 0 := hA.diag_neg_of_largestEigenvalue_neg hneg k
  obtain ⟨ε, hε, hanti_near⟩ := strictAntiOn_matSpectralRadius_near_zero hDdiag hDpos hk hAkk
  have hstrict_conv : StrictConvexOn ℝ (Ici (0 : ℝ)) r :=
    strictConvexOn_matSpectralRadius_mul_exp hN hDdiag hDpos hA hunitA
  have htend : Tendsto r atTop (𝓝 0) :=
    tendsto_matSpectralRadius_mul_exp_zero hN hDdiag hDpos hA hneg
  have hpos_r : ∀ τ : ℝ, 0 < r τ := matSpectralRadius_mul_exp_pos hN hDdiag hDpos hA
  have hanti_pos : ∀ ⦃τ₁ τ₂ : ℝ⦄, 0 < τ₁ → τ₁ < τ₂ → r τ₂ < r τ₁ := by
    intro τ₁ τ₂ hτ₁ hlt
    by_contra hle
    push Not at hle
    have hev : ∀ᶠ τ in atTop, r τ < r τ₁ := htend.eventually (Iio_mem_nhds (hpos_r τ₁))
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
    let τ₃ : ℝ := max (τ₂ + 1) T₀
    have hτ₂_lt_τ₃ : τ₂ < τ₃ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hr_τ₃ : r τ₃ < r τ₁ := hT₀ τ₃ (le_max_right _ _)
    have hden : 0 < τ₃ - τ₁ := sub_pos.mpr (hlt.trans hτ₂_lt_τ₃)
    let a : ℝ := (τ₃ - τ₂) / (τ₃ - τ₁)
    let b : ℝ := (τ₂ - τ₁) / (τ₃ - τ₁)
    have ha : 0 < a := div_pos (sub_pos.mpr hτ₂_lt_τ₃) hden
    have hb : 0 < b := div_pos (sub_pos.mpr hlt) hden
    have hab : a + b = 1 := by
      dsimp only [a, b]
      field_simp [hden.ne']
      ring
    have hcomb : a • τ₁ + b • τ₃ = τ₂ := by
      dsimp only [a, b]
      rw [smul_eq_mul, smul_eq_mul]
      field_simp [hden.ne']
      ring
    have hconv_lt := hstrict_conv.2 (show τ₁ ∈ Ici 0 from hτ₁.le)
      (show τ₃ ∈ Ici 0 from (hτ₁.trans (hlt.trans hτ₂_lt_τ₃)).le)
      (hlt.trans hτ₂_lt_τ₃).ne ha hb hab
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv_lt
    have hstrict : a * r τ₁ + b * r τ₃ < a * r τ₁ + b * r τ₁ :=
      add_lt_add_right (mul_lt_mul_of_pos_left hr_τ₃ hb) _
    have hsum : a * r τ₁ + b * r τ₁ = r τ₁ := by rw [← add_mul, hab, one_mul]
    linarith
  have hanti : StrictAntiOn r (Ici 0) := by
    intro τ₁ hτ₁ τ₂ hτ₂ hlt
    rcases eq_or_lt_of_le (mem_Ici.mp hτ₁) with rfl | hτ₁_pos
    · let τ₀ : ℝ := min (ε / 2) (τ₂ / 2)
      have hτ₀_pos : 0 < τ₀ := lt_min (half_pos hε) (half_pos hlt)
      have hτ₀_lt_ε : τ₀ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
      have hτ₀_lt_τ₂ : τ₀ < τ₂ := (min_le_right _ _).trans_lt (half_lt_self hlt)
      have h0_mem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
      have hτ₀_mem : τ₀ ∈ Ioo (-ε) ε := ⟨(neg_lt_zero.mpr hε).trans hτ₀_pos, hτ₀_lt_ε⟩
      exact (hanti_pos hτ₀_pos hτ₀_lt_τ₂).trans (hanti_near h0_mem hτ₀_mem hτ₀_pos)
    · exact hanti_pos hτ₁_pos hlt
  refine ⟨hanti, htend, ?_⟩
  rintro ⟨τ, hτ, hmin⟩
  have hτ1 : τ + 1 ∈ Ici (0 : ℝ) := mem_Ici.mpr (by linarith [mem_Ici.mp hτ])
  have hlt : r (τ + 1) < r τ := hanti hτ hτ1 (lt_add_one τ)
  exact hlt.not_ge (hmin hτ1)

/-- In the stable case (`largestEigenvalue A < 0`), `r(D exp (τ A)) < 1` for every `τ > 0`. -/
theorem matSpectralRadius_lt_one_of_stable {N : ℕ} {D A : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDmem : ∀ i : Fin N, D i i ∈ Ioc (0 : ℝ) 1) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) (hA : IsDiagonallySymmetrizable A)
    (hneg : largestEigenvalue A < 0) {τ : ℝ} (hτ : 0 < τ) :
    matSpectralRadius (D * NormedSpace.exp (τ • A)) < 1 := by
  have hDpos : ∀ i : Fin N, 0 < D i i := fun i ↦ (hDmem i).1
  have hanti := (strictAntiOn_matSpectralRadius_of_stable hDdiag hDmem hk hA hneg).1
  have hlt := hanti (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show τ ∈ Ici 0 from hτ.le) hτ
  dsimp only at hlt
  rw [matSpectralRadius_mul_exp_zero_of_strictMax hDdiag hDpos hk] at hlt
  exact hlt.trans_le (hDmem k).2

/-- In the stable case (`largestEigenvalue A < 0`), every impulsive trajectory converges to `0`
for every impulse period `τ > 0`. -/
theorem tendsto_impulsiveTrajectory_zero_of_stable {N : ℕ} {D A : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDmem : ∀ i : Fin N, D i i ∈ Ioc (0 : ℝ) 1) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) (hA : IsDiagonallySymmetrizable A)
    (hneg : largestEigenvalue A < 0) {τ : ℝ} (hτ : 0 < τ) (x₀ : Fin N → ℝ) :
    Tendsto (impulsiveTrajectory A D τ x₀) atTop (𝓝 0) :=
  tendsto_impulsiveTrajectory_zero_of_matSpectralRadius_lt_one hτ
    (matSpectralRadius_lt_one_of_stable hDdiag hDmem hk hA hneg hτ) x₀

end StableCase

/-! ### 4. Figure 1 Concrete Examples -/

section Figure1Examples

/-- Common diagonal control matrix `D = !![0.5, 0; 0, 0.25]` (`k = 0`). -/
def fig1D : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 10, 0; 0, 25 / 100]

/-- Definitional unfolding of `fig1D`. -/
theorem fig1D_def : fig1D = !![5 / 10, 0; 0, 25 / 100] := rfl

/-- Unstable self-promoting `2 × 2` matrix `!![0.2, 1; 1, -0.2]`. -/
def fig1ATopLeft : Matrix (Fin 2) (Fin 2) ℝ := !![2 / 10, 1; 1, -(2 / 10)]

/-- Definitional unfolding of `fig1ATopLeft`. -/
theorem fig1ATopLeft_def : fig1ATopLeft = !![2 / 10, 1; 1, -(2 / 10)] := rfl

/-- Unstable self-limiting `2 × 2` matrix `!![-2, 1; 1, 1]`. -/
def fig1ABottomLeft : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1; 1, 1]

/-- Definitional unfolding of `fig1ABottomLeft`. -/
theorem fig1ABottomLeft_def : fig1ABottomLeft = !![-2, 1; 1, 1] := rfl

/-- Stable symmetric `2 × 2` matrix `!![-2, 1; 1, -2]`. -/
def fig1ABottomRight : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1; 1, -2]

/-- Definitional unfolding of `fig1ABottomRight`. -/
theorem fig1ABottomRight_def : fig1ABottomRight = !![-2, 1; 1, -2] := rfl

private lemma fig1D_props :
    fig1D.IsDiag ∧
      (∀ i : Fin 2, fig1D i i ∈ Ioc (0 : ℝ) 1) ∧
      (∀ i : Fin 2, i ≠ 0 → fig1D i i < fig1D 0 0) ∧
      fig1D 0 0 < 1 := by
  refine ⟨?_, ?_, ?_, by norm_num [fig1D]⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [fig1D]
  · intro i
    fin_cases i <;> norm_num [fig1D]
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · norm_num [fig1D]

/-- Concrete unstable self-promoting regime: `fig1ATopLeft` is unstable with
`fig1ATopLeft 0 0 > 0` and `fig1D 0 0 < 1`, so `τ ↦ r(fig1D exp (τ fig1ATopLeft))` is strictly
increasing on `[0, +∞)`, diverges to `+∞`, attains its unique minimum at `τ = 0`, and admits a
unique stability threshold `τs > 0` below which impulsive trajectories converge to `0`. -/
theorem fig1_topLeft_behavior :
    let r : ℝ → ℝ := fun τ ↦ matSpectralRadius (fig1D * NormedSpace.exp (τ • fig1ATopLeft))
    StrictMonoOn r (Ici 0) ∧
      Tendsto r atTop atTop ∧
      IsMinOn r (Ici 0) 0 ∧
      (∀ τ ∈ Ici (0 : ℝ), IsMinOn r (Ici 0) τ → τ = 0) ∧
      ∃! τs : ℝ, 0 < τs ∧
        (∀ τ ∈ Ico (0 : ℝ) τs, r τ < 1) ∧
        r τs = 1 ∧
        (∀ τ > τs, 1 < r τ) ∧
        (∀ τ ∈ Ioo (0 : ℝ) τs, ∀ x₀ : Fin 2 → ℝ,
          Tendsto (impulsiveTrajectory fig1ATopLeft fig1D τ x₀) atTop (𝓝 0)) := by
  intro r
  obtain ⟨hDdiag, hDmem, hk, hD00⟩ := fig1D_props
  obtain ⟨hds, hunit, hpos⟩ := largestEigenvalue_pos_of_strictlyCooperative_det_neg
    (A := fig1ATopLeft) (by norm_num [fig1ATopLeft]) (by norm_num [fig1ATopLeft])
    (by rw [Matrix.det_fin_two]; simp [fig1ATopLeft]; norm_num)
  have hAkk : 0 < fig1ATopLeft 0 0 := by norm_num [fig1ATopLeft]
  obtain ⟨hmono, htend, hmin0, hmin_uniq⟩ :=
    strictMonoOn_matSpectralRadius_of_pos_diag hDdiag hDmem hk hds hunit hpos hAkk
  obtain ⟨⟨τs, ⟨hτs_pos, hlt, heq, hgt⟩, huniq⟩, _, _⟩ :=
    existsUnique_threshold_of_pos_diag_of_lt_one hDdiag hDmem hk hD00 hds hunit hpos hAkk
  refine ⟨hmono, htend, hmin0, hmin_uniq, τs, ⟨hτs_pos, hlt, heq, hgt, fun τ hτ x₀ ↦
    tendsto_impulsiveTrajectory_zero_of_pos_diag_of_lt_one hlt hτ x₀⟩, ?_⟩
  rintro τs' ⟨hpos', hlt', heq', hgt', _⟩
  exact huniq τs' ⟨hpos', hlt', heq', hgt'⟩

/-- Concrete unstable self-limiting regime: `fig1ABottomLeft` is unstable with
`fig1ABottomLeft 0 0 < 0`, so there is a unique stability threshold `τs > 0` (with trajectories
stabilizing for all `τ ∈ (0, τs)`) and a unique optimal period `τm ∈ (0, τs)` minimizing `r` on
`[0, +∞)`. -/
theorem fig1_bottomLeft_behavior :
    ∃! τs : ℝ, 0 < τs ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs,
        matSpectralRadius (fig1D * NormedSpace.exp (τ • fig1ABottomLeft)) < 1) ∧
      matSpectralRadius (fig1D * NormedSpace.exp (τs • fig1ABottomLeft)) = 1 ∧
      (∀ τ > τs, 1 < matSpectralRadius (fig1D * NormedSpace.exp (τ • fig1ABottomLeft))) ∧
      (∃! τm : ℝ, 0 ≤ τm ∧
        IsMinOn (fun τ : ℝ ↦ matSpectralRadius (fig1D * NormedSpace.exp (τ • fig1ABottomLeft)))
          (Ici 0) τm) ∧
      (∀ τm : ℝ, 0 ≤ τm →
        IsMinOn (fun τ : ℝ ↦ matSpectralRadius (fig1D * NormedSpace.exp (τ • fig1ABottomLeft)))
          (Ici 0) τm →
        τm ∈ Ioo (0 : ℝ) τs ∧
          matSpectralRadius (fig1D * NormedSpace.exp (τm • fig1ABottomLeft)) < 1 ∧
          sInf ((fun τ : ℝ ↦
            matSpectralRadius (fig1D * NormedSpace.exp (τ • fig1ABottomLeft))) '' Ici 0) =
            matSpectralRadius (fig1D * NormedSpace.exp (τm • fig1ABottomLeft))) ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs, ∀ x₀ : Fin 2 → ℝ,
        Tendsto (impulsiveTrajectory fig1ABottomLeft fig1D τ x₀) atTop (𝓝 0)) := by
  obtain ⟨hDdiag, hDmem, hk, _⟩ := fig1D_props
  obtain ⟨hds, hunit, hpos⟩ := largestEigenvalue_pos_of_strictlyCooperative_det_neg
    (A := fig1ABottomLeft) (by norm_num [fig1ABottomLeft]) (by norm_num [fig1ABottomLeft])
    (by rw [Matrix.det_fin_two]; simp [fig1ABottomLeft]; norm_num)
  have hAkk : fig1ABottomLeft 0 0 < 0 := by norm_num [fig1ABottomLeft]
  exact existsUnique_threshold_optimal_period_and_stability hDdiag hDmem hk hds hunit hpos hAkk

/-- Concrete stable regime: `fig1ABottomRight` is diagonally symmetrizable and stable
(`largestEigenvalue fig1ABottomRight < 0`), so every diagonal entry is negative, `r` is strictly
decreasing on `[0, +∞)` with limit `0` and no minimizer, and `impulsiveTrajectory` stabilizes for
every `τ > 0`. -/
theorem fig1_bottomRight_behavior :
    let r : ℝ → ℝ := fun τ ↦ matSpectralRadius (fig1D * NormedSpace.exp (τ • fig1ABottomRight))
    IsDiagonallySymmetrizable fig1ABottomRight ∧
      largestEigenvalue fig1ABottomRight < 0 ∧
      (∀ i : Fin 2, fig1ABottomRight i i < 0) ∧
      StrictAntiOn r (Ici 0) ∧
      Tendsto r atTop (𝓝 0) ∧
      (¬ ∃ τ ∈ Ici (0 : ℝ), IsMinOn r (Ici 0) τ) ∧
      (∀ τ > 0, r τ < 1) ∧
      (∀ τ > 0, ∀ x₀ : Fin 2 → ℝ,
        Tendsto (impulsiveTrajectory fig1ABottomRight fig1D τ x₀) atTop (𝓝 0)) := by
  intro r
  obtain ⟨hDdiag, hDmem, hk, _⟩ := fig1D_props
  have hsym : fig1ABottomRight.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [fig1ABottomRight]
  have hds : IsDiagonallySymmetrizable fig1ABottomRight := IsSymm.isDiagonallySymmetrizable hsym
  have hneg : largestEigenvalue fig1ABottomRight < 0 := by
    have hmem := hds.largestEigenvalue_mem_spectrum_real (by omega : 0 < 2)
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two] at hmem
    have htr : fig1ABottomRight.trace = -4 := by
      simp [Matrix.trace, fig1ABottomRight]; norm_num
    have hdet : fig1ABottomRight.det = 3 := by
      rw [Matrix.det_fin_two]; simp [fig1ABottomRight]; norm_num
    rw [htr, hdet] at hmem
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at hmem
    nlinarith [sq_nonneg (largestEigenvalue fig1ABottomRight)]
  have hdiag_neg := hds.diag_neg_of_largestEigenvalue_neg hneg
  obtain ⟨hanti, htend, hnmin⟩ :=
    strictAntiOn_matSpectralRadius_of_stable hDdiag hDmem hk hds hneg
  refine ⟨hds, hneg, hdiag_neg, hanti, htend, hnmin, ?_, ?_⟩
  · intro τ hτ
    exact matSpectralRadius_lt_one_of_stable hDdiag hDmem hk hds hneg hτ
  · intro τ hτ x₀
    exact tendsto_impulsiveTrajectory_zero_of_stable hDdiag hDmem hk hds hneg hτ x₀

end Figure1Examples

/-! ### 5. Section 5.2 STH Applications -/

section STHApplications

private lemma sth_stability_of_hypotheses {A D : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsStrictlyCooperative A ∧
      IsDiagonallySymmetrizable A ∧
      IsUnit A ∧
      0 < largestEigenvalue A ∧
      A 1 1 < 0 ∧
      D.IsDiag ∧
      (∀ j : Fin 2, D j j ∈ Ioc (0 : ℝ) 1) ∧
      D 0 0 < D 1 1 ∧
      ∃! k : Fin 2, ∀ j : Fin 2, j ≠ k → D j j < D k k) :
    ∃! τs : ℝ, 0 < τs ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs, matSpectralRadius (D * NormedSpace.exp (τ • A)) < 1) ∧
      matSpectralRadius (D * NormedSpace.exp (τs • A)) = 1 ∧
      (∀ τ > τs, 1 < matSpectralRadius (D * NormedSpace.exp (τ • A))) ∧
      (∃! τm : ℝ, 0 ≤ τm ∧
        IsMinOn (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) (Ici 0) τm) ∧
      (∀ τm : ℝ, 0 ≤ τm →
        IsMinOn (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) (Ici 0) τm →
        τm ∈ Ioo (0 : ℝ) τs ∧
          matSpectralRadius (D * NormedSpace.exp (τm • A)) < 1 ∧
          sInf ((fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) '' Ici 0) =
            matSpectralRadius (D * NormedSpace.exp (τm • A))) ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs, ∀ x₀ : Fin 2 → ℝ,
        Tendsto (impulsiveTrajectory A D τ x₀) atTop (𝓝 0)) := by
  have hk : ∀ j : Fin 2, j ≠ 1 → D j j < D 1 1 := fun j hj ↦ by
    fin_cases j
    · exact h.2.2.2.2.2.2.2.1
    · exact absurd rfl hj
  exact existsUnique_threshold_optimal_period_and_stability h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    hk h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1

/-- Roundworm (*Ascaris lumbricoides*) MDA stability threshold, unique optimal period, and
asymptotic stabilization of impulsive trajectories for all `τ ∈ (0, τs)`. -/
theorem sthRoundworm_stability_and_optimal_period :
    ∃! τs : ℝ, 0 < τs ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs,
        matSpectralRadius (sthRoundwormD * NormedSpace.exp (τ • sthRoundwormA)) < 1) ∧
      matSpectralRadius (sthRoundwormD * NormedSpace.exp (τs • sthRoundwormA)) = 1 ∧
      (∀ τ > τs,
        1 < matSpectralRadius (sthRoundwormD * NormedSpace.exp (τ • sthRoundwormA))) ∧
      (∃! τm : ℝ, 0 ≤ τm ∧
        IsMinOn (fun τ : ℝ ↦
          matSpectralRadius (sthRoundwormD * NormedSpace.exp (τ • sthRoundwormA))) (Ici 0) τm) ∧
      (∀ τm : ℝ, 0 ≤ τm →
        IsMinOn (fun τ : ℝ ↦
          matSpectralRadius (sthRoundwormD * NormedSpace.exp (τ • sthRoundwormA)))
          (Ici 0) τm →
        τm ∈ Ioo (0 : ℝ) τs ∧
          matSpectralRadius (sthRoundwormD * NormedSpace.exp (τm • sthRoundwormA)) < 1 ∧
          sInf ((fun τ : ℝ ↦
            matSpectralRadius (sthRoundwormD * NormedSpace.exp (τ • sthRoundwormA))) '' Ici 0) =
            matSpectralRadius (sthRoundwormD * NormedSpace.exp (τm • sthRoundwormA))) ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs, ∀ x₀ : Fin 2 → ℝ,
        Tendsto (impulsiveTrajectory sthRoundwormA sthRoundwormD τ x₀) atTop (𝓝 0)) :=
  sth_stability_of_hypotheses sthRoundworm_hypotheses

/-- Whipworm (*Trichuris trichiura*) MDA stability threshold, unique optimal period, and
asymptotic stabilization of impulsive trajectories for all `τ ∈ (0, τs)`. -/
theorem sthWhipworm_stability_and_optimal_period :
    ∃! τs : ℝ, 0 < τs ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs,
        matSpectralRadius (sthWhipwormD * NormedSpace.exp (τ • sthWhipwormA)) < 1) ∧
      matSpectralRadius (sthWhipwormD * NormedSpace.exp (τs • sthWhipwormA)) = 1 ∧
      (∀ τ > τs,
        1 < matSpectralRadius (sthWhipwormD * NormedSpace.exp (τ • sthWhipwormA))) ∧
      (∃! τm : ℝ, 0 ≤ τm ∧
        IsMinOn (fun τ : ℝ ↦
          matSpectralRadius (sthWhipwormD * NormedSpace.exp (τ • sthWhipwormA))) (Ici 0) τm) ∧
      (∀ τm : ℝ, 0 ≤ τm →
        IsMinOn (fun τ : ℝ ↦
          matSpectralRadius (sthWhipwormD * NormedSpace.exp (τ • sthWhipwormA))) (Ici 0) τm →
        τm ∈ Ioo (0 : ℝ) τs ∧
          matSpectralRadius (sthWhipwormD * NormedSpace.exp (τm • sthWhipwormA)) < 1 ∧
          sInf ((fun τ : ℝ ↦
            matSpectralRadius (sthWhipwormD * NormedSpace.exp (τ • sthWhipwormA))) '' Ici 0) =
            matSpectralRadius (sthWhipwormD * NormedSpace.exp (τm • sthWhipwormA))) ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs, ∀ x₀ : Fin 2 → ℝ,
        Tendsto (impulsiveTrajectory sthWhipwormA sthWhipwormD τ x₀) atTop (𝓝 0)) :=
  sth_stability_of_hypotheses sthWhipworm_hypotheses

/-- Hookworm (*Ancylostoma duodenale*) MDA stability threshold, unique optimal period, and
asymptotic stabilization of impulsive trajectories for all `τ ∈ (0, τs)`. -/
theorem sthHookworm_stability_and_optimal_period :
    ∃! τs : ℝ, 0 < τs ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs,
        matSpectralRadius (sthHookwormD * NormedSpace.exp (τ • sthHookwormA)) < 1) ∧
      matSpectralRadius (sthHookwormD * NormedSpace.exp (τs • sthHookwormA)) = 1 ∧
      (∀ τ > τs,
        1 < matSpectralRadius (sthHookwormD * NormedSpace.exp (τ • sthHookwormA))) ∧
      (∃! τm : ℝ, 0 ≤ τm ∧
        IsMinOn (fun τ : ℝ ↦
          matSpectralRadius (sthHookwormD * NormedSpace.exp (τ • sthHookwormA))) (Ici 0) τm) ∧
      (∀ τm : ℝ, 0 ≤ τm →
        IsMinOn (fun τ : ℝ ↦
          matSpectralRadius (sthHookwormD * NormedSpace.exp (τ • sthHookwormA))) (Ici 0) τm →
        τm ∈ Ioo (0 : ℝ) τs ∧
          matSpectralRadius (sthHookwormD * NormedSpace.exp (τm • sthHookwormA)) < 1 ∧
          sInf ((fun τ : ℝ ↦
            matSpectralRadius (sthHookwormD * NormedSpace.exp (τ • sthHookwormA))) '' Ici 0) =
            matSpectralRadius (sthHookwormD * NormedSpace.exp (τm • sthHookwormA))) ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs, ∀ x₀ : Fin 2 → ℝ,
        Tendsto (impulsiveTrajectory sthHookwormA sthHookwormD τ x₀) atTop (𝓝 0)) :=
  sth_stability_of_hypotheses sthHookworm_hypotheses

/-- Combined stability and optimal-period conclusion for all three STH species
parameterizations (roundworm, whipworm, and hookworm). -/
theorem sthSpecies_stability_and_optimal_period :
    (∃! τs : ℝ, 0 < τs ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs,
        matSpectralRadius (sthRoundwormD * NormedSpace.exp (τ • sthRoundwormA)) < 1) ∧
      matSpectralRadius (sthRoundwormD * NormedSpace.exp (τs • sthRoundwormA)) = 1 ∧
      (∀ τ > τs,
        1 < matSpectralRadius (sthRoundwormD * NormedSpace.exp (τ • sthRoundwormA))) ∧
      (∃! τm : ℝ, 0 ≤ τm ∧
        IsMinOn (fun τ : ℝ ↦
          matSpectralRadius (sthRoundwormD * NormedSpace.exp (τ • sthRoundwormA))) (Ici 0) τm) ∧
      (∀ τm : ℝ, 0 ≤ τm →
        IsMinOn (fun τ : ℝ ↦
          matSpectralRadius (sthRoundwormD * NormedSpace.exp (τ • sthRoundwormA)))
          (Ici 0) τm →
        τm ∈ Ioo (0 : ℝ) τs ∧
          matSpectralRadius (sthRoundwormD * NormedSpace.exp (τm • sthRoundwormA)) < 1 ∧
          sInf ((fun τ : ℝ ↦
            matSpectralRadius (sthRoundwormD * NormedSpace.exp (τ • sthRoundwormA))) '' Ici 0) =
            matSpectralRadius (sthRoundwormD * NormedSpace.exp (τm • sthRoundwormA))) ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs, ∀ x₀ : Fin 2 → ℝ,
        Tendsto (impulsiveTrajectory sthRoundwormA sthRoundwormD τ x₀) atTop (𝓝 0))) ∧
    (∃! τs : ℝ, 0 < τs ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs,
        matSpectralRadius (sthWhipwormD * NormedSpace.exp (τ • sthWhipwormA)) < 1) ∧
      matSpectralRadius (sthWhipwormD * NormedSpace.exp (τs • sthWhipwormA)) = 1 ∧
      (∀ τ > τs,
        1 < matSpectralRadius (sthWhipwormD * NormedSpace.exp (τ • sthWhipwormA))) ∧
      (∃! τm : ℝ, 0 ≤ τm ∧
        IsMinOn (fun τ : ℝ ↦
          matSpectralRadius (sthWhipwormD * NormedSpace.exp (τ • sthWhipwormA))) (Ici 0) τm) ∧
      (∀ τm : ℝ, 0 ≤ τm →
        IsMinOn (fun τ : ℝ ↦
          matSpectralRadius (sthWhipwormD * NormedSpace.exp (τ • sthWhipwormA))) (Ici 0) τm →
        τm ∈ Ioo (0 : ℝ) τs ∧
          matSpectralRadius (sthWhipwormD * NormedSpace.exp (τm • sthWhipwormA)) < 1 ∧
          sInf ((fun τ : ℝ ↦
            matSpectralRadius (sthWhipwormD * NormedSpace.exp (τ • sthWhipwormA))) '' Ici 0) =
            matSpectralRadius (sthWhipwormD * NormedSpace.exp (τm • sthWhipwormA))) ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs, ∀ x₀ : Fin 2 → ℝ,
        Tendsto (impulsiveTrajectory sthWhipwormA sthWhipwormD τ x₀) atTop (𝓝 0))) ∧
    (∃! τs : ℝ, 0 < τs ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs,
        matSpectralRadius (sthHookwormD * NormedSpace.exp (τ • sthHookwormA)) < 1) ∧
      matSpectralRadius (sthHookwormD * NormedSpace.exp (τs • sthHookwormA)) = 1 ∧
      (∀ τ > τs,
        1 < matSpectralRadius (sthHookwormD * NormedSpace.exp (τ • sthHookwormA))) ∧
      (∃! τm : ℝ, 0 ≤ τm ∧
        IsMinOn (fun τ : ℝ ↦
          matSpectralRadius (sthHookwormD * NormedSpace.exp (τ • sthHookwormA))) (Ici 0) τm) ∧
      (∀ τm : ℝ, 0 ≤ τm →
        IsMinOn (fun τ : ℝ ↦
          matSpectralRadius (sthHookwormD * NormedSpace.exp (τ • sthHookwormA))) (Ici 0) τm →
        τm ∈ Ioo (0 : ℝ) τs ∧
          matSpectralRadius (sthHookwormD * NormedSpace.exp (τm • sthHookwormA)) < 1 ∧
          sInf ((fun τ : ℝ ↦
            matSpectralRadius (sthHookwormD * NormedSpace.exp (τ • sthHookwormA))) '' Ici 0) =
            matSpectralRadius (sthHookwormD * NormedSpace.exp (τm • sthHookwormA))) ∧
      (∀ τ ∈ Ioo (0 : ℝ) τs, ∀ x₀ : Fin 2 → ℝ,
        Tendsto (impulsiveTrajectory sthHookwormA sthHookwormD τ x₀) atTop (𝓝 0))) :=
  ⟨sthRoundworm_stability_and_optimal_period, sthWhipworm_stability_and_optimal_period,
    sthHookworm_stability_and_optimal_period⟩

end STHApplications

end Papers.arxiv_2310_07616
